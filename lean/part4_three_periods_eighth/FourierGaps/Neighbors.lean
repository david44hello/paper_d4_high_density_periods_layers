-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FiniteDefect
public import FourierGaps.Counting

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter MeasureTheory Real
open scoped Topology ENNReal Classical

private lemma neighbors_ball_volume (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : E4) r) =
      r ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by
  simp only [measureReal_def]
  rw [InnerProductSpace.volume_ball (0 : E4) r,
    InnerProductSpace.volume_ball (0 : E4) 1]
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [finrank_euclideanSpace]
  rw [hdim]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

/-- Every sufficiently large window contains at least 25 occurrences. -/
theorem Config.HalfDensity.eventually_window_card_ge_25 {X : Config}
    (hd : X.HalfDensity) :
    ∀ᶠ r : ℝ in atTop, 25 ≤ (X.window r).card := by
  let V : ℝ := volume.real (Metric.ball (0 : E4) 1)
  have hV : 0 < V := by
    have hne0 : volume (Metric.ball (0 : E4) 1) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr (by norm_num))).ne'
    exact ENNReal.toReal_pos hne0 measure_ball_lt_top.ne
  unfold Config.HalfDensity at hd
  have hnear : ∀ᶠ x : ℝ in 𝓝 (1 / 2 : ℝ), 1 / 4 < x :=
    Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  filter_upwards [hd.eventually hnear, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (100 / V)] with r hratio hr hbig
  change (1 / 4 : ℝ) <
    ((X.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r) at hratio
  have hpow : r ≤ r ^ 4 := by
    calc
      r = r ^ (1 : ℕ) := (pow_one r).symm
      _ ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
  have hvol : (100 : ℝ) ≤ volume.real (Metric.ball (0 : E4) r) := by
    rw [neighbors_ball_volume r (zero_le_one.trans hr)]
    exact (div_le_iff₀ hV).mp (hbig.trans hpow)
  have hpos : 0 < volume.real (Metric.ball (0 : E4) r) :=
    lt_of_lt_of_le (by norm_num) hvol
  have hbound := (lt_div_iff₀ hpos).mp hratio
  have hcard : (25 : ℝ) ≤ ((X.window r).card : ℝ) := by
    linarith only [hbound, hvol]
  exact_mod_cast hcard

/-- Select the first `n` occurrences in a finite set by a real-valued
distance function. Equal distances are allowed. -/
private theorem select_nearest {α : Type} (d : α → ℝ) (n : ℕ)
    (s : Finset α) (hs : n ≤ s.card) :
    ∃ F : Finset α, F ⊆ s ∧ F.card = n ∧
      ∀ j ∈ F, ∀ k ∈ s, k ∉ F → d j ≤ d k := by
  induction n generalizing s with
  | zero =>
    exact ⟨∅, by simp⟩
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s d hne
    have hcard : n ≤ (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨F, hFs, hFc, horder⟩ := ih (s.erase a) hcard
    have haF : a ∉ F := by
      intro h
      exact (Finset.mem_erase.mp (hFs h)).1 rfl
    refine ⟨insert a F, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjF
      · exact ha
      · exact (Finset.mem_erase.mp (hFs hjF)).2
    · rw [Finset.card_insert_of_notMem haF, hFc]
    · intro j hj k hk hkF
      rcases Finset.mem_insert.mp hj with rfl | hjF
      · exact hmin k hk
      · have hka : k ≠ a := fun h =>
          hkF (Finset.mem_insert.mpr (Or.inl h))
        have hk' : k ∉ F := fun h =>
          hkF (Finset.mem_insert.mpr (Or.inr h))
        exact horder j hjF k (Finset.mem_erase.mpr ⟨hka, hk⟩) hk'

/-- Every occurrence in a half-density configuration has a star of
24 nearest other occurrences, including possible coincident sites. -/
theorem Config.HalfDensity.nearest_exists {X : Config}
    (hd : X.HalfDensity) (i : X.Site) :
    ∃ F : Finset X.Site, X.nearest i F := by
  let d : X.Site → ℝ := fun j => dist (X.pos i) (X.pos j)
  obtain ⟨r, hcard, hr⟩ :=
    (hd.eventually_window_card_ge_25.and
      (eventually_gt_atTop ‖X.pos i‖)).exists
  have hi : i ∈ X.window r := Config.mem_window.mpr hr
  have hsize : 24 ≤ ((X.window r).erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨A, hAsub, hAc, _⟩ :=
    select_nearest d 24 ((X.window r).erase i) hsize
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, _, hmax⟩ := Finset.exists_max_image A d hAne
  -- The enlarged open window contains the entire closed distance cutoff.
  let R : ℝ := max r (d a + ‖X.pos i‖ + 1)
  have hinside (k : X.Site) (hk : d k ≤ d a) : k ∈ X.window R := by
    apply Config.mem_window.mpr
    calc
      ‖X.pos k‖ = dist (X.pos k) 0 := (dist_zero_right (X.pos k)).symm
      _ ≤ dist (X.pos k) (X.pos i) + dist (X.pos i) 0 :=
        dist_triangle (X.pos k) (X.pos i) 0
      _ = d k + ‖X.pos i‖ := by
        rw [dist_comm (X.pos k) (X.pos i), dist_zero_right]
      _ ≤ d a + ‖X.pos i‖ := add_le_add hk le_rfl
      _ < d a + ‖X.pos i‖ + 1 := by linarith
      _ ≤ R := le_max_right r _
  let S : Finset X.Site :=
    ((X.window R).erase i).filter (fun j => d j ≤ d a)
  have hS (k : X.Site) : k ∈ S ↔ k ≠ i ∧ d k ≤ d a := by
    simp only [S, Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, hinside k h.2⟩, h.2⟩⟩
  have hAS : A ⊆ S := by
    intro j hj
    exact (hS j).mpr ⟨(Finset.mem_erase.mp (hAsub hj)).1, hmax j hj⟩
  have hSsize : 24 ≤ S.card := by
    rw [← hAc]
    exact Finset.card_le_card hAS
  obtain ⟨F, hFS, hFc, horder⟩ := select_nearest d 24 S hSsize
  refine ⟨F, hFc, ?_, ?_⟩
  · intro hiF
    exact ((hS i).mp (hFS hiF)).1 rfl
  · intro j hj k hk hki
    change d j ≤ d k
    rcases le_total (d k) (d a) with hka | hak
    · exact horder j hj k ((hS k).mpr ⟨hki, hka⟩) hk
    · exact ((hS j).mp (hFS hj)).2.trans hak

/-- The strain supremum is attained by an actual nearest star.
All choices at a tied distance give the same sum. -/
theorem Config.HalfDensity.strainAt_attained {X : Config}
    (hd : X.HalfDensity) (i : X.Site) :
    ∃ F : Finset X.Site, X.nearest i F ∧
      X.strainAt i = ∑ j ∈ F, (dist (X.pos i) (X.pos j) ^ 2 - 2) ^ 2 := by
  obtain ⟨F, hF⟩ := hd.nearest_exists i
  exact ⟨F, hF, X.strainAt_eq_sum i F hF⟩

end FourierGaps
