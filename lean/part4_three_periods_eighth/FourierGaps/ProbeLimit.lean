-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ProbePairing
public import FourierGaps.PairingLimit
public import FourierGaps.SchwartzLimit
public import FourierGaps.PointLimit
public import FourierGaps.WindowGrowth
public import FourierGaps.StrainLimit
public import FourierGaps.Limits

/-!
# Detection of translation-bounded unit-gap limits
Version 1.00. Recover local counts and distributional Fourier tests from the normalized discrepancies.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter Real MeasureTheory FourierTransform
open scoped SchwartzMap Topology Classical

theorem window_bound_limit {Y : ℕ → Config} {Z : Config}
    (h : Config.Vague Y Z) (r : ℝ) {B : ℝ}
    (hB : ∀ᶠ n in atTop, (((Y n).window (r + 1)).card : ℝ) ≤ B) :
    ((Z.window r).card : ℝ) ≤ B := by
  let g : E4 → ℝ := fun x => max 0 (min 1 (r + 1 - ‖x‖))
  have hg : Continuous g := by
    unfold g
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hg0 (x : E4) (hx : r + 1 ≤ ‖x‖) : g x = 0 := by
    unfold g
    exact max_eq_left ((min_le_right (1 : ℝ) (r + 1 - ‖x‖)).trans (sub_nonpos.mpr hx))
  have hg1 (x : E4) (hx : ‖x‖ < r) : g x = 1 := by
    have h1 : (1 : ℝ) ≤ r + 1 - ‖x‖ := by linarith only [hx]
    unfold g
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hgn (x : E4) : 0 ≤ g x :=
    le_max_left 0 (min 1 (r + 1 - ‖x‖))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hg0 x (lt_of_not_ge hx).le
  have hcard (W : Config) :
      ((W.window r).card : ℝ) ≤ ∑' i : W.Site, g (W.pos i) := by
    have hsub : W.window r ⊆ W.window (r + 1) := by
      intro i hi
      exact Config.mem_window.mpr
        (lt_add_of_lt_of_nonneg (Config.mem_window.mp hi) zero_le_one)
    calc
      ((W.window r).card : ℝ) = ∑ _i ∈ W.window r, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ i ∈ W.window r, g (W.pos i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (hg1 (W.pos i) (Config.mem_window.mp hi)).symm
      _ ≤ ∑ i ∈ W.window (r + 1), g (W.pos i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i _ _
        exact hgn (W.pos i)
      _ = ∑' i : W.Site, g (W.pos i) := by
        symm
        refine tsum_eq_sum ?_
        intro i hi
        exact hg0 (W.pos i) (le_of_not_gt fun hi' => hi (Config.mem_window.mpr hi'))
  refine (hcard Z).trans (le_of_tendsto (h g hg hgc) ?_)
  filter_upwards [hB] with n hn
  apply le_trans _ hn
  rw [tsum_eq_sum (s := (Y n).window (r + 1)) (fun i hi => ?_)]
  · calc
      _ ≤ ∑ _i ∈ (Y n).window (r + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact max_le zero_le_one (min_le_left _ _)
      _ = _ := by simp
  · exact hg0 _ (le_of_not_gt (fun h' => hi (Config.mem_window.mpr h')))

def CellNormalization : Prop :=
  ∀ {X : Config} (P : Presentation X), X.HalfDensity →
    0 < P.size ∧ volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ)

def PopulationControl (ψ : Probe) (K : ℝ) : Prop :=
  ∀ X : Config, X.Periodic → X.HalfDensity → ∀ p : E4,
    (((X.translate (-p)).window 3).card : ℝ) ^ 2 ≤
      K * (1 + (2 + ‖p‖) ^ 8 * ψ.error X)

theorem bounded_limit_of_probe {X : ℕ → Config} {Y : Config} {K : ℝ} {ψ : Probe}
    (hv : Config.Vague X Y) (hk : 0 < K) (hc : PopulationControl ψ K)
    (hp : ∀ n, (X n).Periodic) (hd : ∀ n, (X n).HalfDensity)
    (he : Tendsto (fun n => ψ.error (X n)) atTop (𝓝 0)) : Y.TranslationBounded := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2*K + 1)
  refine ⟨M, fun t => ?_⟩
  suffices (((Y.translate t).window 1).card : ℝ) ≤ M by exact_mod_cast this
  apply window_bound_limit (hv.translate t)
  have ht := he.const_mul ((2 + ‖-t‖) ^ 8)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hb := hc (X n) (hp n) (hd n) (-t)
  rw [neg_neg] at hb
  have hcard : (((X n).translate t).window (1 + 1)).card ≤
      (((X n).translate t).window 3).card :=
    Finset.card_le_card (fun _ hi => Config.mem_window.mpr
      ((Config.mem_window.mp hi).trans (by norm_num)))
  refine (Nat.cast_le.mpr hcard).trans ?_
  have h1 := mul_lt_mul_of_pos_left (add_lt_add_right hn (1 : ℝ)) hk
  have h2 := sq_nonneg ((((X n).translate t).window 3).card - (1 : ℝ) / 2)
  nlinarith

theorem gap_of_probe {X : ℕ → Config} {Y : Config} {φ : ℕ → Probe}
    (normCell : CellNormalization) (hv : Config.Vague X Y) (ht : TestsInside φ)
    (hp : ∀ n, (X n).Periodic) (hd : ∀ n, (X n).HalfDensity)
    (he : ∀ i, Tendsto (fun n => (φ i).error (X n)) atTop (𝓝 0))
    {C : ℝ} (hc : 0 < C)
    (hg : ∀ n j : ℕ, ((X n).window j).card ≤ C * (1 + (j : ℝ)) ^ 12) :
    Y.UnitGap := by
  intro f hk hs
  obtain ⟨i, hi⟩ := ht f hk hs
  let P : ∀ n, Presentation (X n) := fun n => Classical.choice ((periodic_iff _).mp (hp n))
  have hnorm (n : ℕ) := normCell (P n) (hd n)
  have hlim := pairing_limit (f := fun n => discrepancy (φ i) (X n)) (𝓕 f)
    (fun n => error_integrable (P n) (φ i) (hnorm n).1 (hnorm n).2) (he i)
  have he' (n : ℕ) := probe_pairing (P n) (hnorm n).1 (hnorm n).2 (φ i) f hk hs hi
  have htest : Tendsto (fun n => (∑' j, (𝓕 f) ((X n).pos j)) - (1 / 2 : ℂ) * f 0)
      atTop (𝓝 0) := hlim.congr he'
  have hbig (n j : ℕ) : (((X n).window j).card : ℝ) ≤
      C * 2 ^ 12 * (1 + (j : ℝ)) ^ 12 := by
    refine (hg n j).trans ?_
    gcongr
    nlinarith
  have hY (j : ℕ) : ((Y.window j).card : ℝ) ≤ C * 2 ^ 12 * (1 + (j : ℝ)) ^ 12 := by
    apply window_bound_limit hv
    filter_upwards with n
    have hb := hg n (j+1)
    rw [Nat.cast_add, Nat.cast_one] at hb
    refine hb.trans ?_
    rw [mul_assoc C, ← mul_pow]
    gcongr
    linarith
  obtain ⟨hsum, hall⟩ := schwartz_vague_limit hv (by positivity) hbig hY (𝓕 f)
  have hzero := tendsto_nhds_unique (hall.sub_const ((1 / 2 : ℂ) * f 0)) htest
  rw [← sub_eq_zero.mp hzero]
  exact hsum.hasSum

end FourierGaps
