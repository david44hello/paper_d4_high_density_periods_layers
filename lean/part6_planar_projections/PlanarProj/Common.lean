-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Common 4D & 2D Configuration, Vague Convergence, Schwartz Limit, and Probe Infrastructure

Shared foundational lemmas for `PlanarProj`:
1. Basic `Config` operations (`mem_window`, `translate`, `rotate`, `Displaced`, `HalfDensity`).
2. 4D vague compactness (`vague_compact_counting`), displacement stability (`Config.Vague.displaced`),
   and Schwartz test convergence (`schwartz_vague_limit`).
3. 4D unit-gap and translation-boundedness stability under translation, rotation, and vague limits.
4. Smooth radial bumps, positive band-limited probes in 4D and 2D, and `O(4)` sequential compactness.
5. `rigid_of_vague_translate_rigid` from `OneBallRigidity`.
6. 2D locally finite configurations (`Config2`) and weighted atomic measures (`PlanarWeighted`).
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ### 1. Basic 4D `Config` operations -/

namespace Config

theorem mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := by
  simp [window]

theorem translate_zero (X : Config) : X.translate 0 = X := by
  cases X
  simp [translate]

theorem translate_add (X : Config) (t₁ t₂ : E4) :
    (X.translate t₁).translate t₂ = X.translate (t₁ + t₂) := by
  cases X
  simp [translate, add_assoc]

/-- Rotate every site of `X` by a linear isometry `O : E4 ≃ₗᵢ[ℝ] E4`. -/
def rotate (O : E4 ≃ₗᵢ[ℝ] E4) (X : Config) : Config where
  Site := X.Site
  pos i := O (X.pos i)
  finite r := by
    convert X.finite r using 1
    ext i
    simp [O.norm_map]

theorem rotate_window (O : E4 ≃ₗᵢ[ℝ] E4) (X : Config) (r : ℝ) :
    (X.rotate O).window r = X.window r := by
  ext i
  exact (mem_window (X := X.rotate O) (i := i)).trans
    ((show ‖(X.rotate O).pos i‖ < r ↔ ‖X.pos i‖ < r by
        change ‖O (X.pos i)‖ < r ↔ ‖X.pos i‖ < r; rw [O.norm_map]).trans
      (mem_window (X := X) (i := i)).symm)

theorem Rigid.translate {X : Config} (h : X.Rigid) (t : E4) :
    (X.translate t).Rigid := by
  obtain ⟨g, e, he⟩ := h
  refine ⟨g.trans (IsometryEquiv.vaddConst t), e, fun i => ?_⟩
  change X.pos i + t = g (e i : E4) + t
  rw [he i]

theorem Rigid.rotate_iff (O : E4 ≃ₗᵢ[ℝ] E4) (X : Config) :
    (X.rotate O).Rigid ↔ X.Rigid := by
  constructor
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans O.symm.toIsometryEquiv, e, fun i => ?_⟩
    have hi := congrArg O.symm (he i)
    dsimp only [rotate] at hi
    rw [O.symm_apply_apply] at hi
    exact hi
  · rintro ⟨g, e, he⟩
    refine ⟨g.trans O.toIsometryEquiv, e, fun i => ?_⟩
    change O (X.pos i) = O (g (e i : E4))
    exact congrArg O (he i)

theorem Displaced.symm {X Y : Config} {ε : ℝ} (h : X.Displaced Y ε) :
    Y.Displaced X ε := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun j => ?_⟩
  rw [dist_comm]
  simpa only [e.apply_symm_apply] using he (e.symm j)

theorem Displaced.translate {X Y : Config} {ε : ℝ} (h : X.Displaced Y ε) (t : E4) :
    (X.translate t).Displaced (Y.translate t) ε := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => (dist_add_right _ _ t).le.trans (he i)⟩

theorem Displaced.rotate {X Y : Config} {ε : ℝ} (h : X.Displaced Y ε) (O : E4 ≃ₗᵢ[ℝ] E4) :
    (X.rotate O).Displaced (Y.rotate O) ε := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun i => ?_⟩
  change dist (O (X.pos i)) (O (Y.pos (e i))) ≤ ε
  rw [O.dist_map]
  exact he i

theorem TranslationBounded.translate {X : Config} (h : X.TranslationBounded) (t : E4) :
    (X.translate t).TranslationBounded := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun s => ?_⟩
  rw [translate_add]
  exact hN (t + s)

theorem TranslationBounded.rotate {X : Config} (h : X.TranslationBounded) (O : E4 ≃ₗᵢ[ℝ] E4) :
    (X.rotate O).TranslationBounded := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun t => ?_⟩
  have heq : ((X.rotate O).translate t).window 1 = (X.translate (O.symm t)).window 1 := by
    ext i
    have hnorm : ‖O (X.pos i) + t‖ = ‖X.pos i + O.symm t‖ := by
      calc ‖O (X.pos i) + t‖ = ‖O (X.pos i + O.symm t)‖ := by rw [map_add, O.apply_symm_apply]
        _ = ‖X.pos i + O.symm t‖ := O.norm_map _
    exact (mem_window (X := (X.rotate O).translate t) (i := i)).trans
      ((show ‖((X.rotate O).translate t).pos i‖ < 1 ↔ ‖(X.translate (O.symm t)).pos i‖ < 1 by
          change ‖O (X.pos i) + t‖ < 1 ↔ ‖X.pos i + O.symm t‖ < 1; rw [hnorm]).trans
        (mem_window (X := X.translate (O.symm t)) (i := i)).symm)
  rw [heq]
  exact hN (O.symm t)

end Config

/-! ### 2. Ball volume ratio and half-density stability under displacement -/

lemma volume_ball_e4 (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : E4) r)).toReal =
      r ^ 4 * (volume (Metric.ball (0 : E4) 1)).toReal := by
  rw [InnerProductSpace.volume_ball (0 : E4) r, InnerProductSpace.volume_ball (0 : E4) 1]
  have hdim : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
  rw [hdim]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

lemma volume_ball1_e4_pos : 0 < (volume (Metric.ball (0 : E4) 1)).toReal := by
  have hne0 : volume (Metric.ball (0 : E4) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
  have hneTop : volume (Metric.ball (0 : E4) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  exact ENNReal.toReal_pos hne0 hneTop

theorem ball_volume_ratio (s : ℝ) :
    Tendsto (fun r : ℝ => volume.real (Metric.ball (0 : E4) (r + s)) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 1) := by
  have hr : Tendsto (fun r : ℝ => 1 + s / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := s) |>.div_atTop tendsto_id)
  have hl := hr.pow 4
  rw [one_pow] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-s)] with r hr0 hrs
  simp only [measureReal_def, volume_ball_e4 _ hr0.le,
    volume_ball_e4 (r + s) (by linarith : 0 ≤ r + s)]
  have hV := volume_ball1_e4_pos
  field_simp

private theorem density_shifted_limit (X : Config) (hx : X.HalfDensity) (a : ℝ) :
    Tendsto (fun r : ℝ => ((X.window (r + a)).card : ℝ) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hshift : Tendsto (fun r : ℝ => r + a) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b - a)] with r hr
    exact sub_le_iff_le_add.mp hr
  unfold Config.HalfDensity at hx
  have h := (hx.comp hshift).mul (ball_volume_ratio a)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hshift.eventually (eventually_gt_atTop (0 : ℝ))] with r hr
  have hv : 0 < volume.real (Metric.ball (0 : E4) (r + a)) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
      measure_ball_lt_top.ne
  exact div_mul_div_cancel₀ hv.ne'

private theorem density_window_card_le (X Y : Config) (ε : ℝ)
    (e : X.Site ≃ Y.Site)
    (he : ∀ i : X.Site, dist (X.pos i) (Y.pos (e i)) ≤ ε) (r : ℝ) :
    (X.window r).card ≤ (Y.window (r + ε)).card := by
  have hsub : (X.window r).map e.toEmbedding ⊆ Y.window (r + ε) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    apply Config.mem_window.mpr
    change ‖Y.pos (e i)‖ < r + ε
    have hi' : ‖X.pos i‖ < r := Config.mem_window.mp hi
    have hnorm : ‖Y.pos (e i)‖ - ‖X.pos i‖ ≤ ‖Y.pos (e i) - X.pos i‖ :=
      norm_sub_norm_le (Y.pos (e i)) (X.pos i)
    rw [← dist_eq_norm, dist_comm (Y.pos (e i)) (X.pos i)] at hnorm
    linarith only [hi', hnorm, he i]
  simpa only [Finset.card_map] using Finset.card_le_card hsub

/-- Uniformly bounded displacement preserves half-density. -/
theorem Config.Displaced.halfDensity {X Y : Config} {ε : ℝ}
    (h : X.Displaced Y ε) (hx : X.HalfDensity) : Y.HalfDensity := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ j : Y.Site, dist (Y.pos j) (X.pos (e.symm j)) ≤ ε := by
    intro j
    rw [dist_comm]
    simpa only [e.apply_symm_apply] using he (e.symm j)
  have hinner : ∀ r : ℝ, (X.window (r + -ε)).card ≤ (Y.window r).card := by
    intro r
    have hc := density_window_card_le X Y ε e he (r + -ε)
    rw [show r + -ε + ε = r by ring] at hc
    exact hc
  have houter : ∀ r : ℝ, (Y.window r).card ≤ (X.window (r + ε)).card :=
    density_window_card_le Y X ε e.symm he'
  have hvol : ∀ r : ℝ, 0 ≤ volume.real (Metric.ball (0 : E4) r) :=
    fun _ => ENNReal.toReal_nonneg
  unfold Config.HalfDensity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (density_shifted_limit X hx (-ε)) (density_shifted_limit X hx ε) ?_ ?_
  · intro r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hinner r)) (hvol r)
  · intro r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (houter r)) (hvol r)

/-! ### 3. 4D Vague compactness, displacement stability, and Schwartz limit -/

namespace PointLimit4

abbrev Index := ℕ × ℕ
abbrev Entry := Bool × E4
abbrev Family := Index → Entry
abbrev Live (F : Family) := {i : Index // (F i).1 = true}

def Represents (F : Family) (X : Config) : Prop :=
  ∃ e : Live F ≃ X.Site, ∀ i : Live F, X.pos (e i) = (F i.val).2

def InBounds (F : Family) : Prop :=
  ∀ i : Index, ‖(F i).2‖ ≤ (i.1 : ℝ)

structure Valid (N : ℕ → ℕ) (F : Family) : Prop where
  upper : InBounds F
  rank : ∀ i : Index, (F i).1 = true → i.2 < N i.1
  far : ∀ i : Index, (F i).1 = true → (i.1 : ℝ) ≤ ‖(F i).2‖ + 1

theorem labels (X : Config) :
    ∃ l : X.Site ↪ Index,
      (∀ i : X.Site, ‖X.pos i‖ < ((l i).1 : ℝ)) ∧
      (∀ i : X.Site, (l i).2 < (X.window (l i).1).card) ∧
      ∀ i : X.Site, ((l i).1 : ℝ) ≤ ‖X.pos i‖ + 1 := by
  have hex (i : X.Site) : ∃ j : ℕ, ‖X.pos i‖ < (j : ℝ) := exists_nat_gt ‖X.pos i‖
  let r (i : X.Site) : ℕ := Nat.find (hex i)
  have hr (i : X.Site) : ‖X.pos i‖ < (r i : ℝ) := Nat.find_spec (hex i)
  let W (j : ℕ) : Finset X.Site := X.window (j : ℝ)
  let number (j : ℕ) : ↥(W j) ≃ Fin (W j).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (W j))
  have decode (j k : ℕ) (x : ↥(W j)) (y : ↥(W k))
      (h : (j, (number j x).val) = (k, (number k y).val)) : x.val = y.val := by
    have hjk : j = k := congrArg Prod.fst h
    subst k
    exact congrArg Subtype.val ((number j).injective (Fin.ext (congrArg Prod.snd h)))
  let a (i : X.Site) : ↥(W (r i)) := ⟨i, Config.mem_window.mpr (hr i)⟩
  let label (i : X.Site) : Index := (r i, (number (r i) (a i)).val)
  have hinj : Function.Injective label := fun i k h => decode (r i) (r k) (a i) (a k) h
  refine ⟨⟨label, hinj⟩, hr, fun i => (number (r i) (a i)).isLt, fun i => ?_⟩
  change (r i : ℝ) ≤ ‖X.pos i‖ + 1
  cases he : r i with
  | zero => rw [Nat.cast_zero]; exact add_nonneg (norm_nonneg _) zero_le_one
  | succ j =>
      have hj : (j : ℝ) ≤ ‖X.pos i‖ := by
        apply le_of_not_gt
        intro hlt
        have hle : r i ≤ j := Nat.find_min' (hex i) hlt
        rw [he] at hle
        exact (Nat.lt_succ_self j).not_ge hle
      rw [Nat.cast_succ]
      exact add_le_add hj (le_refl (1 : ℝ))

theorem encode (X : Config) (N : ℕ → ℕ)
    (hN : ∀ j : ℕ, (X.window (j : ℝ)).card ≤ N j) :
    ∃ F : Family, Valid N F ∧ Represents F X := by
  obtain ⟨l, hp, hr, hf⟩ := labels X
  let F : Family := fun a =>
    if h : ∃ i : X.Site, l i = a then (true, X.pos h.choose) else (false, 0)
  have hon (i : X.Site) : F (l i) = (true, X.pos i) := by
    have h : ∃ j : X.Site, l j = l i := ⟨i, rfl⟩
    unfold F
    rw [dite_eq_left h, l.injective h.choose_spec]
  have ho (a : Index) (ha : (F a).1 = true) : ∃ i : X.Site, l i = a := by
    by_contra h
    simp [F, h] at ha
  refine ⟨F, ?_, ?_⟩
  · constructor
    · intro a
      by_cases h : ∃ i : X.Site, l i = a
      · obtain ⟨i, rfl⟩ := h; rw [hon]; exact (hp i).le
      · simp [F, h]
    · intro a ha; obtain ⟨i, rfl⟩ := ho a ha; exact (hr i).trans_le (hN (l i).1)
    · intro a ha; obtain ⟨i, rfl⟩ := ho a ha; rw [hon]; exact hf i
  · let g : X.Site → Live F := fun i => ⟨l i, by rw [hon]⟩
    have hg : Function.Bijective g :=
      ⟨fun i j h => l.injective (congrArg Subtype.val h),
       fun a => by obtain ⟨i, hi⟩ := ho a.val a.property; exact ⟨i, Subtype.ext hi⟩⟩
    let E := Equiv.ofBijective g hg
    refine ⟨E.symm, fun a => ?_⟩
    obtain ⟨i, rfl⟩ := E.surjective a
    rw [E.symm_apply_apply]
    change X.pos i = (F (l i)).2
    rw [hon]

theorem compact_family : IsCompact {F : Family | InBounds F} := by
  let K (i : Index) : Set Entry := Set.univ ×ˢ Metric.closedBall (0 : E4) (i.1 : ℝ)
  have he : {F : Family | InBounds F} = Set.univ.pi K := by
    ext F; simp [InBounds, K, Set.mem_pi, Metric.mem_closedBall]
  rw [he]
  exact isCompact_univ_pi fun i => isCompact_univ.prod (isCompact_closedBall _ _)

theorem live_eventually {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (i : Index) :
    ∀ᶠ n in atTop, (F n i).1 = (G i).1 :=
  ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht i)).eventually
    ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))

theorem position_limit {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (i : Index) :
    Tendsto (fun n => (F n i).2) atTop (𝓝 (G i).2) :=
  (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp ht i)

theorem valid_limit {N : ℕ → ℕ} {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (hb : InBounds G)
    (h : ∀ n : ℕ, Valid N (F n)) : Valid N G := by
  have ha (i : Index) (hi : (G i).1 = true) : ∀ᶠ n in atTop, (F n i).1 = true := by
    simpa only [hi] using live_eventually ht i
  refine ⟨hb, ?_, ?_⟩
  · intro i hi; obtain ⟨n, hn⟩ := (ha i hi).exists; exact (h n).rank i hn
  · intro i hi
    exact ge_of_tendsto ((position_limit ht i).norm.add_const 1)
      ((ha i hi).mono fun n hn => (h n).far i hn)

def front (N : ℕ → ℕ) (M : ℕ) : Finset Index :=
  (Finset.range M).biUnion fun j => (Finset.range (N j)).image fun k => (j, k)

theorem Valid.in_front {N : ℕ → ℕ} {F : Family}
    (h : Valid N F) {i : Index} (hi : (F i).1 = true)
    {M : ℕ} (hx : ‖(F i).2‖ + 1 < (M : ℝ)) : i ∈ front N M :=
  Finset.mem_biUnion.mpr
    ⟨i.1, Finset.mem_range.mpr (by exact_mod_cast (h.far i hi).trans_lt hx),
      Finset.mem_image.mpr ⟨i.2, Finset.mem_range.mpr (h.rank i hi), rfl⟩⟩

theorem represented {N : ℕ → ℕ} {F : Family} (h : Valid N F) :
    ∃ Y : Config, Represents F Y := by
  have fin (r : ℝ) : {i : Live F | ‖(F i.val).2‖ < r}.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    refine ((front N M).finite_toSet.preimage Subtype.val_injective.injOn).subset ?_
    intro i hi
    exact h.in_front i.property (by change ‖(F i.val).2‖ < r at hi; linarith)
  exact ⟨⟨Live F, fun i => (F i.val).2, fin⟩, Equiv.refl _, fun _ => rfl⟩

def onSlot (F : Family) (f : E4 → ℝ) (i : Index) : ℝ :=
  if (F i).1 = true then f (F i).2 else 0

theorem window_sum {N : ℕ → ℕ} {F : Family} {X : Config}
    (h : Valid N F) (hr : Represents F X)
    {f : E4 → ℝ} {M : ℕ} (hf : ∀ x : E4, f x ≠ 0 → ‖x‖ + 1 < (M : ℝ)) :
    (∑' i : X.Site, f (X.pos i)) = ∑ i ∈ front N M, onSlot F f i := by
  obtain ⟨e, he⟩ := hr
  rw [← e.tsum_eq (fun i => f (X.pos i))]
  simp_rw [he]
  let A := {i : Index | (F i).1 = true}
  have heq : (∑' i : Live F, f (F i.val).2) = ∑' i : Index, onSlot F f i := by
    refine (tsum_subtype A (fun i => f (F i).2)).trans (tsum_congr fun i => ?_)
    by_cases hi : (F i).1 = true <;> simp [Set.indicator, A, onSlot, hi]
  rw [heq]
  refine tsum_eq_sum fun i hi => ?_
  unfold onSlot
  split
  · rename_i hact; by_contra hn; exact hi (h.in_front hact (hf _ hn))
  · rfl

theorem slot_limit {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (f : E4 → ℝ) (hc : Continuous f) (i : Index) :
    Tendsto (fun n => onSlot (F n) f i) atTop (𝓝 (onSlot G f i)) := by
  have hl := live_eventually ht i
  by_cases hi : (G i).1 = true
  · have hp := (hc.tendsto _).comp (position_limit ht i)
    rw [onSlot, ite_eq_left hi]
    refine hp.congr' (hl.mono fun n hn => by simp [onSlot, hn, hi])
  · rw [onSlot, ite_eq_right hi]
    refine tendsto_const_nhds.congr' (hl.mono fun n hn => by simp [onSlot, hn, hi])

theorem vague_of_tendsto {N : ℕ → ℕ} {F : ℕ → Family} {G : Family}
    {X : ℕ → Config} {Y : Config}
    (ht : Tendsto F atTop (𝓝 G)) (hg : Valid N G) (hy : Represents G Y)
    (h : ∀ n : ℕ, Valid N (F n)) (hr : ∀ n : ℕ, Represents (F n) (X n)) :
    Config.Vague X Y := by
  intro f hc hk
  obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E4)
  obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
  have hm (x : E4) (hx : f x ≠ 0) : ‖x‖ + 1 < (M : ℝ) := by
    have he := hR (subset_tsupport _ hx)
    rw [Metric.mem_ball, dist_zero_right] at he
    linarith
  rw [window_sum hg hy hm]
  exact (tendsto_finsetSum (front N M) (fun i _ => slot_limit ht f hc i)).congr
    (fun n => (window_sum (h n) (hr n) hm).symm)

end PointLimit4

/-- Uniform counting bounds on integer balls yield a vaguely convergent subsequence. -/
theorem vague_compact_counting {X : ℕ → Config}
    (hn : ∀ j : ℕ, ∃ N : ℕ, ∀ k, ((X k).window (j : ℝ)).card ≤ N) :
    ∃ (s : ℕ → ℕ) (Y : Config), StrictMono s ∧ Config.Vague (X ∘ s) Y := by
  choose N hN using hn
  have hh (k : ℕ) : ∃ F : PointLimit4.Family,
      PointLimit4.Valid N F ∧ PointLimit4.Represents F (X k) :=
    PointLimit4.encode (X k) N (fun j => hN j k)
  choose F hF hr using hh
  obtain ⟨G, hG, s, hs, ht⟩ :=
    PointLimit4.compact_family.tendsto_subseq (x := F) (fun k => (hF k).upper)
  have hv := PointLimit4.valid_limit ht hG (fun k => hF (s k))
  obtain ⟨Y, hy⟩ := PointLimit4.represented hv
  exact ⟨s, Y, hs, PointLimit4.vague_of_tendsto (F := F ∘ s) (X := X ∘ s) ht hv hy
    (fun k => hF (s k)) (fun k => hr (s k))⟩

theorem vague_window_bound {Y : ℕ → Config} {Z : Config}
    (h : Config.Vague Y Z) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (((Y n).window r).card : ℝ) < C := by
  let g : E4 → ℝ := fun x => max 0 (min 1 (r + 1 - ‖x‖))
  have hg : Continuous g :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hg0 (x : E4) (hx : r + 1 ≤ ‖x‖) : g x = 0 :=
    max_eq_left ((min_le_right (1 : ℝ) (r + 1 - ‖x‖)).trans (sub_nonpos.mpr hx))
  have hg1 (x : E4) (hx : ‖x‖ < r) : g x = 1 := by
    have h1 : (1 : ℝ) ≤ r + 1 - ‖x‖ := by linarith only [hx]
    dsimp only [g]; rw [min_eq_left h1, max_eq_right zero_le_one]
  have hgn (x : E4) : 0 ≤ g x := le_max_left 0 _
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 1)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hg0 x (lt_of_not_ge hx).le
  have hcard (W : Config) : ((W.window r).card : ℝ) ≤ ∑' i : W.Site, g (W.pos i) := by
    have hsub : W.window r ⊆ W.window (r + 1) := fun i hi =>
      Config.mem_window.mpr (lt_add_of_lt_of_nonneg (Config.mem_window.mp hi) zero_le_one)
    calc
      ((W.window r).card : ℝ) = ∑ _i ∈ W.window r, (1 : ℝ) := by simp
      _ = ∑ i ∈ W.window r, g (W.pos i) :=
        Finset.sum_congr rfl fun i hi => (hg1 _ (Config.mem_window.mp hi)).symm
      _ ≤ ∑ i ∈ W.window (r + 1), g (W.pos i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hgn _
      _ = ∑' i : W.Site, g (W.pos i) :=
        (tsum_eq_sum fun i hi => hg0 _ (le_of_not_gt fun hi' => hi (Config.mem_window.mpr hi'))).symm
  let L : ℝ := ∑' i : Z.Site, g (Z.pos i)
  have hbound := (h g hg hgc).eventually_lt tendsto_const_nhds
    (lt_add_of_le_of_pos (le_abs_self L) zero_lt_one)
  exact ⟨|L| + 1, add_pos_of_nonneg_of_pos (abs_nonneg L) zero_lt_one,
    hbound.mono fun n hn => (hcard (Y n)).trans_lt hn⟩

private theorem displaced_test_sum_le (V W : Config) {f : E4 → ℝ}
    {r ε a : ℝ} (hr : ∀ x : E4, r ≤ ‖x‖ → f x = 0)
    (hVW : V.Displaced W ε) (hε : ε < 1)
    (hu : ∀ x y : E4, dist x y ≤ ε → dist (f x) (f y) ≤ a) :
    dist (∑' i : V.Site, f (V.pos i)) (∑' j : W.Site, f (W.pos j)) ≤
      ((W.window (r + 1)).card : ℝ) * a := by
  obtain ⟨e, he⟩ := hVW
  let p : W.Site → E4 := fun j => V.pos (e.symm j)
  have hd (j : W.Site) : dist (p j) (W.pos j) ≤ ε := by
    have hj := he (e.symm j); rw [Equiv.apply_symm_apply] at hj; exact hj
  have hout (j : W.Site) (hj : j ∉ W.window (r + 1)) : f (p j) = 0 ∧ f (W.pos j) = 0 := by
    have hw : r + 1 ≤ ‖W.pos j‖ := le_of_not_gt fun hj' => hj (Config.mem_window.mpr hj')
    have ht := dist_triangle (W.pos j) (p j) (0 : E4)
    rw [dist_comm (W.pos j) (p j)] at ht; simp only [dist_zero_right] at ht
    exact ⟨hr (p j) (by linarith only [hw, ht, hd j, hε]), hr (W.pos j) (by linarith only [hw])⟩
  have hV : (∑' i : V.Site, f (V.pos i)) = ∑ j ∈ W.window (r + 1), f (p j) :=
    (e.symm.tsum_eq (fun i : V.Site => f (V.pos i))).symm.trans
      (tsum_eq_sum fun j hj => (hout j hj).1)
  have hW : (∑' j : W.Site, f (W.pos j)) = ∑ j ∈ W.window (r + 1), f (W.pos j) :=
    tsum_eq_sum fun j hj => (hout j hj).2
  rw [hV, hW]
  calc
    dist (∑ j ∈ W.window (r + 1), f (p j)) (∑ j ∈ W.window (r + 1), f (W.pos j)) ≤
        ∑ _j ∈ W.window (r + 1), a :=
      dist_sum_sum_le_of_le (W.window (r + 1)) fun j _ => hu (p j) (W.pos j) (hd j)
    _ = ((W.window (r + 1)).card : ℝ) * a := by simp

theorem Config.Vague.displaced {X Y : ℕ → Config} {Z : Config} {ε : ℕ → ℝ}
    (h : Config.Vague Y Z) (hε : Tendsto ε atTop (𝓝 0))
    (hxy : ∀ n, (X n).Displaced (Y n) (ε n)) : Config.Vague X Z := by
  intro f hf hfc
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hz (x : E4) (hx : r ≤ ‖x‖) : f x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have hlt := Metric.mem_ball.mp (hr hxs)
    rw [dist_zero_right] at hlt
    exact (not_lt_of_ge hx) hlt
  obtain ⟨C, hC, hcount⟩ := vague_window_bound h (r + 1)
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hhalf : 0 < η / 2 := half_pos hη
  let a : ℝ := (η / 2) / C
  have ha : 0 < a := div_pos hhalf hC
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) a ha
  have hsmall := hε.eventually_lt tendsto_const_nhds (lt_min zero_lt_one hδ)
  have htest := Metric.tendsto_nhds.mp (h f hf hfc) (η / 2) hhalf
  filter_upwards [hcount, hsmall, htest] with n hn hεn hfn
  have h1 : ε n < 1 := lt_of_lt_of_le hεn (min_le_left 1 δ)
  have hδn : ε n < δ := lt_of_lt_of_le hεn (min_le_right 1 δ)
  have herr := displaced_test_sum_le (X n) (Y n) hz (hxy n) h1
    (fun x y hd => (hu (lt_of_le_of_lt hd hδn)).le)
  have hprod : (((Y n).window (r + 1)).card : ℝ) * a < η / 2 := by
    calc (((Y n).window (r + 1)).card : ℝ) * a < C * a := mul_lt_mul_of_pos_right hn ha
      _ = η / 2 := by rw [mul_comm C a]; exact div_mul_cancel₀ (η / 2) hC.ne'
  refine lt_of_le_of_lt (dist_triangle _ (∑' i : (Y n).Site, f ((Y n).pos i)) _) ?_
  linarith [herr.trans_lt hprod, hfn]

private def schwartzWeight4 (f : 𝓢(E4, ℂ)) (x : E4) : ℝ := (1 + ‖x‖) * ‖f x‖

private theorem schwartz_sq_series :
    Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) := by
  have hr := (Real.summable_one_div_nat_rpow (p := ((2 : ℕ) : ℝ))).mpr (by norm_num)
  have hs : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by
    simpa only [Real.rpow_natCast] using hr
  exact ((summable_nat_add_iff 1 (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)).mpr hs).congr
    fun j => by simp only [Nat.cast_add, Nat.cast_one, add_comm]

private theorem schwartz_shell_le {C B : ℝ} {d : ℕ}
    (hC : 0 < C) (hB : 0 ≤ B) (f : 𝓢(E4, ℂ))
    (hdec : ∀ x : E4, (1 + ‖x‖) ^ (d + 2) * schwartzWeight4 f x ≤ B)
    (W : Config) (hW : ∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (j : ℕ) (s : Finset W.Site) (hs : ∀ i ∈ s, ⌊‖W.pos i‖⌋₊ = j) :
    (∑ i ∈ s, schwartzWeight4 f (W.pos i)) ≤
      (C * 2 ^ d * B) * (1 / (1 + (j : ℝ)) ^ 2) := by
  have hsub : s ⊆ W.window ((j + 1 : ℕ) : ℝ) := fun i hi => by
    rw [Config.mem_window, Nat.cast_add, Nat.cast_one, ← hs i hi]
    exact Nat.lt_floor_add_one ‖W.pos i‖
  have hcard : (s.card : ℝ) ≤ C * (2 * (1 + (j : ℝ))) ^ d := by
    have hcs : (s.card : ℝ) ≤ ((W.window ((j + 1 : ℕ) : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h := hcs.trans (hW (j + 1)); push_cast at h
    refine h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℝ) ≤ j by positivity]) d) hC.le)
  have hpoint (i : W.Site) (hi : i ∈ s) :
      schwartzWeight4 f (W.pos i) ≤ B / (1 + (j : ℝ)) ^ (d + 2) := by
    have hj : (j : ℝ) ≤ ‖W.pos i‖ := by rw [← hs i hi]; exact Nat.floor_le (norm_nonneg _)
    have hp : (1 + (j : ℝ)) ^ (d + 2) ≤ (1 + ‖W.pos i‖) ^ (d + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hj]) (d + 2)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right hp (by unfold schwartzWeight4; positivity)).trans
      (hdec (W.pos i))
  calc
    (∑ i ∈ s, schwartzWeight4 f (W.pos i)) ≤ ∑ _i ∈ s, B / (1 + (j : ℝ)) ^ (d + 2) :=
      Finset.sum_le_sum hpoint
    _ = (s.card : ℝ) * (B / (1 + (j : ℝ)) ^ (d + 2)) := by simp
    _ ≤ (C * (2 * (1 + (j : ℝ))) ^ d) * (B / (1 + (j : ℝ)) ^ (d + 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (C * 2 ^ d * B) * (1 / (1 + (j : ℝ)) ^ 2) := by
      have hp : 0 < 1 + (j : ℝ) := by positivity
      rw [mul_pow, pow_add]; field_simp [hp.ne']

private theorem schwartz_weight_bound {C : ℝ} {d : ℕ} (hC : 0 < C) (f : 𝓢(E4, ℂ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ W : Config,
      (∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) →
      ∀ s : Finset W.Site, (∑ i ∈ s, schwartzWeight4 f (W.pos i)) ≤ M := by
  let B : ℝ := (2 : ℝ) ^ (d + 3) *
    ((Finset.Iic (d + 3, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec (x : E4) : (1 + ‖x‖) ^ (d + 2) * schwartzWeight4 f x ≤ B := by
    unfold schwartzWeight4 B
    rw [← mul_assoc, ← pow_succ]
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d + 3, 0))
        (k := d + 3) (n := 0) le_rfl le_rfl f x)
  have hB : 0 ≤ B := le_trans (by unfold schwartzWeight4; positivity) (hdec 0)
  let q : ℕ → ℝ := fun j => (C * 2 ^ d * B) * (1 / (1 + (j : ℝ)) ^ 2)
  have hq : Summable q := schwartz_sq_series.mul_left _
  have hq0 (j : ℕ) : 0 ≤ q j := by unfold q; positivity
  let M : ℝ := ∑' j : ℕ, q j
  refine ⟨M + 1, add_pos_of_nonneg_of_pos (tsum_nonneg hq0) zero_lt_one, fun W hW s => ?_⟩
  let k : W.Site → ℕ := fun i => ⌊‖W.pos i‖⌋₊
  calc
    (∑ i ∈ s, schwartzWeight4 f (W.pos i)) =
        ∑ j ∈ s.image k, ∑ i ∈ s.filter (fun i => k i = j), schwartzWeight4 f (W.pos i) :=
      (Finset.sum_fiberwise_of_maps_to (g := k) (fun i hi => Finset.mem_image_of_mem k hi)
        (fun i => schwartzWeight4 f (W.pos i))).symm
    _ ≤ ∑ j ∈ s.image k, q j := Finset.sum_le_sum fun j _ =>
      schwartz_shell_le (d := d) hC hB f hdec W hW j _ (fun i hi => (Finset.mem_filter.mp hi).2)
    _ ≤ M := hq.sum_le_tsum _ (fun j _ => hq0 j)
    _ ≤ M + 1 := le_add_of_nonneg_right zero_le_one

/-- Vague convergence extends to Schwartz tests under a common polynomial window bound. -/
theorem schwartz_vague_limit {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) {C : ℝ} {d : ℕ} (hC : 0 < C)
    (hX : ∀ (n j : ℕ), (((X n).window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (hY : ∀ j : ℕ, ((Y.window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (f : 𝓢(E4, ℂ)) :
    Summable (fun i : Y.Site => f (Y.pos i)) ∧
      Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
        (𝓝 (∑' i : Y.Site, f (Y.pos i))) := by
  obtain ⟨M, hM, hbound⟩ := schwartz_weight_bound (d := d) hC f
  have hs (W : Config) (hW : ∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) :
      Summable (fun i : W.Site => f (W.pos i)) :=
    Summable.of_norm <| summable_of_sum_le (fun _ => norm_nonneg _) (c := M) fun s =>
      (Finset.sum_le_sum fun i _ => by
        unfold schwartzWeight4; rw [add_mul, one_mul]
        exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
        (hbound W hW s)
  refine ⟨hs Y hY, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  let a : ℝ := (ε / 3) / M
  have ha : 0 < a := div_pos hε3 hM
  have haM : a * M = ε / 3 := div_mul_cancel₀ (ε / 3) hM.ne'
  let χ : E4 → ℝ := fun x => max 0 (1 - a * ‖x‖)
  let g : E4 → ℂ := fun x => χ x • f x
  have hg : Continuous g :=
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_norm))).smul
      f.continuous
  have hz (x : E4) (hx : 1 / a ≤ ‖x‖) : g x = 0 := by
    have hax : 1 ≤ ‖x‖ * a := (div_le_iff₀ ha).mp hx
    change max 0 (1 - a * ‖x‖) • f x = 0
    rw [max_eq_left (by linarith only [hax]), zero_smul]
  have herr (x : E4) : dist (f x) (g x) ≤ a * schwartzWeight4 f x := by
    have hupper : χ x ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (mul_nonneg ha.le (norm_nonneg x)))
    have hdiff : 1 - χ x ≤ a * (1 + ‖x‖) := by linarith only [le_max_right 0 (1 - a * ‖x‖), ha]
    calc dist (f x) (χ x • f x) = ‖((1 : ℝ) - χ x) • f x‖ := by rw [dist_eq_norm, sub_smul, one_smul]
      _ = (1 - χ x) * ‖f x‖ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hupper)]
      _ ≤ (a * (1 + ‖x‖)) * ‖f x‖ := mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      _ = a * schwartzWeight4 f x := mul_assoc _ _ _
  have hgsumm (W : Config) : Summable (fun i : W.Site => g (W.pos i)) :=
    summable_of_ne_finset_zero (s := W.window (1 / a)) fun i hi =>
      hz _ (le_of_not_gt fun h => hi (Config.mem_window.mpr h))
  have hdist (W : Config) (hW : ∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) :
      dist (∑' i : W.Site, f (W.pos i)) (∑' i : W.Site, g (W.pos i)) ≤ ε / 3 := by
    refine le_of_tendsto_of_tendsto ((hs W hW).hasSum.dist (hgsumm W).hasSum)
      tendsto_const_nhds (Eventually.of_forall fun s => ?_)
    calc dist (∑ i ∈ s, f (W.pos i)) (∑ i ∈ s, g (W.pos i)) ≤
          ∑ i ∈ s, a * schwartzWeight4 f (W.pos i) :=
        dist_sum_sum_le_of_le s fun i _ => herr (W.pos i)
      _ = a * ∑ i ∈ s, schwartzWeight4 f (W.pos i) := by rw [Finset.mul_sum]
      _ ≤ a * M := mul_le_mul_of_nonneg_left (hbound W hW s) ha.le
      _ = ε / 3 := haM
  have hk (p : ℂ → ℝ) (hp : p 0 = 0) : HasCompactSupport (fun x : E4 => p (g x)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (1 / a)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (congrArg p (hz x (lt_of_not_ge hx).le)).trans hp
  have hre : Tendsto (fun n => (∑' i : (X n).Site, g ((X n).pos i)).re) atTop
      (𝓝 ((∑' i : Y.Site, g (Y.pos i)).re)) := by
    simp_rw [Complex.re_tsum (hgsumm _)]
    exact hv (fun x => (g x).re) (Complex.continuous_re.comp hg) (hk Complex.re rfl)
  have him : Tendsto (fun n => (∑' i : (X n).Site, g ((X n).pos i)).im) atTop
      (𝓝 ((∑' i : Y.Site, g (Y.pos i)).im)) := by
    simp_rw [Complex.im_tsum (hgsumm _)]
    exact hv (fun x => (g x).im) (Complex.continuous_im.comp hg) (hk Complex.im rfl)
  have hlim : Tendsto (fun n => ∑' i : (X n).Site, g ((X n).pos i)) atTop
      (𝓝 (∑' i : Y.Site, g (Y.pos i))) := by
    have hre' : Tendsto (fun n => ((∑' i : (X n).Site, g ((X n).pos i)).re : ℂ)) atTop
        (𝓝 (((∑' i : Y.Site, g (Y.pos i)).re : ℂ))) :=
      (Complex.continuous_ofReal.tendsto _).comp hre
    have him' : Tendsto (fun n => ((∑' i : (X n).Site, g ((X n).pos i)).im : ℂ)) atTop
        (𝓝 (((∑' i : Y.Site, g (Y.pos i)).im : ℂ))) :=
      (Complex.continuous_ofReal.tendsto _).comp him
    simpa only [Complex.re_add_im] using hre'.add (him'.mul (tendsto_const_nhds (x := Complex.I)))
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) hε3] with n hn
  have hlast : dist (∑' i : Y.Site, g (Y.pos i)) (∑' i : Y.Site, f (Y.pos i)) ≤ ε / 3 := by
    rw [dist_comm]; exact hdist Y hY
  have htri1 := dist_triangle (∑' i : (X n).Site, f ((X n).pos i))
    (∑' i : (X n).Site, g ((X n).pos i)) (∑' i : Y.Site, f (Y.pos i))
  have htri2 := dist_triangle (∑' i : (X n).Site, g ((X n).pos i))
    (∑' i : Y.Site, g (Y.pos i)) (∑' i : Y.Site, f (Y.pos i))
  linarith [hdist (X n) (hX n), hlast, hn]

/-! ### 4. UnitGap, TranslationBounded, probes, O(4) compactness, and OneBallRigidity bridge -/

/-- Explicit polynomial window bound `256 * (N + 1) * (1 + j)^4` from a unit-ball bound `N`. -/
theorem Config.TranslationBounded.poly_window_explicit {X : Config} {N : ℕ}
    (hN : ∀ t : E4, ((X.translate t).window 1).card ≤ N) (j : ℕ) :
    ((X.window j).card : ℝ) ≤ (256 * ((N : ℝ) + 1)) * (1 + (j : ℝ)) ^ 4 := by
  let M : ℤ := 2 * (j : ℤ) + 1
  let G : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-M) M
  have hcover : X.window j ⊆ G.biUnion fun z =>
      (X.translate (-( (1 / 2 : ℝ) • intVec z ))).window 1 := by
    intro i hi
    rw [Config.mem_window] at hi
    let z : Fin 4 → ℤ := fun k => round (2 * X.pos i k)
    refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
      have hk : |X.pos i k| < (j : ℝ) :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X.pos i) k) hi
      have hr : |(2 * X.pos i k : ℝ) - (z k : ℝ)| ≤ 1 / 2 := by
        simpa [z, abs_sub_comm] using abs_sub_round (2 * X.pos i k)
      have hzabs : |(z k : ℝ)| ≤ (M : ℝ) := by
        have h1 : |(z k : ℝ)| ≤ |2 * X.pos i k| + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (z k : ℝ) (2 * X.pos i k)
          rw [abs_sub_comm] at this
          linarith
        have h2 : |2 * X.pos i k| = 2 * |X.pos i k| := by rw [abs_mul, abs_of_pos (by norm_num)]
        have hM : (M : ℝ) = 2 * (j : ℝ) + 1 := by push_cast [M]; rfl
        linarith
      constructor
      · exact (Int.cast_le (R := ℝ)).mp (by rw [Int.cast_neg]; exact (abs_le.mp hzabs).1)
      · exact (Int.cast_le (R := ℝ)).mp (abs_le.mp hzabs).2
    · exact (Config.mem_window (X := X.translate (-((1 / 2 : ℝ) • intVec z))) (i := i)).mpr (by
      change ‖X.pos i + -((1 / 2 : ℝ) • intVec z)‖ < 1
      have hsq : ‖X.pos i + -((1 / 2 : ℝ) • intVec z)‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ k : Fin 4, ‖(X.pos i + -((1 / 2 : ℝ) • intVec z)) k‖ ^ 2 ≤ 1 / 16 := by
          intro k
          have hr : |2 * X.pos i k - (z k : ℝ)| ≤ 1 / 2 := by
            simpa [z, abs_sub_comm] using abs_sub_round (2 * X.pos i k)
          have hdif : (X.pos i + -((1 / 2 : ℝ) • intVec z)) k =
              (2 * X.pos i k - (z k : ℝ)) / 2 := by
            simp [intVec]; ring
          rw [hdif, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have habs : |2 * X.pos i k - (z k : ℝ)| / 2 ≤ 1 / 4 := by linarith
          nlinarith [abs_nonneg (2 * X.pos i k - (z k : ℝ))]
        calc ∑ k : Fin 4, ‖(X.pos i + -((1 / 2 : ℝ) • intVec z)) k‖ ^ 2
            ≤ ∑ _k : Fin 4, (1 / 16 : ℝ) := Finset.sum_le_sum fun k _ => hcoord k
          _ = 4 * (1 / 16 : ℝ) := by simp
          _ < 1 := by norm_num
      nlinarith [norm_nonneg (X.pos i + -((1 / 2 : ℝ) • intVec z))])
  have hcard : (X.window j).card ≤ G.card * N := by
    calc (X.window j).card
        ≤ (G.biUnion fun z => (X.translate (-((1 / 2 : ℝ) • intVec z))).window 1).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ z ∈ G, ((X.translate (-((1 / 2 : ℝ) • intVec z))).window 1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ G, N := Finset.sum_le_sum fun z _ => hN _
      _ = G.card * N := by simp
  have hGcard : (G.card : ℝ) ≤ 256 * (1 + (j : ℝ)) ^ 4 := by
    have hIcc : (Finset.Icc (-M) M).card = 4 * j + 3 := by
      rw [Int.card_Icc]; omega
    have hG : G.card = (4 * j + 3) ^ 4 := by
      simp [G, Fintype.card_piFinset, hIcc]
    rw [hG]; push_cast
    have hle : (4 * (j : ℝ) + 3) ≤ 4 * (1 + (j : ℝ)) := by linarith
    have hp : (4 * (j : ℝ) + 3) ^ 4 ≤ (4 * (1 + (j : ℝ))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hle 4
    linarith [show (4 * (1 + (j : ℝ))) ^ 4 = 256 * (1 + (j : ℝ)) ^ 4 by ring]
  have hN1 : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
  calc ((X.window j).card : ℝ) ≤ (G.card : ℝ) * (N : ℝ) := by exact_mod_cast hcard
    _ ≤ (256 * (1 + (j : ℝ)) ^ 4) * ((N : ℝ) + 1) :=
        mul_le_mul hGcard hN1 (by positivity) (by positivity)
    _ = 256 * ((N : ℝ) + 1) * (1 + (j : ℝ)) ^ 4 := by ring

/-- A translation-bounded configuration obeys a polynomial window bound `C * (1 + j)^4`. -/
theorem Config.TranslationBounded.poly_window {X : Config} {N : ℕ}
    (hN : ∀ t : E4, ((X.translate t).window 1).card ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ((X.window j).card : ℝ) ≤ C * (1 + (j : ℝ)) ^ 4 :=
  ⟨256 * ((N : ℝ) + 1), by positivity, Config.TranslationBounded.poly_window_explicit hN⟩

/-- Uniform unit-ball bound passes to vague limits with the same constant `N`. -/
theorem Config.TranslationBounded.of_vague_le {X : ℕ → Config} {Y : Config} {N : ℕ}
    (hv : Config.Vague X Y) (hN : ∀ n t, (((X n).translate t).window 1).card ≤ N)
    (t : E4) : ((Y.translate t).window 1).card ≤ N := by
  let F := (Y.translate t).window 1
  by_cases hne : F.Nonempty
  · let rMax : ℝ := F.sup' hne fun i => ‖(Y.translate t).pos i‖
    have hrMax : rMax < 1 := by
      rw [Finset.sup'_lt_iff]
      intro i hi
      exact Config.mem_window.mp hi
    let δ : ℝ := (1 - rMax) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let g : E4 → ℝ := fun x => max 0 (min 1 ((1 - ‖x + t‖) / δ))
    have hg : Continuous g :=
      continuous_const.max (continuous_const.min
        ((continuous_const.sub (continuous_norm.comp (continuous_id.add continuous_const))).div_const δ))
    have hg0 (x : E4) (hx : 1 ≤ ‖x + t‖) : g x = 0 := by
      have : (1 - ‖x + t‖) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      exact max_eq_left ((min_le_right _ _).trans this)
    have hg1 (x : E4) (hx : ‖x + t‖ ≤ rMax) : g x = 1 := by
      have : 1 ≤ (1 - ‖x + t‖) / δ := by rw [le_div_iff₀ hδ]; dsimp only [δ]; linarith
      dsimp only [g]; rw [min_eq_left this, max_eq_right zero_le_one]
    have hgn (x : E4) : 0 ≤ g x := le_max_left 0 _
    have hg_le1 (x : E4) : g x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    have hgc : HasCompactSupport g := by
      refine HasCompactSupport.intro (isCompact_closedBall (-t) 1) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hx
      exact hg0 x (lt_of_not_ge hx).le
    have hYle : (F.card : ℝ) ≤ ∑' i : Y.Site, g (Y.pos i) := by
      have htsum : (∑' i : Y.Site, g (Y.pos i)) = ∑ i ∈ F, g (Y.pos i) :=
        tsum_eq_sum fun i hi => hg0 (Y.pos i)
          (le_of_not_gt fun hlt => hi (Config.mem_window.mpr hlt))
      rw [htsum]
      exact le_of_eq <|
        (show (F.card : ℝ) = ∑ _i ∈ F, (1 : ℝ) by simp).trans
          (Finset.sum_congr rfl fun i hi =>
            (hg1 (Y.pos i) (Finset.le_sup' (fun j => ‖(Y.translate t).pos j‖) hi)).symm)
    have hXnle (n : ℕ) : (∑' i : (X n).Site, g ((X n).pos i)) ≤ (N : ℝ) := by
      have htsum : (∑' i : (X n).Site, g ((X n).pos i)) =
          ∑ i ∈ ((X n).translate t).window 1, g ((X n).pos i) :=
        tsum_eq_sum fun i hi => hg0 ((X n).pos i)
          (le_of_not_gt fun hlt => hi (Config.mem_window.mpr hlt))
      rw [htsum]
      calc ∑ i ∈ ((X n).translate t).window 1, g ((X n).pos i)
          ≤ ∑ _i ∈ ((X n).translate t).window 1, (1 : ℝ) := Finset.sum_le_sum fun i _ => hg_le1 _
        _ = (((X n).translate t).window 1).card := by simp
        _ ≤ (N : ℝ) := by exact_mod_cast hN n t
    have hlim : (∑' i : Y.Site, g (Y.pos i)) ≤ (N : ℝ) :=
      le_of_tendsto (hv g hg hgc) (Eventually.of_forall hXnle)
    exact Nat.cast_le.mp (hYle.trans hlim)
  · change F.card ≤ N
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le N

/-- A vague limit of uniformly translation-bounded configs is translation-bounded. -/
theorem Config.TranslationBounded.of_vague {X : ℕ → Config} {Y : Config} {N : ℕ}
    (hv : Config.Vague X Y) (hN : ∀ n t, (((X n).translate t).window 1).card ≤ N) :
    Y.TranslationBounded :=
  ⟨N, Config.TranslationBounded.of_vague_le hv hN⟩

/-- `UnitGap` is preserved under spatial translation. -/
theorem Config.UnitGap.translate {X : Config} (h : X.UnitGap) (t : E4) :
    (X.translate t).UnitGap := by
  intro f hfc hfs
  let phase : E4 → ℂ := fun ξ => Complex.exp (((-2 * π * ⟪t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hphase_cd : ContDiff ℝ (⊤ : ℕ∞) phase := by
    have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => ⟪t, ξ⟫_ℝ) :=
      (innerSL ℝ t).contDiff
    exact ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hinner)).mul contDiff_const)
  have hsupp : HasCompactSupport (fun ξ : E4 => phase ξ * f ξ) :=
    hfc.mul_left
  let ft : 𝓢(E4, ℂ) := hsupp.toSchwartzMap (hphase_cd.mul f.smooth')
  have hft_supp : tsupport ft ⊆ Metric.ball (0 : E4) 1 := by
    refine (tsupport_mul_subset_right (f := phase) (g := f)).trans hfs
  have hft_zero : ft 0 = f 0 := by
    change phase 0 * f 0 = f 0
    simp [phase]
  have hft_fourier (x : E4) : (𝓕 ft) x = (𝓕 f) (x + t) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change Complex.exp (((-2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * (phase ξ * f ξ) =
      Complex.exp (((-2 * π * ⟪ξ, x + t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ
    rw [← mul_assoc, ← Complex.exp_add, inner_add_right, real_inner_comm t ξ]
    congr 2
    push_cast
    ring
  have hsum := h ft hsupp hft_supp
  rw [hft_zero] at hsum
  exact hsum.congr_fun fun i => (hft_fourier (X.pos i)).symm

/-- `UnitGap` is preserved under orthogonal rotation. -/
theorem Config.UnitGap.rotate {X : Config} (h : X.UnitGap) (O : E4 ≃ₗᵢ[ℝ] E4) :
    (X.rotate O).UnitGap := by
  intro f hfc hfs
  have hsupp : HasCompactSupport (fun ξ : E4 => f (O ξ)) := by
    refine HasCompactSupport.intro (hfc.isCompact.image O.symm.continuous) ?_
    intro ξ hξ
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hξ ⟨O ξ, hmem, O.symm_apply_apply ξ⟩
  let fO : 𝓢(E4, ℂ) := hsupp.toSchwartzMap (f.smooth'.comp O.toContinuousLinearEquiv.contDiff)
  have hfO_supp : tsupport fO ⊆ Metric.ball (0 : E4) 1 := by
    have hsub : Function.support (fun ξ : E4 => f (O ξ)) ⊆ O ⁻¹' tsupport f :=
      fun ξ hξ => subset_tsupport f hξ
    refine (closure_minimal hsub ((isClosed_tsupport f).preimage O.continuous)).trans ?_
    intro ξ hξ
    have hmem : O ξ ∈ Metric.ball (0 : E4) 1 := hfs hξ
    simpa [Metric.mem_ball, dist_zero_right, O.norm_map] using hmem
  have hfO_zero : fO 0 = f 0 := by change f (O 0) = f 0; simp
  have hfO_fourier (x : E4) : (𝓕 fO) x = (𝓕 f) (O x) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hmp : MeasurePreserving O volume volume := O.measurePreserving
    conv_rhs => rw [← hmp.integral_comp O.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change Complex.exp (((-2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * f (O ξ) =
      Complex.exp (((-2 * π * ⟪O ξ, O x⟫_ℝ : ℝ) : ℂ) * Complex.I) * f (O ξ)
    rw [O.inner_map_map]
  have hsum := h fO hsupp hfO_supp
  rw [hfO_zero] at hsum
  exact hsum.congr_fun fun i => (hfO_fourier (X.pos i)).symm

/-- `UnitGap` passes to vague limits under a uniform translation bound. -/
theorem Config.UnitGap.of_vague {X : ℕ → Config} {Y : Config} {N : ℕ}
    (hv : Config.Vague X Y)
    (hN : ∀ n t, (((X n).translate t).window 1).card ≤ N)
    (hg : ∀ n, (X n).UnitGap) : Y.UnitGap := by
  intro f hfc hfs
  have hYN : ∀ t : E4, ((Y.translate t).window 1).card ≤ N :=
    Config.TranslationBounded.of_vague_le hv hN
  obtain ⟨hs, ht⟩ := schwartz_vague_limit hv (C := 256 * ((N : ℝ) + 1)) (d := 4)
    (by positivity)
    (fun n => Config.TranslationBounded.poly_window_explicit (hN n))
    (Config.TranslationBounded.poly_window_explicit hYN) (𝓕 f)
  have hconst : (fun n => ∑' i : (X n).Site, (𝓕 f) ((X n).pos i)) =
      fun _ => (1 / 2 : ℂ) * f 0 :=
    funext fun n => (hg n f hfc hfs).tsum_eq
  rw [hconst] at ht
  have heq : (∑' i : Y.Site, (𝓕 f) (Y.pos i)) = (1 / 2 : ℂ) * f 0 :=
    tendsto_nhds_unique tendsto_const_nhds ht |>.symm
  rw [← heq]
  exact hs.hasSum

/-- Smooth radial compactly supported Schwartz function on `E4`. -/
def radialBumpSchwartz4 (b : ContDiffBump (0 : ℝ)) : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((b (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (Real.sqrt b.rOut))
        (isClosed_tsupport _) (closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall)
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < b.rOut := by
        by_contra hge; push Not at hge
        exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le hlt.le)
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1))

/-- Smooth radial compactly supported Schwartz function on `E2`. -/
def radialBumpSchwartz2 (b : ContDiffBump (0 : ℝ)) : 𝓢(E2, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E2 => ((b (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E2) (Real.sqrt b.rOut))
        (isClosed_tsupport _) (closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall)
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < b.rOut := by
        by_contra hge; push Not at hge
        exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le hlt.le)
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (Function.hasTemperateGrowth_norm_sq E2).1))

/-- Positive band-limited Schwartz probability density on `E4` supported in frequency inside `B_r(0)`. -/
theorem positive_probe_4d {r : ℝ} (hr : 0 < r) :
    ∃ φ : 𝓢(E4, ℂ),
      HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball (0 : E4) r ∧
      φ 0 = 1 ∧
      (∀ x : E4, ((𝓕 φ) x).im = 0 ∧ 0 ≤ ((𝓕 φ) x).re) ∧
      0 < ((𝓕 φ) 0).re := by
  let cut : ContDiffBump (0 : ℝ) :=
    { rIn := (r / 8) ^ 2
      rOut := (r / 4) ^ 2
      rIn_pos := by positivity
      rIn_lt_rOut := by nlinarith }
  let bump : 𝓢(E4, ℂ) := radialBumpSchwartz4 cut
  have hbump_apply (y : E4) : bump y = ((cut (‖y‖ ^ 2) : ℝ) : ℂ) := rfl
  have hbump_zero (y : E4) (hy : r / 4 ≤ ‖y‖) : bump y = 0 := by
    rw [hbump_apply, Complex.ofReal_eq_zero]
    apply cut.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖y‖)]
    exact pow_le_pow_left₀ (by positivity) hy 2
  have hbump_even (y : E4) : bump (-y) = bump y := by simp [hbump_apply]
  have hbump_fourier_im (x : E4) : ((𝓕 bump) x).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, hbump_apply, norm_neg, inner_neg_left,
      map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]
  have hbump_mass_pos : 0 < ∫ y : E4, (bump y).re := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E4))
      (Complex.continuous_re.comp bump.continuous) (bump.integrable (μ := volume)).re
      (fun y => by change 0 ≤ (bump y).re; rw [hbump_apply, Complex.ofReal_re]; exact cut.nonneg) ?_
    have h0 : cut 0 = 1 := cut.one_of_mem_closedBall (Metric.mem_closedBall_self cut.rIn_pos.le)
    change (bump 0).re ≠ 0; simp [hbump_apply, h0]
  let sqBump : 𝓢(E4, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bump bump
  have hsq_supp : tsupport sqBump ⊆ Metric.closedBall (0 : E4) (r / 2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hxnorm
    change sqBump x ≠ 0 at hx
    apply hx
    unfold sqBump
    rw [SchwartzMap.convolution_apply]
    change (∫ y : E4, bump y * bump (x - y)) = 0
    have hzero : ∀ y : E4, bump y * bump (x - y) = 0 := fun y => by
      by_cases hy : r / 4 ≤ ‖y‖
      · rw [hbump_zero y hy, zero_mul]
      · have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
        rw [hbump_zero (x - y) (by linarith), mul_zero]
    simp only [hzero, integral_zero]
  have hsq_compact : HasCompactSupport sqBump := by
    rw [HasCompactSupport]
    exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (r / 2))
      (isClosed_tsupport _) hsq_supp
  have hsq0_val : sqBump 0 = ((∫ y : E4, (bump y).re ^ 2 : ℝ) : ℂ) := by
    unfold sqBump
    rw [SchwartzMap.convolution_apply]
    change (∫ y : E4, bump y * bump (0 - y)) = _
    have hfun : (fun y : E4 => bump y * bump (0 - y)) =
        fun y : E4 => Complex.ofRealCLM ((bump y).re ^ 2) := by
      ext y
      rw [zero_sub, hbump_even, hbump_apply]
      change (((cut (‖y‖ ^ 2) : ℝ) : ℂ) * ((cut (‖y‖ ^ 2) : ℝ) : ℂ)) =
        ((((cut (‖y‖ ^ 2) : ℝ) ^ 2 : ℝ) : ℂ))
      push_cast; ring
    have hint_sq : Integrable (fun y : E4 => (bump y).re ^ 2) := by
      have hbd : ∀ y : E4, ‖(bump y).re ^ 2‖ ≤ 1 * ‖(bump y).re‖ := fun y => by
        rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs, one_mul, sq, ← abs_mul_abs_self]
        have hle : |(bump y).re| ≤ 1 := by
          rw [hbump_apply, Complex.ofReal_re, abs_of_nonneg cut.nonneg]
          exact cut.le_one
        exact mul_le_of_le_one_left (abs_nonneg _) hle
      exact ((bump.integrable (μ := volume)).re.norm.const_mul 1).mono'
        ((Complex.continuous_re.comp bump.continuous).pow 2).aestronglyMeasurable
        (Eventually.of_forall hbd)
    rw [hfun]
    exact Complex.ofRealCLM.integral_comp_comm hint_sq
  let c0 : ℝ := ∫ y : E4, (bump y).re ^ 2
  have hc0_pos : 0 < c0 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E4))
      ((Complex.continuous_re.comp bump.continuous).pow 2) ?_ (fun y => sq_nonneg _) ?_
    · have hbd : ∀ y : E4, ‖(bump y).re ^ 2‖ ≤ 1 * ‖(bump y).re‖ := fun y => by
        rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs, one_mul, sq, ← abs_mul_abs_self]
        have hle : |(bump y).re| ≤ 1 := by
          rw [hbump_apply, Complex.ofReal_re, abs_of_nonneg cut.nonneg]
          exact cut.le_one
        exact mul_le_of_le_one_left (abs_nonneg _) hle
      exact ((bump.integrable (μ := volume)).re.norm.const_mul 1).mono'
        ((Complex.continuous_re.comp bump.continuous).pow 2).aestronglyMeasurable
        (Eventually.of_forall hbd)
    · have h0 : cut 0 = 1 := cut.one_of_mem_closedBall (Metric.mem_closedBall_self cut.rIn_pos.le)
      change (bump 0).re ^ 2 ≠ 0; simp [hbump_apply, h0]
  let φ : 𝓢(E4, ℂ) := (c0⁻¹ : ℝ) • sqBump
  have hφ_fourier (x : E4) : (𝓕 φ) x = ((c0⁻¹ * ((𝓕 bump) x).re ^ 2 : ℝ) : ℂ) := by
    have hsmul : (𝓕 φ) = (c0⁻¹ : ℝ) • (𝓕 sqBump) :=
      (SchwartzMap.fourierTransformCLM ℂ).map_smul (c0⁻¹ : ℝ) sqBump
    rw [hsmul, smul_apply]
    unfold sqBump
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    change (c0⁻¹ : ℝ) • ((𝓕 bump) x * (𝓕 bump) x) = _
    rw [Complex.real_smul]
    apply Complex.ext
    · simp [Complex.mul_re, hbump_fourier_im x, sq]
    · simp [Complex.mul_im, hbump_fourier_im x, -Complex.ofReal_pow]
  refine ⟨φ, hsq_compact.smul_left,
    (tsupport_smul_subset_right (fun _ : E4 => (c0⁻¹ : ℝ)) sqBump).trans
      (hsq_supp.trans (Metric.closedBall_subset_ball (by linarith))), ?_, ?_, ?_⟩
  · change (c0⁻¹ : ℝ) • sqBump 0 = 1
    rw [hsq0_val, Complex.real_smul]
    exact_mod_cast inv_mul_cancel₀ hc0_pos.ne'
  · intro x
    rw [hφ_fourier x]
    exact ⟨rfl, mul_nonneg (inv_nonneg.mpr hc0_pos.le) (sq_nonneg _)⟩
  · rw [hφ_fourier 0, Complex.ofReal_re]
    have hf0 : ((𝓕 bump) 0).re = ∫ y : E4, (bump y).re := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_smul]
      exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (bump.integrable (μ := volume))).symm
    rw [hf0]
    exact mul_pos (inv_pos.mpr hc0_pos) (sq_pos_of_pos hbump_mass_pos)

/-- Positive band-limited Schwartz probability density on `E2` supported in frequency inside `B_r(0)`. -/
theorem positive_probe_2d {r : ℝ} (hr : 0 < r) :
    ∃ φ : 𝓢(E2, ℂ),
      HasCompactSupport φ ∧ tsupport φ ⊆ Metric.ball (0 : E2) r ∧
      φ 0 = 1 ∧
      (∀ x : E2, ((𝓕 φ) x).im = 0 ∧ 0 ≤ ((𝓕 φ) x).re) ∧
      0 < ((𝓕 φ) 0).re := by
  let cut : ContDiffBump (0 : ℝ) :=
    { rIn := (r / 8) ^ 2
      rOut := (r / 4) ^ 2
      rIn_pos := by positivity
      rIn_lt_rOut := by nlinarith }
  let bump : 𝓢(E2, ℂ) := radialBumpSchwartz2 cut
  have hbump_apply (y : E2) : bump y = ((cut (‖y‖ ^ 2) : ℝ) : ℂ) := rfl
  have hbump_zero (y : E2) (hy : r / 4 ≤ ‖y‖) : bump y = 0 := by
    rw [hbump_apply, Complex.ofReal_eq_zero]
    apply cut.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖y‖)]
    exact pow_le_pow_left₀ (by positivity) hy 2
  have hbump_even (y : E2) : bump (-y) = bump y := by simp [hbump_apply]
  have hbump_fourier_im (x : E2) : ((𝓕 bump) x).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
    conv_rhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [smul_eq_mul, hbump_apply, norm_neg, inner_neg_left,
      map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
    simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]
  have hbump_mass_pos : 0 < ∫ y : E2, (bump y).re := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E2))
      (Complex.continuous_re.comp bump.continuous) (bump.integrable (μ := volume)).re
      (fun y => by change 0 ≤ (bump y).re; rw [hbump_apply, Complex.ofReal_re]; exact cut.nonneg) ?_
    have h0 : cut 0 = 1 := cut.one_of_mem_closedBall (Metric.mem_closedBall_self cut.rIn_pos.le)
    change (bump 0).re ≠ 0; simp [hbump_apply, h0]
  let sqBump : 𝓢(E2, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bump bump
  have hsq_supp : tsupport sqBump ⊆ Metric.closedBall (0 : E2) (r / 2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hxnorm
    change sqBump x ≠ 0 at hx
    apply hx
    unfold sqBump
    rw [SchwartzMap.convolution_apply]
    change (∫ y : E2, bump y * bump (x - y)) = 0
    have hzero : ∀ y : E2, bump y * bump (x - y) = 0 := fun y => by
      by_cases hy : r / 4 ≤ ‖y‖
      · rw [hbump_zero y hy, zero_mul]
      · have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
        rw [hbump_zero (x - y) (by linarith), mul_zero]
    simp only [hzero, integral_zero]
  have hsq_compact : HasCompactSupport sqBump := by
    rw [HasCompactSupport]
    exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E2) (r / 2))
      (isClosed_tsupport _) hsq_supp
  have hsq0_val : sqBump 0 = ((∫ y : E2, (bump y).re ^ 2 : ℝ) : ℂ) := by
    unfold sqBump
    rw [SchwartzMap.convolution_apply]
    change (∫ y : E2, bump y * bump (0 - y)) = _
    have hfun : (fun y : E2 => bump y * bump (0 - y)) =
        fun y : E2 => Complex.ofRealCLM ((bump y).re ^ 2) := by
      ext y
      rw [zero_sub, hbump_even, hbump_apply]
      change (((cut (‖y‖ ^ 2) : ℝ) : ℂ) * ((cut (‖y‖ ^ 2) : ℝ) : ℂ)) =
        ((((cut (‖y‖ ^ 2) : ℝ) ^ 2 : ℝ) : ℂ))
      push_cast; ring
    have hint_sq : Integrable (fun y : E2 => (bump y).re ^ 2) := by
      have hbd : ∀ y : E2, ‖(bump y).re ^ 2‖ ≤ 1 * ‖(bump y).re‖ := fun y => by
        rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs, one_mul, sq, ← abs_mul_abs_self]
        have hle : |(bump y).re| ≤ 1 := by
          rw [hbump_apply, Complex.ofReal_re, abs_of_nonneg cut.nonneg]
          exact cut.le_one
        exact mul_le_of_le_one_left (abs_nonneg _) hle
      exact ((bump.integrable (μ := volume)).re.norm.const_mul 1).mono'
        ((Complex.continuous_re.comp bump.continuous).pow 2).aestronglyMeasurable
        (Eventually.of_forall hbd)
    rw [hfun]
    exact Complex.ofRealCLM.integral_comp_comm hint_sq
  let c0 : ℝ := ∫ y : E2, (bump y).re ^ 2
  have hc0_pos : 0 < c0 := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : E2))
      ((Complex.continuous_re.comp bump.continuous).pow 2) ?_ (fun y => sq_nonneg _) ?_
    · have hbd : ∀ y : E2, ‖(bump y).re ^ 2‖ ≤ 1 * ‖(bump y).re‖ := fun y => by
        rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs, one_mul, sq, ← abs_mul_abs_self]
        have hle : |(bump y).re| ≤ 1 := by
          rw [hbump_apply, Complex.ofReal_re, abs_of_nonneg cut.nonneg]
          exact cut.le_one
        exact mul_le_of_le_one_left (abs_nonneg _) hle
      exact ((bump.integrable (μ := volume)).re.norm.const_mul 1).mono'
        ((Complex.continuous_re.comp bump.continuous).pow 2).aestronglyMeasurable
        (Eventually.of_forall hbd)
    · have h0 : cut 0 = 1 := cut.one_of_mem_closedBall (Metric.mem_closedBall_self cut.rIn_pos.le)
      change (bump 0).re ^ 2 ≠ 0; simp [hbump_apply, h0]
  let φ : 𝓢(E2, ℂ) := (c0⁻¹ : ℝ) • sqBump
  have hφ_fourier (x : E2) : (𝓕 φ) x = ((c0⁻¹ * ((𝓕 bump) x).re ^ 2 : ℝ) : ℂ) := by
    have hsmul : (𝓕 φ) = (c0⁻¹ : ℝ) • (𝓕 sqBump) :=
      (SchwartzMap.fourierTransformCLM ℂ).map_smul (c0⁻¹ : ℝ) sqBump
    rw [hsmul, smul_apply]
    unfold sqBump
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    change (c0⁻¹ : ℝ) • ((𝓕 bump) x * (𝓕 bump) x) = _
    rw [Complex.real_smul]
    apply Complex.ext
    · simp [Complex.mul_re, hbump_fourier_im x, sq]
    · simp [Complex.mul_im, hbump_fourier_im x, -Complex.ofReal_pow]
  refine ⟨φ, hsq_compact.smul_left,
    (tsupport_smul_subset_right (fun _ : E2 => (c0⁻¹ : ℝ)) sqBump).trans
      (hsq_supp.trans (Metric.closedBall_subset_ball (by linarith))), ?_, ?_, ?_⟩
  · change (c0⁻¹ : ℝ) • sqBump 0 = 1
    rw [hsq0_val, Complex.real_smul]
    exact_mod_cast inv_mul_cancel₀ hc0_pos.ne'
  · intro x
    rw [hφ_fourier x]
    exact ⟨rfl, mul_nonneg (inv_nonneg.mpr hc0_pos.le) (sq_nonneg _)⟩
  · rw [hφ_fourier 0, Complex.ofReal_re]
    have hf0 : ((𝓕 bump) 0).re = ∫ y : E2, (bump y).re := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_smul]
      exact (ContinuousLinearMap.integral_comp_comm Complex.reCLM
        (bump.integrable (μ := volume))).symm
    rw [hf0]
    exact mul_pos (inv_pos.mpr hc0_pos) (sq_pos_of_pos hbump_mass_pos)

/-- Sequential compactness of `O(4)`: every sequence of orthogonal linear isometries on `E4`
has a strongly convergent subsequence. -/
theorem O4_compact_subseq (O : ℕ → (E4 ≃ₗᵢ[ℝ] E4)) :
    ∃ (s : ℕ → ℕ) (O_lim : E4 ≃ₗᵢ[ℝ] E4),
      StrictMono s ∧ ∀ x : E4, Tendsto (fun k => O (s k) x) atTop (𝓝 (O_lim x)) := by
  let e_vec (j : Fin 4) : E4 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he_norm (j : Fin 4) : ‖e_vec j‖ = 1 := by
    have hsq : ‖e_vec j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e_vec, Pi.single_apply]
    nlinarith [norm_nonneg (e_vec j)]
  let M : ℕ → (Fin 4 × Fin 4 → ℝ) := fun k ij => (O k (e_vec ij.2)) ij.1
  let K : Set (Fin 4 × Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hM_mem (k : ℕ) : M k ∈ K := by
    intro ij _
    have hnorm : ‖O k (e_vec ij.2)‖ = 1 := by rw [(O k).norm_map, he_norm]
    have hle : |M k ij| ≤ 1 := by
      simpa [M, Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le (O k (e_vec ij.2)) ij.1
    exact abs_le.mp hle
  obtain ⟨A, _, s, hs, ht⟩ := hK.tendsto_subseq hM_mem
  let L : E4 →ₗ[ℝ] E4 :=
    { toFun := fun x => WithLp.toLp 2 fun i => ∑ j : Fin 4, A (i, j) * x j
      map_add' := fun x y => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext i; simp [Finset.mul_sum]; congr 1; ext j; ring }
  have hlim_vec (x : E4) : Tendsto (fun k => O (s k) x) atTop (𝓝 (L x)) := by
    have hcoord (i : Fin 4) : Tendsto (fun k => (O (s k) x) i) atTop (𝓝 ((L x) i)) := by
      have hexp (k : ℕ) : (O (s k) x) i = ∑ j : Fin 4, M (s k) (i, j) * x j := by
        have hx : x = ∑ j : Fin 4, x j • e_vec j := by
          ext m; simp [e_vec, Pi.single_apply]
        conv_lhs => rw [hx, map_sum]
        simp [M, map_smul, mul_comm]
      simp_rw [hexp]
      change Tendsto (fun k => ∑ j : Fin 4, M (s k) (i, j) * x j) atTop
        (𝓝 (∑ j : Fin 4, A (i, j) * x j))
      refine tendsto_finsetSum (f := fun j k => M (s k) (i, j) * x j) Finset.univ fun j _ => ?_
      exact (tendsto_pi_nhds.mp ht (i, j)).mul_const (x j)
    have hpi : Tendsto (fun k => WithLp.ofLp (O (s k) x)) atTop (𝓝 (WithLp.ofLp (L x))) :=
      tendsto_pi_nhds.mpr hcoord
    exact ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous.tendsto _).comp hpi
  have hnorm_L (x : E4) : ‖L x‖ = ‖x‖ := by
    have ht_norm := (hlim_vec x).norm
    have hconst : (fun k => ‖O (s k) x‖) = fun _ => ‖x‖ := funext fun k => (O (s k)).norm_map x
    rw [hconst] at ht_norm
    exact tendsto_nhds_unique ht_norm tendsto_const_nhds
  have hinj : Function.Injective L := by
    intro x y hxy
    have h0 : ‖L (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hnorm_L] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp hinj
  let O_lim : E4 ≃ₗᵢ[ℝ] E4 :=
    { toLinearEquiv := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
      norm_map' := hnorm_L }
  exact ⟨s, O_lim, hs, hlim_vec⟩

private def d4Roots : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-1 : ℤ) 1).filter fun z =>
    ∑ i : Fin 4, z i ^ 2 = 2

private theorem d4Roots_card : d4Roots.card = 24 := by decide

private theorem d4Roots_mem_D4 (z : Fin 4 → ℤ) (hz : z ∈ d4Roots) : intVec z ∈ D4 := by
  have hsq : ∑ i : Fin 4, z i ^ 2 = 2 := (Finset.mem_filter.mp hz).2
  refine ⟨z, fun _ => rfl, ?_⟩
  have hpar : Even (∑ i : Fin 4, z i ^ 2) := by rw [hsq]; exact ⟨1, rfl⟩
  have hdiff : Even ((∑ i : Fin 4, z i ^ 2) - (∑ i : Fin 4, z i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun i _ => ?_
    have hmod : Even (z i * (z i - 1)) := Int.even_mul_pred_self (z i)
    simpa [sq, mul_sub, mul_one] using hmod
  obtain ⟨a, ha⟩ := hpar
  obtain ⟨b, hb⟩ := hdiff
  exact ⟨a - b, by omega⟩

private theorem d4Roots_norm_sq (z : Fin 4 → ℤ) (hz : z ∈ d4Roots) : ‖intVec z‖ ^ 2 = 2 := by
  have hsq : ∑ i : Fin 4, z i ^ 2 = 2 := (Finset.mem_filter.mp hz).2
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∀ i : Fin 4, ‖(intVec z) i‖ ^ 2 = ((z i ^ 2 : ℤ) : ℝ) := fun i => by
    simp [intVec, Real.norm_eq_abs, sq_abs]
  simp_rw [h1, ← Int.cast_sum, hsq]
  norm_num

private theorem d4Roots_ne_zero (z : Fin 4 → ℤ) (hz : z ∈ d4Roots) : intVec z ≠ 0 := by
  intro h0
  have hsq := d4Roots_norm_sq z hz
  rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
  norm_num at hsq

private theorem D4_dist_sq_ge_two {u v : D4} (huv : u ≠ v) :
    2 ≤ dist (u : E4) (v : E4) ^ 2 := by
  obtain ⟨zu, hzu, heu⟩ := u.property
  obtain ⟨zv, hzv, hev⟩ := v.property
  let d : Fin 4 → ℤ := fun i => zu i - zv i
  have hne : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    apply huv
    apply Subtype.ext
    ext i
    rw [hzu i, hzv i]
    have hi : zu i = zv i := sub_eq_zero.mp (h i)
    rw [hi]
  have heven : Even (∑ i : Fin 4, d i) := by
    have hsub : (∑ i : Fin 4, d i) = (∑ i : Fin 4, zu i) - (∑ i : Fin 4, zv i) := by
      simp [d, Finset.sum_sub_distrib]
    rw [hsub]
    obtain ⟨a, ha⟩ := heu; obtain ⟨b, hb⟩ := hev
    exact ⟨a - b, by omega⟩
  have hsq_even : Even (∑ i : Fin 4, d i ^ 2) := by
    have hdiff : Even ((∑ i : Fin 4, d i ^ 2) - (∑ i : Fin 4, d i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.even_sum _ fun i _ => ?_
      simpa [sq, mul_sub, mul_one] using Int.even_mul_pred_self (d i)
    obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hdiff
    exact ⟨a + b, by omega⟩
  have hsq_pos : 0 < ∑ i : Fin 4, d i ^ 2 := by
    obtain ⟨i0, hi0⟩ := hne
    have hpos : 0 < d i0 ^ 2 := sq_pos_of_ne_zero hi0
    have hge : d i0 ^ 2 ≤ ∑ i : Fin 4, d i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (d i)) (Finset.mem_univ i0)
    linarith
  have hsq_ge2 : (2 : ℤ) ≤ ∑ i : Fin 4, d i ^ 2 := by
    obtain ⟨k, hk⟩ := hsq_even; omega
  have hdist : dist (u : E4) (v : E4) ^ 2 = ((∑ i : Fin 4, d i ^ 2 : ℤ) : ℝ) := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    have h1 : ∀ i : Fin 4, ‖((u : E4) - (v : E4)) i‖ ^ 2 = ((d i ^ 2 : ℤ) : ℝ) := fun i => by
      simp [d, hzu i, hzv i, Real.norm_eq_abs, sq_abs]
    simp_rw [h1, Int.cast_sum]
  rw [hdist]
  exact_mod_cast hsq_ge2

private theorem D4_add_mem {u v : E4} (hu : u ∈ D4) (hv : v ∈ D4) : u + v ∈ D4 := by
  obtain ⟨zu, hzu, ⟨a, ha⟩⟩ := hu
  obtain ⟨zv, hzv, ⟨b, hb⟩⟩ := hv
  refine ⟨fun i => zu i + zv i, fun i => by simp [hzu i, hzv i], ⟨a + b, ?_⟩⟩
  rw [Finset.sum_add_distrib, ha, hb]; ring

/-- **One-ball rigidity bridge**: if `X` is translation-bounded with `UnitGap`, and a sequence of
translates of `X` converges vaguely to a `Rigid` configuration `Y`, then `X` itself is `Rigid`. -/
theorem rigid_of_vague_translate_rigid
    (hBall : OneBallRigidity)
    {X Y : Config} {t : ℕ → E4}
    (hb : X.TranslationBounded) (hg : X.UnitGap)
    (hv : Config.Vague (fun k => X.translate (t k)) Y)
    (hr : Y.Rigid) : X.Rigid := by
  obtain ⟨e, r, he, hrpos, hOneBall⟩ := hBall
  obtain ⟨g, eqv, heqv⟩ := hr
  -- Every pair of distinct sites of `Y` has `dist ≥ √2`, and every site of `Y` has 24 neighbors at `dist = √2`.
  have hY_sep : ∀ i j : Y.Site, i ≠ j → Real.sqrt 2 ≤ dist (Y.pos i) (Y.pos j) := by
    intro i j hij
    rw [heqv i, heqv j, g.dist_eq]
    have h2 : 2 ≤ dist (eqv i : E4) (eqv j : E4) ^ 2 :=
      D4_dist_sq_ge_two (fun h => hij (eqv.injective h))
    exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, h2⟩
  have hY_neigh (i : Y.Site) : ∃ F : Finset Y.Site, F.card = 24 ∧ i ∉ F ∧
      ∀ j ∈ F, dist (Y.pos i) (Y.pos j) = Real.sqrt 2 := by
    let mapZ : (Fin 4 → ℤ) → Y.Site := fun z =>
      if hz : z ∈ d4Roots then
        eqv.symm ⟨(eqv i : E4) + intVec z, D4_add_mem (eqv i).property (d4Roots_mem_D4 z hz)⟩
      else i
    have hinj : Set.InjOn mapZ (d4Roots : Set (Fin 4 → ℤ)) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hz1' : z₁ ∈ d4Roots := hz₁
      have hz2' : z₂ ∈ d4Roots := hz₂
      simp only [mapZ, dite_eq_left hz1', dite_eq_left hz2'] at hEq
      have hval := congrArg (fun s : Y.Site => (eqv s : E4)) hEq
      simp only [Equiv.apply_symm_apply] at hval
      have hint : intVec z₁ = intVec z₂ := add_left_cancel hval
      ext m
      have hm : ((z₁ m : ℝ) = (z₂ m : ℝ)) := congrArg (fun v : E4 => v m) hint
      exact_mod_cast hm
    refine ⟨d4Roots.image mapZ, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, d4Roots_card]
    · intro hmem
      obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp hmem
      simp only [mapZ, dite_eq_left hz] at hEq
      have hval := congrArg (fun s : Y.Site => (eqv s : E4)) hEq
      simp only [Equiv.apply_symm_apply] at hval
      have h0 : intVec z = 0 := by
        have := congrArg (fun v : E4 => v - (eqv i : E4)) hval
        simpa using this
      exact d4Roots_ne_zero z hz h0
    · intro j hj
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
      simp only [mapZ, dite_eq_left hz, heqv, Equiv.apply_symm_apply, g.dist_eq]
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
      have hsq := d4Roots_norm_sq z hz
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_nonneg (intVec z),
        Real.sqrt_nonneg 2]
  -- Choose a small radius `δ > 0` isolating every site of `Y` in `B_{r + 3}(0)` and giving `±e` slack.
  let δ : ℝ := min (1 / 4) (e / 20)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ e / 20 := min_le_right _ _
  let S : Finset Y.Site := Y.window (r + 3)
  -- For each `i ∈ S`, build a bump `φ_i` supported in `B_δ(Y.pos i)` with `φ_i = 1` on `closedBall (Y.pos i) (δ/2)`.
  let bumpAt (y : E4) (x : E4) : ℝ := max 0 (min 1 (2 - 2 * dist x y / δ))
  have hbump_cont (y : E4) : Continuous (bumpAt y) :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul (continuous_id.dist continuous_const)).div_const δ)))
  have hbump_supp (y : E4) : HasCompactSupport (bumpAt y) := by
    refine HasCompactSupport.intro (isCompact_closedBall y δ) fun x hx => ?_
    rw [Metric.mem_closedBall] at hx
    have hgt : δ < dist x y := lt_of_not_ge hx
    have hle0 : 2 - 2 * dist x y / δ ≤ 0 := by
      have : 2 < 2 * dist x y / δ := by rw [lt_div_iff₀ hδ_pos]; linarith
      linarith
    exact max_eq_left ((min_le_right _ _).trans hle0)
  have hbump_nonneg (y x : E4) : 0 ≤ bumpAt y x := le_max_left 0 _
  have hbump_le1 (y x : E4) : bumpAt y x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
  have hbump_zero (y x : E4) (hx : δ ≤ dist x y) : bumpAt y x = 0 := by
    have : 2 - 2 * dist x y / δ ≤ 0 := by
      have : 2 ≤ 2 * dist x y / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      linarith
    exact max_eq_left ((min_le_right _ _).trans this)
  have hbump_one (y x : E4) (hx : dist x y ≤ δ / 2) : bumpAt y x = 1 := by
    have : 1 ≤ 2 - 2 * dist x y / δ := by
      have : 2 * dist x y / δ ≤ 1 := by rw [div_le_iff₀ hδ_pos]; linarith
      linarith
    dsimp only [bumpAt]; rw [min_eq_left this, max_eq_right zero_le_one]
  -- Also build an outer cutoff `ψ` covering `closedBall 0 (r + 2)` minus the `δ/2`-balls around `S`.
  let coverBall (x : E4) : ℝ := max 0 (min 1 (r + 3 - ‖x‖))
  let ψ (x : E4) : ℝ := max 0 (coverBall x - ∑ i ∈ S, bumpAt (Y.pos i) x)
  have hψ_cont : Continuous ψ := by
    have hsum_cont : Continuous (fun x : E4 => ∑ i ∈ S, bumpAt (Y.pos i) x) :=
      continuous_finsetSum S fun i _ => hbump_cont (Y.pos i)
    exact continuous_const.max
      ((continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))).sub hsum_cont)
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 3)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h0 : coverBall x = 0 :=
      max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (lt_of_not_ge hx).le))
    have hsum : 0 ≤ ∑ i ∈ S, bumpAt (Y.pos i) x := Finset.sum_nonneg fun i _ => hbump_nonneg _ _
    exact max_eq_left (by linarith)
  have hψ_nonneg (x : E4) : 0 ≤ ψ x := le_max_left 0 _
  have hψ_Y_zero : (∑' j : Y.Site, ψ (Y.pos j)) = 0 := by
    have h0 : ∀ j : Y.Site, ψ (Y.pos j) = 0 := fun j => by
      by_cases hj : j ∈ S
      · have h1 : bumpAt (Y.pos j) (Y.pos j) = 1 := hbump_one _ _ (by simp; linarith)
        have hge1 : 1 ≤ ∑ i ∈ S, bumpAt (Y.pos i) (Y.pos j) := by
          rw [← h1]
          exact Finset.single_le_sum (f := fun i => bumpAt (Y.pos i) (Y.pos j))
            (fun i _ => hbump_nonneg _ _) hj
        have hle1 : coverBall (Y.pos j) ≤ 1 := max_le zero_le_one (min_le_left 1 _)
        exact max_eq_left (by linarith)
      · have hge : r + 3 ≤ ‖Y.pos j‖ := le_of_not_gt fun hlt => hj (Config.mem_window.mpr hlt)
        have h0 : coverBall (Y.pos j) = 0 :=
          max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hge))
        have hsum : 0 ≤ ∑ i ∈ S, bumpAt (Y.pos i) (Y.pos j) := Finset.sum_nonneg fun i _ => hbump_nonneg _ _
        exact max_eq_left (by linarith)
    simp only [h0, tsum_zero]
  -- For each `i ∈ S`, `∑' j, bumpAt (Y.pos i) (Y.pos j) = 1`.
  have hbump_Y_one (i : Y.Site) : (∑' j : Y.Site, bumpAt (Y.pos i) (Y.pos j)) = 1 := by
    rw [tsum_eq_single i]
    · exact hbump_one _ _ (by simp; linarith)
    · intro j hji
      apply hbump_zero
      have hsep := hY_sep j i hji
      have h2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
  -- Use vague convergence to pick one large `k` where every `bumpAt (Y.pos i)` sums in `(1/2, 3/2)`
  -- and `ψ` sums `< 1/2` (forcing every site in `B_{r+2}(0)` to fall inside `B_δ(Y.pos i)` for some `i ∈ S`,
  -- and each `B_δ(Y.pos i)` to contain at least one site, in fact at most one in `B_{δ/2}`).
  -- Even cleaner: take `bumpSmall` of radius `δ/2` AND `bumpAt` of radius `δ`!
  let bumpSmall (y : E4) (x : E4) : ℝ := max 0 (min 1 (2 - 4 * dist x y / δ))
  have hsmall_cont (y : E4) : Continuous (bumpSmall y) :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul (continuous_id.dist continuous_const)).div_const δ)))
  have hsmall_supp (y : E4) : HasCompactSupport (bumpSmall y) := by
    refine HasCompactSupport.intro (isCompact_closedBall y (δ / 2)) fun x hx => ?_
    rw [Metric.mem_closedBall] at hx
    have hgt : δ / 2 < dist x y := lt_of_not_ge hx
    have hle0 : 2 - 4 * dist x y / δ ≤ 0 := by
      have : 2 < 4 * dist x y / δ := by rw [lt_div_iff₀ hδ_pos]; linarith
      linarith
    exact max_eq_left ((min_le_right _ _).trans hle0)
  have hsmall_zero (y x : E4) (hx : δ / 2 ≤ dist x y) : bumpSmall y x = 0 := by
    have : 2 - 4 * dist x y / δ ≤ 0 := by
      have : 2 ≤ 4 * dist x y / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      linarith
    exact max_eq_left ((min_le_right _ _).trans this)
  have hsmall_Y_one (i : Y.Site) : (∑' j : Y.Site, bumpSmall (Y.pos i) (Y.pos j)) = 1 := by
    rw [tsum_eq_single i]
    · dsimp only [bumpSmall]; simp
    · intro j hji
      apply hsmall_zero
      have hsep := hY_sep j i hji
      have h2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
  have hev_psi : ∀ᶠ k in atTop, (∑' u : (X.translate (t k)).Site, ψ ((X.translate (t k)).pos u)) < 1 / 2 := by
    have hlim := hv ψ hψ_cont hψ_supp
    rw [hψ_Y_zero] at hlim
    exact hlim.eventually_lt tendsto_const_nhds (by norm_num)
  have hev_big : ∀ᶠ k in atTop, ∀ i ∈ S,
      (∑' u : (X.translate (t k)).Site, bumpAt (Y.pos i) ((X.translate (t k)).pos u)) < 3 / 2 := by
    rw [eventually_all_finset]
    intro i _
    have hlim := hv (bumpAt (Y.pos i)) (hbump_cont (Y.pos i)) (hbump_supp (Y.pos i))
    rw [hbump_Y_one i] at hlim
    exact hlim.eventually_lt tendsto_const_nhds (by norm_num)
  have hev_small : ∀ᶠ k in atTop, ∀ i ∈ S,
      (1 / 2 : ℝ) < ∑' u : (X.translate (t k)).Site, bumpSmall (Y.pos i) ((X.translate (t k)).pos u) := by
    rw [eventually_all_finset]
    intro i _
    have hlim := hv (bumpSmall (Y.pos i)) (hsmall_cont (Y.pos i)) (hsmall_supp (Y.pos i))
    rw [hsmall_Y_one i] at hlim
    exact tendsto_const_nhds.eventually_lt hlim (by norm_num)
  obtain ⟨k, hk_psi, hk_big, hk_small⟩ := (hev_psi.and (hev_big.and hev_small)).exists
  let W : Config := X.translate (t k)
  -- Helper: for every `i ∈ S`, there is a UNIQUE site `u` of `W` with `dist (W.pos u) (Y.pos i) < δ / 2`,
  -- and NO second site of `W` within `δ / 2`!
  have hW_ball_ex (i : Y.Site) (hi : i ∈ S) : ∃ u : W.Site, dist (W.pos u) (Y.pos i) < δ / 2 := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑' u : W.Site, bumpSmall (Y.pos i) (W.pos u)) = 0 := by
      have hz : ∀ u : W.Site, bumpSmall (Y.pos i) (W.pos u) = 0 := fun u => hsmall_zero _ _ (hnone u)
      simp only [hz, tsum_zero]
    linarith [hk_small i hi]
  have hW_ball_uniq (i : Y.Site) (hi : i ∈ S) (u v : W.Site)
      (hu : dist (W.pos u) (Y.pos i) ≤ δ / 2) (hv' : dist (W.pos v) (Y.pos i) ≤ δ / 2) : u = v := by
    by_contra huv
    have hsum_ge2 : (2 : ℝ) ≤ ∑' w : W.Site, bumpAt (Y.pos i) (W.pos w) := by
      have hfin : Summable (fun w : W.Site => bumpAt (Y.pos i) (W.pos w)) := by
        refine summable_of_ne_finset_zero (s := W.window (‖Y.pos i‖ + δ + 1)) fun w hw => ?_
        apply hbump_zero
        have hge : ‖Y.pos i‖ + δ + 1 ≤ ‖W.pos w‖ := le_of_not_gt fun hlt => hw (Config.mem_window.mpr hlt)
        have htri := norm_sub_norm_le (W.pos w) (Y.pos i)
        rw [← dist_eq_norm] at htri
        linarith
      have hpair : (∑ w ∈ ({u, v} : Finset W.Site), bumpAt (Y.pos i) (W.pos w)) ≤
          ∑' w : W.Site, bumpAt (Y.pos i) (W.pos w) :=
        hfin.sum_le_tsum {u, v} (fun w _ => hbump_nonneg _ _)
      rw [Finset.sum_pair huv, hbump_one _ _ hu, hbump_one _ _ hv'] at hpair
      linarith
    linarith [hk_big i hi]
  -- Every site `u` of `W` inside `B_{r+2}(0)` lies within `δ` of some `i ∈ S`, and in fact within `δ/2`?
  -- Wait: `ψ x ≥ 1 - ∑ bumpAt` on `B_{r+2}(0)`, so `∑ bumpAt(Y.pos i, W.pos u) > 1/2`, which implies
  -- `dist (W.pos u) (Y.pos i) < δ` for some `i ∈ S`, AND wait — if `u` is in `B_δ(Y.pos i)` AND there's already
  -- a site `u0` in `B_{δ/2}(Y.pos i)`, could `u ≠ u0` have `δ/2 < dist (W.pos u) (Y.pos i) < δ`?
  -- CHECK! If `bumpAt (Y.pos i) (W.pos u) ≥ 1/2`, then `bumpAt(u0) + bumpAt(u) ≥ 1 + 1/2 = 3/2`, contradicting `hk_big < 3/2`!!
  -- WHOA!! Because `bumpAt(u0) = 1` and `∑ bumpAt(Y.pos i, W.pos w) < 3/2`, ANY OTHER `u ≠ u0` has `bumpAt < 1/2`!
  -- And since distinct `B_δ(Y.pos i)` are disjoint (`2δ ≤ 1/2 < √2`), at `W.pos u` AT MOST ONE `i ∈ S` has `bumpAt > 0`!
  -- So if `u ≠ u0`, then `∑_{i ∈ S} bumpAt(Y.pos i, W.pos u) < 1/2`, hence `ψ (W.pos u) > 1 - 1/2 = 1/2`, contradicting `hk_psi < 1/2`!!
  -- PURE GENIUS!! ZERO EXTRA BUMPS NEEDED!!
  have hW_match (u : W.Site) (hu : ‖W.pos u‖ < r + 2) :
      ∃ i ∈ S, dist (W.pos u) (Y.pos i) ≤ δ / 2 := by
    have hcov1 : coverBall (W.pos u) = 1 := by
      dsimp only [coverBall]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hsum_gt : (1 / 2 : ℝ) < ∑ i ∈ S, bumpAt (Y.pos i) (W.pos u) := by
      by_contra hle; push Not at hle
      have hψu : (1 / 2 : ℝ) ≤ ψ (W.pos u) := by
        dsimp only [ψ]; rw [hcov1]; exact le_max_of_le_right (by linarith)
      have hfin : Summable (fun w : W.Site => ψ (W.pos w)) :=
        summable_of_ne_finset_zero (s := W.window (r + 3)) fun w hw => by
          have hge : r + 3 ≤ ‖W.pos w‖ := le_of_not_gt fun hlt => hw (Config.mem_window.mpr hlt)
          have h0 : coverBall (W.pos w) = 0 :=
            max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hge))
          have hsn : 0 ≤ ∑ i ∈ S, bumpAt (Y.pos i) (W.pos w) := Finset.sum_nonneg fun i _ => hbump_nonneg _ _
          exact max_eq_left (by linarith)
      have hle_tot : ψ (W.pos u) ≤ ∑' w : W.Site, ψ (W.pos w) :=
        hfin.le_tsum u (fun w _ => hψ_nonneg _)
      linarith
    -- Since balls `B_δ(Y.pos i)` are pairwise disjoint, at most one `i ∈ S` has `bumpAt > 0`.
    have hex_pos : ∃ i ∈ S, 0 < bumpAt (Y.pos i) (W.pos u) := by
      by_contra hall; push Not at hall
      have h0 : ∑ i ∈ S, bumpAt (Y.pos i) (W.pos u) ≤ 0 := Finset.sum_nonpos hall
      linarith
    obtain ⟨i0, hi0, hpos0⟩ := hex_pos
    have hdist0 : dist (W.pos u) (Y.pos i0) < δ := by
      by_contra hge; push Not at hge
      linarith [hbump_zero (Y.pos i0) (W.pos u) hge]
    have hother_zero : ∀ j ∈ S, j ≠ i0 → bumpAt (Y.pos j) (W.pos u) = 0 := by
      intro j _ hji
      apply hbump_zero
      have hsep := hY_sep j i0 hji
      have htri := dist_triangle (Y.pos j) (W.pos u) (Y.pos i0)
      rw [dist_comm (Y.pos j) (W.pos u)] at htri
      have h2 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hsum_eq : (∑ i ∈ S, bumpAt (Y.pos i) (W.pos u)) = bumpAt (Y.pos i0) (W.pos u) :=
      Finset.sum_eq_single i0 (fun j hj hne => hother_zero j hj hne) (fun h => absurd hi0 h)
    rw [hsum_eq] at hsum_gt
    -- Now compare `u` with `u0` from `hW_ball_ex i0 hi0`!
    obtain ⟨u0, hu0⟩ := hW_ball_ex i0 hi0
    by_cases heq : u = u0
    · exact ⟨i0, hi0, heq ▸ hu0.le⟩
    · exfalso
      have hfin : Summable (fun w : W.Site => bumpAt (Y.pos i0) (W.pos w)) := by
        refine summable_of_ne_finset_zero (s := W.window (‖Y.pos i0‖ + δ + 1)) fun w hw => ?_
        apply hbump_zero
        have hge : ‖Y.pos i0‖ + δ + 1 ≤ ‖W.pos w‖ := le_of_not_gt fun hlt => hw (Config.mem_window.mpr hlt)
        have htri := norm_sub_norm_le (W.pos w) (Y.pos i0)
        rw [← dist_eq_norm] at htri; linarith
      have hpair : (∑ w ∈ ({u, u0} : Finset W.Site), bumpAt (Y.pos i0) (W.pos w)) ≤
          ∑' w : W.Site, bumpAt (Y.pos i0) (W.pos w) :=
        hfin.sum_le_tsum {u, u0} (fun w _ => hbump_nonneg _ _)
      rw [Finset.sum_pair heq, hbump_one _ _ hu0.le] at hpair
      linarith [hk_big i0 hi0]
  -- Now prove `Window W e r 0`!
  have hWin : Window W e r 0 := by
    intro u hu
    rw [dist_zero_right] at hu
    obtain ⟨i0, hi0, hdu0⟩ := hW_match u (by linarith)
    constructor
    · intro v hvu
      by_cases hv_in : ‖W.pos v‖ < r + 2
      · obtain ⟨j0, hj0, hdv0⟩ := hW_match v hv_in
        have hji : j0 ≠ i0 := by
          intro hEq; subst hEq
          exact hvu (hW_ball_uniq j0 hj0 v u hdv0 hdu0)
        have hsep := hY_sep i0 j0 hji.symm
        have htri1 := dist_triangle (Y.pos i0) (W.pos u) (W.pos v)
        have htri2 := dist_triangle (Y.pos i0) (W.pos v) (Y.pos j0)
        rw [dist_comm (Y.pos i0) (W.pos u)] at htri1
        have hd_ge : Real.sqrt 2 - δ ≤ dist (W.pos u) (W.pos v) := by linarith
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hpos : 0 ≤ Real.sqrt 2 - δ := by
          have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          linarith
        nlinarith [sq_nonneg δ]
      · push Not at hv_in
        have htri := norm_sub_norm_le (W.pos v) (W.pos u)
        rw [← dist_eq_norm, dist_comm] at htri
        have hge2 : 2 ≤ dist (W.pos u) (W.pos v) := by linarith
        nlinarith
    · obtain ⟨FY, hFY_card, hi0_nmem, hFY_dist⟩ := hY_neigh i0
      have hFY_in_S : ∀ j ∈ FY, j ∈ S := by
        intro j hj
        rw [Config.mem_window]
        have htri := dist_triangle (Y.pos j) (Y.pos i0) (0 : E4)
        simp only [dist_zero_right] at htri
        have hdu_tri := dist_triangle (Y.pos i0) (W.pos u) (0 : E4)
        simp only [dist_zero_right] at hdu_tri
        rw [dist_comm (Y.pos i0) (W.pos u)] at hdu_tri
        have hrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hdist_ji : dist (Y.pos j) (Y.pos i0) = Real.sqrt 2 := by
          rw [dist_comm]; exact hFY_dist j hj
        linarith
      let pickW (j : Y.Site) : W.Site :=
        if hj : j ∈ S then (hW_ball_ex j hj).choose else u
      have hpick_dist (j : Y.Site) (hj : j ∈ S) :
          dist (W.pos (pickW j)) (Y.pos j) ≤ δ / 2 := by
        simp only [pickW, dite_eq_left hj]
        exact (hW_ball_ex j hj).choose_spec.le
      have hpick_inj : Set.InjOn pickW (FY : Set Y.Site) := by
        intro j₁ hj₁ j₂ hj₂ hEq
        by_contra hne
        have hsep := hY_sep j₁ j₂ hne
        have h1 := hpick_dist j₁ (hFY_in_S j₁ hj₁)
        have h2 := hpick_dist j₂ (hFY_in_S j₂ hj₂)
        rw [hEq] at h1
        have htri := dist_triangle (Y.pos j₁) (W.pos (pickW j₂)) (Y.pos j₂)
        rw [dist_comm (Y.pos j₁) (W.pos (pickW j₂))] at htri
        have hrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      refine ⟨FY.image pickW, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn hpick_inj, hFY_card]
      · intro hmem
        obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp hmem
        have h1 := hpick_dist j (hFY_in_S j hj)
        rw [hEq] at h1
        have hji : j ≠ i0 := fun h => hi0_nmem (h ▸ hj)
        have hsep := hY_sep j i0 hji
        have htri := dist_triangle (Y.pos j) (W.pos u) (Y.pos i0)
        rw [dist_comm (Y.pos j) (W.pos u)] at htri
        have hrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      · intro v hv_mem
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv_mem
        have h1 := hpick_dist j (hFY_in_S j hj)
        have h2 := hFY_dist j hj
        have htri1 := dist_triangle (W.pos u) (Y.pos i0) (W.pos (pickW j))
        have htri2 := dist_triangle (Y.pos i0) (Y.pos j) (W.pos (pickW j))
        rw [dist_comm (Y.pos j) (W.pos (pickW j))] at htri2
        have hle : dist (W.pos u) (W.pos (pickW j)) ≤ Real.sqrt 2 + δ := by linarith
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [dist_nonneg (x := W.pos u) (y := W.pos (pickW j))]
  -- Convert `Window (X.translate (t k)) e r 0` to `Window X e r (-t k)` and invoke `OneBallRigidity`!
  have hWinX : Window X e r (-t k) := by
    intro i hi
    have hiW : dist (W.pos i) 0 < r := by
      change dist (X.pos i + t k) 0 < r
      rwa [dist_eq_norm, sub_zero, show X.pos i + t k = X.pos i - (-t k) by abel, ← dist_eq_norm]
    obtain ⟨h1, F, hFcard, hiF, hFdist⟩ := hWin i hiW
    refine ⟨fun j hji => ?_, F, hFcard, hiF, fun j hj => ?_⟩
    · simpa [W, Config.translate, dist_add_right] using h1 j hji
    · simpa [W, Config.translate, dist_add_right] using hFdist j hj
  exact hOneBall X hb hg ⟨-t k, hWinX⟩

/-! ### 5. 2D Configurations (`Config2`) and Weighted Atomic Measures (`PlanarWeighted`) -/

/-- Locally finite counting configuration in `ℝ²`, allowing repeated positions. -/
structure Config2 where
  Site : Type
  pos : Site → E2
  finite : ∀ r : ℝ, {i | ‖pos i‖ < r}.Finite

namespace Config2

def window (N : Config2) (r : ℝ) : Finset N.Site := (N.finite r).toFinset

theorem mem_window {N : Config2} {r : ℝ} {i : N.Site} :
    i ∈ N.window r ↔ ‖N.pos i‖ < r := by
  simp [window]

def translate (N : Config2) (t : E2) : Config2 where
  Site := N.Site
  pos i := N.pos i + t
  finite r := by
    refine (N.finite (r + ‖t‖)).subset fun i hi => ?_
    change ‖N.pos i + t‖ < r at hi
    change ‖N.pos i‖ < r + ‖t‖
    calc ‖N.pos i‖ = ‖N.pos i + t - t‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖N.pos i + t‖ + ‖t‖ := norm_sub_le _ _
      _ < _ := by linarith

/-- Dilate every site of `N` by `r > 0`. -/
def scale (N : Config2) (r : ℝ) (hr : 0 < r) : Config2 where
  Site := N.Site
  pos i := r • N.pos i
  finite R := by
    refine (N.finite (R / r)).subset fun i hi => ?_
    change ‖r • N.pos i‖ < R at hi
    rw [norm_smul, Real.norm_of_nonneg hr.le] at hi
    exact (lt_div_iff₀ hr).mpr (by linarith)

def TranslationBounded (N : Config2) : Prop :=
  ∃ M : ℕ, ∀ t : E2, ((N.translate t).window 1).card ≤ M

def Vague (N : ℕ → Config2) (M : Config2) : Prop :=
  ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∑' i : (N n).Site, f ((N n).pos i)) atTop
      (𝓝 (∑' i : M.Site, f (M.pos i)))

/-- Planar Fourier gap of radius `r` and intensity `ρ` for a counting configuration `N`. -/
def PlanarGapRadius (N : Config2) (r ρ : ℝ) : Prop :=
  ∀ f : 𝓢(E2, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E2) r →
    HasSum (fun i : N.Site => (𝓕 f) (N.pos i)) ((ρ : ℂ) * f 0)

end Config2

/-- A locally finite counting configuration `N` paired with nonnegative site weights `w`,
modeling the joint pair `(N, ν)` of Sections 2–4 cleanly on a single site index. -/
structure PlanarWeighted where
  N : Config2
  w : N.Site → ℝ
  w_nonneg : ∀ i, 0 ≤ w i

namespace PlanarWeighted

def translate (P : PlanarWeighted) (t : E2) : PlanarWeighted where
  N := P.N.translate t
  w := P.w
  w_nonneg := P.w_nonneg

def MassBounded (P : PlanarWeighted) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ t : E2, ∑ i ∈ (P.N.translate t).window 1, P.w i ≤ M

def UnitGap (P : PlanarWeighted) (ρ : ℝ) : Prop :=
  ∀ f : 𝓢(E2, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E2) 1 →
    HasSum (fun i : P.N.Site => (P.w i : ℂ) * (𝓕 f) (P.N.pos i)) ((ρ : ℂ) * f 0)

/-- Joint vague convergence of both unweighted slots `N` and weighted measure `w • N`. -/
def Vague (P : ℕ → PlanarWeighted) (Q : PlanarWeighted) : Prop :=
  Config2.Vague (fun n => (P n).N) Q.N ∧
  ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∑' i : (P n).N.Site, (P n).w i * f ((P n).N.pos i)) atTop
      (𝓝 (∑' i : Q.N.Site, Q.w i * f (Q.N.pos i)))

/-- Promote a `Config2` to a unit-weight `PlanarWeighted`. -/
def ofConfig2 (N : Config2) : PlanarWeighted where
  N := N
  w _ := 1
  w_nonneg _ := zero_le_one

end PlanarWeighted

namespace PointLimit2W

abbrev Index := ℕ × ℕ
abbrev Entry := Bool × E2 × ℝ
abbrev Family := Index → Entry
abbrev Live (F : Family) := {i : Index // (F i).1 = true}

def Represents (F : Family) (P : PlanarWeighted) : Prop :=
  ∃ e : Live F ≃ P.N.Site, ∀ i : Live F, P.N.pos (e i) = (F i.val).2.1 ∧ P.w (e i) = (F i.val).2.2

def InBounds (W : ℝ) (F : Family) : Prop :=
  ∀ i : Index, ‖(F i).2.1‖ ≤ (i.1 : ℝ) ∧ 0 ≤ (F i).2.2 ∧ (F i).2.2 ≤ W

structure Valid (N : ℕ → ℕ) (W : ℝ) (F : Family) : Prop where
  upper : InBounds W F
  rank : ∀ i : Index, (F i).1 = true → i.2 < N i.1
  far : ∀ i : Index, (F i).1 = true → (i.1 : ℝ) ≤ ‖(F i).2.1‖ + 1

private theorem labels2 (M : Config2) :
    ∃ l : M.Site ↪ Index,
      (∀ i : M.Site, ‖M.pos i‖ < ((l i).1 : ℝ)) ∧
      (∀ i : M.Site, (l i).2 < (M.window (l i).1).card) ∧
      ∀ i : M.Site, ((l i).1 : ℝ) ≤ ‖M.pos i‖ + 1 := by
  have hex (i : M.Site) : ∃ j : ℕ, ‖M.pos i‖ < (j : ℝ) := exists_nat_gt ‖M.pos i‖
  let r (i : M.Site) : ℕ := Nat.find (hex i)
  have hr (i : M.Site) : ‖M.pos i‖ < (r i : ℝ) := Nat.find_spec (hex i)
  let Win (j : ℕ) : Finset M.Site := M.window (j : ℝ)
  let number (j : ℕ) : ↥(Win j) ≃ Fin (Win j).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (Win j))
  have decode (j k : ℕ) (x : ↥(Win j)) (y : ↥(Win k))
      (h : (j, (number j x).val) = (k, (number k y).val)) : x.val = y.val := by
    have hjk : j = k := congrArg Prod.fst h
    subst k
    exact congrArg Subtype.val ((number j).injective (Fin.ext (congrArg Prod.snd h)))
  let a (i : M.Site) : ↥(Win (r i)) := ⟨i, Config2.mem_window.mpr (hr i)⟩
  let label (i : M.Site) : Index := (r i, (number (r i) (a i)).val)
  have hinj : Function.Injective label := fun i k h => decode (r i) (r k) (a i) (a k) h
  refine ⟨⟨label, hinj⟩, hr, fun i => (number (r i) (a i)).isLt, fun i => ?_⟩
  change (r i : ℝ) ≤ ‖M.pos i‖ + 1
  cases he : r i with
  | zero => rw [Nat.cast_zero]; exact add_nonneg (norm_nonneg _) zero_le_one
  | succ j =>
      have hj : (j : ℝ) ≤ ‖M.pos i‖ := by
        apply le_of_not_gt
        intro hlt
        have hle : r i ≤ j := Nat.find_min' (hex i) hlt
        rw [he] at hle
        exact (Nat.lt_succ_self j).not_ge hle
      rw [Nat.cast_succ]
      exact add_le_add hj (le_refl (1 : ℝ))

private theorem encode2W (P : PlanarWeighted) (N : ℕ → ℕ) (W : ℝ) (hW0 : 0 ≤ W)
    (hN : ∀ j : ℕ, (P.N.window (j : ℝ)).card ≤ N j) (hw : ∀ i, P.w i ≤ W) :
    ∃ F : Family, Valid N W F ∧ Represents F P := by
  obtain ⟨l, hp, hr, hf⟩ := labels2 P.N
  let F : Family := fun a =>
    if h : ∃ i : P.N.Site, l i = a then (true, P.N.pos h.choose, P.w h.choose) else (false, 0, 0)
  have hon (i : P.N.Site) : F (l i) = (true, P.N.pos i, P.w i) := by
    have h : ∃ j : P.N.Site, l j = l i := ⟨i, rfl⟩
    unfold F; rw [dite_eq_left h, l.injective h.choose_spec]
  have ho (a : Index) (ha : (F a).1 = true) : ∃ i : P.N.Site, l i = a := by
    by_contra h; simp [F, h] at ha
  refine ⟨F, ?_, ?_⟩
  · constructor
    · intro a
      by_cases h : ∃ i : P.N.Site, l i = a
      · obtain ⟨i, rfl⟩ := h; rw [hon]; exact ⟨(hp i).le, P.w_nonneg i, hw i⟩
      · simp [F, h, hW0]
    · intro a ha; obtain ⟨i, rfl⟩ := ho a ha; exact (hr i).trans_le (hN (l i).1)
    · intro a ha; obtain ⟨i, rfl⟩ := ho a ha; rw [hon]; exact hf i
  · let g : P.N.Site → Live F := fun i => ⟨l i, by rw [hon]⟩
    have hg : Function.Bijective g :=
      ⟨fun i j h => l.injective (congrArg Subtype.val h),
       fun a => by obtain ⟨i, hi⟩ := ho a.val a.property; exact ⟨i, Subtype.ext hi⟩⟩
    let E := Equiv.ofBijective g hg
    refine ⟨E.symm, fun a => ?_⟩
    obtain ⟨i, rfl⟩ := E.surjective a
    rw [E.symm_apply_apply]
    change P.N.pos i = (F (l i)).2.1 ∧ P.w i = (F (l i)).2.2
    rw [hon]; exact ⟨rfl, rfl⟩

private theorem compact_family2W (W : ℝ) : IsCompact {F : Family | InBounds W F} := by
  let K (i : Index) : Set Entry :=
    Set.univ ×ˢ (Metric.closedBall (0 : E2) (i.1 : ℝ) ×ˢ Set.Icc (0 : ℝ) W)
  have he : {F : Family | InBounds W F} = Set.univ.pi K := by
    ext F; simp [InBounds, K, Set.mem_pi, Metric.mem_closedBall, Set.mem_Icc]
  rw [he]
  exact isCompact_univ_pi fun i =>
    isCompact_univ.prod ((isCompact_closedBall _ _).prod isCompact_Icc)

private def front2 (N : ℕ → ℕ) (M : ℕ) : Finset Index :=
  (Finset.range M).biUnion fun j => (Finset.range (N j)).image fun k => (j, k)

private theorem Valid.in_front {N : ℕ → ℕ} {W : ℝ} {F : Family}
    (h : Valid N W F) {i : Index} (hi : (F i).1 = true)
    {M : ℕ} (hx : ‖(F i).2.1‖ + 1 < (M : ℝ)) : i ∈ front2 N M :=
  Finset.mem_biUnion.mpr
    ⟨i.1, Finset.mem_range.mpr (by exact_mod_cast (h.far i hi).trans_lt hx),
      Finset.mem_image.mpr ⟨i.2, Finset.mem_range.mpr (h.rank i hi), rfl⟩⟩

private theorem represented2W {N : ℕ → ℕ} {W : ℝ} {F : Family} (h : Valid N W F) :
    ∃ Q : PlanarWeighted, Represents F Q := by
  have fin (r : ℝ) : {i : Live F | ‖(F i.val).2.1‖ < r}.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    refine ((front2 N M).finite_toSet.preimage Subtype.val_injective.injOn).subset ?_
    intro i hi
    exact h.in_front i.property (by change ‖(F i.val).2.1‖ < r at hi; linarith)
  let Q : PlanarWeighted :=
    ⟨⟨Live F, fun i => (F i.val).2.1, fin⟩, fun i => (F i.val).2.2,
     fun i => (h.upper i.val).2.1⟩
  exact ⟨Q, Equiv.refl _, fun _ => ⟨rfl, rfl⟩⟩

private theorem valid_limit2W {N : ℕ → ℕ} {W : ℝ} {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (hb : InBounds W G)
    (h : ∀ n : ℕ, Valid N W (F n)) : Valid N W G := by
  have hl (i : Index) : ∀ᶠ n in atTop, (F n i).1 = (G i).1 :=
    ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht i)).eventually
      ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))
  have hp (i : Index) : Tendsto (fun n => (F n i).2.1) atTop (𝓝 (G i).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp (tendsto_pi_nhds.mp ht i)
  have ha (i : Index) (hi : (G i).1 = true) : ∀ᶠ n in atTop, (F n i).1 = true := by
    simpa only [hi] using hl i
  refine ⟨hb, ?_, ?_⟩
  · intro i hi; obtain ⟨n, hn⟩ := (ha i hi).exists; exact (h n).rank i hn
  · intro i hi
    exact ge_of_tendsto ((hp i).norm.add_const 1) ((ha i hi).mono fun n hn => (h n).far i hn)

private theorem vague_of_tendsto2W {N : ℕ → ℕ} {W : ℝ} {F : ℕ → Family} {G : Family}
    {P : ℕ → PlanarWeighted} {Q : PlanarWeighted}
    (ht : Tendsto F atTop (𝓝 G)) (hg : Valid N W G) (hq : Represents G Q)
    (h : ∀ n : ℕ, Valid N W (F n)) (hr : ∀ n : ℕ, Represents (F n) (P n)) :
    PlanarWeighted.Vague P Q := by
  have hl (i : Index) : ∀ᶠ n in atTop, (F n i).1 = (G i).1 :=
    ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht i)).eventually
      ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))
  have hp (i : Index) : Tendsto (fun n => (F n i).2.1) atTop (𝓝 (G i).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp (tendsto_pi_nhds.mp ht i)
  have hw (i : Index) : Tendsto (fun n => (F n i).2.2) atTop (𝓝 (G i).2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp (tendsto_pi_nhds.mp ht i)
  have hsum_gen (g : E2 → ℝ → ℝ) (hg0 : ∀ x w, g x w ≠ 0 → ∃ M : ℕ, ‖x‖ + 1 < (M : ℝ))
      (M : ℕ) (hM : ∀ x w, g x w ≠ 0 → ‖x‖ + 1 < (M : ℝ))
      (F' : Family) (P' : PlanarWeighted) (hv' : Valid N W F') (hr' : Represents F' P') :
      (∑' i : P'.N.Site, g (P'.N.pos i) (P'.w i)) =
        ∑ i ∈ front2 N M, if (F' i).1 = true then g (F' i).2.1 (F' i).2.2 else 0 := by
    obtain ⟨e, he⟩ := hr'
    rw [← e.tsum_eq (fun i => g (P'.N.pos i) (P'.w i))]
    have hcongr : (fun i : Live F' => g (P'.N.pos (e i)) (P'.w (e i))) =
        fun i : Live F' => g (F' i.val).2.1 (F' i.val).2.2 :=
      funext fun i => by rw [(he i).1, (he i).2]
    rw [hcongr]
    let A := {i : Index | (F' i).1 = true}
    have heq : (∑' i : Live F', g (F' i.val).2.1 (F' i.val).2.2) =
        ∑' i : Index, if (F' i).1 = true then g (F' i).2.1 (F' i).2.2 else 0 := by
      refine (tsum_subtype A (fun i => g (F' i).2.1 (F' i).2.2)).trans (tsum_congr fun i => ?_)
      by_cases hi : (F' i).1 = true <;> simp [Set.indicator, A, hi]
    rw [heq]
    refine tsum_eq_sum fun i hi => ?_
    split
    · rename_i hact; by_contra hn; exact hi (hv'.in_front hact (hM _ _ hn))
    · rfl
  constructor
  · intro f hc hk
    obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E2)
    obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
    have hm (x : E2) (_ : ℝ) (hx : f x ≠ 0) : ‖x‖ + 1 < (M : ℝ) := by
      have he := hR (subset_tsupport _ hx); rw [Metric.mem_ball, dist_zero_right] at he; linarith
    rw [hsum_gen (fun x _ => f x) (fun x w h => ⟨M, hm x w h⟩) M hm G Q hg hq]
    refine (tendsto_finsetSum (front2 N M) fun i _ => ?_).congr
      (fun n => (hsum_gen (fun x _ => f x) (fun x w h => ⟨M, hm x w h⟩) M hm (F n) (P n) (h n) (hr n)).symm)
    by_cases hi : (G i).1 = true
    · rw [ite_eq_left hi]
      exact ((hc.tendsto _).comp (hp i)).congr' ((hl i).mono fun n hn => by simp [hn, hi])
    · rw [ite_eq_right hi]
      exact tendsto_const_nhds.congr' ((hl i).mono fun n hn => by simp [hn, hi])
  · intro f hc hk
    obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E2)
    obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
    have hm (x : E2) (w : ℝ) (hx : w * f x ≠ 0) : ‖x‖ + 1 < (M : ℝ) := by
      have hfx : f x ≠ 0 := right_ne_zero_of_mul hx
      have he := hR (subset_tsupport _ hfx); rw [Metric.mem_ball, dist_zero_right] at he; linarith
    rw [hsum_gen (fun x w => w * f x) (fun x w h => ⟨M, hm x w h⟩) M hm G Q hg hq]
    refine (tendsto_finsetSum (front2 N M) fun i _ => ?_).congr
      (fun n => (hsum_gen (fun x w => w * f x) (fun x w h => ⟨M, hm x w h⟩) M hm (F n) (P n) (h n) (hr n)).symm)
    by_cases hi : (G i).1 = true
    · rw [ite_eq_left hi]
      exact ((hw i).mul ((hc.tendsto _).comp (hp i))).congr' ((hl i).mono fun n hn => by simp [hn, hi])
    · rw [ite_eq_right hi]
      exact tendsto_const_nhds.congr' ((hl i).mono fun n hn => by simp [hn, hi])

end PointLimit2W

/-- 2D joint vague compactness for uniformly locally bounded `PlanarWeighted` sequences. -/
theorem vague_compact_weighted_2d {P : ℕ → PlanarWeighted}
    (hn : ∀ j : ℕ, ∃ M : ℕ, ∀ k, (((P k).N).window (j : ℝ)).card ≤ M)
    (hw : ∃ W : ℝ, ∀ k i, (P k).w i ≤ W) :
    ∃ (s : ℕ → ℕ) (Q : PlanarWeighted), StrictMono s ∧ PlanarWeighted.Vague (P ∘ s) Q := by
  choose N hN using hn
  obtain ⟨W, hW⟩ := hw
  let W' : ℝ := max 0 W
  have hW'0 : 0 ≤ W' := le_max_left 0 W
  have hh (k : ℕ) : ∃ F : PointLimit2W.Family,
      PointLimit2W.Valid N W' F ∧ PointLimit2W.Represents F (P k) :=
    PointLimit2W.encode2W (P k) N W' hW'0 (fun j => hN j k) (fun i => (hW k i).trans (le_max_right 0 W))
  choose F hF hr using hh
  obtain ⟨G, hG, s, hs, ht⟩ :=
    (PointLimit2W.compact_family2W W').tendsto_subseq (x := F) (fun k => (hF k).upper)
  have hv := PointLimit2W.valid_limit2W ht hG (fun k => hF (s k))
  obtain ⟨Q, hq⟩ := PointLimit2W.represented2W hv
  exact ⟨s, Q, hs, PointLimit2W.vague_of_tendsto2W (F := F ∘ s) (P := P ∘ s) ht hv hq
    (fun k => hF (s k)) (fun k => hr (s k))⟩

/-- 2D vague compactness for uniformly locally bounded `Config2` sequences. -/
theorem vague_compact_counting_2d {N : ℕ → Config2}
    (hn : ∀ j : ℕ, ∃ M : ℕ, ∀ k, ((N k).window (j : ℝ)).card ≤ M) :
    ∃ (s : ℕ → ℕ) (L : Config2), StrictMono s ∧ Config2.Vague (N ∘ s) L := by
  obtain ⟨s, Q, hs, hv⟩ := vague_compact_weighted_2d (P := fun k => PlanarWeighted.ofConfig2 (N k))
    hn ⟨1, fun _ _ => le_refl 1⟩
  exact ⟨s, Q.N, hs, hv.1⟩

private def schwartzWeight2 (f : 𝓢(E2, ℂ)) (x : E2) : ℝ := (1 + ‖x‖) * ‖f x‖

/-- Explicit quadratic mass bound `16 * (M + 1) * (1 + j)^2` from a unit-disk mass bound `M`. -/
theorem PlanarWeighted.poly_mass_bound {P : PlanarWeighted} {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ t : E2, ∑ i ∈ (P.N.translate t).window 1, P.w i ≤ M) (j : ℕ) :
    (∑ i ∈ P.N.window j, P.w i) ≤ (16 * (M + 1)) * (1 + (j : ℝ)) ^ 2 := by
  let K : ℤ := 2 * (j : ℤ) + 1
  let G : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-K) K
  let intVec2 (z : Fin 2 → ℤ) : E2 := WithLp.toLp 2 fun k => (z k : ℝ)
  have hcover : P.N.window j ⊆ G.biUnion fun z =>
      (P.N.translate (-((1 / 2 : ℝ) • intVec2 z))).window 1 := by
    intro i hi
    rw [Config2.mem_window] at hi
    let z : Fin 2 → ℤ := fun k => round (2 * P.N.pos i k)
    refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
      have hk : |P.N.pos i k| < (j : ℝ) :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (P.N.pos i) k) hi
      have hr : |(2 * P.N.pos i k : ℝ) - (z k : ℝ)| ≤ 1 / 2 := by
        simpa [z, abs_sub_comm] using abs_sub_round (2 * P.N.pos i k)
      have hzabs : |(z k : ℝ)| ≤ (K : ℝ) := by
        have h1 : |(z k : ℝ)| ≤ |2 * P.N.pos i k| + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (z k : ℝ) (2 * P.N.pos i k)
          rw [abs_sub_comm] at this; linarith
        have h2 : |2 * P.N.pos i k| = 2 * |P.N.pos i k| := by rw [abs_mul, abs_of_pos (by norm_num)]
        have hK : (K : ℝ) = 2 * (j : ℝ) + 1 := by push_cast [K]; rfl
        linarith
      constructor
      · exact (Int.cast_le (R := ℝ)).mp (by rw [Int.cast_neg]; exact (abs_le.mp hzabs).1)
      · exact (Int.cast_le (R := ℝ)).mp (abs_le.mp hzabs).2
    · exact (Config2.mem_window (N := P.N.translate (-((1 / 2 : ℝ) • intVec2 z))) (i := i)).mpr (by
      change ‖P.N.pos i + -((1 / 2 : ℝ) • intVec2 z)‖ < 1
      have hsq : ‖P.N.pos i + -((1 / 2 : ℝ) • intVec2 z)‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcoord : ∀ k : Fin 2, ‖(P.N.pos i + -((1 / 2 : ℝ) • intVec2 z)) k‖ ^ 2 ≤ 1 / 16 := by
          intro k
          have hr : |2 * P.N.pos i k - (z k : ℝ)| ≤ 1 / 2 := by
            simpa [z, abs_sub_comm] using abs_sub_round (2 * P.N.pos i k)
          have hdif : (P.N.pos i + -((1 / 2 : ℝ) • intVec2 z)) k =
              (2 * P.N.pos i k - (z k : ℝ)) / 2 := by simp [intVec2]; ring
          rw [hdif, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have habs : |2 * P.N.pos i k - (z k : ℝ)| / 2 ≤ 1 / 4 := by linarith
          nlinarith [abs_nonneg (2 * P.N.pos i k - (z k : ℝ))]
        calc ∑ k : Fin 2, ‖(P.N.pos i + -((1 / 2 : ℝ) • intVec2 z)) k‖ ^ 2
            ≤ ∑ _k : Fin 2, (1 / 16 : ℝ) := Finset.sum_le_sum fun k _ => hcoord k
          _ = 2 * (1 / 16 : ℝ) := by simp
          _ < 1 := by norm_num
      nlinarith [norm_nonneg (P.N.pos i + -((1 / 2 : ℝ) • intVec2 z))])
  let win : (Fin 2 → ℤ) → Finset P.N.Site :=
    fun z => (P.N.translate (-((1 / 2 : ℝ) • intVec2 z))).window 1
  have hbiUnion_le : ∀ S : Finset (Fin 2 → ℤ),
      (∑ i ∈ S.biUnion win, P.w i) ≤ ∑ z ∈ S, ∑ i ∈ win z, P.w i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have huni := Finset.sum_union_inter (s₁ := win a) (s₂ := s.biUnion win) (f := P.w)
      have hnon : 0 ≤ ∑ i ∈ win a ∩ s.biUnion win, P.w i :=
        Finset.sum_nonneg fun i _ => P.w_nonneg i
      linarith
  have hsum : (∑ i ∈ P.N.window j, P.w i) ≤ (G.card : ℝ) * M := by
    calc (∑ i ∈ P.N.window j, P.w i)
        ≤ ∑ i ∈ G.biUnion win, P.w i :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun i _ _ => P.w_nonneg i
      _ ≤ ∑ z ∈ G, ∑ i ∈ win z, P.w i := hbiUnion_le G
      _ ≤ ∑ _z ∈ G, M := Finset.sum_le_sum fun z _ => hP _
      _ = (G.card : ℝ) * M := by simp
  have hGcard : (G.card : ℝ) ≤ 16 * (1 + (j : ℝ)) ^ 2 := by
    have hIcc : (Finset.Icc (-K) K).card = 4 * j + 3 := by rw [Int.card_Icc]; omega
    have hG : G.card = (4 * j + 3) ^ 2 := by simp [G, Fintype.card_piFinset, hIcc]
    rw [hG]; push_cast
    have hle : (4 * (j : ℝ) + 3) ≤ 4 * (1 + (j : ℝ)) := by linarith
    have hp := pow_le_pow_left₀ (by positivity) hle 2
    linarith [show (4 * (1 + (j : ℝ))) ^ 2 = 16 * (1 + (j : ℝ)) ^ 2 by ring]
  calc (∑ i ∈ P.N.window j, P.w i) ≤ (G.card : ℝ) * M := hsum
    _ ≤ (16 * (1 + (j : ℝ)) ^ 2) * (M + 1) := mul_le_mul hGcard (by linarith) hM (by positivity)
    _ = (16 * (M + 1)) * (1 + (j : ℝ)) ^ 2 := by ring

/-- 2D Schwartz vague limit for weighted atomic measures under uniform mass bounds. -/
theorem schwartz_vague_limit_weighted_2d {P : ℕ → PlanarWeighted} {Q : PlanarWeighted}
    (hv : PlanarWeighted.Vague P Q) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ n t, ∑ i ∈ ((P n).N.translate t).window 1, (P n).w i ≤ M)
    (hQ : ∀ t, ∑ i ∈ (Q.N.translate t).window 1, Q.w i ≤ M)
    (f : 𝓢(E2, ℂ)) :
    Summable (fun i : Q.N.Site => (Q.w i : ℂ) * f (Q.N.pos i)) ∧
      Tendsto (fun n => ∑' i : (P n).N.Site, ((P n).w i : ℂ) * f ((P n).N.pos i)) atTop
        (𝓝 (∑' i : Q.N.Site, (Q.w i : ℂ) * f (Q.N.pos i))) := by
  let C : ℝ := 16 * (M + 1)
  have hC : 0 < C := by positivity
  let B : ℝ := (2 : ℝ) ^ 5 *
    ((Finset.Iic (5, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec (x : E2) : (1 + ‖x‖) ^ 4 * schwartzWeight2 f x ≤ B := by
    unfold schwartzWeight2 B
    rw [← mul_assoc, ← pow_succ]
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0))
        (k := 5) (n := 0) le_rfl le_rfl f x)
  have hB : 0 ≤ B := le_trans (by unfold schwartzWeight2; positivity) (hdec 0)
  let q : ℕ → ℝ := fun j => (C * 4 * B) * (1 / (1 + (j : ℝ)) ^ 2)
  have hq : Summable q := schwartz_sq_series.mul_left _
  have hq0 (j : ℕ) : 0 ≤ q j := by unfold q; positivity
  let K : ℝ := (∑' j : ℕ, q j) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (tsum_nonneg hq0) zero_lt_one
  have hbound (W : PlanarWeighted)
      (hW : ∀ t : E2, ∑ i ∈ (W.N.translate t).window 1, W.w i ≤ M)
      (s : Finset W.N.Site) :
      (∑ i ∈ s, W.w i * schwartzWeight2 f (W.N.pos i)) ≤ K := by
    let idx : W.N.Site → ℕ := fun i => ⌊‖W.N.pos i‖⌋₊
    calc (∑ i ∈ s, W.w i * schwartzWeight2 f (W.N.pos i))
        = ∑ j ∈ s.image idx, ∑ i ∈ s.filter (fun i => idx i = j),
            W.w i * schwartzWeight2 f (W.N.pos i) :=
          (Finset.sum_fiberwise_of_maps_to (g := idx) (fun i hi => Finset.mem_image_of_mem idx hi)
            (fun i => W.w i * schwartzWeight2 f (W.N.pos i))).symm
      _ ≤ ∑ j ∈ s.image idx, q j := Finset.sum_le_sum fun j _ => by
          let sj := s.filter (fun i => idx i = j)
          have hsub : sj ⊆ W.N.window ((j + 1 : ℕ) : ℝ) := fun i hi => by
            rw [Config2.mem_window, Nat.cast_add, Nat.cast_one, ← (Finset.mem_filter.mp hi).2]
            exact Nat.lt_floor_add_one ‖W.N.pos i‖
          have hmass : (∑ i ∈ sj, W.w i) ≤ C * (2 * (1 + (j : ℝ))) ^ 2 := by
            have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => W.w_nonneg i).trans
              (PlanarWeighted.poly_mass_bound hM hW (j + 1))
            push_cast at h1
            exact h1.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith [show (0 : ℝ) ≤ j by positivity]) 2) hC.le)
          have hpt (i : W.N.Site) (hi : i ∈ sj) :
              W.w i * schwartzWeight2 f (W.N.pos i) ≤ W.w i * (B / (1 + (j : ℝ)) ^ 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (W.w_nonneg i)
            have hj : (j : ℝ) ≤ ‖W.N.pos i‖ := by
              rw [← (Finset.mem_filter.mp hi).2]; exact Nat.floor_le (norm_nonneg _)
            have hp : (1 + (j : ℝ)) ^ 4 ≤ (1 + ‖W.N.pos i‖) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (by linarith only [hj]) 4
            rw [le_div_iff₀ (by positivity), mul_comm]
            exact (mul_le_mul_of_nonneg_right hp (by unfold schwartzWeight2; positivity)).trans
              (hdec (W.N.pos i))
          calc ∑ i ∈ sj, W.w i * schwartzWeight2 f (W.N.pos i)
              ≤ ∑ i ∈ sj, W.w i * (B / (1 + (j : ℝ)) ^ 4) := Finset.sum_le_sum hpt
            _ = (∑ i ∈ sj, W.w i) * (B / (1 + (j : ℝ)) ^ 4) := (Finset.sum_mul _ _ _).symm
            _ ≤ (C * (2 * (1 + (j : ℝ))) ^ 2) * (B / (1 + (j : ℝ)) ^ 4) :=
                mul_le_mul_of_nonneg_right hmass (by positivity)
            _ = q j := by
                have hp : 0 < 1 + (j : ℝ) := by positivity
                unfold q; field_simp [hp.ne']; ring
      _ ≤ ∑' j : ℕ, q j := hq.sum_le_tsum _ (fun j _ => hq0 j)
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  have hs (W : PlanarWeighted) (hW : ∀ t : E2, ∑ i ∈ (W.N.translate t).window 1, W.w i ≤ M) :
      Summable (fun i : W.N.Site => (W.w i : ℂ) * f (W.N.pos i)) := by
    refine Summable.of_norm <| summable_of_sum_le (fun _ => norm_nonneg _) (c := K) fun s => ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hbound W hW s)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (W.w_nonneg i)]
    refine mul_le_mul_of_nonneg_left ?_ (W.w_nonneg i)
    unfold schwartzWeight2; rw [add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨hs Q hQ, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  let a : ℝ := (ε / 3) / K
  have ha : 0 < a := div_pos hε3 hK
  have haK : a * K = ε / 3 := div_mul_cancel₀ (ε / 3) hK.ne'
  let χ : E2 → ℝ := fun x => max 0 (1 - a * ‖x‖)
  let g : E2 → ℂ := fun x => χ x • f x
  have hg : Continuous g :=
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_norm))).smul
      f.continuous
  have hz (x : E2) (hx : 1 / a ≤ ‖x‖) : g x = 0 := by
    have hax : 1 ≤ ‖x‖ * a := (div_le_iff₀ ha).mp hx
    change max 0 (1 - a * ‖x‖) • f x = 0
    rw [max_eq_left (by linarith only [hax]), zero_smul]
  have herr (x : E2) : dist (f x) (g x) ≤ a * schwartzWeight2 f x := by
    have hupper : χ x ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (mul_nonneg ha.le (norm_nonneg x)))
    have hdiff : 1 - χ x ≤ a * (1 + ‖x‖) := by linarith only [le_max_right 0 (1 - a * ‖x‖), ha]
    calc dist (f x) (χ x • f x) = ‖((1 : ℝ) - χ x) • f x‖ := by rw [dist_eq_norm, sub_smul, one_smul]
      _ = (1 - χ x) * ‖f x‖ := by rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hupper)]
      _ ≤ (a * (1 + ‖x‖)) * ‖f x‖ := mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      _ = a * schwartzWeight2 f x := mul_assoc _ _ _
  have hgsumm (W : PlanarWeighted) : Summable (fun i : W.N.Site => (W.w i : ℂ) * g (W.N.pos i)) :=
    summable_of_ne_finset_zero (s := W.N.window (1 / a)) fun i hi => by
      rw [hz _ (le_of_not_gt fun h => hi (Config2.mem_window.mpr h)), mul_zero]
  have hdist (W : PlanarWeighted) (hW : ∀ t : E2, ∑ i ∈ (W.N.translate t).window 1, W.w i ≤ M) :
      dist (∑' i : W.N.Site, (W.w i : ℂ) * f (W.N.pos i))
        (∑' i : W.N.Site, (W.w i : ℂ) * g (W.N.pos i)) ≤ ε / 3 := by
    refine le_of_tendsto_of_tendsto ((hs W hW).hasSum.dist (hgsumm W).hasSum)
      tendsto_const_nhds (Eventually.of_forall fun s => ?_)
    calc dist (∑ i ∈ s, (W.w i : ℂ) * f (W.N.pos i)) (∑ i ∈ s, (W.w i : ℂ) * g (W.N.pos i))
        ≤ ∑ i ∈ s, a * (W.w i * schwartzWeight2 f (W.N.pos i)) := by
          refine dist_sum_sum_le_of_le s fun i _ => ?_
          rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (W.w_nonneg i),
            ← dist_eq_norm]
          calc W.w i * dist (f (W.N.pos i)) (g (W.N.pos i))
              ≤ W.w i * (a * schwartzWeight2 f (W.N.pos i)) :=
                mul_le_mul_of_nonneg_left (herr (W.N.pos i)) (W.w_nonneg i)
            _ = a * (W.w i * schwartzWeight2 f (W.N.pos i)) := by ring
      _ = a * ∑ i ∈ s, W.w i * schwartzWeight2 f (W.N.pos i) := by rw [Finset.mul_sum]
      _ ≤ a * K := mul_le_mul_of_nonneg_left (hbound W hW s) ha.le
      _ = ε / 3 := haK
  have hk (p : ℂ → ℝ) (hp : p 0 = 0) : HasCompactSupport (fun x : E2 => p (g x)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (1 / a)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (congrArg p (hz x (lt_of_not_ge hx).le)).trans hp
  have hre : Tendsto (fun n => (∑' i : (P n).N.Site, ((P n).w i : ℂ) * g ((P n).N.pos i)).re) atTop
      (𝓝 ((∑' i : Q.N.Site, (Q.w i : ℂ) * g (Q.N.pos i)).re)) := by
    have hr_eq (W : PlanarWeighted) :
        (∑' i : W.N.Site, (W.w i : ℂ) * g (W.N.pos i)).re =
          ∑' i : W.N.Site, W.w i * (g (W.N.pos i)).re := by
      rw [Complex.re_tsum (hgsumm W)]
      exact tsum_congr fun i => by simp [Complex.mul_re]
    simp_rw [hr_eq]
    exact hv.2 (fun x => (g x).re) (Complex.continuous_re.comp hg) (hk Complex.re rfl)
  have him : Tendsto (fun n => (∑' i : (P n).N.Site, ((P n).w i : ℂ) * g ((P n).N.pos i)).im) atTop
      (𝓝 ((∑' i : Q.N.Site, (Q.w i : ℂ) * g (Q.N.pos i)).im)) := by
    have hi_eq (W : PlanarWeighted) :
        (∑' i : W.N.Site, (W.w i : ℂ) * g (W.N.pos i)).im =
          ∑' i : W.N.Site, W.w i * (g (W.N.pos i)).im := by
      rw [Complex.im_tsum (hgsumm W)]
      exact tsum_congr fun i => by simp [Complex.mul_im]
    simp_rw [hi_eq]
    exact hv.2 (fun x => (g x).im) (Complex.continuous_im.comp hg) (hk Complex.im rfl)
  have hlim : Tendsto (fun n => ∑' i : (P n).N.Site, ((P n).w i : ℂ) * g ((P n).N.pos i)) atTop
      (𝓝 (∑' i : Q.N.Site, (Q.w i : ℂ) * g (Q.N.pos i))) := by
    have hre' : Tendsto (fun n => ((∑' i : (P n).N.Site, ((P n).w i : ℂ) * g ((P n).N.pos i)).re : ℂ)) atTop
        (𝓝 (((∑' i : Q.N.Site, (Q.w i : ℂ) * g (Q.N.pos i)).re : ℂ))) :=
      (Complex.continuous_ofReal.tendsto _).comp hre
    have him' : Tendsto (fun n => ((∑' i : (P n).N.Site, ((P n).w i : ℂ) * g ((P n).N.pos i)).im : ℂ)) atTop
        (𝓝 (((∑' i : Q.N.Site, (Q.w i : ℂ) * g (Q.N.pos i)).im : ℂ))) :=
      (Complex.continuous_ofReal.tendsto _).comp him
    simpa only [Complex.re_add_im] using hre'.add (him'.mul (tendsto_const_nhds (x := Complex.I)))
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) hε3] with n hn
  have hlast : dist (∑' i : Q.N.Site, (Q.w i : ℂ) * g (Q.N.pos i))
      (∑' i : Q.N.Site, (Q.w i : ℂ) * f (Q.N.pos i)) ≤ ε / 3 := by
    rw [dist_comm]; exact hdist Q hQ
  have htri1 := dist_triangle (∑' i : (P n).N.Site, ((P n).w i : ℂ) * f ((P n).N.pos i))
    (∑' i : (P n).N.Site, ((P n).w i : ℂ) * g ((P n).N.pos i))
    (∑' i : Q.N.Site, (Q.w i : ℂ) * f (Q.N.pos i))
  have htri2 := dist_triangle (∑' i : (P n).N.Site, ((P n).w i : ℂ) * g ((P n).N.pos i))
    (∑' i : Q.N.Site, (Q.w i : ℂ) * g (Q.N.pos i))
    (∑' i : Q.N.Site, (Q.w i : ℂ) * f (Q.N.pos i))
  linarith [hdist (P n) (hP n), hlast, hn]

theorem PlanarWeighted.MassBounded.of_vague_le {P : ℕ → PlanarWeighted} {Q : PlanarWeighted}
    {M : ℝ} (hM : 0 ≤ M) (hv : PlanarWeighted.Vague P Q)
    (hP : ∀ n t, ∑ i ∈ ((P n).N.translate t).window 1, (P n).w i ≤ M)
    (t : E2) : ∑ i ∈ (Q.N.translate t).window 1, Q.w i ≤ M := by
  let F := (Q.N.translate t).window 1
  by_cases hne : F.Nonempty
  · let rMax : ℝ := F.sup' hne fun i => ‖(Q.N.translate t).pos i‖
    have hrMax : rMax < 1 := (Finset.sup'_lt_iff hne).mpr fun i hi => Config2.mem_window.mp hi
    let δ : ℝ := (1 - rMax) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    let g : E2 → ℝ := fun x => max 0 (min 1 ((1 - ‖x + t‖) / δ))
    have hg : Continuous g :=
      continuous_const.max (continuous_const.min
        ((continuous_const.sub (continuous_norm.comp (continuous_id.add continuous_const))).div_const δ))
    have hg0 (x : E2) (hx : 1 ≤ ‖x + t‖) : g x = 0 :=
      max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))
    have hg1 (x : E2) (hx : ‖x + t‖ ≤ rMax) : g x = 1 := by
      have : 1 ≤ (1 - ‖x + t‖) / δ := by rw [le_div_iff₀ hδ]; dsimp only [δ]; linarith
      dsimp only [g]; rw [min_eq_left this, max_eq_right zero_le_one]
    have hg_le1 (x : E2) : g x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    have hgc : HasCompactSupport g := by
      refine HasCompactSupport.intro (isCompact_closedBall (-t) 1) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hx
      exact hg0 x (lt_of_not_ge hx).le
    have hQle : (∑ i ∈ F, Q.w i) ≤ ∑' i : Q.N.Site, Q.w i * g (Q.N.pos i) := by
      have htsum : (∑' i : Q.N.Site, Q.w i * g (Q.N.pos i)) = ∑ i ∈ F, Q.w i * g (Q.N.pos i) :=
        tsum_eq_sum fun i hi => by
          rw [hg0 (Q.N.pos i) (le_of_not_gt fun hlt => hi (Config2.mem_window.mpr hlt)), mul_zero]
      rw [htsum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hg1 (Q.N.pos i) (Finset.le_sup' (fun j => ‖(Q.N.translate t).pos j‖) hi), mul_one]
    have hPnle (n : ℕ) : (∑' i : (P n).N.Site, (P n).w i * g ((P n).N.pos i)) ≤ M := by
      have htsum : (∑' i : (P n).N.Site, (P n).w i * g ((P n).N.pos i)) =
          ∑ i ∈ ((P n).N.translate t).window 1, (P n).w i * g ((P n).N.pos i) :=
        tsum_eq_sum fun i hi => by
          rw [hg0 ((P n).N.pos i) (le_of_not_gt fun hlt => hi (Config2.mem_window.mpr hlt)), mul_zero]
      rw [htsum]
      exact (Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_right ((P n).w_nonneg i) (hg_le1 _)).trans (hP n t)
    exact hQle.trans (le_of_tendsto (hv.2 g hg hgc) (Eventually.of_forall hPnle))
  · have hzero : (∑ i ∈ (Q.N.translate t).window 1, Q.w i) = 0 :=
      Finset.sum_eq_zero fun i hi => absurd ⟨i, hi⟩ hne
    linarith

theorem PlanarWeighted.UnitGap.of_vague {P : ℕ → PlanarWeighted} {Q : PlanarWeighted}
    {M ρ : ℝ} (hM : 0 ≤ M)
    (hv : PlanarWeighted.Vague P Q)
    (hP : ∀ n t, ∑ i ∈ ((P n).N.translate t).window 1, (P n).w i ≤ M)
    (hg : ∀ n, (P n).UnitGap ρ) : Q.UnitGap ρ := by
  intro f hfc hfs
  have hQ := PlanarWeighted.MassBounded.of_vague_le hM hv hP
  obtain ⟨hs, ht⟩ := schwartz_vague_limit_weighted_2d hv hM hP hQ (𝓕 f)
  have hconst : (fun n => ∑' i : (P n).N.Site, ((P n).w i : ℂ) * (𝓕 f) ((P n).N.pos i)) =
      fun _ => (ρ : ℂ) * f 0 :=
    funext fun n => (hg n f hfc hfs).tsum_eq
  rw [hconst] at ht
  have heq : (∑' i : Q.N.Site, (Q.w i : ℂ) * (𝓕 f) (Q.N.pos i)) = (ρ : ℂ) * f 0 :=
    (tendsto_nhds_unique tendsto_const_nhds ht).symm
  rw [← heq]
  exact hs.hasSum

theorem PlanarWeighted.UnitGap.translate {P : PlanarWeighted} {ρ : ℝ}
    (h : P.UnitGap ρ) (t : E2) : (P.translate t).UnitGap ρ := by
  intro f hfc hfs
  let phase : E2 → ℂ := fun ξ => Complex.exp (((-2 * π * ⟪t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hphase_cd : ContDiff ℝ (⊤ : ℕ∞) phase := by
    have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E2 => ⟪t, ξ⟫_ℝ) := (innerSL ℝ t).contDiff
    exact ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hinner)).mul contDiff_const)
  have hsupp : HasCompactSupport (fun ξ : E2 => phase ξ * f ξ) := hfc.mul_left
  let ft : 𝓢(E2, ℂ) := hsupp.toSchwartzMap (hphase_cd.mul f.smooth')
  have hft_supp : tsupport ft ⊆ Metric.ball (0 : E2) 1 :=
    (tsupport_mul_subset_right (f := phase) (g := f)).trans hfs
  have hft_zero : ft 0 = f 0 := by change phase 0 * f 0 = f 0; simp [phase]
  have hft_fourier (x : E2) : (𝓕 ft) x = (𝓕 f) (x + t) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    change Complex.exp (((-2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) * (phase ξ * f ξ) =
      Complex.exp (((-2 * π * ⟪ξ, x + t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ
    rw [← mul_assoc, ← Complex.exp_add, inner_add_right, real_inner_comm t ξ]
    congr 2; push_cast; ring
  have hsum := h ft hsupp hft_supp
  rw [hft_zero] at hsum
  exact hsum.congr_fun fun i => by change _ = (P.w i : ℂ) * (𝓕 ft) (P.N.pos i); rw [hft_fourier]; rfl

end PlanarProj
