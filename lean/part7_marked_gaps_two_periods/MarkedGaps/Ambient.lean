-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.UrysohnsLemma
public import MarkedGaps.LimitTools

/-!
# Vague compactness of translates in four dimensions

Version 1.00. Extract an occurrence-preserving limit and pass the unit gap to it.

Adapted from *Fourier gaps and high-density crystallization for the four-dimensional
Gaussian core model*, in particular `FourierGaps.PointLimit` for the compact product,
`FourierGaps.LocalPackingMass` and `FourierGaps.Grid` for volume comparison, and
`FourierGaps.SchwartzLimit` for the summable shell estimate. Here the product labels
also index the majorant, so a single limit argument handles both real compactly
supported tests and complex Schwartz tests.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.Ambient

open D4GaussianOptimality FourierGaps Filter FourierTransform MeasureTheory Real
open scoped Classical ContDiff InnerProductSpace SchwartzMap Topology

set_option autoImplicit false

/-- Integrate the unit balls about all occurrences in the window. Their overlap
is at most `N`, and their union lies in the window of radius `j + 1`. -/
private theorem window_bound {X : Config} {N : ℕ}
    (hN : ∀ t : E4, ((X.translate t).window 1).card ≤ N) (j : ℕ) :
    (X.window (j : ℝ)).card ≤ N * (1 + j) ^ 4 := by
  let A := X.window (j : ℝ)
  let B (i : X.Site) := Metric.ball (X.pos i) 1
  let f (i : X.Site) := (B i).indicator (fun _ => (1 : ℝ))
  let U := Metric.ball (0 : E4) (1 + j)
  let V := volume.real (Metric.ball (0 : E4) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne
  have hU : volume.real U = (1 + (j : ℝ)) ^ 4 * V := by
    simp only [U, V, measureReal_def]
    rw [InnerProductSpace.volume_ball, InnerProductSpace.volume_ball,
      show Module.finrank ℝ E4 = 4 by simp [finrank_euclideanSpace]]
    simp only [one_pow, ENNReal.ofReal_one, one_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have hint (c : E4) (s a : ℝ) :
      Integrable ((Metric.ball c s).indicator (fun _ => a)) volume := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    exact integrableOn_const measure_ball_lt_top.ne
  have hmass (i : X.Site) : (∫ x, f i x) = V := by
    rw [show f i = (B i).indicator (fun _ => (1 : ℝ)) from rfl,
      integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, mul_one]
    simp only [V, measureReal_def, InnerProductSpace.volume_ball]
  have hle (x : E4) : (∑ i ∈ A, f i x) ≤ U.indicator (fun _ => (N : ℝ)) x := by
    rw [Set.indicator_apply]
    split
    · have hs : A.filter (fun i => x ∈ B i) ⊆ (X.translate (-x)).window 1 := by
        intro i hi
        apply Config.mem_window.mpr
        change ‖X.pos i + -x‖ < 1
        rw [← sub_eq_add_neg, ← dist_eq_norm, dist_comm]
        exact Metric.mem_ball.mp (Finset.mem_filter.mp hi).2
      have he : (∑ i ∈ A, f i x) = ∑ _i ∈ A.filter (fun i => x ∈ B i), (1 : ℝ) := by
        simp only [f, Set.indicator_apply, Finset.sum_filter]
      rw [he, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card hs).trans (hN (-x))
    · rename_i hx
      refine le_of_eq (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _)
      intro h
      exact hx (Metric.mem_ball.mpr ((dist_triangle x (X.pos i) 0).trans_lt
        (add_lt_add (Metric.mem_ball.mp h) (by
          rw [dist_zero_right]
          exact Config.mem_window.mp hi))))
  have hcount : (A.card : ℝ) * V ≤ ((N : ℝ) * (1 + j) ^ 4) * V := by
    calc
      (A.card : ℝ) * V = ∑ i ∈ A, ∫ x, f i x := by simp [hmass]
      _ = ∫ x, ∑ i ∈ A, f i x :=
        (integral_finsetSum A fun i _ => hint (X.pos i) 1 1).symm
      _ ≤ ∫ x, U.indicator (fun _ => (N : ℝ)) x :=
        integral_mono (integrable_finsetSum A fun i _ => hint (X.pos i) 1 1)
          (hint 0 (1 + j) N) hle
      _ = _ := by
        rw [integral_indicator_const _ Metric.isOpen_ball.measurableSet, smul_eq_mul, hU]
        ring
  exact_mod_cast (le_of_mul_le_mul_right hcount hV)

namespace PointLimit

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

/-- Label each occurrence by its least open integer window and its
number in an enumeration of that window. -/
theorem labels (X : Config) :
    ∃ l : X.Site ↪ Index,
      (∀ i : X.Site, ‖X.pos i‖ < ((l i).1 : ℝ)) ∧
      (∀ i : X.Site, (l i).2 < (X.window (l i).1).card) ∧
      ∀ i : X.Site, ((l i).1 : ℝ) ≤ ‖X.pos i‖ + 1 := by
  classical
  have hex (i : X.Site) : ∃ j : ℕ, ‖X.pos i‖ < (j : ℝ) :=
    exists_nat_gt ‖X.pos i‖
  let r (i : X.Site) : ℕ := Nat.find (hex i)
  have hr (i : X.Site) : ‖X.pos i‖ < (r i : ℝ) :=
    Nat.find_spec (hex i)
  let W (j : ℕ) : Finset X.Site := X.window (j : ℝ)
  let number (j : ℕ) : ↥(W j) ≃ Fin (W j).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (W j))
  have decode (j k : ℕ) (x : ↥(W j)) (y : ↥(W k))
      (h : (j, (number j x).val) = (k, (number k y).val)) :
      x.val = y.val := by
    have hjk : j = k := congrArg Prod.fst h
    subst k
    have hxy : (number j x).val = (number j y).val :=
      congrArg Prod.snd h
    exact congrArg Subtype.val ((number j).injective (Fin.ext hxy))
  let a (i : X.Site) : ↥(W (r i)) :=
    ⟨i, Config.mem_window.mpr (hr i)⟩
  let label (i : X.Site) : Index :=
    (r i, (number (r i) (a i)).val)
  have hinj : Function.Injective label := by
    intro i k h
    exact decode (r i) (r k) (a i) (a k) h
  let l : X.Site ↪ Index := ⟨label, hinj⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    exact hr i
  · intro i
    exact (number (r i) (a i)).isLt
  · intro i
    change (r i : ℝ) ≤ ‖X.pos i‖ + 1
    cases he : r i with
    | zero =>
        rw [Nat.cast_zero]
        exact add_nonneg (norm_nonneg _) zero_le_one
    | succ j =>
        have hj : (j : ℝ) ≤ ‖X.pos i‖ := by
          apply le_of_not_gt
          intro hlt
          have hle : r i ≤ j := Nat.find_min' (hex i) hlt
          rw [he] at hle
          exact (Nat.lt_succ_self j).not_ge hle
        rw [Nat.cast_succ]
        exact add_le_add hj (le_refl (1 : ℝ))

/-- Unused slots carry a false flag and the zero vector. -/
theorem encode (X : Config) (N : ℕ → ℕ)
    (hN : ∀ j : ℕ, (X.window (j : ℝ)).card ≤ N j) :
    ∃ F : Family, Valid N F ∧ Represents F X := by
  obtain ⟨l, hp, hr, hf⟩ := labels X
  let F : Family := fun a =>
    if h : ∃ i : X.Site, l i = a then
      (true, X.pos h.choose)
    else
      (false, 0)
  have hon (i : X.Site) : F (l i) = (true, X.pos i) := by
    have h : ∃ j : X.Site, l j = l i := ⟨i, rfl⟩
    unfold F
    rw [dite_eq_left h, l.injective h.choose_spec]
  have ho (a : Index) (ha : (F a).1 = true) :
      ∃ i : X.Site, l i = a := by
    by_contra h
    simp [F, h] at ha
  refine ⟨F, ?_, ?_⟩
  · constructor
    · intro a
      by_cases h : ∃ i : X.Site, l i = a
      · obtain ⟨i, rfl⟩ := h
        rw [hon]
        exact (hp i).le
      · simp [F, h]
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      exact (hr i).trans_le (hN (l i).1)
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      rw [hon]
      exact hf i
  · let g : X.Site → Live F := fun i => ⟨l i, by rw [hon]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j h
        exact l.injective (congrArg Subtype.val h)
      · intro a
        obtain ⟨i, hi⟩ := ho a.val a.property
        exact ⟨i, Subtype.ext hi⟩
    let E := Equiv.ofBijective g hg
    refine ⟨E.symm, ?_⟩
    intro a
    obtain ⟨i, rfl⟩ := E.surjective a
    rw [E.symm_apply_apply]
    change X.pos i = (F (l i)).2
    rw [hon]

/-- The closed upper bounds put all encodings in one compact product. -/
theorem compact_family : IsCompact {F : Family | InBounds F} := by
  let K (i : Index) : Set Entry :=
    Set.univ ×ˢ Metric.closedBall (0 : E4) (i.1 : ℝ)
  have he : {F : Family | InBounds F} = Set.univ.pi K := by
    ext F
    simp [InBounds, K, Set.mem_pi, Metric.mem_closedBall]
  rw [he]
  exact isCompact_univ_pi fun i =>
    isCompact_univ.prod (isCompact_closedBall _ _)

theorem live_eventually {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (i : Index) :
    ∀ᶠ n in atTop, (F n i).1 = (G i).1 := by
  have hb : Tendsto (fun n => (F n i).1) atTop (𝓝 (G i).1) :=
    (continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht i)
  exact hb.eventually
    ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))

theorem position_limit {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (i : Index) :
    Tendsto (fun n => (F n i).2) atTop (𝓝 (G i).2) :=
  (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp ht i)

/-- The weak lower bound survives even when a point reaches an
integer sphere in the limit. -/
theorem valid_limit {N : ℕ → ℕ} {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (hb : InBounds G)
    (h : ∀ n : ℕ, Valid N (F n)) : Valid N G := by
  have ha (i : Index) (hi : (G i).1 = true) :
      ∀ᶠ n in atTop, (F n i).1 = true := by
    simpa only [hi] using live_eventually ht i
  refine ⟨hb, ?_, ?_⟩
  · intro i hi
    obtain ⟨n, hn⟩ := (ha i hi).exists
    exact (h n).rank i hn
  · intro i hi
    exact ge_of_tendsto ((position_limit ht i).norm.add_const 1)
      ((ha i hi).mono fun n hn => (h n).far i hn)

/-- A common finite set of slots for bounded windows. -/
def front (N : ℕ → ℕ) (M : ℕ) : Finset Index :=
  (Finset.range M).biUnion fun j =>
    (Finset.range (N j)).image fun k => (j, k)

theorem Valid.in_front {N : ℕ → ℕ} {F : Family}
    (h : Valid N F) {i : Index} (hi : (F i).1 = true)
    {M : ℕ} (hx : ‖(F i).2‖ + 1 < (M : ℝ)) :
    i ∈ front N M :=
  Finset.mem_biUnion.mpr
    ⟨i.1, Finset.mem_range.mpr (by exact_mod_cast (h.far i hi).trans_lt hx),
      Finset.mem_image.mpr
        ⟨i.2, Finset.mem_range.mpr (h.rank i hi), rfl⟩⟩

/-- Each live slot gives a separate occurrence, including at positions
shared by several slots. -/
theorem represented {N : ℕ → ℕ} {F : Family} (h : Valid N F) :
    ∃ Y : Config, Represents F Y := by
  have fin (r : ℝ) : {i : Live F | ‖(F i.val).2‖ < r}.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    let A := (Subtype.val : Live F → Index) ⁻¹' ↑(front N M)
    have hA : A.Finite :=
      (front N M).finite_toSet.preimage Subtype.val_injective.injOn
    refine hA.subset ?_
    intro i hi
    change ‖(F i.val).2‖ < r at hi
    change i.val ∈ front N M
    exact h.in_front i.property (by linarith)
  let Y : Config := ⟨Live F, fun i => (F i.val).2, fin⟩
  exact ⟨Y, Equiv.refl _, fun _ => rfl⟩

variable {E : Type} [NormedAddCommGroup E]

def onSlot (F : Family) (f : E4 → E) (i : Index) : E :=
  if (F i).1 = true then f (F i).2 else 0

/-- Reindex a series by occurrences, filling every unused slot with zero. -/
theorem hasSum_onSlot {F : Family} {X : Config} (hr : Represents F X)
    (f : E4 → E) {a : E} :
    HasSum (fun i : X.Site => f (X.pos i)) a ↔ HasSum (onSlot F f) a := by
  obtain ⟨e, he⟩ := hr
  rw [← e.hasSum_iff]
  simp only [Function.comp_def, he]
  have heq : onSlot F f = {i : Index | (F i).1 = true}.indicator (fun i => f (F i).2) := by
    funext i
    by_cases hi : (F i).1 = true <;> simp [onSlot, Set.indicator, hi]
  rw [heq]
  exact hasSum_subtype_iff_indicator (s := {i : Index | (F i).1 = true})
    (f := fun i => f (F i).2)

theorem slot_limit {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G))
    (f : E4 → E) (hc : Continuous f) (i : Index) :
    Tendsto (fun n => onSlot (F n) f i) atTop (𝓝 (onSlot G f i)) := by
  have hl := live_eventually ht i
  by_cases hi : (G i).1 = true
  · have hp : Tendsto (fun n => f (F n i).2) atTop (𝓝 (f (G i).2)) :=
      (hc.tendsto _).comp (position_limit ht i)
    rw [onSlot, ite_eq_left hi]
    refine hp.congr' ?_
    filter_upwards [hl] with n hn
    simp [onSlot, hn, hi]
  · rw [onSlot, ite_eq_right hi]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with n hn
    simp [onSlot, hn, hi]

/-- The volume estimate allows this many labels at radius `j`. -/
def capacity (N j : ℕ) : ℕ := N * (1 + j) ^ 4

private def majorant (N : ℕ) (B : ℝ) (i : Index) : ℝ :=
  if i.2 < capacity N i.1 then B / (1 + (i.1 : ℝ)) ^ 6 else 0

/-- Sum first over the finite row. Four powers pay for its length, leaving
the summable inverse-square series from `FourierGaps.SchwartzLimit`. -/
private theorem summable_majorant (N : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Summable (majorant N B) := by
  have hpos (i : Index) : 0 ≤ majorant N B i := by
    unfold majorant
    split <;> positivity
  have hz (j k : ℕ) (hk : k ∉ Finset.range (capacity N j)) : majorant N B (j, k) = 0 :=
    ite_eq_right (fun h => hk (Finset.mem_range.mpr h))
  refine (summable_prod_of_nonneg hpos).mpr ⟨fun j => summable_of_ne_finset_zero (hz j), ?_⟩
  have hs : Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) := by
    have h := (summable_nat_add_iff 1
      (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using h
  refine (hs.mul_left ((N : ℝ) * B)).congr fun j => ?_
  rw [tsum_eq_sum (hz j)]
  have he : ∀ k ∈ Finset.range (capacity N j),
      majorant N B (j, k) = B / (1 + (j : ℝ)) ^ 6 :=
    fun k hk => ite_eq_left (Finset.mem_range.mp hk)
  rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_range, nsmul_eq_mul, capacity]
  push_cast
  have hp : 0 < 1 + (j : ℝ) := by positivity
  field_simp

private theorem onSlot_bound {N : ℕ} {F : Family} (h : Valid (capacity N) F)
    {f : E4 → E} {B : ℝ} (hb : ∀ x : E4, (1 + ‖x‖) ^ 6 * ‖f x‖ ≤ B)
    (i : Index) : ‖onSlot F f i‖ ≤ majorant N (2 ^ 6 * B) i := by
  have hB : 0 ≤ B := le_trans (by positivity) (hb 0)
  unfold onSlot majorant
  split
  · rename_i hi
    rw [ite_eq_left (h.rank i hi), le_div_iff₀ (by positivity), mul_comm]
    calc
      (1 + (i.1 : ℝ)) ^ 6 * ‖f (F i).2‖ ≤
          (2 * (1 + ‖(F i).2‖)) ^ 6 * ‖f (F i).2‖ := by
        gcongr
        linarith only [h.far i hi, norm_nonneg (F i).2]
      _ ≤ 2 ^ 6 * B := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  · rw [norm_zero]
    split <;> positivity

/-- Dominated convergence on the common labels applies to both classes of tests. -/
theorem test_limit [CompleteSpace E] {N : ℕ} {F : ℕ → Family} {G : Family}
    {X : ℕ → Config} {Y : Config} (ht : Tendsto F atTop (𝓝 G))
    (hg : Valid (capacity N) G) (hy : Represents G Y)
    (h : ∀ n : ℕ, Valid (capacity N) (F n)) (hr : ∀ n : ℕ, Represents (F n) (X n))
    (f : E4 → E) (hc : Continuous f)
    (hdec : ∃ B : ℝ, ∀ x : E4, (1 + ‖x‖) ^ 6 * ‖f x‖ ≤ B) :
    Summable (fun i : Y.Site => f (Y.pos i)) ∧
      Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
        (𝓝 (∑' i : Y.Site, f (Y.pos i))) := by
  obtain ⟨B, hb⟩ := hdec
  have hB : 0 ≤ B := le_trans (by positivity) (hb 0)
  have hs := summable_majorant N (B := 2 ^ 6 * B) (by positivity)
  have he {P : Family} {W : Config} (hp : Valid (capacity N) P) (hw : Represents P W) :
      HasSum (fun i : W.Site => f (W.pos i)) (∑' i, onSlot P f i) :=
    (hasSum_onSlot hw f).mpr (hs.of_norm_bounded (onSlot_bound hp hb)).hasSum
  refine ⟨(he hg hy).summable, ?_⟩
  rw [(he hg hy).tsum_eq]
  have hl : Tendsto (fun n => ∑' i, onSlot (F n) f i) atTop (𝓝 (∑' i, onSlot G f i)) :=
    tendsto_tsum_of_dominated_convergence hs (slot_limit ht f hc)
      (Eventually.of_forall fun n => onSlot_bound (h n) hb)
  exact hl.congr fun n => (he (h n) (hr n)).tsum_eq.symm

end PointLimit

/-- The same open unit ball bound survives a vague limit. The test is one on
all limit occurrences in the ball and zero on the complement. This specializes
the argument of `MarkedGaps.Tail.unitBound_of_tendsto` to unmarked sites. -/
private theorem unit_bound_limit {Y : ℕ → Config} {Z : Config} {N : ℕ}
    (hv : Config.Vague Y Z) (hN : ∀ n, ((Y n).window 1).card ≤ N) :
    (Z.window 1).card ≤ N := by
  let K := Z.pos '' (↑(Z.window 1) : Set Z.Site)
  have hk : IsCompact K := ((Z.window 1).finite_toSet.image _).isCompact
  have hsub : K ⊆ Metric.ball (0 : E4) 1 := by
    rintro _ ⟨i, hi, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact Config.mem_window.mp hi
  obtain ⟨g, hg, hz, hgk, hgb⟩ := exists_continuous_one_zero_of_isCompact hk
    Metric.isOpen_ball.isClosed_compl (Set.disjoint_left.mpr fun _ h h' => h' (hsub h))
  have he (W : Config) :
      (∑' i : W.Site, g (W.pos i)) = ∑ i ∈ W.window 1, g (W.pos i) := by
    refine tsum_eq_sum fun i hi => hz ?_
    intro h
    rw [Metric.mem_ball, dist_zero_right] at h
    exact hi (Config.mem_window.mpr h)
  have hle (n : ℕ) : (∑' i : (Y n).Site, g ((Y n).pos i)) ≤ (N : ℝ) := by
    rw [he]
    calc
      _ ≤ ∑ _i ∈ (Y n).window 1, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hgb _).2
      _ = (((Y n).window 1).card : ℝ) := by simp
      _ ≤ N := by exact_mod_cast hN n
  have h1 (i : Z.Site) (hi : i ∈ Z.window 1) : g (Z.pos i) = 1 :=
    hg (Set.mem_image_of_mem _ hi)
  have h := le_of_tendsto' (hv g g.continuous hgk) hle
  rw [he, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/- The next two proofs adapt `MarkedGaps.Stationary.fourier_translate` and
`MarkedGaps.Stationary.gap_translate` to four dimensions. -/

/-- Modulation in cycle frequencies translates the Fourier transform.
The modulated test retains its value at zero and its support constraint. -/
private theorem fourier_translate (f : 𝓢(E4, ℂ)) (hc : HasCompactSupport f)
    (t : E4) :
    ∃ g : 𝓢(E4, ℂ), HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧
      g 0 = f 0 ∧ ∀ x : E4, (𝓕 g) x = (𝓕 f) (x + t) := by
  let m : E4 → ℂ := fun y =>
    Complex.exp (((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hm : ContDiff ℝ ∞ m := by
    have hi : ContDiff ℝ ∞ (fun y : E4 => ⟪t, y⟫_ℝ) :=
      (innerSL ℝ t).contDiff
    have hp : ContDiff ℝ ∞ (fun y : E4 => -2 * π * ⟪t, y⟫_ℝ) :=
      contDiff_const.mul hi
    have hz : ContDiff ℝ ∞
        (fun y : E4 => ((-2 * π * ⟪t, y⟫_ℝ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hp
    unfold m
    exact (hz.mul contDiff_const).cexp
  let g : E4 → ℂ := fun y => m y * f y
  have hg : tsupport g ⊆ tsupport f := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    change m y * f y ≠ 0 at hy
    exact subset_tsupport f (right_ne_zero_of_mul hy)
  have hk : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport g) hg
  let ψ : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := g) hk (hm.mul (f.smooth ⊤))
  have hψ (y : E4) : ψ y = m y * f y := rfl
  refine ⟨ψ, hk, hg, ?_, ?_⟩
  · simp [hψ, m]
  · intro x
    rw [SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_coe f,
      Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hty : ⟪t, y⟫_ℝ = ⟪y, t⟫_ℝ := real_inner_comm _ _
    simp only [hψ, m, smul_eq_mul, inner_add_right, hty]
    rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
      mul_assoc (Complex.exp _) (Complex.exp _)]

/-- Translating every occurrence preserves the unit gap. -/
theorem unitGap_translate {X : Config} (hg : X.UnitGap) (t : E4) :
    (X.translate t).UnitGap := by
  intro f hc hs
  obtain ⟨g, hk, hsub, hzero, hshift⟩ := fourier_translate f hc t
  have hsum := hg g hk (hsub.trans hs)
  change HasSum (fun i : X.Site => (𝓕 f) (X.pos i + t)) ((1 / 2 : ℂ) * f 0)
  simpa only [hshift, hzero] using hsum

open PointLimit

/-- A common bound on unit balls and the unit gap both pass to an extracted
subsequence limit. The limiting bound uses exactly the original constant. -/
theorem unitGap_subseq {X : ℕ → Config} {N : ℕ}
    (hb : ∀ n : ℕ, ∀ t : E4, (((X n).translate t).window 1).card ≤ N)
    (hg : ∀ n, (X n).UnitGap) :
    ∃ (s : ℕ → ℕ) (Z : Config), StrictMono s ∧ Config.Vague (X ∘ s) Z ∧
      (∀ t : E4, ((Z.translate t).window 1).card ≤ N) ∧ Z.UnitGap := by
  have hh (k : ℕ) : ∃ F : Family, Valid (capacity N) F ∧ Represents F (X k) :=
    PointLimit.encode (X k) (capacity N) (window_bound (hb k))
  choose F hF hr using hh
  obtain ⟨G, hG, s, hs, ht⟩ :=
    compact_family.tendsto_subseq (x := F) (fun k => (hF k).upper)
  have hvalid : Valid (capacity N) G := valid_limit ht hG (fun k => hF (s k))
  obtain ⟨Z, hz⟩ := represented hvalid
  have hv : Config.Vague (X ∘ s) Z := by
    intro f hc hk
    have hc' : Continuous (fun x : E4 => (1 + ‖x‖) ^ 6 * ‖f x‖) :=
      ((continuous_const.add continuous_norm).pow 6).mul hc.norm
    obtain ⟨B, hB⟩ := hk.isCompact.bddAbove_image hc'.continuousOn
    refine (test_limit (F := F ∘ s) (X := X ∘ s) ht hvalid hz
      (fun k => hF (s k)) (fun k => hr (s k)) f hc ⟨max 0 B, ?_⟩).2
    intro x
    by_cases hx : f x = 0
    · simpa only [hx, norm_zero, mul_zero] using (le_max_left (0 : ℝ) B)
    exact (hB (Set.mem_image_of_mem _ (subset_tsupport _ hx))).trans (le_max_right _ _)
  refine ⟨s, Z, hs, hv, fun t => unit_bound_limit (hv.translate t) (fun k => hb (s k) t), ?_⟩
  intro f hk hsub
  have hdec : ∃ B : ℝ, ∀ x : E4, (1 + ‖x‖) ^ 6 * ‖(𝓕 f) x‖ ≤ B := by
    refine ⟨(2 : ℝ) ^ 6 * ((Finset.Iic (6, 0)).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) (𝓕 f), fun x => ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (6, 0)) (k := 6) (n := 0) le_rfl le_rfl (𝓕 f) x)
  obtain ⟨hsum, hlim⟩ := test_limit (F := F ∘ s) (X := X ∘ s) ht hvalid hz
    (fun k => hF (s k)) (fun k => hr (s k)) (fun x => (𝓕 f) x) (𝓕 f).continuous hdec
  have he : (∑' i : Z.Site, (𝓕 f) (Z.pos i)) = (1 / 2 : ℂ) * f 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k => (hg (s k) f hk hsub).tsum_eq.symm)
  rw [← he]
  exact hsum.hasSum

/-- Every sequence of translates of a translation-bounded unit-gap configuration
has a vaguely convergent subsequence with the same two properties. -/
theorem translate_subseq {X : Config}
    (ht : X.TranslationBounded) (hg : X.UnitGap) (t : ℕ → E4) :
    ∃ (s : ℕ → ℕ) (Z : Config), StrictMono s ∧
      Config.Vague (fun n => X.translate (t (s n))) Z ∧ Z.TranslationBounded ∧ Z.UnitGap := by
  obtain ⟨N, hN⟩ := ht
  have hb (n : ℕ) (u : E4) : (((X.translate (t n)).translate u).window 1).card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hN (t n + u))
    intro i hi
    apply Config.mem_window.mpr
    simpa only [Config.translate, add_assoc] using Config.mem_window.mp hi
  obtain ⟨s, Z, hs, hv, hbZ, hgZ⟩ := unitGap_subseq (X := fun n => X.translate (t n))
    hb (fun n => unitGap_translate hg (t n))
  exact ⟨s, Z, hs, hv, ⟨N, hbZ⟩, hgZ⟩

end MarkedGaps.Ambient
