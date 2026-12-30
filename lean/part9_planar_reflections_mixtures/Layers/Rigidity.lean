-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Definitions
public import Layers.Mixed
public import Layers.Geometry

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


/-- Subfamily estimate from the single-label argument of Z, Part II and Y,
Part II. The ratio uses finite sets of layers carrying the given label.
These sets need not include every occurrence in a disk. Other layers'
areas are subject only to the uniform global ceiling of two. -/
def LabelEstimate : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ i a, Label (D.basis i) a → 1 / 2 < ‖a‖ ^ 2 → ‖a‖ ^ 2 ≤ 0.578 →
    ∃ (S : ℕ → Finset D.Layer) (U : ℝ),
      (∀ n j, j ∈ S n → a ∈ DualLattice2 (D.basis j)) ∧
      Tendsto (fun n => ((S n).card : ℝ) / ∑ j ∈ S n, (area2 (D.basis j) / 2)⁻¹)
        atTop (𝓝 U) ∧
      π * √(‖a‖ ^ 2 * (1 - ‖a‖ ^ 2)) / (2 * arcsin (√(‖a‖ ^ 2))) ≤ U

/-- Tagged-layer compactness in Z Part II. If squared reciprocal lengths
on the tagged layers converge to a positive limit, that squared length
occurs on a layer of some exact vague limit of translates of `X`. -/
def TaggedCompactness : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ (s : ℕ → D.Layer) (x : ℕ → ℝ) (r : ℝ), 0 < r →
      (∀ n, HasSq (D.basis (s n)) (x n)) → Tendsto x atTop (𝓝 r) →
      ∃ (t : ℕ → E4) (Y : Config) (E : PlanarLayerDecomp Y),
        Config.Vague (fun n => X.translate (t n)) Y ∧ Exact Y ∧ Areas E 2 ∧
        ∃ i, HasSq (E.basis i) r

theorem ratio_upper {I : Type} (u : I → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ j, 0 < u j) (hmax : ∀ j, u j ≤ C) (S : Finset I) :
    (S.card : ℝ) / (∑ j ∈ S, (u j)⁻¹) ≤ C := by
  by_cases hs : S.Nonempty
  · have hw : 0 < ∑ j ∈ S, (u j)⁻¹ :=
      Finset.sum_pos (fun j _ => inv_pos.mpr (hu j)) hs
    rw [div_le_iff₀ hw, Finset.mul_sum]
    calc
      (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        rw [← div_eq_mul_inv, le_div_iff₀ (hu j), one_mul]
        exact hmax j
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, hC]

theorem mixed_exact (hJ : SmallAreas) (hZ : ShortRigidity)
    (hH : TranslationRigidity) (hL : LabelEstimate) (hT : TaggedCompactness) :
    MixedRigidity := by
  intro X hX D hA hcrit
  by_cases hs : Short D
  · exact hZ hX D hA hs
  by_cases hall : Areas D (√3)
  · exact hJ hX D hall
  unfold Areas at hall
  push Not at hall
  let I := {i : D.Layer // √3 < area2 (D.basis i)}
  obtain ⟨i₀, hi₀⟩ := hall
  let : Nonempty I := ⟨⟨i₀,hi₀⟩⟩
  let u : I → ℝ := fun i => area2 (D.basis i.val) / 2
  choose x hx using fun i : I => hcrit i.val i.property
  have hmin (i : I) : 1 / 2 < x i :=
    lt_of_not_ge fun h => hs ⟨i.val, x i, (hx i).1, h⟩
  have hbound : Mixed.SingleLabelBound u x := by
    intro i hxi C hc hmajor
    obtain ⟨a,ha,he⟩ := (hx i).1
    obtain ⟨S,U,_,ht,hlo⟩ := hL hX D hA i.val a ha (he.symm ▸ hmin i) (he.symm ▸ hxi)
    rw [he] at hlo
    refine ⟨U, le_of_tendsto ht (Eventually.of_forall fun n => ?_),
      (Mixed.linear_le_lens (hmin i).le hxi).trans hlo⟩
    apply ratio_upper (fun j => area2 (D.basis j) / 2)
      (le_trans (by positivity) hc) _ _ (S n)
    · intro j
      exact half_pos (abs_pos.mpr (det2_ne_zero_of_indep (D.indep j)))
    · intro j
      rcases le_or_gt (area2 (D.basis j)) (√3) with h|h
      · exact (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)).trans hc
      · exact hmajor ⟨j,h⟩
  obtain ⟨s,hs'⟩ := Mixed.exists_tendsto_half hmin (fun i => (hx i).2.2)
    (fun i => (hx i).2.1) hbound
  obtain ⟨t,Y,E,hv,hy,he,i,hi⟩ := hT hX D hA (fun n => (s n).val)
    (fun n => x (s n)) (1 / 2) (by norm_num) (fun n => (hx (s n)).1) hs'
  exact hH hX t hv (hZ hy E he ⟨i,_,hi,le_rfl⟩)

/-- When all layers are congruent, a single large layer is automatically
exclusive. This reduces Theorem 1 to Proposition 4 without any stationarity. -/
theorem theorem1 (hJ : SmallAreas) (hP : SelectedRigidity)
    {X : Config} (hX : Exact X) (D : PlanarLayerDecomp X)
    (hA : Areas D 2) (hclass : OneClass D) : X.Rigid := by
  by_cases h : Areas D (√3)
  · exact hJ hX D h
  unfold Areas at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact hP hX D hA i hi.le (fun _ _ _ _ _ j _ => hclass i j)

theorem separated_exact (hJ : SmallAreas) (hZ : ShortRigidity) (hP : SelectedRigidity)
    {X : Config} (hX : Exact X) (D : PlanarLayerDecomp X)
    (hA : Areas D 2) (hsep : Separate D) : X.Rigid := by
  by_cases h : Areas D (√3)
  · exact hJ hX D h
  by_cases hs : Short D
  · exact hZ hX D hA hs
  unfold Areas at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply hP hX D hA i hi.le
  intro j hij a ha hlt k hk
  have hj : HasSq (D.basis j) (‖a‖ ^ 2) := ⟨a,ha,rfl⟩
  exact hij.trans (hsep j k _ hj ⟨a,⟨hk,ha.2⟩,rfl⟩
    (lt_of_not_ge fun hle => hs ⟨j,_,hj,hle⟩) (by nlinarith [norm_nonneg a]))

end Layers
