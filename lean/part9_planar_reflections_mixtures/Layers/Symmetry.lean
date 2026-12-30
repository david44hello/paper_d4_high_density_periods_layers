-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Selection
public import Layers.Examples
public import Layers.Shared

/-!
# Section 8.1. A shared short label fixes the type

Assume the class is exclusive and the first reduced reciprocal vector
has squared length greater than 1/2. For a rectangle or an equilateral
triangle, choose the shared short label as the first reciprocal generator.
Within the class its length determines the Gram matrix of the resulting
pair. Reflection in that first generator preserves the lattice, so the
two possible orientations give the same type.
-/

@[expose] public section
noncomputable section

namespace Layers
open FourierGaps
open scoped InnerProductSpace

variable {X : Config}

/-- Taking the reciprocal twice recovers the original lattice. -/
theorem dualLattice2_dualBasis2 {b : Frame2} (hb : LinearIndependent ℝ b) :
    DualLattice2 (dualBasis2 b) = Lattice2 b := by
  obtain ⟨hd, _, _, hp⟩ := dualBasis2_spec b hb
  obtain ⟨_, hg, _, hq⟩ := dualBasis2_spec _ hd
  rw [← hg]
  have he : dualBasis2 (dualBasis2 b) = b := by
    let B : Module.Basis (Fin 2) ℝ E2 :=
      basisOfLinearIndependentOfCardEqFinrank hd (by simp [finrank_euclideanSpace])
    funext i
    have hi (j : Fin 2) : ⟪dualBasis2 (dualBasis2 b) i, B j⟫_ℝ = ⟪b i, B j⟫_ℝ := by
      rw [show B j = dualBasis2 b j by simp [B], hq, real_inner_comm (dualBasis2 b j), hp]
      simp [eq_comm]
    apply ext_inner_right ℝ
    intro x
    rw [← B.sum_repr x]
    simp only [inner_sum, real_inner_smul_right, hi]
  rw [he]

theorem lattice2_eq_of_dual_eq {b c : Frame2}
    (hb : LinearIndependent ℝ b) (hc : LinearIndependent ℝ c)
    (h : DualLattice2 b = DualLattice2 c) : Lattice2 b = Lattice2 c := by
  have he : Lattice2 (dualBasis2 b) = Lattice2 (dualBasis2 c) := by
    rw [(dualBasis2_spec b hb).2.1, (dualBasis2_spec c hc).2.1, h]
  rw [← dualLattice2_dualBasis2 hb, ← dualLattice2_dualBasis2 hc]
  exact Set.Subset.antisymm (fun _ => label_of_same he) (fun _ => label_of_same he.symm)

/-! ## The two orientations of a generating pair -/

private lemma eq_of_inner_det2 {a u v : E2} (ha : a ≠ 0)
    (hi : ⟪a, u⟫_ℝ = ⟪a, v⟫_ℝ) (hd : det2 ![a, u] = det2 ![a, v]) : u = v := by
  have hz : det2 ![a, u - v] = 0 := by
    simp [det2] at hd ⊢
    linear_combination hd
  have he := det2_sq_eq a (u - v)
  rw [hz, inner_sub_right, hi, sub_self] at he
  by_contra h
  have hp := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)))
  linarith

/-- In the reversed orientation the second generator reflects to its
negative for a rectangle, and to its complement for an equilateral pair. -/
private lemma lattice2_eq_of_companions {a u v : E2} (ha : a ≠ 0)
    (hn : ‖u‖ ^ 2 = ‖v‖ ^ 2) (hi : ⟪a, u⟫_ℝ = ⟪a, v⟫_ℝ)
    (hs : ⟪a, u⟫_ℝ = 0 ∨ 2 * ⟪a, u⟫_ℝ = ‖a‖ ^ 2) :
    Lattice2 ![a, u] = Lattice2 ![a, v] := by
  have hd : det2 ![a, u] ^ 2 = det2 ![a, v] ^ 2 := by
    rw [det2_sq_eq, det2_sq_eq, hn, hi]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with he | he
  · rw [eq_of_inner_det2 ha hi he]
  rcases hs with h | h
  · have hu : u = -v := by
      apply eq_of_inner_det2 ha
      · rw [inner_neg_right, ← hi, h, neg_zero]
      · rw [he]
        simp [det2]
        ring
    rw [hu]
    simpa using lattice2_unimodular ![a, v] 1 0 0 (-1) (by norm_num)
  · have hu : u = a - v := by
      apply eq_of_inner_det2 ha
      · rw [inner_sub_right, real_inner_self_eq_norm_sq, ← hi]
        linarith
      · rw [he]
        simp [det2]
        ring
    rw [hu]
    simpa [sub_eq_add_neg] using lattice2_unimodular ![a, v] 1 0 1 (-1) (by norm_num)

/-! ## Choosing a short label as first generator -/

/-- The sum of the squared lengths and the inner product stay fixed
when changing the first generator. The last condition allows reflection. -/
private def HasCompanion (L : Set E2) (s d : ℝ) (a : E2) : Prop :=
  ∃ u, Lattice2 ![a, u] = L ∧ ‖a‖ ^ 2 + ‖u‖ ^ 2 = s ∧
    ⟪a, u⟫_ℝ = d ∧ (d = 0 ∨ 2 * d = ‖a‖ ^ 2)

private lemma HasCompanion.neg {L : Set E2} {s d : ℝ} {a : E2}
    (h : HasCompanion L s d a) : HasCompanion L s d (-a) := by
  obtain ⟨u, hg, hn, hi, hs⟩ := h
  refine ⟨-u, ?_, by rwa [norm_neg, norm_neg], by simpa using hi, by rwa [norm_neg]⟩
  rw [← hg]
  simpa using lattice2_unimodular ![a, u] (-1) 0 0 (-1) (by norm_num)

private lemma HasCompanion.map {L : Set E2} {s d : ℝ} {a : E2}
    (h : HasCompanion L s d a) (U : E2 ≃ₗᵢ[ℝ] E2) : HasCompanion (U '' L) s d (U a) := by
  obtain ⟨u, hg, hn, hi, hs⟩ := h
  refine ⟨U u, ?_, by rwa [U.norm_map, U.norm_map], by rwa [U.inner_map_map],
    by rwa [U.norm_map]⟩
  rw [← hg, ← rotated_frame]
  exact congrArg Lattice2 (by funext i; fin_cases i <;> rfl)

private theorem short_has_companion {L : Set E2} (R : ReducedBasis2 L)
    (hx : 1 / 2 < ‖R.v‖ ^ 2)
    (hshape : ‖R.v - R.w‖ ^ 2 = ‖R.v‖ ^ 2 + ‖R.w‖ ^ 2 ∨
      ‖R.v‖ ^ 2 = ‖R.w‖ ^ 2 ∧ ‖R.w‖ ^ 2 = ‖R.v - R.w‖ ^ 2)
    {a : E2} (ha : a ∈ L) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) :
    HasCompanion L (‖R.v‖ ^ 2 + ‖R.w‖ ^ 2) ⟪R.v, R.w⟫_ℝ a := by
  have hz := norm_sub_sq_real R.v R.w
  have hv : HasCompanion L (‖R.v‖ ^ 2 + ‖R.w‖ ^ 2) ⟪R.v, R.w⟫_ℝ R.v := by
    refine ⟨R.w, R.gen, rfl, rfl, ?_⟩
    rcases hshape with h | ⟨_, h⟩
    · left; linarith
    · right; linarith
  have hw : HasCompanion L (‖R.v‖ ^ 2 + ‖R.w‖ ^ 2) ⟪R.v, R.w⟫_ℝ R.w := by
    refine ⟨R.v, ?_, add_comm _ _, real_inner_comm _ _, ?_⟩
    · refine Eq.trans ?_ R.gen
      simpa using lattice2_unimodular ![R.v, R.w] 0 1 1 0 (by norm_num)
    · rcases hshape with h | ⟨h, h'⟩
      · left; linarith
      · right; linarith
  have hd (hlt : ‖R.w - R.v‖ < 1) :
      HasCompanion L (‖R.v‖ ^ 2 + ‖R.w‖ ^ 2) ⟪R.v, R.w⟫_ℝ (R.w - R.v) := by
    rw [norm_sub_rev R.w R.v] at hlt
    rcases hshape with h | ⟨h, h'⟩
    · -- A rectangular diagonal is too long.
      exfalso
      nlinarith [R.le_vw, norm_nonneg (R.v - R.w)]
    refine ⟨R.w, ?_, ?_, ?_, Or.inr ?_⟩
    · refine Eq.trans ?_ R.gen
      simpa [sub_eq_neg_add] using lattice2_unimodular ![R.v, R.w] (-1) 1 0 1 (by norm_num)
    · rw [norm_sub_rev R.w R.v, ← h', ← h]
    · rw [inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    · rw [norm_sub_rev R.w R.v]
      linarith
  rcases short_vectors_in_reduced R hx ha ha0 ha1 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hv
  · exact hv.neg
  · exact hw
  · exact hw.neg
  · exact hd ha1
  · rw [norm_neg] at ha1
    exact (hd ha1).neg

/-- Suppose the first reduced basis vector of a rectangular or equilateral
lattice has squared length greater than 1/2. Two orthogonal images of that
lattice coincide if they share a nonzero vector of length below one. -/
theorem ReducedBasis2.image_eq_of_shared_short {L : Set E2} (R : ReducedBasis2 L)
    (hx : 1 / 2 < ‖R.v‖ ^ 2)
    (hshape : ‖R.v - R.w‖ ^ 2 = ‖R.v‖ ^ 2 + ‖R.w‖ ^ 2 ∨
      ‖R.v‖ ^ 2 = ‖R.w‖ ^ 2 ∧ ‖R.w‖ ^ 2 = ‖R.v - R.w‖ ^ 2)
    {U V : E2 ≃ₗᵢ[ℝ] E2} {a : E2} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (hu : a ∈ U '' L) (hv : a ∈ V '' L) : U '' L = V '' L := by
  have pair (T : E2 ≃ₗᵢ[ℝ] E2) (h : a ∈ T '' L) :
      HasCompanion (T '' L) (‖R.v‖ ^ 2 + ‖R.w‖ ^ 2) ⟪R.v, R.w⟫_ℝ a := by
    obtain ⟨x, hxL, he⟩ := h
    have hx0 : x ≠ 0 := fun h0 => ha0 (by rw [← he, h0, map_zero])
    have hx1 : ‖x‖ < 1 := by rwa [← T.norm_map x, he]
    rw [← he]
    exact (short_has_companion R hx hshape hxL hx0 hx1).map T
  obtain ⟨u, hgu, hnu, hiu, hs⟩ := pair U hu
  obtain ⟨v, hgv, hnv, hiv, _⟩ := pair V hv
  rw [← hgu, ← hgv]
  exact lattice2_eq_of_companions ha0 (add_left_cancel (hnu.trans hnv.symm))
    (hiu.trans hiv.symm) (by rwa [hiu])

/-! ## From an exclusive class to an isolated type -/

theorem dualLattice2_eq_image {b c : Frame2} {U : E2 ≃ₗᵢ[ℝ] E2}
    (hU : Lattice2 c = U '' Lattice2 b) : DualLattice2 c = U '' DualLattice2 b := by
  ext a
  obtain ⟨x, rfl⟩ := U.surjective a
  rw [transport_label hU]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact U.injective he ▸ hy

variable {D : PlanarLayerDecomp X} {i : D.Layer}

/-- The reduced reciprocal basis can be given on any representative
of the exclusive class, including a scaled reference lattice. -/
theorem Exclusive.isolatedType_of_reference (hex : Exclusive D i) {b : Frame2}
    (hbi : Congruent b (D.basis i)) (R : ReducedBasis2 (DualLattice2 b))
    (hx : 1 / 2 < ‖R.v‖ ^ 2)
    (hshape : ‖R.v - R.w‖ ^ 2 = ‖R.v‖ ^ 2 + ‖R.w‖ ^ 2 ∨
      ‖R.v‖ ^ 2 = ‖R.w‖ ^ 2 ∧ ‖R.w‖ ^ 2 = ‖R.v - R.w‖ ^ 2) :
    IsolatedType D i := by
  intro a ha ha1 j hj
  obtain ⟨U, hU⟩ := hbi.trans (hex i (.refl _) a ha ha1 j hj)
  obtain ⟨V, hV⟩ := hbi
  apply lattice2_eq_of_dual_eq (D.indep j) (D.indep i)
  rw [dualLattice2_eq_image hU, dualLattice2_eq_image hV]
  exact R.image_eq_of_shared_short hx hshape ha.2 ha1
    (by rwa [← dualLattice2_eq_image hU]) (by rw [← dualLattice2_eq_image hV]; exact ha.1)

/-- Proposition 4, Section 8.1. In an exclusive class, suppose the reduced
reciprocal basis gives a rectangle (including a square) or an equilateral
triangle and its first vector has squared length greater than 1/2.
Then each short label isolates the given type. -/
theorem Exclusive.isolatedType_of_reduced (hex : Exclusive D i)
    (R : ReducedBasis2 (DualLattice2 (D.basis i))) (hx : 1 / 2 < ‖R.v‖ ^ 2)
    (hshape : ‖R.v - R.w‖ ^ 2 = ‖R.v‖ ^ 2 + ‖R.w‖ ^ 2 ∨
      ‖R.v‖ ^ 2 = ‖R.w‖ ^ 2 ∧ ‖R.w‖ ^ 2 = ‖R.v - R.w‖ ^ 2) :
    IsolatedType D i :=
  hex.isolatedType_of_reference (.refl _) R hx hshape

theorem Exclusive.isolatedType_of_equilateral (hex : Exclusive D i)
    (R : ReducedBasis2 (DualLattice2 (D.basis i))) (hx : 1 / 2 < ‖R.v‖ ^ 2)
    (hxy : ‖R.v‖ ^ 2 = ‖R.w‖ ^ 2) (hyz : ‖R.w‖ ^ 2 = ‖R.v - R.w‖ ^ 2) :
    IsolatedType D i :=
  hex.isolatedType_of_reduced R hx (.inr ⟨hxy, hyz⟩)

/-- For triangular direct lattices of area at most two, both the reduced
shape and the strict lower bound follow from the reference lattice. -/
theorem Exclusive.isolatedType_of_triangular (hex : Exclusive D i)
    (ht : Triangular (D.basis i)) (ha : area2 (D.basis i) ≤ 2) : IsolatedType D i := by
  obtain ⟨r, hr, hc⟩ := triangular_iff_scaledCopy.mp ht
  obtain ⟨R, hR⟩ := triangularBasis_reduced
  have hx := ht.half_lt ha (hc.hasSq (R.rescale hr).hasSq_v)
  apply hex.isolatedType_of_reference hc (R.rescale hr) hx
  right
  have he (x : ℝ) (hm : x ∈ R.squares) : x = 4 / 3 := by
    rwa [hR, Set.mem_singleton_iff] at hm
  have hv := he (‖R.v‖ ^ 2) (by simp [ReducedBasis2.squares])
  have hw := he (‖R.w‖ ^ 2) (by simp [ReducedBasis2.squares])
  have hz := he (‖R.v - R.w‖ ^ 2) (by simp [ReducedBasis2.squares])
  simp [ReducedBasis2.rescale, ← smul_sub, norm_smul, mul_pow, hv, hw, hz]

/-- In a mixture of triangular lattices of area at most two, each type is
isolated, even when the scales and orientations vary across the layers. -/
theorem isolatedTypes_of_triangular (D : PlanarLayerDecomp X) (ha : Areas D 2)
    (ht : ∀ j, Triangular (D.basis j)) (i : D.Layer) : IsolatedType D i := by
  have hex : Exclusive D i := by
    intro j hij a hj hlt k hk
    have hs : HasSq (D.basis j) (‖a‖ ^ 2) := ⟨a, hj, rfl⟩
    exact hij.trans (separate_of_triangular D ha ht j k _ hs ⟨a, ⟨hk, hj.2⟩, rfl⟩
      ((ht j).half_lt (ha j) hs) (by nlinarith [norm_nonneg a]))
  exact hex.isolatedType_of_triangular (ht i) (ha i)

/-- The occurrence set of every short label is the entire type. -/
theorem IsolatedType.mem_iff (hi : IsolatedType D i) {a : E2}
    (ha : Label (D.basis i) a) (ha1 : ‖a‖ < 1) {j : D.Layer} :
    a ∈ DualLattice2 (D.basis j) ↔ Lattice2 (D.basis j) = Lattice2 (D.basis i) :=
  ⟨hi a ha ha1 j, fun h => label_of_same h.symm ha.1⟩

open FourierTransform
open scoped SchwartzMap

/-- Under horizontal averaging, all short labels of the isolated type
give unweighted identities on the same subset of layers. -/
theorem IsolatedType.selected_sum (hi : IsolatedType D i) (hH : Horizontal)
    (hX : Exact X) (hA : Areas D 2) {φ : 𝓢(E2, ℂ)} {a : E2}
    (ha : Label (D.basis i) a) (ha1 : ‖a‖ < 1) (ht : Test (‖a‖ ^ 2) φ) :
    HasSum (fun j : {j : D.Layer // Lattice2 (D.basis j) = Lattice2 (D.basis i)} =>
      (𝓕 φ) (D.transverse j.val) * Marks.chi (D.offset j.val) a) 0 := by
  let I := {j : D.Layer // Lattice2 (D.basis j) = Lattice2 (D.basis i)}
  let e : I ≃ Carries D a :=
    { toFun := fun j => ⟨j.val, (hi.mem_iff ha ha1).mpr j.property⟩
      invFun := fun j => ⟨j.val, (hi.mem_iff ha ha1).mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum := (e.hasSum_iff.mpr ((hH hX D hA φ).2 a ha.2 ha1 ht)).mul_left
    ((area2 (D.basis i) / 2 : ℝ) : ℂ)
  rw [mul_zero] at hsum
  refine hsum.congr_fun fun j => ?_
  have he := area2_eq_of_lattice_eq j.property
  have hn : 0 < area2 (D.basis i) := abs_pos.mpr (det2_ne_zero_of_indep (D.indep i))
  have hz : ((area2 (D.basis i) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hn).ne'
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, he, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

end Layers
