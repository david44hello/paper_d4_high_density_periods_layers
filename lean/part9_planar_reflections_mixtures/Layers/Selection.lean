-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Common
public import Layers.Marks
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open FourierTransform
open scoped SchwartzMap Matrix

theorem rotated_frame (R : E2 ≃ₗᵢ[ℝ] E2) (b : Frame2) :
    Lattice2 (R ∘ b) = R '' Lattice2 b := by
  unfold Lattice2
  rw [← Set.range_comp]
  congr 1
  ext n
  simp [shift2]

theorem area_congruent {b c : Frame2} (hb : LinearIndependent ℝ b)
    (hc : LinearIndependent ℝ c) (h : Congruent b c) : area2 b = area2 c := by
  obtain ⟨R,hR⟩ := h
  have hi : LinearIndependent ℝ (R ∘ b) :=
    hb.map' R.toLinearEquiv.toLinearMap R.toLinearEquiv.ker
  have he : area2 (R ∘ b) = area2 b := by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    unfold area2
    rw [sq_abs, sq_abs]
    have e (c : Frame2) : (det2 c) ^ 2 = ‖c 0‖ ^ 2 * ‖c 1‖ ^ 2 - ⟪c 0,c 1⟫_ℝ ^ 2 :=
      det2_sq_eq (c 0) (c 1)
    simp [e, R.inner_map_map]
  exact he.symm.trans (area_eq_of_same hi hc ((rotated_frame R b).trans hR.symm))

theorem transport_label {b c : Frame2} {R : E2 ≃ₗᵢ[ℝ] E2}
    (hR : Lattice2 c = R '' Lattice2 b) (a : E2) :
    R a ∈ DualLattice2 c ↔ a ∈ DualLattice2 b := by
  constructor
  · intro h n
    have hr : R (shift2 b n) ∈ Lattice2 c := by
      rw [hR]
      exact ⟨_,⟨n,rfl⟩,rfl⟩
    obtain ⟨m,hm⟩ := hr
    rw [← R.inner_map_map a, ← hm]
    exact h m
  · intro h n
    have hn : shift2 c n ∈ R '' Lattice2 b := by rw [← hR]; exact ⟨n,rfl⟩
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := hn
    rw [← hm,R.inner_map_map]
    exact h m

abbrev Chosen {X : Config} (D : PlanarLayerDecomp X) (i : D.Layer) :=
  {j : D.Layer // Congruent (D.basis i) (D.basis j)}

variable {X : Config} {D : PlanarLayerDecomp X} {i : D.Layer}

/-- Restrict the coefficient identity to an exclusive class, including
the case in which no layer carries the given label. -/
theorem selected_sum (hH : Horizontal) (hX : Exact X) (hA : Areas D 2)
    (hx : Exclusive D i) {φ : 𝓢(E2, ℂ)} {a : E2} (ha : a ≠ 0) (h1 : ‖a‖ < 1)
    (ht : Test (‖a‖ ^ 2) φ) :
    HasSum (fun p : {j : Chosen D i // a ∈ DualLattice2 (D.basis j.val)} =>
      (𝓕 φ) (D.transverse p.val.val) * Marks.chi (D.offset p.val.val) a) 0 := by
  let I := {j : Chosen D i // a ∈ DualLattice2 (D.basis j.val)}
  cases isEmpty_or_nonempty I with
  | inl empty => exact hasSum_empty
  | inr h =>
    obtain ⟨j,hj⟩ := h
    have hfull : ∀ k : Carries D a, Congruent (D.basis i) (D.basis k.val) :=
      fun k => hx _ j.property a ⟨hj,ha⟩ h1 _ k.property
    let e : I ≃ Carries D a :=
      { toFun := fun k => ⟨k.val.val,k.property⟩
        invFun := fun k => ⟨⟨k.val,hfull k⟩,k.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum := (e.hasSum_iff.mpr ((hH hX D hA φ).2 a ha h1 ht)).mul_left
      ((area2 (D.basis i) / 2 : ℝ) : ℂ)
    rw [mul_zero] at hsum
    refine hsum.congr_fun fun k => ?_
    have he := area_congruent (D.indep i) (D.indep k.val.val) k.val.property
    have hn : 0 < area2 (D.basis i) := abs_pos.mpr (det2_ne_zero_of_indep (D.indep i))
    have hz : ((area2 (D.basis i) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hn).ne'
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, ← he, ← mul_assoc, mul_inv_cancel₀ hz,
      one_mul]

/-- A unique unordered pair at one length can be used across both orientations. -/
def UniqueLine (b : Frame2) (v : E2) : Prop :=
  ∀ a : E2, a ≠ 0 → ‖a‖ ^ 2 = ‖v‖ ^ 2 →
    (a ∈ DualLattice2 b ↔ a = v ∨ a = -v)

theorem unique_transport {b c : Frame2} {R : E2 ≃ₗᵢ[ℝ] E2}
    (hR : Lattice2 c = R '' Lattice2 b) {v : E2} (h : UniqueLine b v) :
    UniqueLine c (R v) := by
  intro a ha he
  obtain ⟨a,rfl⟩ := R.surjective a
  rw [R.norm_map, R.norm_map] at he
  rw [transport_label hR, h a (fun hn => ha (by rw [hn,map_zero])) he,
    ← map_neg, R.injective.eq_iff, R.injective.eq_iff]

def SiteMarkGap {P : Type} (pos : P → E2) (d : ℝ) (M : P → Marks.Mat) : Prop :=
  ∀ φ : 𝓢(E2, ℂ), Test d φ → ∀ r s, HasSum (fun p => (𝓕 φ) (pos p) * M p r s) 0

end Layers
