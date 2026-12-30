-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic
public import MarkedGaps.MatrixProduct
public import MarkedGaps.Window
public import MarkedGaps.PolyMatrix
public import MarkedGaps.Schur

/-!
# Finite projection inequalities for marked Fourier polynomials

Version 1.00. Apply the Schur product theorem to complementary sampling
matrices at scale `u`. Their constant diagonals yield the volume terms,
and the remaining products give integrals over frequency differences.
-/
@[expose] public section
noncomputable section

namespace MarkedGaps.TraceBridge

open MeasureTheory Window MatrixProduct
open scoped ComplexConjugate ComplexOrder

variable {X : Marked} {u : ℝ} {w v q : X.Site → ℂ} {E F H : Set Plane}

/-- Every finite sampling matrix on a bounded window is positive semidefinite,
even for arbitrary complex weights. -/
theorem K_posSemidef (w : X.Site → ℂ) (hE : Bornology.IsBounded E)
    (I : Finset X.Site) : (K X w E I).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro d
  obtain ⟨c, rfl⟩ := Subtype.val_injective.surjective_comp_right d
  rw [Schur.quadratic_form_eq_sum]
  simp only [Function.comp_apply]
  rw [PolyMatrix.K_quadratic_complex X w c hE I, Complex.nonneg_iff, Complex.ofReal_re]
  exact ⟨integral_nonneg fun _ => sq_nonneg _, rfl⟩

/-- To use a bound on site coefficients for a matrix indexed by a finset,
extend a vector from that finset to all sites. -/
private theorem complement_on_finset (I : Finset X.Site) [DecidableEq I]
    {A : Matrix I I ℂ} (ha : A.IsHermitian)
    (h : ∀ c : X.Site → ℂ,
      (∑ i : I, ∑ j : I, conj (c i.val) * c j.val * A i j).re ≤ u * ∑ i ∈ I, ‖c i‖ ^ 2) :
    ((u : ℂ) • (1 : Matrix I I ℂ) - A).PosSemidef := by
  refine Schur.complement_posSemidef ha fun d => ?_
  obtain ⟨c, rfl⟩ := Subtype.val_injective.surjective_comp_right d
  simpa only [← Finset.sum_coe_sort I, Function.comp_apply] using h c

/-- Positivity of the complement of the two jointly bounded sampling matrices. -/
theorem joint_complement (hE : Narrow E) (hF : Narrow F) (hEF : Joint X u w v E F)
    (I : Finset X.Site) [DecidableEq I] :
    ((u : ℂ) • (1 : Matrix I I ℂ) - (K X w E I + K X v F I)).PosSemidef := by
  apply complement_on_finset I
    ((PolyMatrix.K_isHermitian X w E I).add (PolyMatrix.K_isHermitian X v F I))
  intro c
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
  exact PolyMatrix.K_joint hE hF hEF c I

/-- Positivity of the complement for one sampling matrix. -/
theorem single_complement (hH : Narrow H) (hQ : Single X u q H)
    (I : Finset X.Site) [DecidableEq I] :
    ((u : ℂ) • (1 : Matrix I I ℂ) - K X q H I).PosSemidef :=
  complement_on_finset I (PolyMatrix.K_isHermitian X q H I)
    (fun c => PolyMatrix.K_single hH hQ c I)

/-- The finite three-projection inequality. The first two windows share a
joint bound, while the third need only satisfy its individual bound.
The unnormalized proof works without dividing by the positive density. -/
theorem three_projection (_hu : 0 < u)
    (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hE : Narrow E) (hF : Narrow F) (hH : Narrow H)
    (hEF : Joint X u w v E F) (hQ : Single X u q H)
    (I : Finset X.Site) (c : X.Site → ℂ) :
    ((volume.real E + volume.real F + volume.real H - u) * u) * (∑ i ∈ I, ‖c i‖ ^ 2) ≤
      (∫ x in E, ∫ y in H, ‖poly X (fun i => w i * conj (q i)) c I (x - y)‖ ^ 2) +
      (∫ x in F, ∫ y in H, ‖poly X (fun i => v i * conj (q i)) c I (x - y)‖ ^ 2) := by
  classical
  have ha (i : I) : (K X w E I + K X v F I) i i =
      (↑(volume.real E + volume.real F) : ℂ) := by
    rw [Matrix.add_apply, PolyMatrix.K_apply_self X w E I i (hw i.val),
      PolyMatrix.K_apply_self X v F I i (hv i.val), Complex.ofReal_add]
  have hb (i : I) := PolyMatrix.K_apply_self X q H I i (hq i.val)
  have h := Schur.scaled_schur_trace_lower_bound
    (joint_complement hE hF hEF I) (single_complement hH hQ I) (fun i => c i.val)
  simp only [ha, hb, Complex.ofReal_re] at h
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re] at h
  rw [← Finset.sum_coe_sort I, Finset.mul_sum, ← product_identity X w q c I hE.2.1 hH.2.1,
    ← product_identity X v q c I hF.2.1 hH.2.1]
  exact h

/-- The two-projection inequality is the empty second window case. -/
theorem two_projection (hu : 0 < u)
    (hw : ∀ i, ‖w i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hE : Narrow E) (hH : Narrow H)
    (hP : Single X u w E) (hQ : Single X u q H)
    (I : Finset X.Site) (c : X.Site → ℂ) :
    ((volume.real E + volume.real H - u) * u) * (∑ i ∈ I, ‖c i‖ ^ 2) ≤
      ∫ x in E, ∫ y in H, ‖poly X (fun i => w i * conj (q i)) c I (x - y)‖ ^ 2 := by
  have h0 : Narrow ∅ := ⟨isOpen_empty, Bornology.isBounded_empty, by simp⟩
  have hj : Joint X u w w E ∅ := by
    intro d J
    simpa using hP d J
  simpa using three_projection hu hw hw hq hE h0 hH hj hQ I c

end MarkedGaps.TraceBridge
