-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic
public import MarkedGaps.MatrixProduct
public import MarkedGaps.Window

/-!
# Finite Fourier sampling quadratic forms

Version 1.00. The integral Gram matrix represents polynomial energy on a bounded set.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.PolyMatrix

open MeasureTheory MatrixProduct
open scoped ComplexConjugate

private theorem norm_wave (p ξ : Plane) : ‖Window.wave p ξ‖ = 1 := by
  simp [Window.wave]

/-- Conjugation interchanges the two occurrence indices. -/
theorem K_isHermitian (X : Marked) (w : X.Site → ℂ) (E : Set Plane)
    (I : Finset X.Site) : (K X w E I).IsHermitian := by
  unfold Matrix.IsHermitian
  apply Matrix.ext
  intro i j
  change conj (K X w E I j i) = K X w E I i j
  unfold K
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp [mul_comm]

/-- A unit weight gives the area of the window on the diagonal. -/
theorem K_apply_self (X : Marked) (w : X.Site → ℂ) (E : Set Plane)
    (I : Finset X.Site) (i : I) (hw : ‖w i.val‖ = 1) :
    K X w E I i i = (volume.real E : ℂ) := by
  have h (ξ : Plane) :
      conj (w i.val * Window.wave (X.pos i.val) ξ) *
        (w i.val * Window.wave (X.pos i.val) ξ) = (1 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_mul, hw, norm_wave]
    simp
  unfold K
  simp_rw [h]
  rw [setIntegral_const, Complex.real_smul, mul_one]

/-- For unimodular weights the diagonal is constant. -/
theorem diag_K (X : Marked) (w : X.Site → ℂ) (E : Set Plane)
    (I : Finset X.Site) (hw : ∀ i, ‖w i‖ = 1) :
    Matrix.diag (K X w E I) = fun _ : I => (volume.real E : ℂ) := by
  funext i
  exact K_apply_self X w E I i (hw i.val)

/-- Continuous functions on the plane are integrable over bounded sets,
by restriction from their compact closures. -/
private theorem integrableOn_bounded {E : Set Plane}
    (hE : Bornology.IsBounded E) {f : Plane → ℂ} (hf : Continuous f) :
    IntegrableOn f E volume := by
  have hc : IntegrableOn f (closure E) volume :=
    hf.continuousOn.integrableOn_compact hE.isCompact_closure
  exact hc.mono_set subset_closure

private theorem integral_sum_bounded {ι : Type} [Fintype ι] {E : Set Plane}
    (hE : Bornology.IsBounded E) (f : ι → Plane → ℂ)
    (hf : ∀ i, Continuous (f i)) :
    (∫ ξ in E, ∑ i : ι, f i ξ) = ∑ i : ι, ∫ ξ in E, f i ξ := by
  apply integral_finsetSum
  intro i _
  exact integrableOn_bounded hE (hf i)

/-- Pointwise expansion of the squared modulus, with both sums indexed
by the subtype of occurrences used for the matrix. -/
private theorem poly_norm_sq_expand (X : Marked) (w c : X.Site → ℂ)
    (I : Finset X.Site) (ξ : Plane) :
    ((‖Window.poly X w c I ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : I, ∑ j : I, conj (c i.val) * c j.val *
        (conj (w i.val * Window.wave (X.pos i.val) ξ) *
          (w j.val * Window.wave (X.pos j.val) ξ)) := by
  have hp : Window.poly X w c I ξ =
      ∑ i : I, c i.val * (w i.val * Window.wave (X.pos i.val) ξ) := by
    unfold Window.poly
    simp only [mul_assoc]
    exact (Finset.sum_attach I
      (fun i => c i * (w i * Window.wave (X.pos i) ξ))).symm
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
    hp, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul]
  ring

/-- The complex quadratic form is the real polynomial energy embedded
in the complex numbers. Boundedness of the window suffices. -/
theorem K_quadratic_complex (X : Marked) (w c : X.Site → ℂ)
    {E : Set Plane} (hE : Bornology.IsBounded E) (I : Finset X.Site) :
    (∑ i : I, ∑ j : I, conj (c i.val) * c j.val * K X w E I i j) =
      Complex.ofReal (∫ ξ in E, ‖Window.poly X w c I ξ‖ ^ 2) := by
  let a : I → Plane → ℂ :=
    fun i ξ => w i.val * Window.wave (X.pos i.val) ξ
  let f : I → I → Plane → ℂ :=
    fun i j ξ => conj (c i.val) * c j.val * (conj (a i ξ) * a j ξ)
  have ha (i : I) : Continuous (a i) :=
    continuous_const.mul (continuous_wave (X.pos i.val))
  have hf (i j : I) : Continuous (f i j) :=
    continuous_const.mul ((Complex.continuous_conj.comp (ha i)).mul (ha j))
  have hs (i : I) : Continuous (fun ξ => ∑ j : I, f i j ξ) := by
    apply continuous_finsetSum
    intro j _
    exact hf i j
  calc
    _ = ∑ i : I, ∑ j : I, ∫ ξ in E, f i j ξ := by
      simp only [f, a, K, integral_const_mul]
    _ = ∫ ξ in E, ∑ i : I, ∑ j : I, f i j ξ := by
      rw [integral_sum_bounded hE (fun i ξ => ∑ j : I, f i j ξ) hs]
      exact Finset.sum_congr rfl fun i _ =>
        (integral_sum_bounded hE (f i) (hf i)).symm
    _ = _ := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
        (poly_norm_sq_expand X w c I ξ).symm)

/-- The real quadratic form on a narrow window is exactly the integral
of the squared modulus of the finite occurrence polynomial. -/
theorem K_quadratic (X : Marked) (w c : X.Site → ℂ)
    {E : Set Plane} (hE : Window.Narrow E) (I : Finset X.Site) :
    (∑ i : I, ∑ j : I, conj (c i.val) * c j.val * K X w E I i j).re =
      ∫ ξ in E, ‖Window.poly X w c I ξ‖ ^ 2 := by
  simpa only [Complex.ofReal_re] using
    congrArg Complex.re (K_quadratic_complex X w c hE.2.1 I)

/-- Transfer the single-window polynomial bound to the matrix entries. -/
theorem K_single {X : Marked} {u : ℝ} {w : X.Site → ℂ} {E : Set Plane}
    (hE : Window.Narrow E) (hs : Window.Single X u w E)
    (c : X.Site → ℂ) (I : Finset X.Site) :
    (∑ i : I, ∑ j : I, conj (c i.val) * c j.val * K X w E I i j).re ≤
      u * ∑ i ∈ I, ‖c i‖ ^ 2 := by
  rw [K_quadratic X w c hE I]
  exact hs c I

/-- Transfer the joint polynomial bound to the two matrix quadratic forms
on the same finite set of occurrences. -/
theorem K_joint {X : Marked} {u : ℝ} {w v : X.Site → ℂ} {E F : Set Plane}
    (hE : Window.Narrow E) (hF : Window.Narrow F)
    (hj : Window.Joint X u w v E F) (c : X.Site → ℂ) (I : Finset X.Site) :
    (∑ i : I, ∑ j : I, conj (c i.val) * c j.val * K X w E I i j).re +
      (∑ i : I, ∑ j : I, conj (c i.val) * c j.val * K X v F I i j).re ≤
        u * ∑ i ∈ I, ‖c i‖ ^ 2 := by
  rw [K_quadratic X w c hE I, K_quadratic X v c hF I]
  exact hj c I

end MarkedGaps.PolyMatrix
