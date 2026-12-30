-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import MarkedGaps.Window

/-!
# Products of finite Fourier sampling matrices

The quadratic form for the entrywise product of one matrix with the conjugate
of another is a double integral of the squared norm of a Fourier polynomial.
The matrices here have no density normalization.
-/
@[expose] public section
noncomputable section

namespace MarkedGaps.MatrixProduct

open MeasureTheory FourierTransform
open scoped ComplexConjugate InnerProductSpace

/-- The Gram matrix of the weighted waves over a frequency set. -/
def K (X : Marked) (w : X.Site → ℂ) (E : Set Plane) (I : Finset X.Site) : Matrix I I ℂ :=
  fun i j => ∫ ξ in E, conj (w i.val * Window.wave (X.pos i.val) ξ) *
    (w j.val * Window.wave (X.pos j.val) ξ)

theorem wave_sub (p x y : Plane) :
    Window.wave p (x - y) = Window.wave p x * conj (Window.wave p y) := by
  unfold Window.wave
  rw [inner_sub_left, show -(⟪x, p⟫_ℝ - ⟪y, p⟫_ℝ) = -⟪x, p⟫_ℝ - -⟪y, p⟫_ℝ by abel,
    AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

theorem continuous_wave (p : Plane) : Continuous (Window.wave p) := by
  unfold Window.wave
  exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))

theorem continuous_poly (X : Marked) (w c : X.Site → ℂ) (I : Finset X.Site) :
    Continuous (Window.poly X w c I) := by
  unfold Window.poly
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_wave _)

private def entry (X : Marked) (w : X.Site → ℂ) (i j : X.Site) (ξ : Plane) : ℂ :=
  conj (w i * Window.wave (X.pos i) ξ) * (w j * Window.wave (X.pos j) ξ)

private theorem continuous_entry (X : Marked) (w : X.Site → ℂ) (i j : X.Site) :
    Continuous (entry X w i j) :=
  (continuous_const.mul (continuous_wave (X.pos i))).conj.mul
    (continuous_const.mul (continuous_wave (X.pos j)))

private theorem poly_sub_norm_sq (X : Marked) (w v c : X.Site → ℂ)
    (I : Finset X.Site) (x y : Plane) :
    (↑(‖Window.poly X (fun i => w i * conj (v i)) c I (x - y)‖ ^ 2) : ℂ) =
      ∑ i : I, ∑ j : I, conj (c i.val) * c j.val *
        entry X w i.val j.val x * conj (entry X v i.val j.val y) := by
  unfold Window.poly
  rw [← Finset.sum_coe_sort I, Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [entry, wave_sub, map_mul, starRingEnd_self_apply]
  ring

private theorem integral_sum₂ {ι : Type} [Fintype ι] {E : Set Plane}
    (hE : Bornology.IsBounded E) (f : ι → ι → Plane → ℂ)
    (hf : ∀ i j, Continuous (f i j)) :
    (∫ x in E, ∑ i, ∑ j, f i j x) = ∑ i, ∑ j, ∫ x in E, f i j x := by
  have hint (i j : ι) : IntegrableOn (f i j) E :=
    ((hf i j).continuousOn.integrableOn_compact hE.isCompact_closure).mono_set
      subset_closure
  rw [integral_finsetSum _ (f := fun i x => ∑ j, f i j x)
    (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hint i j)

private theorem integral_product_sum {ι : Type} [Fintype ι] {E F : Set Plane}
    (hE : Bornology.IsBounded E) (hF : Bornology.IsBounded F)
    (a : ι → ι → ℂ) (f g : ι → ι → Plane → ℂ)
    (hf : ∀ i j, Continuous (f i j)) (hg : ∀ i j, Continuous (g i j)) :
    (∫ x in E, ∫ y in F, ∑ i, ∑ j, a i j * f i j x * conj (g i j y)) =
      ∑ i, ∑ j, a i j * (∫ x in E, f i j x) * conj (∫ y in F, g i j y) := by
  have inner (x : Plane) := integral_sum₂ hF
    (fun i j y => a i j * f i j x * conj (g i j y))
    (fun i j => continuous_const.mul (hg i j).conj)
  simp_rw [inner, integral_const_mul, integral_conj]
  rw [integral_sum₂ hE (fun i j x => a i j * f i j x * conj (∫ y in F, g i j y))
    (fun i j => (continuous_const.mul (hf i j)).mul continuous_const)]
  simp only [integral_mul_const, integral_const_mul]

/-- The full complex quadratic form is real and equals the integral for the
difference of the two frequencies. Boundedness of each set suffices. -/
theorem product_identity_complex (X : Marked) (w v c : X.Site → ℂ)
    (I : Finset X.Site) {E F : Set Plane}
    (hE : Bornology.IsBounded E) (hF : Bornology.IsBounded F) :
    (∑ i : I, ∑ j : I, conj (c i.val) * c j.val * K X w E I i j * conj (K X v F I i j)) =
      (↑(∫ x in E, ∫ y in F, ‖Window.poly X (fun i => w i * conj (v i)) c I (x - y)‖ ^ 2) : ℂ) := by
  simp_rw [← integral_complex_ofReal, poly_sub_norm_sq]
  exact (integral_product_sum hE hF (fun i j : I => conj (c i.val) * c j.val)
    (fun i j => entry X w i.val j.val) (fun i j => entry X v i.val j.val)
    (fun i j => continuous_entry X w i.val j.val)
    (fun i j => continuous_entry X v i.val j.val)).symm

/-- Finite matrix product identity for two bounded frequency sets. -/
theorem product_identity (X : Marked) (w v c : X.Site → ℂ)
    (I : Finset X.Site) {E F : Set Plane}
    (hE : Bornology.IsBounded E) (hF : Bornology.IsBounded F) :
    (∑ i : I, ∑ j : I, conj (c i.val) * c j.val * K X w E I i j * conj (K X v F I i j)).re =
      ∫ x in E, ∫ y in F, ‖Window.poly X (fun i => w i * conj (v i)) c I (x - y)‖ ^ 2 := by
  rw [product_identity_complex X w v c I hE hF, Complex.ofReal_re]

end MarkedGaps.MatrixProduct
