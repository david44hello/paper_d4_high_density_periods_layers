-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Foundation

/-!
# Filling the dual lattice
Version 1.00. A smooth partition of unity in reciprocal coordinates detects
the multiplicity of each integer pair with a single test in the open unit disk.

The window is a difference of two smooth steps one unit apart. Folding
its integral against an integer character onto the unit interval leaves
the integral of that character alone. In two dimensions the product window
therefore selects one pair of coordinates after modulation. Changing
variables contributes the factor `u`, which cancels the mass in the gap.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.Cardinal

open FourierTransform MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap

/-! ## A smooth window with cardinal Fourier samples -/

private def bump (x : ℝ) : ℂ :=
  (Real.smoothTransition (10 * x + 11 / 2) : ℂ) -
    (Real.smoothTransition (10 * x - 9 / 2) : ℂ)

private lemma bump_smooth : ContDiff ℝ ∞ bump := by
  have h₁ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (10 * x + 11 / 2)) :=
    by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (10 * x - 9 / 2)) :=
    by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).sub (Complex.ofRealCLM.contDiff.comp h₂)

private lemma bump_zero : bump 0 = 1 := by
  unfold bump
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  simp

private lemma bump_bound {x : ℝ} (hx : bump x ≠ 0) : |x| ≤ 11 / 20 := by
  apply abs_le.mpr
  constructor <;> by_contra! h <;> apply hx <;> unfold bump
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma bump_partition {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bump (x - 1) + bump x = 1 := by
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos (x := 10 * (x - 1) - 9 / 2)
      (by linarith [hx.2]),
    Real.smoothTransition.one_of_one_le (x := 10 * x + 11 / 2) (by linarith [hx.1]),
    show 10 * (x - 1) + 11 / 2 = 10 * x - 9 / 2 by ring]
  simp

private lemma char_int (n : ℤ) : (𝐞 (n : ℝ) : ℂ) = 1 := by
  rw [Real.fourierChar_apply]
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  ring

private lemma char_integral (n : ℤ) :
    (∫ x : ℝ in (0 : ℝ)..1, (𝐞 (n * x) : ℂ)) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn]
  let c : ℂ := n * (2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (by exact_mod_cast hn)
      (mul_ne_zero (by positivity) Complex.I_ne_zero)
  have he : ∀ x : ℝ, (𝐞 (n * x) : ℂ) = Complex.exp (c * x) := by
    intro x
    rw [Real.fourierChar_apply]
    unfold c
    push_cast
    ring_nf
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [c, Complex.exp_int_mul_two_pi_mul_I]

private def mode (n : ℤ) (x : ℝ) : ℂ := (𝐞 (n * x) : ℂ) * bump x

private lemma mode_continuous (n : ℤ) : Continuous (mode n) := by
  exact (continuous_subtypeVal.comp
    (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id))).mul
    bump_smooth.continuous

private lemma mode_partition (n : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    mode n (x - 1) + mode n x = (𝐞 (n * x) : ℂ) := by
  unfold mode
  rw [show (n : ℝ) * (x - 1) = n * x + ((-n : ℤ) : ℝ) by push_cast; ring,
    AddChar.map_add_eq_mul, Circle.coe_mul, char_int, mul_one, ← mul_add,
    bump_partition hx, mul_one]

private theorem mode_integral (n : ℤ) :
    (∫ x, mode n x) = if n = 0 then 1 else 0 := by
  have hz : ∀ x, x ∉ Ioc (-1 : ℝ) 1 → mode n x = 0 := by
    intro x hx
    have hb : bump x = 0 := by
      by_contra h
      obtain ⟨hl, hr⟩ := abs_le.mp (bump_bound h)
      exact hx ⟨by linarith, by linarith⟩
    simp [mode, hb]
  have hc := mode_continuous n
  have hsub : Continuous (fun x : ℝ => mode n (x - 1)) :=
    hc.comp (continuous_id.sub continuous_const)
  have hshift := intervalIntegral.integral_comp_sub_right (mode n)
    (a := 0) (b := 1) 1
  rw [zero_sub, sub_self] at hshift
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1),
    ← hshift, ← intervalIntegral.integral_add (hsub.intervalIntegrable 0 1)
      (hc.intervalIntegrable 0 1), ← char_integral n]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact fun _ hx => mode_partition n hx

private lemma integral_modes (m n : ℤ) :
    (∫ x : Plane, mode m (x 0) * mode n (x 1)) =
      (if m = 0 then 1 else 0 : ℂ) * (if n = 0 then 1 else 0 : ℂ) := by
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  refine (he.integral_comp' (fun z => mode m z.1 * mode n z.2)).trans ?_
  rw [Measure.volume_eq_prod, integral_prod_mul, mode_integral, mode_integral]

/-! ## Reciprocal coordinates -/

variable {u : ℝ} {v w : Plane}

private def columns (v w : Plane) : Plane →ₗ[ℝ] Plane :=
  (Matrix.of fun i j : Fin 2 => ![v, w] j i).toEuclideanLin

private lemma columns_apply (v w x : Plane) : columns v w x = x 0 • v + x 1 • w := by
  ext i
  simp [columns, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mul_comm]

private lemma det_columns (hu : 0 < u) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (harea : u ^ 2 = 1 - ⟪v,w⟫_ℝ ^ 2) : |(columns v w).det| = u := by
  apply (sq_eq_sq₀ (abs_nonneg _) hu.le).mp
  have hgram : u ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v,w⟫_ℝ ^ 2 := by
    simp [hv, hw, harea]
  rw [sq_abs, columns, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin,
    Matrix.det_fin_two, hgram, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma coordinates (hu : 0 < u) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (harea : u ^ 2 = 1 - ⟪v,w⟫_ℝ ^ 2) :
    ∃ A : Plane ≃L[ℝ] Plane, (∀ x : Plane, A x = x 0 • v + x 1 • w) ∧
      ∀ g : Plane → ℂ, (∫ y, g y) = (u : ℂ) * ∫ x, g (A x) := by
  have hd := det_columns hu hv hw harea
  have hne : (columns v w).det ≠ 0 := abs_pos.mp (hd.symm ▸ hu)
  let A := ((columns v w).equivOfDetNeZero hne).toContinuousLinearEquiv
  refine ⟨A, columns_apply v w, fun g => ?_⟩
  have he : MeasurableEmbedding (columns v w) := A.toHomeomorph.measurableEmbedding
  have hi := he.integral_map (μ := volume) g
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, abs_inv, hd,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hu).le,
    Complex.real_smul, Complex.ofReal_inv] at hi
  change _ = (u : ℂ) * ∫ x, g (columns v w x)
  rw [← hi, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hu.ne')]

/-- The slightly enlarged centered parallelogram fits inside the gap. -/
private lemma norm_bound (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hangle : ⟪v,w⟫_ℝ = 0 ∨ ⟪v,w⟫_ℝ = -1 / 2)
    {a b : ℝ} (ha : |a| ≤ 11 / 20) (hb : |b| ≤ 11 / 20) :
    ‖a • v + b • w‖ ≤ 24 / 25 := by
  have ha' : a ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hb' : b ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  suffices h : ‖a • v + b • w‖ ^ 2 ≤ (24 / 25 : ℝ) ^ 2 by
    exact le_of_sq_le_sq h (by norm_num)
  rw [norm_add_sq_real, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  rcases hangle with h | h <;> rw [h] <;> nlinarith [sq_nonneg (a + b)]

/-! ## Selecting one integer pair -/

private def test (A : Plane ≃L[ℝ] Plane) (t : Plane) (i j : ℤ) (ξ : Plane) : ℂ :=
  (𝐞 (⟪ξ,t⟫_ℝ + i * A.symm ξ 0 + j * A.symm ξ 1) : ℂ) *
    (bump (A.symm ξ 0) * bump (A.symm ξ 1))

private lemma test_smooth (A : Plane ≃L[ℝ] Plane) (t : Plane) (i j : ℤ) :
    ContDiff ℝ ∞ (test A t i j) := by
  have hc (k : Fin 2) : ContDiff ℝ ∞ (fun ξ => A.symm ξ k) :=
    (contDiff_piLp 2).mp A.symm.contDiff k
  have hp : ContDiff ℝ ∞
      (fun ξ : Plane => ⟪ξ,t⟫_ℝ + i * A.symm ξ 0 + j * A.symm ξ 1) :=
    ((contDiff_id.inner ℝ contDiff_const).add (contDiff_const.mul (hc 0))).add
      (contDiff_const.mul (hc 1))
  unfold test
  simp only [Real.fourierChar_apply]
  refine ContDiff.mul ?_ ((bump_smooth.comp (hc 0)).mul (bump_smooth.comp (hc 1)))
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hp)).mul contDiff_const).cexp

private lemma test_support (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hangle : ⟪v,w⟫_ℝ = 0 ∨ ⟪v,w⟫_ℝ = -1 / 2)
    {A : Plane ≃L[ℝ] Plane} (hA : ∀ x : Plane, A x = x 0 • v + x 1 • w)
    (t : Plane) (i j : ℤ) :
    tsupport (test A t i j) ⊆ Metric.closedBall (0 : Plane) (24 / 25) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  have h := right_ne_zero_of_mul (Function.mem_support.mp hξ)
  have hb := norm_bound hv hw hangle (bump_bound (left_ne_zero_of_mul h))
    (bump_bound (right_ne_zero_of_mul h))
  rw [← hA, A.apply_symm_apply] at hb
  simpa only [Metric.mem_closedBall, dist_zero_right] using hb

private lemma test_integrand {A : Plane ≃L[ℝ] Plane}
    (hA : ∀ x : Plane, A x = x 0 • v + x 1 • w)
    (t p : Plane) (i j a b : ℤ) (ha : ⟪v, p - t⟫_ℝ = a) (hb : ⟪w, p - t⟫_ℝ = b)
    (x : Plane) :
    𝐞 (-⟪A x, p⟫_ℝ) • test A t i j (A x) =
      mode (i - a) (x 0) * mode (j - b) (x 1) := by
  have hp : -⟪A x,p⟫_ℝ + (⟪A x,t⟫_ℝ + i * x 0 + j * x 1) =
      ((i - a : ℤ) : ℝ) * x 0 + ((j - b : ℤ) : ℝ) * x 1 := by
    rw [Int.cast_sub, Int.cast_sub, ← ha, ← hb, hA]
    simp only [inner_add_left, real_inner_smul_left, inner_sub_right]
    ring
  rw [test, A.symm_apply_apply, Circle.smul_def, smul_eq_mul, ← mul_assoc,
    ← Circle.coe_mul, ← AddChar.map_add_eq_mul, hp, AddChar.map_add_eq_mul, Circle.coe_mul]
  unfold mode
  ring

/-- A smooth test in the open disk whose Fourier transform takes value `u`
on the specified dual lattice point and vanishes at every other one.
The origin of the lattice can be any `t`. -/
theorem exists_cardinal_test (hu : 0 < u) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hangle : ⟪v,w⟫_ℝ = 0 ∨ ⟪v,w⟫_ℝ = -1 / 2)
    (harea : u ^ 2 = 1 - ⟪v,w⟫_ℝ ^ 2) (t : Plane) (i j : ℤ) :
    ∃ f : 𝓢(Plane, ℂ), HasCompactSupport f ∧ tsupport f ⊆ Metric.ball (0 : Plane) 1 ∧
      f 0 = 1 ∧ ∀ (p : Plane) (a b : ℤ), ⟪v, p - t⟫_ℝ = a → ⟪w, p - t⟫_ℝ = b →
        (𝓕 f) p = if (a,b) = (i,j) then (u : ℂ) else 0 := by
  obtain ⟨A, hA, hint⟩ := coordinates hu hv hw harea
  have hs := test_support hv hw hangle hA t i j
  have hc : HasCompactSupport (test A t i j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  let f := hc.toSchwartzMap (test_smooth A t i j)
  refine ⟨f, hc, hs.trans (Metric.closedBall_subset_ball (by norm_num)), ?_, ?_⟩
  · change test A t i j 0 = 1
    simp [test, bump_zero]
  intro p a b ha hb
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, hint]
  change (u : ℂ) * (∫ x, 𝐞 (-⟪A x,p⟫_ℝ) • test A t i j (A x)) = _
  simp_rw [test_integrand hA t p i j a b ha hb]
  rw [integral_modes]
  by_cases hi : a = i <;> by_cases hj : b = j <;>
    simp [sub_eq_zero, Prod.mk.injEq, eq_comm (a := i), eq_comm (a := j), hi, hj]

/-! ## Counting occurrences -/

private lemma bijective_of_unit_sums {α β : Type*} [DecidableEq β] (d : α → β)
    (h : ∀ z : β, HasSum (fun p => if d p = z then (1 : ℂ) else 0) 1) :
    Function.Bijective d := by
  classical
  constructor
  · intro p q hpq
    by_contra hne
    have hs := Complex.hasSum_re (h (d q))
    have hle := sum_le_hasSum {p, q} (fun k _ => by split <;> simp) hs
    norm_num [Finset.sum_pair hne, hpq] at hle
  · intro z
    by_contra! hz
    have hs := (h z).tsum_eq
    simp [hz] at hs

/-- The unweighted unit gap fills the translated dual lattice exactly once,
for both square and triangular reciprocal bases. The gap already supplies
convergence for each test, so no uniform summation estimate is needed. -/
theorem filling {Y : Marked} {u : ℝ} {v w t : Plane}
    (_hY : Y.TranslationBounded) (hgap : Y.Gap (fun _ => 1) 1 u) (hu : 0 < u)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hangle : ⟪v,w⟫_ℝ = 0 ∨ ⟪v,w⟫_ℝ = -1 / 2)
    (harea : u ^ 2 = 1 - ⟪v,w⟫_ℝ ^ 2)
    (hint : ∀ p : Y.Site, ∃ i j : ℤ,
      ⟪v, Y.pos p - t⟫_ℝ = i ∧ ⟪w, Y.pos p - t⟫_ℝ = j) :
    ∃ e : ℤ × ℤ ≃ Y.Site, ∀ i j : ℤ,
      ⟪v, Y.pos (e (i,j)) - t⟫_ℝ = i ∧ ⟪w, Y.pos (e (i,j)) - t⟫_ℝ = j := by
  classical
  choose a b hab using hint
  let d : Y.Site → ℤ × ℤ := fun p => (a p, b p)
  have hd : Function.Bijective d := by
    apply bijective_of_unit_sums
    rintro ⟨i, j⟩
    obtain ⟨f, hc, hs, hf, he⟩ := exists_cardinal_test hu hv hw hangle harea t i j
    have hu' := Complex.ofReal_ne_zero.mpr hu.ne'
    have h := (hgap f hc hs).mul_left (u : ℂ)⁻¹
    simp only [one_mul, hf, mul_one, inv_mul_cancel₀ hu'] at h
    refine h.congr_fun fun p => ?_
    rw [he (Y.pos p) (a p) (b p) (hab p).1 (hab p).2]
    simp [d, mul_ite, inv_mul_cancel₀ hu']
  let e := Equiv.ofBijective d hd
  refine ⟨e.symm, fun i j => ?_⟩
  have hp : (a (e.symm (i,j)), b (e.symm (i,j))) = (i,j) := e.apply_symm_apply (i,j)
  obtain ⟨hi, hj⟩ := Prod.mk.inj hp
  simpa only [hi, hj] using hab (e.symm (i,j))

end MarkedGaps.Cardinal
