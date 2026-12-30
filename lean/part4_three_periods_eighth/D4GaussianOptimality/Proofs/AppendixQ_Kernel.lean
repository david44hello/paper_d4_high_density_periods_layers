-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Version 1.40. Expose summation, matrix and pressure bounds for the affine second variation.
module

public import D4GaussianOptimality.Defs
public import D4GaussianOptimality.Proofs.LatticeD4
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Tactic

/-!
# Appendix Q (Sections Q.1–Q.4 Part 1): Auxiliary Kernel, Spectral & Affine Coercivity, Residual

The kernel estimates below follow Appendix Q of *A common neighborhood for
local universal optimality of the four-dimensional checkerboard lattice*.
- **Section 1**: 4D Schwartz space helpers, Gaussian Schwartz functions, and general 4D Poisson
  summation on `ℤ⁴` and `D₄` (with phase shift and affine change of variables).
- **Section 2 (Q.1)**: Smooth auxiliary kernel `hAux T` and its inverse 4D Fourier transform
  `fStar T`, proving `fStar_even`, `hAux_le_gT`, `hAux_eq_gT_pos_nat`, and uniform `C³` decay
  `fStar_C3_decay`.
- **Section 3 (Q.2)**: Uniform displacement spectrum lower bound `(Q1)` and `(S)` for `fStar T`.
- **Section 4 (Q.3)**: Uniform affine pressure coercivity `(A)` for `fStar T`.
- **Section 5 (Q.4 Part 1)**: Pre-limit finite residual comparison `residual_D4_sum_eq` and
  `residual_finite_liminf_ge`.
-/

@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology

/-! ## Section 1: 4D Schwartz space helpers and general 4D Poisson summation -/

section SchwartzPoisson

/-- Helper: `D₄` is closed under addition. -/
theorem d4_add_mem {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x + y ∈ D4 := by
  rcases hx with ⟨zx, hzx, hxev⟩
  rcases hy with ⟨zy, hzy, hyev⟩
  refine ⟨fun i => zx i + zy i, fun i => ?_, ?_⟩
  · simp [hzx i, hzy i]
  · simpa [Finset.sum_add_distrib] using hxev.add hyev

/-- Helper: `D₄` contains `0`. -/
theorem d4_zero_mem : (0 : E4) ∈ D4 := by
  refine ⟨0, fun i => by simp, ?_⟩
  simp

/-- Helper: `D₄` is closed under negation. -/
theorem d4_neg_mem {x : E4} (hx : x ∈ D4) : -x ∈ D4 := by
  rcases hx with ⟨zx, hzx, hxev⟩
  refine ⟨fun i => -zx i, fun i => ?_, ?_⟩
  · simp [hzx i]
  · simpa [Finset.sum_neg_distrib] using hxev.neg

/-- Helper: `D₄` is closed under subtraction. -/
theorem d4_sub_mem {x y : E4} (hx : x ∈ D4) (hy : y ∈ D4) : x - y ∈ D4 := by
  rw [sub_eq_add_neg]
  exact d4_add_mem hx (d4_neg_mem hy)

/-- Helper: `(1 + ‖x‖)^k * exp (-c * ‖x‖^2)` is uniformly bounded on `E4` for any `c > 0`, `k : ℕ`. -/
private lemma exists_bound_one_add_norm_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4, (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2) ≤ C := by
  have h1 : ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-c * t ^ 2) ≤ ((k : ℝ) / c) ^ k + 1 := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · calc t ^ k * Real.exp (-c * t ^ 2)
          ≤ 1 ^ k * 1 :=
            mul_le_mul (pow_le_pow_left₀ ht ht1 k)
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (Real.exp_nonneg _) (by positivity)
        _ = 1 := by simp
        _ ≤ ((k : ℝ) / c) ^ k + 1 := by linarith [pow_nonneg (div_nonneg (Nat.cast_nonneg k) hc.le) k]
    · push Not at ht1
      have hge : 1 ≤ t := ht1.le
      have hexp : (c * t ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * t ^ 2) := by
        simpa using Real.pow_div_factorial_le_exp (c * t ^ 2) (by positivity) k
      have hpos : 0 < Real.exp (c * t ^ 2) := Real.exp_pos _
      have hpow_ge : t ^ k ≤ t ^ (2 * k) := by
        calc t ^ k = t ^ k * 1 := (mul_one _).symm
          _ ≤ t ^ k * t ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ hge) (by positivity)
          _ = t ^ (2 * k) := by rw [← pow_add, two_mul]
      have hfact : t ^ k * Real.exp (-c * t ^ 2) ≤ (Nat.factorial k : ℝ) / c ^ k := by
        rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
        have h1' : (c * t ^ 2) ^ k = c ^ k * t ^ (2 * k) := by
          rw [mul_pow, ← pow_mul, mul_comm]
        rw [h1'] at hexp
        have h2' : c ^ k * t ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (c * t ^ 2) := by
          have := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp
          have hck : c ^ k * t ^ k ≤ c ^ k * t ^ (2 * k) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          linarith
        have hck_pos : 0 < c ^ k := pow_pos hc k
        calc t ^ k = (c ^ k * t ^ k) / c ^ k := by field_simp
          _ ≤ ((Nat.factorial k : ℝ) * Real.exp (c * t ^ 2)) / c ^ k :=
            div_le_div_of_nonneg_right h2' hck_pos.le
          _ = (Nat.factorial k : ℝ) / c ^ k * Real.exp (c * t ^ 2) := by ring
      have hfact_le : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
        exact_mod_cast Nat.factorial_le_pow k
      calc t ^ k * Real.exp (-c * t ^ 2)
          ≤ (Nat.factorial k : ℝ) / c ^ k := hfact
        _ ≤ (k : ℝ) ^ k / c ^ k := div_le_div_of_nonneg_right hfact_le (by positivity)
        _ = ((k : ℝ) / c) ^ k := (div_pow _ _ _).symm
        _ ≤ ((k : ℝ) / c) ^ k + 1 := by linarith
  refine ⟨2 ^ k * (((k : ℝ) / c) ^ k + 2), by positivity, fun x => ?_⟩
  have h1x : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    by_cases hx : ‖x‖ ≤ 1
    · calc (1 + ‖x‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * 1 := (mul_one _).symm
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) :=
          mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg x) k]) (by positivity)
    · push Not at hx
      calc (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * ‖x‖ ^ k := mul_pow 2 ‖x‖ k
        _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hexp_le1 : Real.exp (-c * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  calc (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2)
      ≤ (2 ^ k * (1 + ‖x‖ ^ k)) * Real.exp (-c * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1x (Real.exp_nonneg _)
    _ = 2 ^ k * (Real.exp (-c * ‖x‖ ^ 2) + ‖x‖ ^ k * Real.exp (-c * ‖x‖ ^ 2)) := by ring
    _ ≤ 2 ^ k * (((k : ℝ) / c) ^ k + 2) := by
        have htx := h1 ‖x‖ (norm_nonneg x)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Helper: `T ^ k * exp (-c * T)` is uniformly bounded for `T ≥ 0` when `c > 0`. -/
private lemma exists_bound_pow_mul_exp_linear {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → T ^ k * Real.exp (-c * T) ≤ C := by
  refine ⟨(Nat.factorial k : ℝ) / c ^ k, by positivity, fun T hT => ?_⟩
  have hexp : (c * T) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * T) := by
    simpa using Real.pow_div_factorial_le_exp (c * T) (by positivity) k
  have hpos : 0 < Real.exp (c * T) := Real.exp_pos _
  have hck : 0 < c ^ k := pow_pos hc k
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
  rw [mul_pow] at hexp
  have h1 : c ^ k * T ^ k ≤ Real.exp (c * T) * (Nat.factorial k : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp hexp
  calc T ^ k = (c ^ k * T ^ k) / c ^ k := by field_simp
    _ ≤ (Real.exp (c * T) * (Nat.factorial k : ℝ)) / c ^ k :=
      div_le_div_of_nonneg_right h1 hck.le
    _ = (Nat.factorial k : ℝ) / c ^ k * Real.exp (c * T) := by ring

/-- Derivative norm of `s ↦ exp (-a * s)` on `ℝ`. -/
private lemma norm_iteratedFDeriv_exp_neg_mul (a : ℝ) (i : ℕ) (s : ℝ) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.exp (-a * t)) s‖ = |a| ^ i * Real.exp (-a * s) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hderiv : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ => Real.exp (-a * t)) =
      fun t : ℝ => (-a) ^ j * Real.exp (-a * t) := by
    intro j
    induction j with
    | zero => ext t; simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      ext t
      have h1 : HasDerivAt (fun u : ℝ => (-a) ^ j * Real.exp (-a * u))
          ((-a) ^ j * ((-a) * Real.exp (-a * t))) t := by
        have hlin : HasDerivAt (fun u : ℝ => -a * u) (-a) t := by
          simpa using (hasDerivAt_id t).const_mul (-a)
        have hexp : HasDerivAt (fun u : ℝ => Real.exp (-a * u)) (Real.exp (-a * t) * (-a)) t :=
          hlin.exp
        convert hexp.const_mul ((-a) ^ j) using 1
        ring
      rw [h1.deriv]
      ring
  rw [hderiv i, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]

/-- Uniform Faà di Bruno derivative bound for `ξ ↦ exp (-a * ‖ξ‖²)` on `E4`. -/
private lemma exists_norm_iteratedFDeriv_gaussian_bound (n : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ ξ : E4,
      ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) ξ‖ ≤
        C * (max 1 a) ^ n * (1 + ‖ξ‖) ^ d * Real.exp (-a * ‖ξ‖ ^ 2) := by
  have htg : Function.HasTemperateGrowth (fun x : E4 => ‖x‖ ^ 2) :=
    Function.hasTemperateGrowth_norm_sq E4
  obtain ⟨k₁, C₁, hC₁, h₁⟩ := htg.norm_iteratedFDeriv_le_uniform n
  refine ⟨k₁ * n, (Nat.factorial n : ℝ) * (1 + C₁) ^ n, by positivity, fun a ha ξ => ?_⟩
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (-a * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => ‖x‖ ^ 2) := htg.1
  have hC_bound : ∀ i, i ≤ n →
      ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.exp (-a * t)) (‖ξ‖ ^ 2)‖ ≤
        (max 1 a) ^ n * Real.exp (-a * ‖ξ‖ ^ 2) := by
    intro i hi
    rw [norm_iteratedFDeriv_exp_neg_mul, abs_of_pos ha]
    have hle1 : a ≤ max 1 a := le_max_right 1 a
    have hge1 : 1 ≤ max 1 a := le_max_left 1 a
    have hpow : a ^ i ≤ (max 1 a) ^ n :=
      (pow_le_pow_left₀ ha.le hle1 i).trans (pow_le_pow_right₀ hge1 hi)
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
  have hD_bound : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun x : E4 => ‖x‖ ^ 2) ξ‖ ≤
        ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ i := by
    intro i hi1 hin
    calc ‖iteratedFDeriv ℝ i (fun x : E4 => ‖x‖ ^ 2) ξ‖
        ≤ C₁ * (1 + ‖ξ‖) ^ k₁ := h₁ i hin ξ
      _ ≤ (1 + C₁) * (1 + ‖ξ‖) ^ k₁ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ i := by
          apply le_self_pow₀ _ (by omega)
          exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [norm_nonneg ξ]))
  have hcomp := norm_iteratedFDeriv_comp_le hg hf (mod_cast le_top) ξ hC_bound hD_bound
  calc ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) ξ‖
      ≤ (Nat.factorial n : ℝ) * ((max 1 a) ^ n * Real.exp (-a * ‖ξ‖ ^ 2)) *
          ((1 + C₁) * (1 + ‖ξ‖) ^ k₁) ^ n := hcomp
    _ = (Nat.factorial n : ℝ) * (1 + C₁) ^ n * (max 1 a) ^ n * (1 + ‖ξ‖) ^ (k₁ * n) *
          Real.exp (-a * ‖ξ‖ ^ 2) := by
        rw [mul_pow, ← pow_mul]; ring

/-- Real Gaussian `x ↦ exp (-a * ‖x‖²)` as a Schwartz function `𝓢(E4, ℝ)`. -/
def gaussianSchwartzReal (a : ℝ) (ha : 0 < a) : 𝓢(E4, ℝ) where
  toFun x := Real.exp (-a * ‖x‖ ^ 2)
  smooth' := Real.contDiff_exp.comp (contDiff_const.mul (Function.hasTemperateGrowth_norm_sq E4).1)
  decay' k n := by
    obtain ⟨d, C, hC, hb⟩ := exists_norm_iteratedFDeriv_gaussian_bound n
    obtain ⟨B, hB, hBnd⟩ := exists_bound_one_add_norm_pow_mul_exp ha (k + d)
    refine ⟨C * (max 1 a) ^ n * B, fun x => ?_⟩
    have hnorm : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E4 => Real.exp (-a * ‖x‖ ^ 2)) x‖
        ≤ (1 + ‖x‖) ^ k * (C * (max 1 a) ^ n * (1 + ‖x‖) ^ d * Real.exp (-a * ‖x‖ ^ 2)) :=
          mul_le_mul hnorm (hb a ha x) (norm_nonneg _) (by positivity)
      _ = C * (max 1 a) ^ n * ((1 + ‖x‖) ^ (k + d) * Real.exp (-a * ‖x‖ ^ 2)) := by
          rw [pow_add]; ring
      _ ≤ C * (max 1 a) ^ n * B :=
          mul_le_mul_of_nonneg_left (hBnd x) (by positivity)

/-- Complex Gaussian `x ↦ cexp (-a * ‖x‖²)` as a Schwartz function `𝓢(E4, ℂ)`. -/
def gaussianSchwartz (a : ℝ) (ha : 0 < a) : 𝓢(E4, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM (gaussianSchwartzReal a ha)

@[simp]
lemma gaussianSchwartz_apply (a : ℝ) (ha : 0 < a) (x : E4) :
    gaussianSchwartz a ha x = ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ) := rfl

lemma fourier_gaussianSchwartz (a : ℝ) (ha : 0 < a) (ξ : E4) :
    (𝓕 (gaussianSchwartz a ha)) ξ =
      (((Real.pi / a) ^ 2 * Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hfun : (gaussianSchwartz a ha : E4 → ℂ) =
      fun v : E4 => Complex.exp (-(a : ℂ) * (‖v‖ ^ 2 : ℂ)) := by
    ext v
    simp only [gaussianSchwartz_apply]
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [SchwartzMap.fourier_coe, hfun]
  have hfg := fourier_gaussian_innerProductSpace (V := E4) (b := (a : ℂ)) (by simpa using ha) ξ
  have hdim : (Module.finrank ℝ E4 / 2 : ℂ) = (2 : ℂ) := by
    have : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
    rw [this]; norm_num
  rw [hfg, hdim]
  have hcpow : ((Real.pi : ℂ) / (a : ℂ)) ^ (2 : ℂ) = (((Real.pi / a) ^ 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; rfl
  have hexp_eq : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ) / (a : ℂ)) =
      ((Real.exp (-(Real.pi ^ 2 / a) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [hcpow, hexp_eq, ← Complex.ofReal_mul]

/-- For any real-valued even Schwartz function `f : 𝓢(E4, ℂ)`, its inverse Fourier transform
is given by the real cosine integral. -/
private lemma fourierInv_even_real_eq_cos (f : 𝓢(E4, ℂ))
    (hreal : ∀ ξ, (f ξ).im = 0) (heven : ∀ ξ, f (-ξ) = f ξ) (x : E4) :
    (𝓕⁻ f) x = ((∫ ξ : E4, (f ξ).re * Real.cos (2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℝ) : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have hint_c : Integrable
      (fun ξ : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f ξ) := by
    refine f.integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((Continuous.cexp (by fun_prop)).mul f.continuous).aestronglyMeasurable
    · rw [norm_mul]
      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ = 1 := by
        have : (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
            ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
  have hrew : (fun ξ : E4 => Complex.exp (((2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ξ) =
      fun ξ : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f ξ := by
    ext ξ; rw [smul_eq_mul, real_inner_comm]; congr 2; push_cast; ring
  rw [hrew]
  apply Complex.ext
  · rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have harg : (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
        ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hreal ξ]
    ring
  · rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
    have hfun : (fun ξ : E4 =>
        Complex.imCLM (Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * f ξ)) =
        fun ξ : E4 => (f ξ).re * Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ) := by
      ext ξ
      have harg : (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) =
          ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [Complex.imCLM_apply, harg, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hreal ξ]
      ring
    rw [hfun]
    have hneg : (∫ ξ : E4, (f ξ).re * Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ)) =
        ∫ ξ : E4, (f (-ξ)).re * Real.sin (2 * Real.pi * ⟪x, -ξ⟫_ℝ) :=
      ((Measure.measurePreserving_neg (volume : Measure E4)).integral_comp
        (MeasurableEquiv.neg E4).measurableEmbedding
        (fun ξ : E4 => (f ξ).re * Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ))).symm
    have hodd : (fun ξ : E4 => (f (-ξ)).re * Real.sin (2 * Real.pi * ⟪x, -ξ⟫_ℝ)) =
        fun ξ : E4 => -((f ξ).re * Real.sin (2 * Real.pi * ⟪x, ξ⟫_ℝ)) := by
      ext ξ
      rw [heven ξ, inner_neg_right, mul_neg, Real.sin_neg, mul_neg]
    rw [hodd, integral_neg] at hneg
    linarith

/-- Summability of `∏ i : Fin 4, (1 + |z i|)^(-2)` over `ℤ⁴`. -/
lemma summable_int4_prod_rpow :
    Summable fun z : Fin 4 → ℤ => ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
  have hnat : Summable fun n : ℕ => (1 + (n : ℝ)) ^ (-2 : ℝ) := by
    have h := (Real.summable_one_div_nat_rpow (p := 2)).mpr (by norm_num : (1 : ℝ) < 2)
    have hshift : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      have h1 := (summable_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ) ^ (2 : ℝ))).mpr h
      refine h1.congr fun n => ?_
      rw [Real.rpow_neg (by positivity), one_div]
    exact hshift.congr fun n => by push_cast; ring_nf
  have h1d : Summable fun n : ℤ => (1 + |(n : ℝ)|) ^ (-2 : ℝ) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩
  let e : (ℤ × ℤ) × (ℤ × ℤ) ≃ (Fin 4 → ℤ) :=
    { toFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      invFun := fun z => ((z 0, z 1), (z 2, z 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun z => by ext i; fin_cases i <;> rfl }
  rw [← e.summable_iff]
  have h01 := h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)
  have hall := h01.mul_of_nonneg h01 (fun _ => by positivity) (fun _ => by positivity)
  refine hall.congr fun p => ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Fin.prod_univ_four]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Pointwise comparison `(1 + ‖intVec z + y‖)^(-8) ≤ (1 + ‖y‖)^8 * ∏ i, (1 + |z i|)^(-2)`. -/
lemma one_add_norm_shift_rpow_le (z : Fin 4 → ℤ) (y : E4) :
    (1 + ‖intVec z + y‖) ^ (-8 : ℝ) ≤
      (1 + ‖y‖) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
  have htri : 1 + ‖intVec z‖ ≤ (1 + ‖y‖) * (1 + ‖intVec z + y‖) := by
    have h1 : ‖intVec z‖ ≤ ‖intVec z + y‖ + ‖y‖ := by
      simpa using norm_sub_le (intVec z + y) y
    nlinarith [norm_nonneg y, norm_nonneg (intVec z + y)]
  have hprod_le : ∏ i : Fin 4, (1 + |(z i : ℝ)|) ≤ (1 + ‖intVec z‖) ^ 4 := by
    have hcoord : ∀ i : Fin 4, 1 + |(z i : ℝ)| ≤ 1 + ‖intVec z‖ := fun i => by
      have hi : |(z i : ℝ)| ≤ ‖intVec z‖ := by
        simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec z) i
      linarith
    calc ∏ i : Fin 4, (1 + |(z i : ℝ)|)
        ≤ ∏ _i : Fin 4, (1 + ‖intVec z‖) := by
          gcongr with i _
          simpa [intVec, Real.norm_eq_abs] using PiLp.norm_apply_le (intVec z) i
      _ = (1 + ‖intVec z‖) ^ 4 := by simp
  have hprod_pos : 0 < ∏ i : Fin 4, (1 + |(z i : ℝ)|) :=
    Finset.prod_pos fun _ _ => by positivity
  have hpow8 : (∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ 2 ≤ ((1 + ‖y‖) * (1 + ‖intVec z + y‖)) ^ 8 := by
    calc (∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ 2
        ≤ ((1 + ‖intVec z‖) ^ 4) ^ 2 := pow_le_pow_left₀ hprod_pos.le hprod_le 2
      _ = (1 + ‖intVec z‖) ^ 8 := by ring
      _ ≤ ((1 + ‖y‖) * (1 + ‖intVec z + y‖)) ^ 8 := pow_le_pow_left₀ (by positivity) htri 8
  have hprod_rpow : ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) =
      (∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ (-2 : ℝ) := by
    simp only [Fin.prod_univ_four]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
  rw [hprod_rpow]
  have h1 : (1 + ‖intVec z + y‖) ^ (-8 : ℝ) = ((1 + ‖intVec z + y‖) ^ 8)⁻¹ := by
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h2 : (∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ (-2 : ℝ) = ((∏ i : Fin 4, (1 + |(z i : ℝ)|)) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hprod_pos.le, Real.rpow_natCast]
  rw [h1, h2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_pow] at hpow8
  linarith

/-- Every Schwartz function on `E4` decays faster than `(1 + ‖x‖)^(-8)`. -/
private lemma schwartz_norm_le_rpow_neg8 (f : 𝓢(E4, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E4, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-8 : ℝ) := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 0)) le_rfl le_rfl f
  set B : ℝ := 2 ^ 8 * ((Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hB : 0 ≤ B := by positivity
  refine ⟨B, hB, fun x => ?_⟩
  have hx := h x
  simp only [norm_iteratedFDeriv_zero] at hx
  have hpos : 0 < (1 + ‖x‖) ^ 8 := by positivity
  have hinv : (1 + ‖x‖) ^ (-8 : ℝ) = ((1 + ‖x‖) ^ 8)⁻¹ := by
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-- Every Schwartz function on `E4` is absolutely summable over `ℤ⁴` (with any shift `y`). -/
lemma summable_int4_norm_schwartz (f : 𝓢(E4, ℂ)) (y : E4) :
    Summable fun z : Fin 4 → ℤ => ‖f (intVec z + y)‖ := by
  obtain ⟨C, hC, hle⟩ := schwartz_norm_le_rpow_neg8 f
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    ((summable_int4_prod_rpow.mul_left ((1 + ‖y‖) ^ 8)).mul_left C)
  calc ‖f (intVec z + y)‖
      ≤ C * (1 + ‖intVec z + y‖) ^ (-8 : ℝ) := hle (intVec z + y)
    _ ≤ C * ((1 + ‖y‖) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_add_norm_shift_rpow_le z y) hC

/-- Every Schwartz function on `E4` is absolutely summable over `D₄`. -/
lemma summable_D4_norm_schwartz (f : 𝓢(E4, ℂ)) :
    Summable fun v : D4 => ‖f (v : E4)‖ := by
  have hZ : Summable fun z : Fin 4 → ℤ => ‖f (intVec z)‖ := by
    simpa using summable_int4_norm_schwartz f 0
  let emb : D4 → (Fin 4 → ℤ) := fun v => v.2.choose
  have hinj : Function.Injective emb := by
    intro u v huv
    apply Subtype.ext; ext i
    rw [u.2.choose_spec.1 i, v.2.choose_spec.1 i]
    exact congrArg (fun z : Fin 4 → ℤ => (z i : ℝ)) huv
  have hcomp := hZ.comp_injective hinj
  refine hcomp.congr fun v => ?_
  have hv : intVec (emb v) = (v : E4) := by
    ext i; simp [intVec, emb, (v.2.choose_spec.1 i).symm]
  simp [hv]

/-- Helper: `UnitAddTorus (Fin 4)` quotient map from `Fin 4 → ℝ`. -/
private def toTorus4 (x : Fin 4 → ℝ) : UnitAddTorus (Fin 4) :=
  fun i => (x i : UnitAddCircle)

/-- 4D Poisson summation on `ℤ⁴` for any Schwartz function `f : 𝓢(E4, ℂ)`. -/
theorem poisson_Z4_schwartz (f : 𝓢(E4, ℂ)) :
    (∑' z : Fin 4 → ℤ, f (intVec z)) = ∑' m : Fin 4 → ℤ, (𝓕 f) (intVec m) := by
  let Fraw : (Fin 4 → ℝ) → ℂ := fun x => ∑' z : Fin 4 → ℤ, f (WithLp.toLp 2 x + intVec z)
  have hFraw_per : ∀ (x : Fin 4 → ℝ) (k : Fin 4 → ℤ),
      Fraw (fun i => x i + (k i : ℝ)) = Fraw x := by
    intro x k
    dsimp [Fraw]
    rw [← (Equiv.addLeft (-k)).tsum_eq]
    refine tsum_congr fun z => ?_
    congr 1; ext i
    change x i + (k i : ℝ) + ((-k i + z i : ℤ) : ℝ) = x i + (z i : ℝ)
    push_cast; ring
  have hFraw_cont : Continuous Fraw := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨C, hC, hle⟩ := schwartz_norm_le_rpow_neg8 f
    let R : ℝ := ‖WithLp.toLp 2 x₀‖ + 2
    have hR : 0 ≤ R := by positivity
    let u : (Fin 4 → ℤ) → ℝ := fun z => C * (1 + R) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)
    have hu : Summable u := (summable_int4_prod_rpow.mul_left ((1 + R) ^ 8)).mul_left C |>.congr fun z => by
      dsimp [u]; ring
    have hcont_on : ContinuousOn Fraw (Metric.ball x₀ 1) := by
      refine continuousOn_tsum (fun z => (f.continuous.comp (by fun_prop)).continuousOn) hu
        (fun z x hx => ?_)
      have hx_norm : ‖WithLp.toLp 2 x‖ ≤ R := by
        have hdiff : ‖WithLp.toLp 2 x - WithLp.toLp 2 x₀‖ ≤ 2 * ‖x - x₀‖ := by
          rw [EuclideanSpace.norm_eq]
          have hle_i : ∀ i : Fin 4, ‖(x - x₀) i‖ ^ 2 ≤ ‖x - x₀‖ ^ 2 := fun i =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - x₀) i) 2
          have hsum : ∑ i : Fin 4, ‖(x - x₀) i‖ ^ 2 ≤ 4 * ‖x - x₀‖ ^ 2 := by
            calc ∑ i : Fin 4, ‖(x - x₀) i‖ ^ 2
                ≤ ∑ _i : Fin 4, ‖x - x₀‖ ^ 2 := Finset.sum_le_sum fun i _ => hle_i i
              _ = 4 * ‖x - x₀‖ ^ 2 := by simp
          calc √(∑ i : Fin 4, ‖(WithLp.toLp 2 x - WithLp.toLp 2 x₀) i‖ ^ 2)
              = √(∑ i : Fin 4, ‖(x - x₀) i‖ ^ 2) := rfl
            _ ≤ √(4 * ‖x - x₀‖ ^ 2) := Real.sqrt_le_sqrt hsum
            _ = 2 * ‖x - x₀‖ := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
                norm_num
        have hlt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have htri : ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 x₀‖ + ‖WithLp.toLp 2 x₀‖ := by
          simpa using norm_add_le (WithLp.toLp 2 x - WithLp.toLp 2 x₀) (WithLp.toLp 2 x₀)
        linarith
      calc ‖f (WithLp.toLp 2 x + intVec z)‖
          = ‖f (intVec z + WithLp.toLp 2 x)‖ := by rw [add_comm]
        _ ≤ C * (1 + ‖intVec z + WithLp.toLp 2 x‖) ^ (-8 : ℝ) := hle _
        _ ≤ C * ((1 + ‖WithLp.toLp 2 x‖) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_add_norm_shift_rpow_le z _) hC
        _ ≤ C * ((1 + R) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
            gcongr
        _ = u z := by dsimp [u]; ring
    exact hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  -- Descend `Fraw` to `C(UnitAddTorus (Fin 4), ℂ)`
  have hwell : ∀ x y : Fin 4 → ℝ, toTorus4 x = toTorus4 y → Fraw x = Fraw y := by
    intro x y hxy
    have hk : ∀ i : Fin 4, ∃ k : ℤ, x i = y i + (k : ℝ) := by
      intro i
      have hi : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun hxy i
      rw [QuotientAddGroup.eq_iff_sub_mem] at hi
      rcases AddSubgroup.mem_zmultiples_iff.mp hi with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      linarith
    choose k hk using hk
    have hx : x = fun i => y i + (k i : ℝ) := funext hk
    rw [hx, hFraw_per]
  have hsurj : Function.Surjective toTorus4 := fun t =>
    ⟨fun i => Quotient.out (t i), funext fun i => Quotient.out_eq (t i)⟩
  let Ffun : UnitAddTorus (Fin 4) → ℂ := fun t => Fraw (Function.surjInv hsurj t)
  have hFfun_comp : ∀ x : Fin 4 → ℝ, Ffun (toTorus4 x) = Fraw x := fun x =>
    hwell _ _ (Function.surjInv_eq hsurj (toTorus4 x))
  have hFfun_cont : Continuous Ffun := by
    have hopen : IsOpenMap toTorus4 := by
      intro U hU
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨x, hxU, rfl⟩
      rw [isOpen_pi_iff] at hU
      obtain ⟨I, V, hV_open, hV_sub⟩ := hU x hxU
      let W : Set (UnitAddTorus (Fin 4)) :=
        Set.univ.pi (fun i : Fin 4 => (fun r : ℝ => (r : UnitAddCircle)) '' (if i ∈ I then V i else Set.univ))
      refine ⟨W, ?_, ?_, ?_⟩
      · rintro t ht
        have hch : ∀ i : Fin 4, ∃ r : ℝ, r ∈ (if i ∈ I then V i else Set.univ) ∧ (r : UnitAddCircle) = t i :=
          fun i => ht i (Set.mem_univ i)
        choose r hr_mem hr_eq using hch
        refine ⟨r, hV_sub fun i hi => ?_, funext hr_eq⟩
        have h := hr_mem i
        simp only [Finset.mem_coe.mp hi, ↓reduceIte] at h
        exact h
      · refine isOpen_set_pi Set.finite_univ fun i _ => ?_
        apply QuotientAddGroup.isOpenMap_coe
        split_ifs with hi
        · exact (hV_open i hi).1
        · exact isOpen_univ
      · intro i _
        refine ⟨x i, ?_, rfl⟩
        split_ifs with hi
        · exact (hV_open i hi).2
        · trivial
    have hcont : Continuous toTorus4 := continuous_pi fun i =>
      (QuotientAddGroup.continuous_mk).comp (continuous_apply i)
    have hq : Topology.IsQuotientMap toTorus4 := hopen.isQuotientMap hcont hsurj
    rw [hq.continuous_iff]
    convert hFraw_cont using 1
    ext x; exact hFfun_comp x
  let F : C(UnitAddTorus (Fin 4), ℂ) := ⟨Ffun, hFfun_cont⟩
  -- Compute the `m`-th Fourier coefficient of `F` = `(𝓕 f) (intVec m)`
  have hcoeff : ∀ m : Fin 4 → ℤ, UnitAddTorus.mFourierCoeff F m = (𝓕 f) (intVec m) := by
    intro m
    rw [UnitAddTorus.mFourierCoeff_eq_integral F m (0 : Fin 4 → ℝ)]
    have hbox_eq : {x : Fin 4 → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin 4 → ℝ) i) ((0 : Fin 4 → ℝ) i + 1)} =
        Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) := by
      ext x; simp
    rw [hbox_eq]
    have hmF_eq : ∀ x : Fin 4 → ℝ,
        UnitAddTorus.mFourier (-m) (toTorus4 x) =
          Complex.exp (-2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 x, intVec m⟫_ℝ : ℂ)) := by
      intro x
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus4, Pi.neg_apply,
        AddCircle.fourier_coe_apply, Int.cast_neg]
      rw [← Complex.exp_sum]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, intVec, WithLp.ofLp_toLp, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring
    have hintegrand : ∀ x : Fin 4 → ℝ,
        UnitAddTorus.mFourier (-m) (fun i => (x i : UnitAddCircle)) • F (fun i => (x i : UnitAddCircle)) =
          ∑' z : Fin 4 → ℤ,
            Complex.exp (-2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℂ)) *
              f (WithLp.toLp 2 x + intVec z) := by
      intro x
      change UnitAddTorus.mFourier (-m) (toTorus4 x) • Ffun (toTorus4 x) = _
      rw [hFfun_comp, hmF_eq, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun z => ?_
      congr 1
      rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
      have hphase : Complex.exp (-2 * Real.pi * Complex.I * (⟪intVec z, intVec m⟫_ℝ : ℂ)) = 1 := by
        have hint : ⟪intVec z, intVec m⟫_ℝ = ((∑ i : Fin 4, z i * m i : ℤ) : ℝ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, intVec, mul_comm]
        rw [hint]
        have harg : -2 * (Real.pi : ℂ) * Complex.I * (((∑ i : Fin 4, z i * m i : ℤ) : ℝ) : ℂ) =
            ((-(∑ i : Fin 4, z i * m i) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hphase, mul_one]
    simp_rw [hintegrand]
    let Q : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1)
    let g : (Fin 4 → ℤ) → (Fin 4 → ℝ) → ℂ := fun z x =>
      Complex.exp (-2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℂ)) *
        f (WithLp.toLp 2 x + intVec z)
    have hnorm_g : ∀ z x, ‖g z x‖ = ‖f (WithLp.toLp 2 x + intVec z)‖ := by
      intro z x
      dsimp [g]
      rw [norm_mul]
      have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I *
          (⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℂ))‖ = 1 := by
        have : -2 * (Real.pi : ℂ) * Complex.I * (⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℂ) =
            ((-2 * Real.pi * ⟪WithLp.toLp 2 x + intVec z, intVec m⟫_ℝ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    have hg_meas : ∀ z, AEStronglyMeasurable (g z) (volume.restrict Q) := fun z =>
      ((Continuous.cexp (by fun_prop)).mul (f.continuous.comp (by fun_prop))).aestronglyMeasurable
    have hg_lint : ∑' z : Fin 4 → ℤ, ∫⁻ x in Q, ‖g z x‖ₑ ≠ ⊤ := by
      obtain ⟨C, hC, hle⟩ := schwartz_norm_le_rpow_neg8 f
      have hQvol : volume Q = 1 := by
        dsimp [Q]; rw [Real.volume_pi_Ioc]; simp
      have hbound : ∀ z : Fin 4 → ℤ, ∫⁻ x in Q, ‖g z x‖ₑ ≤
          ENNReal.ofReal (C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
        intro z
        have hle_pt : ∀ x ∈ Q, ‖g z x‖ ≤ C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
          intro x hx
          rw [hnorm_g, add_comm]
          have hxnorm : ‖WithLp.toLp 2 x‖ ≤ 2 := by
            rw [EuclideanSpace.norm_eq]
            have hsum : ∑ i : Fin 4, ‖(WithLp.toLp 2 x) i‖ ^ 2 ≤ 4 := by
              calc ∑ i : Fin 4, ‖(WithLp.toLp 2 x) i‖ ^ 2
                  ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
                    have hxi := hx i (Set.mem_univ i)
                    simp only [Real.norm_eq_abs, abs_of_pos hxi.1]
                    nlinarith [hxi.1, hxi.2]
                _ = 4 := by simp
            calc √(∑ i : Fin 4, ‖(WithLp.toLp 2 x) i‖ ^ 2) ≤ √4 := Real.sqrt_le_sqrt hsum
              _ = 2 := by norm_num
          calc ‖f (intVec z + WithLp.toLp 2 x)‖
              ≤ C * (1 + ‖intVec z + WithLp.toLp 2 x‖) ^ (-8 : ℝ) := hle _
            _ ≤ C * ((1 + ‖WithLp.toLp 2 x‖) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (one_add_norm_shift_rpow_le z _) hC
            _ ≤ C * ((1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by gcongr
            _ = _ := by ring
        calc ∫⁻ x in Q, ‖g z x‖ₑ
            ≤ ∫⁻ _x in Q, ENNReal.ofReal (C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
              refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x hx => ?_
              rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
              exact ENNReal.ofReal_le_ofReal (by simpa using hle_pt x hx)
          _ = ENNReal.ofReal (C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) * volume Q := by
              rw [setLIntegral_const]
          _ = ENNReal.ofReal (C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
              rw [hQvol, mul_one]
      have hsum_real : Summable fun z : Fin 4 → ℤ =>
          C * (1 + 2) ^ 8 * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) :=
        (summable_int4_prod_rpow.mul_left ((1 + 2) ^ 8)).mul_left C |>.congr fun z => by ring
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum hg_meas hg_lint]
    -- Shift each integral from `Q` to `Q_z = ∏ i, (z i, z i + 1]`
    let Qz : (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun z =>
      Set.univ.pi (fun i : Fin 4 => Set.Ioc (z i : ℝ) ((z i : ℝ) + 1))
    let H : (Fin 4 → ℝ) → ℂ := fun y =>
      Complex.exp (-2 * Real.pi * Complex.I * (⟪WithLp.toLp 2 y, intVec m⟫_ℝ : ℂ)) *
        f (WithLp.toLp 2 y)
    have hshift : ∀ z : Fin 4 → ℤ, ∫ x in Q, g z x = ∫ y in Qz z, H y := by
      intro z
      let dz : Fin 4 → ℝ := fun i => (z i : ℝ)
      have hpre : (fun x : Fin 4 → ℝ => x + dz) ⁻¹' Qz z = Q := by
        ext x
        simp only [Set.mem_preimage, Qz, Q, Set.mem_pi, Set.mem_univ, forall_true_left,
          Set.mem_Ioc, Pi.add_apply, dz]
        constructor <;> intro h i <;> specialize h i <;> constructor <;> linarith
      have hmp : MeasurePreserving (fun x : Fin 4 → ℝ => x + dz) volume volume :=
        measurePreserving_add_right volume dz
      rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight dz) H (Qz z), hpre]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => ?_
      have heq : WithLp.toLp 2 (x + dz) = WithLp.toLp 2 x + intVec z := by
        ext i; simp [dz, intVec]
      simp [g, H, heq]
    simp_rw [hshift]
    have hdisj : Pairwise (Function.onFun Disjoint Qz) := by
      intro z₁ z₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy1 hy2
      apply hne
      ext i
      have h1 := hy1 i (Set.mem_univ i)
      have h2 := hy2 i (Set.mem_univ i)
      have hlt1 : (z₁ i : ℝ) < (z₂ i : ℝ) + 1 := lt_of_lt_of_le h1.1 h2.2
      have hlt2 : (z₂ i : ℝ) < (z₁ i : ℝ) + 1 := lt_of_lt_of_le h2.1 h1.2
      have h1' : z₁ i < z₂ i + 1 := by exact_mod_cast hlt1
      have h2' : z₂ i < z₁ i + 1 := by exact_mod_cast hlt2
      omega
    have hunion : ⋃ z : Fin 4 → ℤ, Qz z = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨fun i => Int.ceil (y i) - 1, fun i _ => ?_⟩
      simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_one]
      have h1 : y i ≤ (Int.ceil (y i) : ℝ) := Int.le_ceil (y i)
      have h2 : (Int.ceil (y i) : ℝ) - 1 < y i := by
        have := Int.ceil_lt_add_one (y i)
        linarith
      exact ⟨h2, by linarith⟩
    have hH_int : Integrable H volume := by
      have hmp := PiLp.volume_preserving_toLp (Fin 4)
      have hint_E4 : Integrable (fun v : E4 =>
          Complex.exp (-2 * Real.pi * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ)) * f v) volume := by
        refine f.integrable.norm.mono'
          (((Continuous.cexp (by fun_prop)).mul f.continuous).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun v => ?_)
        rw [norm_mul]
        have h1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ))‖ = 1 := by
          have : -2 * (Real.pi : ℂ) * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ) =
              ((-2 * Real.pi * ⟪v, intVec m⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [h1, one_mul]
      exact (hmp.integrable_comp_of_integrable hint_E4)
    rw [← integral_iUnion (fun z => MeasurableSet.univ_pi fun _ => measurableSet_Ioc) hdisj
      hH_int.integrableOn, hunion, Measure.restrict_univ]
    have hmp := PiLp.volume_preserving_toLp (Fin 4)
    have hEq_int : ∫ y : Fin 4 → ℝ, H y =
        ∫ v : E4, Complex.exp (-2 * Real.pi * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ)) * f v := by
      exact hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
        (fun v : E4 => Complex.exp (-2 * Real.pi * Complex.I * (⟪v, intVec m⟫_ℝ : ℂ)) * f v)
    rw [hEq_int, SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  -- Apply `UnitAddTorus.hasSum_mFourier_series_apply_of_summable` at `0`
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff F) := by
    have hFf := Summable.of_norm (by simpa using summable_int4_norm_schwartz (𝓕 f) 0)
    exact hFf.congr fun m => (hcoeff m).symm
  have hhasSum := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff (0 : UnitAddTorus (Fin 4))
  have htsum_eq := hhasSum.tsum_eq
  have hF0 : F (0 : UnitAddTorus (Fin 4)) = ∑' z : Fin 4 → ℤ, f (intVec z) := by
    have h0 : (0 : UnitAddTorus (Fin 4)) = toTorus4 (0 : Fin 4 → ℝ) := by
      ext i; simp [toTorus4]
    rw [h0]
    change Ffun (toTorus4 (0 : Fin 4 → ℝ)) = _
    rw [hFfun_comp]
    dsimp [Fraw]
    refine tsum_congr fun z => ?_
    rw [zero_add]
  rw [hF0] at htsum_eq
  rw [← htsum_eq]
  refine tsum_congr fun m => ?_
  rw [hcoeff m]
  have hm0 : UnitAddTorus.mFourier m (0 : UnitAddTorus (Fin 4)) = 1 := by
    simp [UnitAddTorus.mFourier]
  rw [hm0, smul_eq_mul, mul_one]

/-- 4D Poisson summation on `ℤ⁴` with phase shift `w : E4`. -/
theorem poisson_Z4_schwartz_shift (f : 𝓢(E4, ℂ)) (w : E4) :
    (∑' z : Fin 4 → ℤ, Complex.exp (2 * Real.pi * Complex.I * (⟪w, intVec z⟫_ℝ : ℂ)) * f (intVec z)) =
      ∑' m : Fin 4 → ℤ, (𝓕 f) (intVec m - w) := by
  have htg : (fun x : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫_ℝ : ℂ))).HasTemperateGrowth := by
    have hlin : (fun x : E4 => 2 * Real.pi * ⟪w, x⟫_ℝ).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const (2 * Real.pi)).mul (Function.hasTemperateGrowth_inner_right w)
    have h1 := Complex.hasTemperateGrowth_exp_mul_I.comp hlin
    have heq : (fun x : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫_ℝ : ℂ))) =
        (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ∘ (fun x : E4 => 2 * Real.pi * ⟪w, x⟫_ℝ) := by
      ext x; simp only [Function.comp_apply]; congr 1; push_cast; ring
    rw [heq]; exact h1
  let g : 𝓢(E4, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun x : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫_ℝ : ℂ))) f
  have hg_apply : ∀ x : E4, g x =
      Complex.exp (2 * Real.pi * Complex.I * (⟪w, x⟫_ℝ : ℂ)) * f x := fun x => by
    simp [g, SchwartzMap.smulLeftCLM_apply_apply htg]
  have hFg : ∀ ξ : E4, (𝓕 g) ξ = (𝓕 f) (ξ - w) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hg_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [inner_sub_right, real_inner_comm w x]
    push_cast; ring
  have hp := poisson_Z4_schwartz g
  simp_rw [hg_apply, hFg] at hp
  exact hp

/-- Self-duality helpers for `D₄`. -/
private def halfVecQ (m : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun i => (m i : ℝ) + 1 / 2)

private def halfConstQ : E4 :=
  WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))

private lemma Q0Mat_mul_self_q : Q0Mat * Q0Mat = 1 := by
  have h := Q0Mat_orth
  rw [Matrix.mem_orthogonalGroup_iff, Q0Mat_symm] at h
  exact h

private lemma Q0Mat_invol_q (v : E4) : Q0Mat.toEuclideanLin (Q0Mat.toEuclideanLin v) = v := by
  have hmul : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ x : E4,
      (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
    intro A B x; ext i
    simp only [toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← hmul, Q0Mat_mul_self_q]
  simp

lemma Q0Mat_norm_sq_q (v : E4) : ‖Q0Mat.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hsym : ∀ u w : E4, ⟪u, Q0Mat.toEuclideanLin w⟫_ℝ = ⟪Q0Mat.toEuclideanLin u, w⟫_ℝ := by
    intro u w
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      toEuclideanLin_apply_coord, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : Q0Mat j i = Q0Mat i j := by
      have := congrFun (congrFun Q0Mat_symm i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]; ring
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← hsym, Q0Mat_invol_q]

private lemma Q0Mat_coords_q (v : E4) :
    (Real.sqrt 2 • Q0Mat.toEuclideanLin v) 0 = v 0 + v 1 ∧
    (Real.sqrt 2 • Q0Mat.toEuclideanLin v) 1 = v 0 - v 1 ∧
    (Real.sqrt 2 • Q0Mat.toEuclideanLin v) 2 = v 2 + v 3 ∧
    (Real.sqrt 2 • Q0Mat.toEuclideanLin v) 3 = v 2 - v 3 := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [PiLp.smul_apply, smul_eq_mul, toEuclideanLin_apply_coord, Q0Mat, Fin.sum_univ_four] <;>
    field_simp <;> ring

private def d4FromInlQ (m : Fin 4 → ℤ) : D4 :=
  ⟨Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m), by
    have hc := Q0Mat_coords_q (intVec m)
    refine ⟨![m 0 + m 1, m 0 - m 1, m 2 + m 3, m 2 - m 3], ?_, ⟨m 0 + m 2, ?_⟩⟩
    · intro i
      fin_cases i
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 0 = _; rw [hc.1]; simp [intVec]
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 1 = _; rw [hc.2.1]; simp [intVec]
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 2 = _; rw [hc.2.2.1]; simp [intVec]
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 3 = _; rw [hc.2.2.2]; simp [intVec]
    · simp [Fin.sum_univ_four]; ring⟩

private def d4FromInrQ (m : Fin 4 → ℤ) : D4 :=
  ⟨Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m), by
    have hc := Q0Mat_coords_q (halfVecQ m)
    refine ⟨![m 0 + m 1 + 1, m 0 - m 1, m 2 + m 3 + 1, m 2 - m 3], ?_, ⟨m 0 + m 2 + 1, ?_⟩⟩
    · intro i
      fin_cases i
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 0 = _; rw [hc.1]; simp [halfVecQ]; ring
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 1 = _; rw [hc.2.1]; simp [halfVecQ]
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 2 = _; rw [hc.2.2.1]; simp [halfVecQ]; ring
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 3 = _; rw [hc.2.2.2]; simp [halfVecQ]
    · simp [Fin.sum_univ_four]; ring⟩

private def d4EquivSumQ : ((Fin 4 → ℤ) ⊕ (Fin 4 → ℤ)) ≃ D4 where
  toFun s := match s with | Sum.inl m => d4FromInlQ m | Sum.inr m => d4FromInrQ m
  invFun v :=
    let z : Fin 4 → ℤ := fun i => (v.2.choose) i
    if Even (z 0 + z 1) then
      Sum.inl ![(z 0 + z 1) / 2, (z 0 - z 1) / 2, (z 2 + z 3) / 2, (z 2 - z 3) / 2]
    else
      Sum.inr ![(z 0 + z 1 - 1) / 2, (z 0 - z 1 - 1) / 2, (z 2 + z 3 - 1) / 2, (z 2 - z 3 - 1) / 2]
  left_inv s := by
    cases s with
    | inl m =>
      dsimp only
      set v := d4FromInlQ m
      set z := v.2.choose
      have hz := v.2.choose_spec.1
      have hc := Q0Mat_coords_q (intVec m)
      have hz0 : z 0 = m 0 + m 1 := by
        have h : (z 0 : ℝ) = ((m 0 + m 1 : ℤ) : ℝ) := by
          rw [← hz 0]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 0 = _
          rw [hc.1]; simp [intVec]
        exact_mod_cast h
      have hz1 : z 1 = m 0 - m 1 := by
        have h : (z 1 : ℝ) = ((m 0 - m 1 : ℤ) : ℝ) := by
          rw [← hz 1]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 1 = _
          rw [hc.2.1]; simp [intVec]
        exact_mod_cast h
      have hz2 : z 2 = m 2 + m 3 := by
        have h : (z 2 : ℝ) = ((m 2 + m 3 : ℤ) : ℝ) := by
          rw [← hz 2]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 2 = _
          rw [hc.2.2.1]; simp [intVec]
        exact_mod_cast h
      have hz3 : z 3 = m 2 - m 3 := by
        have h : (z 3 : ℝ) = ((m 2 - m 3 : ℤ) : ℝ) := by
          rw [← hz 3]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) 3 = _
          rw [hc.2.2.2]; simp [intVec]
        exact_mod_cast h
      have hev : Even (z 0 + z 1) := ⟨m 0, by omega⟩
      simp only [hev, ↓reduceIte]
      congr 1; ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3] <;> omega
    | inr m =>
      dsimp only
      set v := d4FromInrQ m
      set z := v.2.choose
      have hz := v.2.choose_spec.1
      have hc := Q0Mat_coords_q (halfVecQ m)
      have hz0 : z 0 = m 0 + m 1 + 1 := by
        have h : (z 0 : ℝ) = ((m 0 + m 1 + 1 : ℤ) : ℝ) := by
          rw [← hz 0]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 0 = _
          rw [hc.1]; simp [halfVecQ]; ring
        exact_mod_cast h
      have hz1 : z 1 = m 0 - m 1 := by
        have h : (z 1 : ℝ) = ((m 0 - m 1 : ℤ) : ℝ) := by
          rw [← hz 1]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 1 = _
          rw [hc.2.1]; simp [halfVecQ]
        exact_mod_cast h
      have hz2 : z 2 = m 2 + m 3 + 1 := by
        have h : (z 2 : ℝ) = ((m 2 + m 3 + 1 : ℤ) : ℝ) := by
          rw [← hz 2]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 2 = _
          rw [hc.2.2.1]; simp [halfVecQ]; ring
        exact_mod_cast h
      have hz3 : z 3 = m 2 - m 3 := by
        have h : (z 3 : ℝ) = ((m 2 - m 3 : ℤ) : ℝ) := by
          rw [← hz 3]; change (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) 3 = _
          rw [hc.2.2.2]; simp [halfVecQ]
        exact_mod_cast h
      have hodd : ¬ Even (z 0 + z 1) := by rintro ⟨k, hk⟩; omega
      simp only [hodd, ↓reduceIte]
      congr 1; ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3] <;> omega
  right_inv v := by
    dsimp only
    set z := v.2.choose
    have hz := v.2.choose_spec.1
    have hsum_ev : Even (z 0 + z 1 + z 2 + z 3) := by
      simpa [Fin.sum_univ_four, add_assoc] using v.2.choose_spec.2
    rcases hsum_ev with ⟨K, hK⟩
    by_cases h01 : Even (z 0 + z 1)
    · simp only [h01, ↓reduceIte]
      rcases h01 with ⟨a, ha⟩
      have hd0 : (z 0 + z 1) / 2 + (z 0 - z 1) / 2 = z 0 := by omega
      have hd1 : (z 0 + z 1) / 2 - (z 0 - z 1) / 2 = z 1 := by omega
      have hd2 : (z 2 + z 3) / 2 + (z 2 - z 3) / 2 = z 2 := by omega
      have hd3 : (z 2 + z 3) / 2 - (z 2 - z 3) / 2 = z 3 := by omega
      apply Subtype.ext; ext i; rw [hz i]
      have hc := Q0Mat_coords_q (intVec ![(z 0 + z 1) / 2, (z 0 - z 1) / 2, (z 2 + z 3) / 2, (z 2 - z 3) / 2])
      fin_cases i
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 0 = _; rw [hc.1]; simp only [intVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast hd0
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 1 = _; rw [hc.2.1]; simp only [intVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; exact_mod_cast hd1
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 2 = _; rw [hc.2.2.1]; simp only [intVec, WithLp.ofLp_toLp, Matrix.cons_val]; exact_mod_cast hd2
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 3 = _; rw [hc.2.2.2]; simp only [intVec, WithLp.ofLp_toLp, Matrix.cons_val]; exact_mod_cast hd3
    · simp only [h01, ↓reduceIte]
      have h01_odd : (z 0 + z 1) % 2 = 1 := by rw [Int.even_iff] at h01; omega
      have hd0 : (z 0 + z 1 - 1) / 2 + (z 0 - z 1 - 1) / 2 + 1 = z 0 := by omega
      have hd1 : (z 0 + z 1 - 1) / 2 - (z 0 - z 1 - 1) / 2 = z 1 := by omega
      have hd2 : (z 2 + z 3 - 1) / 2 + (z 2 - z 3 - 1) / 2 + 1 = z 2 := by omega
      have hd3 : (z 2 + z 3 - 1) / 2 - (z 2 - z 3 - 1) / 2 = z 3 := by omega
      apply Subtype.ext; ext i; rw [hz i]
      have hc := Q0Mat_coords_q (halfVecQ ![(z 0 + z 1 - 1) / 2, (z 0 - z 1 - 1) / 2, (z 2 + z 3 - 1) / 2, (z 2 - z 3 - 1) / 2])
      fin_cases i
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 0 = (z 0 : ℝ); rw [hc.1]
        simp only [halfVecQ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (((z 0 + z 1 - 1) / 2 + (z 0 - z 1 - 1) / 2 + 1 : ℤ) : ℝ) = (z 0 : ℝ) := by exact_mod_cast hd0
        push_cast at h1; linarith
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 1 = (z 1 : ℝ); rw [hc.2.1]
        simp only [halfVecQ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : (((z 0 + z 1 - 1) / 2 - (z 0 - z 1 - 1) / 2 : ℤ) : ℝ) = (z 1 : ℝ) := by exact_mod_cast hd1
        push_cast at h1; linarith
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 2 = (z 2 : ℝ); rw [hc.2.2.1]
        simp only [halfVecQ, WithLp.ofLp_toLp, Matrix.cons_val]
        have h1 : (((z 2 + z 3 - 1) / 2 + (z 2 - z 3 - 1) / 2 + 1 : ℤ) : ℝ) = (z 2 : ℝ) := by exact_mod_cast hd2
        push_cast at h1; linarith
      · change (Real.sqrt 2 • Q0Mat.toEuclideanLin _) 3 = (z 3 : ℝ); rw [hc.2.2.2]
        simp only [halfVecQ, WithLp.ofLp_toLp, Matrix.cons_val]
        have h1 : (((z 2 + z 3 - 1) / 2 - (z 2 - z 3 - 1) / 2 : ℤ) : ℝ) = (z 3 : ℝ) := by exact_mod_cast hd3
        push_cast at h1; linarith

private lemma dual_d4EquivSumQ_inl (m : Fin 4 → ℤ) :
    (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (d4EquivSumQ (Sum.inl m) : E4) = intVec m := by
  change (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (Real.sqrt 2 • Q0Mat.toEuclideanLin (intVec m)) = _
  rw [map_smul, Q0Mat_invol_q, smul_smul]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, one_smul]

private lemma dual_d4EquivSumQ_inr (m : Fin 4 → ℤ) :
    (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (d4EquivSumQ (Sum.inr m) : E4) = halfVecQ m := by
  change (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (Real.sqrt 2 • Q0Mat.toEuclideanLin (halfVecQ m)) = _
  rw [map_smul, Q0Mat_invol_q, smul_smul]
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, one_smul]

private lemma countable_D4 : Countable D4 := Function.Injective.countable d4EquivSumQ.symm.injective

/-- 4D Poisson summation on `D₄` with phase shift `q : E4` for any Schwartz function `f : 𝓢(E4, ℂ)`. -/
theorem poisson_D4_schwartz_shift (f : 𝓢(E4, ℂ)) (q : E4) :
    (∑' v : D4, Complex.exp (2 * Real.pi * Complex.I * (⟪q, (v : E4)⟫_ℝ : ℂ)) * f (v : E4)) =
      (1 / 2 : ℂ) * ∑' v : D4, (𝓕 f) ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q) := by
  let d4IntSet : Set (Fin 4 → ℤ) := {z | Even (∑ i : Fin 4, z i)}
  let d4IntEquiv : d4IntSet ≃ D4 :=
    { toFun := fun z => ⟨intVec z.1, ⟨z.1, fun _ => rfl, z.2⟩⟩
      invFun := fun v => ⟨v.2.choose, v.2.choose_spec.2⟩
      left_inv := fun z => by
        ext i
        have h := (⟨intVec z.1, ⟨z.1, fun _ => rfl, z.2⟩⟩ : D4).2.choose_spec.1 i
        change (intVec z.1) i = _ at h
        simp only [intVec, WithLp.ofLp_toLp] at h
        exact_mod_cast h.symm
      right_inv := fun v => by
        ext i; simp only [intVec, WithLp.ofLp_toLp]; exact (v.2.choose_spec.1 i).symm }
  let g : E4 → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (⟪q, x⟫_ℝ : ℂ)) * f x
  have hnorm_Z : Summable fun z : Fin 4 → ℤ => ‖g (intVec z)‖ := by
    have hZ : Summable fun z : Fin 4 → ℤ => ‖f (intVec z)‖ := by
      simpa using summable_int4_norm_schwartz f 0
    refine Summable.of_norm_bounded hZ fun z => ?_
    dsimp [g]
    rw [abs_of_nonneg (norm_nonneg _), norm_mul]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪q, intVec z⟫_ℝ : ℂ))‖ = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (⟪q, intVec z⟫_ℝ : ℂ) =
          ((2 * Real.pi * ⟪q, intVec z⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have h1 : Summable fun z : Fin 4 → ℤ => g (intVec z) := Summable.of_norm hnorm_Z
  have h2 : Summable fun z : Fin 4 → ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) * g (intVec z) := by
    refine Summable.of_norm_bounded hnorm_Z fun z => ?_
    rw [norm_mul]
    have h1' : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ))‖ = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ) =
          ((2 * Real.pi * ⟪halfConstQ, intVec z⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1', one_mul]
  have hD4_half : (∑' v : D4, g (v : E4)) =
      (1 / 2 : ℂ) * ((∑' z : Fin 4 → ℤ, g (intVec z)) +
        ∑' z : Fin 4 → ℤ,
          Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) * g (intVec z)) := by
    rw [← h1.tsum_add h2, ← tsum_mul_left, ← d4IntEquiv.tsum_eq]
    change (∑' z : d4IntSet, g (intVec z.1)) = _
    rw [tsum_subtype d4IntSet (fun z => g (intVec z))]
    congr 1; ext z
    have hpar : Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) =
        if Even (∑ k : Fin 4, z k) then 1 else -1 := by
      have hh : ⟪halfConstQ, intVec z⟫_ℝ = (1 / 2 : ℝ) * ((∑ k : Fin 4, z k : ℤ) : ℝ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, halfConstQ, intVec, Finset.mul_sum, mul_comm]
      rw [hh]
      rcases Int.even_or_odd (∑ k : Fin 4, z k) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hev : Even (∑ k : Fin 4, z k) := ⟨m, hm⟩
        simp only [hev, ↓reduceIte]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * (((∑ k : Fin 4, z k : ℤ) : ℝ)) : ℝ) : ℂ) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hm]; push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      · have hodd : ¬ Even (∑ k : Fin 4, z k) := by rintro ⟨n, hn⟩; omega
        simp only [hodd, ↓reduceIte]
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) * (((∑ k : Fin 4, z k : ℤ) : ℝ)) : ℝ) : ℂ) =
            Real.pi * Complex.I + (m : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hm]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [Set.indicator, d4IntSet, Set.mem_ofPred_eq, hpar]
    split_ifs <;> ring
  change (∑' v : D4, g (v : E4)) = _
  rw [hD4_half]
  congr 1
  have hS1 : (∑' z : Fin 4 → ℤ, g (intVec z)) = ∑' m : Fin 4 → ℤ, (𝓕 f) (intVec m - q) :=
    poisson_Z4_schwartz_shift f q
  have hS2 : (∑' z : Fin 4 → ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) * g (intVec z)) =
      ∑' m : Fin 4 → ℤ, (𝓕 f) (halfVecQ m - q) := by
    have hrew : (fun z : Fin 4 → ℤ =>
        Complex.exp (2 * Real.pi * Complex.I * (⟪halfConstQ, intVec z⟫_ℝ : ℂ)) * g (intVec z)) =
        fun z => Complex.exp (2 * Real.pi * Complex.I * (⟪q + halfConstQ, intVec z⟫_ℝ : ℂ)) * f (intVec z) := by
      ext z; dsimp [g]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; rw [inner_add_left]; push_cast; ring
    rw [hrew, poisson_Z4_schwartz_shift f (q + halfConstQ)]
    let eShift : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) := Equiv.addLeft (fun _ : Fin 4 => (1 : ℤ))
    rw [← eShift.tsum_eq]
    refine tsum_congr fun m => ?_
    congr 1; ext i
    change ((1 + m i : ℤ) : ℝ) - (q i + 1 / 2) = (m i : ℝ) + 1 / 2 - q i
    push_cast; ring
  rw [hS1, hS2]
  rw [← d4EquivSumQ.tsum_eq]
  have hsum_inl : Summable fun m : Fin 4 → ℤ => (𝓕 f) (intVec m - q) :=
    Summable.of_norm (by simpa [sub_eq_add_neg] using summable_int4_norm_schwartz (𝓕 f) (-q))
  have hsum_inr : Summable fun m : Fin 4 → ℤ => (𝓕 f) (halfVecQ m - q) := by
    have h := summable_int4_norm_schwartz (𝓕 f) (halfConstQ - q)
    refine Summable.of_norm (h.congr fun m => ?_)
    congr 2; ext i; simp [intVec, halfVecQ, halfConstQ]; ring
  rw [Summable.tsum_sum]
  · congr 1
    · refine tsum_congr fun m => ?_; simp only [dual_d4EquivSumQ_inl]
    · refine tsum_congr fun m => ?_; simp only [dual_d4EquivSumQ_inr]
  · exact hsum_inl.congr fun m => by simp only [Function.comp_apply, dual_d4EquivSumQ_inl]
  · exact hsum_inr.congr fun m => by simp only [Function.comp_apply, dual_d4EquivSumQ_inr]

/-- Unshifted 4D Poisson summation on `D₄` for any Schwartz function `f : 𝓢(E4, ℂ)`. -/
theorem poisson_D4_schwartz (f : 𝓢(E4, ℂ)) :
    (∑' v : D4, f (v : E4)) =
      (1 / 2 : ℂ) * ∑' v : D4, (𝓕 f) ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)) := by
  have h := poisson_D4_schwartz_shift f 0
  simpa using h

/-- Affine 4D Poisson summation on `D₄`: for any `f : 𝓢(E4, ℂ)` and invertible `F` with `det F > 0`,
`∑_{v ∈ D₄} f(F v) = (1 / (2 det F)) ∑_{v ∈ D₄} (𝓕 f)((1/√2) (F⁻¹)ᵀ Q₀ v)`. -/
theorem poisson_D4_schwartz_affine (f : 𝓢(E4, ℂ)) (F : Matrix (Fin 4) (Fin 4) ℝ) (hF : 0 < F.det) :
    (∑' v : D4, f (F.toEuclideanLin (v : E4))) =
      ((1 / (2 * F.det) : ℝ) : ℂ) *
        ∑' v : D4, (𝓕 f) ((1 / Real.sqrt 2 : ℝ) • (F⁻¹)ᵀ.toEuclideanLin (Q0Mat.toEuclideanLin (v : E4))) := by
  have hF_unit : IsUnit F.det := hF.ne'.isUnit
  have hFFinv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F hF_unit
  have hFinvF : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hF_unit
  have hmul_lin : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ x : E4,
      (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
    intro A B x; ext i
    simp only [toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  let eF : E4 ≃L[ℝ] E4 :=
    LinearEquiv.toContinuousLinearEquiv
      { toLinearMap := F.toEuclideanLin
        invFun := F⁻¹.toEuclideanLin
        left_inv := fun x => by
          change F⁻¹.toEuclideanLin (F.toEuclideanLin x) = x
          rw [← hmul_lin, hFinvF]; simp
        right_inv := fun x => by
          change F.toEuclideanLin (F⁻¹.toEuclideanLin x) = x
          rw [← hmul_lin, hFFinv]; simp }
  let g : 𝓢(E4, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eF f
  have hg_apply : ∀ x : E4, g x = f (F.toEuclideanLin x) := fun _ => rfl
  have hlin_det : LinearMap.det F.toEuclideanLin = F.det := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
    have hconj : F.toEuclideanLin = e.toLinearMap.comp (F.mulVecLin.comp e.symm.toLinearMap) := by
      ext v i; simp [e, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
    rw [hconj, LinearMap.det_conj, Matrix.det_mulVecLin]
  have hlin_det_inv : LinearMap.det F⁻¹.toEuclideanLin = F.det⁻¹ := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
    have hconj : F⁻¹.toEuclideanLin = e.toLinearMap.comp (F⁻¹.mulVecLin.comp e.symm.toLinearMap) := by
      ext v i; simp [e, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
    rw [hconj, LinearMap.det_conj, Matrix.det_mulVecLin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hmap_vol : Measure.map eF volume = ENNReal.ofReal F.det⁻¹ • (volume : Measure E4) := by
    ext s hs
    rw [Measure.map_apply eF.continuous.measurable hs, smul_apply, smul_eq_mul]
    have hpre : (eF : E4 → E4) ⁻¹' s = F⁻¹.toEuclideanLin '' s := by
      ext x
      constructor
      · intro hx; exact ⟨eF x, hx, eF.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        have : eF (F⁻¹.toEuclideanLin y) = y := eF.apply_symm_apply y
        simpa [this] using hy
    rw [hpre, Measure.addHaar_image_linearMap volume F⁻¹.toEuclideanLin s, hlin_det_inv,
      abs_of_pos (inv_pos.mpr hF)]
  have hFg : ∀ ξ : E4, (𝓕 g) ξ = ((F.det⁻¹ : ℝ) : ℂ) * (𝓕 f) ((F⁻¹)ᵀ.toEuclideanLin ξ) := by
    intro ξ
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    let hIntegrand : E4 → ℂ := fun y =>
      Complex.exp (((-2 * Real.pi * ⟪y, (F⁻¹)ᵀ.toEuclideanLin ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f y
    have hchg : ∫ x : E4, hIntegrand (eF x) = F.det⁻¹ • ∫ y : E4, hIntegrand y := by
      have h1 := integral_map eF.continuous.measurable.aemeasurable
        (f := hIntegrand) (μ := (volume : Measure E4))
        (((Continuous.cexp (by fun_prop)).smul f.continuous).aestronglyMeasurable)
      rw [hmap_vol, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hF).le] at h1
      exact h1.symm
    have hinner : ∀ x : E4, ⟪F.toEuclideanLin x, (F⁻¹)ᵀ.toEuclideanLin ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
      intro x
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        toEuclideanLin_apply_coord, Matrix.transpose_apply]
      have h1 : ∑ i : Fin 4, (∑ j : Fin 4, F⁻¹ j i * ξ j) * ∑ k : Fin 4, F i k * x k =
          ∑ j : Fin 4, ∑ k : Fin 4, (∑ i : Fin 4, F⁻¹ j i * F i k) * (ξ j * x k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      have h2 : ∀ j k : Fin 4, ∑ i : Fin 4, F⁻¹ j i * F i k = if j = k then 1 else 0 := by
        intro j k
        have := congrFun (congrFun hFinvF j) k
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp_rw [h2]
      simp
    have hlhs_eq : (fun x : E4 =>
        Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • g x) =
        fun x : E4 => hIntegrand (eF x) := by
      ext x
      dsimp [hIntegrand]
      change _ = Complex.exp (((-2 * Real.pi * ⟪F.toEuclideanLin x, (F⁻¹)ᵀ.toEuclideanLin ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        f (F.toEuclideanLin x)
      rw [hinner x, hg_apply, smul_eq_mul]
    rw [hlhs_eq, hchg, Complex.real_smul]
  have hp := poisson_D4_schwartz g
  simp_rw [hg_apply, hFg] at hp
  rw [hp, tsum_mul_left, ← mul_assoc]
  congr 1
  · push_cast; ring
  · refine tsum_congr fun v => ?_
    rw [map_smul]

end SchwartzPoisson

/-! ## Section 2 (Q.1): The auxiliary kernel `hAux` and `fStar`, and uniform `C³` decay -/

section Q1Kernel

-- The profile and the threshold are defined with the comparison statements.

lemma M_aux_ge_20 : (20 : ℝ) ≤ M_aux := le_max_left _ _

lemma M_aux_pos : 0 < M_aux := lt_of_lt_of_le (by norm_num) M_aux_ge_20

lemma T0_ge_200 : (200 : ℝ) ≤ T₀ := le_trans (le_max_left _ _) (le_max_left _ _)

lemma T0_pos : 0 < T₀ := lt_of_lt_of_le (by norm_num) T0_ge_200

lemma T0_ge_inner : 8 * (10 + M_aux) / deltaBump ^ 2 ≤ T₀ :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma T0_ge_tail : 100000 * (B_inf_const + 1) ≤ T₀ := le_max_right _ _

-- The signed kernel is the inverse transform of this profile.

/-- `fStar T` is even: `fStar T (-x) = fStar T x`. -/
theorem fStar_even (T : ℝ) (x : E4) : fStar T (-x) = fStar T x := by
  unfold fStar
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inner_neg_left, mul_neg, Real.cos_neg]

/-! ### Basic cutoff value lemmas -/

lemma chiCut_nonneg (s : ℝ) : 0 ≤ chiCut s := chiBump.nonneg
lemma chiCut_le_one (s : ℝ) : chiCut s ≤ 1 := chiBump.le_one
lemma chiCut_one_of_abs_le {s : ℝ} (hs : |s - 1| ≤ 1 / 64) : chiCut s = 1 :=
  chiBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, chiBump] using hs)
lemma chiCut_zero_of_abs_ge {s : ℝ} (hs : 1 / 32 ≤ |s - 1|) : chiCut s = 0 :=
  chiBump.zero_of_le_dist (by simpa [Real.dist_eq, chiBump] using hs)

lemma chiInf_nonneg (s : ℝ) : 0 ≤ chiInf s := sub_nonneg.mpr bumpInf.le_one
lemma chiInf_le_one (s : ℝ) : chiInf s ≤ 1 := sub_le_self 1 bumpInf.nonneg
lemma chiInf_zero_of_abs_le {s : ℝ} (hs : |s| ≤ 3 / 2) : chiInf s = 0 := by
  unfold chiInf
  have h1 : bumpInf s = 1 :=
    bumpInf.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, bumpInf] using hs)
  rw [h1, sub_self]
lemma chiInf_one_of_abs_ge {s : ℝ} (hs : 7 / 4 ≤ |s|) : chiInf s = 1 := by
  unfold chiInf
  have h0 : bumpInf s = 0 :=
    bumpInf.zero_of_le_dist (by simpa [Real.dist_eq, bumpInf] using hs)
  rw [h0, sub_zero]

lemma psiCut_nonneg (s : ℝ) : 0 ≤ psiCut s := psiBump.nonneg
lemma psiCut_le_one (s : ℝ) : psiCut s ≤ 1 := psiBump.le_one
lemma psiCut_one_of_abs_le {s : ℝ} (hs : |s| ≤ 1 - deltaBump) : psiCut s = 1 :=
  psiBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, psiBump] using hs)
lemma psiCut_zero_of_abs_ge {s : ℝ} (hs : 1 - deltaBump / 2 ≤ |s|) : psiCut s = 0 :=
  psiBump.zero_of_le_dist (by simpa [Real.dist_eq, psiBump] using hs)

/-- Value of `hAux T` at `s = 0`: `hAux T 0 = M_aux`. -/
theorem hAux_zero (T : ℝ) : hAux T 0 = M_aux := by
  unfold hAux h0 hInf
  have hc : chiCut 0 = 0 := chiCut_zero_of_abs_ge (by norm_num)
  have hi : chiInf 0 = 0 := chiInf_zero_of_abs_le (by norm_num)
  have hp : psiCut 0 = 1 := psiCut_one_of_abs_le (by norm_num [deltaBump])
  rw [hc, hi, hp]; ring

/-- Exact contact of `hAux T` with `g_T(s) = exp (T (1 - s)) / T` at every positive integer `n ≥ 1`. -/
theorem hAux_eq_gT_pos_nat (T : ℝ) (_hT : T₀ ≤ T) (n : ℕ) (hn : 1 ≤ n) :
    hAux T (n : ℝ) = Real.exp (T * (1 - (n : ℝ))) / T := by
  unfold hAux h0 hInf
  have hp : psiCut (n : ℝ) = 0 := by
    apply psiCut_zero_of_abs_ge
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show (0 : ℝ) < deltaBump / 2 by norm_num [deltaBump]]
  rw [hp, mul_zero, add_zero]
  by_cases hn1 : n = 1
  · subst hn1
    have hc : chiCut 1 = 1 := chiCut_one_of_abs_le (by norm_num)
    have hi : chiInf 1 = 0 := chiInf_zero_of_abs_le (by norm_num)
    simp only [Nat.cast_one, hc, hi, sub_self, mul_zero, Real.exp_zero, zero_mul, add_zero, one_mul,
      sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  · have hn2 : 2 ≤ n := by omega
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hc : chiCut (n : ℝ) = 0 := by
      apply chiCut_zero_of_abs_ge
      rw [abs_of_nonneg (by linarith)]; linarith
    have hi : chiInf (n : ℝ) = 1 := by
      apply chiInf_one_of_abs_ge
      rw [abs_of_nonneg (by linarith)]; linarith
    rw [hc, hi]; ring

/-- Elementary Taylor lower bound `exp (-z) ≥ 1 - z + (exp (-2) / 2) z²` for `z ∈ [0, 2]`. -/
private lemma exp_neg_ge_quad_on_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 2) :
    1 - z + (Real.exp (-2) / 2) * z ^ 2 ≤ Real.exp (-z) := by
  let F : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + (Real.exp (-2) / 2) * t ^ 2)
  let F' : ℝ → ℝ := fun t => -Real.exp (-t) + 1 - Real.exp (-2) * t
  have hF' : ∀ t, HasDerivAt F (F' t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun u : ℝ => 1 - u + (Real.exp (-2) / 2) * u ^ 2)
        (-1 + Real.exp (-2) * t) t := by
      have ha : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun u : ℝ => (Real.exp (-2) / 2) * u ^ 2) (Real.exp (-2) * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (Real.exp (-2) / 2)) using 1; ring
      exact ha.add hb
    convert h1.sub h2 using 1; dsimp [F']; ring
  have hF'' : ∀ t, HasDerivAt F' (Real.exp (-t) - Real.exp (-2)) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-t)) t := by
      have := ((hasDerivAt_neg t).exp).neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-2) * u) (Real.exp (-2)) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.exp (-2))
    convert (h1.add_const 1).sub h2 using 1
  have hF'_mono : MonotoneOn F' (Set.Icc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
    · exact fun t _ => (hF'' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hF'' t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 2 := interior_subset ht
      rw [(hF'' t).deriv]
      have ht2 : -2 ≤ -t := by linarith [ht_icc.2]
      linarith [Real.exp_le_exp.mpr ht2]
  have hF'_nn : ∀ t ∈ Set.Icc 0 2, 0 ≤ F' t := fun t ht => by
    have h0 : F' 0 = 0 := by simp [F']
    rw [← h0]
    exact hF'_mono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hF_mono : MonotoneOn F (Set.Icc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
    · exact fun t _ => (hF' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hF' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF' t).deriv]
      exact hF'_nn t (interior_subset ht)
  have h0 : F 0 = 0 := by simp [F]
  have hge := hF_mono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz2⟩ hz0
  rw [h0] at hge
  dsimp [F] at hge
  linarith

/-- Local upper bound `h0 T s ≤ exp (T (1 - s)) / T` for `T ≥ 128`. -/
private lemma h0_le_gT {T : ℝ} (hT : 128 ≤ T) (s : ℝ) :
    h0 T s ≤ Real.exp (T * (1 - s)) / T := by
  have hTpos : 0 < T := by linarith
  unfold h0
  by_cases hsupp : 1 / 32 ≤ |s - 1|
  · rw [chiCut_zero_of_abs_ge hsupp, zero_mul]
    positivity
  · push Not at hsupp
    set z : ℝ := T * (s - 1)
    have hpoly : T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2 ≤ Real.exp (T * (1 - s)) / T := by
      have harg : T * (1 - s) = -z := by dsimp [z]; ring
      rw [harg, le_div_iff₀ hTpos]
      have hlhs : (T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2) * T = 1 - z + (8 / T) * z ^ 2 := by
        dsimp [z]; field_simp
      rw [hlhs]
      by_cases hz0 : z ≤ 0
      · have hneg : 0 ≤ -z := by linarith
        have hexp : 1 + (-z) + (-z) ^ 2 / 2 ≤ Real.exp (-z) := by
          have := Real.sum_le_exp_of_nonneg hneg 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have h8T : 8 / T ≤ 1 / 2 := by rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith
        nlinarith [sq_nonneg z]
      · push Not at hz0
        by_cases hz2 : z ≤ 2
        · have hquad := exp_neg_ge_quad_on_Icc hz0.le hz2
          have hexp2 : Real.exp 2 ≤ 8 := by
            have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [h2]
            nlinarith [Real.exp_pos 1]
          have hinv : (1 / 16 : ℝ) ≤ Real.exp (-2) / 2 := by
            rw [Real.exp_neg, div_eq_mul_inv]
            have : (8 : ℝ)⁻¹ ≤ (Real.exp 2)⁻¹ :=
              (inv_le_inv₀ (by norm_num) (Real.exp_pos 2)).mpr hexp2
            linarith
          have h8T : 8 / T ≤ 1 / 16 := by rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith
          nlinarith [sq_nonneg z]
        · push Not at hz2
          have hs1 : 0 < s - 1 := by
            by_contra hle; push Not at hle; nlinarith [show z = T * (s - 1) from rfl]
          have hs_lt : s - 1 < 1 / 32 := by
            rw [abs_of_pos hs1] at hsupp; exact hsupp
          have hneg : 1 - z + (8 / T) * z ^ 2 ≤ 0 := by
            have h1 : (8 / T) * z ^ 2 = 8 * (s - 1) * z := by dsimp [z]; field_simp
            rw [h1]
            nlinarith
          exact le_trans hneg (Real.exp_nonneg _)
    by_cases hnn : 0 ≤ T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2
    · calc chiCut s * (T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2)
          ≤ 1 * (T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2) :=
            mul_le_mul_of_nonneg_right (chiCut_le_one s) hnn
        _ = T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2 := one_mul _
        _ ≤ Real.exp (T * (1 - s)) / T := hpoly
    · push Not at hnn
      have hle0 : chiCut s * (T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (chiCut_nonneg s) hnn.le
      exact le_trans hle0 (by positivity)

/-- Upper bound `hAux T s ≤ g_T(s) = exp (T (1 - s)) / T` for all `T ≥ T₀` and `s ≥ 0`. -/
theorem hAux_le_gT (T : ℝ) (hT : T₀ ≤ T) (s : ℝ) (hs : 0 ≤ s) :
    hAux T s ≤ Real.exp (T * (1 - s)) / T := by
  have hT200 : 200 ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  unfold hAux
  by_cases hs_in : s ≤ 1 - deltaBump / 2
  · have hi : chiInf s = 0 := by
      apply chiInf_zero_of_abs_le
      rw [abs_of_nonneg hs]
      linarith [show (0 : ℝ) < deltaBump / 2 by norm_num [deltaBump]]
    have hhInf : hInf T s = 0 := by unfold hInf; rw [hi, zero_mul]
    have hh0 : h0 T s ≤ 10 := by
      unfold h0
      have hpoly : T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2 ≤ 10 := by
        have hTinv : T⁻¹ ≤ 1 := by rw [inv_le_one₀ hTpos]; linarith
        have hs1 : s ≤ 1 := by linarith [show (0 : ℝ) < deltaBump / 2 by norm_num [deltaBump]]
        nlinarith [sq_nonneg (s - 1)]
      by_cases hnn : 0 ≤ T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2
      · calc chiCut s * (T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2)
            ≤ 1 * (T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2) :=
              mul_le_mul_of_nonneg_right (chiCut_le_one s) hnn
          _ ≤ 10 := by linarith
      · push Not at hnn
        have : chiCut s * (T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (chiCut_nonneg s) hnn.le
        linarith
    have hMpsi : M_aux * psiCut s ≤ M_aux := by
      calc M_aux * psiCut s ≤ M_aux * 1 :=
            mul_le_mul_of_nonneg_left (psiCut_le_one s) M_aux_pos.le
        _ = M_aux := mul_one _
    have hT_big : 8 * (10 + M_aux) / deltaBump ^ 2 ≤ T := le_trans T0_ge_inner hT
    have harg_ge : T * (deltaBump / 2) ≤ T * (1 - s) := by nlinarith
    have harg_nn : 0 ≤ T * (deltaBump / 2) := by
      have : (0 : ℝ) < deltaBump / 2 := by norm_num [deltaBump]
      positivity
    have hexp_ge : (T * (deltaBump / 2)) ^ 2 / 2 ≤ Real.exp (T * (1 - s)) := by
      have h1 : (T * (deltaBump / 2)) ^ 2 / 2 ≤ Real.exp (T * (deltaBump / 2)) := by
        have := Real.sum_le_exp_of_nonneg harg_nn 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        nlinarith
      exact h1.trans (Real.exp_le_exp.mpr harg_ge)
    have hlow : 10 + M_aux ≤ Real.exp (T * (1 - s)) / T := by
      rw [le_div_iff₀ hTpos]
      have hd2 : (0 : ℝ) < deltaBump ^ 2 := by norm_num [deltaBump]
      have h1 : 8 * (10 + M_aux) ≤ T * deltaBump ^ 2 := (div_le_iff₀ hd2).mp hT_big
      have h2 : (10 + M_aux) * T ≤ (T * (deltaBump / 2)) ^ 2 / 2 := by nlinarith
      exact h2.trans hexp_ge
    linarith
  · push Not at hs_in
    have hp : psiCut s = 0 := by
      apply psiCut_zero_of_abs_ge
      rw [abs_of_nonneg hs]; exact hs_in.le
    rw [hp, mul_zero, add_zero]
    by_cases hs32 : s ≤ 3 / 2
    · have hi : chiInf s = 0 := by
        apply chiInf_zero_of_abs_le; rw [abs_of_nonneg hs]; exact hs32
      have hhInf : hInf T s = 0 := by unfold hInf; rw [hi, zero_mul]
      rw [hhInf, add_zero]
      exact h0_le_gT (by linarith) s
    · push Not at hs32
      have hc : chiCut s = 0 := by
        apply chiCut_zero_of_abs_ge
        rw [abs_of_nonneg (by linarith)]; linarith
      have hh0 : h0 T s = 0 := by unfold h0; rw [hc, zero_mul]
      rw [hh0, zero_add]
      unfold hInf
      calc chiInf s * (Real.exp (T * (1 - s)) / T)
          ≤ 1 * (Real.exp (T * (1 - s)) / T) :=
            mul_le_mul_of_nonneg_right (chiInf_le_one s) (by positivity)
        _ = Real.exp (T * (1 - s)) / T := one_mul _

/-! ### Schwartz-space construction of `hAux T (‖ξ‖²)` and uniform seminorm bounds -/

/-- Smooth radial compactly supported Schwartz function from a `ContDiffBump` on `ℝ`. -/
def radialBumpSchwartz (b : ContDiffBump (0 : ℝ)) : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((b (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (Real.sqrt b.rOut))
        (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < b.rOut := by
        by_contra hge; push Not at hge
        exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt_of_sq_le hlt.le))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1))

/-- Compactly supported smooth `ξ ↦ χ(‖ξ‖²)` as a Schwartz function `𝓢(E4, ℂ)`. -/
def phiA_schwartz : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((chiCut (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) 2) (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hge : 1 / 32 ≤ |‖ξ‖ ^ 2 - 1| := by
        have hsq : 4 ≤ ‖ξ‖ ^ 2 := by nlinarith
        rw [abs_of_nonneg (by linarith)]; linarith
      exact hξ (chiCut_zero_of_abs_ge hge))
    (Complex.ofRealCLM.contDiff.comp (chiBump.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1))

/-- Compactly supported smooth `ξ ↦ χ(‖ξ‖²) * (-(‖ξ‖² - 1) + 8 (‖ξ‖² - 1)²)` as `𝓢(E4, ℂ)`. -/
def phiB_schwartz : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((chiCut (‖ξ‖ ^ 2) * (-(‖ξ‖ ^ 2 - 1) + 8 * (‖ξ‖ ^ 2 - 1) ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) 2) (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      simp only [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hge : 1 / 32 ≤ |‖ξ‖ ^ 2 - 1| := by
        have hsq : 4 ≤ ‖ξ‖ ^ 2 := by nlinarith
        rw [abs_of_nonneg (by linarith)]; linarith
      exact hξ (by rw [chiCut_zero_of_abs_ge hge, zero_mul]))
    (by
      have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => ‖ξ‖ ^ 2) := (Function.hasTemperateGrowth_norm_sq E4).1
      have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => chiCut (‖ξ‖ ^ 2)) := chiBump.contDiff.comp hsq
      have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : E4 => -(‖ξ‖ ^ 2 - 1) + 8 * (‖ξ‖ ^ 2 - 1) ^ 2) :=
        ((hsq.sub contDiff_const).neg).add (contDiff_const.mul ((hsq.sub contDiff_const).pow 2))
      exact Complex.ofRealCLM.contDiff.comp (hchi.mul hpoly))

/-- Compactly supported smooth `ξ ↦ ψ(‖ξ‖²)` as a Schwartz function `𝓢(E4, ℂ)`. -/
def phiC_schwartz : 𝓢(E4, ℂ) := radialBumpSchwartz psiBump

/-- Temperate growth of `ξ ↦ χ_∞(‖ξ‖²)`. -/
lemma hasTemperateGrowth_chiInf_norm_sq :
    Function.HasTemperateGrowth (fun ξ : E4 => chiInf (‖ξ‖ ^ 2)) := by
  have hbump_cs : HasCompactSupport (fun ξ : E4 => bumpInf (‖ξ‖ ^ 2)) := by
    rw [HasCompactSupport]
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) 2) (isClosed_tsupport _) ?_
    refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
    simp only [Function.mem_support, ne_eq] at hξ
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hsq : 7 / 4 ≤ |‖ξ‖ ^ 2| := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
    exact hξ (bumpInf.zero_of_le_dist (by simpa [Real.dist_eq, bumpInf] using hsq))
  have hbump_tg : Function.HasTemperateGrowth (fun ξ : E4 => bumpInf (‖ξ‖ ^ 2)) :=
    hbump_cs.hasTemperateGrowth (bumpInf.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1)
  exact (Function.HasTemperateGrowth.const (1 : ℝ)).sub hbump_tg

/-- Outer piece `ξ ↦ χ_∞(‖ξ‖²) * exp (T (1 - ‖ξ‖²)) / T` as a Schwartz function `𝓢(E4, ℂ)`. -/
def hInfSchwartz (T : ℝ) (hT : 0 < T) : 𝓢(E4, ℂ) :=
  ((Real.exp T / T : ℝ) : ℂ) •
    SchwartzMap.smulLeftCLM ℂ (fun ξ : E4 => ((chiInf (‖ξ‖ ^ 2) : ℝ) : ℂ)) (gaussianSchwartz T hT)

lemma hInfSchwartz_apply (T : ℝ) (hT : 0 < T) (ξ : E4) :
    hInfSchwartz T hT ξ = ((hInf T (‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have htg : Function.HasTemperateGrowth (fun x : E4 => ((chiInf (‖x‖ ^ 2) : ℝ) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp hasTemperateGrowth_chiInf_norm_sq
  simp only [hInfSchwartz, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply htg, gaussianSchwartz_apply, hInf]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hexp : Real.exp T * Real.exp (-T * ‖ξ‖ ^ 2) = Real.exp (T * (1 - ‖ξ‖ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp T / T * (chiInf (‖ξ‖ ^ 2) * Real.exp (-T * ‖ξ‖ ^ 2))
      = chiInf (‖ξ‖ ^ 2) * ((Real.exp T * Real.exp (-T * ‖ξ‖ ^ 2)) / T) := by ring
    _ = chiInf (‖ξ‖ ^ 2) * (Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T) := by rw [hexp]

/-- Uniform Schwartz seminorm bound for `hInfSchwartz T` over all `T ≥ 1`. -/
lemma hInfSchwartz_seminorm_uniform (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 1 ≤ T),
      SchwartzMap.seminorm ℝ k n (hInfSchwartz T (lt_of_lt_of_le zero_lt_one hT)) ≤ C := by
  have htg_chi : Function.HasTemperateGrowth (fun ξ : E4 => chiInf (‖ξ‖ ^ 2)) :=
    hasTemperateGrowth_chiInf_norm_sq
  obtain ⟨k_c, C_c, hCc, hchi_b⟩ := htg_chi.norm_iteratedFDeriv_le_uniform n
  have hgauss : ∀ i : ℕ, ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ ξ : E4,
      ‖iteratedFDeriv ℝ i (fun x : E4 => Real.exp (-T * ‖x‖ ^ 2)) ξ‖ ≤
        C * T ^ i * (1 + ‖ξ‖) ^ d * Real.exp (-T * ‖ξ‖ ^ 2) := by
    intro i
    obtain ⟨d, C, hC, hb⟩ := exists_norm_iteratedFDeriv_gaussian_bound i
    refine ⟨d, C, hC, fun T hT ξ => ?_⟩
    have hmax : max 1 T = T := max_eq_right hT
    simpa [hmax] using hb T (by linarith) ξ
  choose dg Cg hCg hgb using hgauss
  let dMax : ℕ := (Finset.range (n + 1)).sup dg
  let CgMax : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C_c * Cg (n - i)
  have hCgMax : 0 ≤ CgMax := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCc) (hCg (n - i))
  obtain ⟨B_T, hBT, hBT_b⟩ := exists_bound_pow_mul_exp_linear (c := 1 / 8) (by norm_num) n
  obtain ⟨B_x, hBx, hBx_b⟩ := exists_bound_one_add_norm_pow_mul_exp (c := 1 / 4) (by norm_num)
    (k + k_c + dMax)
  refine ⟨CgMax * B_T * B_x, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun ξ => ?_
  have hreal_fn : (hInfSchwartz T hTpos : E4 → ℂ) =
      Complex.ofRealLI ∘ fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) := by
    ext x
    rw [hInfSchwartz_apply T hTpos x]
    simp only [Function.comp_apply, Complex.ofRealLI_apply, hInf]
    congr 1
    have hexp : Real.exp T * Real.exp (-T * ‖x‖ ^ 2) = Real.exp (T * (1 - ‖x‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc chiInf (‖x‖ ^ 2) * (Real.exp (T * (1 - ‖x‖ ^ 2)) / T)
        = chiInf (‖x‖ ^ 2) * ((Real.exp T * Real.exp (-T * ‖x‖ ^ 2)) / T) := by rw [hexp]
      _ = Real.exp T / T * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) := by ring
  have hnorm_ofReal : ‖iteratedFDeriv ℝ n (hInfSchwartz T hTpos : E4 → ℂ) ξ‖ =
      ‖iteratedFDeriv ℝ n (fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2))) ξ‖ := by
    rw [hreal_fn]
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2))) :=
      contDiff_const.mul (htg_chi.1.mul (gaussianSchwartzReal T hTpos).smooth')
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsm.contDiffAt (mod_cast le_top)
  rw [hnorm_ofReal]
  by_cases hsmall : ‖ξ‖ ^ 2 < 3 / 2
  · have hev : Filter.EventuallyEq (𝓝 ξ)
        (fun x : E4 => (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)))
        (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {x : E4 | ‖x‖ ^ 2 < 3 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      refine Filter.eventually_of_mem (hopen.mem_nhds hsmall) fun x hx => ?_
      have h0 : chiInf (‖x‖ ^ 2) = 0 := by
        apply chiInf_zero_of_abs_le
        rw [abs_of_nonneg (sq_nonneg _)]; exact le_of_lt hx
      simp [h0]
    have hzero : iteratedFDeriv ℝ n (fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2))) ξ = 0 := by
      have h1 := (Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds
      rw [h1]; simp
    rw [hzero, norm_zero, mul_zero]
    positivity
  · push Not at hsmall
    have hconst_pull : ‖iteratedFDeriv ℝ n (fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2))) ξ‖ =
        (Real.exp T / T) * ‖iteratedFDeriv ℝ n (fun x : E4 =>
          chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ‖ := by
      have hsm : ContDiffAt ℝ n (fun x : E4 => chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ :=
        ((htg_chi.1.mul (gaussianSchwartzReal T hTpos).smooth').of_le (mod_cast le_top)).contDiffAt
      change ‖iteratedFDeriv ℝ n ((Real.exp T / T) • fun x : E4 =>
          chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ‖ = _
      rw [iteratedFDeriv_const_smul_apply hsm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [hconst_pull]
    have hleib := norm_iteratedFDeriv_mul_le (n := n)
      (htg_chi.1.of_le (mod_cast le_top))
      ((gaussianSchwartzReal T hTpos).smooth'.of_le (mod_cast le_top)) ξ le_rfl
    have hsum_le : ‖iteratedFDeriv ℝ n (fun x : E4 =>
        chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ‖ ≤
        CgMax * T ^ n * (1 + ‖ξ‖) ^ (k_c + dMax) * Real.exp (-T * ‖ξ‖ ^ 2) := by
      refine hleib.trans ?_
      calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x : E4 => chiInf (‖x‖ ^ 2)) ξ‖ *
            ‖iteratedFDeriv ℝ (n - i) (fun x : E4 => Real.exp (-T * ‖x‖ ^ 2)) ξ‖
          ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (C_c * (1 + ‖ξ‖) ^ k_c) *
            (Cg (n - i) * T ^ (n - i) * (1 + ‖ξ‖) ^ dg (n - i) * Real.exp (-T * ‖ξ‖ ^ 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            gcongr
            · exact hchi_b i hin ξ
            · exact hgb (n - i) T hT ξ
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C_c * Cg (n - i) *
            (T ^ n * (1 + ‖ξ‖) ^ (k_c + dMax) * Real.exp (-T * ‖ξ‖ ^ 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hTpow : T ^ (n - i) ≤ T ^ n := pow_le_pow_right₀ hT (Nat.sub_le n i)
            have hd_le : dg (n - i) ≤ dMax :=
              Finset.le_sup (f := dg) (Finset.mem_range.mpr (by omega))
            have hxpow : (1 + ‖ξ‖) ^ dg (n - i) ≤ (1 + ‖ξ‖) ^ dMax :=
              pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hd_le
            have hstep : (n.choose i : ℝ) * (C_c * (1 + ‖ξ‖) ^ k_c) *
                (Cg (n - i) * T ^ (n - i) * (1 + ‖ξ‖) ^ dg (n - i) * Real.exp (-T * ‖ξ‖ ^ 2)) =
                (n.choose i : ℝ) * C_c * Cg (n - i) *
                (T ^ (n - i) * ((1 + ‖ξ‖) ^ k_c * (1 + ‖ξ‖) ^ dg (n - i)) * Real.exp (-T * ‖ξ‖ ^ 2)) := by ring
            rw [hstep, pow_add]
            have hnn_c : 0 ≤ (n.choose i : ℝ) * C_c * Cg (n - i) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCc) (hCg (n - i))
            gcongr
        _ = CgMax * T ^ n * (1 + ‖ξ‖) ^ (k_c + dMax) * Real.exp (-T * ‖ξ‖ ^ 2) := by
            rw [← Finset.sum_mul]; dsimp [CgMax]; ring
    have hexp_split : Real.exp T * Real.exp (-T * ‖ξ‖ ^ 2) ≤
        Real.exp (-(1 / 8 : ℝ) * T) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hTinv : (1 : ℝ) / T ≤ 1 := by rw [div_le_one hTpos]; exact hT
    have hnorm_k : ‖ξ‖ ^ k ≤ (1 + ‖ξ‖) ^ k := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) k
    calc ‖ξ‖ ^ k * ((Real.exp T / T) * ‖iteratedFDeriv ℝ n (fun x : E4 =>
          chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ‖)
        ≤ (1 + ‖ξ‖) ^ k * ((Real.exp T / T) *
            (CgMax * T ^ n * (1 + ‖ξ‖) ^ (k_c + dMax) * Real.exp (-T * ‖ξ‖ ^ 2))) := by
          gcongr
      _ = CgMax * (1 / T) * (T ^ n * (Real.exp T * Real.exp (-T * ‖ξ‖ ^ 2))) *
            (1 + ‖ξ‖) ^ (k + k_c + dMax) := by
          rw [pow_add, pow_add]; ring
      _ ≤ CgMax * 1 * (T ^ n * (Real.exp (-(1 / 8 : ℝ) * T) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2))) *
            (1 + ‖ξ‖) ^ (k + k_c + dMax) := by
          gcongr
      _ = CgMax * (T ^ n * Real.exp (-(1 / 8 : ℝ) * T)) *
            ((1 + ‖ξ‖) ^ (k + k_c + dMax) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2)) := by ring
      _ ≤ CgMax * B_T * B_x := by
          gcongr
          · exact hBT_b T hTpos.le
          · exact hBx_b ξ

/-- Full auxiliary Fourier profile `ξ ↦ hAux T (‖ξ‖²)` as a Schwartz function `𝓢(E4, ℂ)`. -/
def hAuxSchwartz (T : ℝ) (hT : 0 < T) : 𝓢(E4, ℂ) :=
  ((T⁻¹ : ℝ) : ℂ) • phiA_schwartz + phiB_schwartz + hInfSchwartz T hT + ((M_aux : ℝ) : ℂ) • phiC_schwartz

lemma hAuxSchwartz_apply (T : ℝ) (hT : 0 < T) (ξ : E4) :
    hAuxSchwartz T hT ξ = ((hAux T (‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  simp only [hAuxSchwartz, add_apply, smul_apply, smul_eq_mul,
    hInfSchwartz_apply]
  change ((T⁻¹ : ℝ) : ℂ) * ((chiCut (‖ξ‖ ^ 2) : ℝ) : ℂ) +
      ((chiCut (‖ξ‖ ^ 2) * (-(‖ξ‖ ^ 2 - 1) + 8 * (‖ξ‖ ^ 2 - 1) ^ 2) : ℝ) : ℂ) +
      ((hInf T (‖ξ‖ ^ 2) : ℝ) : ℂ) +
      ((M_aux : ℝ) : ℂ) * ((psiCut (‖ξ‖ ^ 2) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  congr 1
  unfold hAux h0
  ring

/-- Uniform Schwartz seminorm bound for `hAuxSchwartz T` over all `T ≥ 1`. -/
lemma hAuxSchwartz_seminorm_uniform (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 1 ≤ T),
      SchwartzMap.seminorm ℝ k n (hAuxSchwartz T (lt_of_lt_of_le zero_lt_one hT)) ≤ C := by
  obtain ⟨C_inf, hCinf, hinf⟩ := hInfSchwartz_seminorm_uniform k n
  let CA := SchwartzMap.seminorm ℝ k n phiA_schwartz
  let CB := SchwartzMap.seminorm ℝ k n phiB_schwartz
  let CC := SchwartzMap.seminorm ℝ k n phiC_schwartz
  have hCA : 0 ≤ CA := apply_nonneg _ _
  have hCB : 0 ≤ CB := apply_nonneg _ _
  have hCC : 0 ≤ CC := apply_nonneg _ _
  have hMnn : 0 ≤ M_aux := M_aux_pos.le
  refine ⟨CA + CB + C_inf + M_aux * CC, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  unfold hAuxSchwartz
  have h1 := map_add_le_add (SchwartzMap.seminorm ℝ k n)
    (((T⁻¹ : ℝ) : ℂ) • phiA_schwartz + phiB_schwartz + hInfSchwartz T hTpos)
    (((M_aux : ℝ) : ℂ) • phiC_schwartz)
  have h2 := map_add_le_add (SchwartzMap.seminorm ℝ k n)
    (((T⁻¹ : ℝ) : ℂ) • phiA_schwartz + phiB_schwartz)
    (hInfSchwartz T hTpos)
  have h3 := map_add_le_add (SchwartzMap.seminorm ℝ k n)
    (((T⁻¹ : ℝ) : ℂ) • phiA_schwartz) phiB_schwartz
  have hsA : SchwartzMap.seminorm ℝ k n (((T⁻¹ : ℝ) : ℂ) • phiA_schwartz) ≤ CA := by
    have : ((T⁻¹ : ℝ) : ℂ) • phiA_schwartz = (T⁻¹ : ℝ) • phiA_schwartz := rfl
    rw [this, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hTpos)]
    have hinv1 : T⁻¹ ≤ 1 := by rw [inv_le_one₀ hTpos]; exact hT
    exact mul_le_of_le_one_left hCA hinv1
  have hsC : SchwartzMap.seminorm ℝ k n (((M_aux : ℝ) : ℂ) • phiC_schwartz) = M_aux * CC := by
    have : ((M_aux : ℝ) : ℂ) • phiC_schwartz = M_aux • phiC_schwartz := rfl
    rw [this, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos M_aux_pos]
  have hinfT := hinf T hT
  linarith

/-- Inverse Fourier transform of `hAuxSchwartz T` as a Schwartz function `𝓢(E4, ℂ)`. -/
def fStarSchwartz (T : ℝ) (hT : 0 < T) : 𝓢(E4, ℂ) :=
  𝓕⁻ (hAuxSchwartz T hT)

lemma fStarSchwartz_apply (T : ℝ) (hT : 0 < T) (x : E4) :
    fStarSchwartz T hT x = ((fStar T x : ℝ) : ℂ) := by
  unfold fStarSchwartz fStar
  rw [fourierInv_even_real_eq_cos (hAuxSchwartz T hT)
    (fun ξ => by rw [hAuxSchwartz_apply]; simp)
    (fun ξ => by rw [hAuxSchwartz_apply, hAuxSchwartz_apply, norm_neg])]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [hAuxSchwartz_apply]; simp

/-- Real-valued Schwartz version of `fStar T`. -/
def fStarSchwartzReal (T : ℝ) (hT : 0 < T) : 𝓢(E4, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (fStarSchwartz T hT)

lemma fStarSchwartzReal_apply (T : ℝ) (hT : 0 < T) (x : E4) :
    fStarSchwartzReal T hT x = fStar T x := by
  simp [fStarSchwartzReal, fStarSchwartz_apply]

/-- Uniform Schwartz seminorm bound for `fStarSchwartzReal T` over all `T ≥ 1`. -/
lemma fStarSchwartzReal_seminorm_uniform (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 1 ≤ T),
      SchwartzMap.seminorm ℝ k n (fStarSchwartzReal T (lt_of_lt_of_le zero_lt_one hT)) ≤ C := by
  let L : 𝓢(E4, ℂ) →L[ℝ] 𝓢(E4, ℝ) :=
    (SchwartzMap.postcompCLM Complex.reCLM).comp
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
        (LinearIsometryEquiv.neg ℝ (E := E4))).comp
        (SchwartzMap.fourierTransformCLM ℝ))
  have hL_eq : ∀ (T : ℝ) (hT : 0 < T), L (hAuxSchwartz T hT) = fStarSchwartzReal T hT := by
    intro T hT
    ext x
    simp [L, fStarSchwartzReal, fStarSchwartz, SchwartzMap.fourierInv_apply_eq]
  have hcont : Continuous ((SchwartzMap.seminorm ℝ k n).comp L.toLinearMap) :=
    (SchwartzMap.continuous_seminorm (𝕜 := ℝ) (E := E4) (F := ℝ) k n).comp L.continuous
  obtain ⟨s, C_op, _, hCop⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ E4 ℂ)
    ((SchwartzMap.seminorm ℝ k n).comp L.toLinearMap) hcont
  have hbound_s : ∀ p : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 1 ≤ T),
      SchwartzMap.seminorm ℝ p.1 p.2 (hAuxSchwartz T (lt_of_lt_of_le zero_lt_one hT)) ≤ C :=
    fun p => hAuxSchwartz_seminorm_uniform p.1 p.2
  choose Cp hCp_nn hCp using hbound_s
  let B : ℝ := ∑ p ∈ s, Cp p
  have hB : 0 ≤ B := Finset.sum_nonneg fun p _ => hCp_nn p
  refine ⟨(C_op : ℝ) * B, by positivity, fun T hT => ?_⟩
  rw [← hL_eq T (lt_of_lt_of_le zero_lt_one hT)]
  have h1 : SchwartzMap.seminorm ℝ k n (L (hAuxSchwartz T (lt_of_lt_of_le zero_lt_one hT))) ≤
      (C_op : ℝ) * (s.sup (schwartzSeminormFamily ℝ E4 ℂ))
        (hAuxSchwartz T (lt_of_lt_of_le zero_lt_one hT)) := hCop _
  have hsup : (s.sup (schwartzSeminormFamily ℝ E4 ℂ))
      (hAuxSchwartz T (lt_of_lt_of_le zero_lt_one hT)) ≤ B := by
    refine Seminorm.finset_sup_apply_le hB fun p hp => ?_
    exact (hCp p T hT).trans (Finset.single_le_sum (fun q _ => hCp_nn q) hp)
  exact le_trans h1 (mul_le_mul_of_nonneg_left hsup C_op.coe_nonneg)

/-- Uniform `C^3` (in fact `C^∞`) decay bound `(1 + ‖x‖)^(-12)` for `fStar T` and its first three
derivatives, with an absolute constant `C₀ > 0` independent of `T ≥ T₀`. -/
theorem fStar_C3_decay :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ContDiff ℝ 3 (fStar T) ∧
      ∀ x : E4,
        |fStar T x| ≤ C₀ * (1 + ‖x‖) ^ (-12 : ℝ) ∧
        ‖fderiv ℝ (fStar T) x‖ ≤ C₀ * (1 + ‖x‖) ^ (-12 : ℝ) ∧
        ‖iteratedFDeriv ℝ 2 (fStar T) x‖ ≤ C₀ * (1 + ‖x‖) ^ (-12 : ℝ) ∧
        ‖iteratedFDeriv ℝ 3 (fStar T) x‖ ≤ C₀ * (1 + ‖x‖) ^ (-12 : ℝ) := by
  have hunif : ∀ m : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 1 ≤ T),
      SchwartzMap.seminorm ℝ m.1 m.2 (fStarSchwartzReal T (lt_of_lt_of_le zero_lt_one hT)) ≤ C :=
    fun m => fStarSchwartzReal_seminorm_uniform m.1 m.2
  choose Cm hCm_nn hCm using hunif
  let B : ℝ := ∑ m ∈ Finset.Iic (12, 3), Cm m
  have hB : 0 ≤ B := Finset.sum_nonneg fun m _ => hCm_nn m
  let C₀ : ℝ := 2 ^ 12 * B + 1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀, hC₀, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (by norm_num) (le_trans T0_ge_200 hT)
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hfn : fStar T = (fStarSchwartzReal T hTpos : E4 → ℝ) := by
    ext x; exact (fStarSchwartzReal_apply T hTpos x).symm
  refine ⟨?_, fun x => ?_⟩
  · rw [hfn]; exact (fStarSchwartzReal T hTpos).smooth 3
  · have hbound_n : ∀ n : ℕ, n ≤ 3 →
        ‖iteratedFDeriv ℝ n (fStar T) x‖ ≤ C₀ * (1 + ‖x‖) ^ (-12 : ℝ) := by
      intro n hn
      rw [hfn]
      have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (12, 3))
        (k := 12) (n := n) le_rfl hn (fStarSchwartzReal T hTpos) x
      have hsup : ((Finset.Iic (12, 3)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2))
          (fStarSchwartzReal T hTpos) ≤ B := by
        refine Seminorm.finset_sup_apply_le hB fun m hm => ?_
        exact (hCm m T hT1).trans (Finset.single_le_sum (fun q _ => hCm_nn q) hm)
      have hpos : 0 < (1 + ‖x‖) ^ 12 := by positivity
      have hinv : (1 + ‖x‖) ^ (-12 : ℝ) = ((1 + ‖x‖) ^ 12)⁻¹ := by
        rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
      rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖iteratedFDeriv ℝ n (fStarSchwartzReal T hTpos) x‖ * (1 + ‖x‖) ^ 12
          = (1 + ‖x‖) ^ 12 * ‖iteratedFDeriv ℝ n (fStarSchwartzReal T hTpos) x‖ := mul_comm _ _
        _ ≤ 2 ^ 12 * ((Finset.Iic (12, 3)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2))
              (fStarSchwartzReal T hTpos) := h1
        _ ≤ 2 ^ 12 * B := mul_le_mul_of_nonneg_left hsup (by positivity)
        _ ≤ C₀ := by dsimp [C₀]; linarith
    refine ⟨?_, ?_, hbound_n 2 (by omega), hbound_n 3 le_rfl⟩
    · have h0 := hbound_n 0 (by omega)
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    · have h1 := hbound_n 1 (by omega)
      simpa [norm_iteratedFDeriv_one] using h1

end Q1Kernel

/-! ## Section 3 (Q.2): Period-independent lower bound for the displacement operator `(S)` -/

section Q2Displacement

open scoped LineDeriv

/-- Elementary 1D MVT bound `|f t| ≤ C * t` for `t ≥ 0` when `f 0 = 0` and `|f'| ≤ C` on `[0, t]`. -/
private lemma abs_le_of_hasDerivAt_bound_q {f f' : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t)
    (hf0 : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Icc (0 : ℝ) t, |f' x| ≤ C) :
    |f t| ≤ C * t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hf0]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht_pos
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
    have hft : f t = f' c * t := by
      have : f' c = (f t - f 0) / (t - 0) := hslope
      rw [hf0, sub_zero, sub_zero] at this
      exact ((eq_div_iff ht_pos.ne').mp this).symm
    rw [hft, abs_mul, abs_of_pos ht_pos]
    exact mul_le_mul_of_nonneg_right (hbound c ⟨hc.1.le, hc.2.le⟩) ht_pos.le

/-- Elementary 1D second-order Taylor remainder bound on `[0, 1]`:
`|f 1 - f 0 - f' 0| ≤ C` whenever `|f'' s| ≤ C` on `[0, 1]`. -/
private lemma abs_sub_linear_le_of_second_deriv {f f' f'' : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf'' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f'' s| ≤ C) :
    |f 1 - f 0 - f' 0| ≤ C := by
  have hg' : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f' s - f' 0| ≤ C := by
    intro s hs
    have h1 := abs_le_of_hasDerivAt_bound_q (f := fun t => f' t - f' 0) (f' := f'') (C := C)
      hs.1 (by simp)
      (fun x hx => by simpa using (hf'' x ⟨hx.1, hx.2.trans hs.2⟩).sub_const (f' 0))
      (fun x hx => hb x ⟨hx.1, hx.2.trans hs.2⟩)
    exact h1.trans (by nlinarith [hs.2])
  have h2 := abs_le_of_hasDerivAt_bound_q (f := fun t => f t - f 0 - f' 0 * t)
    (f' := fun t => f' t - f' 0) (C := C) zero_le_one (by simp)
    (fun x hx => by
      have ha : HasDerivAt (fun t => f t - f 0) (f' x) x := (hf' x hx).sub_const (f 0)
      have hb' : HasDerivAt (fun t => f' 0 * t) (f' 0) x := by
        simpa using (hasDerivAt_id x).const_mul (f' 0)
      exact ha.sub hb')
    hg'
  simpa using h2

/-- Shifted second-moment quadratic form on `Δ = (1/√2) D₄`:
`SQuad h w u = ∑_{v ∈ D₄} ⟨u, (1/√2) v + w⟩² h(‖(1/√2) v + w‖²)`. -/
def SQuad (h : ℝ → ℝ) (w u : E4) : ℝ :=
  ∑' v : D4, ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
    h (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2)

/-- Signed coordinate permutation on `E4`. -/
private def signedPermMapQ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) (v : E4) : E4 :=
  WithLp.toLp 2 (fun i => s i * v (σ i))

private lemma signedPermMapQ_add (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) (x y : E4) :
    signedPermMapQ σ s (x + y) = signedPermMapQ σ s x + signedPermMapQ σ s y := by
  ext i; simp [signedPermMapQ, mul_add]

private lemma signedPermMapQ_smul (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) (c : ℝ) (x : E4) :
    signedPermMapQ σ s (c • x) = c • signedPermMapQ σ s x := by
  ext i; simp [signedPermMapQ]; ring

private lemma signedPermMapQ_inner (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (x y : E4) :
    ⟪signedPermMapQ σ s x, signedPermMapQ σ s y⟫_ℝ = ⟪x, y⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, signedPermMapQ]
  have hs2 : ∀ i, s i * s i = 1 := fun i => by rcases hs i with h | h <;> simp [h]
  have h1 : ∑ i : Fin 4, s i * y (σ i) * (s i * x (σ i)) = ∑ i : Fin 4, y (σ i) * x (σ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc s i * y (σ i) * (s i * x (σ i)) = (s i * s i) * (y (σ i) * x (σ i)) := by ring
      _ = y (σ i) * x (σ i) := by rw [hs2 i, one_mul]
  rw [h1]
  exact Equiv.sum_comp σ (fun j => y j * x j)

private lemma signedPermMapQ_norm_sq (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (x : E4) :
    ‖signedPermMapQ σ s x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, signedPermMapQ_inner σ s hs]

private lemma signedPermMapQ_norm (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (x : E4) :
    ‖signedPermMapQ σ s x‖ = ‖x‖ := by
  have hsq := signedPermMapQ_norm_sq σ s hs x
  nlinarith [norm_nonneg (signedPermMapQ σ s x), norm_nonneg x]

private def signedPermD4Equiv (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : D4 ≃ D4 where
  toFun v := ⟨signedPermMapQ σ s (v : E4), signedPerm_mem_D4 σ s hs (v : E4) v.2⟩
  invFun v := ⟨signedPermMapQ σ.symm (fun i => s (σ.symm i)) (v : E4),
    signedPerm_mem_D4 σ.symm (fun i => s (σ.symm i)) (fun i => hs (σ.symm i)) (v : E4) v.2⟩
  left_inv v := by
    apply Subtype.ext; ext i
    simp only [signedPermMapQ, WithLp.ofLp_toLp, Equiv.apply_symm_apply]
    rcases hs (σ.symm i) with h | h <;> simp [h]
  right_inv v := by
    apply Subtype.ext; ext i
    simp only [signedPermMapQ, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
    rcases hs i with h | h <;> simp [h]

private lemma SQuad_periodic (h : ℝ → ℝ) (w u : E4) (v₀ : D4) :
    SQuad h (w + (1 / Real.sqrt 2 : ℝ) • (v₀ : E4)) u = SQuad h w u := by
  unfold SQuad
  let e : D4 ≃ D4 :=
    { toFun := fun v => ⟨(v : E4) - (v₀ : E4), d4_sub_mem v.2 v₀.2⟩
      invFun := fun v => ⟨(v : E4) + (v₀ : E4), d4_add_mem v.2 v₀.2⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun v => Subtype.ext (add_sub_cancel_right _ _) }
  rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  have hvec : (1 / Real.sqrt 2 : ℝ) • ((e v : E4)) + (w + (1 / Real.sqrt 2 : ℝ) • (v₀ : E4)) =
      (1 / Real.sqrt 2 : ℝ) • (v : E4) + w := by
    change (1 / Real.sqrt 2 : ℝ) • ((v : E4) - (v₀ : E4)) + (w + (1 / Real.sqrt 2 : ℝ) • (v₀ : E4)) = _
    rw [smul_sub]; abel
  rw [hvec]

private lemma SQuad_signedPerm (h : ℝ → ℝ) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (w u : E4) :
    SQuad h (signedPermMapQ σ s w) (signedPermMapQ σ s u) = SQuad h w u := by
  unfold SQuad
  rw [← (signedPermD4Equiv σ s hs).tsum_eq]
  refine tsum_congr fun v => ?_
  have hvec : (1 / Real.sqrt 2 : ℝ) • ((signedPermD4Equiv σ s hs v : E4)) + signedPermMapQ σ s w =
      signedPermMapQ σ s ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w) := by
    change (1 / Real.sqrt 2 : ℝ) • signedPermMapQ σ s (v : E4) + signedPermMapQ σ s w = _
    rw [signedPermMapQ_add, signedPermMapQ_smul]
  rw [hvec, signedPermMapQ_inner σ s hs, signedPermMapQ_norm_sq σ s hs]

/-- Every `y ∈ E4` has a nearest point `z₀ ∈ D₄` with `‖y - z₀‖ ≤ 1`, and after a signed
permutation the residual `y'` satisfies `y' 0 ≥ y' 1 ≥ y' 2 ≥ y' 3 ≥ 0` and `y' 0 + y' 1 ≤ 1`. -/
private lemma exists_d4_nearest_cell (y : E4) :
    ∃ (z₀ : D4) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ),
      (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ z : D4, ‖y - (z₀ : E4)‖ ≤ ‖y - (z : E4)‖) ∧
      ‖y - (z₀ : E4)‖ ^ 2 ≤ 1 ∧
      let y' := signedPermMapQ σ s (y - (z₀ : E4))
      y' 0 ≥ y' 1 ∧ y' 1 ≥ y' 2 ∧ y' 2 ≥ y' 3 ∧ y' 3 ≥ 0 ∧ y' 0 + y' 1 ≤ 1 := by
  -- Step 1: Exhibit some `z_init ∈ D4` with `‖y - z_init‖² ≤ 1`
  have hex_init : ∃ z : D4, ‖y - (z : E4)‖ ^ 2 ≤ 1 := by
    let n : Fin 4 → ℤ := fun i => Int.floor (y i + 1 / 2)
    have hdiff_le : ∀ i : Fin 4, |y i - (n i : ℝ)| ≤ 1 / 2 := fun i => by
      have h1 : (n i : ℝ) ≤ y i + 1 / 2 := Int.floor_le (y i + 1 / 2)
      have h2 : y i + 1 / 2 < (n i : ℝ) + 1 := Int.lt_floor_add_one (y i + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    by_cases hev : Even (∑ i : Fin 4, n i)
    · refine ⟨⟨intVec n, ⟨n, fun _ => rfl, hev⟩⟩, ?_⟩
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 4, ‖(y - intVec n) i‖ ^ 2 ≤ 1 / 4 := fun i => by
        have hi := hdiff_le i
        simp only [PiLp.sub_apply, intVec, Real.norm_eq_abs, sq_abs]
        nlinarith [abs_nonneg (y i - (n i : ℝ)), sq_abs (y i - (n i : ℝ))]
      calc ∑ i : Fin 4, ‖(y - intVec n) i‖ ^ 2
          ≤ ∑ _i : Fin 4, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
        _ = 1 := by norm_num
    · obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin 4 => |y i - (n i : ℝ)|) ⟨0, Finset.mem_univ 0⟩
      let n' : Fin 4 → ℤ := fun i =>
        if i = i₀ then (if (n i₀ : ℝ) ≤ y i₀ then n i₀ + 1 else n i₀ - 1) else n i
      have hsum_n' : ∑ i : Fin 4, n' i =
          (∑ i : Fin 4, n i) + (if (n i₀ : ℝ) ≤ y i₀ then 1 else -1) := by
        have h1 : ∑ i : Fin 4, n' i - ∑ i : Fin 4, n i = ∑ i : Fin 4, (n' i - n i) :=
          (Finset.sum_sub_distrib _ _).symm
        have h2 : ∑ i : Fin 4, (n' i - n i) = if (n i₀ : ℝ) ≤ y i₀ then 1 else -1 := by
          rw [Finset.sum_eq_single i₀]
          · dsimp [n']; simp only [ite_true]; split_ifs <;> omega
          · intro j _ hj; dsimp [n']; simp [hj]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        omega
      have hev' : Even (∑ i : Fin 4, n' i) := by
        rw [hsum_n']
        rcases Int.even_or_odd (∑ i : Fin 4, n i) with h | ⟨k, hk⟩
        · exact absurd h hev
        · rw [hk]; split_ifs
          · exact ⟨k + 1, by omega⟩
          · exact ⟨k, by omega⟩
      refine ⟨⟨intVec n', ⟨n', fun _ => rfl, hev'⟩⟩, ?_⟩
      let a : ℝ := |y i₀ - (n i₀ : ℝ)|
      have ha0 : 0 ≤ a := abs_nonneg _
      have ha1 : a ≤ 1 / 2 := hdiff_le i₀
      have hi₀_sq : (y i₀ - (n' i₀ : ℝ)) ^ 2 = (1 - a) ^ 2 := by
        dsimp [n', a]
        simp only [ite_true]
        split_ifs with hle
        · rw [Int.cast_add, Int.cast_one, abs_of_nonneg (by linarith)]; ring
        · push Not at hle
          rw [Int.cast_sub, Int.cast_one, abs_of_neg (by linarith)]; ring
      rw [EuclideanSpace.norm_sq_eq]
      have hsplit : ∑ i : Fin 4, ‖(y - intVec n') i‖ ^ 2 =
          (y i₀ - (n' i₀ : ℝ)) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (y i - (n i : ℝ)) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [intVec, Real.norm_eq_abs, sq_abs]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp [intVec, n', hne, Real.norm_eq_abs, sq_abs]
      rw [hsplit, hi₀_sq]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (y i - (n i : ℝ)) ^ 2 ≤ 3 * a ^ 2 := by
        calc ∑ i ∈ Finset.univ.erase i₀, (y i - (n i : ℝ)) ^ 2
            ≤ ∑ _i ∈ Finset.univ.erase i₀, a ^ 2 := Finset.sum_le_sum fun i _ => by
              have hi := hi₀_max i (Finset.mem_univ i)
              rw [← sq_abs (y i - (n i : ℝ))]
              exact pow_le_pow_left₀ (abs_nonneg _) hi 2
          _ = ((Finset.univ.erase i₀).card : ℝ) * a ^ 2 := by simp
          _ = 3 * a ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
              norm_num
      nlinarith
  -- Step 2: Find the global minimizer `z₀ ∈ D4` by minimizing over the finite box around `y`
  rcases hex_init with ⟨z_init, hz_init⟩
  let Bbox : Finset (Fin 4 → ℤ) :=
    (Fintype.piFinset fun i : Fin 4 => Finset.Icc (Int.floor (y i) - 2) (Int.ceil (y i) + 2)).filter
      fun z => (∑ i : Fin 4, z i) % 2 = 0
  have hz_init_mem : z_init.2.choose ∈ Bbox := by
    simp only [Bbox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    have hcoord := z_init.2.choose_spec.1
    have hev := z_init.2.choose_spec.2
    refine ⟨fun i => ?_, Int.even_iff.mp hev⟩
    have hi_le : |y i - (z_init.2.choose i : ℝ)| ≤ 1 := by
      have h1 : |y i - (z_init : E4) i| ≤ ‖y - (z_init : E4)‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - (z_init : E4)) i
      rw [hcoord i] at h1
      nlinarith [norm_nonneg (y - (z_init : E4))]
    rw [abs_le] at hi_le
    have hfl : (Int.floor (y i) : ℝ) ≤ y i := Int.floor_le (y i)
    have hcl : y i ≤ (Int.ceil (y i) : ℝ) := Int.le_ceil (y i)
    constructor
    · have : ((Int.floor (y i) - 2 : ℤ) : ℝ) ≤ (z_init.2.choose i : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (z_init.2.choose i : ℝ) ≤ ((Int.ceil (y i) + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  obtain ⟨zmin, hzmin_mem, hzmin_le⟩ :=
    Finset.exists_min_image Bbox (fun z => ‖y - intVec z‖ ^ 2) ⟨z_init.2.choose, hz_init_mem⟩
  have hzmin_D4 : intVec zmin ∈ D4 := by
    refine ⟨zmin, fun _ => rfl, ?_⟩
    exact Int.even_iff.mpr (Finset.mem_filter.mp hzmin_mem).2
  let z₀ : D4 := ⟨intVec zmin, hzmin_D4⟩
  have hz₀_le1 : ‖y - (z₀ : E4)‖ ^ 2 ≤ 1 := by
    have h1 := hzmin_le z_init.2.choose hz_init_mem
    have h2 : intVec z_init.2.choose = (z_init : E4) := by
      ext i; simp [intVec, (z_init.2.choose_spec.1 i).symm]
    rw [h2] at h1
    exact h1.trans hz_init
  have hz₀_min : ∀ z : D4, ‖y - (z₀ : E4)‖ ≤ ‖y - (z : E4)‖ := by
    intro z
    have hsq : ‖y - (z₀ : E4)‖ ^ 2 ≤ ‖y - (z : E4)‖ ^ 2 := by
      set zz := z.2.choose
      have hzz : intVec zz = (z : E4) := by
        ext i; change (zz i : ℝ) = (z : E4) i; exact (z.2.choose_spec.1 i).symm
      by_cases hmem : zz ∈ Bbox
      · rw [← hzz]; exact hzmin_le zz hmem
      · have hout : ∃ i : Fin 4, 1 < |y i - (zz i : ℝ)| := by
          by_contra hall; push Not at hall
          apply hmem
          simp only [Bbox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
          refine ⟨fun i => ?_, Int.even_iff.mp z.2.choose_spec.2⟩
          have hi := (abs_le.mp (hall i))
          have hfl : (Int.floor (y i) : ℝ) ≤ y i := Int.floor_le (y i)
          have hcl : y i ≤ (Int.ceil (y i) : ℝ) := Int.le_ceil (y i)
          constructor
          · exact_mod_cast (show ((Int.floor (y i) - 2 : ℤ) : ℝ) ≤ (zz i : ℝ) by push_cast; linarith)
          · exact_mod_cast (show (zz i : ℝ) ≤ ((Int.ceil (y i) + 2 : ℤ) : ℝ) by push_cast; linarith)
        rcases hout with ⟨i, hi⟩
        have hgt1 : 1 < ‖y - (z : E4)‖ ^ 2 := by
          have h1 : |y i - (zz i : ℝ)| ≤ ‖y - (z : E4)‖ := by
            rw [← hzz]; simpa [PiLp.sub_apply, intVec, Real.norm_eq_abs] using
              PiLp.norm_apply_le (y - intVec zz) i
          nlinarith [abs_nonneg (y i - (zz i : ℝ)), norm_nonneg (y - (z : E4))]
        linarith
    nlinarith [norm_nonneg (y - (z₀ : E4)), norm_nonneg (y - (z : E4))]
  -- Step 3: Sort `|(y - z₀) i|` in decreasing order and choose signs
  let d : E4 := y - (z₀ : E4)
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => -|d i|)
  let s : Fin 4 → ℝ := fun i => if 0 ≤ d (σ i) then 1 else -1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i => by dsimp [s]; split_ifs <;> simp
  refine ⟨z₀, σ, s, hs, hz₀_min, hz₀_le1, ?_⟩
  let y' : E4 := signedPermMapQ σ s d
  have hy'_eq : ∀ i : Fin 4, y' i = |d (σ i)| := fun i => by
    dsimp [y', signedPermMapQ, s]
    split_ifs with hnn
    · rw [one_mul, abs_of_nonneg hnn]
    · push Not at hnn; rw [abs_of_neg hnn]; ring
  have hmono : Monotone (fun i : Fin 4 => -|d (σ i)|) := Tuple.monotone_sort (fun i : Fin 4 => -|d i|)
  have h01 : y' 0 ≥ y' 1 := by
    have := hmono (show (0 : Fin 4) ≤ 1 by decide)
    rw [hy'_eq 0, hy'_eq 1]; linarith
  have h12 : y' 1 ≥ y' 2 := by
    have := hmono (show (1 : Fin 4) ≤ 2 by decide)
    rw [hy'_eq 1, hy'_eq 2]; linarith
  have h23 : y' 2 ≥ y' 3 := by
    have := hmono (show (2 : Fin 4) ≤ 3 by decide)
    rw [hy'_eq 2, hy'_eq 3]; linarith
  have h30 : y' 3 ≥ 0 := by rw [hy'_eq 3]; exact abs_nonneg _
  have hsum01 : y' 0 + y' 1 ≤ 1 := by
    let e01 : D4 := ⟨WithLp.toLp 2 ![1, 1, 0, 0],
      ⟨![1, 1, 0, 0], fun i => by fin_cases i <;> simp, ⟨1, by decide⟩⟩⟩
    let u0 : D4 := (signedPermD4Equiv σ s hs).symm e01
    have hu0_eq : signedPermMapQ σ s (u0 : E4) = (e01 : E4) := by
      have h := (signedPermD4Equiv σ s hs).apply_symm_apply e01
      exact congrArg Subtype.val h
    have hmin_u : ‖y'‖ ^ 2 ≤ ‖y' - (e01 : E4)‖ ^ 2 := by
      have h1 : ‖d‖ ≤ ‖d - (u0 : E4)‖ := by
        have h2 := hz₀_min ⟨(z₀ : E4) + (u0 : E4), d4_add_mem z₀.2 u0.2⟩
        have hsub : y - ((z₀ : E4) + (u0 : E4)) = d - (u0 : E4) := by dsimp [d]; abel
        rw [hsub] at h2; exact h2
      have h2 : ‖y'‖ = ‖d‖ := signedPermMapQ_norm σ s hs d
      have h3 : ‖y' - (e01 : E4)‖ = ‖d - (u0 : E4)‖ := by
        have heq : y' - (e01 : E4) = signedPermMapQ σ s (d - (u0 : E4)) := by
          rw [← hu0_eq]
          ext i; simp [y', signedPermMapQ]; ring
        rw [heq, signedPermMapQ_norm σ s hs]
      rw [h2, h3]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hmin_u
    simp only [Fin.sum_univ_four, PiLp.sub_apply, e01, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs] at hmin_u
    linarith
  exact ⟨h01, h12, h23, h30, hsum01⟩

/-- Helper: `SQuad (h0 T) w u - SQuad (h0 T) 0 u ≥ 26 ‖w‖² ‖u‖²` for `‖w‖ ≤ 1/200` and `T > 0`. -/
private lemma SQuad_h0_local_lower {T : ℝ} (hT : 0 < T) {w u : E4} (hw : ‖w‖ ≤ 1 / 200) :
    26 * ‖w‖ ^ 2 * ‖u‖ ^ 2 ≤ SQuad (h0 T) w u - SQuad (h0 T) 0 u := by
  have hsupp_w : ∀ v : D4, (v : E4) ∉ d4Shell 1 →
      ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
        h0 T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) = 0 := by
    intro v hv
    obtain ⟨m, hm⟩ := d4_norm_sq_even (v : E4) v.2
    have hm_ne1 : m ≠ 1 := by
      intro h1; apply hv; rw [mem_d4Shell_iff]; exact ⟨v.2, by simp [hm, h1]⟩
    have hv_norm_sq : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 = (m : ℝ) := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num), hm]; ring
    have hchi0 : chiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) = 0 := by
      apply chiCut_zero_of_abs_ge
      rcases eq_or_ne m 0 with rfl | hm0
      · have hv0 : (1 / Real.sqrt 2 : ℝ) • (v : E4) = 0 := by
          simpa using hv_norm_sq
        rw [hv0, zero_add, abs_of_nonpos (by nlinarith [norm_nonneg w])]
        nlinarith [norm_nonneg w]
      · have hm2 : 2 ≤ m := by omega
        have hm2' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hvn : Real.sqrt 2 ≤ ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ := by
          rw [← Real.sqrt_sq (norm_nonneg _), hv_norm_sq]
          exact Real.sqrt_le_sqrt hm2'
        have htri : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ - ‖w‖ ≤
            ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ := by
          have := norm_sub_le ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w) w
          simp only [add_sub_cancel_right] at this; linarith
        have hsq2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hlb : (1.3 : ℝ) ≤ ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ := by linarith
        have hsq_ge : (1.69 : ℝ) ≤ ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2 := by nlinarith
        rw [abs_of_nonneg (by linarith)]; linarith
    unfold h0; rw [hchi0, zero_mul, mul_zero]
  have hsupp_0 : ∀ v : D4, (v : E4) ∉ d4Shell 1 →
      ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + 0⟫_ℝ ^ 2 *
        h0 T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + 0‖ ^ 2) = 0 := by
    intro v hv
    obtain ⟨m, hm⟩ := d4_norm_sq_even (v : E4) v.2
    have hm_ne1 : m ≠ 1 := by
      intro h1; apply hv; rw [mem_d4Shell_iff]; exact ⟨v.2, by simp [hm, h1]⟩
    have hv_norm_sq : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 = (m : ℝ) := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num), hm]; ring
    have hchi0 : chiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + 0‖ ^ 2) = 0 := by
      rw [add_zero, hv_norm_sq]
      apply chiCut_zero_of_abs_ge
      rcases eq_or_ne m 0 with rfl | hm0
      · norm_num
      · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
        rw [abs_of_nonneg (by linarith)]; linarith
    unfold h0; rw [hchi0, zero_mul, mul_zero]
  -- Reduce both `tsum`s to finite sums over `d4Shell 1`
  let s1 : Finset D4 := (d4Shell 1).attach.map
    ⟨fun r : {x : E4 // x ∈ d4Shell 1} => (⟨r.1, (mem_d4Shell_iff.mp r.2).1⟩ : D4),
     fun a b h => Subtype.ext (congrArg (fun x : D4 => (x : E4)) h)⟩
  have htsum_w : SQuad (h0 T) w u = ∑ r ∈ d4Shell 1,
      ⟪u, (1 / Real.sqrt 2 : ℝ) • r + w⟫_ℝ ^ 2 * h0 T (‖(1 / Real.sqrt 2 : ℝ) • r + w‖ ^ 2) := by
    unfold SQuad
    rw [tsum_eq_sum (s := s1) (fun v hv => hsupp_w v fun hmem => hv (by
      simp only [s1, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨(v : E4), hmem, Subtype.ext rfl⟩))]
    simp only [s1, Finset.sum_map]
    exact Finset.sum_attach (d4Shell 1)
      (fun r => ⟪u, (1 / Real.sqrt 2 : ℝ) • r + w⟫_ℝ ^ 2 * h0 T (‖(1 / Real.sqrt 2 : ℝ) • r + w‖ ^ 2))
  have htsum_0 : SQuad (h0 T) 0 u = ∑ r ∈ d4Shell 1,
      ⟪u, (1 / Real.sqrt 2 : ℝ) • r⟫_ℝ ^ 2 * h0 T (‖(1 / Real.sqrt 2 : ℝ) • r‖ ^ 2) := by
    unfold SQuad
    rw [tsum_eq_sum (s := s1) (fun v hv => hsupp_0 v fun hmem => hv (by
      simp only [s1, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨(v : E4), hmem, Subtype.ext rfl⟩))]
    simp only [s1, Finset.sum_map, add_zero]
    exact Finset.sum_attach (d4Shell 1)
      (fun r => ⟪u, (1 / Real.sqrt 2 : ℝ) • r⟫_ℝ ^ 2 * h0 T (‖(1 / Real.sqrt 2 : ℝ) • r‖ ^ 2))
  rw [htsum_w, htsum_0, ← Finset.sum_sub_distrib]
  -- On `d4Shell 1`, `chiCut = 1` both at `r/√2 + w` and at `r/√2`
  have hchi_w : ∀ r ∈ d4Shell 1,
      h0 T (‖(1 / Real.sqrt 2 : ℝ) • r + w‖ ^ 2) =
        T⁻¹ - (2 * ⟪(1 / Real.sqrt 2 : ℝ) • r, w⟫_ℝ + ‖w‖ ^ 2) +
          8 * (2 * ⟪(1 / Real.sqrt 2 : ℝ) • r, w⟫_ℝ + ‖w‖ ^ 2) ^ 2 := by
    intro r hr
    have hr2 : ‖r‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp hr).2
    have hv1 : ‖(1 / Real.sqrt 2 : ℝ) • r‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num), hr2]; norm_num
    have hvn1 : ‖(1 / Real.sqrt 2 : ℝ) • r‖ = 1 := by
      nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • r)]
    have hexp : ‖(1 / Real.sqrt 2 : ℝ) • r + w‖ ^ 2 - 1 =
        2 * ⟪(1 / Real.sqrt 2 : ℝ) • r, w⟫_ℝ + ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, hv1]; ring
    have habs : |‖(1 / Real.sqrt 2 : ℝ) • r + w‖ ^ 2 - 1| ≤ 1 / 64 := by
      rw [hexp]
      have hcs : |⟪(1 / Real.sqrt 2 : ℝ) • r, w⟫_ℝ| ≤ ‖w‖ := by
        calc |⟪(1 / Real.sqrt 2 : ℝ) • r, w⟫_ℝ|
            ≤ ‖(1 / Real.sqrt 2 : ℝ) • r‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ = ‖w‖ := by rw [hvn1, one_mul]
      calc |2 * ⟪(1 / Real.sqrt 2 : ℝ) • r, w⟫_ℝ + ‖w‖ ^ 2|
          ≤ |2 * ⟪(1 / Real.sqrt 2 : ℝ) • r, w⟫_ℝ| + |‖w‖ ^ 2| := abs_add_le _ _
        _ = 2 * |⟪(1 / Real.sqrt 2 : ℝ) • r, w⟫_ℝ| + ‖w‖ ^ 2 := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg ‖w‖)]
        _ ≤ 2 * ‖w‖ + ‖w‖ ^ 2 := by linarith
        _ ≤ 1 / 64 := by nlinarith [norm_nonneg w]
    unfold h0
    rw [chiCut_one_of_abs_le habs, one_mul, hexp]
  have hchi_0 : ∀ r ∈ d4Shell 1, h0 T (‖(1 / Real.sqrt 2 : ℝ) • r‖ ^ 2) = T⁻¹ := by
    intro r hr
    have hr2 : ‖r‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp hr).2
    have hv1 : ‖(1 / Real.sqrt 2 : ℝ) • r‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num), hr2]; norm_num
    unfold h0
    rw [hv1, chiCut_one_of_abs_le (by norm_num)]
    ring
  -- Shell-1 moment identities in `r`-coordinates (divided by powers of `√2`)
  have hcard1 : ((d4Shell 1).card : ℝ) = 24 := by
    have htr := congrArg Matrix.trace sum_d4Shell1_outerSq
    rw [Matrix.trace_sum] at htr
    have hlhs : ∑ r ∈ d4Shell 1, (outerSq r).trace = ((d4Shell 1).card : ℝ) * 2 := by
      have h1 : ∀ r ∈ d4Shell 1, (outerSq r).trace = 2 := fun r hr => by
        have hr2 : ‖r‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp hr).2
        rw [EuclideanSpace.norm_sq_eq] at hr2
        simp only [Matrix.trace, Matrix.diag, outerSq, Matrix.of_apply, ← sq]
        simpa [Real.norm_eq_abs, sq_abs] using hr2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hrhs : ((12 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).trace = 48 := by
      simp [Matrix.trace_smul, Matrix.trace_one]; norm_num
    rw [hlhs, hrhs] at htr; linarith
  have hodd_sum : ∀ f : E4 → ℝ, (∀ r, f (-r) = -f r) → ∑ r ∈ d4Shell 1, f r = 0 := by
    intro f hf
    have hneg : ∑ r ∈ d4Shell 1, f (-r) = ∑ r ∈ d4Shell 1, f r := by
      refine Finset.sum_bij (fun r _ => -r) (fun r hr => ?_) (fun _ _ _ _ h => neg_inj.mp h)
        (fun r hr => ⟨-r, ?_, neg_neg r⟩) (fun _ _ => rfl)
      · rw [mem_d4Shell_iff] at hr ⊢; exact ⟨d4_neg_mem hr.1, by simpa using hr.2⟩
      · rw [mem_d4Shell_iff] at hr ⊢; exact ⟨d4_neg_mem hr.1, by simpa using hr.2⟩
    have h1 : ∑ r ∈ d4Shell 1, f (-r) = -∑ r ∈ d4Shell 1, f r := by
      simp_rw [hf, Finset.sum_neg_distrib]
    linarith
  have hM2 : ∀ a b : E4, ∑ r ∈ d4Shell 1, ⟪a, r⟫_ℝ * ⟪b, r⟫_ℝ = 12 * ⟪a, b⟫_ℝ := by
    intro a b
    have hmat := sum_d4Shell1_outerSq
    have h1 : ∑ r ∈ d4Shell 1, ⟪a, r⟫_ℝ * ⟪b, r⟫_ℝ =
        ∑ i : Fin 4, ∑ j : Fin 4, a i * b j * (∑ r ∈ d4Shell 1, outerSq r) i j := by
      have hexp : ∀ r : E4, ⟪a, r⟫_ℝ * ⟪b, r⟫_ℝ =
          ∑ i : Fin 4, ∑ j : Fin 4, a i * b j * outerSq r i j := fun r => by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, outerSq,
          Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sum_apply, Finset.mul_sum]
    rw [h1, hmat]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hdiag : ∀ i : Fin 4, ∑ j : Fin 4, a i * b j * (12 * if i = j then 1 else 0) =
        12 * (b i * a i) := fun i => by
      have : ∀ j : Fin 4, a i * b j * (12 * if i = j then 1 else 0) =
          if j = i then 12 * (b i * a i) else 0 := fun j => by
        by_cases h : i = j
        · subst h; simp; ring
        · simp [h, Ne.symm h]
      simp_rw [this]; simp
    simp_rw [hdiag, ← Finset.mul_sum]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  have hM4 : ∑ r ∈ d4Shell 1, ⟪r, w⟫_ℝ ^ 2 * ⟪u, r⟫_ℝ ^ 2 =
      4 * ‖w‖ ^ 2 * ‖u‖ ^ 2 + 8 * ⟪u, w⟫_ℝ ^ 2 := by
    have hmat := sum_d4Shell1_inner_sq_outerSq w
    have h1 : ∑ r ∈ d4Shell 1, ⟪r, w⟫_ℝ ^ 2 * ⟪u, r⟫_ℝ ^ 2 =
        ∑ i : Fin 4, ∑ j : Fin 4, u i * u j *
          (∑ r ∈ d4Shell 1, (⟪r, w⟫_ℝ ^ 2) • outerSq r) i j := by
      have hexp : ∀ r : E4, ⟪r, w⟫_ℝ ^ 2 * ⟪u, r⟫_ℝ ^ 2 =
          ∑ i : Fin 4, ∑ j : Fin 4, u i * u j * ((⟪r, w⟫_ℝ ^ 2) • outerSq r) i j := fun r => by
        rw [sq (⟪u, r⟫_ℝ)]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, outerSq,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sum_apply, Finset.mul_sum]
    rw [h1, hmat]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, outerSq, Matrix.of_apply,
      smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hA : ∑ i : Fin 4, ∑ j : Fin 4, u i * u j * (4 * ‖w‖ ^ 2 * if i = j then 1 else 0) =
        4 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
      have hdiag : ∀ i : Fin 4, ∑ j : Fin 4, u i * u j * (4 * ‖w‖ ^ 2 * if i = j then 1 else 0) =
          4 * ‖w‖ ^ 2 * u i ^ 2 := fun i => by
        have : ∀ j : Fin 4, u i * u j * (4 * ‖w‖ ^ 2 * if i = j then 1 else 0) =
            if j = i then 4 * ‖w‖ ^ 2 * u i ^ 2 else 0 := fun j => by
          by_cases h : i = j
          · subst h; simp; ring
          · simp [h, Ne.symm h]
        simp_rw [this]; simp
      simp_rw [hdiag, ← Finset.mul_sum]
      have hsum_u : ∑ i : Fin 4, u i ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hsum_u]
    have hB : ∑ i : Fin 4, ∑ j : Fin 4, u i * u j * (8 * (w i * w j)) = 8 * ⟪u, w⟫_ℝ ^ 2 := by
      rw [sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hA, hB]
  -- Expand the finite sum using `hchi_w`, `hchi_0`, and compute it exactly
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_inv : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [one_div, inv_pow, hsq2, one_div]
  have hsq2_inv4 : (1 / Real.sqrt 2 : ℝ) ^ 4 = 1 / 4 := by
    have : (1 / Real.sqrt 2 : ℝ) ^ 4 = ((1 / Real.sqrt 2 : ℝ) ^ 2) ^ 2 := by ring
    rw [this, hsq2_inv]; norm_num
  -- Rewrite each summand into even + odd pieces in `r`
  have hsum_exact : ∑ r ∈ d4Shell 1,
      (⟪u, (1 / Real.sqrt 2 : ℝ) • r + w⟫_ℝ ^ 2 * h0 T (‖(1 / Real.sqrt 2 : ℝ) • r + w‖ ^ 2) -
       ⟪u, (1 / Real.sqrt 2 : ℝ) • r⟫_ℝ ^ 2 * h0 T (‖(1 / Real.sqrt 2 : ℝ) • r‖ ^ 2)) =
      26 * ‖w‖ ^ 2 * ‖u‖ ^ 2 + (40 + 24 * T⁻¹) * ⟪u, w⟫_ℝ ^ 2 +
        552 * ‖w‖ ^ 2 * ⟪u, w⟫_ℝ ^ 2 + 48 * ‖w‖ ^ 4 * ‖u‖ ^ 2 + 192 * ‖w‖ ^ 4 * ⟪u, w⟫_ℝ ^ 2 := by
    have hterm : ∀ r ∈ d4Shell 1,
        ⟪u, (1 / Real.sqrt 2 : ℝ) • r + w⟫_ℝ ^ 2 * h0 T (‖(1 / Real.sqrt 2 : ℝ) • r + w‖ ^ 2) -
          ⟪u, (1 / Real.sqrt 2 : ℝ) • r⟫_ℝ ^ 2 * h0 T (‖(1 / Real.sqrt 2 : ℝ) • r‖ ^ 2) =
        -- Even terms in `r`:
        (T⁻¹ * ⟪u, w⟫_ℝ ^ 2 +
         (-4 * (1 / Real.sqrt 2) ^ 2 * ⟪u, w⟫_ℝ * (⟪w, r⟫_ℝ * ⟪u, r⟫_ℝ)
          - ‖w‖ ^ 2 * (1 / Real.sqrt 2) ^ 2 * (⟪u, r⟫_ℝ * ⟪u, r⟫_ℝ)
          - ‖w‖ ^ 2 * ⟪u, w⟫_ℝ ^ 2) +
         (32 * (1 / Real.sqrt 2) ^ 4 * (⟪r, w⟫_ℝ ^ 2 * ⟪u, r⟫_ℝ ^ 2)
          + 32 * (1 / Real.sqrt 2) ^ 2 * ⟪u, w⟫_ℝ ^ 2 * (⟪w, r⟫_ℝ * ⟪w, r⟫_ℝ)
          + 64 * (1 / Real.sqrt 2) ^ 2 * ‖w‖ ^ 2 * ⟪u, w⟫_ℝ * (⟪w, r⟫_ℝ * ⟪u, r⟫_ℝ)
          + 8 * ‖w‖ ^ 4 * (1 / Real.sqrt 2) ^ 2 * (⟪u, r⟫_ℝ * ⟪u, r⟫_ℝ)
          + 8 * ‖w‖ ^ 4 * ⟪u, w⟫_ℝ ^ 2)) +
        -- Odd terms in `r`:
        (2 * T⁻¹ * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ * ⟪u, r⟫_ℝ
         - 2 * (1 / Real.sqrt 2) ^ 3 * ⟪w, r⟫_ℝ * ⟪u, r⟫_ℝ ^ 2
         - 2 * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ ^ 2 * ⟪w, r⟫_ℝ
         - 2 * ‖w‖ ^ 2 * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ * ⟪u, r⟫_ℝ
         + 64 * (1 / Real.sqrt 2) ^ 3 * ⟪u, w⟫_ℝ * ⟪w, r⟫_ℝ ^ 2 * ⟪u, r⟫_ℝ
         + 32 * ‖w‖ ^ 2 * (1 / Real.sqrt 2) ^ 3 * ⟪w, r⟫_ℝ * ⟪u, r⟫_ℝ ^ 2
         + 32 * ‖w‖ ^ 2 * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ ^ 2 * ⟪w, r⟫_ℝ
         + 16 * ‖w‖ ^ 4 * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ * ⟪u, r⟫_ℝ) := by
      intro r hr
      rw [hchi_w r hr, hchi_0 r hr, inner_add_right, inner_smul_right, inner_smul_left]
      simp only [conj_trivial, real_inner_comm r w]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hodd0 : ∑ r ∈ d4Shell 1,
        (2 * T⁻¹ * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ * ⟪u, r⟫_ℝ
         - 2 * (1 / Real.sqrt 2) ^ 3 * ⟪w, r⟫_ℝ * ⟪u, r⟫_ℝ ^ 2
         - 2 * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ ^ 2 * ⟪w, r⟫_ℝ
         - 2 * ‖w‖ ^ 2 * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ * ⟪u, r⟫_ℝ
         + 64 * (1 / Real.sqrt 2) ^ 3 * ⟪u, w⟫_ℝ * ⟪w, r⟫_ℝ ^ 2 * ⟪u, r⟫_ℝ
         + 32 * ‖w‖ ^ 2 * (1 / Real.sqrt 2) ^ 3 * ⟪w, r⟫_ℝ * ⟪u, r⟫_ℝ ^ 2
         + 32 * ‖w‖ ^ 2 * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ ^ 2 * ⟪w, r⟫_ℝ
         + 16 * ‖w‖ ^ 4 * (1 / Real.sqrt 2) * ⟪u, w⟫_ℝ * ⟪u, r⟫_ℝ) = 0 := by
      apply hodd_sum
      intro r
      simp only [inner_neg_right]; ring
    rw [hodd0, add_zero]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    have hM2_wu : ∑ r ∈ d4Shell 1, ⟪w, r⟫_ℝ * ⟪u, r⟫_ℝ = 12 * ⟪u, w⟫_ℝ := by
      rw [hM2 w u, real_inner_comm]
    have hM2_uu : ∑ r ∈ d4Shell 1, ⟪u, r⟫_ℝ * ⟪u, r⟫_ℝ = 12 * ‖u‖ ^ 2 := by
      rw [hM2 u u, real_inner_self_eq_norm_sq]
    have hM2_ww : ∑ r ∈ d4Shell 1, ⟪w, r⟫_ℝ * ⟪w, r⟫_ℝ = 12 * ‖w‖ ^ 2 := by
      rw [hM2 w w, real_inner_self_eq_norm_sq]
    rw [hcard1, hM2_wu, hM2_uu, hM2_ww, hM4, hsq2_inv, hsq2_inv4]
    ring
  rw [hsum_exact]
  have hTinv_nn : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have h1 : 0 ≤ (40 + 24 * T⁻¹) * ⟪u, w⟫_ℝ ^ 2 := by positivity
  have h2 : 0 ≤ 552 * ‖w‖ ^ 2 * ⟪u, w⟫_ℝ ^ 2 := by positivity
  have h3 : 0 ≤ 48 * ‖w‖ ^ 4 * ‖u‖ ^ 2 := by positivity
  have h4 : 0 ≤ 192 * ‖w‖ ^ 4 * ⟪u, w⟫_ℝ ^ 2 := by positivity
  linarith

/-- Helper: `SQuad psiCut 0 u = 0` and `0 ≤ SQuad psiCut w u`. -/
private lemma SQuad_psi_zero (u : E4) : SQuad psiCut 0 u = 0 := by
  unfold SQuad
  have hzero : ∀ v : D4,
      ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + 0⟫_ℝ ^ 2 *
        psiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + 0‖ ^ 2) = 0 := by
    intro v
    by_cases hv : (v : E4) = 0
    · simp [hv]
    · obtain ⟨m, hm⟩ := d4_norm_sq_even (v : E4) v.2
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm
        simp only [Nat.cast_zero, mul_zero, sq_eq_zero_iff, norm_eq_zero] at hm
        exact hv hm
      have hnorm : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + 0‖ ^ 2 = (m : ℝ) := by
        rw [add_zero, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
          Real.sq_sqrt (by norm_num), hm]; ring
      rw [hnorm, psiCut_zero_of_abs_ge (by
        rw [abs_of_nonneg (Nat.cast_nonneg m)]
        have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith [show (0 : ℝ) < deltaBump / 2 by norm_num [deltaBump]]), mul_zero]
  rw [tsum_congr hzero, tsum_zero]

private lemma SQuad_psi_nonneg (w u : E4) : 0 ≤ SQuad psiCut w u :=
  tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (psiCut_nonneg _)

/-- Helper: summability of the shifted outer second-moment sum for `hInf T` when `T ≥ 1`, `‖w'‖ ≤ 1`. -/
private lemma summable_SQuad_hInf_shift {T : ℝ} (hT : 1 ≤ T) {w' u : E4} (hw' : ‖w'‖ ≤ 1) :
    Summable fun v : D4 =>
      ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 *
        hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2) := by
  have hTpos : 0 < T := by linarith
  have hbase : Summable fun v : D4 => Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
    (summable_D4_poly_exp (1 / 24) (by norm_num) 0 0).congr fun v => by simp
  refine Summable.of_nonneg_of_le (fun v => mul_nonneg (sq_nonneg _)
    (mul_nonneg (chiInf_nonneg _) (by positivity))) (fun v => ?_) (hbase.mul_left (12 * ‖u‖ ^ 2))
  set z : E4 := (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'
  have hinf_le : hInf T (‖z‖ ^ 2) ≤ Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) := by
    unfold hInf
    by_cases hz : ‖z‖ ^ 2 ≤ 3 / 2
    · rw [chiInf_zero_of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact hz), zero_mul]
      exact Real.exp_nonneg _
    · push Not at hz
      calc chiInf (‖z‖ ^ 2) * (Real.exp (T * (1 - ‖z‖ ^ 2)) / T)
          ≤ 1 * (Real.exp (T * (1 - ‖z‖ ^ 2)) / T) :=
            mul_le_mul_of_nonneg_right (chiInf_le_one _) (by positivity)
        _ = Real.exp (T * (1 - ‖z‖ ^ 2)) / T := one_mul _
        _ ≤ Real.exp (T * (1 - ‖z‖ ^ 2)) / 1 :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one hT
        _ = Real.exp (T * (1 - ‖z‖ ^ 2)) := div_one _
        _ ≤ Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hinner_le : ⟪u, z⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
    have := abs_real_inner_le_norm u z
    have hsq := pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [sq_abs, mul_pow] at hsq; exact hsq
  have hze : ‖z‖ ^ 2 * Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) ≤ 6 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) := by
    have h1 : ‖z‖ ^ 2 / 6 ≤ Real.exp ((1 / 6 : ℝ) * ‖z‖ ^ 2) := by
      have := Real.add_one_le_exp ((1 / 6 : ℝ) * ‖z‖ ^ 2); linarith
    have h2 : ‖z‖ ^ 2 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) ≤ 6 := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    have hsplit : Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) =
        Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc ‖z‖ ^ 2 * (Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2))
        = (‖z‖ ^ 2 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2)) * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) := by ring
      _ ≤ 6 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
  have hz_v : (1 / 4 : ℝ) * ‖(v : E4)‖ ^ 2 - 1 ≤ ‖z‖ ^ 2 := by
    have h1 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ≤ ‖z‖ + ‖w'‖ := by
      have := norm_sub_le z w'
      have hsub : z - w' = (1 / Real.sqrt 2 : ℝ) • (v : E4) := by dsimp [z]; abel
      rw [hsub] at this; exact this
    have h2 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w'‖ ^ 2 := by
      nlinarith [sq_nonneg (‖z‖ - ‖w'‖), norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4))]
    have h3 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 = ‖(v : E4)‖ ^ 2 / 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num)]; ring
    nlinarith [sq_nonneg ‖w'‖, norm_nonneg w']
  have hexp_v : Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) ≤ 2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
    have h1 : Real.exp (1 / 6 : ℝ) ≤ 2 := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp (1 / 6 : ℝ) ^ 6 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      by_contra hgt; push Not at hgt
      have : (2 : ℝ) ^ 6 < Real.exp (1 / 6 : ℝ) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      rw [hpow] at this; norm_num at this; linarith
    calc Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2)
        ≤ Real.exp (1 / 6 + -(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := Real.exp_add _ _
      _ ≤ 2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  calc ⟪u, z⟫_ℝ ^ 2 * hInf T (‖z‖ ^ 2)
      ≤ (‖u‖ ^ 2 * ‖z‖ ^ 2) * Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) :=
        mul_le_mul hinner_le hinf_le (mul_nonneg (chiInf_nonneg _) (by positivity)) (by positivity)
    _ = ‖u‖ ^ 2 * (‖z‖ ^ 2 * Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2)) := by ring
    _ ≤ ‖u‖ ^ 2 * (6 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hze (sq_nonneg _)
    _ ≤ ‖u‖ ^ 2 * (6 * (2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2))) := by gcongr
    _ = 12 * ‖u‖ ^ 2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by ring

/-- Helper: pointwise symmetrized second-order Taylor bound for a single `D₄` vector in `SQuad_hInf_local_bound`. -/
private lemma SQuad_hInf_term_bound {T : ℝ} (hT : T₀ ≤ T) {w u : E4} (hw : ‖w‖ ≤ 1 / 200) (v : D4) :
    |(⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
        hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) +
      ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) - w⟫_ℝ ^ 2 *
        hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) - w‖ ^ 2)) / 2 -
      ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4)⟫_ℝ ^ 2 *
        hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2)| ≤
      (20 * T * Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) *
        Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
  have hT200 : 200 ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  have hsmall_zero : ‖(v : E4)‖ ^ 2 < 4 → ∀ t : ℝ, |t| ≤ 1 →
      hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w‖ ^ 2) = 0 := by
    intro hv t ht
    obtain ⟨m, hm⟩ := d4_norm_sq_even (v : E4) v.2
    have hm1 : m ≤ 1 := by
      have : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by linarith)
      omega
    have hvn : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ≤ 1 := by
      have hsq : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 = (m : ℝ) := by
        rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
          Real.sq_sqrt (by norm_num), hm]; ring
      have hm1' : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
      nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4))]
    have htw : ‖t • w‖ ≤ 1 / 200 := by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg w]
    have hnorm : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w‖ ≤ 1 + 1 / 200 :=
      (norm_add_le _ _).trans (by linarith)
    unfold hInf
    rw [chiInf_zero_of_abs_le (by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w)]),
      zero_mul]
  have hlarge_one : 4 ≤ ‖(v : E4)‖ ^ 2 → ∀ t : ℝ, |t| ≤ 1 →
      chiInf (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w‖ ^ 2) = 1 ∧
      (9 / 10 : ℝ) * ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 ≤
        ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w‖ ^ 2 ∧
      ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w‖ ≤ 2 * ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ := by
    intro hv t ht
    have hv_sq : 2 ≤ ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num)]; linarith
    have hvn : 1.4 ≤ ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ := by
      have : (1.4 : ℝ) ^ 2 ≤ 2 := by norm_num
      nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4))]
    have htw : ‖t • w‖ ≤ 1 / 200 := by
      rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg w]
    have hlb : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ - ‖t • w‖ ≤
        ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w‖ := by
      have := norm_sub_le ((1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w) (t • w)
      simp only [add_sub_cancel_right] at this; linarith
    have hub : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w‖ ≤
        ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ + ‖t • w‖ := norm_add_le _ _
    have h910 : (95 / 100 : ℝ) * ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ≤
        ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w‖ := by linarith
    refine ⟨chiInf_one_of_abs_ge (by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w)]),
      by nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4) + t • w),
        norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4))],
      by linarith⟩
  by_cases hv : ‖(v : E4)‖ ^ 2 < 4
  · have h1 := hsmall_zero hv 1 (by norm_num)
    have h2 := hsmall_zero hv (-1) (by norm_num)
    have h3 := hsmall_zero hv 0 (by norm_num)
    simp only [one_smul, neg_smul, zero_smul, add_zero, ← sub_eq_add_neg] at h1 h2 h3
    rw [h1, h2, h3]; simp only [mul_zero, add_zero, zero_div, sub_self, abs_zero]
    positivity
  · push Not at hv
    set a : E4 := (1 / Real.sqrt 2 : ℝ) • (v : E4)
    have ha_sq : ‖a‖ ^ 2 = ‖(v : E4)‖ ^ 2 / 2 := by
      dsimp [a]
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num)]; ring
    let φ : ℝ → ℝ := fun t =>
      ⟪u, a + t • w⟫_ℝ ^ 2 * (Real.exp (T * (1 - ‖a + t • w‖ ^ 2)) / T)
    let ψ : ℝ → ℝ := fun t => (φ t + φ (-t)) / 2
    have hterm_eq : (⟪u, a + w⟫_ℝ ^ 2 * hInf T (‖a + w‖ ^ 2) +
        ⟪u, a - w⟫_ℝ ^ 2 * hInf T (‖a - w‖ ^ 2)) / 2 -
        ⟪u, a⟫_ℝ ^ 2 * hInf T (‖a‖ ^ 2) = ψ 1 - ψ 0 := by
      have h1 := (hlarge_one hv 1 (by norm_num)).1
      have h2 := (hlarge_one hv (-1) (by norm_num)).1
      have h3 := (hlarge_one hv 0 (by norm_num)).1
      simp only [one_smul, neg_smul, zero_smul, add_zero, ← sub_eq_add_neg] at h1 h2 h3
      change (⟪u, a + w⟫_ℝ ^ 2 * (chiInf (‖a + w‖ ^ 2) * (Real.exp (T * (1 - ‖a + w‖ ^ 2)) / T)) +
          ⟪u, a - w⟫_ℝ ^ 2 * (chiInf (‖a - w‖ ^ 2) * (Real.exp (T * (1 - ‖a - w‖ ^ 2)) / T))) / 2 -
          ⟪u, a⟫_ℝ ^ 2 * (chiInf (‖a‖ ^ 2) * (Real.exp (T * (1 - ‖a‖ ^ 2)) / T)) =
        (⟪u, a + (1 : ℝ) • w⟫_ℝ ^ 2 * (Real.exp (T * (1 - ‖a + (1 : ℝ) • w‖ ^ 2)) / T) +
          ⟪u, a + (-1 : ℝ) • w⟫_ℝ ^ 2 * (Real.exp (T * (1 - ‖a + (-1 : ℝ) • w‖ ^ 2)) / T)) / 2 -
        (⟪u, a + (0 : ℝ) • w⟫_ℝ ^ 2 * (Real.exp (T * (1 - ‖a + (0 : ℝ) • w‖ ^ 2)) / T) +
          ⟪u, a + (-(0 : ℝ)) • w⟫_ℝ ^ 2 * (Real.exp (T * (1 - ‖a + (-(0 : ℝ)) • w‖ ^ 2)) / T)) / 2
      simp only [one_smul, neg_smul, zero_smul, add_zero, neg_zero, ← sub_eq_add_neg]
      rw [h1, h2, h3]; ring
    rw [hterm_eq]
    let p : ℝ → ℝ := fun t => ⟪u, a + t • w⟫_ℝ
    let p' : ℝ := ⟪u, w⟫_ℝ
    let q : ℝ → ℝ := fun t => ‖a + t • w‖ ^ 2
    let q' : ℝ → ℝ := fun t => 2 * ⟪a + t • w, w⟫_ℝ
    let q'' : ℝ := 2 * ‖w‖ ^ 2
    let E : ℝ → ℝ := fun t => Real.exp (T * (1 - q t))
    let φ' : ℝ → ℝ := fun t => (2 * p t * p' - T * (p t) ^ 2 * q' t) * (E t / T)
    let φ'' : ℝ → ℝ := fun t =>
      (2 * p' ^ 2 - 4 * T * p t * p' * q' t + T ^ 2 * (p t) ^ 2 * (q' t) ^ 2 -
        T * (p t) ^ 2 * q'') * (E t / T)
    have hp_deriv : ∀ t : ℝ, HasDerivAt p p' t := fun t => by
      have hrew : p = fun s => ⟪u, a⟫_ℝ + ⟪u, w⟫_ℝ * s := by
        ext s; dsimp [p]; simp only [inner_add_right, inner_smul_right]; ring
      rw [hrew]
      have h1 : HasDerivAt (fun s : ℝ => ⟪u, w⟫_ℝ * s) (⟪u, w⟫_ℝ) t := by
        have := (hasDerivAt_id' t).const_mul (⟪u, w⟫_ℝ)
        rwa [mul_one] at this
      exact h1.const_add (⟪u, a⟫_ℝ)
    have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t => by
      have hrew : q = fun s => ‖a‖ ^ 2 + 2 * ⟪a, w⟫_ℝ * s + ‖w‖ ^ 2 * s ^ 2 := by
        ext s; dsimp [q]
        rw [norm_add_sq_real]
        have hns : ‖s • w‖ ^ 2 = s ^ 2 * ‖w‖ ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [hns]
        simp only [inner_smul_right]; ring
      rw [hrew]
      have h1 : HasDerivAt (fun s : ℝ => ‖a‖ ^ 2 + 2 * ⟪a, w⟫_ℝ * s) (2 * ⟪a, w⟫_ℝ) t := by
        have ha1 : HasDerivAt (fun s : ℝ => 2 * ⟪a, w⟫_ℝ * s) (2 * ⟪a, w⟫_ℝ) t := by
          have := (hasDerivAt_id' t).const_mul (2 * ⟪a, w⟫_ℝ)
          rwa [mul_one] at this
        exact ha1.const_add (‖a‖ ^ 2)
      have h2 : HasDerivAt (fun s : ℝ => ‖w‖ ^ 2 * s ^ 2) (2 * ‖w‖ ^ 2 * t) t := by
        have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hmul := hp2.const_mul (‖w‖ ^ 2)
        have hval : ‖w‖ ^ 2 * (2 * t) = 2 * ‖w‖ ^ 2 * t := by ring
        rwa [hval] at hmul
      have h12 : HasDerivAt (fun s : ℝ => ‖a‖ ^ 2 + 2 * ⟪a, w⟫_ℝ * s + ‖w‖ ^ 2 * s ^ 2)
          (2 * ⟪a, w⟫_ℝ + 2 * ‖w‖ ^ 2 * t) t := h1.add h2
      have hval : 2 * ⟪a, w⟫_ℝ + 2 * ‖w‖ ^ 2 * t = q' t := by
        dsimp [q']; simp only [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]; ring
      rwa [hval] at h12
    have hq'_deriv : ∀ t : ℝ, HasDerivAt q' q'' t := fun t => by
      have hrew : q' = fun s => 2 * ⟪a, w⟫_ℝ + 2 * ‖w‖ ^ 2 * s := by
        ext s; dsimp [q']
        simp only [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]; ring
      rw [hrew]
      have h1 : HasDerivAt (fun s : ℝ => 2 * ‖w‖ ^ 2 * s) (2 * ‖w‖ ^ 2) t := by
        have := (hasDerivAt_id' t).const_mul (2 * ‖w‖ ^ 2)
        rwa [mul_one] at this
      exact h1.const_add (2 * ⟪a, w⟫_ℝ)
    have hE_deriv : ∀ t : ℝ, HasDerivAt E (-T * q' t * E t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => T * (1 - q s)) (-T * q' t) t := by
        have ha1 := ((hq_deriv t).const_sub (1 : ℝ)).const_mul T
        have hv1 : T * -q' t = -T * q' t := by ring
        rwa [hv1] at ha1
      have h2 := h1.exp
      have hv2 : Real.exp (T * (1 - q t)) * (-T * q' t) = -T * q' t * E t := by dsimp [E]; ring
      rwa [hv2] at h2
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => by
      have h1 : HasDerivAt (fun s => (p s) ^ 2) (2 * p t * p') t := by
        convert (hp_deriv t).pow 2 using 1; ring
      have h2 : HasDerivAt (fun s => E s / T) (-T * q' t * E t / T) t :=
        (hE_deriv t).div_const T
      convert h1.mul h2 using 1
      dsimp [φ']; field_simp; ring
    have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t => by
      have h1 : HasDerivAt (fun s => 2 * p s * p' - T * (p s) ^ 2 * q' s)
          (2 * p' ^ 2 - 2 * T * p t * p' * q' t - T * (p t) ^ 2 * q'') t := by
        have ha' : HasDerivAt (fun s => 2 * p s * p') (2 * p' * p') t := by
          convert ((hp_deriv t).const_mul 2).mul_const p' using 1
        have hb1 : HasDerivAt (fun s => T * (p s) ^ 2) (2 * T * p t * p') t := by
          convert ((hp_deriv t).pow 2).const_mul T using 1; ring
        have hb' := hb1.mul (hq'_deriv t)
        convert ha'.sub hb' using 1; ring
      have h2 : HasDerivAt (fun s => E s / T) (-T * q' t * E t / T) t :=
        (hE_deriv t).div_const T
      convert h1.mul h2 using 1
      dsimp [φ'']; field_simp; ring
    have hφ''_bound : ∀ t : ℝ, |t| ≤ 1 →
        |φ'' t| ≤ (20 * T * Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) *
          Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
      intro t ht
      have hlg := hlarge_one hv t ht
      have hE_le : E t ≤ Real.exp (-(2 / 5 : ℝ) * T) * Real.exp (-20 * ‖(v : E4)‖ ^ 2) := by
        dsimp [E, q]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : 1 - ‖a + t • w‖ ^ 2 ≤ -(1 / 5 : ℝ) * ‖(v : E4)‖ ^ 2 := by
          nlinarith only [hlg.2.1, ha_sq, hv]
        have h2 : T * (1 - ‖a + t • w‖ ^ 2) ≤ -(T / 5) * ‖(v : E4)‖ ^ 2 := by nlinarith only [h1, hTpos]
        nlinarith only [h2, hv, hT200]
      have hp_le : |p t| ≤ 2 * ‖a‖ * ‖u‖ := by
        calc |p t| ≤ ‖u‖ * ‖a + t • w‖ := abs_real_inner_le_norm u _
          _ ≤ ‖u‖ * (2 * ‖a‖) := mul_le_mul_of_nonneg_left hlg.2.2 (norm_nonneg u)
          _ = 2 * ‖a‖ * ‖u‖ := by ring
      have hp'_le : |p'| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
      have hq'_le : |q' t| ≤ 4 * ‖a‖ * ‖w‖ := by
        dsimp [q']
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |⟪a + t • w, w⟫_ℝ|
            ≤ 2 * (‖a + t • w‖ * ‖w‖) := by gcongr; exact abs_real_inner_le_norm _ _
          _ ≤ 2 * ((2 * ‖a‖) * ‖w‖) := by gcongr; exact hlg.2.2
          _ = 4 * ‖a‖ * ‖w‖ := by ring
      have hpoly_le : |2 * p' ^ 2 - 4 * T * p t * p' * q' t + T ^ 2 * (p t) ^ 2 * (q' t) ^ 2 -
          T * (p t) ^ 2 * q''| / T ≤
          (2 / T + 20 * ‖(v : E4)‖ ^ 2 + 16 * T * ‖(v : E4)‖ ^ 4) * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
        have ht1 : |2 * p' ^ 2| ≤ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
          have : |p'| ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp'_le 2
          nlinarith only [this]
        have ht2 : |4 * T * p t * p' * q' t| ≤ 32 * T * ‖a‖ ^ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
          have h1 : |4 * T * p t * p' * q' t| = 4 * T * |p t| * |p'| * |q' t| := by
            simp only [abs_mul, abs_of_pos (by positivity : 0 < 4 * T)]
          rw [h1]
          have h2 : |p t| * |p'| * |q' t| ≤ (2 * ‖a‖ * ‖u‖) * (‖u‖ * ‖w‖) * (4 * ‖a‖ * ‖w‖) := by gcongr
          nlinarith only [h2, hTpos]
        have ht3 : |T ^ 2 * (p t) ^ 2 * (q' t) ^ 2| ≤ 64 * T ^ 2 * ‖a‖ ^ 4 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
          have h1 : |T ^ 2 * (p t) ^ 2 * (q' t) ^ 2| = T ^ 2 * |p t| ^ 2 * |q' t| ^ 2 := by
            simp only [abs_mul, abs_pow, abs_of_pos hTpos]
          rw [h1]
          have h2 : |p t| ^ 2 ≤ (2 * ‖a‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp_le 2
          have h3 : |q' t| ^ 2 ≤ (4 * ‖a‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq'_le 2
          have h4 : |p t| ^ 2 * |q' t| ^ 2 ≤ (2 * ‖a‖ * ‖u‖) ^ 2 * (4 * ‖a‖ * ‖w‖) ^ 2 :=
            mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
          nlinarith only [h4, sq_nonneg T]
        have ht4 : |T * (p t) ^ 2 * q''| ≤ 8 * T * ‖a‖ ^ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
          dsimp [q'']
          have h1 : |T * (p t) ^ 2 * (2 * ‖w‖ ^ 2)| = 2 * T * |p t| ^ 2 * ‖w‖ ^ 2 := by
            simp only [abs_mul, abs_pow, abs_of_pos hTpos, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg (sq_nonneg ‖w‖)]
            ring
          rw [h1]
          have h2 : |p t| ^ 2 ≤ (2 * ‖a‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp_le 2
          calc 2 * T * |p t| ^ 2 * ‖w‖ ^ 2
              ≤ 2 * T * (2 * ‖a‖ * ‖u‖) ^ 2 * ‖w‖ ^ 2 := by gcongr
            _ = 8 * T * ‖a‖ ^ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by ring
        have htri : |2 * p' ^ 2 - 4 * T * p t * p' * q' t + T ^ 2 * (p t) ^ 2 * (q' t) ^ 2 -
            T * (p t) ^ 2 * q''| ≤
            |2 * p' ^ 2| + |4 * T * p t * p' * q' t| + |T ^ 2 * (p t) ^ 2 * (q' t) ^ 2| +
            |T * (p t) ^ 2 * q''| := by
          have h1 := abs_sub (2 * p' ^ 2 - 4 * T * p t * p' * q' t + T ^ 2 * (p t) ^ 2 * (q' t) ^ 2)
            (T * (p t) ^ 2 * q'')
          have h2 := abs_add_le (2 * p' ^ 2 - 4 * T * p t * p' * q' t)
            (T ^ 2 * (p t) ^ 2 * (q' t) ^ 2)
          have h3 := abs_sub (2 * p' ^ 2) (4 * T * p t * p' * q' t)
          linarith only [h1, h2, h3]
        have hsum_abs : |2 * p' ^ 2 - 4 * T * p t * p' * q' t + T ^ 2 * (p t) ^ 2 * (q' t) ^ 2 -
            T * (p t) ^ 2 * q''| ≤
            2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 + 32 * T * ‖a‖ ^ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 +
            64 * T ^ 2 * ‖a‖ ^ 4 * ‖w‖ ^ 2 * ‖u‖ ^ 2 + 8 * T * ‖a‖ ^ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
          linarith only [ht1, ht2, ht3, ht4, htri]
        have ha4 : ‖a‖ ^ 4 = ‖(v : E4)‖ ^ 4 / 4 := by
          have : ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 := by ring
          rw [this, ha_sq]; ring
        rw [div_le_iff₀ hTpos]
        have hrhs : (2 / T + 20 * ‖(v : E4)‖ ^ 2 + 16 * T * ‖(v : E4)‖ ^ 4) * ‖w‖ ^ 2 * ‖u‖ ^ 2 * T =
            2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 + 32 * T * ‖a‖ ^ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 +
            64 * T ^ 2 * ‖a‖ ^ 4 * ‖w‖ ^ 2 * ‖u‖ ^ 2 + 8 * T * ‖a‖ ^ 2 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [ha_sq, ha4]; field_simp; ring
        rw [hrhs]
        exact hsum_abs
      have hpoly_exp : (2 / T + 20 * ‖(v : E4)‖ ^ 2 + 16 * T * ‖(v : E4)‖ ^ 4) *
          Real.exp (-20 * ‖(v : E4)‖ ^ 2) ≤
          20 * T * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
        have hexp_ge : 1 + ‖(v : E4)‖ ^ 2 + ‖(v : E4)‖ ^ 4 ≤ Real.exp (19 * ‖(v : E4)‖ ^ 2) := by
          have h1 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 19 * ‖(v : E4)‖ ^ 2) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at h1
          nlinarith only [h1, sq_nonneg ‖(v : E4)‖, sq_nonneg (‖(v : E4)‖ ^ 2)]
        have hcoef : 2 / T + 20 * ‖(v : E4)‖ ^ 2 + 16 * T * ‖(v : E4)‖ ^ 4 ≤
            20 * T * (1 + ‖(v : E4)‖ ^ 2 + ‖(v : E4)‖ ^ 4) := by
          have h2T : 2 / T ≤ 1 := by rw [div_le_one hTpos]; linarith
          nlinarith only [h2T, hT200, sq_nonneg ‖(v : E4)‖, sq_nonneg (‖(v : E4)‖ ^ 2)]
        have hprod_exp : Real.exp (19 * ‖(v : E4)‖ ^ 2) * Real.exp (-20 * ‖(v : E4)‖ ^ 2) ≤
            Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith only [sq_nonneg ‖(v : E4)‖]
        calc (2 / T + 20 * ‖(v : E4)‖ ^ 2 + 16 * T * ‖(v : E4)‖ ^ 4) * Real.exp (-20 * ‖(v : E4)‖ ^ 2)
            ≤ (20 * T * (1 + ‖(v : E4)‖ ^ 2 + ‖(v : E4)‖ ^ 4)) * Real.exp (-20 * ‖(v : E4)‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
          _ ≤ (20 * T * Real.exp (19 * ‖(v : E4)‖ ^ 2)) * Real.exp (-20 * ‖(v : E4)‖ ^ 2) := by gcongr
          _ = 20 * T * (Real.exp (19 * ‖(v : E4)‖ ^ 2) * Real.exp (-20 * ‖(v : E4)‖ ^ 2)) := by ring
          _ ≤ 20 * T * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hprod_exp (by positivity)
      dsimp [φ'']
      rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hTpos]
      calc |2 * p' ^ 2 - 4 * T * p t * p' * q' t + T ^ 2 * (p t) ^ 2 * (q' t) ^ 2 -
            T * (p t) ^ 2 * q''| * (E t / T)
          = (|2 * p' ^ 2 - 4 * T * p t * p' * q' t + T ^ 2 * (p t) ^ 2 * (q' t) ^ 2 -
              T * (p t) ^ 2 * q''| / T) * E t := by ring
        _ ≤ ((2 / T + 20 * ‖(v : E4)‖ ^ 2 + 16 * T * ‖(v : E4)‖ ^ 4) * ‖w‖ ^ 2 * ‖u‖ ^ 2) *
              (Real.exp (-(2 / 5 : ℝ) * T) * Real.exp (-20 * ‖(v : E4)‖ ^ 2)) :=
            mul_le_mul hpoly_le hE_le (Real.exp_nonneg _) (by positivity)
        _ = ((2 / T + 20 * ‖(v : E4)‖ ^ 2 + 16 * T * ‖(v : E4)‖ ^ 4) * Real.exp (-20 * ‖(v : E4)‖ ^ 2)) *
              (Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) := by ring
        _ ≤ (20 * T * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2)) *
              (Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hpoly_exp (by positivity)
        _ = (20 * T * Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) *
              Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by ring
    let ψ' : ℝ → ℝ := fun t => (φ' t - φ' (-t)) / 2
    let ψ'' : ℝ → ℝ := fun t => (φ'' t + φ'' (-t)) / 2
    have hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ => by
      have hneg : HasDerivAt (fun s => φ (-s)) (-φ' (-t)) t := by
        have hc := HasDerivAt.comp t (hφ_deriv (-t)) (hasDerivAt_neg t)
        have hval : φ' (-t) * (-1) = -φ' (-t) := by ring
        rwa [hval] at hc
      have h1 := ((hφ_deriv t).add hneg).div_const 2
      have hval : (φ' t + -φ' (-t)) / 2 = ψ' t := by dsimp [ψ']; ring
      rwa [hval] at h1
    have hψ'' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := fun t _ => by
      have hneg : HasDerivAt (fun s => φ' (-s)) (-φ'' (-t)) t := by
        have hc := HasDerivAt.comp t (hφ'_deriv (-t)) (hasDerivAt_neg t)
        have hval : φ'' (-t) * (-1) = -φ'' (-t) := by ring
        rwa [hval] at hc
      have h1 := ((hφ'_deriv t).sub hneg).div_const 2
      have hval : (φ'' t - -φ'' (-t)) / 2 = ψ'' t := by dsimp [ψ'']; ring
      rwa [hval] at h1
    have hψ''_b : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ψ'' t| ≤
        (20 * T * Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) *
          Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := fun t ht => by
      dsimp [ψ'']
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := hφ''_bound t (by rw [abs_of_nonneg ht.1]; exact ht.2)
      have h2 := hφ''_bound (-t) (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2)
      have htri := abs_add_le (φ'' t) (φ'' (-t))
      linarith only [h1, h2, htri]
    have hres := abs_sub_linear_le_of_second_deriv (by positivity) hψ' hψ'' hψ''_b
    have hψ'0 : ψ' 0 = 0 := by simp [ψ']
    rw [hψ'0, sub_zero] at hres
    exact hres

/-- Local tail bound for `SQuad (hInf T) w u - SQuad (hInf T) 0 u` when `‖w‖ ≤ 1/200` and `T ≥ T₀`. -/
private lemma SQuad_hInf_local_bound {T : ℝ} (hT : T₀ ≤ T) {w u : E4} (hw : ‖w‖ ≤ 1 / 200) :
    |SQuad (hInf T) w u - SQuad (hInf T) 0 u| ≤ 1 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
  have hT200 : 200 ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hsum_dom : Summable fun v : D4 =>
      (20 * T * Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) *
        Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
    ((summable_D4_poly_exp (1 / 24) (by norm_num) 0 0).congr fun v => by simp).mul_left _
  let termW : D4 → ℝ := fun v =>
    ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
      hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2)
  let termNegW : D4 → ℝ := fun v =>
    ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) - w⟫_ℝ ^ 2 *
      hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) - w‖ ^ 2)
  let term0 : D4 → ℝ := fun v =>
    ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4)⟫_ℝ ^ 2 *
      hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2)
  have hterm_sym_bound : ∀ v : D4,
      |(termW v + termNegW v) / 2 - term0 v| ≤
        (20 * T * Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) *
          Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
    fun v => SQuad_hInf_term_bound hT hw v
  -- Combine via `SQuad (hInf T) w u = SQuad (hInf T) (-w) u` (since `v ↦ -v` is a bijection on `D4`)
  have hS_neg : SQuad (hInf T) w u = ∑' v : D4, termNegW v := by
    unfold SQuad
    let eNeg : D4 ≃ D4 :=
      { toFun := fun v => ⟨-(v : E4), d4_neg_mem v.2⟩
        invFun := fun v => ⟨-(v : E4), d4_neg_mem v.2⟩
        left_inv := fun v => Subtype.ext (neg_neg _)
        right_inv := fun v => Subtype.ext (neg_neg _) }
    rw [← eNeg.tsum_eq]
    refine tsum_congr fun v => ?_
    dsimp [termNegW, eNeg]
    have hvec : (1 / Real.sqrt 2 : ℝ) • (-(v : E4)) + w = -((1 / Real.sqrt 2 : ℝ) • (v : E4) - w) := by
      rw [smul_neg]; abel
    rw [hvec, inner_neg_right, neg_sq, norm_neg]
  have hT1 : 1 ≤ T := by linarith
  have hsumW : Summable termW := summable_SQuad_hInf_shift hT1 (by linarith)
  have hsumNegW : Summable termNegW := by
    have h := summable_SQuad_hInf_shift (T := T) hT1 (w' := -w) (u := u) (by rw [norm_neg]; linarith)
    exact h.congr fun v => by simp [termNegW, sub_eq_add_neg]
  have hsum0 : Summable term0 := by
    have h := summable_SQuad_hInf_shift (T := T) hT1 (w' := 0) (u := u) (by norm_num)
    exact h.congr fun v => by simp [term0]
  have hdiff_eq : SQuad (hInf T) w u - SQuad (hInf T) 0 u =
      ∑' v : D4, ((termW v + termNegW v) / 2 - term0 v) := by
    have hsum_add : ∑' v : D4, (termW v + termNegW v) = ∑' v : D4, termW v + ∑' v : D4, termNegW v :=
      hsumW.tsum_add hsumNegW
    have hsum_div : ∑' v : D4, ((termW v + termNegW v) / 2) =
        (∑' v : D4, (termW v + termNegW v)) / 2 := tsum_div_const
    have hsum_sub : ∑' v : D4, ((termW v + termNegW v) / 2 - term0 v) =
        (∑' v : D4, ((termW v + termNegW v) / 2)) - ∑' v : D4, term0 v :=
      ((hsumW.add hsumNegW).div_const 2).tsum_sub hsum0
    have h0eq : SQuad (hInf T) 0 u = ∑' v : D4, term0 v := by
      unfold SQuad; refine tsum_congr fun v => by simp only [add_zero, term0]
    have h1eq : SQuad (hInf T) w u = ∑' v : D4, termW v := rfl
    linarith only [hsum_add, hsum_div, hsum_sub, h0eq, h1eq, hS_neg]
  rw [hdiff_eq]
  have habs_tsum : |∑' v : D4, ((termW v + termNegW v) / 2 - term0 v)| ≤
      ∑' v : D4, (20 * T * Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2) *
        Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
    have hsum_all : Summable fun v : D4 => |(termW v + termNegW v) / 2 - term0 v| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_sym_bound hsum_dom
    have hsum_norm : Summable fun v : D4 => ‖(termW v + termNegW v) / 2 - term0 v‖ := by
      simpa only [Real.norm_eq_abs] using hsum_all
    have h1 : |∑' v : D4, ((termW v + termNegW v) / 2 - term0 v)| ≤
        ∑' v : D4, |(termW v + termNegW v) / 2 - term0 v| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    exact h1.trans (Summable.tsum_le_tsum hterm_sym_bound hsum_all hsum_dom)
  refine habs_tsum.trans ?_
  rw [tsum_mul_left]
  -- Bound `20 * T * exp (-2/5 * T) * (B_inf_const / 12) ≤ 1` using `T ≥ T₀ ≥ 100000 * (B_inf_const + 1)`
  have hB_nn : 0 ≤ B_inf_const := mul_nonneg (by norm_num) (tsum_nonneg fun _ => Real.exp_nonneg _)
  have hS_eq : ∑' v : D4, Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) = B_inf_const / 12 := by
    unfold B_inf_const; ring
  rw [hS_eq]
  have hexp_T : Real.exp (-(2 / 5 : ℝ) * T) ≤ 25 / (2 * T ^ 2) := by
    have h1 : ((2 / 5 : ℝ) * T) ^ 2 / 2 ≤ Real.exp ((2 / 5 : ℝ) * T) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (2 / 5 : ℝ) * T) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      nlinarith
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hT_big : 100000 * (B_inf_const + 1) ≤ T := le_trans T0_ge_tail hT
  have hcoef_le : 20 * T * Real.exp (-(2 / 5 : ℝ) * T) * (B_inf_const / 12) ≤ 1 := by
    calc 20 * T * Real.exp (-(2 / 5 : ℝ) * T) * (B_inf_const / 12)
        ≤ 20 * T * (25 / (2 * T ^ 2)) * (B_inf_const / 12) := by gcongr
      _ = (250 * B_inf_const) / (12 * T) := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc 20 * T * Real.exp (-(2 / 5 : ℝ) * T) * ‖w‖ ^ 2 * ‖u‖ ^ 2 * (B_inf_const / 12)
      = (20 * T * Real.exp (-(2 / 5 : ℝ) * T) * (B_inf_const / 12)) * (‖w‖ ^ 2 * ‖u‖ ^ 2) := by ring
    _ ≤ 1 * (‖w‖ ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hcoef_le (by positivity)
    _ = 1 * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by ring

/-- Helper: the ball `{v ∈ D₄ : ‖v‖ ≤ 4}` is contained in a `Finset D4` of cardinality `≤ 6561`. -/
private lemma exists_finset_d4_ball4 :
    ∃ Sbox : Finset D4, (Sbox.card : ℝ) ≤ 6561 ∧ ∀ v : D4, ‖(v : E4)‖ ≤ 4 → v ∈ Sbox := by
  let box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-4 : ℤ) 4
  let boxEv : Finset (Fin 4 → ℤ) := box.filter fun z => (∑ i : Fin 4, z i) % 2 = 0
  let emb : {z : Fin 4 → ℤ // z ∈ boxEv} ↪ D4 :=
    ⟨fun z => ⟨intVec z.1, ⟨z.1, fun _ => rfl, Int.even_iff.mpr (Finset.mem_filter.mp z.2).2⟩⟩,
     fun a b h => Subtype.ext (intVec_injective (congrArg (fun v : D4 => (v : E4)) h))⟩
  refine ⟨boxEv.attach.map emb, ?_, fun v hvn => ?_⟩
  · have h1 : (boxEv.attach.map emb).card ≤ box.card := by
      rw [Finset.card_map, Finset.card_attach]
      exact Finset.card_filter_le _ _
    have h2 : box.card = 6561 := by
      dsimp [box]; rw [Fintype.card_piFinset]; simp
    exact_mod_cast h1.trans h2.le
  · simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨v.2.choose, ?_, Subtype.ext (by ext i; change (v.2.choose i : ℝ) = (v : E4) i; exact (v.2.choose_spec.1 i).symm)⟩
    simp only [boxEv, Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ?_, Int.even_iff.mp v.2.choose_spec.2⟩
    have hi : |(v.2.choose i : ℝ)| ≤ 4 := by
      have h1 : |(v : E4) i| ≤ ‖(v : E4)‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v : E4) i
      rw [v.2.choose_spec.1 i] at h1; linarith
    rw [abs_le] at hi
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

/-- Helper: squared-norm bound for the 3 shifted vectors `z_j + y` (`j = 1, 2, 3`) in `SQuad_psi_outer_lower`. -/
private lemma psi_outer_zj_norm_le {w : E4}
    (h01 : w 0 ≥ w 1) (h12 : w 1 ≥ w 2) (h23 : w 2 ≥ w 3) (h30 : w 3 ≥ 0)
    (hsum01 : Real.sqrt 2 * (w 0 + w 1) ≤ 1) (hw_lo : 1 / 200 ≤ ‖w‖)
    (z : D4) (j : Fin 4) (hj : j ≠ 0)
    (hz0 : (z : E4) 0 = -1) (hzj : (z : E4) j = -1)
    (hzk : ∀ k, k ≠ 0 → k ≠ j → (z : E4) k = 0) :
    ‖(1 / Real.sqrt 2 : ℝ) • (z : E4) + w‖ ^ 2 ≤ 1 - deltaBump := by
  let y : E4 := Real.sqrt 2 • w
  have hy_norm : ‖y‖ = Real.sqrt 2 * ‖w‖ := by
    dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hsq2_gt1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hy_lo : 1 / 200 ≤ ‖y‖ := by rw [hy_norm]; nlinarith
  have hy0 : y 0 ≥ y 1 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left h01 (Real.sqrt_nonneg 2)
  have hy1 : y 1 ≥ y 2 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg 2)
  have hy2 : y 2 ≥ y 3 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left h23 (Real.sqrt_nonneg 2)
  have hy3 : y 3 ≥ 0 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg (Real.sqrt_nonneg 2) h30
  have hy01 : y 0 + y 1 ≤ 1 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; linarith
  have hy_sq_eq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  have hy0_lo : 1 / 400 ≤ y 0 := by
    have h4 : ‖y‖ ^ 2 ≤ 4 * y 0 ^ 2 := by rw [hy_sq_eq]; nlinarith only [hy0, hy1, hy2, hy3]
    nlinarith only [h4, hy_lo, hy0, hy1, hy2, hy3]
  have hy1_le_half : y 1 ≤ 1 / 2 := by linarith only [hy0, hy01]
  have h1 : (1 / Real.sqrt 2 : ℝ) • (z : E4) + w = (1 / Real.sqrt 2 : ℝ) • ((z : E4) + y) := by
    dsimp [y]; rw [smul_add, smul_smul, one_div_mul_cancel (by positivity), one_smul]
  rw [h1, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
    Real.sq_sqrt (by norm_num)]
  have hsq_zy : ‖(z : E4) + y‖ ^ 2 = 2 + ‖y‖ ^ 2 - 2 * y 0 - 2 * y j := by
    rw [EuclideanSpace.norm_sq_eq, hy_sq_eq]
    fin_cases j
    · exact absurd rfl hj
    · have h1' : (z : E4) 1 = -1 := hzj
      have h2' : (z : E4) 2 = 0 := hzk 2 (by decide) (by decide)
      have h3' : (z : E4) 3 = 0 := hzk 3 (by decide) (by decide)
      simp only [Fin.sum_univ_four, PiLp.add_apply, Real.norm_eq_abs, sq_abs, hz0, h1', h2', h3']
      change (-1 + y 0) ^ 2 + (-1 + y 1) ^ 2 + (0 + y 2) ^ 2 + (0 + y 3) ^ 2 =
        2 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) - 2 * y 0 - 2 * y 1
      ring
    · have h1' : (z : E4) 1 = 0 := hzk 1 (by decide) (by decide)
      have h2' : (z : E4) 2 = -1 := hzj
      have h3' : (z : E4) 3 = 0 := hzk 3 (by decide) (by decide)
      simp only [Fin.sum_univ_four, PiLp.add_apply, Real.norm_eq_abs, sq_abs, hz0, h1', h2', h3']
      change (-1 + y 0) ^ 2 + (0 + y 1) ^ 2 + (-1 + y 2) ^ 2 + (0 + y 3) ^ 2 =
        2 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) - 2 * y 0 - 2 * y 2
      ring
    · have h1' : (z : E4) 1 = 0 := hzk 1 (by decide) (by decide)
      have h2' : (z : E4) 2 = 0 := hzk 2 (by decide) (by decide)
      have h3' : (z : E4) 3 = -1 := hzj
      simp only [Fin.sum_univ_four, PiLp.add_apply, Real.norm_eq_abs, sq_abs, hz0, h1', h2', h3']
      change (-1 + y 0) ^ 2 + (0 + y 1) ^ 2 + (0 + y 2) ^ 2 + (-1 + y 3) ^ 2 =
        2 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) - 2 * y 0 - 2 * y 3
      ring
  have hyj_le_y1 : y j ≤ y 1 := by
    fin_cases j
    · exact absurd rfl hj
    · exact le_rfl
    · exact hy1
    · exact le_trans hy2 hy1
  have hyj_nn : 0 ≤ y j := by
    fin_cases j
    · exact absurd rfl hj
    · exact le_trans hy3 (le_trans hy2 hy1)
    · exact le_trans hy3 hy2
    · exact hy3
  have hyj_sq_sub : y j ^ 2 - 2 * y j ≤ 0 := by nlinarith only [hyj_le_y1, hyj_nn, hy1_le_half]
  have hdiff_le : ‖y‖ ^ 2 - 2 * y 0 - 2 * y j ≤ -(1 / 800 : ℝ) := by
    have hrest_sq : ‖y‖ ^ 2 - y j ^ 2 ≤
        if y 0 ≤ 1 / 2 then 3 * y 0 ^ 2 else y 0 ^ 2 + 2 * (1 - y 0) ^ 2 := by
      rw [hy_sq_eq]
      split_ifs with hhalf
      · fin_cases j
        · exact absurd rfl hj
        · change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 1 ^ 2 ≤ 3 * y 0 ^ 2; nlinarith only [hy0, hy1, hy2, hy3]
        · change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 2 ^ 2 ≤ 3 * y 0 ^ 2; nlinarith only [hy0, hy1, hy2, hy3]
        · change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 3 ^ 2 ≤ 3 * y 0 ^ 2; nlinarith only [hy0, hy1, hy2, hy3]
      · push Not at hhalf
        have hy1' : y 1 ≤ 1 - y 0 := by linarith only [hy01]
        fin_cases j
        · exact absurd rfl hj
        · change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 1 ^ 2 ≤ y 0 ^ 2 + 2 * (1 - y 0) ^ 2; nlinarith only [hy1', hy1, hy2, hy3]
        · change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 2 ^ 2 ≤ y 0 ^ 2 + 2 * (1 - y 0) ^ 2; nlinarith only [hy1', hy1, hy2, hy3]
        · change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 - y 3 ^ 2 ≤ y 0 ^ 2 + 2 * (1 - y 0) ^ 2; nlinarith only [hy1', hy1, hy2, hy3]
    split_ifs at hrest_sq with hhalf
    · nlinarith only [hrest_sq, hyj_sq_sub, hhalf, hy0_lo]
    · push Not at hhalf
      have hy0_le1 : y 0 ≤ 1 := by linarith only [hy01, hy1, hy2, hy3]
      nlinarith only [hrest_sq, hyj_sq_sub, hhalf, hy0_le1]
  rw [hsq_zy]
  norm_num [deltaBump]; linarith only [hdiff_le]

/-- Outer cell lower bound for `SQuad psiCut`: if `y = √2 w` satisfies
`y 0 ≥ y 1 ≥ y 2 ≥ y 3 ≥ 0`, `y 0 + y 1 ≤ 1`, and `‖w‖ ≥ 1 / 200`, then
`(1 / 10^9) * ‖u‖² ≤ SQuad psiCut w u`. -/
private lemma SQuad_psi_outer_lower {w u : E4}
    (hw_lo : 1 / 200 ≤ ‖w‖)
    (h01 : w 0 ≥ w 1) (h12 : w 1 ≥ w 2) (h23 : w 2 ≥ w 3) (h30 : w 3 ≥ 0)
    (hsum01 : Real.sqrt 2 * (w 0 + w 1) ≤ 1) :
    (1 / (10 : ℝ) ^ 9) * ‖u‖ ^ 2 ≤ SQuad psiCut w u := by
  let y : E4 := Real.sqrt 2 • w
  have hy_norm : ‖y‖ = Real.sqrt 2 * ‖w‖ := by
    dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hsq2_gt1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hy_lo : 1 / 200 ≤ ‖y‖ := by rw [hy_norm]; nlinarith
  have hy0 : y 0 ≥ y 1 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left h01 (Real.sqrt_nonneg 2)
  have hy1 : y 1 ≥ y 2 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg 2)
  have hy2 : y 2 ≥ y 3 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left h23 (Real.sqrt_nonneg 2)
  have hy3 : y 3 ≥ 0 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg (Real.sqrt_nonneg 2) h30
  have hy01 : y 0 + y 1 ≤ 1 := by
    simp only [y, PiLp.smul_apply, smul_eq_mul]; linarith
  have hy_sq_eq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  have hy0_lo : 1 / 400 ≤ y 0 := by
    have h4 : ‖y‖ ^ 2 ≤ 4 * y 0 ^ 2 := by rw [hy_sq_eq]; nlinarith
    nlinarith
  have hy1_le_half : y 1 ≤ 1 / 2 := by linarith
  -- The 5 candidate D4 shifts: `0, -(e0+e1), -(e0+e2), -(e0+e3), -(e0-e3)`
  let z0 : D4 := ⟨0, d4_zero_mem⟩
  let z1 : D4 := ⟨WithLp.toLp 2 ![-1, -1, 0, 0],
    ⟨![-1, -1, 0, 0], fun i => by fin_cases i <;> simp, ⟨-1, by decide⟩⟩⟩
  let z2 : D4 := ⟨WithLp.toLp 2 ![-1, 0, -1, 0],
    ⟨![-1, 0, -1, 0], fun i => by fin_cases i <;> simp, ⟨-1, by decide⟩⟩⟩
  let z3 : D4 := ⟨WithLp.toLp 2 ![-1, 0, 0, -1],
    ⟨![-1, 0, 0, -1], fun i => by fin_cases i <;> simp, ⟨-1, by decide⟩⟩⟩
  let z4 : D4 := ⟨WithLp.toLp 2 ![-1, 0, 0, 1],
    ⟨![-1, 0, 0, 1], fun i => by fin_cases i <;> simp, ⟨0, by decide⟩⟩⟩
  -- Squared-norm bounds in `y`-scale (`≤ 2 - 1/3200 = 2 * (1 - deltaBump)`)
  have hy_sq_le1 : ‖y‖ ^ 2 ≤ 1 := by
    rw [hy_sq_eq]
    by_cases hhalf : y 0 ≤ 1 / 2
    · nlinarith only [hhalf, hy0, hy1, hy2, hy3]
    · push Not at hhalf
      have hy1' : y 1 ≤ 1 - y 0 := by linarith only [hy01]
      nlinarith only [hhalf, hy1', hy0, hy1, hy2, hy3]
  have hnorm_z0 : ‖(1 / Real.sqrt 2 : ℝ) • (z0 : E4) + w‖ ^ 2 ≤ 1 - deltaBump := by
    have h1 : (1 / Real.sqrt 2 : ℝ) • (z0 : E4) + w = (1 / Real.sqrt 2 : ℝ) • y := by
      dsimp [z0, y]; rw [smul_zero, zero_add, smul_smul, one_div_mul_cancel (by positivity), one_smul]
    rw [h1, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num [deltaBump]; linarith
  have hnorm_z1 : ‖(1 / Real.sqrt 2 : ℝ) • (z1 : E4) + w‖ ^ 2 ≤ 1 - deltaBump :=
    psi_outer_zj_norm_le h01 h12 h23 h30 hsum01 hw_lo z1 1 (by decide) (by simp [z1]) (by simp [z1])
      (fun k hk0 hk1 => by fin_cases k <;> simp_all [z1])
  have hnorm_z2 : ‖(1 / Real.sqrt 2 : ℝ) • (z2 : E4) + w‖ ^ 2 ≤ 1 - deltaBump :=
    psi_outer_zj_norm_le h01 h12 h23 h30 hsum01 hw_lo z2 2 (by decide) (by simp [z2]) (by simp [z2])
      (fun k hk0 hk2 => by fin_cases k <;> simp_all [z2])
  have hnorm_z3 : ‖(1 / Real.sqrt 2 : ℝ) • (z3 : E4) + w‖ ^ 2 ≤ 1 - deltaBump :=
    psi_outer_zj_norm_le h01 h12 h23 h30 hsum01 hw_lo z3 3 (by decide) (by simp [z3]) (by simp [z3])
      (fun k hk0 hk3 => by fin_cases k <;> simp_all [z3])
  -- Summability of `SQuad psiCut w u` (compact support → finitely many nonzero terms)
  have hpsi_summable : Summable fun v : D4 =>
      ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
        psiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) := by
    obtain ⟨Sbox, _, hSbox_mem⟩ := exists_finset_d4_ball4
    refine summable_of_ne_finset_zero (s := Sbox) ?_
    intro v hv
    by_contra hne
    apply hv
    have hlt : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2 < 1 - deltaBump / 2 := by
      by_contra hge; push Not at hge
      exact hne (by rw [psiCut_zero_of_abs_ge (by rw [abs_of_nonneg (sq_nonneg _)]; exact hge), mul_zero])
    have hw_le1 : ‖w‖ ≤ 1 := by
      have : ‖y‖ ≤ 1 := by nlinarith only [hy_sq_le1, norm_nonneg y]
      rw [hy_norm] at this; nlinarith only [this, hsq2_gt1, norm_nonneg w]
    have hvn : ‖(v : E4)‖ ≤ 4 := by
      have h1 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ≤ ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ + ‖w‖ := by
        have := norm_sub_le ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w) w
        simpa using this
      have h2 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ≤ 1 := by
        have : (1 - deltaBump / 2 : ℝ) ≤ 1 := by norm_num [deltaBump]
        nlinarith only [hlt, this, norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w)]
      have h3 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ≤ 2 := by linarith only [h1, h2, hw_le1]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h3
      have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have h4 : ‖(v : E4)‖ ≤ 2 * Real.sqrt 2 := by
        rwa [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_comm] at h3
      linarith only [h4, hsq2_le2]
    exact hSbox_mem v hvn
  -- Compare `SQuad psiCut w u` to the sum over `{z0, z1, z2, z3, z4}`
  let S5 : Finset D4 := {z0, z1, z2, z3, z4}
  have hge_S5 : ∑ v ∈ S5, ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
      psiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) ≤ SQuad psiCut w u :=
    hpsi_summable.sum_le_tsum S5 fun v _ => mul_nonneg (sq_nonneg _) (psiCut_nonneg _)
  -- Compute the 5 inner products `s_k = ⟪u, z_k + y⟫` (`= √2 * ⟪u, (1/√2) z_k + w⟫`)
  let s0 : ℝ := ⟪u, (z0 : E4) + y⟫_ℝ
  let s1 : ℝ := ⟪u, (z1 : E4) + y⟫_ℝ
  let s2 : ℝ := ⟪u, (z2 : E4) + y⟫_ℝ
  let s3 : ℝ := ⟪u, (z3 : E4) + y⟫_ℝ
  let s4 : ℝ := ⟪u, (z4 : E4) + y⟫_ℝ
  have hs_scale : ∀ z : D4,
      ⟪u, (1 / Real.sqrt 2 : ℝ) • (z : E4) + w⟫_ℝ ^ 2 = (1 / 2 : ℝ) * ⟪u, (z : E4) + y⟫_ℝ ^ 2 := by
    intro z
    have h1 : (1 / Real.sqrt 2 : ℝ) • (z : E4) + w = (1 / Real.sqrt 2 : ℝ) • ((z : E4) + y) := by
      dsimp [y]; rw [smul_add, smul_smul, one_div_mul_cancel (by positivity), one_smul]
    rw [h1, inner_smul_right, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hS5_expand : ∑ v ∈ S5, ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
      psiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) =
      (1 / 2 : ℝ) * s0 ^ 2 + (1 / 2 : ℝ) * s1 ^ 2 + (1 / 2 : ℝ) * s2 ^ 2 + (1 / 2 : ℝ) * s3 ^ 2 +
        (1 / 2 : ℝ) * s4 ^ 2 * psiCut (‖(1 / Real.sqrt 2 : ℝ) • (z4 : E4) + w‖ ^ 2) := by
    have h01' : z0 ≠ z1 := fun h => by have h0 : (z0 : E4) 0 = (z1 : E4) 0 := congrArg (fun v : D4 => (v : E4) 0) h; norm_num [z0, z1] at h0
    have h02' : z0 ≠ z2 := fun h => by have h0 : (z0 : E4) 0 = (z2 : E4) 0 := congrArg (fun v : D4 => (v : E4) 0) h; norm_num [z0, z2] at h0
    have h03' : z0 ≠ z3 := fun h => by have h0 : (z0 : E4) 0 = (z3 : E4) 0 := congrArg (fun v : D4 => (v : E4) 0) h; norm_num [z0, z3] at h0
    have h04' : z0 ≠ z4 := fun h => by have h0 : (z0 : E4) 0 = (z4 : E4) 0 := congrArg (fun v : D4 => (v : E4) 0) h; norm_num [z0, z4] at h0
    have h12' : z1 ≠ z2 := fun h => by have h0 : (z1 : E4) 1 = (z2 : E4) 1 := congrArg (fun v : D4 => (v : E4) 1) h; norm_num [z1, z2] at h0
    have h13' : z1 ≠ z3 := fun h => by have h0 : (z1 : E4) 1 = (z3 : E4) 1 := congrArg (fun v : D4 => (v : E4) 1) h; norm_num [z1, z3] at h0
    have h14' : z1 ≠ z4 := fun h => by have h0 : (z1 : E4) 1 = (z4 : E4) 1 := congrArg (fun v : D4 => (v : E4) 1) h; norm_num [z1, z4] at h0
    have h23' : z2 ≠ z3 := fun h => by have h0 : (z2 : E4) 2 = (z3 : E4) 2 := congrArg (fun v : D4 => (v : E4) 2) h; norm_num [z2, z3] at h0
    have h24' : z2 ≠ z4 := fun h => by have h0 : (z2 : E4) 2 = (z4 : E4) 2 := congrArg (fun v : D4 => (v : E4) 2) h; norm_num [z2, z4] at h0
    have h34' : z3 ≠ z4 := fun h => by have h0 : (z3 : E4) 3 = (z4 : E4) 3 := congrArg (fun v : D4 => (v : E4) 3) h; norm_num [z3, z4] at h0
    have hm0 : z0 ∉ ({z1, z2, z3, z4} : Finset D4) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h | h
      · exact h01' h
      · exact h02' h
      · exact h03' h
      · exact h04' h
    have hm1 : z1 ∉ ({z2, z3, z4} : Finset D4) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact h12' h
      · exact h13' h
      · exact h14' h
    have hm2 : z2 ∉ ({z3, z4} : Finset D4) := by
      intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact h23' h
      · exact h24' h
    have hm3 : z3 ∉ ({z4} : Finset D4) := by
      intro h; exact h34' (Finset.mem_singleton.mp h)
    dsimp [S5]
    rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
      Finset.sum_singleton]
    rw [hs_scale z0, hs_scale z1, hs_scale z2, hs_scale z3, hs_scale z4,
      psiCut_one_of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact hnorm_z0),
      psiCut_one_of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact hnorm_z1),
      psiCut_one_of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact hnorm_z2),
      psiCut_one_of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact hnorm_z3)]
    dsimp [s0, s1, s2, s3, s4]; ring
  have hs0_eq : s0 = u 0 * y 0 + u 1 * y 1 + u 2 * y 2 + u 3 * y 3 := by
    dsimp [s0, z0]; rw [zero_add, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_four]; ring
  have hs1_eq : s0 - s1 = u 0 + u 1 := by
    dsimp [s0, s1, z0, z1]
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_four]; ring
  have hs2_eq : s0 - s2 = u 0 + u 2 := by
    dsimp [s0, s2, z0, z2]
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_four]; ring
  have hs3_eq : s0 - s3 = u 0 + u 3 := by
    dsimp [s0, s3, z0, z3]
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_four]; ring
  have hs4_eq : s4 - s3 = 2 * u 3 := by
    dsimp [s4, s3, z4, z3]
    rw [← inner_sub_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, PiLp.sub_apply, PiLp.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hu_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  -- Split into Case A (`|y 0 - (y 1 + y 2 + y 3)| ≥ y 0 / 8`) and Case B (`< y 0 / 8`)
  refine le_trans ?_ hge_S5
  rw [hS5_expand, hu_sq]
  by_cases hcase : y 0 / 8 ≤ |y 0 - (y 1 + y 2 + y 3)|
  · -- Case A: `z0, z1, z2, z3` already span with quantitative lower bound
    have hgap : (1 / 3200 : ℝ) ≤ |y 0 - (y 1 + y 2 + y 3)| := by linarith only [hcase, hy0_lo]
    have hu0_lin : u 0 * (y 0 - (y 1 + y 2 + y 3)) =
        (1 - (y 1 + y 2 + y 3)) * s0 + y 1 * s1 + y 2 * s2 + y 3 * s3 := by
      linear_combination -hs0_eq + y 1 * hs1_eq + y 2 * hs2_eq + y 3 * hs3_eq
    have hcoeff0 : |1 - (y 1 + y 2 + y 3)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hy1, hy2, hy3, hy1_le_half]
    have hu0_abs : |u 0| * (1 / 3200) ≤ |s0| + |s1| + |s2| + |s3| := by
      have h1 : |u 0| * (1 / 3200) ≤ |u 0| * |y 0 - (y 1 + y 2 + y 3)| :=
        mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
      rw [← abs_mul, hu0_lin] at h1
      have htri : |(1 - (y 1 + y 2 + y 3)) * s0 + y 1 * s1 + y 2 * s2 + y 3 * s3| ≤
          |1 - (y 1 + y 2 + y 3)| * |s0| + |y 1| * |s1| + |y 2| * |s2| + |y 3| * |s3| := by
        have ha := abs_add_le ((1 - (y 1 + y 2 + y 3)) * s0 + y 1 * s1 + y 2 * s2) (y 3 * s3)
        have hb := abs_add_le ((1 - (y 1 + y 2 + y 3)) * s0 + y 1 * s1) (y 2 * s2)
        have hc := abs_add_le ((1 - (y 1 + y 2 + y 3)) * s0) (y 1 * s1)
        simp only [abs_mul] at ha hb hc; linarith only [ha, hb, hc]
      have hy1_abs : |y 1| ≤ 1 := by
        rw [abs_of_nonneg (by linarith only [hy1, hy2, hy3])]; linarith only [hy1_le_half]
      have hy2_abs : |y 2| ≤ 1 := by
        rw [abs_of_nonneg (by linarith only [hy2, hy3])]; linarith only [hy1, hy1_le_half]
      have hy3_abs : |y 3| ≤ 1 := by
        rw [abs_of_nonneg hy3]; linarith only [hy1, hy2, hy1_le_half]
      nlinarith only [h1, htri, hcoeff0, hy1_abs, hy2_abs, hy3_abs,
        abs_nonneg s0, abs_nonneg s1, abs_nonneg s2, abs_nonneg s3]
    have hu0_sq : u 0 ^ 2 ≤ 4 * 3200 ^ 2 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2) := by
      have h1 : |u 0| ≤ 3200 * (|s0| + |s1| + |s2| + |s3|) := by linarith only [hu0_abs]
      have h2 : (|s0| + |s1| + |s2| + |s3|) ^ 2 ≤ 4 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2) := by
        nlinarith only [sq_nonneg (|s0| - |s1|), sq_nonneg (|s0| - |s2|), sq_nonneg (|s0| - |s3|),
          sq_nonneg (|s1| - |s2|), sq_nonneg (|s1| - |s3|), sq_nonneg (|s2| - |s3|),
          sq_abs s0, sq_abs s1, sq_abs s2, sq_abs s3]
      have h3 : u 0 ^ 2 ≤ (3200 * (|s0| + |s1| + |s2| + |s3|)) ^ 2 := by
        rw [← sq_abs (u 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith only [h2, h3]
    have hu1_sq : u 1 ^ 2 ≤ 3 * (s0 ^ 2 + s1 ^ 2 + u 0 ^ 2) := by
      have : u 1 = s0 - s1 - u 0 := by linarith only [hs1_eq]
      rw [this]; nlinarith only [sq_nonneg (s0 + s1), sq_nonneg (s0 + u 0), sq_nonneg (s1 - u 0)]
    have hu2_sq : u 2 ^ 2 ≤ 3 * (s0 ^ 2 + s2 ^ 2 + u 0 ^ 2) := by
      have : u 2 = s0 - s2 - u 0 := by linarith only [hs2_eq]
      rw [this]; nlinarith only [sq_nonneg (s0 + s2), sq_nonneg (s0 + u 0), sq_nonneg (s2 - u 0)]
    have hu3_sq : u 3 ^ 2 ≤ 3 * (s0 ^ 2 + s3 ^ 2 + u 0 ^ 2) := by
      have : u 3 = s0 - s3 - u 0 := by linarith only [hs3_eq]
      rw [this]; nlinarith only [sq_nonneg (s0 + s3), sq_nonneg (s0 + u 0), sq_nonneg (s3 - u 0)]
    have hlast_nn : 0 ≤ (1 / 2 : ℝ) * s4 ^ 2 * psiCut (‖(1 / Real.sqrt 2 : ℝ) • (z4 : E4) + w‖ ^ 2) :=
      mul_nonneg (by positivity) (psiCut_nonneg _)
    linarith only [hu0_sq, hu1_sq, hu2_sq, hu3_sq, hlast_nn, sq_nonneg s0, sq_nonneg s1,
      sq_nonneg s2, sq_nonneg s3]
  · -- Case B: `|y 0 - (y 1 + y 2 + y 3)| < y 0 / 8`, so `z4` ALSO has `psiCut = 1`
    push Not at hcase
    have hsum_le : y 1 + y 2 + y 3 ≤ (9 / 8 : ℝ) * y 0 := by
      have := (abs_lt.mp hcase).1; linarith
    have hy3_le : y 3 ≤ (3 / 8 : ℝ) * y 0 := by linarith
    have hy_sq_le : ‖y‖ ^ 2 ≤ (9 / 8 : ℝ) * y 0 := by
      rw [hy_sq_eq]
      have h1 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ y 1 * (y 1 + y 2 + y 3) := by
        nlinarith only [hy1, hy2, hy3]
      have h2 : y 1 * (y 1 + y 2 + y 3) ≤ (9 / 8 : ℝ) * y 1 * y 0 := by
        nlinarith only [hsum_le, hy1, hy2, hy3]
      nlinarith only [h1, h2, hy01, hy0, hy1, hy2, hy3]
    have hnorm_z4 : ‖(1 / Real.sqrt 2 : ℝ) • (z4 : E4) + w‖ ^ 2 ≤ 1 - deltaBump := by
      have h1 : (1 / Real.sqrt 2 : ℝ) • (z4 : E4) + w = (1 / Real.sqrt 2 : ℝ) • ((z4 : E4) + y) := by
        dsimp [y]; rw [smul_add, smul_smul, one_div_mul_cancel (by positivity), one_smul]
      rw [h1, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num)]
      have hsq_z4 : ‖(z4 : E4) + y‖ ^ 2 = 2 + ‖y‖ ^ 2 - 2 * y 0 + 2 * y 3 := by
        rw [EuclideanSpace.norm_sq_eq, hy_sq_eq]
        simp [Fin.sum_univ_four, z4, Real.norm_eq_abs, sq_abs]; ring
      rw [hsq_z4]
      norm_num [deltaBump]; linarith only [hy_sq_le, hy3_le, hy0_lo]
    rw [psiCut_one_of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact hnorm_z4), mul_one]
    have hu3 : u 3 = (s4 - s3) / 2 := by linarith only [hs4_eq]
    have hu0 : u 0 = s0 - (s3 + s4) / 2 := by linarith only [hs3_eq, hu3]
    have hu1 : u 1 = (s3 + s4) / 2 - s1 := by linarith only [hs1_eq, hu0]
    have hu2 : u 2 = (s3 + s4) / 2 - s2 := by linarith only [hs2_eq, hu0]
    rw [hu0, hu1, hu2, hu3]
    have hbound : (s0 - (s3 + s4) / 2) ^ 2 + ((s3 + s4) / 2 - s1) ^ 2 +
        ((s3 + s4) / 2 - s2) ^ 2 + ((s4 - s3) / 2) ^ 2 ≤
        10 * (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2) := by
      have h0 : (s0 - (s3 + s4) / 2) ^ 2 ≤ 2 * s0 ^ 2 + s3 ^ 2 + s4 ^ 2 := by
        nlinarith only [sq_nonneg (s0 + (s3 + s4) / 2), sq_nonneg (s3 - s4)]
      have h1 : ((s3 + s4) / 2 - s1) ^ 2 ≤ 2 * s1 ^ 2 + s3 ^ 2 + s4 ^ 2 := by
        nlinarith only [sq_nonneg (s1 + (s3 + s4) / 2), sq_nonneg (s3 - s4)]
      have h2 : ((s3 + s4) / 2 - s2) ^ 2 ≤ 2 * s2 ^ 2 + s3 ^ 2 + s4 ^ 2 := by
        nlinarith only [sq_nonneg (s2 + (s3 + s4) / 2), sq_nonneg (s3 - s4)]
      have h3 : ((s4 - s3) / 2) ^ 2 ≤ s3 ^ 2 + s4 ^ 2 := by
        nlinarith only [sq_nonneg (s3 + s4), sq_nonneg s3, sq_nonneg s4]
      linarith only [h0, h1, h2, h3, sq_nonneg s0, sq_nonneg s1, sq_nonneg s2, sq_nonneg s3, sq_nonneg s4]
    linarith only [hbound, sq_nonneg s0, sq_nonneg s1, sq_nonneg s2, sq_nonneg s3, sq_nonneg s4]

/-- Uniform upper bound on `|SQuad (h0 T) w u - SQuad (h0 T) 0 u|` for `‖w‖ ≤ 1` and `T ≥ 1`. -/
private lemma SQuad_h0_global_bound {T : ℝ} (hT : 1 ≤ T) {w u : E4} (hw : ‖w‖ ≤ 1) :
    |SQuad (h0 T) w u - SQuad (h0 T) 0 u| ≤ 30000 * ‖u‖ ^ 2 := by
  have hTpos : 0 < T := by linarith
  obtain ⟨Sbox, hcard_le, hSbox_mem⟩ := exists_finset_d4_ball4
  have hh0_le2 : ∀ s : ℝ, |h0 T s| ≤ 2 := fun s => by
    unfold h0
    by_cases hs : 1 / 32 ≤ |s - 1|
    · rw [chiCut_zero_of_abs_ge hs, zero_mul, abs_zero]; norm_num
    · push Not at hs
      rw [abs_mul, abs_of_nonneg (chiCut_nonneg s)]
      have h1 : |T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2| ≤ 2 := by
        have hTinv : T⁻¹ ≤ 1 := by rw [inv_le_one₀ hTpos]; exact hT
        have hs1 : -1 / 32 ≤ s - 1 ∧ s - 1 ≤ 1 / 32 := by
          have := abs_le.mp hs.le; exact ⟨by linarith, by linarith⟩
        rw [abs_le]; constructor <;> nlinarith [inv_nonneg.mpr hTpos.le]
      calc chiCut s * |T⁻¹ - (s - 1) + 8 * (s - 1) ^ 2|
          ≤ 1 * 2 := mul_le_mul (chiCut_le_one s) h1 (abs_nonneg _) zero_le_one
        _ = 2 := one_mul 2
  have hbound_w' : ∀ w' : E4, ‖w'‖ ≤ 1 → |SQuad (h0 T) w' u| ≤ 14000 * ‖u‖ ^ 2 := by
    intro w' hw'
    have hzero_out : ∀ v : D4, v ∉ Sbox →
        ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 *
          h0 T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2) = 0 := by
      intro v hv
      by_contra hne
      apply hv
      have hlt : |‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2 - 1| < 1 / 32 := by
        by_contra hge; push Not at hge
        exact hne (by unfold h0; rw [chiCut_zero_of_abs_ge hge, zero_mul, mul_zero])
      have hnorm_sum : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ≤ 1.1 := by
        have h1 := (abs_lt.mp hlt).2
        nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w')]
      have hvn : ‖(v : E4)‖ ≤ 4 := by
        have h1 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ≤ ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ + ‖w'‖ := by
          have := norm_sub_le ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w') w'
          simpa using this
        have h2 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ≤ 2.1 := by linarith
        rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2
        have hsq2_le : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
        have h3 : ‖(v : E4)‖ ≤ 2.1 * Real.sqrt 2 := by
          rwa [one_div, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_comm] at h2
        linarith
      exact hSbox_mem v hvn
    unfold SQuad
    rw [tsum_eq_sum hzero_out]
    calc |∑ v ∈ Sbox, ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 *
          h0 T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2)|
        ≤ ∑ v ∈ Sbox, |⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 *
          h0 T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ Sbox, (2.1 * ‖u‖ ^ 2) := Finset.sum_le_sum fun v _ => by
          by_cases hs : 1 / 32 ≤ |‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2 - 1|
          · unfold h0; rw [chiCut_zero_of_abs_ge hs, zero_mul, mul_zero, abs_zero]; positivity
          · push Not at hs
            have hnorm_sq : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2 ≤ 1.05 := by
              have := (abs_lt.mp hs).2; linarith
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
            have hcs : ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 ≤
                ‖u‖ ^ 2 * ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2 := by
              have := abs_real_inner_le_norm u ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w')
              have hsq := pow_le_pow_left₀ (abs_nonneg _) this 2
              rw [sq_abs, mul_pow] at hsq; exact hsq
            calc ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 *
                  |h0 T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2)|
                ≤ (‖u‖ ^ 2 * 1.05) * 2 :=
                  mul_le_mul (by nlinarith [sq_nonneg ‖u‖]) (hh0_le2 _) (abs_nonneg _) (by positivity)
              _ = 2.1 * ‖u‖ ^ 2 := by ring
      _ = (Sbox.card : ℝ) * (2.1 * ‖u‖ ^ 2) := by simp
      _ ≤ 6561 * (2.1 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ 14000 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  have h1 := hbound_w' w hw
  have h2 := hbound_w' 0 (by norm_num)
  have htri := abs_sub (SQuad (h0 T) w u) (SQuad (h0 T) 0 u)
  nlinarith only [h1, h2, htri, sq_nonneg ‖u‖]

/-- Uniform upper bound `|SQuad (hInf T) w u - SQuad (hInf T) 0 u| ≤ B_inf_const * ‖u‖²`
for `‖w‖ ≤ 1` and `T ≥ 1`. -/
private lemma SQuad_hInf_global_bound {T : ℝ} (hT : 1 ≤ T) {w u : E4} (hw : ‖w‖ ≤ 1) :
    |SQuad (hInf T) w u - SQuad (hInf T) 0 u| ≤ B_inf_const * ‖u‖ ^ 2 := by
  have hTpos : 0 < T := by linarith
  have hbound_w' : ∀ w' : E4, ‖w'‖ ≤ 1 →
      0 ≤ SQuad (hInf T) w' u ∧ SQuad (hInf T) w' u ≤ B_inf_const * ‖u‖ ^ 2 := by
    intro w' hw'
    have hnn : ∀ v : D4, 0 ≤ ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 *
        hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2) := fun v =>
      mul_nonneg (sq_nonneg _) (mul_nonneg (chiInf_nonneg _) (by positivity))
    refine ⟨tsum_nonneg hnn, ?_⟩
    have hbase : Summable fun v : D4 => Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
      (summable_D4_poly_exp (1 / 24) (by norm_num) 0 0).congr fun v => by simp
    have hpt : ∀ v : D4,
        ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 *
          hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2) ≤
        (12 * ‖u‖ ^ 2) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
      intro v
      set z : E4 := (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'
      have hinf_le : hInf T (‖z‖ ^ 2) ≤ Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) := by
        unfold hInf
        by_cases hz : ‖z‖ ^ 2 ≤ 3 / 2
        · rw [chiInf_zero_of_abs_le (by rw [abs_of_nonneg (sq_nonneg _)]; exact hz), zero_mul]
          exact Real.exp_nonneg _
        · push Not at hz
          calc chiInf (‖z‖ ^ 2) * (Real.exp (T * (1 - ‖z‖ ^ 2)) / T)
              ≤ 1 * (Real.exp (T * (1 - ‖z‖ ^ 2)) / T) :=
                mul_le_mul_of_nonneg_right (chiInf_le_one _) (by positivity)
            _ = Real.exp (T * (1 - ‖z‖ ^ 2)) / T := one_mul _
            _ ≤ Real.exp (T * (1 - ‖z‖ ^ 2)) / 1 :=
                div_le_div_of_nonneg_left (Real.exp_nonneg _) zero_lt_one hT
            _ = Real.exp (T * (1 - ‖z‖ ^ 2)) := div_one _
            _ ≤ Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
      have hinner_le : ⟪u, z⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
        have := abs_real_inner_le_norm u z
        have hsq := pow_le_pow_left₀ (abs_nonneg _) this 2
        rw [sq_abs, mul_pow] at hsq; exact hsq
      have hze : ‖z‖ ^ 2 * Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) ≤ 6 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) := by
        have h1 : ‖z‖ ^ 2 / 6 ≤ Real.exp ((1 / 6 : ℝ) * ‖z‖ ^ 2) := by
          have := Real.add_one_le_exp ((1 / 6 : ℝ) * ‖z‖ ^ 2); linarith
        have h2 : ‖z‖ ^ 2 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) ≤ 6 := by
          rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
        have hsplit : Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) =
            Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        calc ‖z‖ ^ 2 * (Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2))
            = (‖z‖ ^ 2 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2)) * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) := by ring
          _ ≤ 6 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      have hz_v : (1 / 4 : ℝ) * ‖(v : E4)‖ ^ 2 - 1 ≤ ‖z‖ ^ 2 := by
        have h1 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ≤ ‖z‖ + ‖w'‖ := by
          have := norm_sub_le z w'
          have hsub : z - w' = (1 / Real.sqrt 2 : ℝ) • (v : E4) := by dsimp [z]; abel
          rw [hsub] at this; exact this
        have h2 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w'‖ ^ 2 := by
          nlinarith [sq_nonneg (‖z‖ - ‖w'‖), norm_nonneg ((1 / Real.sqrt 2 : ℝ) • (v : E4))]
        have h3 : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4)‖ ^ 2 = ‖(v : E4)‖ ^ 2 / 2 := by
          rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
            Real.sq_sqrt (by norm_num)]; ring
        nlinarith [sq_nonneg ‖w'‖, norm_nonneg w']
      have hexp_v : Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2) ≤ 2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
        have h1 : Real.exp (1 / 6 : ℝ) ≤ 2 := by
          have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have hpow : Real.exp (1 / 6 : ℝ) ^ 6 = Real.exp 1 := by
            rw [← Real.exp_natCast_mul]; norm_num
          by_contra hgt; push Not at hgt
          have : (2 : ℝ) ^ 6 < Real.exp (1 / 6 : ℝ) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          rw [hpow] at this; norm_num at this; linarith
        calc Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2)
            ≤ Real.exp (1 / 6 + -(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := Real.exp_add _ _
          _ ≤ 2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      calc ⟪u, z⟫_ℝ ^ 2 * hInf T (‖z‖ ^ 2)
          ≤ (‖u‖ ^ 2 * ‖z‖ ^ 2) * Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2) :=
            mul_le_mul hinner_le hinf_le (mul_nonneg (chiInf_nonneg _) (by positivity)) (by positivity)
        _ = ‖u‖ ^ 2 * (‖z‖ ^ 2 * Real.exp (-(1 / 3 : ℝ) * ‖z‖ ^ 2)) := by ring
        _ ≤ ‖u‖ ^ 2 * (6 * Real.exp (-(1 / 6 : ℝ) * ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hze (sq_nonneg _)
        _ ≤ ‖u‖ ^ 2 * (6 * (2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2))) := by gcongr
        _ = (12 * ‖u‖ ^ 2) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by ring
    have hsum_w' : Summable fun v : D4 =>
        ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w'⟫_ℝ ^ 2 *
          hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w'‖ ^ 2) :=
      Summable.of_nonneg_of_le hnn hpt (hbase.mul_left (12 * ‖u‖ ^ 2))
    calc SQuad (hInf T) w' u
        ≤ ∑' v : D4, (12 * ‖u‖ ^ 2) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
          Summable.tsum_le_tsum hpt hsum_w' (hbase.mul_left _)
      _ = (12 * ‖u‖ ^ 2) * ∑' v : D4, Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := tsum_mul_left
      _ = B_inf_const * ‖u‖ ^ 2 := by unfold B_inf_const; ring
  have h1 := hbound_w' w hw
  have h2 := hbound_w' 0 (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-- Splitting `SQuad (hAux T) w u = SQuad (h0 T) w u + SQuad (hInf T) w u + M_aux * SQuad psiCut w u`. -/
private lemma SQuad_hAux_split {T : ℝ} (hT : 1 ≤ T) (w u : E4) :
    SQuad (hAux T) w u = SQuad (h0 T) w u + SQuad (hInf T) w u + M_aux * SQuad psiCut w u := by
  have hTpos : 0 < T := by linarith
  -- All three pieces are summable because `h0`, `psiCut` have compact support and `hInf` is Schwartz
  have hsum_piece : ∀ (f : 𝓢(E4, ℂ)),
      Summable fun v : D4 => ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
        (f ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w)).re := by
    intro f
    let g : 𝓢(E4, ℂ) := SchwartzMap.smulLeftCLM ℂ
      (fun ξ : E4 => ((⟪u, ξ⟫_ℝ ^ 2 : ℝ) : ℂ)) f
    have htg : Function.HasTemperateGrowth (fun ξ : E4 => ((⟪u, ξ⟫_ℝ ^ 2 : ℝ) : ℂ)) :=
      Complex.hasTemperateGrowth_ofReal.comp ((Function.hasTemperateGrowth_inner_right u).pow 2)
    have hZ := summable_int4_norm_schwartz g (Q0Mat.toEuclideanLin w)
    have hZ2 := summable_int4_norm_schwartz g (halfConstQ + Q0Mat.toEuclideanLin w)
    -- Simply bound via `schwartz_norm_le_rpow_neg8` on `D4`
    obtain ⟨C, hC, hle⟩ := schwartz_norm_le_rpow_neg8 g
    have hD4_base : Summable fun v : D4 => C * (1 + ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖) ^ (-8 : ℝ) := by
      -- Map `v ↦ v.2.choose ∈ ℤ⁴` and compare `‖(1/√2) v + w‖` with `‖v + √2 w‖`
      let emb : D4 → (Fin 4 → ℤ) := fun v => v.2.choose
      have hinj : Function.Injective emb := fun a b h => Subtype.ext (by
        ext i; rw [a.2.choose_spec.1 i, b.2.choose_spec.1 i]
        exact congrArg (fun z : Fin 4 → ℤ => (z i : ℝ)) h)
      have hdom : Summable fun z : Fin 4 → ℤ =>
          (C * (Real.sqrt 2) ^ 8 * (1 + ‖Real.sqrt 2 • w‖) ^ 8) *
            ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) :=
        summable_int4_prod_rpow.mul_left _
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun v => ?_) (hdom.comp_injective hinj)
      have hv_eq : intVec (emb v) = (v : E4) := by
        ext i; simp [intVec, emb, (v.2.choose_spec.1 i).symm]
      have hscale : ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ =
          (1 / Real.sqrt 2 : ℝ) * ‖intVec (emb v) + Real.sqrt 2 • w‖ := by
        have h1 : (1 / Real.sqrt 2 : ℝ) • (v : E4) + w =
            (1 / Real.sqrt 2 : ℝ) • (intVec (emb v) + Real.sqrt 2 • w) := by
          rw [hv_eq, smul_add, smul_smul, one_div_mul_cancel (by positivity), one_smul]
        rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1le : 1 + ‖intVec (emb v) + Real.sqrt 2 • w‖ ≤
          Real.sqrt 2 * (1 + ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖) := by
        rw [hscale]
        have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hmul : Real.sqrt 2 * ((1 / Real.sqrt 2 : ℝ) * ‖intVec (emb v) + Real.sqrt 2 • w‖) =
            ‖intVec (emb v) + Real.sqrt 2 • w‖ := by
          rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
        nlinarith
      have hrpow : (1 + ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖) ^ (-8 : ℝ) ≤
          (Real.sqrt 2) ^ 8 * (1 + ‖intVec (emb v) + Real.sqrt 2 • w‖) ^ (-8 : ℝ) := by
        have h1 : (1 + ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖) ^ (-8 : ℝ) =
            ((1 + ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖) ^ 8)⁻¹ := by
          rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have h2 : (1 + ‖intVec (emb v) + Real.sqrt 2 • w‖) ^ (-8 : ℝ) =
            ((1 + ‖intVec (emb v) + Real.sqrt 2 • w‖) ^ 8)⁻¹ := by
          rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [h1, h2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hp8 := pow_le_pow_left₀ (by positivity) h1le 8
        rw [mul_pow] at hp8; linarith
      calc C * (1 + ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖) ^ (-8 : ℝ)
          ≤ C * ((Real.sqrt 2) ^ 8 * (1 + ‖intVec (emb v) + Real.sqrt 2 • w‖) ^ (-8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow hC
        _ ≤ C * ((Real.sqrt 2) ^ 8 * ((1 + ‖Real.sqrt 2 • w‖) ^ 8 *
              ∏ i : Fin 4, (1 + |(emb v i : ℝ)|) ^ (-2 : ℝ))) := by
            gcongr; exact one_add_norm_shift_rpow_le (emb v) (Real.sqrt 2 • w)
        _ = (C * (Real.sqrt 2) ^ 8 * (1 + ‖Real.sqrt 2 • w‖) ^ 8) *
              ∏ i : Fin 4, (1 + |(emb v i : ℝ)|) ^ (-2 : ℝ) := by ring
    refine Summable.of_norm_bounded hD4_base fun v => ?_
    have hgv : ‖g ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w)‖ ≤
        C * (1 + ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖) ^ (-8 : ℝ) := hle _
    have hre : ‖⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
        (f ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w)).re‖ ≤
        ‖g ((1 / Real.sqrt 2 : ℝ) • (v : E4) + w)‖ := by
      simp only [g, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    exact hre.trans hgv
  have hs0 : Summable fun v : D4 => ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
      h0 T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) := by
    have h := hsum_piece (((T⁻¹ : ℝ) : ℂ) • phiA_schwartz + phiB_schwartz)
    refine h.congr fun v => ?_
    congr 1
    simp only [add_apply, smul_apply, smul_eq_mul]
    change (((T⁻¹ : ℝ) : ℂ) * ((chiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) : ℝ) : ℂ) +
      ((chiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) *
        (-(‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2 - 1) +
         8 * (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2 - 1) ^ 2) : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    unfold h0; ring
  have hsInf : Summable fun v : D4 => ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
      hInf T (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) := by
    have h := hsum_piece (hInfSchwartz T hTpos)
    refine h.congr fun v => ?_
    rw [hInfSchwartz_apply, Complex.ofReal_re]
  have hsPsi : Summable fun v : D4 => ⟪u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + w⟫_ℝ ^ 2 *
      psiCut (‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + w‖ ^ 2) := by
    have h := hsum_piece phiC_schwartz
    refine h.congr fun v => ?_
    rfl
  unfold SQuad
  rw [← tsum_mul_left, ← hs0.tsum_add hsInf, ← (hs0.add hsInf).tsum_add (hsPsi.mul_left M_aux)]
  refine tsum_congr fun v => ?_
  unfold hAux; ring

/-- **Equation `(Q1)` (Appendix Q.2)**:
For every `T ≥ T₀`, `w, u : E4`, there exists `z₀ : D4` (nearest to `√2 w`) such that
`2 * ‖w - (1/√2) z₀‖² * ‖u‖² ≤ SQuad (hAux T) w u - SQuad (hAux T) 0 u`,
and `‖w - (1/√2) z₀‖ ≤ ‖w - (1/√2) z‖` for all `z : D4`. -/
theorem SQuad_hAux_lower (T : ℝ) (hT : T₀ ≤ T) (w u : E4) :
    ∃ z₀ : D4,
      (∀ z : D4, ‖w - (1 / Real.sqrt 2 : ℝ) • (z₀ : E4)‖ ≤ ‖w - (1 / Real.sqrt 2 : ℝ) • (z : E4)‖) ∧
      2 * ‖w - (1 / Real.sqrt 2 : ℝ) • (z₀ : E4)‖ ^ 2 * ‖u‖ ^ 2 ≤
        SQuad (hAux T) w u - SQuad (hAux T) 0 u := by
  have hT200 : 200 ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  obtain ⟨z₀, σ, s, hs, hmin_y, hle1_y, h01, h12, h23, h30, hsum01⟩ :=
    exists_d4_nearest_cell (Real.sqrt 2 • w)
  refine ⟨z₀, fun z => ?_, ?_⟩
  · have hscale : ∀ v : D4,
        ‖w - (1 / Real.sqrt 2 : ℝ) • (v : E4)‖ = (1 / Real.sqrt 2 : ℝ) * ‖Real.sqrt 2 • w - (v : E4)‖ := by
      intro v
      have h1 : w - (1 / Real.sqrt 2 : ℝ) • (v : E4) =
          (1 / Real.sqrt 2 : ℝ) • (Real.sqrt 2 • w - (v : E4)) := by
        rw [smul_sub, smul_smul, one_div_mul_cancel (by positivity), one_smul]
      rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hscale z₀, hscale z]
    exact mul_le_mul_of_nonneg_left (hmin_y z) (by positivity)
  · -- Shift `w` to `w₀ = w - (1/√2) z₀`, then apply signed permutation `(σ, s)`
    let w₀ : E4 := w - (1 / Real.sqrt 2 : ℝ) • (z₀ : E4)
    let w' : E4 := signedPermMapQ σ s w₀
    let u' : E4 := signedPermMapQ σ s u
    have hper : SQuad (hAux T) w u = SQuad (hAux T) w₀ u := by
      have h1 : w = w₀ + (1 / Real.sqrt 2 : ℝ) • (z₀ : E4) := by dsimp [w₀]; abel
      rw [h1, SQuad_periodic]
    have hperm_w : SQuad (hAux T) w₀ u = SQuad (hAux T) w' u' :=
      (SQuad_signedPerm (hAux T) σ s hs w₀ u).symm
    have hperm_0 : SQuad (hAux T) 0 u = SQuad (hAux T) 0 u' := by
      have h0 : signedPermMapQ σ s 0 = 0 := by ext i; simp [signedPermMapQ]
      simpa [h0] using (SQuad_signedPerm (hAux T) σ s hs 0 u).symm
    have hw'_norm : ‖w'‖ = ‖w₀‖ := signedPermMapQ_norm σ s hs w₀
    have hu'_norm : ‖u'‖ = ‖u‖ := signedPermMapQ_norm σ s hs u
    rw [hper, hperm_w, hperm_0, ← hw'_norm, ← hu'_norm]
    rw [SQuad_hAux_split hT1 w' u', SQuad_hAux_split hT1 0 u', SQuad_psi_zero u', mul_zero, add_zero]
    by_cases hsmall : ‖w'‖ ≤ 1 / 200
    · have hh0 := SQuad_h0_local_lower hTpos hsmall (u := u')
      have hhInf := SQuad_hInf_local_bound hT hsmall (u := u')
      have hpsi_nn : 0 ≤ M_aux * SQuad psiCut w' u' :=
        mul_nonneg M_aux_pos.le (SQuad_psi_nonneg w' u')
      have hinf_lb : -(1 * ‖w'‖ ^ 2 * ‖u'‖ ^ 2) ≤ SQuad (hInf T) w' u' - SQuad (hInf T) 0 u' :=
        (abs_le.mp hhInf).1
      nlinarith [sq_nonneg ‖w'‖, sq_nonneg ‖u'‖]
    · push Not at hsmall
      have hw'_sq_le : ‖w'‖ ^ 2 ≤ 1 / 2 := by
        rw [hw'_norm]
        have h1 : w₀ = (1 / Real.sqrt 2 : ℝ) • (Real.sqrt 2 • w - (z₀ : E4)) := by
          dsimp [w₀]; rw [smul_sub, smul_smul, one_div_mul_cancel (by positivity), one_smul]
        rw [h1, norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
          Real.sq_sqrt (by norm_num)]
        linarith
      have hw'_le1 : ‖w'‖ ≤ 1 := by nlinarith [norm_nonneg w']
      have hy'_eq : Real.sqrt 2 • w' = signedPermMapQ σ s (Real.sqrt 2 • w - (z₀ : E4)) := by
        dsimp [w', w₀]
        rw [← signedPermMapQ_smul, smul_sub, smul_smul, mul_one_div_cancel (by positivity), one_smul]
      have hpos_sq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hcoord_y' : ∀ i : Fin 4, signedPermMapQ σ s (Real.sqrt 2 • w - (z₀ : E4)) i =
          Real.sqrt 2 * w' i := fun i => by
        have := congrArg (fun v : E4 => v i) hy'_eq
        simpa [PiLp.smul_apply, smul_eq_mul] using this.symm
      have hw'01 : w' 0 ≥ w' 1 := by
        have h : Real.sqrt 2 * w' 0 ≥ Real.sqrt 2 * w' 1 := by
          rw [← hcoord_y' 0, ← hcoord_y' 1]; exact h01
        nlinarith
      have hw'12 : w' 1 ≥ w' 2 := by
        have h : Real.sqrt 2 * w' 1 ≥ Real.sqrt 2 * w' 2 := by
          rw [← hcoord_y' 1, ← hcoord_y' 2]; exact h12
        nlinarith
      have hw'23 : w' 2 ≥ w' 3 := by
        have h : Real.sqrt 2 * w' 2 ≥ Real.sqrt 2 * w' 3 := by
          rw [← hcoord_y' 2, ← hcoord_y' 3]; exact h23
        nlinarith
      have hw'30 : w' 3 ≥ 0 := by
        have h : Real.sqrt 2 * w' 3 ≥ 0 := by
          rw [← hcoord_y' 3]; exact h30
        nlinarith
      have hw'sum01 : Real.sqrt 2 * (w' 0 + w' 1) ≤ 1 := by
        have h : Real.sqrt 2 * w' 0 + Real.sqrt 2 * w' 1 ≤ 1 := by
          rw [← hcoord_y' 0, ← hcoord_y' 1]; exact hsum01
        linarith
      have hpsi_lb := SQuad_psi_outer_lower hsmall.le hw'01 hw'12 hw'23 hw'30 hw'sum01 (u := u')
      have hh0_b := (abs_le.mp (SQuad_h0_global_bound hT1 hw'_le1 (u := u'))).1
      have hhInf_b := (abs_le.mp (SQuad_hInf_global_bound hT1 hw'_le1 (u := u'))).1
      have hM_ge : (30000 + B_inf_const + 1) * (10 : ℝ) ^ 9 ≤ M_aux := le_max_right _ _
      have hMpsi : (30000 + B_inf_const + 1) * ‖u'‖ ^ 2 ≤ M_aux * SQuad psiCut w' u' := by
        calc (30000 + B_inf_const + 1) * ‖u'‖ ^ 2
            = ((30000 + B_inf_const + 1) * (10 : ℝ) ^ 9) * ((1 / (10 : ℝ) ^ 9) * ‖u'‖ ^ 2) := by ring
          _ ≤ M_aux * SQuad psiCut w' u' :=
              mul_le_mul hM_ge hpsi_lb (by positivity) M_aux_pos.le
      nlinarith [sq_nonneg ‖u'‖]

/-! ### Hessian Fourier multiplier, displacement symbol Poisson identity, and Parseval `(S)` -/

/-- The second directional derivative `x ↦ iteratedFDeriv ℝ 2 (fStar T) x ![u, u]`
as a complex Schwartz function, equal to `𝓕⁻ (ξ ↦ -4π² ⟨u, ξ⟩² hAux T (‖ξ‖²))`. -/
private def hessMultSchwartz (T : ℝ) (hT : 0 < T) (u : E4) : 𝓢(E4, ℂ) :=
  (((-4 * Real.pi ^ 2 : ℝ) : ℂ)) •
    SchwartzMap.smulLeftCLM ℂ (fun ξ : E4 => ((⟪u, ξ⟫_ℝ ^ 2 : ℝ) : ℂ)) (hAuxSchwartz T hT)

private lemma hessMultSchwartz_apply (T : ℝ) (hT : 0 < T) (u ξ : E4) :
    hessMultSchwartz T hT u ξ =
      (((-4 * Real.pi ^ 2 * ⟪u, ξ⟫_ℝ ^ 2 * hAux T (‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
  have htg : Function.HasTemperateGrowth (fun x : E4 => ((⟪u, x⟫_ℝ ^ 2 : ℝ) : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp ((Function.hasTemperateGrowth_inner_right u).pow 2)
  simp only [hessMultSchwartz, smul_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply htg, hAuxSchwartz_apply]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; ring

/-- Exact Fourier-multiplier identity for the Hessian of `fStar T`:
`((iteratedFDeriv ℝ 2 (fStar T) x ![u, u] : ℝ) : ℂ) = (𝓕⁻ (hessMultSchwartz T hT u)) x`. -/
private lemma fStar_iteratedFDeriv2_eq_fourierInv (T : ℝ) (hT : 0 < T) (u x : E4) :
    ((iteratedFDeriv ℝ 2 (fStar T) x ![u, u] : ℝ) : ℂ) =
      (𝓕⁻ (hessMultSchwartz T hT u)) x := by
  have hfn : (fStarSchwartz T hT : E4 → ℂ) = Complex.ofRealCLM ∘ fStar T := by
    ext y; exact fStarSchwartz_apply T hT y
  have hreal_sm : ContDiff ℝ (⊤ : ℕ∞) (fStar T) := by
    have : fStar T = (fStarSchwartzReal T hT : E4 → ℝ) := by
      ext y; exact (fStarSchwartzReal_apply T hT y).symm
    rw [this]; exact (fStarSchwartzReal T hT).smooth ⊤
  have hcomp : ((iteratedFDeriv ℝ 2 (fStar T) x ![u, u] : ℝ) : ℂ) =
      iteratedFDeriv ℝ 2 (fStarSchwartz T hT : E4 → ℂ) x ![u, u] := by
    rw [hfn]
    have h1 := Complex.ofRealCLM.iteratedFDeriv_comp_left (f := fStar T) (x := x)
      hreal_sm.contDiffAt (i := 2) (by simp)
    have h2 := congrFun (congrArg DFunLike.coe h1) ![u, u]
    simpa [ContinuousLinearMap.compContinuousMultilinearMap_coe] using h2.symm
  rw [hcomp, ← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  have hiter2 : (∂^{![u, u]} (fStarSchwartz T hT)) = ∂_{u} (∂_{u} (fStarSchwartz T hT)) := by
    ext y
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    have htail : (Fin.tail (![u, u] : Fin 2 → E4)) = ![u] := by ext i; fin_cases i; rfl
    rw [htail, LineDeriv.iteratedLineDerivOp_succ_left]
    have h0 : ∂^{Fin.tail (![u] : Fin 1 → E4)} (fStarSchwartz T hT) = fStarSchwartz T hT := rfl
    rw [h0]; rfl
  rw [hiter2]
  unfold fStarSchwartz
  rw [SchwartzMap.lineDerivOp_fourierInv_eq, SchwartzMap.lineDerivOp_fourierInv_eq]
  have hinner_eq : (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · u)
      ((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · u) (hAuxSchwartz T hT)) =
      hessMultSchwartz T hT u := by
    ext ξ
    have htg1 : Function.HasTemperateGrowth (fun y : E4 => ⟪y, u⟫_ℝ) :=
      Function.hasTemperateGrowth_inner_left u
    have htg2 : Function.HasTemperateGrowth (fun y : E4 => ((⟪u, y⟫_ℝ ^ 2 : ℝ) : ℂ)) :=
      Complex.hasTemperateGrowth_ofReal.comp ((Function.hasTemperateGrowth_inner_right u).pow 2)
    simp only [hessMultSchwartz, smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg1,
      SchwartzMap.smulLeftCLM_apply_apply htg2, smul_eq_mul, Complex.real_smul]
    have hcomm : ⟪ξ, u⟫_ℝ = ⟪u, ξ⟫_ℝ := real_inner_comm u ξ
    rw [hcomm]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (⟪u, ξ⟫_ℝ : ℂ) ^ 2 * hAuxSchwartz T hT ξ) * hI2
  rw [hinner_eq]

/-- Exact Poisson summation identity for the displacement symbol of `fStar T`:
`∑_{v ∈ D₄} (1 - cos(2π ⟨q, v⟩)) D² fStar T (v) (u, u) = 2π² (SQuad (hAux T) (Q₀ q) (Q₀ u) - SQuad (hAux T) 0 (Q₀ u))`. -/
private lemma fStar_displacement_symbol_eq (T : ℝ) (hT : 0 < T) (q u : E4) :
    (∑' v : D4, (1 - Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ)) *
      iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]) =
    2 * Real.pi ^ 2 *
      (SQuad (hAux T) (Q0Mat.toEuclideanLin q) (Q0Mat.toEuclideanLin u) -
       SQuad (hAux T) 0 (Q0Mat.toEuclideanLin u)) := by
  let H : 𝓢(E4, ℂ) := 𝓕⁻ (hessMultSchwartz T hT u)
  have hH_apply : ∀ x : E4, H x = ((iteratedFDeriv ℝ 2 (fStar T) x ![u, u] : ℝ) : ℂ) := fun x =>
    (fStar_iteratedFDeriv2_eq_fourierInv T hT u x).symm
  have hFH : 𝓕 H = hessMultSchwartz T hT u :=
    FourierTransform.fourier_fourierInv_eq (hessMultSchwartz T hT u)
  have hsum_H : Summable fun v : D4 => iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u] := by
    have h1 := summable_D4_norm_schwartz H
    refine Summable.of_norm (h1.congr fun v => ?_)
    rw [hH_apply, Complex.norm_real]
  have hsum_cos : Summable fun v : D4 =>
      Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ) * iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u] := by
    refine Summable.of_norm_bounded hsum_H.norm fun v => ?_
    rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
    calc |Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ)| * ‖iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]‖
        ≤ 1 * ‖iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]‖ :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]‖ := one_mul _
  -- Compute `∑_{v ∈ D4} cos(2π ⟨q, v⟩) H(v)` via `poisson_D4_schwartz_shift`
  have hcos_eq : ∀ q' : E4,
      (∑' v : D4, Real.cos (2 * Real.pi * ⟪q', (v : E4)⟫_ℝ) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]) =
      -(2 * Real.pi ^ 2) * SQuad (hAux T) (Q0Mat.toEuclideanLin q') (Q0Mat.toEuclideanLin u) := by
    intro q'
    have hp := poisson_D4_schwartz_shift H q'
    rw [hFH] at hp
    have hsum_c : Summable fun v : D4 =>
        Complex.exp (2 * Real.pi * Complex.I * (⟪q', (v : E4)⟫_ℝ : ℂ)) * H (v : E4) := by
      refine Summable.of_norm (Summable.of_norm_bounded (summable_D4_norm_schwartz H) fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul]
      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪q', (v : E4)⟫_ℝ : ℂ))‖ = 1 := by
        have : 2 * (Real.pi : ℂ) * Complex.I * (⟪q', (v : E4)⟫_ℝ : ℂ) =
            ((2 * Real.pi * ⟪q', (v : E4)⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    have hre_lhs : (∑' v : D4, Real.cos (2 * Real.pi * ⟪q', (v : E4)⟫_ℝ) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]) =
        (∑' v : D4, Complex.exp (2 * Real.pi * Complex.I * (⟪q', (v : E4)⟫_ℝ : ℂ)) * H (v : E4)).re := by
      rw [Complex.re_tsum hsum_c]
      refine tsum_congr fun v => ?_
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (⟪q', (v : E4)⟫_ℝ : ℂ) =
          ((2 * Real.pi * ⟪q', (v : E4)⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hH_apply, harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre_lhs, hp]
    simp_rw [hessMultSchwartz_apply]
    have hcast_rhs : ((1 / 2 : ℂ) * ∑' v : D4,
        ((-4 * Real.pi ^ 2 * ⟪u, (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'⟫_ℝ ^ 2 *
          hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'‖ ^ 2) : ℝ) : ℂ)).re =
        -(2 * Real.pi ^ 2) * ∑' v : D4,
          ⟪u, (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'⟫_ℝ ^ 2 *
            hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'‖ ^ 2) := by
      have hcast_t : (∑' v : D4,
          ((-4 * Real.pi ^ 2 * ⟪u, (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'⟫_ℝ ^ 2 *
            hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'‖ ^ 2) : ℝ) : ℂ)) =
          ((∑' v : D4,
            -4 * Real.pi ^ 2 * ⟪u, (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'⟫_ℝ ^ 2 *
              hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'‖ ^ 2) : ℝ) : ℂ) :=
        (Complex.ofReal_tsum _).symm
      rw [hcast_t]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hhalf, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hpull : (∑' v : D4,
          (-4 * Real.pi ^ 2 * ⟪u, (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'⟫_ℝ ^ 2 *
            hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'‖ ^ 2))) =
          (-4 * Real.pi ^ 2) * ∑' v : D4,
            ⟪u, (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'⟫_ℝ ^ 2 *
              hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4) - q'‖ ^ 2) := by
        rw [← tsum_mul_left]; refine tsum_congr fun v => by ring
      rw [hpull]; ring
    rw [hcast_rhs]
    congr 1
    -- Apply `Q0Mat` (symmetric orthogonal) and `v ↦ -v` to match `SQuad`
    let eNeg : D4 ≃ D4 :=
      { toFun := fun v => ⟨-(v : E4), d4_neg_mem v.2⟩
        invFun := fun v => ⟨-(v : E4), d4_neg_mem v.2⟩
        left_inv := fun v => Subtype.ext (neg_neg _)
        right_inv := fun v => Subtype.ext (neg_neg _) }
    rw [← eNeg.tsum_eq]
    unfold SQuad
    refine tsum_congr fun v => ?_
    have hQinner : ∀ a b : E4, ⟪Q0Mat.toEuclideanLin a, Q0Mat.toEuclideanLin b⟫_ℝ = ⟪a, b⟫_ℝ := by
      intro a b
      have hsym : ⟪Q0Mat.toEuclideanLin a, Q0Mat.toEuclideanLin b⟫_ℝ =
          ⟪a, Q0Mat.toEuclideanLin (Q0Mat.toEuclideanLin b)⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          toEuclideanLin_apply_coord, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : Q0Mat j i = Q0Mat i j := by
          have := congrFun (congrFun Q0Mat_symm i) j
          simpa [Matrix.transpose_apply] using this
        rw [hij]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsym, Q0Mat_invol_q]
    have hvec : Q0Mat.toEuclideanLin ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (-(v : E4)) - q') =
        -((1 / Real.sqrt 2 : ℝ) • (v : E4) + Q0Mat.toEuclideanLin q') := by
      rw [map_sub, map_smul, Q0Mat_invol_q, smul_neg]; abel
    have h1 : ⟪u, (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (-(v : E4)) - q'⟫_ℝ =
        -⟪Q0Mat.toEuclideanLin u, (1 / Real.sqrt 2 : ℝ) • (v : E4) + Q0Mat.toEuclideanLin q'⟫_ℝ := by
      rw [← hQinner u _, hvec, inner_neg_right]
    have h2 : ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (-(v : E4)) - q'‖ ^ 2 =
        ‖(1 / Real.sqrt 2 : ℝ) • (v : E4) + Q0Mat.toEuclideanLin q'‖ ^ 2 := by
      rw [← Q0Mat_norm_sq_q, hvec, norm_neg]
    change ⟪u, (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (-(v : E4)) - q'⟫_ℝ ^ 2 *
        hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (-(v : E4)) - q'‖ ^ 2) = _
    rw [h1, neg_sq, h2]
  have hsplit : (∑' v : D4, (1 - Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ)) *
      iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]) =
      (∑' v : D4, Real.cos (2 * Real.pi * ⟪(0 : E4), (v : E4)⟫_ℝ) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]) -
      (∑' v : D4, Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u]) := by
    have hrew : ∀ v : D4,
        (1 - Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ)) *
          iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u] =
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u] -
          Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ) *
            iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u] := fun v => by ring
    simp_rw [hrew]
    rw [hsum_H.tsum_sub hsum_cos]
    congr 1; refine tsum_congr fun v => by simp
  rw [hsplit, hcos_eq 0, hcos_eq q, map_zero]
  ring

/-- Pointwise spectral comparison for the displacement symbol of `fStar T` (`κ_* = 1 / 12`):
`(1 / 12) * (∑ r ∈ d4Shell 1, 2 * (1 - cos(2π ⟨q, r⟩))) * ‖u‖² ≤ ∑_{v ∈ D₄} (1 - cos(2π ⟨q, v⟩)) D² fStar T (v) (u, u)`. -/
lemma fStar_displacement_symbol_lower (T : ℝ) (hT : T₀ ≤ T) (q u : E4) :
    (1 / 12 : ℝ) * (∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪q, r⟫_ℝ))) * ‖u‖ ^ 2 ≤
      ∑' v : D4, (1 - Real.cos (2 * Real.pi * ⟪q, (v : E4)⟫_ℝ)) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![u, u] := by
  have : Countable D4 := countable_D4
  have hTpos : 0 < T := lt_of_lt_of_le T0_pos hT
  rw [fStar_displacement_symbol_eq T hTpos q u]
  let w : E4 := Q0Mat.toEuclideanLin q
  let u' : E4 := Q0Mat.toEuclideanLin u
  obtain ⟨z₀, _, hQ1⟩ := SQuad_hAux_lower T hT w u'
  have hu'_sq : ‖u'‖ ^ 2 = ‖u‖ ^ 2 := Q0Mat_norm_sq_q u
  rw [hu'_sq] at hQ1
  -- Shift `q` by `ξ₀ = (1/√2) Q0Mat z₀ ∈ D₄*` without changing `cos (2π ⟨q, r⟩)`
  let ξ₀ : E4 := (1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (z₀ : E4)
  have hq_shift_norm : ‖q - ξ₀‖ ^ 2 = ‖w - (1 / Real.sqrt 2 : ℝ) • (z₀ : E4)‖ ^ 2 := by
    rw [← Q0Mat_norm_sq_q (q - ξ₀)]
    have h1 : Q0Mat.toEuclideanLin (q - ξ₀) = w - (1 / Real.sqrt 2 : ℝ) • (z₀ : E4) := by
      dsimp [w, ξ₀]; rw [map_sub, map_smul, Q0Mat_invol_q]
    rw [h1]
  have hcos_inv : ∀ r ∈ d4Shell 1,
      Real.cos (2 * Real.pi * ⟪q, r⟫_ℝ) = Real.cos (2 * Real.pi * ⟪q - ξ₀, r⟫_ℝ) := by
    intro r hr
    have hrD4 : r ∈ D4 := (mem_d4Shell_iff.mp hr).1
    -- `ξ₀ ∈ ℤ⁴ ∪ (ℤ⁴ + 1/2)` and `r ∈ D₄`, so `⟪ξ₀, r⟫ ∈ ℤ`
    have hint : ∃ k : ℤ, ⟪ξ₀, r⟫_ℝ = (k : ℝ) := by
      rcases hrD4 with ⟨zr, hzr, hrev⟩
      have hξ_eq : ∃ s : (Fin 4 → ℤ) ⊕ (Fin 4 → ℤ), d4EquivSumQ s = z₀ :=
        ⟨d4EquivSumQ.symm z₀, d4EquivSumQ.apply_symm_apply z₀⟩
      rcases hξ_eq with ⟨s, hs⟩
      cases s with
      | inl m =>
        have hξ : ξ₀ = intVec m := by dsimp [ξ₀]; rw [← hs, dual_d4EquivSumQ_inl]
        refine ⟨∑ i : Fin 4, m i * zr i, ?_⟩
        rw [hξ, EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, intVec, hzr, mul_comm]
      | inr m =>
        have hξ : ξ₀ = halfVecQ m := by dsimp [ξ₀]; rw [← hs, dual_d4EquivSumQ_inr]
        rcases hrev with ⟨K, hK⟩
        refine ⟨(∑ i : Fin 4, m i * zr i) + K, ?_⟩
        rw [hξ, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, halfVecQ, WithLp.ofLp_toLp, hzr]
        have hsum_r : ∑ i : Fin 4, (zr i : ℝ) = 2 * (K : ℝ) := by
          have : (∑ i : Fin 4, zr i : ℤ) = K + K := hK
          have hcast : ((∑ i : Fin 4, zr i : ℤ) : ℝ) = ((K + K : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        have hexp : ∑ i : Fin 4, (zr i : ℝ) * ((m i : ℝ) + 1 / 2) =
            (∑ i : Fin 4, (m i : ℝ) * (zr i : ℝ)) + (1 / 2 : ℝ) * ∑ i : Fin 4, (zr i : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hexp, hsum_r]; push_cast; ring
    rcases hint with ⟨k, hk⟩
    have harg : 2 * Real.pi * ⟪q, r⟫_ℝ = 2 * Real.pi * ⟪q - ξ₀, r⟫_ℝ + (k : ℝ) * (2 * Real.pi) := by
      rw [inner_sub_left, hk]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  -- Bound `∑ r ∈ d4Shell 1, 2 * (1 - cos(2π ⟨q - ξ₀, r⟩)) ≤ 48 π² ‖q - ξ₀‖²`
  have hcos_le : ∀ t : ℝ, 1 - Real.cos t ≤ t ^ 2 / 2 := fun t => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith
  have hroot_ub : ∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪q, r⟫_ℝ)) ≤
      48 * Real.pi ^ 2 * ‖q - ξ₀‖ ^ 2 := by
    calc ∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪q, r⟫_ℝ))
        = ∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪q - ξ₀, r⟫_ℝ)) :=
          Finset.sum_congr rfl fun r hr => by rw [hcos_inv r hr]
      _ ≤ ∑ r ∈ d4Shell 1, (2 * Real.pi * ⟪q - ξ₀, r⟫_ℝ) ^ 2 :=
          Finset.sum_le_sum fun r _ => by linarith [hcos_le (2 * Real.pi * ⟪q - ξ₀, r⟫_ℝ)]
      _ = 4 * Real.pi ^ 2 * ∑ r ∈ d4Shell 1, ⟪q - ξ₀, r⟫_ℝ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = 4 * Real.pi ^ 2 * (12 * ‖q - ξ₀‖ ^ 2) := by
          congr 1
          have hmat := sum_d4Shell1_outerSq
          have h1 : ∑ r ∈ d4Shell 1, ⟪q - ξ₀, r⟫_ℝ ^ 2 =
              ∑ i : Fin 4, ∑ j : Fin 4, (q - ξ₀) i * (q - ξ₀) j * (∑ r ∈ d4Shell 1, outerSq r) i j := by
            have hexp : ∀ r : E4, ⟪q - ξ₀, r⟫_ℝ ^ 2 =
                ∑ i : Fin 4, ∑ j : Fin 4, (q - ξ₀) i * (q - ξ₀) j * outerSq r i j := fun r => by
              rw [sq, EuclideanSpace.inner_eq_star_dotProduct]
              simp only [star_trivial, dotProduct, outerSq, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            simp_rw [hexp]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.sum_apply, Finset.mul_sum]
          rw [h1, hmat]
          simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]; ring
      _ = 48 * Real.pi ^ 2 * ‖q - ξ₀‖ ^ 2 := by ring
  calc (1 / 12 : ℝ) * (∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪q, r⟫_ℝ))) * ‖u‖ ^ 2
      ≤ (1 / 12 : ℝ) * (48 * Real.pi ^ 2 * ‖q - ξ₀‖ ^ 2) * ‖u‖ ^ 2 := by gcongr
    _ = 2 * Real.pi ^ 2 * (2 * ‖w - (1 / Real.sqrt 2 : ℝ) • (z₀ : E4)‖ ^ 2 * ‖u‖ ^ 2) := by
        rw [hq_shift_norm]; ring
    _ ≤ 2 * Real.pi ^ 2 * (SQuad (hAux T) w u' - SQuad (hAux T) 0 u') :=
        mul_le_mul_of_nonneg_left hQ1 (by positivity)

/-- Basis equivalence `ℤ⁴ ≃ D₄` via the standard `D₄` basis matrix
`B = !![1, 1, 0, 0; 1, -1, 1, 0; 0, 0, 1, 1; 0, 0, 0, 1]` and its dual `(B⁻¹)ᵀ`. -/
private def d4BasisMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0;
     1, -1, 1, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

private def d4BasisInvT : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1 / 2, 0, 0;
     1 / 2, -1 / 2, 0, 0;
     -1 / 2, 1 / 2, 1, 0;
     1 / 2, -1 / 2, -1, 1]

private lemma d4Basis_dual_inner (θ : Fin 4 → ℝ) (n : Fin 4 → ℤ) :
    ⟪d4BasisInvT.toEuclideanLin (WithLp.toLp 2 θ),
      d4BasisMat.toEuclideanLin (intVec n)⟫_ℝ = ∑ i : Fin 4, θ i * (n i : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, d4BasisMat, d4BasisInvT, intVec, Fin.sum_univ_four, WithLp.ofLp_toLp]
  ring

private def d4BasisFun (n : Fin 4 → ℤ) : D4 :=
  ⟨d4BasisMat.toEuclideanLin (intVec n), by
    refine ⟨![n 0 + n 1, n 0 - n 1 + n 2, n 2 + n 3, n 3], ?_, ⟨n 0 + n 2 + n 3, ?_⟩⟩
    · intro i
      fin_cases i
      · simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
      · simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]; ring
      · simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
      · simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
    · simp [Fin.sum_univ_four]; ring⟩

private def d4BasisEquiv : (Fin 4 → ℤ) ≃ D4 where
  toFun := d4BasisFun
  invFun v :=
    let z := v.2.choose
    ![(z 0 + z 1 - z 2 + z 3) / 2, (z 0 - z 1 + z 2 - z 3) / 2, z 2 - z 3, z 3]
  left_inv n := by
    dsimp only
    set v := d4BasisFun n
    set z := v.2.choose
    have hz := v.2.choose_spec.1
    have hz0 : z 0 = n 0 + n 1 := by
      have h : (z 0 : ℝ) = ((n 0 + n 1 : ℤ) : ℝ) := by
        rw [← hz 0]; change (d4BasisMat.toEuclideanLin (intVec n)) 0 = _
        simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
      exact_mod_cast h
    have hz1 : z 1 = n 0 - n 1 + n 2 := by
      have h : (z 1 : ℝ) = ((n 0 - n 1 + n 2 : ℤ) : ℝ) := by
        rw [← hz 1]; change (d4BasisMat.toEuclideanLin (intVec n)) 1 = _
        simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]; ring
      exact_mod_cast h
    have hz2 : z 2 = n 2 + n 3 := by
      have h : (z 2 : ℝ) = ((n 2 + n 3 : ℤ) : ℝ) := by
        rw [← hz 2]; change (d4BasisMat.toEuclideanLin (intVec n)) 2 = _
        simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
      exact_mod_cast h
    have hz3 : z 3 = n 3 := by
      have h : (z 3 : ℝ) = (n 3 : ℝ) := by
        rw [← hz 3]; change (d4BasisMat.toEuclideanLin (intVec n)) 3 = _
        simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
      exact_mod_cast h
    ext i; fin_cases i <;> simp [hz0, hz1, hz2, hz3] <;> omega
  right_inv v := by
    dsimp only
    set z := v.2.choose
    have hz := v.2.choose_spec.1
    have hev : Even (z 0 + z 1 + z 2 + z 3) := by
      simpa [Fin.sum_univ_four, add_assoc] using v.2.choose_spec.2
    rcases hev with ⟨K, hK⟩
    have h0 : (z 0 + z 1 - z 2 + z 3) / 2 + (z 0 - z 1 + z 2 - z 3) / 2 = z 0 := by omega
    have h1 : (z 0 + z 1 - z 2 + z 3) / 2 - (z 0 - z 1 + z 2 - z 3) / 2 + (z 2 - z 3) = z 1 := by omega
    have h2 : (z 2 - z 3) + z 3 = z 2 := by omega
    apply Subtype.ext; ext i; rw [hz i]
    fin_cases i
    · change (d4BasisMat.toEuclideanLin _) 0 = (z 0 : ℝ)
      simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
      have h0' : (((z 0 + z 1 - z 2 + z 3) / 2 + (z 0 - z 1 + z 2 - z 3) / 2 : ℤ) : ℝ) = (z 0 : ℝ) := by
        exact_mod_cast h0
      push_cast at h0'; linarith
    · change (d4BasisMat.toEuclideanLin _) 1 = (z 1 : ℝ)
      simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
      have h1' : (((z 0 + z 1 - z 2 + z 3) / 2 - (z 0 - z 1 + z 2 - z 3) / 2 + (z 2 - z 3) : ℤ) : ℝ) = (z 1 : ℝ) := by
        exact_mod_cast h1
      push_cast at h1'; linarith
    · change (d4BasisMat.toEuclideanLin _) 2 = (z 2 : ℝ)
      simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]
    · change (d4BasisMat.toEuclideanLin _) 3 = (z 3 : ℝ)
      simp [d4BasisMat, intVec, Matrix.vecHead, Matrix.vecTail]

/-- 4D orthogonality of Fourier characters on `[0, 1]⁴`:
`∫_{θ ∈ [0,1]⁴} exp (2πi ∑_k θ_k m_k) dθ = if m = 0 then 1 else 0`. -/
private lemma integral_unitCube4_exp_int (m : Fin 4 → ℤ) :
    (∫ θ : Fin 4 → ℝ in Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1),
      Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin 4, θ i * (m i : ℝ) : ℝ))) =
    if m = 0 then 1 else 0 := by
  have h1d : ∀ k : ℤ,
      (∫ t : ℝ in Set.Ioc (0 : ℝ) 1,
        Complex.exp (2 * Real.pi * Complex.I * ((t * (k : ℝ) : ℝ) : ℂ))) =
      if k = 0 then 1 else 0 := by
    intro k
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    by_cases hk : k = 0
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
      have hc : c ≠ 0 := by
        dsimp [c]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
          Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
            (Complex.exp (2 * Real.pi * Complex.I * ((t * (k : ℝ) : ℝ) : ℂ))) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
        have h2 := (h1.cexp).div_const c
        convert h2 using 1
        · rw [mul_div_cancel_right₀ _ hc]; congr 1; dsimp [c]; push_cast; ring
      have hint : IntervalIntegrable
          (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((t * (k : ℝ) : ℝ) : ℂ))) volume 0 1 :=
        (Continuous.cexp (by fun_prop)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have hexp1 : Complex.exp c = 1 := by
        have : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, sub_self]
  have hprod : (fun θ : Fin 4 → ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin 4, θ i * (m i : ℝ) : ℝ))) =
      fun θ => ∏ i : Fin 4, Complex.exp (2 * Real.pi * Complex.I * ((θ i * (m i : ℝ) : ℝ) : ℂ)) := by
    ext θ
    rw [← Complex.exp_sum]
    congr 1; push_cast; rw [Finset.mul_sum]
  rw [hprod, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
  have hind_prod : (Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1)).indicator
      (fun θ : Fin 4 → ℝ => ∏ i : Fin 4, Complex.exp (2 * Real.pi * Complex.I * ((θ i * (m i : ℝ) : ℝ) : ℂ))) =
      fun θ => ∏ i : Fin 4, (Set.Ioc (0 : ℝ) 1).indicator
        (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((t * (m i : ℝ) : ℝ) : ℂ))) (θ i) := by
    ext θ
    by_cases hθ : θ ∈ Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1)
    · rw [Set.indicator_of_mem hθ]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hθ i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hθ]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hθ
      rcases hθ with ⟨i, hi⟩
      symm
      have hi0 : (Set.Ioc (0 : ℝ) 1).indicator
          (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((t * (m i : ℝ) : ℝ) : ℂ))) (θ i) = (0 : ℂ) :=
        Set.indicator_of_notMem hi _
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
  rw [hind_prod, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have h1d_ind : ∀ i : Fin 4,
      (∫ t : ℝ, (Set.Ioc (0 : ℝ) 1).indicator
        (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((s * (m i : ℝ) : ℝ) : ℂ))) t) =
      if m i = 0 then (1 : ℂ) else (0 : ℂ) := fun i => by
    rw [MeasureTheory.integral_indicator (μ := (volume : Measure ℝ)) measurableSet_Ioc]; exact h1d (m i)
  simp_rw [h1d_ind]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hex : ∃ i : Fin 4, m i ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Parseval identity on `[0, 1]⁴` for any finitely supported `g : D4 → E4`, any shift `v : D4`,
and any symmetric bilinear form `M : E4 → E4 → ℝ`:
`∑' x : D4, M (g (x + v) - g x) (g (x + v) - g x) = ∫_{θ ∈ [0,1]⁴} 2 (1 - cos(2π ⟨q(θ), v⟩)) * (M (Re ĝ(θ)) (Re ĝ(θ)) + M (Im ĝ(θ)) (Im ĝ(θ))) dθ`. -/
private lemma parseval_D4_bilin (g : D4 → E4) (hg : g.support.Finite) (v : D4)
    (M : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ) (hMsym : ∀ a b : E4, M a b = M b a) :
    (∑' x : D4, M (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)
        (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)) =
      ∫ θ : Fin 4 → ℝ in Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1),
        (2 * (1 - Real.cos (2 * Real.pi * ⟪d4BasisInvT.toEuclideanLin (WithLp.toLp 2 θ), (v : E4)⟫_ℝ))) *
          (let gRe : E4 := ∑ x ∈ hg.toFinset,
              Real.cos (2 * Real.pi * ⟪d4BasisInvT.toEuclideanLin (WithLp.toLp 2 θ), (x : E4)⟫_ℝ) • g x
           let gIm : E4 := ∑ x ∈ hg.toFinset,
              (-Real.sin (2 * Real.pi * ⟪d4BasisInvT.toEuclideanLin (WithLp.toLp 2 θ), (x : E4)⟫_ℝ)) • g x
           M gRe gRe + M gIm gIm) := by
  let S : Finset D4 := hg.toFinset
  let Q : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1)
  let qθ : (Fin 4 → ℝ) → E4 := fun θ => d4BasisInvT.toEuclideanLin (WithLp.toLp 2 θ)
  have hg_zero : ∀ x : D4, x ∉ S → g x = 0 := fun x hx => by
    by_contra hne; exact hx (hg.mem_toFinset.mpr hne)
  -- Expand the RHS integrand in terms of `∑_{x,y ∈ S} cos(2π ⟨q(θ), x - y⟩) M (g x) (g y)`
  have hrhs_integrand : ∀ θ : Fin 4 → ℝ,
      let gRe : E4 := ∑ x ∈ S, Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ) • g x
      let gIm : E4 := ∑ x ∈ S, (-Real.sin (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ)) • g x
      (2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ))) * (M gRe gRe + M gIm gIm) =
      ∑ x ∈ S, ∑ y ∈ S,
        (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
         Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
         Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ)) * M (g x) (g y) := by
    intro θ gRe gIm
    have hbilin : M gRe gRe + M gIm gIm =
        ∑ x ∈ S, ∑ y ∈ S, Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) * M (g x) (g y) := by
      have h1 : M gRe gRe = ∑ x ∈ S, ∑ y ∈ S,
          (Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ) *
            Real.cos (2 * Real.pi * ⟪qθ θ, (y : E4)⟫_ℝ)) * M (g x) (g y) := by
        dsimp [gRe]
        rw [map_sum M, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_smul, smul_eq_mul, smul_eq_mul]; ring
      have h2 : M gIm gIm = ∑ x ∈ S, ∑ y ∈ S,
          (Real.sin (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ) *
            Real.sin (2 * Real.pi * ⟪qθ θ, (y : E4)⟫_ℝ)) * M (g x) (g y) := by
        dsimp [gIm]
        rw [map_sum M, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [inner_sub_right, mul_sub, Real.cos_sub]
      ring
    rw [hbilin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have htrig : 2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)) *
        Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) =
        2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
        Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
        Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ) := by
      have ha : 2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ =
          2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ + 2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ := by
        rw [inner_add_right]; ring
      have hb : 2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ =
          2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ - 2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ := by
        rw [inner_sub_right]; ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    rw [← mul_assoc, htrig]
  -- Integral of `cos (2π ⟨q(θ), z⟩)` over `[0, 1]⁴` for any `z : D4` is `if z = 0 then 1 else 0`
  have hint_cos_D4 : ∀ z : D4,
      (∫ θ in Q, Real.cos (2 * Real.pi * ⟪qθ θ, (z : E4)⟫_ℝ)) =
      if (z : E4) = 0 then 1 else 0 := by
    intro z
    set m : Fin 4 → ℤ := d4BasisEquiv.symm z
    have hz_eq : (z : E4) = d4BasisMat.toEuclideanLin (intVec m) := by
      have h1 : d4BasisEquiv m = z := d4BasisEquiv.apply_symm_apply z
      have h2 : (d4BasisEquiv m : E4) = (z : E4) := congrArg (fun v : D4 => (v : E4)) h1
      simpa [d4BasisEquiv, d4BasisFun] using h2.symm
    have hinner : ∀ θ : Fin 4 → ℝ, ⟪qθ θ, (z : E4)⟫_ℝ = ∑ i : Fin 4, θ i * (m i : ℝ) := fun θ => by
      dsimp [qθ]; rw [hz_eq]; exact d4Basis_dual_inner θ m
    have hint_c := integral_unitCube4_exp_int m
    have hre : (∫ θ in Q, Real.cos (2 * Real.pi * ⟪qθ θ, (z : E4)⟫_ℝ)) =
        (∫ θ in Q, Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin 4, θ i * (m i : ℝ) : ℝ))).re := by
      have hcont_c : IntegrableOn (fun θ : Fin 4 → ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin 4, θ i * (m i : ℝ) : ℝ))) Q := by
        have hcomp : IsCompact (Set.Icc (0 : Fin 4 → ℝ) (fun _ => 1)) := isCompact_Icc
        refine ((Continuous.cexp (by fun_prop)).continuousOn.integrableOn_compact hcomp).mono_set ?_
        intro θ hθ
        exact ⟨fun i => (hθ i (Set.mem_univ i)).1.le, fun i => (hθ i (Set.mem_univ i)).2⟩
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hcont_c]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun θ _ => ?_
      rw [hinner θ, Complex.reCLM_apply]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin 4, θ i * (m i : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * ∑ i : Fin 4, θ i * (m i : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [hre, hint_c]
    have hm0_iff : m = 0 ↔ (z : E4) = 0 := by
      constructor
      · intro hm0; rw [hz_eq, hm0]
        have : intVec (0 : Fin 4 → ℤ) = 0 := by ext i; simp [intVec]
        rw [this, map_zero]
      · intro hz0
        have h1 : z = d4BasisEquiv 0 := Subtype.ext (by
          rw [hz0]; dsimp [d4BasisEquiv, d4BasisFun]
          have : intVec (0 : Fin 4 → ℤ) = 0 := by ext i; simp [intVec]
          rw [this, map_zero])
        simpa [m] using congrArg d4BasisEquiv.symm h1
    by_cases hm : m = 0
    · have hz0 : (z : E4) = 0 := hm0_iff.mp hm
      simp only [hm, hz0, ite_true, Complex.one_re]
    · have hz0 : (z : E4) ≠ 0 := mt hm0_iff.mpr hm
      simp only [hm, hz0, ite_false, Complex.zero_re]
  -- Evaluate the RHS integral
  have hQ_eq : (∫ θ in Q,
      (2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ))) *
        (let gRe : E4 := ∑ x ∈ S, Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ) • g x
         let gIm : E4 := ∑ x ∈ S, (-Real.sin (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ)) • g x
         M gRe gRe + M gIm gIm)) =
      ∫ θ in Q, ∑ x ∈ S, ∑ y ∈ S,
        (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
         Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
         Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ)) * M (g x) (g y) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun θ _ => hrhs_integrand θ
  rw [hQ_eq]
  have hint_term : ∀ x y : D4, IntegrableOn (fun θ : Fin 4 → ℝ =>
      (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
       Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
       Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ)) * M (g x) (g y)) Q := by
    intro x y
    have hcont : Continuous (fun θ : Fin 4 → ℝ =>
        (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
         Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
         Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ)) * M (g x) (g y)) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := fun _ => 1))).mono_set
      fun θ hθ => ⟨fun i => (hθ i (Set.mem_univ i)).1.le, fun i => (hθ i (Set.mem_univ i)).2⟩
  have hQ_int_sum : ∀ (A : Finset D4) (f : D4 → (Fin 4 → ℝ) → ℝ),
      (∀ a ∈ A, IntegrableOn (f a) Q) →
      (∫ θ in Q, ∑ a ∈ A, f a θ) = ∑ a ∈ A, ∫ θ in Q, f a θ := fun A f hf =>
    integral_finsetSum A hf
  rw [hQ_int_sum S _ (fun x _ => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      have heq : (fun θ => ∑ y ∈ insert a t,
          (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
           Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
           Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ)) * M (g x) (g y)) =
          fun θ =>
            (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (a : E4)⟫_ℝ) -
             Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (a : E4) + (v : E4)⟫_ℝ) -
             Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (a : E4) - (v : E4)⟫_ℝ)) * M (g x) (g a) +
            ∑ y ∈ t,
              (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
               Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
               Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ)) * M (g x) (g y) := by
        ext θ; exact Finset.sum_insert ha
      rw [heq]; exact (hint_term x a).add ih)]
  have hinner_eval : ∀ x ∈ S, (∫ θ in Q, ∑ y ∈ S,
      (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
       Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
       Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ)) * M (g x) (g y)) =
      2 * M (g x) (g x) -
        M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) -
        M (g x) (g ⟨(x : E4) - (v : E4), d4_sub_mem x.2 v.2⟩) := by
    intro x hx
    rw [hQ_int_sum S _ (fun y _ => hint_term x y)]
    have hcos_int : ∀ z : D4, IntegrableOn (fun θ : Fin 4 → ℝ =>
        Real.cos (2 * Real.pi * ⟪qθ θ, (z : E4)⟫_ℝ)) Q := fun z =>
      ((by fun_prop : Continuous fun θ : Fin 4 → ℝ =>
        Real.cos (2 * Real.pi * ⟪qθ θ, (z : E4)⟫_ℝ)).continuousOn.integrableOn_compact
          (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := fun _ => 1))).mono_set fun θ hθ =>
        ⟨fun i => (hθ i (Set.mem_univ i)).1.le, fun i => (hθ i (Set.mem_univ i)).2⟩
    have heval_y : ∀ y : D4,
        (∫ θ in Q,
          (2 * Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4)⟫_ℝ) -
           Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) + (v : E4)⟫_ℝ) -
           Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4) - (y : E4) - (v : E4)⟫_ℝ)) * M (g x) (g y)) =
        (if y = x then 2 * M (g x) (g y) else 0) -
        (if y = ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ then M (g x) (g y) else 0) -
        (if y = ⟨(x : E4) - (v : E4), d4_sub_mem x.2 v.2⟩ then M (g x) (g y) else 0) := by
      intro y
      let zA : D4 := ⟨(x : E4) - (y : E4), d4_sub_mem x.2 y.2⟩
      let zB : D4 := ⟨(x : E4) - (y : E4) + (v : E4), d4_add_mem (d4_sub_mem x.2 y.2) v.2⟩
      let zC : D4 := ⟨(x : E4) - (y : E4) - (v : E4), d4_sub_mem (d4_sub_mem x.2 y.2) v.2⟩
      rw [integral_mul_const]
      have hsplit_int :
          (∫ θ in Q,
            2 * Real.cos (2 * Real.pi * ⟪qθ θ, (zA : E4)⟫_ℝ) -
            Real.cos (2 * Real.pi * ⟪qθ θ, (zB : E4)⟫_ℝ) -
            Real.cos (2 * Real.pi * ⟪qθ θ, (zC : E4)⟫_ℝ)) =
          2 * (∫ θ in Q, Real.cos (2 * Real.pi * ⟪qθ θ, (zA : E4)⟫_ℝ)) -
          (∫ θ in Q, Real.cos (2 * Real.pi * ⟪qθ θ, (zB : E4)⟫_ℝ)) -
          (∫ θ in Q, Real.cos (2 * Real.pi * ⟪qθ θ, (zC : E4)⟫_ℝ)) := by
        have h1 := integral_sub (((hcos_int zA).const_mul 2).sub (hcos_int zB)) (hcos_int zC)
        have h2 := integral_sub ((hcos_int zA).const_mul 2) (hcos_int zB)
        have h3 := integral_const_mul (μ := volume.restrict Q) 2
          (fun θ => Real.cos (2 * Real.pi * ⟪qθ θ, (zA : E4)⟫_ℝ))
        dsimp only [Pi.sub_apply] at h1 h2
        linarith only [h1, h2, h3]
      change (∫ θ in Q,
            2 * Real.cos (2 * Real.pi * ⟪qθ θ, (zA : E4)⟫_ℝ) -
            Real.cos (2 * Real.pi * ⟪qθ θ, (zB : E4)⟫_ℝ) -
            Real.cos (2 * Real.pi * ⟪qθ θ, (zC : E4)⟫_ℝ)) * M (g x) (g y) = _
      rw [hsplit_int, hint_cos_D4 zA, hint_cos_D4 zB, hint_cos_D4 zC]
      have hA : (zA : E4) = 0 ↔ y = x := by
        constructor
        · intro h; exact Subtype.ext (sub_eq_zero.mp h).symm
        · intro h; subst h; exact sub_self _
      have hB : (zB : E4) = 0 ↔ y = ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ := by
        constructor
        · intro h; apply Subtype.ext; change (y : E4) = (x : E4) + (v : E4)
          change (x : E4) - (y : E4) + (v : E4) = 0 at h
          have : (x : E4) + (v : E4) - (y : E4) = 0 := by rw [← h]; abel
          exact (sub_eq_zero.mp this).symm
        · intro h; dsimp [zB]; rw [h]; change (x : E4) - ((x : E4) + (v : E4)) + (v : E4) = 0; abel
      have hC : (zC : E4) = 0 ↔ y = ⟨(x : E4) - (v : E4), d4_sub_mem x.2 v.2⟩ := by
        constructor
        · intro h; apply Subtype.ext; change (y : E4) = (x : E4) - (v : E4)
          change (x : E4) - (y : E4) - (v : E4) = 0 at h
          have : (x : E4) - (v : E4) - (y : E4) = 0 := by rw [← h]; abel
          exact (sub_eq_zero.mp this).symm
        · intro h; dsimp [zC]; rw [h]; change (x : E4) - ((x : E4) - (v : E4)) - (v : E4) = 0; abel
      simp only [hA, hB, hC]
      split_ifs <;> ring
    simp only [heval_y, Finset.sum_sub_distrib, Finset.sum_ite_eq', hx, ↓reduceIte]
    have h1 : (if ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ ∈ S then
        M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) else 0) =
        M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) := by
      split_ifs with hmem
      · rfl
      · rw [hg_zero _ hmem, map_zero]
    have h2 : (if ⟨(x : E4) - (v : E4), d4_sub_mem x.2 v.2⟩ ∈ S then
        M (g x) (g ⟨(x : E4) - (v : E4), d4_sub_mem x.2 v.2⟩) else 0) =
        M (g x) (g ⟨(x : E4) - (v : E4), d4_sub_mem x.2 v.2⟩) := by
      split_ifs with hmem
      · rfl
      · rw [hg_zero _ hmem, map_zero]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hinner_eval]
  -- Now expand the LHS `∑' x : D4, M (g (x + v) - g x) (g (x + v) - g x)`
  let Sbig : Finset D4 := S ∪ S.image (fun x : D4 => ⟨(x : E4) - (v : E4), d4_sub_mem x.2 v.2⟩)
  have hlhs_fin : (∑' x : D4, M (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)
      (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)) =
      ∑ x ∈ Sbig, M (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)
        (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x) := by
    refine tsum_eq_sum fun x hx => ?_
    have hx1 : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
    have hx2 : ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ ∉ S := fun h => by
      apply hx
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩, h, ?_⟩)
      exact Subtype.ext (add_sub_cancel_right _ _)
    rw [hg_zero _ hx1, hg_zero _ hx2, sub_self, map_zero]
  rw [hlhs_fin]
  have hexp_lhs : ∀ x : D4,
      M (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)
        (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x) =
      M (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) +
        M (g x) (g x) - 2 * M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) := by
    intro x
    simp only [map_sub, LinearMap.sub_apply]
    rw [hMsym (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) (g x)]
    ring
  simp_rw [hexp_lhs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Compare each of the 3 sums over `Sbig` vs `S`
  have hsum_sq1 : ∑ x ∈ Sbig, M (g x) (g x) = ∑ x ∈ S, M (g x) (g x) := by
    refine (Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_).symm
    rw [hg_zero _ hx, map_zero]
  have hsum_sq2 : ∑ x ∈ Sbig,
      M (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) =
      ∑ x ∈ S, M (g x) (g x) := by
    let shiftSub : D4 → D4 := fun y => ⟨(y : E4) - (v : E4), d4_sub_mem y.2 v.2⟩
    have hbij : ∑ x ∈ S, M (g x) (g x) =
        ∑ x ∈ S.image shiftSub,
          M (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) := by
      refine Finset.sum_bij (fun y _ => shiftSub y)
        (fun y hy => Finset.mem_image_of_mem shiftSub hy)
        (fun a _ b _ h => Subtype.ext (sub_left_inj.mp (congrArg (fun u : D4 => (u : E4)) h)))
        (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          exact ⟨y, hy, rfl⟩)
        (fun y _ => by
          have : (⟨((shiftSub y : E4)) + (v : E4), d4_add_mem (shiftSub y).2 v.2⟩ : D4) = y :=
            Subtype.ext (sub_add_cancel _ _)
          rw [this])
    rw [hbij]
    refine (Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_).symm
    have hnotS : ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ ∉ S := fun h => by
      apply hx
      exact Finset.mem_image.mpr ⟨⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩, h,
        Subtype.ext (add_sub_cancel_right _ _)⟩
    rw [hg_zero _ hnotS, map_zero]
  have hsum_cross1 : ∑ x ∈ Sbig, M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) =
      ∑ x ∈ S, M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) := by
    refine (Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_).symm
    rw [hg_zero _ hx, map_zero, LinearMap.zero_apply]
  have hsum_cross2 : ∑ x ∈ S, M (g x) (g ⟨(x : E4) - (v : E4), d4_sub_mem x.2 v.2⟩) =
      ∑ x ∈ S, M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) := by
    let shiftSub : D4 → D4 := fun y => ⟨(y : E4) - (v : E4), d4_sub_mem y.2 v.2⟩
    have h1 : ∑ x ∈ Sbig, M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) =
        ∑ x ∈ S.image shiftSub,
          M (g x) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩) := by
      refine (Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_).symm
      have hnotS : ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ ∉ S := fun h => by
        apply hx
        exact Finset.mem_image.mpr ⟨⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩, h,
          Subtype.ext (add_sub_cancel_right _ _)⟩
      rw [hg_zero _ hnotS, map_zero]
    rw [← hsum_cross1, h1]
    refine Finset.sum_bij (fun y _ => shiftSub y)
      (fun y hy => Finset.mem_image_of_mem shiftSub hy)
      (fun a _ b _ h => Subtype.ext (sub_left_inj.mp (congrArg (fun u : D4 => (u : E4)) h)))
      (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩)
      (fun y _ => by
        have : (⟨((shiftSub y : E4)) + (v : E4), d4_add_mem (shiftSub y).2 v.2⟩ : D4) = y :=
          Subtype.ext (sub_add_cancel _ _)
        rw [this, hMsym])
  rw [hsum_sq1, hsum_sq2, hsum_cross1, hsum_cross2]
  ring

set_option maxHeartbeats 400000 in
/-- Abstract Fubini swap on `D4 × D4Nonzero` for a rapidly decaying quadratic functional `H`. -/
private lemma d4_quad_tsum_swap {C₀ : ℝ} (hC₀ : 0 < C₀) (H : E4 → E4 → ℝ)
    (hH0 : ∀ v : E4, H v 0 = 0)
    (hH_le : ∀ v : D4, ∀ a : E4, |H (v : E4) a| ≤ C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * ‖a‖ ^ 2)
    (g : D4 → E4) (hg : g.support.Finite) :
    (∑' x : D4, ∑' v : D4Nonzero,
      H (v : E4) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2.1⟩ - g x)) =
    ∑' v : D4, ∑' x : D4,
      H (v : E4) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x) := by
  let S : Finset D4 := hg.toFinset
  have hg_zero : ∀ x : D4, x ∉ S → g x = 0 := fun x hx => by
    by_contra hne; exact hx (hg.mem_toFinset.mpr hne)
  let Gnorm : ℝ := ∑ x ∈ S, ‖g x‖
  have hGnorm_nn : 0 ≤ Gnorm := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hG_sup : ∀ x : D4, ‖g x‖ ≤ Gnorm := fun x => by
    by_cases hx : x ∈ S
    · exact Finset.single_le_sum (fun y _ => norm_nonneg (g y)) hx
    · rw [hg_zero x hx, norm_zero]; exact hGnorm_nn
  have hD4_decay_sum : Summable fun v : D4 => C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) := by
    let emb : D4 → (Fin 4 → ℤ) := fun v => v.2.choose
    have hinj : Function.Injective emb := fun a b h => Subtype.ext (by
      ext i; rw [a.2.choose_spec.1 i, b.2.choose_spec.1 i]
      exact congrArg (fun z : Fin 4 → ℤ => (z i : ℝ)) h)
    have hdom : Summable fun z : Fin 4 → ℤ => C₀ * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) :=
      summable_int4_prod_rpow.mul_left C₀
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun v => ?_) (hdom.comp_injective hinj)
    have hv_eq : intVec (emb v) = (v : E4) := by
      ext i; simp [intVec, emb, (v.2.choose_spec.1 i).symm]
    have h12_le_8 : (1 + ‖(v : E4)‖) ^ (-12 : ℝ) ≤ (1 + ‖(v : E4)‖) ^ (-8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (v : E4)]) (by norm_num)
    have h8 := one_add_norm_shift_rpow_le (emb v) 0
    simp only [add_zero, norm_zero, one_pow, one_mul, hv_eq] at h8
    exact mul_le_mul_of_nonneg_left (h12_le_8.trans h8) hC₀.le
  let d4nzMem : ∀ v : D4Nonzero, (v : E4) ∈ D4 := fun v => v.2.1
  let Fvx : D4Nonzero → D4 → ℝ := fun v x =>
    H (v : E4) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩ - g x)
  have hpair_summable : Summable (Function.uncurry Fvx) := by
    refine Summable.of_norm ?_
    change Summable fun p : D4Nonzero × D4 => ‖Fvx p.1 p.2‖
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    have hinner_sum : ∀ v : D4Nonzero, Summable fun x : D4 => ‖Fvx v x‖ := by
      intro v
      let shiftV : D4 → D4 := fun y => ⟨(y : E4) - (v : E4), d4_sub_mem y.2 (d4nzMem v)⟩
      let Sbig : Finset D4 := S ∪ S.image shiftV
      refine summable_of_ne_finset_zero (s := Sbig) fun x hx => ?_
      have hx1 : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
      have hx2 : ⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩ ∉ S := fun h => by
        apply hx
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩, h, Subtype.ext (add_sub_cancel_right _ _)⟩)
      dsimp [Fvx]
      rw [hg_zero _ hx1, hg_zero _ hx2, sub_self, hH0, abs_zero]
    refine ⟨hinner_sum, ?_⟩
    have hD4nz_sum : Summable fun v : D4Nonzero =>
        ((2 * (S.card : ℝ) * (4 * Gnorm ^ 2)) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ))) := by
      have hinj : Function.Injective (fun v : D4Nonzero => (⟨v.1, d4nzMem v⟩ : D4)) :=
        fun a b h => Subtype.ext (congrArg (fun v : D4 => (v : E4)) h)
      exact (hD4_decay_sum.comp_injective hinj).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun v => ?_) hD4nz_sum
    let shiftV : D4 → D4 := fun y => ⟨(y : E4) - (v : E4), d4_sub_mem y.2 (d4nzMem v)⟩
    let Sbig : Finset D4 := S ∪ S.image shiftV
    rw [tsum_eq_sum (s := Sbig) fun x hx => by
      have hx1 : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
      have hx2 : ⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩ ∉ S := fun h => by
        apply hx
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩, h, Subtype.ext (add_sub_cancel_right _ _)⟩)
      dsimp [Fvx]
      rw [hg_zero _ hx1, hg_zero _ hx2, sub_self, hH0, abs_zero]]
    have hcard_Sbig : (Sbig.card : ℝ) ≤ 2 * (S.card : ℝ) := by
      have h1 : Sbig.card ≤ S.card + (S.image shiftV).card := Finset.card_union_le S (S.image shiftV)
      have h2 : (S.image shiftV).card ≤ S.card := Finset.card_image_le
      have h3 : Sbig.card ≤ 2 * S.card := by omega
      exact_mod_cast h3
    calc ∑ x ∈ Sbig, ‖Fvx v x‖
        ≤ ∑ _x ∈ Sbig, (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * (4 * Gnorm ^ 2)) :=
          Finset.sum_le_sum fun x _ => by
            dsimp [Fvx]
            have hdiff : ‖g ⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩ - g x‖ ≤ 2 * Gnorm := by
              calc ‖g ⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩ - g x‖
                  ≤ ‖g ⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩‖ + ‖g x‖ := norm_sub_le _ _
                _ ≤ Gnorm + Gnorm := add_le_add (hG_sup _) (hG_sup _)
                _ = 2 * Gnorm := by ring
            have hsq : ‖g ⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩ - g x‖ ^ 2 ≤ 4 * Gnorm ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg _) hdiff 2; linarith
            have hf := hH_le ⟨v.1, d4nzMem v⟩ (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 (d4nzMem v)⟩ - g x)
            have hnn : 0 ≤ C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) := by positivity
            exact hf.trans (mul_le_mul_of_nonneg_left hsq hnn)
      _ = (Sbig.card : ℝ) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * (4 * Gnorm ^ 2)) := by simp
      _ ≤ (2 * (S.card : ℝ)) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * (4 * Gnorm ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_Sbig (by positivity)
      _ = (2 * (S.card : ℝ) * (4 * Gnorm ^ 2)) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ)) := by ring
  have hcomm : (∑' x : D4, ∑' v : D4Nonzero, Fvx v x) = ∑' v : D4Nonzero, ∑' x : D4, Fvx v x :=
    Summable.tsum_comm' hpair_summable
      (fun v => hpair_summable.comp_injective (Prod.mk_right_injective v))
      (fun x => hpair_summable.comp_injective (Prod.mk_left_injective x))
  change (∑' x : D4, ∑' v : D4Nonzero, Fvx v x) = _
  rw [hcomm]
  let eNZ : D4Nonzero ≃ {v : D4 // v ≠ ⟨0, d4_zero_mem⟩} :=
    { toFun := fun v => ⟨⟨v.1, d4nzMem v⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.1.1, v.1.2, fun h => v.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Gv : D4 → ℝ := fun v => ∑' x : D4,
    H (v : E4) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)
  have heq_nz : (∑' v : D4Nonzero, ∑' x : D4, Fvx v x) =
      ∑' w : {v : D4 // v ≠ ⟨0, d4_zero_mem⟩}, Gv w.1 :=
    eNZ.tsum_eq (fun w => Gv w.1)
  rw [heq_nz]
  have h0_zero : Gv ⟨0, d4_zero_mem⟩ = 0 := by
    dsimp [Gv]
    have hterm0 : ∀ x : D4, H ((⟨0, d4_zero_mem⟩ : D4) : E4)
        (g ⟨(x : E4) + ((⟨0, d4_zero_mem⟩ : D4) : E4), d4_add_mem x.2 d4_zero_mem⟩ - g x) = 0 := by
      intro x
      have hx : (⟨(x : E4) + 0, d4_add_mem x.2 d4_zero_mem⟩ : D4) = x := Subtype.ext (add_zero _)
      change H 0 (g ⟨(x : E4) + 0, d4_add_mem x.2 d4_zero_mem⟩ - g x) = 0
      rw [hx, sub_self, hH0]
    rw [tsum_congr hterm0, tsum_zero]
  have hsum_v : Summable Gv := by
    refine Summable.of_norm_bounded (hD4_decay_sum.mul_left (2 * (S.card : ℝ) * (4 * Gnorm ^ 2))) fun v => ?_
    let shiftV : D4 → D4 := fun y => ⟨(y : E4) - (v : E4), d4_sub_mem y.2 v.2⟩
    let Sbig : Finset D4 := S ∪ S.image shiftV
    have hGv_fin : Gv v = ∑ x ∈ Sbig, H (v : E4) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x) :=
      tsum_eq_sum fun x hx => by
        have hx1 : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
        have hx2 : ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ ∉ S := fun h => by
          apply hx
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩, h, Subtype.ext (add_sub_cancel_right _ _)⟩)
        rw [hg_zero _ hx1, hg_zero _ hx2, sub_self, hH0]
    rw [Real.norm_eq_abs, hGv_fin]
    have hcard_Sbig : (Sbig.card : ℝ) ≤ 2 * (S.card : ℝ) := by
      have h1 : Sbig.card ≤ S.card + (S.image shiftV).card := Finset.card_union_le S (S.image shiftV)
      have h2 : (S.image shiftV).card ≤ S.card := Finset.card_image_le
      have h3 : Sbig.card ≤ 2 * S.card := by omega
      exact_mod_cast h3
    calc |∑ x ∈ Sbig, H (v : E4) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)|
        ≤ ∑ x ∈ Sbig, |H (v : E4) (g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Sbig, (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * (4 * Gnorm ^ 2)) :=
          Finset.sum_le_sum fun x _ => by
            have hdiff : ‖g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x‖ ≤ 2 * Gnorm := by
              calc ‖g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x‖
                  ≤ ‖g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩‖ + ‖g x‖ := norm_sub_le _ _
                _ ≤ Gnorm + Gnorm := add_le_add (hG_sup _) (hG_sup _)
                _ = 2 * Gnorm := by ring
            have hsq : ‖g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x‖ ^ 2 ≤ 4 * Gnorm ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg _) hdiff 2; linarith
            exact (hH_le v _).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = (Sbig.card : ℝ) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * (4 * Gnorm ^ 2)) := by simp
      _ ≤ (2 * (S.card : ℝ)) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * (4 * Gnorm ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_Sbig (by positivity)
      _ = 2 * (S.card : ℝ) * (4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ)) := by ring
  change (∑' w : ({v : D4 | v ≠ ⟨0, d4_zero_mem⟩} : Set D4), Gv w.1) = ∑' v : D4, Gv v
  rw [hsum_v.tsum_eq_add_tsum_ite ⟨0, d4_zero_mem⟩, h0_zero, zero_add]
  rw [tsum_subtype {v : D4 | v ≠ ⟨0, d4_zero_mem⟩} Gv]
  refine tsum_congr fun v => by
    by_cases hv : v = ⟨0, d4_zero_mem⟩ <;> simp [Set.indicator, hv]

/-- Helper: swap `∑' x : D4` and `∑' v : D4Nonzero` for the Hessian quadratic form of `fStar T`,
and include the zero term `v = 0`. -/
private lemma fStar_hessian_rhs_swap {T C₀ : ℝ} (hC₀ : 0 < C₀)
    (hf2_decay : ∀ x : E4, ‖iteratedFDeriv ℝ 2 (fStar T) x‖ ≤ C₀ * (1 + ‖x‖) ^ (-12 : ℝ))
    (g : D4 → E4) (hg : g.support.Finite) :
    (∑' x : D4, ∑' v : D4Nonzero,
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) (v : E4)
        ![g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2.1⟩ - g x,
          g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2.1⟩ - g x]) =
    ∑' v : D4, ∑' x : D4,
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) (v : E4)
        ![g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x,
          g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x] := by
  refine d4_quad_tsum_swap hC₀
    (fun v a => (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) v ![a, a])
    (fun v => by
      have h0 : iteratedFDeriv ℝ 2 (fStar T) v ![(0 : E4), (0 : E4)] = 0 := by
        simpa using (iteratedFDeriv ℝ 2 (fStar T) v).map_coord_zero (0 : Fin 2) rfl
      rw [h0, mul_zero])
    (fun v a => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : ‖iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![a, a]‖ ≤
          ‖iteratedFDeriv ℝ 2 (fStar T) (v : E4)‖ * ∏ i : Fin 2, ‖(![a, a] : Fin 2 → E4) i‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, ← sq] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (hf2_decay (v : E4)) (sq_nonneg _))
      have hnn : 0 ≤ C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * ‖a‖ ^ 2 := by positivity
      linarith only [h2, hnn])
    g hg

/-- **Uniform displacement spectrum lower bound `(S)` (Appendix Q.2)**:
With `κ_* = 1 / 12` (independent of `T ≥ T₀`), for every `T ≥ T₀` and every finitely supported
`g : D4 → E4`,
`κ_* * ∑' x : D4, ∑ r ∈ (d4Shell 1).attach, ‖g (x + r) - g x‖² ≤ ∑' x : D4, ∑' v : D4Nonzero, (1 / 2) * iteratedFDeriv ℝ 2 (fStar T) v ![g (x + v) - g x, g (x + v) - g x]`. -/
theorem fStar_displacement_coercive :
    ∃ κ_star : ℝ, 0 < κ_star ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ g : D4 → E4, g.support.Finite →
        κ_star * (∑' x : D4, ∑ r ∈ (d4Shell 1).attach,
          ‖g ⟨(x : E4) + r.1, d4_add_mem x.2 (mem_d4Shell_iff.mp r.2).1⟩ - g x‖ ^ 2) ≤
        ∑' x : D4, ∑' v : D4Nonzero,
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) (v : E4)
            ![g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2.1⟩ - g x,
              g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2.1⟩ - g x] := by
  obtain ⟨C₀, hC₀, hC3⟩ := fStar_C3_decay
  refine ⟨1 / 12, by norm_num, fun T hT g hg => ?_⟩
  have : Countable D4 := countable_D4
  have hTpos : 0 < T := lt_of_lt_of_le T0_pos hT
  have hT_c3 := hC3 T hT
  let S : Finset D4 := hg.toFinset
  let Q : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  let qθ : (Fin 4 → ℝ) → E4 := fun θ => d4BasisInvT.toEuclideanLin (WithLp.toLp 2 θ)
  let gRe : (Fin 4 → ℝ) → E4 := fun θ =>
    ∑ x ∈ S, Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ) • g x
  let gIm : (Fin 4 → ℝ) → E4 := fun θ =>
    ∑ x ∈ S, (-Real.sin (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ)) • g x
  have hg_zero : ∀ x : D4, x ∉ S → g x = 0 := fun x hx => by
    by_contra hne; exact hx (hg.mem_toFinset.mpr hne)
  -- Uniform bound on `‖gRe θ‖`, `‖gIm θ‖`, and `‖g x‖`
  let Gnorm : ℝ := ∑ x ∈ S, ‖g x‖
  have hGnorm_nn : 0 ≤ Gnorm := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hgRe_le : ∀ θ : Fin 4 → ℝ, ‖gRe θ‖ ≤ Gnorm := fun θ => by
    calc ‖gRe θ‖ ≤ ∑ x ∈ S, ‖Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ) • g x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ S, ‖g x‖ := Finset.sum_le_sum fun x _ => by
          rw [norm_smul, Real.norm_eq_abs]
          calc |Real.cos (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ)| * ‖g x‖ ≤ 1 * ‖g x‖ :=
                mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
            _ = ‖g x‖ := one_mul _
  have hgIm_le : ∀ θ : Fin 4 → ℝ, ‖gIm θ‖ ≤ Gnorm := fun θ => by
    calc ‖gIm θ‖ ≤ ∑ x ∈ S, ‖(-Real.sin (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ)) • g x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ S, ‖g x‖ := Finset.sum_le_sum fun x _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_neg]
          calc |Real.sin (2 * Real.pi * ⟪qθ θ, (x : E4)⟫_ℝ)| * ‖g x‖ ≤ 1 * ‖g x‖ :=
                mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _)
            _ = ‖g x‖ := one_mul _
  have hG_sup : ∀ x : D4, ‖g x‖ ≤ Gnorm := fun x => by
    by_cases hx : x ∈ S
    · exact Finset.single_le_sum (fun y _ => norm_nonneg (g y)) hx
    · rw [hg_zero x hx, norm_zero]; exact hGnorm_nn
  -- 1. Rewrite LHS as an integral over `Q` via `parseval_D4_bilin` with `inner`
  let innerBilin : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ :=
    { toFun := fun a =>
        { toFun := fun b => ⟪a, b⟫_ℝ
          map_add' := fun b₁ b₂ => inner_add_right a b₁ b₂
          map_smul' := fun c b => by change ⟪a, c • b⟫_ℝ = c * ⟪a, b⟫_ℝ; rw [inner_smul_right] }
      map_add' := fun a₁ a₂ => by ext b; exact inner_add_left a₁ a₂ b
      map_smul' := fun c a => by ext b; change ⟪c • a, b⟫_ℝ = c * ⟪a, b⟫_ℝ; rw [inner_smul_left]; simp }
  have hinner_sym : ∀ a b : E4, innerBilin a b = innerBilin b a := fun a b => real_inner_comm b a
  have hLHS_r : ∀ r : {r : E4 // r ∈ d4Shell 1},
      (∑' x : D4, ‖g ⟨(x : E4) + r.1, d4_add_mem x.2 (mem_d4Shell_iff.mp r.2).1⟩ - g x‖ ^ 2) =
      ∫ θ in Q, (2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, r.1⟫_ℝ))) *
        (‖gRe θ‖ ^ 2 + ‖gIm θ‖ ^ 2) := by
    intro r
    let rv : D4 := ⟨r.1, (mem_d4Shell_iff.mp r.2).1⟩
    have hp := parseval_D4_bilin g hg rv innerBilin hinner_sym
    have hlhs_eq : ∀ x : D4,
        innerBilin (g ⟨(x : E4) + (rv : E4), d4_add_mem x.2 rv.2⟩ - g x)
          (g ⟨(x : E4) + (rv : E4), d4_add_mem x.2 rv.2⟩ - g x) =
        ‖g ⟨(x : E4) + r.1, d4_add_mem x.2 (mem_d4Shell_iff.mp r.2).1⟩ - g x‖ ^ 2 := fun x => by
      dsimp [innerBilin]; exact real_inner_self_eq_norm_sq _
    simp_rw [hlhs_eq] at hp
    rw [hp]
    refine setIntegral_congr_fun hQ_meas fun θ _ => ?_
    change _ * (⟪gRe θ, gRe θ⟫_ℝ + ⟪gIm θ, gIm θ⟫_ℝ) = _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hLHS_sum_x : ∀ r : {r : E4 // r ∈ d4Shell 1},
      Summable fun x : D4 => ‖g ⟨(x : E4) + r.1, d4_add_mem x.2 (mem_d4Shell_iff.mp r.2).1⟩ - g x‖ ^ 2 := by
    intro r
    let Sbig : Finset D4 := S ∪ S.image (fun y : D4 => ⟨(y : E4) - r.1, d4_sub_mem y.2 (mem_d4Shell_iff.mp r.2).1⟩)
    refine summable_of_ne_finset_zero (s := Sbig) fun x hx => ?_
    have hx1 : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
    have hx2 : ⟨(x : E4) + r.1, d4_add_mem x.2 (mem_d4Shell_iff.mp r.2).1⟩ ∉ S := fun h => by
      apply hx
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨(x : E4) + r.1, d4_add_mem x.2 (mem_d4Shell_iff.mp r.2).1⟩, h, Subtype.ext (add_sub_cancel_right _ _)⟩)
    rw [hg_zero _ hx1, hg_zero _ hx2, sub_self, norm_zero, zero_pow (by norm_num)]
  have hLHS_int_eq : (1 / 12 : ℝ) * (∑' x : D4, ∑ r ∈ (d4Shell 1).attach,
      ‖g ⟨(x : E4) + r.1, d4_add_mem x.2 (mem_d4Shell_iff.mp r.2).1⟩ - g x‖ ^ 2) =
      ∫ θ in Q, (1 / 12 : ℝ) * (∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, r⟫_ℝ))) *
        (‖gRe θ‖ ^ 2 + ‖gIm θ‖ ^ 2) := by
    rw [Summable.tsum_finsetSum fun r _ => hLHS_sum_x r]
    simp_rw [hLHS_r]
    have hint_r : ∀ r ∈ (d4Shell 1).attach, IntegrableOn (fun θ : Fin 4 → ℝ =>
        (2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, r.1⟫_ℝ))) * (‖gRe θ‖ ^ 2 + ‖gIm θ‖ ^ 2)) Q := by
      intro r _
      have hcont : Continuous (fun θ : Fin 4 → ℝ =>
          (2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, r.1⟫_ℝ))) * (‖gRe θ‖ ^ 2 + ‖gIm θ‖ ^ 2)) := by
        fun_prop
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := fun _ => 1))).mono_set fun θ hθ =>
        ⟨fun i => (hθ i (Set.mem_univ i)).1.le, fun i => (hθ i (Set.mem_univ i)).2⟩
    rw [← integral_finsetSum _ hint_r, ← integral_const_mul]
    refine setIntegral_congr_fun hQ_meas fun θ _ => ?_
    rw [← Finset.sum_mul, Finset.sum_attach (d4Shell 1)
      (fun r => 2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, r⟫_ℝ)))]
    ring
  -- 2. Rewrite RHS as an integral over `Q` via `parseval_D4_bilin` + `integral_tsum`
  have hD4_decay_sum : Summable fun v : D4 => C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) := by
    let emb : D4 → (Fin 4 → ℤ) := fun v => v.2.choose
    have hinj : Function.Injective emb := fun a b h => Subtype.ext (by
      ext i; rw [a.2.choose_spec.1 i, b.2.choose_spec.1 i]
      exact congrArg (fun z : Fin 4 → ℤ => (z i : ℝ)) h)
    have hdom : Summable fun z : Fin 4 → ℤ => C₀ * ∏ i : Fin 4, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) :=
      summable_int4_prod_rpow.mul_left C₀
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun v => ?_) (hdom.comp_injective hinj)
    have hv_eq : intVec (emb v) = (v : E4) := by
      ext i; simp [intVec, emb, (v.2.choose_spec.1 i).symm]
    have h12_le_8 : (1 + ‖(v : E4)‖) ^ (-12 : ℝ) ≤ (1 + ‖(v : E4)‖) ^ (-8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (v : E4)]) (by norm_num)
    have h8 := one_add_norm_shift_rpow_le (emb v) 0
    simp only [add_zero, norm_zero, one_pow, one_mul, hv_eq] at h8
    exact mul_le_mul_of_nonneg_left (h12_le_8.trans h8) hC₀.le
  have hf2_le : ∀ v : D4, ∀ a : E4,
      |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![a, a]| ≤
        C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * ‖a‖ ^ 2 := by
    intro v a
    have h1 : ‖iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![a, a]‖ ≤
        ‖iteratedFDeriv ℝ 2 (fStar T) (v : E4)‖ * ∏ i : Fin 2, ‖(![a, a] : Fin 2 → E4) i‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, ← sq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hT_c3.2 (v : E4)).2.2.1 (sq_nonneg _))
  -- Symmetry and bilinearity of `iteratedFDeriv ℝ 2 (fStar T) (v : E4)`
  have hhess_bilin : ∀ v : D4,
      ∃ M : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ,
        (∀ a b, M a b = M b a) ∧
        (∀ a, M a a = (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![a, a]) := by
    intro v
    let B2 : E4 →L[ℝ] E4 →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ (fStar T)) (v : E4)
    let M' : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ :=
      { toFun := fun a =>
          { toFun := fun b => (1 / 2 : ℝ) * B2 a b
            map_add' := fun b₁ b₂ => by simp [map_add, mul_add]
            map_smul' := fun c b => by simp [map_smul]; ring }
        map_add' := fun a₁ a₂ => by ext b; simp [map_add, mul_add]
        map_smul' := fun c a => by ext b; simp [map_smul]; ring }
    have hsym : ∀ a b : E4, M' a b = M' b a := fun a b => by
      dsimp [M', B2]
      have hsm : ContDiffAt ℝ 2 (fStar T) (v : E4) :=
        (hT_c3.1.of_le (by norm_num)).contDiffAt
      have hsym2 := hsm.isSymmSndFDerivAt (by simp)
      rw [hsym2.eq a b]
    have hdiag : ∀ a : E4, M' a a = (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![a, a] := by
      intro a
      dsimp [M', B2]
      congr 1
      rw [iteratedFDeriv_two_apply]
      rfl
    exact ⟨M', hsym, hdiag⟩
  -- For each `v : D4`, `∑' x : D4, (1/2) D² fStar T (v) (g(x+v) - g(x))` equals the Parseval integral
  have hRHS_v : ∀ v : D4,
      (∑' x : D4, (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) (v : E4)
        ![g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x,
          g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2⟩ - g x]) =
      ∫ θ in Q, (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)) *
        (iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ] +
         iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ]) := by
    intro v
    obtain ⟨M, hMsym, hMdiag⟩ := hhess_bilin v
    have hp := parseval_D4_bilin g hg v M hMsym
    simp_rw [hMdiag] at hp
    rw [hp]
    refine setIntegral_congr_fun hQ_meas fun θ _ => ?_
    ring
  -- Swap `∑' x : D4` and `∑' v : D4Nonzero` on the RHS
  have hRHS_swap := fStar_hessian_rhs_swap hC₀ (fun x => (hT_c3.2 x).2.2.1) g hg
  -- Swap `∑' v : D4` with `∫ θ in Q` via `integral_tsum`
  let Fv : D4 → (Fin 4 → ℝ) → ℝ := fun v θ =>
    (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)) *
      (iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ] +
       iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ])
  have hFv_meas : ∀ v : D4, AEStronglyMeasurable (Fv v) (volume.restrict Q) := fun v => by
    have hcont : Continuous (Fv v) := by
      dsimp [Fv]
      have h1 : Continuous (fun θ : Fin 4 → ℝ => 1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)) := by
        fun_prop
      have h2 : Continuous (fun θ : Fin 4 → ℝ => iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ]) := by
        refine (iteratedFDeriv ℝ 2 (fStar T) (v : E4)).cont.comp ?_
        refine continuous_pi fun i => ?_
        fin_cases i <;> dsimp [gRe, qθ] <;> fun_prop
      have h3 : Continuous (fun θ : Fin 4 → ℝ => iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ]) := by
        refine (iteratedFDeriv ℝ 2 (fStar T) (v : E4)).cont.comp ?_
        refine continuous_pi fun i => ?_
        fin_cases i <;> dsimp [gIm, qθ] <;> fun_prop
      exact h1.mul (h2.add h3)
    exact hcont.aestronglyMeasurable
  have hFv_bound : ∀ v : D4, ∀ θ : Fin 4 → ℝ,
      ‖Fv v θ‖ ≤ (4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ)) := by
    intro v θ
    dsimp [Fv]
    rw [abs_mul]
    have hcos : |1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)| ≤ 2 := by
      have := Real.abs_cos_le_one (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)
      rw [abs_le] at this ⊢; constructor <;> linarith
    have hre : |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ]| ≤
        C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * Gnorm ^ 2 :=
      (hf2_le v (gRe θ)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgRe_le θ) 2) (by positivity))
    have him : |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ]| ≤
        C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * Gnorm ^ 2 :=
      (hf2_le v (gIm θ)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgIm_le θ) 2) (by positivity))
    have hsum : |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ] +
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ]| ≤
        2 * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * Gnorm ^ 2) :=
      (abs_add_le _ _).trans (by linarith)
    calc |1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)| *
          |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ] +
            iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ]|
        ≤ 2 * (2 * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * Gnorm ^ 2)) :=
          mul_le_mul hcos hsum (abs_nonneg _) (by norm_num)
      _ = (4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ)) := by ring
  have hQ_vol : volume Q = 1 := by dsimp [Q]; rw [Real.volume_pi_Ioc]; simp
  have hFv_lint : ∑' v : D4, ∫⁻ θ in Q, ‖Fv v θ‖ₑ ≠ ⊤ := by
    have hle_v : ∀ v : D4, ∫⁻ θ in Q, ‖Fv v θ‖ₑ ≤
        ENNReal.ofReal ((4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ))) := fun v => by
      calc ∫⁻ θ in Q, ‖Fv v θ‖ₑ
          ≤ ∫⁻ _θ in Q, ENNReal.ofReal ((4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ))) := by
            refine setLIntegral_mono' hQ_meas fun θ _ => ?_
            rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by simpa using hFv_bound v θ)
        _ = ENNReal.ofReal ((4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ))) * volume Q :=
            setLIntegral_const Q _
        _ = ENNReal.ofReal ((4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ))) := by
            rw [hQ_vol, mul_one]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_v)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hD4_decay_sum.mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hRHS_int_eq :
      (∑' x : D4, ∑' v : D4Nonzero,
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) (v : E4)
          ![g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2.1⟩ - g x,
            g ⟨(x : E4) + (v : E4), d4_add_mem x.2 v.2.1⟩ - g x]) =
      ∫ θ in Q, ∑' v : D4, Fv v θ := by
    rw [hRHS_swap]
    simp_rw [hRHS_v]
    exact (integral_tsum hFv_meas hFv_lint).symm
  -- 3. Compare integrands pointwise via `fStar_displacement_symbol_lower`
  rw [hLHS_int_eq, hRHS_int_eq]
  have hint_L : IntegrableOn (fun θ : Fin 4 → ℝ =>
      (1 / 12 : ℝ) * (∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, r⟫_ℝ))) *
        (‖gRe θ‖ ^ 2 + ‖gIm θ‖ ^ 2)) Q := by
    have hcont : Continuous (fun θ : Fin 4 → ℝ =>
        (1 / 12 : ℝ) * (∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪qθ θ, r⟫_ℝ))) *
          (‖gRe θ‖ ^ 2 + ‖gIm θ‖ ^ 2)) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := fun _ => 1))).mono_set fun θ hθ =>
      ⟨fun i => (hθ i (Set.mem_univ i)).1.le, fun i => (hθ i (Set.mem_univ i)).2⟩
  have hint_R : IntegrableOn (fun θ : Fin 4 → ℝ => ∑' v : D4, Fv v θ) Q := by
    let hB_tot : ℝ := ∑' v : D4, (4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ))
    have hmeas_sum : AEStronglyMeasurable (fun θ : Fin 4 → ℝ => ∑' v : D4, Fv v θ) (volume.restrict Q) :=
      AEStronglyMeasurable.tsum hFv_meas
    refine (integrableOn_const (C := hB_tot) (by rw [hQ_vol]; exact ENNReal.one_ne_top)).mono'
      hmeas_sum (Filter.Eventually.of_forall fun θ => ?_)
    have hsum_θ : Summable fun v : D4 => ‖Fv v θ‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => hFv_bound v θ)
        (hD4_decay_sum.mul_left _)
    calc ‖∑' v : D4, Fv v θ‖ ≤ ∑' v : D4, ‖Fv v θ‖ := norm_tsum_le_tsum_norm hsum_θ
      _ ≤ ∑' v : D4, (4 * Gnorm ^ 2) * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ)) :=
          Summable.tsum_le_tsum (fun v => hFv_bound v θ) hsum_θ (hD4_decay_sum.mul_left _)
  refine setIntegral_mono_on hint_L hint_R hQ_meas fun θ _ => ?_
  have h1 := fStar_displacement_symbol_lower T hT (qθ θ) (gRe θ)
  have h2 := fStar_displacement_symbol_lower T hT (qθ θ) (gIm θ)
  have hs1 : Summable fun v : D4 =>
      (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ] := by
    refine Summable.of_norm_bounded (hD4_decay_sum.mul_left (2 * Gnorm ^ 2)) fun v => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hcos : |1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)| ≤ 2 := by
      have := Real.abs_cos_le_one (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)
      rw [abs_le] at this ⊢; constructor <;> linarith
    have hre : |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ]| ≤
        C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * Gnorm ^ 2 :=
      (hf2_le v (gRe θ)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgRe_le θ) 2) (by positivity))
    calc |1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)| *
          |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ]|
        ≤ 2 * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * Gnorm ^ 2) :=
          mul_le_mul hcos hre (abs_nonneg _) (by norm_num)
      _ = 2 * Gnorm ^ 2 * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ)) := by ring
  have hs2 : Summable fun v : D4 =>
      (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ] := by
    refine Summable.of_norm_bounded (hD4_decay_sum.mul_left (2 * Gnorm ^ 2)) fun v => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hcos : |1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)| ≤ 2 := by
      have := Real.abs_cos_le_one (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)
      rw [abs_le] at this ⊢; constructor <;> linarith
    have him : |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ]| ≤
        C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * Gnorm ^ 2 :=
      (hf2_le v (gIm θ)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hgIm_le θ) 2) (by positivity))
    calc |1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)| *
          |iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ]|
        ≤ 2 * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ) * Gnorm ^ 2) :=
          mul_le_mul hcos him (abs_nonneg _) (by norm_num)
      _ = 2 * Gnorm ^ 2 * (C₀ * (1 + ‖(v : E4)‖) ^ (-12 : ℝ)) := by ring
  have hsplit : ∑' v : D4, Fv v θ =
      (∑' v : D4, (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gRe θ, gRe θ]) +
      (∑' v : D4, (1 - Real.cos (2 * Real.pi * ⟪qθ θ, (v : E4)⟫_ℝ)) *
        iteratedFDeriv ℝ 2 (fStar T) (v : E4) ![gIm θ, gIm θ]) := by
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun v => by dsimp [Fv]; ring
  rw [hsplit]
  linarith

end Q2Displacement

/-! ## Section 4 (Q.3): Uniform affine pressure coercivity `(A)` -/

section Q3Affine

/-! ### Elementary Frobenius, trace, determinant, and inverse expansion helpers -/

lemma frobNorm_nonneg_q3 (A : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq_q3 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    frobNorm A ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2 := by
  unfold frobNorm
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma frobNorm_smul_q3 (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  have h1 : frobNorm (c • A) ^ 2 = (|c| * frobNorm A) ^ 2 := by
    rw [frobNorm_sq_q3, mul_pow, sq_abs, frobNorm_sq_q3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply, mul_pow]
  have hnn1 : 0 ≤ frobNorm (c • A) := frobNorm_nonneg_q3 _
  have hnn2 : 0 ≤ |c| * frobNorm A := mul_nonneg (abs_nonneg _) (frobNorm_nonneg_q3 _)
  nlinarith only [h1, hnn1, hnn2]

lemma abs_entry_le_frobNorm_q3 (A : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    |A i j| ≤ frobNorm A := by
  have hsq : A i j ^ 2 ≤ frobNorm A ^ 2 := by
    rw [frobNorm_sq_q3]
    have h1 : A i j ^ 2 ≤ ∑ k : Fin 4, A i k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ k : Fin 4, A i k ^ 2 ≤ ∑ l : Fin 4, ∑ k : Fin 4, A l k ^ 2 :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  nlinarith only [hsq, frobNorm_nonneg_q3 A, sq_abs (A i j), abs_nonneg (A i j)]

lemma norm_toEuclideanLin_le_q3 (A : Matrix (Fin 4) (Fin 4) ℝ) (v : E4) :
    ‖A.toEuclideanLin v‖ ≤ frobNorm A * ‖v‖ := by
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (frobNorm A * ‖v‖) ^ 2 := by
    rw [mul_pow, frobNorm_sq_q3, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 4, ‖(A.toEuclideanLin v) i‖ ^ 2
        = ∑ i : Fin 4, (∑ j : Fin 4, A i j * v j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [toEuclideanLin_apply_coord, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin 4, (∑ j : Fin 4, A i j ^ 2) * (∑ j : Fin 4, v j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ i : Fin 4, ∑ j : Fin 4, A i j ^ 2) * (∑ j : Fin 4, ‖v j‖ ^ 2) := by
          rw [← Finset.sum_mul]
          simp [Real.norm_eq_abs, sq_abs]
  nlinarith only [hsq, norm_nonneg (A.toEuclideanLin v),
    mul_nonneg (frobNorm_nonneg_q3 A) (norm_nonneg v)]

private lemma abs_inner_toEuclideanLin_le_q3 (A : Matrix (Fin 4) (Fin 4) ℝ) (u : E4) :
    |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ frobNorm A * ‖u‖ ^ 2 := by
  calc |⟪u, A.toEuclideanLin u⟫_ℝ|
      ≤ ‖u‖ * ‖A.toEuclideanLin u‖ := abs_real_inner_le_norm u _
    _ ≤ ‖u‖ * (frobNorm A * ‖u‖) := by gcongr; exact norm_toEuclideanLin_le_q3 A u
    _ = frobNorm A * ‖u‖ ^ 2 := by ring

private lemma abs_trace_le_frobNorm_q3 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    |A.trace| ≤ 2 * frobNorm A := by
  have hsq : A.trace ^ 2 ≤ (2 * frobNorm A) ^ 2 := by
    have hcs : (∑ i : Fin 4, (1 : ℝ) * A i i) ^ 2 ≤
        (∑ i : Fin 4, (1 : ℝ) ^ 2) * (∑ i : Fin 4, A i i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hdiag : ∑ i : Fin 4, A i i ^ 2 ≤ frobNorm A ^ 2 := by
      rw [frobNorm_sq_q3]
      exact Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hcs
    have htr : A.trace = ∑ i : Fin 4, A i i := rfl
    rw [htr]; nlinarith only [hcs, hdiag]
  nlinarith only [hsq, frobNorm_nonneg_q3 A, sq_abs A.trace, abs_nonneg A.trace]

private lemma trace_mul_self_of_isSymm_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm) :
    (H * H).trace = frobNorm H ^ 2 := by
  rw [frobNorm_sq_q3]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : H j i = H i j := by
    have := congrFun (congrFun hH i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij, sq]

private lemma toEuclideanLin_mul_apply_q3 (A B : Matrix (Fin 4) (Fin 4) ℝ) (v : E4) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp only [toEuclideanLin_apply_coord, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private lemma toEuclideanLin_one_q3 (v : E4) :
    (1 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin v = v := by simp

private lemma mat_inv_one_q3 : (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = 1 := by
  rw [Matrix.inv_def, Matrix.det_one, Matrix.adjugate_one, Ring.inverse_one, one_smul]

private lemma inner_toEuclideanLin_symm_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm) (u v : E4) :
    ⟪u, H.toEuclideanLin v⟫_ℝ = ⟪H.toEuclideanLin u, v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    toEuclideanLin_apply_coord, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : H j i = H i j := by
    have := congrFun (congrFun hH i) j
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

private lemma Q0Mat_conj_isSymm_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm) :
    (Q0Mat * H * Q0Mat).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Q0Mat_symm, hH.eq, Matrix.mul_assoc]

private lemma Q0Mat_conj_trace_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) :
    (Q0Mat * H * Q0Mat).trace = H.trace := by
  rw [Matrix.trace_mul_cycle, Q0Mat_mul_self_q, Matrix.one_mul]

private lemma Q0Mat_conj_frobNorm_sq_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm) :
    frobNorm (Q0Mat * H * Q0Mat) ^ 2 = frobNorm H ^ 2 := by
  rw [← trace_mul_self_of_isSymm_q3 _ (Q0Mat_conj_isSymm_q3 H hH),
    ← trace_mul_self_of_isSymm_q3 H hH]
  have hmul : (Q0Mat * H * Q0Mat) * (Q0Mat * H * Q0Mat) = Q0Mat * (H * H) * Q0Mat := by
    calc (Q0Mat * H * Q0Mat) * (Q0Mat * H * Q0Mat)
        = Q0Mat * H * (Q0Mat * Q0Mat) * H * Q0Mat := by simp only [Matrix.mul_assoc]
      _ = Q0Mat * H * 1 * H * Q0Mat := by rw [Q0Mat_mul_self_q]
      _ = Q0Mat * (H * H) * Q0Mat := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, Q0Mat_conj_trace_q3]

private lemma Q0Mat_conj_frobNorm_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm) :
    frobNorm (Q0Mat * H * Q0Mat) = frobNorm H := by
  nlinarith only [Q0Mat_conj_frobNorm_sq_q3 H hH, frobNorm_nonneg_q3 (Q0Mat * H * Q0Mat),
    frobNorm_nonneg_q3 H]

private lemma frobNorm_split_trace_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm) :
    let Ht := Q0Mat * H * Q0Mat
    let K := Ht - (H.trace / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    K.IsSymm ∧ K.trace = 0 ∧ frobNorm H ^ 2 = H.trace ^ 2 / 4 + frobNorm K ^ 2 := by
  intro Ht K
  have hHt_sym : Ht.IsSymm := Q0Mat_conj_isSymm_q3 H hH
  have hHt_tr : Ht.trace = H.trace := Q0Mat_conj_trace_q3 H
  have hHt_frob : frobNorm Ht ^ 2 = frobNorm H ^ 2 := Q0Mat_conj_frobNorm_sq_q3 H hH
  have hK_sym : K.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hHt_sym.eq]
  have hK_tr : K.trace = 0 := by
    dsimp [K]
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hHt_tr]
    simp
  refine ⟨hK_sym, hK_tr, ?_⟩
  rw [← hHt_frob, frobNorm_sq_q3, frobNorm_sq_q3]
  have hK_eq : ∀ i j : Fin 4, Ht i j = K i j + (H.trace / 4) * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
    intro i j; dsimp [K]; simp
  have htrK : ∑ i : Fin 4, ∑ j : Fin 4, K i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j = 0 := by
    have : ∑ i : Fin 4, ∑ j : Fin 4, K i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j = K.trace := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply]
    rw [this, hK_tr]
  have h1sq : ∑ i : Fin 4, ∑ j : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2 = 4 := by
    simp [Matrix.one_apply]
  calc ∑ i : Fin 4, ∑ j : Fin 4, Ht i j ^ 2
      = ∑ i : Fin 4, ∑ j : Fin 4,
          (K i j ^ 2 + (H.trace / 2) * (K i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) +
           (H.trace ^ 2 / 16) * ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hK_eq i j]; ring
    _ = (∑ i : Fin 4, ∑ j : Fin 4, K i j ^ 2) +
        (H.trace / 2) * (∑ i : Fin 4, ∑ j : Fin 4, K i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) +
        (H.trace ^ 2 / 16) * (∑ i : Fin 4, ∑ j : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = H.trace ^ 2 / 4 + ∑ i : Fin 4, ∑ j : Fin 4, K i j ^ 2 := by
        rw [htrK, h1sq]; ring

private lemma sum_d4Shell_inner_quad_q3 (m : ℕ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ v ∈ d4Shell m, ⟪v, M.toEuclideanLin v⟫_ℝ =
      (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4) * M.trace := by
  have h1 := d4Shell_isotropy_quad m (M + 1)
  have h2 := d4Shell_isotropy_quad m M
  have h3 := d4Shell_isotropy_quad m 1
  have hnorm_id : ∀ v : E4,
      ‖(M + 1).toEuclideanLin v‖ ^ 2 - ‖M.toEuclideanLin v‖ ^ 2 -
        ‖(1 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin v‖ ^ 2 =
      2 * ⟪v, M.toEuclideanLin v⟫_ℝ := by
    intro v
    simp only [map_add, LinearMap.add_apply, toEuclideanLin_one_q3]
    rw [norm_add_sq_real, real_inner_comm]; ring
  have hfrob_id : frobNorm (M + 1) ^ 2 - frobNorm M ^ 2 -
      frobNorm (1 : Matrix (Fin 4) (Fin 4) ℝ) ^ 2 = 2 * M.trace := by
    rw [frobNorm_sq_q3, frobNorm_sq_q3, frobNorm_sq_q3]
    have hstep : ∑ i : Fin 4, ∑ j : Fin 4, (M + 1) i j ^ 2 -
        ∑ i : Fin 4, ∑ j : Fin 4, M i j ^ 2 -
        ∑ i : Fin 4, ∑ j : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j ^ 2 =
        ∑ i : Fin 4, ∑ j : Fin 4, 2 * M i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.add_apply]; ring
    rw [hstep]
    have htr : ∑ i : Fin 4, ∑ j : Fin 4, 2 * M i j * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j =
        2 * ∑ i : Fin 4, M i i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [Matrix.one_apply]
    exact htr
  have hsum : ∑ v ∈ d4Shell m, 2 * ⟪v, M.toEuclideanLin v⟫_ℝ =
      ∑ v ∈ d4Shell m, ‖(M + 1).toEuclideanLin v‖ ^ 2 -
      ∑ v ∈ d4Shell m, ‖M.toEuclideanLin v‖ ^ 2 -
      ∑ v ∈ d4Shell m, ‖(1 : Matrix (Fin 4) (Fin 4) ℝ).toEuclideanLin v‖ ^ 2 := by
    simp_rw [← Finset.sum_sub_distrib, ← hnorm_id]
  rw [← Finset.mul_sum, h1, h2, h3] at hsum
  have hlin : (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4) * frobNorm (M + 1) ^ 2 -
      (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4) * frobNorm M ^ 2 -
      (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4) *
        frobNorm (1 : Matrix (Fin 4) (Fin 4) ℝ) ^ 2 =
      (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4) * (2 * M.trace) := by
    rw [← hfrob_id]; ring
  linarith

private lemma card_d4Shell_one_q3 : ((d4Shell 1).card : ℝ) = 24 := by
  have htr : (∑ r ∈ d4Shell 1, outerSq r).trace = 48 := by
    rw [sum_d4Shell1_outerSq]; simp [Matrix.trace, Matrix.diag]; norm_num
  have hlhs : ∑ r ∈ d4Shell 1, (outerSq r).trace = ((d4Shell 1).card : ℝ) * 2 := by
    have h1 : ∀ r ∈ d4Shell 1, (outerSq r).trace = 2 := fun r hr => by
      have hsq : ‖r‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp hr).2
      rw [← hsq, EuclideanSpace.norm_sq_eq]
      simp [outerSq, Matrix.trace, Matrix.diag, Real.norm_eq_abs, sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have htr_sum : (∑ r ∈ d4Shell 1, outerSq r).trace = ∑ r ∈ d4Shell 1, (outerSq r).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
    exact Finset.sum_comm
  linarith

private def detP012_q3 (d x : Fin 4 → ℝ) : ℝ :=
  d 0 * d 1 * d 2 * d 3 +
  (x 0 * d 1 * d 2 * d 3 + d 0 * x 1 * d 2 * d 3 + d 0 * d 1 * x 2 * d 3 + d 0 * d 1 * d 2 * x 3) +
  (x 0 * x 1 * d 2 * d 3 + x 0 * d 1 * x 2 * d 3 + x 0 * d 1 * d 2 * x 3 +
   d 0 * x 1 * x 2 * d 3 + d 0 * x 1 * d 2 * x 3 + d 0 * d 1 * x 2 * x 3)

private def detP34_q3 (d x : Fin 4 → ℝ) : ℝ :=
  (x 0 * x 1 * x 2 * d 3 + x 0 * x 1 * d 2 * x 3 + x 0 * d 1 * x 2 * x 3 + d 0 * x 1 * x 2 * x 3) +
  x 0 * x 1 * x 2 * x 3

private lemma prod_add_eq_detP012_add_detP34_q3 (d x : Fin 4 → ℝ) :
    (∏ i : Fin 4, (d i + x i)) = detP012_q3 d x + detP34_q3 d x := by
  simp only [Fin.prod_univ_four, detP012_q3, detP34_q3]; ring

private lemma abs_detP34_le_q3 {d x : Fin 4 → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd : ∀ i, |d i| ≤ 1) (hx : ∀ i, |x i| ≤ r) :
    |detP34_q3 d x| ≤ 5 * r ^ 3 := by
  have h3 : ∀ a b c e : ℝ, |a| ≤ r → |b| ≤ r → |c| ≤ r → |e| ≤ 1 → |a * b * c * e| ≤ r ^ 3 := by
    intro a b c e ha hb hc he
    rw [abs_mul, abs_mul, abs_mul]
    calc |a| * |b| * |c| * |e| ≤ r * r * r * 1 := by gcongr
      _ = r ^ 3 := by ring
  have h4 : |x 0 * x 1 * x 2 * x 3| ≤ r ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul]
    calc |x 0| * |x 1| * |x 2| * |x 3| ≤ r * r * r * r := by gcongr <;> exact hx _
      _ ≤ r * r * r * 1 := by gcongr
      _ = r ^ 3 := by ring
  unfold detP34_q3
  have ht1 := h3 (x 0) (x 1) (x 2) (d 3) (hx 0) (hx 1) (hx 2) (hd 3)
  have ht2 : |x 0 * x 1 * d 2 * x 3| ≤ r ^ 3 := by
    rw [show x 0 * x 1 * d 2 * x 3 = x 0 * x 1 * x 3 * d 2 by ring]
    exact h3 _ _ _ _ (hx 0) (hx 1) (hx 3) (hd 2)
  have ht3 : |x 0 * d 1 * x 2 * x 3| ≤ r ^ 3 := by
    rw [show x 0 * d 1 * x 2 * x 3 = x 0 * x 2 * x 3 * d 1 by ring]
    exact h3 _ _ _ _ (hx 0) (hx 2) (hx 3) (hd 1)
  have ht4 : |d 0 * x 1 * x 2 * x 3| ≤ r ^ 3 := by
    rw [show d 0 * x 1 * x 2 * x 3 = x 1 * x 2 * x 3 * d 0 by ring]
    exact h3 _ _ _ _ (hx 1) (hx 2) (hx 3) (hd 0)
  have ha := abs_add_le (x 0 * x 1 * x 2 * d 3 + x 0 * x 1 * d 2 * x 3 +
    x 0 * d 1 * x 2 * x 3 + d 0 * x 1 * x 2 * x 3) (x 0 * x 1 * x 2 * x 3)
  have hb := abs_add_le (x 0 * x 1 * x 2 * d 3 + x 0 * x 1 * d 2 * x 3 + x 0 * d 1 * x 2 * x 3)
    (d 0 * x 1 * x 2 * x 3)
  have hc := abs_add_le (x 0 * x 1 * x 2 * d 3 + x 0 * x 1 * d 2 * x 3) (x 0 * d 1 * x 2 * x 3)
  have hd' := abs_add_le (x 0 * x 1 * x 2 * d 3) (x 0 * x 1 * d 2 * x 3)
  linarith only [ht1, ht2, ht3, ht4, h4, ha, hb, hc, hd']

private def permS7_q3 : Finset (Equiv.Perm (Fin 4)) :=
  {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
      Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3}

private lemma perm_not_mem_S7_no_two_fixed_q3 (σ : Equiv.Perm (Fin 4)) (hσ : σ ∉ permS7_q3) :
    (σ 0 ≠ 0 ∨ σ 1 ≠ 1) ∧ (σ 0 ≠ 0 ∨ σ 2 ≠ 2) ∧ (σ 0 ≠ 0 ∨ σ 3 ≠ 3) ∧
    (σ 1 ≠ 1 ∨ σ 2 ≠ 2) ∧ (σ 1 ≠ 1 ∨ σ 3 ≠ 3) ∧ (σ 2 ≠ 2 ∨ σ 3 ≠ 3) := by
  revert σ hσ; decide

private lemma det_one_add_bound_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hr1 : frobNorm H ≤ 1) :
    |(1 + H).det - (1 + H.trace + (H.trace ^ 2 - (H * H).trace) / 2)| ≤ 120 * frobNorm H ^ 3 := by
  let δ : Equiv.Perm (Fin 4) → Fin 4 → ℝ := fun σ i => if σ i = i then 1 else 0
  let h : Equiv.Perm (Fin 4) → Fin 4 → ℝ := fun σ i => H (σ i) i
  have hdet_split : (1 + H).det =
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * detP012_q3 (δ σ) (h σ)) +
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * detP34_q3 (δ σ) (h σ)) := by
    rw [Matrix.det_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hprod : ∏ i : Fin 4, (1 + H) (σ i) i = detP012_q3 (δ σ) (h σ) + detP34_q3 (δ σ) (h σ) := by
      rw [← prod_add_eq_detP012_add_detP34_q3]
      refine Finset.prod_congr rfl fun i _ => by simp [δ, h, Matrix.add_apply, Matrix.one_apply]
    rw [hprod, Units.smul_def, zsmul_eq_mul, mul_add]
  have h012_eq : (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * detP012_q3 (δ σ) (h σ)) =
      1 + H.trace + (H.trace ^ 2 - (H * H).trace) / 2 := by
    have hsub : (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * detP012_q3 (δ σ) (h σ)) =
        ∑ σ ∈ permS7_q3, ((Equiv.Perm.sign σ : ℤ) : ℝ) * detP012_q3 (δ σ) (h σ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ permS7_q3) fun σ _ hσ => ?_
      have hnf := perm_not_mem_S7_no_two_fixed_q3 σ hσ
      have hpair : ∀ i j : Fin 4, (σ i ≠ i ∨ σ j ≠ j) → δ σ i * δ σ j = 0 := by
        intro i j hij; rcases hij with hk | hk <;> simp [δ, hk]
      have h01 := hpair 0 1 hnf.1
      have h02 := hpair 0 2 hnf.2.1
      have h03 := hpair 0 3 hnf.2.2.1
      have h12 := hpair 1 2 hnf.2.2.2.1
      have h13 := hpair 1 3 hnf.2.2.2.2.1
      have h23 := hpair 2 3 hnf.2.2.2.2.2
      have hp0 : detP012_q3 (δ σ) (h σ) = 0 := by
        unfold detP012_q3
        linear_combination (δ σ 2 * δ σ 3 + h σ 2 * δ σ 3 + δ σ 2 * h σ 3 + h σ 2 * h σ 3) * h01 +
          (δ σ 3 * h σ 1 + h σ 1 * h σ 3) * h02 + (h σ 1 * h σ 2) * h03 +
          (h σ 0 * δ σ 3 + h σ 0 * h σ 3) * h12 + (h σ 0 * h σ 2) * h13 +
          (h σ 0 * h σ 1) * h23
      rw [hp0, mul_zero]
    rw [hsub]
    have hsign_swap : ∀ a b : Fin 4, a ≠ b → ((Equiv.Perm.sign (Equiv.swap a b) : ℤ) : ℝ) = -1 := by
      intro a b hab; rw [Equiv.Perm.sign_swap hab]; norm_num
    simp only [permS7_q3, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, show (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 1 by decide,
      show (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 2 by decide,
      show (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 0 3 by decide,
      show (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 1 2 by decide,
      show (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 1 3 by decide,
      show (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 2 3 by decide,
      show (Equiv.swap (0 : Fin 4) 1) ≠ Equiv.swap 0 2 by decide,
      show (Equiv.swap (0 : Fin 4) 1) ≠ Equiv.swap 0 3 by decide,
      show (Equiv.swap (0 : Fin 4) 1) ≠ Equiv.swap 1 2 by decide,
      show (Equiv.swap (0 : Fin 4) 1) ≠ Equiv.swap 1 3 by decide,
      show (Equiv.swap (0 : Fin 4) 1) ≠ Equiv.swap 2 3 by decide,
      show (Equiv.swap (0 : Fin 4) 2) ≠ Equiv.swap 0 3 by decide,
      show (Equiv.swap (0 : Fin 4) 2) ≠ Equiv.swap 1 2 by decide,
      show (Equiv.swap (0 : Fin 4) 2) ≠ Equiv.swap 1 3 by decide,
      show (Equiv.swap (0 : Fin 4) 2) ≠ Equiv.swap 2 3 by decide,
      show (Equiv.swap (0 : Fin 4) 3) ≠ Equiv.swap 1 2 by decide,
      show (Equiv.swap (0 : Fin 4) 3) ≠ Equiv.swap 1 3 by decide,
      show (Equiv.swap (0 : Fin 4) 3) ≠ Equiv.swap 2 3 by decide,
      show (Equiv.swap (1 : Fin 4) 2) ≠ Equiv.swap 1 3 by decide,
      show (Equiv.swap (1 : Fin 4) 2) ≠ Equiv.swap 2 3 by decide,
      show (Equiv.swap (1 : Fin 4) 3) ≠ Equiv.swap 2 3 by decide,
      or_self, not_false_eq_true, map_one, Units.val_one, Int.cast_one, one_mul,
      hsign_swap 0 1 (by decide), hsign_swap 0 2 (by decide), hsign_swap 0 3 (by decide),
      hsign_swap 1 2 (by decide), hsign_swap 1 3 (by decide), hsign_swap 2 3 (by decide)]
    simp only [detP012_q3, δ, h, Equiv.Perm.one_apply, Equiv.swap_apply_def,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Fin.reduceEq, ite_true, ite_false]
    ring
  rw [hdet_split, h012_eq, add_sub_cancel_left]
  calc |∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * detP34_q3 (δ σ) (h σ)|
      ≤ ∑ σ : Equiv.Perm (Fin 4), |((Equiv.Perm.sign σ : ℤ) : ℝ) * detP34_q3 (δ σ) (h σ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 4), 5 * frobNorm H ^ 3 := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
        rw [hsign, one_mul]
        exact abs_detP34_le_q3 (frobNorm_nonneg_q3 H) hr1
          (fun i => by dsimp [δ]; split_ifs <;> norm_num)
          (fun i => abs_entry_le_frobNorm_q3 H (σ i) i)
    _ = 120 * frobNorm H ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        norm_num; ring

private lemma one_add_det_ge_half_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hr : frobNorm H ≤ 1 / 12) :
    (1 / 2 : ℝ) ≤ (1 + H).det := by
  have hr0 := frobNorm_nonneg_q3 H
  have hdet := det_one_add_bound_q3 H (by linarith)
  have htr := abs_trace_le_frobNorm_q3 H
  have htr2 : |(H * H).trace| ≤ frobNorm H ^ 2 := by
    have h1 : |(H * H).trace| ≤ ∑ i : Fin 4, ∑ j : Fin 4, |H i j * H j i| := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      calc |∑ i : Fin 4, ∑ j : Fin 4, H i j * H j i|
          ≤ ∑ i : Fin 4, |∑ j : Fin 4, H i j * H j i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, |H i j * H j i| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i : Fin 4, ∑ j : Fin 4, |H i j * H j i| ≤ frobNorm H ^ 2 := by
      rw [frobNorm_sq_q3]
      have hsym_sum : ∑ i : Fin 4, ∑ j : Fin 4, H j i ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, H i j ^ 2 :=
        Finset.sum_comm
      have hle : ∑ i : Fin 4, ∑ j : Fin 4, |H i j * H j i| ≤
          ∑ i : Fin 4, ∑ j : Fin 4, (H i j ^ 2 + H j i ^ 2) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|H i j| - |H j i|), sq_abs (H i j), sq_abs (H j i)]
      calc ∑ i : Fin 4, ∑ j : Fin 4, |H i j * H j i|
          ≤ ∑ i : Fin 4, ∑ j : Fin 4, (H i j ^ 2 + H j i ^ 2) / 2 := hle
        _ = (∑ i : Fin 4, ∑ j : Fin 4, H i j ^ 2 + ∑ i : Fin 4, ∑ j : Fin 4, H j i ^ 2) / 2 := by
            simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
        _ = ∑ i : Fin 4, ∑ j : Fin 4, H i j ^ 2 := by rw [hsym_sum]; ring
    exact h1.trans h2
  have hd_lo := (abs_le.mp hdet).1
  have htr_abs : -2 * frobNorm H ≤ H.trace := by linarith [(abs_le.mp htr).1]
  have htr2_le : (H * H).trace ≤ frobNorm H ^ 2 := (abs_le.mp htr2).2
  have h3 : frobNorm H ^ 3 ≤ (1 / 12 : ℝ) ^ 3 := pow_le_pow_left₀ hr0 hr 3
  have h2 : frobNorm H ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
  nlinarith only [hd_lo, htr_abs, htr2_le, h3, h2, hr0, hr, sq_nonneg H.trace]

private lemma det_inv_expansion_bound_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm)
    (hr : frobNorm H ≤ 1 / 12) :
    let d1 := H.trace
    let d2 := (H.trace ^ 2 - frobNorm H ^ 2) / 2
    |(1 + H).det⁻¹ - (1 - d1 + d1 ^ 2 - d2)| ≤ 520 * frobNorm H ^ 3 := by
  intro d1 d2
  have hr0 := frobNorm_nonneg_q3 H
  have hd_half := one_add_det_ge_half_q3 H hr
  have hd_pos : 0 < (1 + H).det := by linarith
  have hdet := det_one_add_bound_q3 H (by linarith)
  rw [trace_mul_self_of_isSymm_q3 H hH] at hdet
  set Rdet := (1 + H).det - (1 + d1 + d2)
  have hRdet : |Rdet| ≤ 120 * frobNorm H ^ 3 := hdet
  have hd_eq : (1 + H).det = 1 + d1 + d2 + Rdet := by dsimp [Rdet]; ring
  have hd1 : |d1| ≤ 2 * frobNorm H := abs_trace_le_frobNorm_q3 H
  have hd2 : |d2| ≤ (5 / 2 : ℝ) * frobNorm H ^ 2 := by
    dsimp [d2]
    have htr_sq : d1 ^ 2 ≤ 4 * frobNorm H ^ 2 := by
      have : |d1| ^ 2 ≤ (2 * frobNorm H) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd1 2
      rw [sq_abs] at this; linarith
    rw [abs_le]; constructor <;> nlinarith only [htr_sq, sq_nonneg d1, sq_nonneg (frobNorm H)]
  have halg : (1 + H).det⁻¹ - (1 - d1 + d1 ^ 2 - d2) =
      -(1 + H).det⁻¹ * (d1 ^ 3 - 2 * d1 * d2 + d1 ^ 2 * d2 - d2 ^ 2 +
        Rdet * (1 - d1 + d1 ^ 2 - d2)) := by
    field_simp [hd_pos.ne']; rw [hd_eq]; ring
  rw [halg, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hd_pos)]
  have hinv_le : (1 + H).det⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hd_pos (by norm_num)]; linarith
  have hA_le : |1 - d1 + d1 ^ 2 - d2| ≤ 2 := by
    have h1 : |d1| ≤ 1 / 6 := by linarith
    have h2 : d1 ^ 2 ≤ 1 / 36 := by nlinarith only [h1, abs_nonneg d1, sq_abs d1]
    have h3 : |d2| ≤ 5 / 288 := by
      have : frobNorm H ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      linarith
    rw [abs_le]
    constructor <;>
      linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h3).1, (abs_le.mp h3).2, sq_nonneg d1]
  have h1 : |d1 ^ 3| ≤ 8 * frobNorm H ^ 3 := by
    rw [abs_pow]
    calc |d1| ^ 3 ≤ (2 * frobNorm H) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hd1 3
      _ = 8 * frobNorm H ^ 3 := by ring
  have h2 : |2 * d1 * d2| ≤ 10 * frobNorm H ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |d1| * |d2| ≤ 2 * (2 * frobNorm H) * ((5 / 2 : ℝ) * frobNorm H ^ 2) := by gcongr
      _ = 10 * frobNorm H ^ 3 := by ring
  have h3 : |d1 ^ 2 * d2| ≤ frobNorm H ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |d1| ^ 2 * |d2| ≤ (2 * frobNorm H) ^ 2 * ((5 / 2 : ℝ) * frobNorm H ^ 2) := by gcongr
      _ = 10 * frobNorm H * frobNorm H ^ 3 := by ring
      _ ≤ 1 * frobNorm H ^ 3 := by gcongr; linarith
      _ = frobNorm H ^ 3 := one_mul _
  have h4 : |d2 ^ 2| ≤ frobNorm H ^ 3 := by
    rw [abs_pow]
    calc |d2| ^ 2 ≤ ((5 / 2 : ℝ) * frobNorm H ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd2 2
      _ = (25 / 4 : ℝ) * frobNorm H * frobNorm H ^ 3 := by ring
      _ ≤ 1 * frobNorm H ^ 3 := by gcongr; linarith
      _ = frobNorm H ^ 3 := one_mul _
  have h5 : |Rdet * (1 - d1 + d1 ^ 2 - d2)| ≤ 240 * frobNorm H ^ 3 := by
    rw [abs_mul]
    calc |Rdet| * |1 - d1 + d1 ^ 2 - d2| ≤ (120 * frobNorm H ^ 3) * 2 := by gcongr
      _ = 240 * frobNorm H ^ 3 := by ring
  have hsum : |d1 ^ 3 - 2 * d1 * d2 + d1 ^ 2 * d2 - d2 ^ 2 + Rdet * (1 - d1 + d1 ^ 2 - d2)| ≤
      260 * frobNorm H ^ 3 := by
    have htri := abs_add_le (d1 ^ 3 - 2 * d1 * d2 + d1 ^ 2 * d2 - d2 ^ 2)
      (Rdet * (1 - d1 + d1 ^ 2 - d2))
    have htri2 := abs_sub (d1 ^ 3 - 2 * d1 * d2 + d1 ^ 2 * d2) (d2 ^ 2)
    have htri3 := abs_add_le (d1 ^ 3 - 2 * d1 * d2) (d1 ^ 2 * d2)
    have htri4 := abs_sub (d1 ^ 3) (2 * d1 * d2)
    linarith only [h1, h2, h3, h4, h5, htri, htri2, htri3, htri4]
  calc (1 + H).det⁻¹ * |d1 ^ 3 - 2 * d1 * d2 + d1 ^ 2 * d2 - d2 ^ 2 +
          Rdet * (1 - d1 + d1 ^ 2 - d2)|
      ≤ 2 * (260 * frobNorm H ^ 3) := by gcongr
    _ = 520 * frobNorm H ^ 3 := by ring

private lemma norm_inv_one_add_le_q3 (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hr : frobNorm H ≤ 1 / 12) (v : E4) :
    ‖(1 + H)⁻¹.toEuclideanLin v‖ ≤ 2 * ‖v‖ := by
  have hd_pos : 0 < (1 + H).det := by linarith [one_add_det_ge_half_q3 H hr]
  have hmul : (1 + H) * (1 + H)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + H) (isUnit_iff_ne_zero.mpr hd_pos.ne')
  set z := (1 + H)⁻¹.toEuclideanLin v
  have hv : v = z + H.toEuclideanLin z := by
    have h1 : (1 + H).toEuclideanLin z = v := by
      rw [← toEuclideanLin_mul_apply_q3, hmul, toEuclideanLin_one_q3]
    simp only [map_add, LinearMap.add_apply, toEuclideanLin_one_q3] at h1
    exact h1.symm
  have htri : ‖z‖ ≤ ‖v‖ + ‖H.toEuclideanLin z‖ := by
    have := norm_sub_le (z + H.toEuclideanLin z) (H.toEuclideanLin z)
    simpa [hv] using this
  have hHz : ‖H.toEuclideanLin z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    calc ‖H.toEuclideanLin z‖ ≤ frobNorm H * ‖z‖ := norm_toEuclideanLin_le_q3 H z
      _ ≤ (1 / 2 : ℝ) * ‖z‖ := by gcongr; linarith
  linarith

private lemma norm_sq_inv_one_add_expansion_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm)
    (hr : frobNorm H ≤ 1 / 12) (u : E4) :
    |‖(1 + H)⁻¹.toEuclideanLin u‖ ^ 2 -
      (‖u‖ ^ 2 - 2 * ⟪u, H.toEuclideanLin u⟫_ℝ + 3 * ‖H.toEuclideanLin u‖ ^ 2)| ≤
      10 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by
  have hr0 : 0 ≤ frobNorm H := frobNorm_nonneg_q3 H
  have hd_pos : 0 < (1 + H).det := by linarith [one_add_det_ge_half_q3 H hr]
  have hmul : (1 + H)⁻¹ * (1 + H) = 1 :=
    Matrix.nonsing_inv_mul (1 + H) (isUnit_iff_ne_zero.mpr hd_pos.ne')
  let w : E4 := -((1 + H)⁻¹.toEuclideanLin (H.toEuclideanLin (H.toEuclideanLin (H.toEuclideanLin u))))
  have hdecomp : (1 + H)⁻¹.toEuclideanLin u =
      u - H.toEuclideanLin u + H.toEuclideanLin (H.toEuclideanLin u) + w := by
    have hmat : (1 + H) * (1 - H + H * H) = 1 + H * H * H := by noncomm_ring
    have hmat2 : (1 + H)⁻¹ = (1 - H + H * H) - (1 + H)⁻¹ * (H * H * H) := by
      have h1 : (1 + H)⁻¹ * ((1 + H) * (1 - H + H * H)) = (1 + H)⁻¹ * (1 + H * H * H) := by
        rw [hmat]
      rw [← Matrix.mul_assoc, hmul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one] at h1
      exact eq_sub_of_add_eq h1.symm
    rw [hmat2]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      toEuclideanLin_one_q3, toEuclideanLin_mul_apply_q3]
    simp only [w, sub_eq_add_neg]
  have hw : ‖w‖ ≤ 2 * frobNorm H ^ 3 * ‖u‖ := by
    dsimp [w]; rw [norm_neg]
    calc ‖(1 + H)⁻¹.toEuclideanLin (H.toEuclideanLin (H.toEuclideanLin (H.toEuclideanLin u)))‖
        ≤ 2 * ‖H.toEuclideanLin (H.toEuclideanLin (H.toEuclideanLin u))‖ :=
          norm_inv_one_add_le_q3 H hr _
      _ ≤ 2 * (frobNorm H * ‖H.toEuclideanLin (H.toEuclideanLin u)‖) := by
          gcongr; exact norm_toEuclideanLin_le_q3 H _
      _ ≤ 2 * (frobNorm H * (frobNorm H * ‖H.toEuclideanLin u‖)) := by
          gcongr; exact norm_toEuclideanLin_le_q3 H _
      _ ≤ 2 * (frobNorm H * (frobNorm H * (frobNorm H * ‖u‖))) := by
          gcongr; exact norm_toEuclideanLin_le_q3 H _
      _ = 2 * frobNorm H ^ 3 * ‖u‖ := by ring
  set Hu := H.toEuclideanLin u
  set H2u := H.toEuclideanLin Hu
  have hHu : ‖Hu‖ ≤ frobNorm H * ‖u‖ := norm_toEuclideanLin_le_q3 H u
  have hH2u : ‖H2u‖ ≤ frobNorm H ^ 2 * ‖u‖ := by
    calc ‖H2u‖ ≤ frobNorm H * ‖Hu‖ := norm_toEuclideanLin_le_q3 H Hu
      _ ≤ frobNorm H * (frobNorm H * ‖u‖) := by gcongr
      _ = frobNorm H ^ 2 * ‖u‖ := by ring
  have hinner_H2 : ⟪u, H2u⟫_ℝ = ‖Hu‖ ^ 2 := by
    rw [inner_toEuclideanLin_symm_q3 H hH, real_inner_self_eq_norm_sq]
  have hexp : ‖(1 + H)⁻¹.toEuclideanLin u‖ ^ 2 -
      (‖u‖ ^ 2 - 2 * ⟪u, Hu⟫_ℝ + 3 * ‖Hu‖ ^ 2) =
      2 * ⟪u, w⟫_ℝ - 2 * ⟪Hu, H2u⟫_ℝ - 2 * ⟪Hu, w⟫_ℝ + ‖H2u + w‖ ^ 2 := by
    rw [hdecomp, show u - Hu + H2u + w = (u - Hu) + (H2u + w) by abel,
      norm_add_sq_real, norm_sub_sq_real, inner_sub_left, inner_add_right, inner_add_right,
      hinner_H2]
    ring
  rw [hexp]
  have t1 : |2 * ⟪u, w⟫_ℝ| ≤ 4 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |⟪u, w⟫_ℝ| ≤ 2 * (‖u‖ * ‖w‖) := by gcongr; exact abs_real_inner_le_norm u w
      _ ≤ 2 * (‖u‖ * (2 * frobNorm H ^ 3 * ‖u‖)) := by gcongr
      _ = 4 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by ring
  have t2 : |2 * ⟪Hu, H2u⟫_ℝ| ≤ 2 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |⟪Hu, H2u⟫_ℝ| ≤ 2 * (‖Hu‖ * ‖H2u‖) := by gcongr; exact abs_real_inner_le_norm Hu H2u
      _ ≤ 2 * ((frobNorm H * ‖u‖) * (frobNorm H ^ 2 * ‖u‖)) := by gcongr
      _ = 2 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by ring
  have t3 : |2 * ⟪Hu, w⟫_ℝ| ≤ 2 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |⟪Hu, w⟫_ℝ| ≤ 2 * (‖Hu‖ * ‖w‖) := by gcongr; exact abs_real_inner_le_norm Hu w
      _ ≤ 2 * ((frobNorm H * ‖u‖) * (2 * frobNorm H ^ 3 * ‖u‖)) := by gcongr
      _ = 4 * frobNorm H * (frobNorm H ^ 3 * ‖u‖ ^ 2) := by ring
      _ ≤ 2 * (frobNorm H ^ 3 * ‖u‖ ^ 2) := by gcongr; linarith
      _ = 2 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by ring
  have t4 : ‖H2u + w‖ ^ 2 ≤ 2 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by
    have hnorm : ‖H2u + w‖ ≤ 2 * frobNorm H ^ 2 * ‖u‖ := by
      calc ‖H2u + w‖ ≤ ‖H2u‖ + ‖w‖ := norm_add_le H2u w
        _ ≤ frobNorm H ^ 2 * ‖u‖ + 2 * frobNorm H ^ 3 * ‖u‖ := by linarith
        _ = (1 + 2 * frobNorm H) * (frobNorm H ^ 2 * ‖u‖) := by ring
        _ ≤ 2 * (frobNorm H ^ 2 * ‖u‖) := by gcongr; linarith
        _ = 2 * frobNorm H ^ 2 * ‖u‖ := by ring
    calc ‖H2u + w‖ ^ 2 ≤ (2 * frobNorm H ^ 2 * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 4 * frobNorm H * (frobNorm H ^ 3 * ‖u‖ ^ 2) := by ring
      _ ≤ 2 * (frobNorm H ^ 3 * ‖u‖ ^ 2) := by gcongr; linarith
      _ = 2 * frobNorm H ^ 3 * ‖u‖ ^ 2 := by ring
  have htri1 := abs_add_le (2 * ⟪u, w⟫_ℝ - 2 * ⟪Hu, H2u⟫_ℝ - 2 * ⟪Hu, w⟫_ℝ) (‖H2u + w‖ ^ 2)
  have htri2 := abs_sub (2 * ⟪u, w⟫_ℝ - 2 * ⟪Hu, H2u⟫_ℝ) (2 * ⟪Hu, w⟫_ℝ)
  have htri3 := abs_sub (2 * ⟪u, w⟫_ℝ) (2 * ⟪Hu, H2u⟫_ℝ)
  rw [abs_of_nonneg (sq_nonneg ‖H2u + w‖)] at htri1
  linarith only [t1, t2, t3, t4, htri1, htri2, htri3]

private lemma norm_sq_inv_one_add_close_q3 (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm)
    (hr : frobNorm H ≤ 1 / 12) (u : E4) :
    |‖(1 + H)⁻¹.toEuclideanLin u‖ ^ 2 - ‖u‖ ^ 2| ≤ 3 * frobNorm H * ‖u‖ ^ 2 := by
  have hexp := norm_sq_inv_one_add_expansion_q3 H hH hr u
  have h1 := abs_inner_toEuclideanLin_le_q3 H u
  have h2 : ‖H.toEuclideanLin u‖ ^ 2 ≤ frobNorm H ^ 2 * ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_q3 H u) 2
    simpa [mul_pow] using this
  have hr0 := frobNorm_nonneg_q3 H
  have hu2 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  have hrem : 3 * frobNorm H ^ 2 * ‖u‖ ^ 2 + 10 * frobNorm H ^ 3 * ‖u‖ ^ 2 ≤
      frobNorm H * ‖u‖ ^ 2 := by
    have hcoeff : 3 * frobNorm H + 10 * frobNorm H ^ 2 ≤ 1 := by
      have : frobNorm H ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      linarith
    have : (3 * frobNorm H + 10 * frobNorm H ^ 2) * (frobNorm H * ‖u‖ ^ 2) ≤
        1 * (frobNorm H * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hr0 hu2)
    linarith
  have hsub : ‖(1 + H)⁻¹.toEuclideanLin u‖ ^ 2 - ‖u‖ ^ 2 =
      (‖(1 + H)⁻¹.toEuclideanLin u‖ ^ 2 -
        (‖u‖ ^ 2 - 2 * ⟪u, H.toEuclideanLin u⟫_ℝ + 3 * ‖H.toEuclideanLin u‖ ^ 2)) +
      (-2 * ⟪u, H.toEuclideanLin u⟫_ℝ + 3 * ‖H.toEuclideanLin u‖ ^ 2) := by ring
  rw [hsub]
  have htri1 := abs_add_le
    (‖(1 + H)⁻¹.toEuclideanLin u‖ ^ 2 -
      (‖u‖ ^ 2 - 2 * ⟪u, H.toEuclideanLin u⟫_ℝ + 3 * ‖H.toEuclideanLin u‖ ^ 2))
    (-2 * ⟪u, H.toEuclideanLin u⟫_ℝ + 3 * ‖H.toEuclideanLin u‖ ^ 2)
  have htri2 := abs_add_le (-2 * ⟪u, H.toEuclideanLin u⟫_ℝ) (3 * ‖H.toEuclideanLin u‖ ^ 2)
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by positivity : 0 ≤ 3 * ‖H.toEuclideanLin u‖ ^ 2)] at htri2
  linarith only [hexp, h1, h2, hrem, htri1, htri2]

/-! ### 1D second-order Taylor and derivatives along `s ↦ 1 + s • H` -/

private lemma abs_sub_linear_le_of_second_deriv_q3 {f f' f'' : ℝ → ℝ} {C : ℝ}
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f'' s| ≤ C) :
    |f 1 - f 0 - f' 0| ≤ C := by
  let g : ℝ → ℝ := fun s => f s - f 0 - s * f' 0
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (f' s - f' 0) s := fun s hs => by
    have hlin : HasDerivAt (fun x => x * f' 0) (f' 0) s := by
      simpa using (hasDerivAt_id s).mul_const (f' 0)
    exact ((h1 s hs).sub_const (f 0)).sub hlin
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g (fun s => f' s - f' 0)
    (by norm_num : (0 : ℝ) < 1)
    (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => hg_deriv s ⟨hs.1.le, hs.2.le⟩)
  have heq₁ : f 1 - f 0 - f' 0 = f' c₁ - f' 0 := by
    have : f' c₁ - f' 0 = (g 1 - g 0) / (1 - 0) := hslope₁
    simp only [g, one_mul, zero_mul, sub_zero, sub_self, div_one] at this
    exact this.symm
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f' f'' hc₁.1
    (fun s hs => (h2 s ⟨hs.1, hs.2.trans hc₁.2.le⟩).continuousAt.continuousWithinAt)
    (fun s hs => h2 s ⟨hs.1.le, hs.2.le.trans hc₁.2.le⟩)
  have heq₂ : f' c₁ - f' 0 = f'' c₂ * c₁ := by
    have : f'' c₂ = (f' c₁ - f' 0) / (c₁ - 0) := hslope₂
    rw [sub_zero] at this
    exact ((eq_div_iff hc₁.1.ne').mp this).symm
  rw [heq₁, heq₂, abs_mul, abs_of_pos hc₁.1]
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hb c₂ ⟨hc₂.1.le, hc₂.2.le.trans hc₁.2.le⟩)
  calc |f'' c₂| * c₁ ≤ C * 1 := mul_le_mul (hb c₂ ⟨hc₂.1.le, hc₂.2.le.trans hc₁.2.le⟩) hc₁.2.le hc₁.1.le hC_nn
    _ = C := mul_one C

/-- Product rule for `s ↦ (1 + s • Ht)⁻¹.toEuclideanLin (g s)` on `s₀ ∈ [0, 1]`
when `frobNorm Ht ≤ 1 / 24`. -/
private lemma hasDerivAt_inv_one_add_smul_apply_q3 (Ht : Matrix (Fin 4) (Fin 4) ℝ)
    (hHt : frobNorm Ht ≤ 1 / 24) {g : ℝ → E4} {g' : E4} {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hg : HasDerivAt g g' s₀) :
    HasDerivAt (fun s => (1 + s • Ht)⁻¹.toEuclideanLin (g s))
      ((1 + s₀ • Ht)⁻¹.toEuclideanLin g' -
        (1 + s₀ • Ht)⁻¹.toEuclideanLin (Ht.toEuclideanLin ((1 + s₀ • Ht)⁻¹.toEuclideanLin (g s₀)))) s₀ := by
  let A : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s => (1 + s • Ht)⁻¹
  let L : E4 := (A s₀).toEuclideanLin g' -
    (A s₀).toEuclideanLin (Ht.toEuclideanLin ((A s₀).toEuclideanLin (g s₀)))
  have hsmall : ∀ s : ℝ, |s| ≤ 3 / 2 → frobNorm (s • Ht) ≤ 1 / 12 := fun s hs => by
    rw [frobNorm_smul_q3]
    have hnn := frobNorm_nonneg_q3 Ht
    nlinarith only [hs, hHt, hnn, abs_nonneg s]
  have hs₀_small : frobNorm (s₀ • Ht) ≤ 1 / 12 := hsmall s₀ (by rw [abs_of_nonneg hs₀.1]; linarith [hs₀.2])
  have hA0_unit : IsUnit (1 + s₀ • Ht).det :=
    isUnit_iff_ne_zero.mpr (by linarith [one_add_det_ge_half_q3 (s₀ • Ht) hs₀_small])
  have hA0_mul : (1 + s₀ • Ht) * A s₀ = 1 := Matrix.mul_nonsing_inv _ hA0_unit
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [← tendsto_sub_nhds_zero_iff]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hslope_g : Tendsto (fun h : ℝ => ‖h⁻¹ • (g (s₀ + h) - g s₀) - g'‖)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_sub_nhds_zero_iff.mpr (hasDerivAt_iff_tendsto_slope_zero.mp hg))
  let Cconst : ℝ := 4 * frobNorm Ht * (‖g'‖ + ‖Ht.toEuclideanLin ((A s₀).toEuclideanLin (g s₀))‖)
  have hdom : Tendsto (fun h : ℝ => 2 * ‖h⁻¹ • (g (s₀ + h) - g s₀) - g'‖ + Cconst * |h|)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h1 : Tendsto (fun h : ℝ => 2 * ‖h⁻¹ • (g (s₀ + h) - g s₀) - g'‖)
        (nhdsWithin 0 {0}ᶜ) (nhds (2 * 0)) := hslope_g.const_mul 2
    have h2 : Tendsto (fun h : ℝ => Cconst * |h|) (nhdsWithin 0 {0}ᶜ) (nhds (Cconst * |0|)) :=
      ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul Cconst
    simpa using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
  have hnhds : {h : ℝ | |h| < 1 / 2} ∈ nhdsWithin (0 : ℝ) {0}ᶜ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2) |>
      Filter.mem_of_superset <| fun x hx => by simpa [Metric.mem_ball, Real.dist_eq] using hx)
  filter_upwards [hnhds, self_mem_nhdsWithin] with h hh hne
  have hne' : h ≠ 0 := by simpa using hne
  have hs_small : frobNorm ((s₀ + h) • Ht) ≤ 1 / 12 := hsmall (s₀ + h) (by
    have htri := abs_add_le s₀ h
    rw [abs_of_nonneg hs₀.1] at htri; linarith [hs₀.2])
  have hAs_unit : IsUnit (1 + (s₀ + h) • Ht).det :=
    isUnit_iff_ne_zero.mpr (by linarith [one_add_det_ge_half_q3 ((s₀ + h) • Ht) hs_small])
  have hAs_mul : A (s₀ + h) * (1 + (s₀ + h) • Ht) = 1 := Matrix.nonsing_inv_mul _ hAs_unit
  have hAdiff : A (s₀ + h) - A s₀ = (-h) • (A (s₀ + h) * Ht * A s₀) := by
    have hstep : (1 + (s₀ + h) • Ht) * A s₀ = 1 + h • (Ht * A s₀) := by
      rw [add_smul, ← add_assoc, Matrix.add_mul, hA0_mul, Matrix.smul_mul]
    have hstep2 : A (s₀ + h) * ((1 + (s₀ + h) • Ht) * A s₀) = A (s₀ + h) * (1 + h • (Ht * A s₀)) := by
      rw [hstep]
    rw [← Matrix.mul_assoc, hAs_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, ← Matrix.mul_assoc] at hstep2
    have hsub : A s₀ - A (s₀ + h) = h • (A (s₀ + h) * Ht * A s₀) := (eq_sub_of_add_eq' hstep2.symm).symm
    have hneg : A (s₀ + h) - A s₀ = -(A s₀ - A (s₀ + h)) := by abel
    rw [hneg, hsub, neg_smul]
  have hAdiff_norm : ∀ w : E4, ‖(A (s₀ + h) - A s₀).toEuclideanLin w‖ ≤ 4 * frobNorm Ht * |h| * ‖w‖ := by
    intro w
    have hHt0 : 0 ≤ frobNorm Ht := frobNorm_nonneg_q3 Ht
    rw [hAdiff]
    simp only [map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply_q3, norm_smul,
      Real.norm_eq_abs, abs_neg]
    calc |h| * ‖(A (s₀ + h)).toEuclideanLin (Ht.toEuclideanLin ((A s₀).toEuclideanLin w))‖
        ≤ |h| * (2 * ‖Ht.toEuclideanLin ((A s₀).toEuclideanLin w)‖) := by
          gcongr; exact norm_inv_one_add_le_q3 ((s₀ + h) • Ht) hs_small _
      _ ≤ |h| * (2 * (frobNorm Ht * ‖(A s₀).toEuclideanLin w‖)) := by
          gcongr; exact norm_toEuclideanLin_le_q3 Ht _
      _ ≤ |h| * (2 * (frobNorm Ht * (2 * ‖w‖))) := by
          gcongr; exact norm_inv_one_add_le_q3 (s₀ • Ht) hs₀_small _
      _ = 4 * frobNorm Ht * |h| * ‖w‖ := by ring
  have hdecomp : h⁻¹ • ((A (s₀ + h)).toEuclideanLin (g (s₀ + h)) - (A s₀).toEuclideanLin (g s₀)) - L =
      (A (s₀ + h)).toEuclideanLin (h⁻¹ • (g (s₀ + h) - g s₀) - g') +
      (A (s₀ + h) - A s₀).toEuclideanLin g' -
      (A (s₀ + h) - A s₀).toEuclideanLin (Ht.toEuclideanLin ((A s₀).toEuclideanLin (g s₀))) := by
    have h1 : (A (s₀ + h)).toEuclideanLin (g (s₀ + h)) - (A s₀).toEuclideanLin (g s₀) =
        (A (s₀ + h)).toEuclideanLin (g (s₀ + h) - g s₀) +
        (A (s₀ + h) - A s₀).toEuclideanLin (g s₀) := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    have h2 : (A (s₀ + h) - A s₀).toEuclideanLin (g s₀) =
        (-h) • (A (s₀ + h)).toEuclideanLin (Ht.toEuclideanLin ((A s₀).toEuclideanLin (g s₀))) := by
      rw [hAdiff]; simp
    rw [h1, h2, smul_add, ← map_smul, smul_smul, mul_neg, inv_mul_cancel₀ hne', neg_one_smul]
    simp only [L, map_sub, LinearMap.sub_apply]
    abel
  change ‖h⁻¹ • ((A (s₀ + h)).toEuclideanLin (g (s₀ + h)) - (A s₀).toEuclideanLin (g s₀)) - L‖ ≤ _
  rw [hdecomp]
  have htri1 := norm_sub_le
    ((A (s₀ + h)).toEuclideanLin (h⁻¹ • (g (s₀ + h) - g s₀) - g') +
      (A (s₀ + h) - A s₀).toEuclideanLin g')
    ((A (s₀ + h) - A s₀).toEuclideanLin (Ht.toEuclideanLin ((A s₀).toEuclideanLin (g s₀))))
  have htri2 := norm_add_le
    ((A (s₀ + h)).toEuclideanLin (h⁻¹ • (g (s₀ + h) - g s₀) - g'))
    ((A (s₀ + h) - A s₀).toEuclideanLin g')
  have hb1 := norm_inv_one_add_le_q3 ((s₀ + h) • Ht) hs_small (h⁻¹ • (g (s₀ + h) - g s₀) - g')
  have hb2 := hAdiff_norm g'
  have hb3 := hAdiff_norm (Ht.toEuclideanLin ((A s₀).toEuclideanLin (g s₀)))
  dsimp [Cconst]
  linarith only [htri1, htri2, hb1, hb2, hb3]

/-- First and second derivatives of `s ↦ (1 + s • H).det` on `s ∈ [0, 1]`, with uniform bounds. -/
private lemma det_one_add_smul_derivs_q3 (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hr : frobNorm H ≤ 1 / 12) :
    ∃ J' J'' : ℝ → ℝ,
      J' 0 = H.trace ∧
      (∀ s : ℝ, HasDerivAt (fun x => (1 + x • H).det) (J' s) s) ∧
      (∀ s : ℝ, HasDerivAt J' (J'' s) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |J' s| ≤ 192 * frobNorm H) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |J'' s| ≤ 576 * frobNorm H ^ 2) := by
  let δ : Equiv.Perm (Fin 4) → Fin 4 → ℝ := fun σ i => if σ i = i then 1 else 0
  let h : Equiv.Perm (Fin 4) → Fin 4 → ℝ := fun σ i => H (σ i) i
  let f : Equiv.Perm (Fin 4) → Fin 4 → ℝ → ℝ := fun σ i s => δ σ i + s * h σ i
  let sgn : Equiv.Perm (Fin 4) → ℝ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ)
  let t0 : Equiv.Perm (Fin 4) → ℝ → ℝ := fun σ s =>
    sgn σ * (f σ 0 s * f σ 1 s * f σ 2 s * f σ 3 s)
  let t1 : Equiv.Perm (Fin 4) → ℝ → ℝ := fun σ s =>
    sgn σ * (h σ 0 * f σ 1 s * f σ 2 s * f σ 3 s + f σ 0 s * h σ 1 * f σ 2 s * f σ 3 s +
      f σ 0 s * f σ 1 s * h σ 2 * f σ 3 s + f σ 0 s * f σ 1 s * f σ 2 s * h σ 3)
  let t2 : Equiv.Perm (Fin 4) → ℝ → ℝ := fun σ s =>
    sgn σ * (2 * (h σ 0 * h σ 1 * f σ 2 s * f σ 3 s + h σ 0 * f σ 1 s * h σ 2 * f σ 3 s +
      h σ 0 * f σ 1 s * f σ 2 s * h σ 3 + f σ 0 s * h σ 1 * h σ 2 * f σ 3 s +
      f σ 0 s * h σ 1 * f σ 2 s * h σ 3 + f σ 0 s * f σ 1 s * h σ 2 * h σ 3))
  refine ⟨fun s => ∑ σ : Equiv.Perm (Fin 4), t1 σ s,
    fun s => ∑ σ : Equiv.Perm (Fin 4), t2 σ s, ?_, ?_, ?_, ?_, ?_⟩
  · -- `J' 0 = H.trace`
    have hnot1 : ∀ σ : Equiv.Perm (Fin 4), σ ≠ 1 → t1 σ 0 = 0 := by
      intro σ hσ
      have hne2 : (σ 1 ≠ 1 ∨ σ 2 ≠ 2 ∨ σ 3 ≠ 3) ∧ (σ 0 ≠ 0 ∨ σ 2 ≠ 2 ∨ σ 3 ≠ 3) ∧
          (σ 0 ≠ 0 ∨ σ 1 ≠ 1 ∨ σ 3 ≠ 3) ∧ (σ 0 ≠ 0 ∨ σ 1 ≠ 1 ∨ σ 2 ≠ 2) := by
        revert σ hσ; decide
      have htri0 : ∀ a b c : Fin 4, (σ a ≠ a ∨ σ b ≠ b ∨ σ c ≠ c) →
          δ σ a * δ σ b * δ σ c = 0 := by
        intro a b c habc
        rcases habc with h | h | h <;> simp [δ, h]
      dsimp [t1, f]
      simp only [zero_mul, add_zero]
      have p0 := htri0 1 2 3 hne2.1
      have p1 := htri0 0 2 3 hne2.2.1
      have p2 := htri0 0 1 3 hne2.2.2.1
      have p3 := htri0 0 1 2 hne2.2.2.2
      have hinner : h σ 0 * δ σ 1 * δ σ 2 * δ σ 3 + δ σ 0 * h σ 1 * δ σ 2 * δ σ 3 +
          δ σ 0 * δ σ 1 * h σ 2 * δ σ 3 + δ σ 0 * δ σ 1 * δ σ 2 * h σ 3 = 0 := by
        linear_combination h σ 0 * p0 + h σ 1 * p1 + h σ 2 * p2 + h σ 3 * p3
      rw [hinner, mul_zero]
    dsimp only
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 4)) (fun σ _ hσ => hnot1 σ hσ) (by simp)]
    simp [t1, sgn, f, δ, h, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  · -- `HasDerivAt J (J' s) s`
    intro s
    have hdet_eq : (fun x : ℝ => (1 + x • H).det) = fun x => ∑ σ : Equiv.Perm (Fin 4), t0 σ x := by
      ext x
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
      simp [t0, sgn, f, δ, h, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply]
    rw [hdet_eq]
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hf : ∀ i : Fin 4, HasDerivAt (f σ i) (h σ i) s := fun i => by
      simpa [f] using ((hasDerivAt_id s).mul_const (h σ i)).const_add (δ σ i)
    have hprod := (((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)
    convert hprod.const_mul (sgn σ) using 1
    dsimp [t1]; ring
  · -- `HasDerivAt J' (J'' s) s`
    intro s
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hf : ∀ i : Fin 4, HasDerivAt (f σ i) (h σ i) s := fun i => by
      simpa [f] using ((hasDerivAt_id s).mul_const (h σ i)).const_add (δ σ i)
    have ha := (((hf 1).const_mul (h σ 0)).mul (hf 2)).mul (hf 3)
    have hb := ((((hf 0).mul_const (h σ 1)).mul (hf 2)).mul (hf 3))
    have hc := ((((hf 0).mul (hf 1)).mul_const (h σ 2)).mul (hf 3))
    have hd := (((hf 0).mul (hf 1)).mul (hf 2)).mul_const (h σ 3)
    convert (((ha.add hb).add hc).add hd).const_mul (sgn σ) using 1
    dsimp [t2]; ring
  · -- `|J' s| ≤ 192 * frobNorm H`
    intro s hs
    have hfr0 := frobNorm_nonneg_q3 H
    have hfl : ∀ σ i, |f σ i s| ≤ 13 / 12 := fun σ i => by
      dsimp [f, δ, h]
      have h1 : |if σ i = i then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      have h2 : |s * H (σ i) i| ≤ 1 / 12 := by
        rw [abs_mul, abs_of_nonneg hs.1]
        calc s * |H (σ i) i| ≤ 1 * frobNorm H := mul_le_mul hs.2 (abs_entry_le_frobNorm_q3 H _ _) (abs_nonneg _) zero_le_one
          _ ≤ 1 / 12 := by linarith
      linarith [abs_add_le (if σ i = i then (1 : ℝ) else 0) (s * H (σ i) i)]
    have hpow3 : ∀ a b c : ℝ, |a| ≤ 13 / 12 → |b| ≤ 13 / 12 → |c| ≤ 13 / 12 → |a * b * c| ≤ 2 := by
      intro a b c ha hb hc
      rw [abs_mul, abs_mul]
      calc |a| * |b| * |c| ≤ (13 / 12 : ℝ) * (13 / 12) * (13 / 12) := by gcongr
        _ ≤ 2 := by norm_num
    calc |∑ σ : Equiv.Perm (Fin 4), t1 σ s|
        ≤ ∑ σ : Equiv.Perm (Fin 4), |t1 σ s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), 8 * frobNorm H := by
          refine Finset.sum_le_sum fun σ _ => ?_
          dsimp [t1]
          rw [abs_mul]
          have hsgn : |sgn σ| = 1 := by
            dsimp [sgn]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
          rw [hsgn, one_mul]
          have hm : ∀ x a b c : ℝ, |x| ≤ frobNorm H → |a| ≤ 13 / 12 → |b| ≤ 13 / 12 → |c| ≤ 13 / 12 →
              |x * a * b * c| ≤ 2 * frobNorm H := fun x a b c hx ha hb hc => by
            rw [show x * a * b * c = x * (a * b * c) by ring, abs_mul]
            calc |x| * |a * b * c| ≤ frobNorm H * 2 :=
                mul_le_mul hx (hpow3 a b c ha hb hc) (abs_nonneg _) hfr0
              _ = 2 * frobNorm H := by ring
          have b0 := hm (h σ 0) (f σ 1 s) (f σ 2 s) (f σ 3 s) (abs_entry_le_frobNorm_q3 H _ _)
            (hfl σ 1) (hfl σ 2) (hfl σ 3)
          have b1 : |f σ 0 s * h σ 1 * f σ 2 s * f σ 3 s| ≤ 2 * frobNorm H := by
            rw [show f σ 0 s * h σ 1 * f σ 2 s * f σ 3 s = h σ 1 * f σ 0 s * f σ 2 s * f σ 3 s by ring]
            exact hm _ _ _ _ (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 0) (hfl σ 2) (hfl σ 3)
          have b2 : |f σ 0 s * f σ 1 s * h σ 2 * f σ 3 s| ≤ 2 * frobNorm H := by
            rw [show f σ 0 s * f σ 1 s * h σ 2 * f σ 3 s = h σ 2 * f σ 0 s * f σ 1 s * f σ 3 s by ring]
            exact hm _ _ _ _ (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 0) (hfl σ 1) (hfl σ 3)
          have b3 : |f σ 0 s * f σ 1 s * f σ 2 s * h σ 3| ≤ 2 * frobNorm H := by
            rw [show f σ 0 s * f σ 1 s * f σ 2 s * h σ 3 = h σ 3 * f σ 0 s * f σ 1 s * f σ 2 s by ring]
            exact hm _ _ _ _ (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 0) (hfl σ 1) (hfl σ 2)
          have tA := abs_add_le (h σ 0 * f σ 1 s * f σ 2 s * f σ 3 s + f σ 0 s * h σ 1 * f σ 2 s * f σ 3 s +
            f σ 0 s * f σ 1 s * h σ 2 * f σ 3 s) (f σ 0 s * f σ 1 s * f σ 2 s * h σ 3)
          have tB := abs_add_le (h σ 0 * f σ 1 s * f σ 2 s * f σ 3 s + f σ 0 s * h σ 1 * f σ 2 s * f σ 3 s)
            (f σ 0 s * f σ 1 s * h σ 2 * f σ 3 s)
          have tC := abs_add_le (h σ 0 * f σ 1 s * f σ 2 s * f σ 3 s) (f σ 0 s * h σ 1 * f σ 2 s * f σ 3 s)
          linarith only [b0, b1, b2, b3, tA, tB, tC]
      _ = 192 * frobNorm H := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          norm_num; ring
  · -- `|J'' s| ≤ 576 * frobNorm H ^ 2`
    intro s hs
    have hfr0 := frobNorm_nonneg_q3 H
    have hfl : ∀ σ i, |f σ i s| ≤ 13 / 12 := fun σ i => by
      dsimp [f, δ, h]
      have h1 : |if σ i = i then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      have h2 : |s * H (σ i) i| ≤ 1 / 12 := by
        rw [abs_mul, abs_of_nonneg hs.1]
        calc s * |H (σ i) i| ≤ 1 * frobNorm H := mul_le_mul hs.2 (abs_entry_le_frobNorm_q3 H _ _) (abs_nonneg _) zero_le_one
          _ ≤ 1 / 12 := by linarith
      linarith [abs_add_le (if σ i = i then (1 : ℝ) else 0) (s * H (σ i) i)]
    have hm2 : ∀ x y a b : ℝ, |x| ≤ frobNorm H → |y| ≤ frobNorm H → |a| ≤ 13 / 12 → |b| ≤ 13 / 12 →
        |x * y * a * b| ≤ 2 * frobNorm H ^ 2 := fun x y a b hx hy ha hb => by
      rw [show x * y * a * b = (x * y) * (a * b) by ring, abs_mul, abs_mul, abs_mul]
      have hxy : |x| * |y| ≤ frobNorm H ^ 2 := by
        rw [sq]; exact mul_le_mul hx hy (abs_nonneg _) hfr0
      have hab : |a| * |b| ≤ 2 := by
        calc |a| * |b| ≤ (13 / 12 : ℝ) * (13 / 12) := by gcongr
          _ ≤ 2 := by norm_num
      calc (|x| * |y|) * (|a| * |b|) ≤ frobNorm H ^ 2 * 2 :=
          mul_le_mul hxy hab (by positivity) (sq_nonneg _)
        _ = 2 * frobNorm H ^ 2 := by ring
    calc |∑ σ : Equiv.Perm (Fin 4), t2 σ s|
        ≤ ∑ σ : Equiv.Perm (Fin 4), |t2 σ s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), 24 * frobNorm H ^ 2 := by
          refine Finset.sum_le_sum fun σ _ => ?_
          dsimp [t2]
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hsgn : |sgn σ| = 1 := by
            dsimp [sgn]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
          rw [hsgn, one_mul]
          have b01 := hm2 (h σ 0) (h σ 1) (f σ 2 s) (f σ 3 s)
            (abs_entry_le_frobNorm_q3 H _ _) (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 2) (hfl σ 3)
          have b02 : |h σ 0 * f σ 1 s * h σ 2 * f σ 3 s| ≤ 2 * frobNorm H ^ 2 := by
            rw [show h σ 0 * f σ 1 s * h σ 2 * f σ 3 s = h σ 0 * h σ 2 * f σ 1 s * f σ 3 s by ring]
            exact hm2 _ _ _ _ (abs_entry_le_frobNorm_q3 H _ _) (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 1) (hfl σ 3)
          have b03 : |h σ 0 * f σ 1 s * f σ 2 s * h σ 3| ≤ 2 * frobNorm H ^ 2 := by
            rw [show h σ 0 * f σ 1 s * f σ 2 s * h σ 3 = h σ 0 * h σ 3 * f σ 1 s * f σ 2 s by ring]
            exact hm2 _ _ _ _ (abs_entry_le_frobNorm_q3 H _ _) (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 1) (hfl σ 2)
          have b12 : |f σ 0 s * h σ 1 * h σ 2 * f σ 3 s| ≤ 2 * frobNorm H ^ 2 := by
            rw [show f σ 0 s * h σ 1 * h σ 2 * f σ 3 s = h σ 1 * h σ 2 * f σ 0 s * f σ 3 s by ring]
            exact hm2 _ _ _ _ (abs_entry_le_frobNorm_q3 H _ _) (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 0) (hfl σ 3)
          have b13 : |f σ 0 s * h σ 1 * f σ 2 s * h σ 3| ≤ 2 * frobNorm H ^ 2 := by
            rw [show f σ 0 s * h σ 1 * f σ 2 s * h σ 3 = h σ 1 * h σ 3 * f σ 0 s * f σ 2 s by ring]
            exact hm2 _ _ _ _ (abs_entry_le_frobNorm_q3 H _ _) (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 0) (hfl σ 2)
          have b23 : |f σ 0 s * f σ 1 s * h σ 2 * h σ 3| ≤ 2 * frobNorm H ^ 2 := by
            rw [show f σ 0 s * f σ 1 s * h σ 2 * h σ 3 = h σ 2 * h σ 3 * f σ 0 s * f σ 1 s by ring]
            exact hm2 _ _ _ _ (abs_entry_le_frobNorm_q3 H _ _) (abs_entry_le_frobNorm_q3 H _ _) (hfl σ 0) (hfl σ 1)
          have t1 := abs_add_le (h σ 0 * h σ 1 * f σ 2 s * f σ 3 s + h σ 0 * f σ 1 s * h σ 2 * f σ 3 s +
            h σ 0 * f σ 1 s * f σ 2 s * h σ 3 + f σ 0 s * h σ 1 * h σ 2 * f σ 3 s +
            f σ 0 s * h σ 1 * f σ 2 s * h σ 3) (f σ 0 s * f σ 1 s * h σ 2 * h σ 3)
          have t2' := abs_add_le (h σ 0 * h σ 1 * f σ 2 s * f σ 3 s + h σ 0 * f σ 1 s * h σ 2 * f σ 3 s +
            h σ 0 * f σ 1 s * f σ 2 s * h σ 3 + f σ 0 s * h σ 1 * h σ 2 * f σ 3 s)
            (f σ 0 s * h σ 1 * f σ 2 s * h σ 3)
          have t3 := abs_add_le (h σ 0 * h σ 1 * f σ 2 s * f σ 3 s + h σ 0 * f σ 1 s * h σ 2 * f σ 3 s +
            h σ 0 * f σ 1 s * f σ 2 s * h σ 3) (f σ 0 s * h σ 1 * h σ 2 * f σ 3 s)
          have t4 := abs_add_le (h σ 0 * h σ 1 * f σ 2 s * f σ 3 s + h σ 0 * f σ 1 s * h σ 2 * f σ 3 s)
            (h σ 0 * f σ 1 s * f σ 2 s * h σ 3)
          have t5 := abs_add_le (h σ 0 * h σ 1 * f σ 2 s * f σ 3 s) (h σ 0 * f σ 1 s * h σ 2 * f σ 3 s)
          linarith only [b01, b02, b03, b12, b13, b23, t1, t2', t3, t4, t5]
      _ = 576 * frobNorm H ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          norm_num; ring

/-! ### Equilibrium pressure `pStar T` and its uniform positive lower bound -/

/-- Equilibrium pressure `p_*(T)` for the auxiliary kernel `fStar T` (Appendix Q.3). -/
def pStar (T : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (M_aux + 24 * T⁻¹ - 12) +
  (1 / 2 : ℝ) * ∑' v : D4,
    if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
      (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
    else 0

private lemma pStar_tail_term_le {T : ℝ} (hT : T₀ ≤ T) (v : D4) :
    |(if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
        (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
      else 0)| ≤
      (2 / T) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
  have hT200 : (200 : ℝ) ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  split_ifs with hv
  · set x := ‖(v : E4)‖ ^ 2
    have hx4 : (4 : ℝ) ≤ x := hv
    have hcoeff : |(1 - (T / 4) * x) / T| ≤ 1 + x := by
      have hrew : (1 - (T / 4) * x) / T = T⁻¹ - x / 4 := by field_simp
      rw [hrew]
      have h1 : |T⁻¹| ≤ 1 := by
        rw [abs_of_pos (inv_pos.mpr hTpos)]
        exact inv_le_one_of_one_le₀ (by linarith)
      have h2 : |x / 4| ≤ x := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith [abs_sub T⁻¹ (x / 4)]
    have hexp_split : T * (1 - x / 2) ≤ -(T / 2) + (-25 * x) := by
      have h1 : 1 - x / 2 ≤ -(1 / 4 : ℝ) * x := by linarith
      have h2 : T * (1 - x / 2) ≤ -(T / 4) * x := by nlinarith
      have h3 : -(T / 8) * x ≤ -(T / 2) := by nlinarith
      have h4 : -(T / 8) * x ≤ -25 * x := by nlinarith
      linarith
    have hexp_T : Real.exp (-(T / 2)) ≤ 2 / T := by
      have h1 : T / 2 ≤ Real.exp (T / 2) := by linarith [Real.add_one_le_exp (T / 2)]
      rw [Real.exp_neg, show (2 : ℝ) / T = (T / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by linarith) h1
    have hexp_x : (1 + x) * Real.exp (-25 * x) ≤ Real.exp (-(1 / 24 : ℝ) * x) := by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      calc (1 + x) * Real.exp (-25 * x)
          ≤ Real.exp x * Real.exp (-25 * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = Real.exp (-24 * x) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(1 / 24 : ℝ) * x) := Real.exp_le_exp.mpr (by linarith)
    rw [show (1 - (T / 4) * x) * (Real.exp (T * (1 - x / 2)) / T) =
        ((1 - (T / 4) * x) / T) * Real.exp (T * (1 - x / 2)) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |(1 - (T / 4) * x) / T| * Real.exp (T * (1 - x / 2))
        ≤ (1 + x) * Real.exp (-(T / 2) + (-25 * x)) :=
          mul_le_mul hcoeff (Real.exp_le_exp.mpr hexp_split) (Real.exp_nonneg _) (by linarith)
      _ = Real.exp (-(T / 2)) * ((1 + x) * Real.exp (-25 * x)) := by rw [Real.exp_add]; ring
      _ ≤ (2 / T) * Real.exp (-(1 / 24 : ℝ) * x) :=
          mul_le_mul hexp_T hexp_x (by positivity) (by positivity)
  · rw [abs_zero]; positivity

lemma pStar_tail_abs_le {T : ℝ} (hT : T₀ ≤ T) :
    |(1 / 2 : ℝ) * ∑' v : D4,
      if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
        (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
      else 0| ≤ 1 / 100 := by
  have hT200 : (200 : ℝ) ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  have hTtail : 100000 * (B_inf_const + 1) ≤ T := le_trans T0_ge_tail hT
  have hB_nn : 0 ≤ B_inf_const := mul_nonneg (by norm_num) (tsum_nonneg fun _ => Real.exp_nonneg _)
  have hdom : Summable fun v : D4 => (2 / T) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
    (summable_D4_poly_exp (1 / 24) (by norm_num) 0 0).congr (fun v => by simp) |>.mul_left (2 / T)
  have hsum_abs : Summable fun v : D4 =>
      |(if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
        else 0)| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (pStar_tail_term_le hT) hdom
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
      (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
      else 0| ≤ ∑' v : D4, (2 / T) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
    have hsum_norm : Summable fun v : D4 => ‖(if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
        (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
        else 0)‖ := by
      simpa only [Real.norm_eq_abs] using hsum_abs
    have ha : |∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
        (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
        else 0| ≤ ∑' v : D4, |(if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
        (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)
        else 0)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    exact ha.trans (Summable.tsum_le_tsum (pStar_tail_term_le hT) hsum_abs hdom)
  rw [tsum_mul_left] at h1
  have hS_eq : ∑' v : D4, Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) = B_inf_const / 12 := by
    unfold B_inf_const; ring
  rw [hS_eq] at h1
  have hbound : (1 / 2 : ℝ) * ((2 / T) * (B_inf_const / 12)) ≤ 1 / 100 := by
    have : (1 / 2 : ℝ) * ((2 / T) * (B_inf_const / 12)) = B_inf_const / (12 * T) := by ring
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- Uniform positive lower bound on `pStar T` for all `T ≥ T₀`: `3 ≤ pStar T`. -/
theorem pStar_ge_three (T : ℝ) (hT : T₀ ≤ T) : (3 : ℝ) ≤ pStar T := by
  have hTpos : 0 < T := lt_of_lt_of_le T0_pos hT
  have htail := (abs_le.mp (pStar_tail_abs_le hT)).1
  have hM := M_aux_ge_20
  have hTinv : 0 < T⁻¹ := inv_pos.mpr hTpos
  unfold pStar
  linarith

/-! ### Poisson summation for `fStar T` under symmetric affine deformation `1 + H` -/

private lemma fStar_affine_poisson {T : ℝ} (hT : 0 < T) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hH : H.IsSymm) (hr : frobNorm H ≤ 1 / 12) :
    (∑' v : D4, fStar T ((1 + H).toEuclideanLin (v : E4))) =
      (1 / (2 * (1 + H).det)) *
        ∑' v : D4, hAux T ((1 / 2 : ℝ) * ‖(1 + Q0Mat * H * Q0Mat)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) := by
  have hdet_pos : 0 < (1 + H).det := by linarith [one_add_det_ge_half_q3 H hr]
  have hp := poisson_D4_schwartz_affine (fStarSchwartz T hT) (1 + H) hdet_pos
  have hf_inv : 𝓕 (fStarSchwartz T hT) = hAuxSchwartz T hT := by
    unfold fStarSchwartz; exact FourierTransform.fourier_fourierInv_eq (hAuxSchwartz T hT)
  rw [hf_inv] at hp
  simp_rw [fStarSchwartz_apply, hAuxSchwartz_apply] at hp
  have hHt_sym : (Q0Mat * H * Q0Mat).IsSymm := Q0Mat_conj_isSymm_q3 H hH
  have h1H_sym : (1 + H).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, hH.eq]
  have h1H_inv_sym : ((1 + H)⁻¹)ᵀ = (1 + H)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, h1H_sym.eq]
  have hconj_eq : 1 + H = Q0Mat * (1 + Q0Mat * H * Q0Mat) * Q0Mat := by
    symm
    calc Q0Mat * (1 + Q0Mat * H * Q0Mat) * Q0Mat
        = Q0Mat * Q0Mat + (Q0Mat * Q0Mat) * H * (Q0Mat * Q0Mat) := by noncomm_ring
      _ = 1 + H := by rw [Q0Mat_mul_self_q, Matrix.one_mul, Matrix.mul_one]
  have hHt_r : frobNorm (Q0Mat * H * Q0Mat) ≤ 1 / 12 := by
    rw [Q0Mat_conj_frobNorm_q3 H hH]; exact hr
  have hHt_det_pos : 0 < (1 + Q0Mat * H * Q0Mat).det := by
    linarith [one_add_det_ge_half_q3 (Q0Mat * H * Q0Mat) hHt_r]
  have hcomm_inv : (1 + H)⁻¹ * Q0Mat = Q0Mat * (1 + Q0Mat * H * Q0Mat)⁻¹ := by
    have hmul : (1 + H) * (Q0Mat * (1 + Q0Mat * H * Q0Mat)⁻¹) = Q0Mat := by
      calc (1 + H) * (Q0Mat * (1 + Q0Mat * H * Q0Mat)⁻¹)
          = Q0Mat * (1 + Q0Mat * H * Q0Mat) * (Q0Mat * Q0Mat) * (1 + Q0Mat * H * Q0Mat)⁻¹ := by
            rw [hconj_eq]; simp only [Matrix.mul_assoc]
        _ = Q0Mat * ((1 + Q0Mat * H * Q0Mat) * (1 + Q0Mat * H * Q0Mat)⁻¹) := by
            rw [Q0Mat_mul_self_q, Matrix.mul_one, Matrix.mul_assoc]
        _ = Q0Mat := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hHt_det_pos.ne'), Matrix.mul_one]
    calc (1 + H)⁻¹ * Q0Mat
        = (1 + H)⁻¹ * ((1 + H) * (Q0Mat * (1 + Q0Mat * H * Q0Mat)⁻¹)) := by rw [hmul]
      _ = ((1 + H)⁻¹ * (1 + H)) * (Q0Mat * (1 + Q0Mat * H * Q0Mat)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = Q0Mat * (1 + Q0Mat * H * Q0Mat)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_pos.ne'), Matrix.one_mul]
  have hnorm_v : ∀ v : D4,
      ‖(1 / Real.sqrt 2 : ℝ) • ((1 + H)⁻¹)ᵀ.toEuclideanLin (Q0Mat.toEuclideanLin (v : E4))‖ ^ 2 =
      (1 / 2 : ℝ) * ‖(1 + Q0Mat * H * Q0Mat)⁻¹.toEuclideanLin (v : E4)‖ ^ 2 := fun v => by
    rw [h1H_inv_sym, ← toEuclideanLin_mul_apply_q3, hcomm_inv, toEuclideanLin_mul_apply_q3,
      norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt (by norm_num), Q0Mat_norm_sq_q]
    ring
  simp_rw [hnorm_v] at hp
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at hp
  exact Complex.ofReal_injective hp

/-! ### Shell-1 exact quadratic + cubic lower bound -/

private lemma q3_shell1_lower {T : ℝ} (hT : T₀ ≤ T) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hH : H.IsSymm) (hr : frobNorm H ≤ 1 / 200000) :
    let Ht := Q0Mat * H * Q0Mat
    let J := (1 + H).det
    26 * frobNorm H ^ 2 - 10000 * frobNorm H ^ 3 ≤
      (1 / (2 * J)) * (∑ v ∈ d4Shell 1, hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2)) -
      12 * T⁻¹ + (12 * T⁻¹ - 6) * (J - 1) := by
  intro Ht J
  have hT200 : (200 : ℝ) ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  have hr0 := frobNorm_nonneg_q3 H
  have hr12 : frobNorm H ≤ 1 / 12 := by linarith
  have hHt_sym : Ht.IsSymm := Q0Mat_conj_isSymm_q3 H hH
  have hHt_frob : frobNorm Ht = frobNorm H := Q0Mat_conj_frobNorm_q3 H hH
  have hHt_tr : Ht.trace = H.trace := Q0Mat_conj_trace_q3 H
  have hHt_r12 : frobNorm Ht ≤ 1 / 12 := by rw [hHt_frob]; exact hr12
  obtain ⟨hK_sym, hK_tr, hfrob_split⟩ := frobNorm_split_trace_q3 H hH
  set t := H.trace
  set K := Ht - (t / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have ht_abs : |t| ≤ 2 * frobNorm H := abs_trace_le_frobNorm_q3 H
  have ht_sq : t ^ 2 ≤ 4 * frobNorm H ^ 2 := by nlinarith only [hfrob_split, frobNorm_nonneg_q3 K]
  have hK_sq : frobNorm K ^ 2 ≤ frobNorm H ^ 2 := by nlinarith only [hfrob_split, sq_nonneg t]
  have hcard1 : ((d4Shell 1).card : ℝ) = 24 := card_d4Shell_one_q3
  -- 1. Evaluate `hAux T` on `d4Shell 1`: `chiCut = 1`, `chiInf = 0`, `psiCut = 0`
  have hhAux_shell1 : ∀ v ∈ d4Shell 1,
      hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2) =
      T⁻¹ - ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 1) +
        8 * ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 1) ^ 2 := by
    intro v hv
    have hv2 : ‖v‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp hv).2
    set sv := (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2
    have hclose : |sv - 1| ≤ 3 * frobNorm H := by
      have hc := norm_sq_inv_one_add_close_q3 Ht hHt_sym hHt_r12 v
      rw [hHt_frob, hv2] at hc
      have hrew : sv - 1 = (1 / 2 : ℝ) * (‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 2) := by
        dsimp [sv]; ring
      rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
    have hchi : chiCut sv = 1 := chiCut_one_of_abs_le (by linarith)
    have hinf : chiInf sv = 0 := chiInf_zero_of_abs_le (by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hclose).1, (abs_le.mp hclose).2])
    have hpsi : psiCut sv = 0 := psiCut_zero_of_abs_ge (by
      rw [abs_of_nonneg (by positivity)]
      norm_num [deltaBump]; linarith [(abs_le.mp hclose).1])
    unfold hAux h0 hInf
    rw [hchi, hinf, hpsi]; ring
  rw [Finset.sum_congr rfl hhAux_shell1]
  -- 2. Exact isotropy sums over `d4Shell 1`
  have hsum_1 : ∑ _v ∈ d4Shell 1, (1 : ℝ) = 24 := by simp [hcard1]
  have hsum_lin : ∑ v ∈ d4Shell 1, ⟪v, Ht.toEuclideanLin v⟫_ℝ = 12 * t := by
    rw [sum_d4Shell_inner_quad_q3 1 Ht, hcard1, hHt_tr]; norm_num
  have hsum_H2 : ∑ v ∈ d4Shell 1, ‖Ht.toEuclideanLin v‖ ^ 2 = 3 * t ^ 2 + 12 * frobNorm K ^ 2 := by
    rw [d4Shell_isotropy_quad 1 Ht, hcard1, hHt_frob, hfrob_split]; ring
  have hsum_q2 : ∑ v ∈ d4Shell 1, ⟪v, Ht.toEuclideanLin v⟫_ℝ ^ 2 = 6 * t ^ 2 + 8 * frobNorm K ^ 2 := by
    have hsplit_v : ∀ v ∈ d4Shell 1,
        ⟪v, Ht.toEuclideanLin v⟫_ℝ ^ 2 =
          t ^ 2 / 4 + t * ⟪v, K.toEuclideanLin v⟫_ℝ + ⟪v, K.toEuclideanLin v⟫_ℝ ^ 2 := by
      intro v hv
      have hv2 : ‖v‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp hv).2
      have hHt_eq : Ht = K + (t / 4) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
        dsimp [K]; abel
      have hinner : ⟪v, Ht.toEuclideanLin v⟫_ℝ = ⟪v, K.toEuclideanLin v⟫_ℝ + t / 2 := by
        rw [hHt_eq]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          toEuclideanLin_one_q3, inner_add_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hv2]
        ring
      rw [hinner]; ring
    rw [Finset.sum_congr rfl hsplit_v, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard1,
      sum_d4Shell_inner_quad_q3 1 K, hK_tr, d4Shell_isotropy_quartic 1 K hK_sym hK_tr, hcard1]
    ring
  -- 3. Compare shell-1 sum against `S1_main`
  set S1H := ∑ v ∈ d4Shell 1,
    (T⁻¹ - ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 1) +
      8 * ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 1) ^ 2)
  set S1_main := 24 * T⁻¹ + 12 * t + (87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2
  have hS1_main_eq : S1_main = ∑ v ∈ d4Shell 1,
      (T⁻¹ + ⟪v, Ht.toEuclideanLin v⟫_ℝ - (3 / 2 : ℝ) * ‖Ht.toEuclideanLin v‖ ^ 2 +
        8 * ⟪v, Ht.toEuclideanLin v⟫_ℝ ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hcard1, hsum_lin, hsum_H2, hsum_q2]
    dsimp [S1_main]; ring
  have hE1 : |S1H - S1_main| ≤ 4080 * frobNorm H ^ 3 := by
    rw [hS1_main_eq]
    dsimp [S1H]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ d4Shell 1,
          |(T⁻¹ - ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 1) +
              8 * ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 1) ^ 2) -
            (T⁻¹ + ⟪v, Ht.toEuclideanLin v⟫_ℝ - (3 / 2 : ℝ) * ‖Ht.toEuclideanLin v‖ ^ 2 +
              8 * ⟪v, Ht.toEuclideanLin v⟫_ℝ ^ 2)|
        ≤ ∑ _v ∈ d4Shell 1, (170 * frobNorm H ^ 3) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv2 : ‖v‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp hv).2
          set uv := (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 1
          set av := -⟪v, Ht.toEuclideanLin v⟫_ℝ
          set bv := (3 / 2 : ℝ) * ‖Ht.toEuclideanLin v‖ ^ 2
          set ev := uv - (av + bv)
          have hev : |ev| ≤ 10 * frobNorm H ^ 3 := by
            have hex := norm_sq_inv_one_add_expansion_q3 Ht hHt_sym hHt_r12 v
            rw [hHt_frob, hv2] at hex
            have hrew : ev = (1 / 2 : ℝ) * (‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 -
                (2 - 2 * ⟪v, Ht.toEuclideanLin v⟫_ℝ + 3 * ‖Ht.toEuclideanLin v‖ ^ 2)) := by
              dsimp [ev, uv, av, bv]; ring
            rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
          have hav : |av| ≤ 2 * frobNorm H := by
            dsimp [av]; rw [abs_neg]
            have := abs_inner_toEuclideanLin_le_q3 Ht v
            rw [hHt_frob, hv2] at this; linarith
          have hbv_nn : 0 ≤ bv := by positivity
          have hbv : bv ≤ 3 * frobNorm H ^ 2 := by
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_q3 Ht v) 2
            rw [mul_pow, hHt_frob, hv2] at h1; dsimp [bv]; linarith
          have huv : |uv| ≤ 3 * frobNorm H := by
            have hc := norm_sq_inv_one_add_close_q3 Ht hHt_sym hHt_r12 v
            rw [hHt_frob, hv2] at hc
            have hrew : uv = (1 / 2 : ℝ) * (‖(1 + Ht)⁻¹.toEuclideanLin v‖ ^ 2 - 2) := by
              dsimp [uv]; ring
            rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
          have hsq_diff : |uv ^ 2 - av ^ 2| ≤ 20 * frobNorm H ^ 3 := by
            have hfac : uv ^ 2 - av ^ 2 = (bv + ev) * (uv + av) := by dsimp [ev]; ring
            rw [hfac, abs_mul]
            have h1 : |bv + ev| ≤ 4 * frobNorm H ^ 2 := by
              have := abs_add_le bv ev
              rw [abs_of_nonneg hbv_nn] at this
              have h32 : 10 * frobNorm H ^ 3 ≤ frobNorm H ^ 2 := by nlinarith only [hr0, hr12]
              linarith only [this, hbv, hev, h32]
            have h2 : |uv + av| ≤ 5 * frobNorm H := by
              linarith only [abs_add_le uv av, huv, hav]
            calc |bv + ev| * |uv + av| ≤ (4 * frobNorm H ^ 2) * (5 * frobNorm H) :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              _ = 20 * frobNorm H ^ 3 := by ring
          have hrew2 : (T⁻¹ - uv + 8 * uv ^ 2) -
              (T⁻¹ + ⟪v, Ht.toEuclideanLin v⟫_ℝ - (3 / 2 : ℝ) * ‖Ht.toEuclideanLin v‖ ^ 2 +
                8 * ⟪v, Ht.toEuclideanLin v⟫_ℝ ^ 2) = -ev + 8 * (uv ^ 2 - av ^ 2) := by
            dsimp [ev, av, bv]; ring
          rw [hrew2]
          have htri := abs_add_le (-ev) (8 * (uv ^ 2 - av ^ 2))
          rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)] at htri
          linarith only [htri, hev, hsq_diff]
      _ = 4080 * frobNorm H ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard1]; ring
  -- 4. Combine with determinant expansions for `J` and `J⁻¹`
  have hJ_half := one_add_det_ge_half_q3 H hr12
  have hJ_pos : 0 < J := by linarith
  have hJinv_le2 : J⁻¹ ≤ 2 := by rw [inv_le_comm₀ hJ_pos (by norm_num)]; linarith
  have hJ_exp := det_one_add_bound_q3 H (by linarith)
  rw [trace_mul_self_of_isSymm_q3 H hH] at hJ_exp
  have hJinv_exp := det_inv_expansion_bound_q3 H hH hr12
  set J_quad : ℝ := t + (3 / 8 : ℝ) * t ^ 2 - (1 / 2 : ℝ) * frobNorm K ^ 2
  set Jinv_quad : ℝ := 1 - t + (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2
  have hEJ : |J - 1 - J_quad| ≤ 120 * frobNorm H ^ 3 := by
    have : J - 1 - J_quad = J - (1 + t + (t ^ 2 - frobNorm H ^ 2) / 2) := by
      dsimp [J_quad]; rw [hfrob_split]; ring
    rw [this]; exact hJ_exp
  have hEJinv : |J⁻¹ - Jinv_quad| ≤ 520 * frobNorm H ^ 3 := by
    have : J⁻¹ - Jinv_quad = J⁻¹ - (1 - t + t ^ 2 - (t ^ 2 - frobNorm H ^ 2) / 2) := by
      dsimp [Jinv_quad]; rw [hfrob_split]; ring
    rw [this]; exact hJinv_exp
  -- Exact algebraic cancellation of constant & linear terms
  have hquad_id : (1 / 2 : ℝ) * Jinv_quad * S1_main - 12 * T⁻¹ + (12 * T⁻¹ - 6) * J_quad =
      ((27 / 2 : ℝ) + 12 * T⁻¹) * t ^ 2 + 26 * frobNorm K ^ 2 +
      (1 / 2 : ℝ) * (((5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) * (12 * t) +
        (-t + (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) *
          ((87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2)) := by
    dsimp [Jinv_quad, J_quad, S1_main]; ring
  have hS1_main_abs : |S1_main| ≤ 1 := by
    dsimp [S1_main]
    have h1 : 24 * T⁻¹ ≤ 24 / 200 := by
      have : T⁻¹ ≤ 1 / 200 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT200
      linarith
    have h2 : |12 * t| ≤ 24 * frobNorm H := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]; linarith
    have h3 : 0 ≤ (87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2 := by positivity
    have h4 : (87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2 ≤ 220 * frobNorm H ^ 2 := by
      nlinarith only [ht_sq, hK_sq]
    have hr2 : frobNorm H ^ 2 ≤ (1 / 200000 : ℝ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, inv_pos.mpr hTpos]
  have hcross_abs : |(1 / 2 : ℝ) * (((5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) * (12 * t) +
      (-t + (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) *
        ((87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2))| ≤ 500 * frobNorm H ^ 3 := by
    have hA : |((5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) * (12 * t)| ≤ 72 * frobNorm H ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2),
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
      have h1 : (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2 ≤ 3 * frobNorm H ^ 2 := by
        nlinarith only [ht_sq, hK_sq]
      calc ((5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) * (12 * |t|)
          ≤ (3 * frobNorm H ^ 2) * (12 * (2 * frobNorm H)) := by gcongr
        _ = 72 * frobNorm H ^ 3 := by ring
    have hB : |(-t + (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) *
        ((87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2)| ≤ 660 * frobNorm H ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2)]
      have h1 : |-t + (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2| ≤ 3 * frobNorm H := by
        rw [add_assoc]
        have htri := abs_add_le (-t) ((5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2)
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2)] at htri
        have h2 : (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2 ≤ frobNorm H := by
          have : 3 * frobNorm H ^ 2 ≤ frobNorm H := by nlinarith only [hr0, hr12]
          nlinarith only [ht_sq, hK_sq, this]
        linarith only [htri, ht_abs, h2]
      have h2 : (87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2 ≤ 220 * frobNorm H ^ 2 := by
        nlinarith only [ht_sq, hK_sq]
      calc |-t + (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2| *
            ((87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2)
          ≤ (3 * frobNorm H) * (220 * frobNorm H ^ 2) := by gcongr
        _ = 660 * frobNorm H ^ 3 := by ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri := abs_add_le (((5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) * (12 * t))
      ((-t + (5 / 8 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * frobNorm K ^ 2) *
        ((87 / 2 : ℝ) * t ^ 2 + 46 * frobNorm K ^ 2))
    linarith only [htri, hA, hB, pow_nonneg hr0 3]
  -- Bound the three remainder pieces
  have hR1 : |(1 / (2 * J)) * (S1H - S1_main)| ≤ 4080 * frobNorm H ^ 3 := by
    rw [show (1 / (2 * J)) * (S1H - S1_main) = (1 / 2 : ℝ) * J⁻¹ * (S1H - S1_main) by ring,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (inv_pos.mpr hJ_pos)]
    calc (1 / 2 : ℝ) * J⁻¹ * |S1H - S1_main| ≤ (1 / 2 : ℝ) * 2 * (4080 * frobNorm H ^ 3) := by gcongr
      _ = 4080 * frobNorm H ^ 3 := by ring
  have hR2 : |(1 / 2 : ℝ) * (J⁻¹ - Jinv_quad) * S1_main| ≤ 260 * frobNorm H ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |J⁻¹ - Jinv_quad| * |S1_main| ≤ (1 / 2 : ℝ) * (520 * frobNorm H ^ 3) * 1 := by gcongr
      _ = 260 * frobNorm H ^ 3 := by ring
  have hR3 : |(12 * T⁻¹ - 6) * (J - 1 - J_quad)| ≤ 720 * frobNorm H ^ 3 := by
    rw [abs_mul]
    have hc : |12 * T⁻¹ - 6| ≤ 6 := by
      have : T⁻¹ ≤ 1 / 200 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT200
      rw [abs_le]; constructor <;> linarith [inv_pos.mpr hTpos]
    calc |12 * T⁻¹ - 6| * |J - 1 - J_quad| ≤ 6 * (120 * frobNorm H ^ 3) := by gcongr
      _ = 720 * frobNorm H ^ 3 := by ring
  have htotal_eq :
      (1 / (2 * J)) * S1H - 12 * T⁻¹ + (12 * T⁻¹ - 6) * (J - 1) =
      ((1 / 2 : ℝ) * Jinv_quad * S1_main - 12 * T⁻¹ + (12 * T⁻¹ - 6) * J_quad) +
      (1 / (2 * J)) * (S1H - S1_main) +
      (1 / 2 : ℝ) * (J⁻¹ - Jinv_quad) * S1_main +
      (12 * T⁻¹ - 6) * (J - 1 - J_quad) := by
    field_simp [hJ_pos.ne']; ring
  rw [htotal_eq, hquad_id]
  have hmain_ge : 26 * frobNorm H ^ 2 ≤ ((27 / 2 : ℝ) + 12 * T⁻¹) * t ^ 2 + 26 * frobNorm K ^ 2 := by
    rw [hfrob_split]
    have : 0 ≤ 12 * T⁻¹ * t ^ 2 := by positivity
    nlinarith only [this, sq_nonneg t]
  have hr3_nn : 0 ≤ frobNorm H ^ 3 := pow_nonneg hr0 3
  linarith only [hmain_ge, (abs_le.mp hcross_abs).1, (abs_le.mp hR1).1,
    (abs_le.mp hR2).1, (abs_le.mp hR3).1, hr3_nn]

/-! ### Shell `m ≥ 2` uniform exponential-tail bound via 1D Taylor -/

/-- If `f : E4 → ℝ` is summable on `D4` and sums to `0` on every shell `d4Shell m`,
then `∑' v : D4, f v = 0`. -/
private lemma tsum_D4_eq_zero_of_shell_sum_zero {f : E4 → ℝ}
    (hf : Summable fun v : D4 => f (v : E4))
    (hshell : ∀ m : ℕ, ∑ v ∈ d4Shell m, f v = 0) :
    ∑' v : D4, f (v : E4) = 0 := by
  let shellFin : ℕ → Finset D4 := fun m =>
    (d4Shell m).attach.map
      ⟨fun r : {x : E4 // x ∈ d4Shell m} => (⟨r.1, (mem_d4Shell_iff.mp r.2).1⟩ : D4),
        fun a b h => Subtype.ext (congrArg (fun v : D4 => (v : E4)) h)⟩
  let SN : ℕ → Finset D4 := fun N => (Finset.range N).biUnion shellFin
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ℕ) shellFin := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨r1, _, hr1⟩
    rcases Finset.mem_map.mp hv2 with ⟨r2, _, hr2⟩
    have h1 : ‖(v : E4)‖ ^ 2 = 2 * (m₁ : ℝ) := by
      have := (mem_d4Shell_iff.mp r1.2).2
      rw [← hr1]; exact this
    have h2 : ‖(v : E4)‖ ^ 2 = 2 * (m₂ : ℝ) := by
      have := (mem_d4Shell_iff.mp r2.2).2
      rw [← hr2]; exact this
    have hm : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
    exact hne (Nat.cast_injective hm)
  have hsum_SN : ∀ N : ℕ, ∑ v ∈ SN N, f (v : E4) = 0 := fun N => by
    dsimp [SN]
    rw [Finset.sum_biUnion (fun a _ b _ hab => hdisj (Set.mem_univ a) (Set.mem_univ b) hab)]
    refine Finset.sum_eq_zero fun m _ => ?_
    dsimp [shellFin]
    rw [Finset.sum_map]
    exact (Finset.sum_attach (d4Shell m) f).trans (hshell m)
  have htend_SN : Tendsto SN atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro F
    rw [Filter.eventually_atTop]
    refine ⟨1 + F.sup (fun v => (d4_norm_sq_even (v : E4) v.2).choose), fun N hN => ?_⟩
    intro v hvF
    let m : ℕ := (d4_norm_sq_even (v : E4) v.2).choose
    have hm_lt : m < N := by
      have hle : m ≤ F.sup (fun w => (d4_norm_sq_even (w : E4) w.2).choose) :=
        Finset.le_sup (f := fun w : D4 => (d4_norm_sq_even (w : E4) w.2).choose) hvF
      omega
    have hv_shell : (v : E4) ∈ d4Shell m :=
      mem_d4Shell_iff.mpr ⟨v.2, (d4_norm_sq_even (v : E4) v.2).choose_spec⟩
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt,
      Finset.mem_map.mpr ⟨⟨(v : E4), hv_shell⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩⟩
  have hhasSum : Tendsto (fun F : Finset D4 => ∑ v ∈ F, f (v : E4)) atTop
      (nhds (∑' v : D4, f (v : E4))) := hf.hasSum
  have hcomp : Tendsto (fun N : ℕ => ∑ v ∈ SN N, f (v : E4)) atTop
      (nhds (∑' v : D4, f (v : E4))) := hhasSum.comp htend_SN
  simp_rw [hsum_SN] at hcomp
  exact tendsto_nhds_unique hcomp tendsto_const_nhds

/-- Per-vector 1D second-order Taylor remainder bound for a single `v ∈ D4` with `4 ≤ ‖v‖²`. -/
private lemma q3_tail_term_taylor {T : ℝ} (hT : T₀ ≤ T) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hH : H.IsSymm) (hr : frobNorm H ≤ 1 / 200000) (v : D4) (hv4 : (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2) :
    let Ht := Q0Mat * H * Q0Mat
    let J := (1 + H).det
    let E0 := Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T
    |(1 / (2 * J)) * (Real.exp (T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2)) / T) -
      (1 / 2 : ℝ) * E0 -
      (1 / 2 : ℝ) * (-H.trace + T * ⟪(v : E4), Ht.toEuclideanLin (v : E4)⟫_ℝ) * E0| ≤
      (4 * (10 : ℝ) ^ 7 / T ^ 2) * frobNorm H ^ 2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
  intro Ht J E0
  have hT200 : (200 : ℝ) ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  have hr0 := frobNorm_nonneg_q3 H
  have hr12 : frobNorm H ≤ 1 / 12 := by linarith
  have hHt_sym : Ht.IsSymm := Q0Mat_conj_isSymm_q3 H hH
  have hHt_frob : frobNorm Ht = frobNorm H := Q0Mat_conj_frobNorm_q3 H hH
  have hHt_24 : frobNorm Ht ≤ 1 / 24 := by rw [hHt_frob]; linarith
  obtain ⟨J', J'', hJ'0, hJ_d, hJ'_d, hJ'_bd, hJ''_bd⟩ := det_one_add_smul_derivs_q3 H hr12
  let Js : ℝ → ℝ := fun s => (1 + s • H).det
  let u : ℝ → E4 := fun s => (1 + s • Ht)⁻¹.toEuclideanLin (v : E4)
  let u' : ℝ → E4 := fun s => -((1 + s • Ht)⁻¹.toEuclideanLin (Ht.toEuclideanLin (u s)))
  let u'' : ℝ → E4 := fun s => (2 : ℝ) • ((1 + s • Ht)⁻¹.toEuclideanLin
    (Ht.toEuclideanLin ((1 + s • Ht)⁻¹.toEuclideanLin (Ht.toEuclideanLin (u s)))))
  let q : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ‖u s‖ ^ 2
  let q' : ℝ → ℝ := fun s => ⟪u s, u' s⟫_ℝ
  let q'' : ℝ → ℝ := fun s => ‖u' s‖ ^ 2 + ⟪u s, u'' s⟫_ℝ
  let E : ℝ → ℝ := fun s => Real.exp (T * (1 - q s)) / T
  let E' : ℝ → ℝ := fun s => -T * q' s * E s
  let E'' : ℝ → ℝ := fun s => (-T * q'' s + (T * q' s) ^ 2) * E s
  let invJ : ℝ → ℝ := fun s => (Js s)⁻¹
  let invJ' : ℝ → ℝ := fun s => -(J' s) / (Js s) ^ 2
  let invJ'' : ℝ → ℝ := fun s => (2 * (J' s) ^ 2 - Js s * J'' s) / (Js s) ^ 3
  let φ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * invJ s * E s
  let φ' : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (invJ' s * E s + invJ s * E' s)
  let φ'' : ℝ → ℝ := fun s => (1 / 2 : ℝ) * (invJ'' s * E s + 2 * invJ' s * E' s + invJ s * E'' s)
  have hJs_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ Js s := fun s hs => by
    refine one_add_det_ge_half_q3 (s • H) ?_
    rw [frobNorm_smul_q3, abs_of_nonneg hs.1]
    nlinarith only [hs.1, hs.2, hr0, hr12]
  have hJs_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, Js s ≤ 2 := fun s hs => by
    have hsr : frobNorm (s • H) ≤ 1 / 12 := by
      rw [frobNorm_smul_q3, abs_of_nonneg hs.1]; nlinarith only [hs.1, hs.2, hr0, hr12]
    have hbd := det_one_add_bound_q3 (s • H) (by linarith)
    rw [trace_mul_self_of_isSymm_q3 (s • H) (by rw [Matrix.IsSymm, Matrix.transpose_smul, hH.eq])] at hbd
    have htr := abs_trace_le_frobNorm_q3 (s • H)
    have htr_sq : (s • H).trace ^ 2 ≤ 4 * frobNorm (s • H) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) htr 2; rw [sq_abs] at this; linarith
    have h2 : frobNorm (s • H) ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := pow_le_pow_left₀ (frobNorm_nonneg_q3 _) hsr 2
    have h3 : frobNorm (s • H) ^ 3 ≤ (1 / 12 : ℝ) ^ 3 := pow_le_pow_left₀ (frobNorm_nonneg_q3 _) hsr 3
    linarith only [(abs_le.mp hbd).2, (abs_le.mp htr).2, htr_sq, h2, h3, hsr,
      sq_nonneg (frobNorm (s • H))]
  have hu_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' s) s := fun s hs => by
    have h1 := hasDerivAt_inv_one_add_smul_apply_q3 Ht hHt_24 hs (hasDerivAt_const s (v : E4))
    simpa [u, u'] using h1
  have hu'_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u' (u'' s) s := fun s hs => by
    have hg : HasDerivAt (fun x => -(Ht.toEuclideanLin (u x))) (-(Ht.toEuclideanLin (u' s))) s :=
      (Ht.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hu_d s hs)).neg
    have h1 := hasDerivAt_inv_one_add_smul_apply_q3 Ht hHt_24 hs hg
    have heq : (fun x => (1 + x • Ht)⁻¹.toEuclideanLin (-(Ht.toEuclideanLin (u x)))) = u' := by
      ext x; simp [u']
    rw [heq] at h1
    convert h1 using 1
    simp only [u'', u', map_neg, neg_neg, sub_neg_eq_add, two_smul]
  have hq_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q (q' s) s := fun s hs => by
    have hinner := (hu_d s hs).inner ℝ (hu_d s hs)
    have hrew : (fun x => (1 / 2 : ℝ) * ⟪u x, u x⟫_ℝ) = q := by
      ext x; simp only [q, real_inner_self_eq_norm_sq]
    rw [← hrew]
    convert hinner.const_mul (1 / 2 : ℝ) using 1
    dsimp [q']; rw [real_inner_comm (u' s) (u s)]; ring
  have hq'_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q' (q'' s) s := fun s hs => by
    have hinner := (hu_d s hs).inner ℝ (hu'_d s hs)
    convert hinner using 1
    dsimp [q'']; rw [real_inner_self_eq_norm_sq]; ring
  have hE_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt E (E' s) s := fun s hs => by
    have h1 : HasDerivAt (fun x => T * (1 - q x)) (-T * q' s) s := by
      convert (((hq_d s hs).const_sub 1).const_mul T) using 1; ring
    have h2 := (h1.exp).div_const T
    convert h2 using 1
    dsimp [E, E']; ring
  have hE'_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt E' (E'' s) s := fun s hs => by
    have h1 : HasDerivAt (fun x => -T * q' x) (-T * q'' s) s := (hq'_d s hs).const_mul (-T)
    convert h1.mul (hE_d s hs) using 1
    dsimp [E', E'']; ring
  have hinvJ_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt invJ (invJ' s) s := fun s hs => by
    have hne : Js s ≠ 0 := by linarith [hJs_ge s hs]
    exact (hJ_d s).inv hne
  have hinvJ'_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt invJ' (invJ'' s) s := fun s hs => by
    have hne : Js s ≠ 0 := by linarith [hJs_ge s hs]
    have hne' : (1 + s • H).det ≠ 0 := hne
    have hnum : HasDerivAt (fun x => -(J' x)) (-(J'' s)) s := (hJ'_d s).neg
    have hden : HasDerivAt (fun x => (Js x) ^ 2) (2 * Js s * J' s) s := by
      convert (hJ_d s).pow 2 using 1
      simp only [Nat.add_one_sub_one, pow_one]; ring
    have hdiv := hnum.div hden (pow_ne_zero 2 hne)
    convert hdiv using 1
    dsimp [invJ'', Js]; field_simp [hne']; ring
  have hφ_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs => by
    have h1 := (hinvJ_d s hs).mul (hE_d s hs)
    convert h1.const_mul (1 / 2 : ℝ) using 1
    dsimp [φ, φ']; ring
  have hφ'_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s := fun s hs => by
    have h1 := ((hinvJ'_d s hs).mul (hE_d s hs)).add ((hinvJ_d s hs).mul (hE'_d s hs))
    convert h1.const_mul (1 / 2 : ℝ) using 1
    dsimp [φ'']; ring
  -- Uniform bound on `|φ'' s|` for `s ∈ [0, 1]`
  have hφ''_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |φ'' s| ≤ (4 * (10 : ℝ) ^ 7 / T ^ 2) * frobNorm H ^ 2 *
        Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
    intro s hs
    have hsHt_r : frobNorm (s • Ht) ≤ 1 / 12 := by
      rw [frobNorm_smul_q3, abs_of_nonneg hs.1, hHt_frob]; nlinarith only [hs.1, hs.2, hr0, hr12]
    have hsHt_sym : (s • Ht).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul, hHt_sym.eq]
    have hJge := hJs_ge s hs
    have hJle := hJs_le s hs
    have hJpos : 0 < Js s := by linarith
    have hJinv_le : |invJ s| ≤ 2 := by
      dsimp [invJ]; rw [abs_of_pos (inv_pos.mpr hJpos), inv_le_comm₀ hJpos (by norm_num)]; linarith
    have hJinv'_le : |invJ' s| ≤ 768 * frobNorm H := by
      dsimp [invJ']; rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hJpos)]
      have h1 : (1 / 4 : ℝ) ≤ (Js s) ^ 2 := by nlinarith
      rw [div_le_iff₀ (sq_pos_of_pos hJpos)]
      nlinarith only [hJ'_bd s hs, h1, hr0]
    have hJinv''_le : |invJ'' s| ≤ 600000 * frobNorm H ^ 2 := by
      dsimp [invJ'']; rw [abs_div, abs_of_pos (pow_pos hJpos 3)]
      have h1 : (1 / 8 : ℝ) ≤ (Js s) ^ 3 := by nlinarith [sq_nonneg (Js s)]
      have hnum : |2 * (J' s) ^ 2 - Js s * J'' s| ≤ 75000 * frobNorm H ^ 2 := by
        have hsq : (J' s) ^ 2 ≤ (192 * frobNorm H) ^ 2 := by
          rw [← sq_abs (J' s)]; exact pow_le_pow_left₀ (abs_nonneg _) (hJ'_bd s hs) 2
        have h2 : |Js s * J'' s| ≤ 2 * (576 * frobNorm H ^ 2) := by
          rw [abs_mul, abs_of_pos hJpos]
          exact mul_le_mul hJle (hJ''_bd s hs) (abs_nonneg _) (by norm_num)
        have htri := abs_sub (2 * (J' s) ^ 2) (Js s * J'' s)
        rw [abs_of_nonneg (by positivity : 0 ≤ 2 * (J' s) ^ 2)] at htri
        nlinarith only [htri, hsq, h2, sq_nonneg (frobNorm H)]
      rw [div_le_iff₀ (pow_pos hJpos 3)]
      nlinarith only [hnum, h1, sq_nonneg (frobNorm H)]
    have hu_le : ‖u s‖ ≤ 2 * ‖(v : E4)‖ := norm_inv_one_add_le_q3 (s • Ht) hsHt_r (v : E4)
    have hu'_le : ‖u' s‖ ≤ 4 * frobNorm H * ‖(v : E4)‖ := by
      dsimp [u']; rw [norm_neg]
      calc ‖(1 + s • Ht)⁻¹.toEuclideanLin (Ht.toEuclideanLin (u s))‖
          ≤ 2 * ‖Ht.toEuclideanLin (u s)‖ := norm_inv_one_add_le_q3 (s • Ht) hsHt_r _
        _ ≤ 2 * (frobNorm Ht * ‖u s‖) := by gcongr; exact norm_toEuclideanLin_le_q3 Ht _
        _ ≤ 2 * (frobNorm H * (2 * ‖(v : E4)‖)) := by rw [hHt_frob]; gcongr
        _ = 4 * frobNorm H * ‖(v : E4)‖ := by ring
    have hu''_le : ‖u'' s‖ ≤ 16 * frobNorm H ^ 2 * ‖(v : E4)‖ := by
      have hHt0 : 0 ≤ frobNorm Ht := frobNorm_nonneg_q3 Ht
      dsimp [u'']
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * ‖(1 + s • Ht)⁻¹.toEuclideanLin (Ht.toEuclideanLin
            ((1 + s • Ht)⁻¹.toEuclideanLin (Ht.toEuclideanLin (u s))))‖
          ≤ 2 * (2 * ‖Ht.toEuclideanLin ((1 + s • Ht)⁻¹.toEuclideanLin (Ht.toEuclideanLin (u s)))‖) :=
            mul_le_mul_of_nonneg_left (norm_inv_one_add_le_q3 (s • Ht) hsHt_r _) (by norm_num)
        _ ≤ 2 * (2 * (frobNorm Ht * ‖(1 + s • Ht)⁻¹.toEuclideanLin (Ht.toEuclideanLin (u s))‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_q3 Ht _) (by norm_num)) (by norm_num)
        _ ≤ 2 * (2 * (frobNorm Ht * (2 * ‖Ht.toEuclideanLin (u s)‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (norm_inv_one_add_le_q3 (s • Ht) hsHt_r _) hHt0) (by norm_num)) (by norm_num)
        _ ≤ 2 * (2 * (frobNorm Ht * (2 * (frobNorm Ht * ‖u s‖)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_q3 Ht _) (by norm_num)) hHt0) (by norm_num)) (by norm_num)
        _ ≤ 2 * (2 * (frobNorm H * (2 * (frobNorm H * (2 * ‖(v : E4)‖))))) := by
            rw [hHt_frob]; gcongr
        _ = 16 * frobNorm H ^ 2 * ‖(v : E4)‖ := by ring
    have hq'_le : |q' s| ≤ 8 * frobNorm H * ‖(v : E4)‖ ^ 2 := by
      dsimp [q']
      calc |⟪u s, u' s⟫_ℝ| ≤ ‖u s‖ * ‖u' s‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * ‖(v : E4)‖) * (4 * frobNorm H * ‖(v : E4)‖) := by gcongr
        _ = 8 * frobNorm H * ‖(v : E4)‖ ^ 2 := by ring
    have hq''_le : |q'' s| ≤ 48 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 2 := by
      dsimp [q'']
      have h1 : ‖u' s‖ ^ 2 ≤ 16 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hu'_le 2
        nlinarith only [this]
      have h2 : |⟪u s, u'' s⟫_ℝ| ≤ 32 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 2 := by
        calc |⟪u s, u'' s⟫_ℝ| ≤ ‖u s‖ * ‖u'' s‖ := abs_real_inner_le_norm _ _
          _ ≤ (2 * ‖(v : E4)‖) * (16 * frobNorm H ^ 2 * ‖(v : E4)‖) := by gcongr
          _ = 32 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 2 := by ring
      have htri := abs_add_le (‖u' s‖ ^ 2) (⟪u s, u'' s⟫_ℝ)
      rw [abs_of_nonneg (sq_nonneg ‖u' s‖)] at htri
      linarith only [htri, h1, h2]
    have hE_nn : 0 ≤ E s := by dsimp [E]; positivity
    have hE'_le : |E' s| ≤ 8 * T * frobNorm H * ‖(v : E4)‖ ^ 2 * E s := by
      dsimp [E']
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hTpos, abs_of_nonneg hE_nn]
      calc T * |q' s| * E s ≤ T * (8 * frobNorm H * ‖(v : E4)‖ ^ 2) * E s := by gcongr
        _ = 8 * T * frobNorm H * ‖(v : E4)‖ ^ 2 * E s := by ring
    have hE''_le : |E'' s| ≤ 112 * T ^ 2 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 4 * E s := by
      dsimp [E'']
      rw [abs_mul, abs_of_nonneg hE_nn]
      have h1 : |-T * q'' s| ≤ 48 * T ^ 2 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 4 := by
        rw [abs_mul, abs_neg, abs_of_pos hTpos]
        have hT1 : T ≤ T ^ 2 := by nlinarith only [hT200]
        have hv1 : ‖(v : E4)‖ ^ 2 ≤ ‖(v : E4)‖ ^ 4 := by nlinarith only [hv4]
        calc T * |q'' s| ≤ T * (48 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 2) := by gcongr
          _ = 48 * T * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 2 := by ring
          _ ≤ 48 * T ^ 2 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 4 := by gcongr
      have h2 : (T * q' s) ^ 2 ≤ 64 * T ^ 2 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 4 := by
        have h3 : |T * q' s| ≤ 8 * T * frobNorm H * ‖(v : E4)‖ ^ 2 := by
          rw [abs_mul, abs_of_pos hTpos]
          calc T * |q' s| ≤ T * (8 * frobNorm H * ‖(v : E4)‖ ^ 2) := by gcongr
            _ = 8 * T * frobNorm H * ‖(v : E4)‖ ^ 2 := by ring
        have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs] at h4; linarith
      have htri := abs_add_le (-T * q'' s) ((T * q' s) ^ 2)
      rw [abs_of_nonneg (sq_nonneg (T * q' s))] at htri
      have hsum : |-T * q'' s + (T * q' s) ^ 2| ≤ 112 * T ^ 2 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 4 := by
        linarith only [htri, h1, h2]
      exact mul_le_mul_of_nonneg_right hsum hE_nn
    -- Combine into `|φ'' s| ≤ 400000 * T² * ‖v‖⁴ * r² * E s`
    have hφ''_E : |φ'' s| ≤ 400000 * T ^ 2 * ‖(v : E4)‖ ^ 4 * frobNorm H ^ 2 * E s := by
      dsimp [φ'']
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hT1 : (1 : ℝ) ≤ T := by linarith
      have hT12 : (1 : ℝ) ≤ T ^ 2 := by nlinarith only [hT200]
      have hT_T2 : T ≤ T ^ 2 := by nlinarith only [hT200]
      have hv14 : (1 : ℝ) ≤ ‖(v : E4)‖ ^ 4 := by nlinarith only [hv4]
      have hv24 : ‖(v : E4)‖ ^ 2 ≤ ‖(v : E4)‖ ^ 4 := by nlinarith only [hv4]
      have t1 : |invJ'' s * E s| ≤ 600000 * T ^ 2 * ‖(v : E4)‖ ^ 4 * frobNorm H ^ 2 * E s := by
        rw [abs_mul, abs_of_nonneg hE_nn]
        have hc : (600000 : ℝ) * frobNorm H ^ 2 ≤ 600000 * T ^ 2 * ‖(v : E4)‖ ^ 4 * frobNorm H ^ 2 := by
          have : 1 ≤ T ^ 2 * ‖(v : E4)‖ ^ 4 := by nlinarith only [hT12, hv14]
          nlinarith only [this, sq_nonneg (frobNorm H)]
        exact mul_le_mul_of_nonneg_right (hJinv''_le.trans hc) hE_nn
      have t2 : |2 * invJ' s * E' s| ≤ 12288 * T ^ 2 * ‖(v : E4)‖ ^ 4 * frobNorm H ^ 2 * E s := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : 2 * |invJ' s| * |E' s| ≤
            2 * (768 * frobNorm H) * (8 * T * frobNorm H * ‖(v : E4)‖ ^ 2 * E s) := by gcongr
        have h2 : T * ‖(v : E4)‖ ^ 2 ≤ T ^ 2 * ‖(v : E4)‖ ^ 4 :=
          mul_le_mul hT_T2 hv24 (sq_nonneg _) (by positivity)
        have h3 : 2 * (768 * frobNorm H) * (8 * T * frobNorm H * ‖(v : E4)‖ ^ 2 * E s) =
            12288 * (T * ‖(v : E4)‖ ^ 2) * (frobNorm H ^ 2 * E s) := by ring
        rw [h3] at h1
        have h4 : 12288 * (T * ‖(v : E4)‖ ^ 2) * (frobNorm H ^ 2 * E s) ≤
            12288 * (T ^ 2 * ‖(v : E4)‖ ^ 4) * (frobNorm H ^ 2 * E s) := by gcongr
        linarith
      have t3 : |invJ s * E'' s| ≤ 224 * T ^ 2 * ‖(v : E4)‖ ^ 4 * frobNorm H ^ 2 * E s := by
        rw [abs_mul]
        calc |invJ s| * |E'' s| ≤ 2 * (112 * T ^ 2 * frobNorm H ^ 2 * ‖(v : E4)‖ ^ 4 * E s) := by gcongr
          _ = 224 * T ^ 2 * ‖(v : E4)‖ ^ 4 * frobNorm H ^ 2 * E s := by ring
      have htri1 := abs_add_le (invJ'' s * E s + 2 * invJ' s * E' s) (invJ s * E'' s)
      have htri2 := abs_add_le (invJ'' s * E s) (2 * invJ' s * E' s)
      have hnn : 0 ≤ T ^ 2 * ‖(v : E4)‖ ^ 4 * frobNorm H ^ 2 * E s := by positivity
      linarith only [htri1, htri2, t1, t2, t3, hnn]
    -- Exponential bound on `E s`: `1 - q s ≤ -(1 / 5) * ‖v‖²`
    have hq_ge : (9 / 20 : ℝ) * ‖(v : E4)‖ ^ 2 ≤ q s := by
      have hclose := norm_sq_inv_one_add_close_q3 (s • Ht) hsHt_sym hsHt_r (v : E4)
      have hsHt_le : frobNorm (s • Ht) ≤ 1 / 200000 := by
        rw [frobNorm_smul_q3, abs_of_nonneg hs.1, hHt_frob]
        nlinarith only [hs.1, hs.2, hr0, hr]
      have hlo := (abs_le.mp hclose).1
      dsimp [q, u]
      nlinarith only [hlo, hsHt_le, hv4]
    have hexp_s : T * (1 - q s) ≤ -(2 / 5 : ℝ) * T + (-20 * ‖(v : E4)‖ ^ 2) := by
      have h1 : 1 - q s ≤ -(1 / 5 : ℝ) * ‖(v : E4)‖ ^ 2 := by linarith only [hq_ge, hv4]
      have h2 : T * (1 - q s) ≤ -(T / 5) * ‖(v : E4)‖ ^ 2 := by nlinarith only [h1, hTpos]
      have h3 : -(T / 10) * ‖(v : E4)‖ ^ 2 ≤ -(2 / 5 : ℝ) * T := by nlinarith only [hv4, hTpos]
      have h4 : -(T / 10) * ‖(v : E4)‖ ^ 2 ≤ -20 * ‖(v : E4)‖ ^ 2 := by nlinarith only [hT200, hv4]
      linarith only [h2, h3, h4]
    have hE_le : E s ≤ (1 / T) * Real.exp (-(2 / 5 : ℝ) * T) * Real.exp (-20 * ‖(v : E4)‖ ^ 2) := by
      dsimp [E]
      rw [div_eq_mul_inv, mul_comm, ← one_div, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_s) (by positivity)
    have hT_exp : T * Real.exp (-(2 / 5 : ℝ) * T) ≤ 100 / T ^ 2 := by
      have h1 : ((2 / 5 : ℝ) * T) ^ 3 / 6 ≤ Real.exp ((2 / 5 : ℝ) * T) := by
        have := Real.sum_le_exp_of_nonneg (show 0 ≤ (2 / 5 : ℝ) * T by positivity) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
        norm_num at this
        have hnn : 0 ≤ (2 / 5 : ℝ) * T := by positivity
        nlinarith only [this, hnn, sq_nonneg ((2 / 5 : ℝ) * T)]
      have h2 : Real.exp (-(2 / 5 : ℝ) * T) = (Real.exp ((2 / 5 : ℝ) * T))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h2]
      have h3 : (Real.exp ((2 / 5 : ℝ) * T))⁻¹ ≤ (((2 / 5 : ℝ) * T) ^ 3 / 6)⁻¹ :=
        inv_anti₀ (by positivity) h1
      have h4 : T * (((2 / 5 : ℝ) * T) ^ 3 / 6)⁻¹ = (375 / 4 : ℝ) / T ^ 2 := by field_simp; ring
      calc T * (Real.exp ((2 / 5 : ℝ) * T))⁻¹ ≤ T * (((2 / 5 : ℝ) * T) ^ 3 / 6)⁻¹ :=
          mul_le_mul_of_nonneg_left h3 hTpos.le
        _ = (375 / 4 : ℝ) / T ^ 2 := h4
        _ ≤ 100 / T ^ 2 := by gcongr; norm_num
    have hv_exp : ‖(v : E4)‖ ^ 4 * Real.exp (-20 * ‖(v : E4)‖ ^ 2) ≤
        Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
      set x := ‖(v : E4)‖ ^ 2
      have hx0 : 0 ≤ x := sq_nonneg _
      have h1 : x ^ 2 ≤ Real.exp (19 * x) := by
        have := Real.sum_le_exp_of_nonneg (show 0 ≤ 19 * x by positivity) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
        norm_num at this; nlinarith only [this, hx0]
      calc ‖(v : E4)‖ ^ 4 * Real.exp (-20 * x) = x ^ 2 * Real.exp (-20 * x) := by dsimp [x]; ring
        _ ≤ Real.exp (19 * x) * Real.exp (-20 * x) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(1 / 24 : ℝ) * x) := Real.exp_le_exp.mpr (by linarith)
    calc |φ'' s| ≤ 400000 * T ^ 2 * ‖(v : E4)‖ ^ 4 * frobNorm H ^ 2 *
            ((1 / T) * Real.exp (-(2 / 5 : ℝ) * T) * Real.exp (-20 * ‖(v : E4)‖ ^ 2)) :=
          hφ''_E.trans (mul_le_mul_of_nonneg_left hE_le (by positivity))
      _ = 400000 * (T * Real.exp (-(2 / 5 : ℝ) * T)) * frobNorm H ^ 2 *
            (‖(v : E4)‖ ^ 4 * Real.exp (-20 * ‖(v : E4)‖ ^ 2)) := by field_simp
      _ ≤ 400000 * (100 / T ^ 2) * frobNorm H ^ 2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
          gcongr
      _ = (4 * (10 : ℝ) ^ 7 / T ^ 2) * frobNorm H ^ 2 * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
          ring
  have htay := abs_sub_linear_le_of_second_deriv_q3 hφ_d hφ'_d hφ''_bd
  have hφ1 : φ 1 = (1 / (2 * J)) *
      (Real.exp (T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2)) / T) := by
    dsimp [φ, invJ, Js, E, q, u, J]
    rw [one_smul, one_smul]; ring
  have hφ0 : φ 0 = (1 / 2 : ℝ) * E0 := by
    dsimp [φ, invJ, Js, E, q, u, E0]
    simp only [zero_smul, add_zero, Matrix.det_one, inv_one, toEuclideanLin_one_q3]
    rw [show (1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2 = ‖(v : E4)‖ ^ 2 / 2 by ring]
    ring
  have hφ'0 : φ' 0 = (1 / 2 : ℝ) * (-H.trace + T * ⟪(v : E4), Ht.toEuclideanLin (v : E4)⟫_ℝ) * E0 := by
    dsimp [φ', invJ', invJ, Js, E', E, q', q, u', u, E0]
    simp only [zero_smul, add_zero, Matrix.det_one, one_pow, inv_one,
      toEuclideanLin_one_q3, div_one, hJ'0, inner_neg_right]
    rw [show (1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2 = ‖(v : E4)‖ ^ 2 / 2 by ring]
    ring
  rw [hφ1, hφ0, hφ'0] at htay
  exact htay

/-- Uniform quadratic bound on the `m ≥ 2` tail of the affine energy + pressure functional. -/
private lemma q3_tail_bound {T : ℝ} (hT : T₀ ≤ T) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (hH : H.IsSymm) (hr : frobNorm H ≤ 1 / 200000) :
    let Ht := Q0Mat * H * Q0Mat
    let J := (1 + H).det
    |(1 / (2 * J)) * (∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) else 0) -
      (1 / 2 : ℝ) * (∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          hAux T ((1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2) else 0) +
      ((1 / 2 : ℝ) * ∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T) else 0) *
        (J - 1)| ≤ frobNorm H ^ 2 := by
  intro Ht J
  have hT200 : (200 : ℝ) ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  have hTtail : 100000 * (B_inf_const + 1) ≤ T := le_trans T0_ge_tail hT
  have hB_nn : 0 ≤ B_inf_const := mul_nonneg (by norm_num) (tsum_nonneg fun _ => Real.exp_nonneg _)
  have hr0 := frobNorm_nonneg_q3 H
  have hr12 : frobNorm H ≤ 1 / 12 := by linarith
  have hHt_sym : Ht.IsSymm := Q0Mat_conj_isSymm_q3 H hH
  have hHt_frob : frobNorm Ht = frobNorm H := Q0Mat_conj_frobNorm_q3 H hH
  have hHt_tr : Ht.trace = H.trace := Q0Mat_conj_trace_q3 H
  have hHt_r12 : frobNorm Ht ≤ 1 / 12 := by rw [hHt_frob]; exact hr12
  have hJ_pos : 0 < J := by linarith [one_add_det_ge_half_q3 H hr12]
  have hJinv_le2 : J⁻¹ ≤ 2 := by rw [inv_le_comm₀ hJ_pos (by norm_num)]; linarith [one_add_det_ge_half_q3 H hr12]
  -- Evaluate `hAux T` on `4 ≤ ‖v‖²` (both deformed and undeformed)
  have hhAux_def : ∀ v : D4, (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 →
      hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) =
      Real.exp (T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2)) / T := by
    intro v hv4
    have hclose := norm_sq_inv_one_add_close_q3 Ht hHt_sym hHt_r12 (v : E4)
    rw [hHt_frob] at hclose
    set sv := (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2
    have hsv_ge : (7 / 4 : ℝ) ≤ sv := by
      have hlo := (abs_le.mp hclose).1
      dsimp [sv]; nlinarith only [hlo, hr, hv4]
    have hchi : chiCut sv = 0 := chiCut_zero_of_abs_ge (by
      rw [abs_of_nonneg (by linarith)]; linarith)
    have hinf : chiInf sv = 1 := chiInf_one_of_abs_ge (by
      rw [abs_of_nonneg (by linarith)]; exact hsv_ge)
    have hpsi : psiCut sv = 0 := psiCut_zero_of_abs_ge (by
      rw [abs_of_nonneg (by linarith)]; norm_num [deltaBump]; linarith)
    unfold hAux h0 hInf
    rw [hchi, hinf, hpsi]; ring
  have hhAux_undef : ∀ v : D4, (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 →
      hAux T ((1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2) = Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T := by
    intro v hv4
    set sv := (1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2
    have hsv_ge : (2 : ℝ) ≤ sv := by dsimp [sv]; linarith
    have hchi : chiCut sv = 0 := chiCut_zero_of_abs_ge (by
      rw [abs_of_nonneg (by linarith)]; linarith)
    have hinf : chiInf sv = 1 := chiInf_one_of_abs_ge (by
      rw [abs_of_nonneg (by linarith)]; linarith)
    have hpsi : psiCut sv = 0 := psiCut_zero_of_abs_ge (by
      rw [abs_of_nonneg (by linarith)]; norm_num [deltaBump]; linarith)
    unfold hAux h0 hInf
    rw [hchi, hinf, hpsi]
    have : sv = ‖(v : E4)‖ ^ 2 / 2 := by dsimp [sv]; ring
    rw [this]; ring
  -- Define summands on `D4`
  let a1 : D4 → ℝ := fun v => if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
    (1 / (2 * J)) * (Real.exp (T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2)) / T) else 0
  let a0 : D4 → ℝ := fun v => if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
    (1 / 2 : ℝ) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T) else 0
  let alin : D4 → ℝ := fun v => if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
    (1 / 2 : ℝ) * (-H.trace + T * ⟪(v : E4), Ht.toEuclideanLin (v : E4)⟫_ℝ) *
      (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T) else 0
  let pterm : D4 → ℝ := fun v => if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
    (1 / 2 : ℝ) * (1 - (T / 4) * ‖(v : E4)‖ ^ 2) *
      (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T) else 0
  have hbase_sum : Summable fun v : D4 => Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
    (summable_D4_poly_exp (1 / 24) (by norm_num) 0 0).congr fun v => by simp
  have ha0_sum : Summable a0 := by
    refine Summable.of_nonneg_of_le (fun v => by dsimp [a0]; split_ifs <;> positivity)
      (fun v => ?_) (hbase_sum.mul_left 1)
    dsimp [a0]; split_ifs with hv
    · have h1 : T * (1 - ‖(v : E4)‖ ^ 2 / 2) ≤ -(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2 := by
        have : 1 - ‖(v : E4)‖ ^ 2 / 2 ≤ -(1 / 4 : ℝ) * ‖(v : E4)‖ ^ 2 := by linarith
        nlinarith only [this, hT200, hv]
      have h2 : Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
        rw [div_le_iff₀ hTpos]
        calc Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
            Real.exp_le_exp.mpr h1
          _ ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) * T := by nlinarith [Real.exp_pos (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2)]
      linarith [Real.exp_pos (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2)]
    · positivity
  have ha1_sum : Summable a1 := by
    refine Summable.of_nonneg_of_le (fun v => by dsimp [a1]; split_ifs <;> positivity)
      (fun v => ?_) (hbase_sum.mul_left 1)
    dsimp [a1]; split_ifs with hv
    · have hclose := norm_sq_inv_one_add_close_q3 Ht hHt_sym hHt_r12 (v : E4)
      rw [hHt_frob] at hclose
      have h1 : T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) ≤
          -(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2 := by
        have hlo := (abs_le.mp hclose).1
        have h2 : (9 / 20 : ℝ) * ‖(v : E4)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2 := by
          nlinarith only [hlo, hr, hv]
        have h3 : 1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2 ≤ -(1 / 5 : ℝ) * ‖(v : E4)‖ ^ 2 := by
          linarith only [h2, hv]
        nlinarith only [h3, hT200, hv]
      have h2 : Real.exp (T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2)) / T ≤
          Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by
        rw [div_le_iff₀ hTpos]
        calc Real.exp (T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2))
            ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := Real.exp_le_exp.mpr h1
          _ ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) * T := by
              nlinarith [Real.exp_pos (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2)]
      have h3 : 1 / (2 * J) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [one_add_det_ge_half_q3 H hr12]
      exact mul_le_mul h3 h2 (by positivity) zero_le_one
    · positivity
  have halin_sum : Summable alin := by
    refine Summable.of_norm_bounded (hbase_sum.mul_left (|H.trace| + T * frobNorm H)) fun v => ?_
    rw [Real.norm_eq_abs]
    dsimp [alin]; split_ifs with hv
    · set x := ‖(v : E4)‖ ^ 2
      have hx4 : 4 ≤ x := hv
      have h1 : |-H.trace + T * ⟪(v : E4), Ht.toEuclideanLin (v : E4)⟫_ℝ| ≤
          (|H.trace| + T * frobNorm H) * (1 + x) := by
        have hi := abs_inner_toEuclideanLin_le_q3 Ht (v : E4)
        rw [hHt_frob] at hi
        have htri := abs_add_le (-H.trace) (T * ⟪(v : E4), Ht.toEuclideanLin (v : E4)⟫_ℝ)
        rw [abs_neg, abs_mul, abs_of_pos hTpos] at htri
        have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
        have hx2 : x ≤ 1 + x := by linarith
        nlinarith only [htri, hi, hx1, hx2, abs_nonneg H.trace, hTpos, hr0]
      have h2 : (1 + x) * Real.exp (T * (1 - x / 2)) ≤ Real.exp (-(1 / 24 : ℝ) * x) := by
        have he1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        have he2 : x + T * (1 - x / 2) ≤ -(1 / 24 : ℝ) * x := by
          have : 1 - x / 2 ≤ -(1 / 4 : ℝ) * x := by linarith
          nlinarith only [this, hT200, hx4]
        calc (1 + x) * Real.exp (T * (1 - x / 2))
            ≤ Real.exp x * Real.exp (T * (1 - x / 2)) := mul_le_mul_of_nonneg_right he1 (Real.exp_nonneg _)
          _ = Real.exp (x + T * (1 - x / 2)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(1 / 24 : ℝ) * x) := Real.exp_le_exp.mpr he2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (by positivity : 0 ≤ Real.exp (T * (1 - x / 2)) / T)]
      have hT1 : (1 / 2 : ℝ) * (Real.exp (T * (1 - x / 2)) / T) ≤ Real.exp (T * (1 - x / 2)) := by
        have : (1 / 2 : ℝ) / T ≤ 1 := by rw [div_le_one hTpos]; linarith
        have hrew : (1 / 2 : ℝ) * (Real.exp (T * (1 - x / 2)) / T) = ((1 / 2 : ℝ) / T) * Real.exp (T * (1 - x / 2)) := by ring
        rw [hrew]; nlinarith [Real.exp_pos (T * (1 - x / 2))]
      calc (1 / 2 : ℝ) * |-H.trace + T * ⟪(v : E4), Ht.toEuclideanLin (v : E4)⟫_ℝ| *
            (Real.exp (T * (1 - x / 2)) / T)
          = |-H.trace + T * ⟪(v : E4), Ht.toEuclideanLin (v : E4)⟫_ℝ| *
              ((1 / 2 : ℝ) * (Real.exp (T * (1 - x / 2)) / T)) := by ring
        _ ≤ ((|H.trace| + T * frobNorm H) * (1 + x)) * Real.exp (T * (1 - x / 2)) :=
            mul_le_mul h1 hT1 (by positivity) (by positivity)
        _ = (|H.trace| + T * frobNorm H) * ((1 + x) * Real.exp (T * (1 - x / 2))) := by ring
        _ ≤ (|H.trace| + T * frobNorm H) * Real.exp (-(1 / 24 : ℝ) * x) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    · rw [abs_zero]; positivity
  have hpterm_sum : Summable pterm := by
    refine Summable.of_norm_bounded (hbase_sum.mul_left (1 / T)) fun v => ?_
    rw [Real.norm_eq_abs]; dsimp [pterm]
    split_ifs with hv
    · have h := pStar_tail_term_le hT v
      simp only [hv, ↓reduceIte] at h
      rw [show (1 / 2 : ℝ) * (1 - (T / 4) * ‖(v : E4)‖ ^ 2) *
          (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T) =
          (1 / 2 : ℝ) * ((1 - (T / 4) * ‖(v : E4)‖ ^ 2) *
            (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |(1 - (T / 4) * ‖(v : E4)‖ ^ 2) *
            (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T)|
          ≤ (1 / 2 : ℝ) * ((2 / T) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
        _ = (1 / T) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := by ring
    · rw [abs_zero]; positivity
  -- First-order cancellation: `∑' v, (alin v + pterm v * H.trace) = 0` by shell isotropy
  have hlin_cancel : (∑' v : D4, alin v) + (∑' v : D4, pterm v) * H.trace = 0 := by
    rw [← tsum_mul_right, ← halin_sum.tsum_add (hpterm_sum.mul_right H.trace)]
    let flin : E4 → ℝ := fun v => if (4 : ℝ) ≤ ‖v‖ ^ 2 then
      (1 / 2 : ℝ) * (T * ⟪v, Ht.toEuclideanLin v⟫_ℝ - (T / 4) * ‖v‖ ^ 2 * H.trace) *
        (Real.exp (T * (1 - ‖v‖ ^ 2 / 2)) / T) else 0
    have hcongr : (fun v : D4 => alin v + pterm v * H.trace) = fun v : D4 => flin (v : E4) := by
      ext v; dsimp [alin, pterm, flin]; split_ifs <;> ring
    rw [hcongr]
    refine tsum_D4_eq_zero_of_shell_sum_zero (hcongr ▸ halin_sum.add (hpterm_sum.mul_right H.trace)) fun m => ?_
    by_cases hm : 2 ≤ m
    · have hge4 : ∀ v ∈ d4Shell m, (4 : ℝ) ≤ ‖v‖ ^ 2 := fun v hv => by
        have hsq := (mem_d4Shell_iff.mp hv).2
        have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hterm : ∀ v ∈ d4Shell m, flin v =
          ((1 / 2 : ℝ) * (Real.exp (T * (1 - (m : ℝ))) / T)) *
            (T * ⟪v, Ht.toEuclideanLin v⟫_ℝ - (T / 4) * (2 * (m : ℝ)) * H.trace) := fun v hv => by
        have hv4 : (4 : ℝ) ≤ ‖v‖ ^ 2 := hge4 v hv
        dsimp [flin]; simp only [hv4, ↓reduceIte]; rw [(mem_d4Shell_iff.mp hv).2]
        have : 2 * (m : ℝ) / 2 = (m : ℝ) := by ring
        rw [this]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_d4Shell_inner_quad_q3 m Ht, hHt_tr, Finset.sum_const, nsmul_eq_mul]
      ring
    · refine Finset.sum_eq_zero fun v hv => ?_
      have hsq := (mem_d4Shell_iff.mp hv).2
      have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
      dsimp [flin]; simp only [show ¬ ((4 : ℝ) ≤ ‖v‖ ^ 2) by linarith, ↓reduceIte]
  -- Rewrite the LHS using `a1`, `a0`, `alin`, `pterm`
  have htsum1 : (1 / (2 * J)) * (∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
      hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) else 0) = ∑' v : D4, a1 v := by
    rw [← tsum_mul_left]
    refine tsum_congr fun v => by
      dsimp [a1]; split_ifs with hv
      · rw [hhAux_def v hv]
      · rw [mul_zero]
  have htsum0 : (1 / 2 : ℝ) * (∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
      hAux T ((1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2) else 0) = ∑' v : D4, a0 v := by
    rw [← tsum_mul_left]
    refine tsum_congr fun v => by
      dsimp [a0]; split_ifs with hv
      · rw [hhAux_undef v hv]
      · rw [mul_zero]
  have htsump : (1 / 2 : ℝ) * (∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
      (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T) else 0) =
      ∑' v : D4, pterm v := by
    rw [← tsum_mul_left]
    refine tsum_congr fun v => by
      dsimp [pterm]; split_ifs with hv <;> ring
  rw [htsum1, htsum0, htsump]
  have hdecomp : (∑' v : D4, a1 v) - (∑' v : D4, a0 v) + (∑' v : D4, pterm v) * (J - 1) =
      (∑' v : D4, (a1 v - a0 v - alin v)) + (∑' v : D4, pterm v) * (J - 1 - H.trace) := by
    rw [(ha1_sum.sub ha0_sum).tsum_sub halin_sum, ha1_sum.tsum_sub ha0_sum]
    linear_combination hlin_cancel
  rw [hdecomp]
  -- Bound Part 1: `|∑' v, (a1 v - a0 v - alin v)| ≤ (1 / 2) * frobNorm H ^ 2`
  have hterm_bd : ∀ v : D4, |a1 v - a0 v - alin v| ≤
      ((4 * (10 : ℝ) ^ 7 / T ^ 2) * frobNorm H ^ 2) * Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := fun v => by
    dsimp [a1, a0, alin]
    split_ifs with hv
    · exact q3_tail_term_taylor hT H hH hr v hv
    · simp only [sub_self, abs_zero]; positivity
  have hsum_rem : Summable fun v : D4 => |a1 v - a0 v - alin v| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_bd (hbase_sum.mul_left _)
  have hpart1 : |∑' v : D4, (a1 v - a0 v - alin v)| ≤ (1 / 2 : ℝ) * frobNorm H ^ 2 := by
    have hsum_rem_norm : Summable fun v : D4 => ‖a1 v - a0 v - alin v‖ := by
      simpa only [Real.norm_eq_abs] using hsum_rem
    have h1 : |∑' v : D4, (a1 v - a0 v - alin v)| ≤ ∑' v : D4, |a1 v - a0 v - alin v| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_rem_norm
    have h2 : ∑' v : D4, |a1 v - a0 v - alin v| ≤
        ((4 * (10 : ℝ) ^ 7 / T ^ 2) * frobNorm H ^ 2) * (B_inf_const / 12) := by
      have hle := Summable.tsum_le_tsum hterm_bd hsum_rem (hbase_sum.mul_left _)
      rw [tsum_mul_left] at hle
      have hS_eq : ∑' v : D4, Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) = B_inf_const / 12 := by
        unfold B_inf_const; ring
      rwa [hS_eq] at hle
    have hcoeff : (4 * (10 : ℝ) ^ 7 / T ^ 2) * (B_inf_const / 12) ≤ 1 / 2 := by
      have hT2 : 200 * (100000 * (B_inf_const + 1)) ≤ T ^ 2 := by
        have := mul_le_mul hT200 hTtail (by positivity) hTpos.le
        nlinarith only [this]
      rw [show (4 * (10 : ℝ) ^ 7 / T ^ 2) * (B_inf_const / 12) =
          (4 * (10 : ℝ) ^ 7 * B_inf_const) / (12 * T ^ 2) by ring,
        div_le_iff₀ (by positivity)]
      linarith
    calc |∑' v : D4, (a1 v - a0 v - alin v)|
        ≤ ((4 * (10 : ℝ) ^ 7 / T ^ 2) * (B_inf_const / 12)) * frobNorm H ^ 2 := by linarith
      _ ≤ (1 / 2 : ℝ) * frobNorm H ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  -- Bound Part 2: `|(∑' v, pterm v) * (J - 1 - H.trace)| ≤ (1 / 2) * frobNorm H ^ 2`
  have hpart2 : |(∑' v : D4, pterm v) * (J - 1 - H.trace)| ≤ (1 / 2 : ℝ) * frobNorm H ^ 2 := by
    rw [abs_mul]
    have hp_abs : |∑' v : D4, pterm v| ≤ 1 / 100 := by
      rw [← htsump]; exact pStar_tail_abs_le hT
    have hJ_quad : |J - 1 - H.trace| ≤ 4 * frobNorm H ^ 2 := by
      have hdet := det_one_add_bound_q3 H (by linarith)
      rw [trace_mul_self_of_isSymm_q3 H hH] at hdet
      have htr_sq : H.trace ^ 2 ≤ 4 * frobNorm H ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_trace_le_frobNorm_q3 H) 2
        rw [sq_abs] at this; linarith
      have hrew : J - 1 - H.trace = (J - (1 + H.trace + (H.trace ^ 2 - frobNorm H ^ 2) / 2)) +
          (H.trace ^ 2 - frobNorm H ^ 2) / 2 := by ring
      rw [hrew]
      have htri := abs_add_le (J - (1 + H.trace + (H.trace ^ 2 - frobNorm H ^ 2) / 2))
        ((H.trace ^ 2 - frobNorm H ^ 2) / 2)
      have h2 : |(H.trace ^ 2 - frobNorm H ^ 2) / 2| ≤ 2 * frobNorm H ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [htr_sq, sq_nonneg H.trace, sq_nonneg (frobNorm H)]
      have h3 : 120 * frobNorm H ^ 3 ≤ 2 * frobNorm H ^ 2 := by nlinarith only [hr0, hr]
      linarith only [htri, hdet, h2, h3]
    calc |∑' v : D4, pterm v| * |J - 1 - H.trace|
        ≤ (1 / 100 : ℝ) * (4 * frobNorm H ^ 2) := mul_le_mul hp_abs hJ_quad (abs_nonneg _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * frobNorm H ^ 2 := by nlinarith only [sq_nonneg (frobNorm H)]
  linarith [abs_add_le (∑' v : D4, (a1 v - a0 v - alin v)) ((∑' v : D4, pterm v) * (J - 1 - H.trace))]

/-- Split any summable `F : E4 → ℝ` on `D4` into `v = 0`, `d4Shell 1`, and `4 ≤ ‖v‖²`. -/
private lemma tsum_D4_split_01_tail (F : E4 → ℝ)
    (hFtail : Summable fun v : D4 => if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then F (v : E4) else 0) :
    (∑' v : D4, F (v : E4)) = F 0 + (∑ r ∈ d4Shell 1, F r) +
      (∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then F (v : E4) else 0) := by
  have hR_spec : ∀ x : E4, x ∈ d4Shell 1 ↔ x ∈ D4 ∧ ‖x‖ ^ 2 = 2 := fun x => by
    simpa using (mem_d4Shell_iff (m := 1) (v := x))
  generalize d4Shell 1 = R at hR_spec ⊢
  let s1 : Finset D4 := R.attach.map
    ⟨fun r : {x : E4 // x ∈ R} => (⟨r.1, (hR_spec r.1).mp r.2 |>.1⟩ : D4),
      fun a b h => Subtype.ext (congrArg (fun v : D4 => (v : E4)) h)⟩
  let s01 : Finset D4 := insert ⟨0, d4_zero_mem⟩ s1
  have h0_not_s1 : (⟨0, d4_zero_mem⟩ : D4) ∉ s1 := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨r, _, hr_eq⟩
    have hsq : ‖(r.1 : E4)‖ ^ 2 = 2 := ((hR_spec r.1).mp r.2).2
    have hr0 : (r.1 : E4) = 0 := congrArg (fun v : D4 => (v : E4)) hr_eq
    rw [hr0, norm_zero] at hsq; norm_num at hsq
  have hmem_s01_iff : ∀ v : D4, v ∈ s01 ↔ ¬ ((4 : ℝ) ≤ ‖(v : E4)‖ ^ 2) := by
    intro v
    obtain ⟨m, hm⟩ := d4_norm_sq_even (v : E4) v.2
    constructor
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | hv1
      · simp
      · rcases Finset.mem_map.mp hv1 with ⟨r, _, hr_eq⟩
        have hveq : (v : E4) = r.1 := (congrArg (fun u : D4 => (u : E4)) hr_eq).symm
        have hsq : ‖(v : E4)‖ ^ 2 = 2 := by rw [hveq]; exact ((hR_spec r.1).mp r.2).2
        linarith
    · intro hlt
      push Not at hlt
      have hm_le : m ≤ 1 := by
        by_contra h2; push Not at h2
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
        linarith
      interval_cases m
      · have hv0 : (v : E4) = 0 := by
          simp only [Nat.cast_zero, mul_zero, sq_eq_zero_iff, norm_eq_zero] at hm; exact hm
        have hveq : v = ⟨0, d4_zero_mem⟩ := Subtype.ext hv0
        rw [hveq]; exact Finset.mem_insert_self _ _
      · have hv1 : (v : E4) ∈ R := (hR_spec (v : E4)).mpr ⟨v.2, by simpa using hm⟩
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨(v : E4), hv1⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
  have hFfin : Summable fun v : D4 => if v ∈ s01 then F (v : E4) else 0 :=
    summable_of_ne_finset_zero (s := s01) fun v hv => by simp [hv]
  have hF_eq : (fun v : D4 => F (v : E4)) =
      fun v => (if v ∈ s01 then F (v : E4) else 0) +
        (if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then F (v : E4) else 0) := by
    ext v
    by_cases h4 : (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2
    · have hnot : v ∉ s01 := fun hm => (hmem_s01_iff v).mp hm h4
      simp [h4, hnot]
    · have hmem : v ∈ s01 := (hmem_s01_iff v).mpr h4
      simp [h4, hmem]
  rw [hF_eq, hFfin.tsum_add hFtail]
  congr 1
  rw [tsum_eq_sum (s := s01) (fun v hv => by simp [hv])]
  have hsum_s01 : (∑ v ∈ s01, if v ∈ s01 then F (v : E4) else 0) = ∑ v ∈ s01, F (v : E4) :=
    Finset.sum_congr rfl fun v hv => by simp [hv]
  rw [hsum_s01, Finset.sum_insert h0_not_s1]
  congr 1
  rw [Finset.sum_map]
  exact Finset.sum_attach R F

private lemma hAux_eq_exp_of_ge_74 (T s : ℝ) (hs : (7 / 4 : ℝ) ≤ s) :
    hAux T s = Real.exp (T * (1 - s)) / T := by
  unfold hAux h0 hInf
  rw [chiCut_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; linarith),
    chiInf_one_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; exact hs),
    psiCut_zero_of_abs_ge (by rw [abs_of_nonneg (by linarith)]; norm_num [deltaBump]; linarith)]
  ring

/-- **Uniform affine pressure coercivity `(A)` (Appendix Q.3)**:
There exist absolute constants `c'_* > 0`, `δ_* > 0`, `p_min > 0` (independent of `T ≥ T₀`)
such that for every `T ≥ T₀`, `p_min ≤ pStar T` and for every symmetric
`H : Matrix (Fin 4) (Fin 4) ℝ` with `frobNorm H ≤ δ_*`,
`c'_* * frobNorm H ^ 2 ≤ (∑' v : D4, fStar T ((1 + H).toEuclideanLin v)) - (∑' v : D4, fStar T v) + pStar T * ((1 + H).det - 1)`. -/
theorem fStar_affine_coercive :
    ∃ c'_star δ_star p_min : ℝ, 0 < c'_star ∧ 0 < δ_star ∧ 0 < p_min ∧
      ∀ T : ℝ, T₀ ≤ T →
        p_min ≤ pStar T ∧
        ∀ H : Matrix (Fin 4) (Fin 4) ℝ, H.IsSymm → frobNorm H ≤ δ_star →
          c'_star * frobNorm H ^ 2 ≤
            (∑' v : D4, fStar T ((1 + H).toEuclideanLin (v : E4))) -
            (∑' v : D4, fStar T (v : E4)) +
            pStar T * ((1 + H).det - 1) := by
  refine ⟨13, 1 / 200000, 3, by norm_num, by norm_num, by norm_num, fun T hT =>
    ⟨pStar_ge_three T hT, fun H hH hr => ?_⟩⟩
  have hT200 : (200 : ℝ) ≤ T := le_trans T0_ge_200 hT
  have hTpos : 0 < T := by linarith
  have hr0 := frobNorm_nonneg_q3 H
  have hr12 : frobNorm H ≤ 1 / 12 := by linarith
  let Ht : Matrix (Fin 4) (Fin 4) ℝ := Q0Mat * H * Q0Mat
  let J : ℝ := (1 + H).det
  have hJ_pos : 0 < J := by linarith [one_add_det_ge_half_q3 H hr12]
  have hHt_sym : Ht.IsSymm := Q0Mat_conj_isSymm_q3 H hH
  have hHt_frob : frobNorm Ht = frobNorm H := Q0Mat_conj_frobNorm_q3 H hH
  have hHt_r12 : frobNorm Ht ≤ 1 / 12 := by rw [hHt_frob]; exact hr12
  have hpH := fStar_affine_poisson hTpos H hH hr12
  have hp0 : (∑' v : D4, fStar T (v : E4)) =
      (1 / 2 : ℝ) * ∑' v : D4, hAux T ((1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2) := by
    have h0 := fStar_affine_poisson hTpos 0 Matrix.isSymm_zero (by simp [frobNorm])
    simpa [mat_inv_one_q3, toEuclideanLin_one_q3] using h0
  rw [hpH, hp0]
  have hbase_sum : Summable fun v : D4 => Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) :=
    (summable_D4_poly_exp (1 / 24) (by norm_num) 0 0).congr fun v => by simp
  have htailH_sum : Summable fun v : D4 =>
      if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
        hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) else 0 := by
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hbase_sum
    · split_ifs with hv
      · have hclose := norm_sq_inv_one_add_close_q3 Ht hHt_sym hHt_r12 (v : E4)
        rw [hHt_frob] at hclose
        rw [hAux_eq_exp_of_ge_74 T _ (by nlinarith only [(abs_le.mp hclose).1, hr, hv])]
        positivity
      · rfl
    · split_ifs with hv
      · have hclose := norm_sq_inv_one_add_close_q3 Ht hHt_sym hHt_r12 (v : E4)
        rw [hHt_frob] at hclose
        have hsv : (9 / 20 : ℝ) * ‖(v : E4)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2 := by
          nlinarith only [(abs_le.mp hclose).1, hr, hv]
        rw [hAux_eq_exp_of_ge_74 T _ (by linarith)]
        have harg : T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) ≤
            -(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2 := by
          have : 1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2 ≤ -(1 / 5 : ℝ) * ‖(v : E4)‖ ^ 2 := by
            linarith only [hsv, hv]
          nlinarith only [this, hT200, hv]
        rw [div_le_iff₀ hTpos]
        calc Real.exp (T * (1 - (1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2))
            ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := Real.exp_le_exp.mpr harg
          _ ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) * T := by
              nlinarith [Real.exp_pos (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2)]
      · positivity
  have htail0_sum : Summable fun v : D4 =>
      if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then hAux T ((1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2) else 0 := by
    refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) hbase_sum
    · split_ifs with hv
      · rw [hAux_eq_exp_of_ge_74 T _ (by linarith)]; positivity
      · rfl
    · split_ifs with hv
      · rw [hAux_eq_exp_of_ge_74 T _ (by linarith)]
        have harg : T * (1 - (1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2) ≤ -(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2 := by
          have : 1 - (1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2 ≤ -(1 / 4 : ℝ) * ‖(v : E4)‖ ^ 2 := by linarith
          nlinarith only [this, hT200, hv]
        rw [div_le_iff₀ hTpos]
        calc Real.exp (T * (1 - (1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2))
            ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) := Real.exp_le_exp.mpr harg
          _ ≤ Real.exp (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2) * T := by
              nlinarith [Real.exp_pos (-(1 / 24 : ℝ) * ‖(v : E4)‖ ^ 2)]
      · positivity
  rw [tsum_D4_split_01_tail (fun x => hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin x‖ ^ 2)) htailH_sum,
    tsum_D4_split_01_tail (fun x => hAux T ((1 / 2 : ℝ) * ‖x‖ ^ 2)) htail0_sum]
  -- Evaluate the `v = 0` and undeformed `d4Shell 1` values
  have h0_H : hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin 0‖ ^ 2) = M_aux := by
    simp [hAux_zero]
  have h0_0 : hAux T ((1 / 2 : ℝ) * ‖(0 : E4)‖ ^ 2) = M_aux := by
    simp [hAux_zero]
  have hs1_0 : ∑ r ∈ d4Shell 1, hAux T ((1 / 2 : ℝ) * ‖r‖ ^ 2) = 24 * T⁻¹ := by
    have h1 : ∀ r ∈ d4Shell 1, hAux T ((1 / 2 : ℝ) * ‖r‖ ^ 2) = T⁻¹ := fun r hr1 => by
      have hsq : ‖r‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp hr1).2
      rw [hsq, show (1 / 2 : ℝ) * 2 = (1 : ℕ) by norm_num,
        hAux_eq_gT_pos_nat T hT 1 le_rfl]
      simp [one_div]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, card_d4Shell_one_q3]
  rw [h0_H, h0_0, hs1_0]
  -- 3. Combine exact `v = 0` nonnegativity + `q3_shell1_lower` + `q3_tail_bound`
  have h0_nn : 0 ≤ (1 / (2 * J)) * M_aux - (1 / 2 : ℝ) * M_aux + ((1 / 2 : ℝ) * M_aux) * (J - 1) := by
    have halg : (1 / (2 * J)) * M_aux - (1 / 2 : ℝ) * M_aux + ((1 / 2 : ℝ) * M_aux) * (J - 1) =
        (M_aux / (2 * J)) * (J - 1) ^ 2 := by field_simp [hJ_pos.ne']; ring
    rw [halg]
    exact mul_nonneg (div_nonneg M_aux_pos.le (by positivity)) (sq_nonneg _)
  have hs1_lo := q3_shell1_lower hT H hH hr
  have htail_lo := (abs_le.mp (q3_tail_bound hT H hH hr)).1
  have hcub : 10000 * frobNorm H ^ 3 ≤ frobNorm H ^ 2 := by nlinarith only [hr0, hr]
  unfold pStar
  have hrew :
      (1 / (2 * J)) * (M_aux + (∑ r ∈ d4Shell 1,
          hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin r‖ ^ 2)) +
        ∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) else 0) -
      (1 / 2 : ℝ) * (M_aux + 24 * T⁻¹ +
        ∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          hAux T ((1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2) else 0) +
      ((1 / 2 : ℝ) * (M_aux + 24 * T⁻¹ - 12) +
        (1 / 2 : ℝ) * ∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T) else 0) *
        (J - 1) =
      ((1 / (2 * J)) * M_aux - (1 / 2 : ℝ) * M_aux + ((1 / 2 : ℝ) * M_aux) * (J - 1)) +
      ((1 / (2 * J)) * (∑ r ∈ d4Shell 1,
          hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin r‖ ^ 2)) -
        12 * T⁻¹ + (12 * T⁻¹ - 6) * (J - 1)) +
      ((1 / (2 * J)) * (∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          hAux T ((1 / 2 : ℝ) * ‖(1 + Ht)⁻¹.toEuclideanLin (v : E4)‖ ^ 2) else 0) -
        (1 / 2 : ℝ) * (∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          hAux T ((1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2) else 0) +
        ((1 / 2 : ℝ) * ∑' v : D4, if (4 : ℝ) ≤ ‖(v : E4)‖ ^ 2 then
          (1 - (T / 4) * ‖(v : E4)‖ ^ 2) * (Real.exp (T * (1 - ‖(v : E4)‖ ^ 2 / 2)) / T) else 0) *
          (J - 1)) := by ring
  rw [hrew]
  nlinarith only [h0_nn, hs1_lo, htail_lo, hcub, sq_nonneg (frobNorm H)]

end Q3Affine

/-! ## Section 5 (Q.4 Part 1): Pre-limit finite residual comparison -/

section Q4Residual

/-- Normalized Gaussian `f_T(x) = (π / T)² * (exp T / T) * exp (-(π² / T) ‖x‖²)`,
whose 4D Fourier transform is `g_T(‖ξ‖²) = exp (T (1 - ‖ξ‖²)) / T`. -/
def gaussNorm (T : ℝ) (x : E4) : ℝ :=
  (Real.pi / T) ^ 2 * (Real.exp T / T) * Real.exp (-(Real.pi ^ 2 / T) * ‖x‖ ^ 2)

/-- Residual interaction `R_T(x) = f_T(x) - fStar T x`. -/
def residualKernel (T : ℝ) (x : E4) : ℝ :=
  gaussNorm T x - fStar T x

/-- Residual interaction `R_T` as a complex Schwartz function `𝓢(E4, ℂ)`. -/
def residualSchwartz (T : ℝ) (hT : 0 < T) : 𝓢(E4, ℂ) :=
  (((Real.pi / T) ^ 2 * (Real.exp T / T) : ℝ) : ℂ) •
      gaussianSchwartz (Real.pi ^ 2 / T) (div_pos (sq_pos_of_pos Real.pi_pos) hT) -
    fStarSchwartz T hT

lemma residualSchwartz_apply (T : ℝ) (hT : 0 < T) (x : E4) :
    residualSchwartz T hT x = ((residualKernel T x : ℝ) : ℂ) := by
  simp only [residualSchwartz, sub_apply, smul_apply, smul_eq_mul, gaussianSchwartz_apply,
    fStarSchwartz_apply, residualKernel, gaussNorm]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]

/-- Exact 4D Fourier transform of `residualSchwartz T`:
`(𝓕 R_T)(ξ) = exp (T (1 - ‖ξ‖²)) / T - hAux T (‖ξ‖²)`. -/
lemma fourier_residualSchwartz (T : ℝ) (hT : 0 < T) (ξ : E4) :
    (𝓕 (residualSchwartz T hT)) ξ =
      ((Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  unfold residualSchwartz
  rw [fourier_sub, fourier_smul, sub_apply, smul_apply, smul_eq_mul,
    fourier_gaussianSchwartz]
  have hf_inv : 𝓕 (fStarSchwartz T hT) = hAuxSchwartz T hT := by
    unfold fStarSchwartz
    exact FourierTransform.fourier_fourierInv_eq (hAuxSchwartz T hT)
  rw [hf_inv, hAuxSchwartz_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hTne : T ≠ 0 := hT.ne'
  have hcoeff : (Real.pi / T) ^ 2 * (Real.exp T / T) * (Real.pi / (Real.pi ^ 2 / T)) ^ 2 =
      Real.exp T / T := by field_simp
  have harg : -(Real.pi ^ 2 / (Real.pi ^ 2 / T)) * ‖ξ‖ ^ 2 = -T * ‖ξ‖ ^ 2 := by field_simp
  have hexp : Real.exp T * Real.exp (-T * ‖ξ‖ ^ 2) = Real.exp (T * (1 - ‖ξ‖ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (Real.pi / T) ^ 2 * (Real.exp T / T) *
        ((Real.pi / (Real.pi ^ 2 / T)) ^ 2 * Real.exp (-(Real.pi ^ 2 / (Real.pi ^ 2 / T)) * ‖ξ‖ ^ 2)) -
        hAux T (‖ξ‖ ^ 2)
      = ((Real.pi / T) ^ 2 * (Real.exp T / T) * (Real.pi / (Real.pi ^ 2 / T)) ^ 2) *
          Real.exp (-T * ‖ξ‖ ^ 2) - hAux T (‖ξ‖ ^ 2) := by rw [harg]; ring
    _ = (Real.exp T / T) * Real.exp (-T * ‖ξ‖ ^ 2) - hAux T (‖ξ‖ ^ 2) := by rw [hcoeff]
    _ = (Real.exp T * Real.exp (-T * ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2) := by ring
    _ = Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2) := by rw [hexp]

/-- Exact lattice sum identity (Q.4 Part 1):
`∑_{v ∈ D₄} R_T(v) = (1 / 2) * (exp T / T - hAux T 0)`. -/
theorem residual_D4_sum_eq (T : ℝ) (hT : T₀ ≤ T) :
    (∑' v : D4, residualKernel T (v : E4)) = (1 / 2 : ℝ) * (Real.exp T / T - hAux T 0) := by
  have : Countable D4 := countable_D4
  have hTpos : 0 < T := lt_of_lt_of_le T0_pos hT
  have hp := poisson_D4_schwartz (residualSchwartz T hTpos)
  simp_rw [residualSchwartz_apply, fourier_residualSchwartz] at hp
  have hzero_rhs : ∀ v : D4, v ≠ ⟨0, d4_zero_mem⟩ →
      ((Real.exp (T * (1 - ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ ^ 2)) / T -
        hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ ^ 2) : ℝ) : ℂ) = 0 := by
    intro v hv
    have hv_ne : (v : E4) ≠ 0 := fun h0 => hv (Subtype.ext h0)
    obtain ⟨m, hm⟩ := d4_norm_sq_even (v : E4) v.2
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm
      simp only [Nat.cast_zero, mul_zero, sq_eq_zero_iff, norm_eq_zero] at hm
      exact hv_ne hm
    have hnorm : ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ ^ 2 = (m : ℝ) := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
        Real.sq_sqrt (by norm_num), Q0Mat_norm_sq_q, hm]
      ring
    rw [hnorm, hAux_eq_gT_pos_nat T hT m hm_pos, sub_self, Complex.ofReal_zero]
  have hsum_rhs : (∑' v : D4,
      ((Real.exp (T * (1 - ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ ^ 2)) / T -
        hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ ^ 2) : ℝ) : ℂ)) =
      ((Real.exp (T * (1 - ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin ((⟨0, d4_zero_mem⟩ : D4) : E4)‖ ^ 2)) / T -
        hAux T (‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin ((⟨0, d4_zero_mem⟩ : D4) : E4)‖ ^ 2) : ℝ) : ℂ) :=
    tsum_eq_single (⟨0, d4_zero_mem⟩ : D4) hzero_rhs
  rw [hsum_rhs] at hp
  simp only [map_zero, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, mul_one] at hp
  have hcast : (∑' v : D4, ((residualKernel T (v : E4) : ℝ) : ℂ)) =
      ((∑' v : D4, residualKernel T (v : E4) : ℝ) : ℂ) := (Complex.ofReal_tsum _).symm
  rw [hcast] at hp
  have hrhs : (1 / 2 : ℂ) * ((Real.exp T / T - hAux T 0 : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * (Real.exp T / T - hAux T 0) : ℝ) : ℂ) := by push_cast; ring
  rw [hrhs] at hp
  exact Complex.ofReal_injective hp

/-- Helper: finite sum of integrable functions is integrable. -/
private lemma integrable_finsetSum_q {ι G : Type*} [NormedAddCommGroup G]
    (s : Finset ι) {f : ι → E4 → G} (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Fourier representation of the finite double sum of `residualKernel T`:
`∑_{x,y ∈ P} R_T(x - y) = ∫ ξ, (g_T(‖ξ‖²) - hAux T (‖ξ‖²)) * ‖∑_{x ∈ P} e^{2πi ⟨x, ξ⟩}‖² dξ`. -/
private lemma residual_double_sum_eq_integral (T : ℝ) (hT : 0 < T) (P : Finset E4) :
    (∑ x ∈ P, ∑ y ∈ P, residualKernel T (x - y)) =
      ∫ ξ : E4, (Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)) *
        ‖∑ x ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
  let Rhat : 𝓢(E4, ℂ) := 𝓕 (residualSchwartz T hT)
  have hRhat_eq : ∀ ξ : E4, Rhat ξ =
      ((Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2) : ℝ) : ℂ) :=
    fourier_residualSchwartz T hT
  have hinv : ∀ z : E4, ((residualKernel T z : ℝ) : ℂ) =
      ∫ ξ : E4, Complex.exp (2 * Real.pi * Complex.I * (⟪z, ξ⟫_ℝ : ℂ)) * Rhat ξ := by
    intro z
    have h1 : 𝓕⁻ (𝓕 (residualSchwartz T hT)) = residualSchwartz T hT :=
      FourierTransform.fourierInv_fourier_eq (residualSchwartz T hT)
    have h2 : (𝓕⁻ Rhat) z = ((residualKernel T z : ℝ) : ℂ) := by
      dsimp [Rhat]; rw [h1, residualSchwartz_apply]
    rw [← h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul, real_inner_comm]
    congr 2; push_cast; ring
  have hint_xy : ∀ x y : E4, Integrable
      (fun ξ : E4 => Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ)) * Rhat ξ) := by
    intro x y
    refine Rhat.integrable.norm.mono'
      (((Continuous.cexp (by fun_prop)).mul Rhat.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ))‖ = 1 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ) =
          ((2 * Real.pi * ⟪x - y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have hsum_c' : ((∑ x ∈ P, ∑ y ∈ P, residualKernel T (x - y) : ℝ) : ℂ) =
      ∫ ξ : E4, (((Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)) *
        ‖∑ x ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum]
    simp_rw [hinv]
    have hinner : ∀ x ∈ P, (∑ y ∈ P, ∫ ξ : E4,
        Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ)) * Rhat ξ) =
        ∫ ξ : E4, ∑ y ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ)) * Rhat ξ :=
      fun x _ => (integral_finsetSum P fun y _ => hint_xy x y).symm
    rw [Finset.sum_congr rfl hinner,
      ← integral_finsetSum P fun x _ => integrable_finsetSum_q P fun y _ => hint_xy x y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hsq_norm : ∑ x ∈ P, ∑ y ∈ P,
        Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ)) =
        ((‖∑ x ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : ∀ y : E4,
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) =
            Complex.exp (-2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ)) := by
        intro y
        rw [← Complex.exp_conj]
        congr 1
        simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      have hmul_c : (∑ x ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) *
          starRingEnd ℂ (∑ y ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪y, ξ⟫_ℝ : ℂ))) =
          ∑ x ∈ P, ∑ y ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ)) := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hconj y, ← Complex.exp_add, inner_sub_left]
        congr 1; push_cast; ring
      rw [← hmul_c, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpull : ∑ x ∈ P, ∑ y ∈ P,
        Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ)) * Rhat ξ =
        (∑ x ∈ P, ∑ y ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x - y, ξ⟫_ℝ : ℂ))) * Rhat ξ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
    rw [hpull, hsq_norm, hRhat_eq, ← Complex.ofReal_mul]
    congr 1
    exact mul_comm (‖∑ x ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2) _
  have hcast_int : (∫ ξ : E4, (((Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)) *
        ‖∑ x ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ ξ : E4, (Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)) *
        ‖∑ x ∈ P, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast_int] at hsum_c'
  exact Complex.ofReal_injective hsum_c'

/-- Elementary Cauchy–Schwarz inequality on a finite-measure set `B ⊆ E4`:
`(∫ x in B, f x)² ≤ (volume B).toReal * ∫ x in B, (f x)²`. -/
private lemma sq_setIntegral_le_volume_mul_setIntegral_sq {B : Set E4} (hB_top : volume B ≠ ⊤)
    {f : E4 → ℝ} (hf : IntegrableOn f B) (hf2 : IntegrableOn (fun x => (f x) ^ 2) B) :
    (∫ x in B, f x) ^ 2 ≤ (volume B).toReal * ∫ x in B, (f x) ^ 2 := by
  by_cases hvol0 : (volume B).toReal = 0
  · have hmeas0 : volume B = 0 := (ENNReal.toReal_eq_zero_iff _).mp hvol0 |>.resolve_right hB_top
    simp [hmeas0]
  · have hvol_pos : 0 < (volume B).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol0)
    let t : ℝ := (∫ x in B, f x) / (volume B).toReal
    have hconst_int : IntegrableOn (fun _ : E4 => t ^ 2) B :=
      integrableOn_const hB_top
    have hnn : 0 ≤ ∫ x in B, (f x - t) ^ 2 :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    have hexp : (fun x : E4 => (f x - t) ^ 2) =
        fun x => (f x) ^ 2 - (2 * t) * f x + t ^ 2 := by ext x; ring
    rw [hexp] at hnn
    have hlin : ∫ x in B, ((f x) ^ 2 - (2 * t) * f x + t ^ 2) =
        (∫ x in B, (f x) ^ 2) - (2 * t) * (∫ x in B, f x) + (volume B).toReal * t ^ 2 := by
      have h1 : Integrable (fun x => (f x) ^ 2 - (2 * t) * f x) (volume.restrict B) :=
        hf2.sub (hf.const_mul (2 * t))
      rw [integral_add h1 hconst_int, integral_sub hf2 (hf.const_mul (2 * t)),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
    rw [hlin] at hnn
    have hsimp : (volume B).toReal * t ^ 2 = (∫ x in B, f x) ^ 2 / (volume B).toReal := by
      dsimp [t]; field_simp
    have hsimp2 : 2 * t * ∫ x in B, f x = 2 * ((∫ x in B, f x) ^ 2 / (volume B).toReal) := by
      dsimp [t]; ring
    rw [hsimp, hsimp2] at hnn
    have h1 : (∫ x in B, f x) ^ 2 / (volume B).toReal ≤ ∫ x in B, (f x) ^ 2 := by linarith
    have h2 := (div_le_iff₀ hvol_pos).mp h1
    linarith

/-- Volume scaling of Euclidean balls in `E4`. -/
private lemma volume_ball_e4_kernel (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : E4) r)).toReal =
      r ^ 4 * (volume (Metric.ball (0 : E4) 1)).toReal := by
  rw [InnerProductSpace.volume_ball (0 : E4) r, InnerProductSpace.volume_ball (0 : E4) 1]
  have hdim : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
  rw [hdim]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

private lemma volume_ball1_e4_kernel_pos : 0 < (volume (Metric.ball (0 : E4) 1)).toReal := by
  have hne0 : volume (Metric.ball (0 : E4) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
  have hneTop : volume (Metric.ball (0 : E4) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  exact ENNReal.toReal_pos hne0 hneTop

/-- Pre-limit finite-set residual lower bound (Q.4 Part 1):
for any `T ≥ T₀` and any sequence `P_j ⊆ B(0, r_j)` of asymptotic lower density `≥ 1/2`,
`liminf (1 / |P_j|) ∑_{x,y ∈ P_j} R_T(x - y) ≥ (1 / 2) * (exp T / T - hAux T 0)`. -/
theorem residual_finite_liminf_ge (T : ℝ) (hT : T₀ ≤ T)
    (r : ℕ → ℝ) (P : ℕ → Finset E4)
    (hr_pos : ∀ j, 0 < r j)
    (hr_top : Tendsto r atTop atTop)
    (hP_ne : ∀ j, (P j).Nonempty)
    (hP_sub : ∀ j, (P j : Set E4) ⊆ Metric.ball (0 : E4) (r j))
    (hdens : ((1 / 2 : ℝ) : EReal) ≤
      Filter.liminf
        (fun j => ((((P j).card : ℝ) / (volume (Metric.ball (0 : E4) (r j))).toReal : ℝ) : EReal))
        atTop) :
    ((1 / 2 : ℝ) * (Real.exp T / T - hAux T 0) : EReal) ≤
      Filter.liminf
        (fun j => (((1 / ((P j).card : ℝ)) *
          ∑ x ∈ P j, ∑ y ∈ P j, residualKernel T (x - y) : ℝ) : EReal))
        atTop := by
  have : Countable D4 := countable_D4
  have hTpos : 0 < T := lt_of_lt_of_le T0_pos hT
  let R0 : ℝ := Real.exp T / T - hAux T 0
  have hRhat_nn : ∀ ξ : E4, 0 ≤ Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2) := fun ξ =>
    sub_nonneg.mpr (hAux_le_gT T hT (‖ξ‖ ^ 2) (sq_nonneg _))
  have hR0_nn : 0 ≤ R0 := by simpa [R0] using hRhat_nn 0
  -- Nonnegativity of every finite double sum
  have hterm_nn : ∀ j, 0 ≤ (1 / ((P j).card : ℝ)) * ∑ x ∈ P j, ∑ y ∈ P j, residualKernel T (x - y) := by
    intro j
    rw [residual_double_sum_eq_integral T hTpos (P j)]
    refine mul_nonneg (by positivity) (integral_nonneg fun ξ => ?_)
    exact mul_nonneg (hRhat_nn ξ) (sq_nonneg _)
  rcases eq_or_lt_of_le hR0_nn with hR0_zero | hR0_pos
  · -- Degenerate case `R0 = 0`: immediate from nonnegativity
    have hzero : ((1 / 2 : ℝ) * R0 : EReal) = (0 : ℝ) := by rw [← hR0_zero]; simp
    change ((1 / 2 : ℝ) * R0 : EReal) ≤ _
    rw [hzero]
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun j => EReal.coe_le_coe_iff.mpr (hterm_nn j))
  · -- Main case `0 < R0`: prove `((1/2) * λ : EReal) ≤ liminf` for every `0 < λ < R0`
    have hfor_lam : ∀ lam : ℝ, 0 < lam → lam < R0 →
        (((1 / 2 : ℝ) * lam : ℝ) : EReal) ≤
          Filter.liminf
            (fun j => (((1 / ((P j).card : ℝ)) *
              ∑ x ∈ P j, ∑ y ∈ P j, residualKernel T (x - y) : ℝ) : EReal))
            atTop := by
      intro lam hlam_pos hlam_lt
      have hRhat_cont : Continuous (fun ξ : E4 =>
          Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)) := by
        have h1 : Continuous (fun ξ : E4 => ((𝓕 (residualSchwartz T hTpos)) ξ).re) :=
          Complex.continuous_re.comp (𝓕 (residualSchwartz T hTpos)).continuous
        refine h1.congr fun ξ => ?_
        rw [fourier_residualSchwartz, Complex.ofReal_re]
      have hopen : IsOpen {ξ : E4 | lam < Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)} :=
        isOpen_lt continuous_const hRhat_cont
      have h0mem : (0 : E4) ∈ {ξ : E4 | lam < Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)} := by
        simpa [R0] using hlam_lt
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
      -- Radial bump `b` supported in `‖ξ‖ < ε / 2`
      let b1D : ContDiffBump (0 : ℝ) :=
        { rIn := (ε / 4) ^ 2
          rOut := (ε / 2) ^ 2
          rIn_pos := by positivity
          rIn_lt_rOut := by nlinarith }
      let b : 𝓢(E4, ℂ) := radialBumpSchwartz b1D
      have hb_apply : ∀ ξ : E4, b ξ = ((b1D (‖ξ‖ ^ 2) : ℝ) : ℂ) := fun _ => rfl
      have hb_supp : ∀ ξ : E4, ε / 2 ≤ ‖ξ‖ → b ξ = 0 := by
        intro ξ hξ
        rw [hb_apply, Complex.ofReal_eq_zero]
        apply b1D.zero_of_le_dist
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖ξ‖), b1D]
        nlinarith
      -- Let `η = 𝓕⁻ b` (real-valued, even, Schwartz)
      let η : 𝓢(E4, ℂ) := 𝓕⁻ b
      have hη_real : ∀ z : E4, (η z).im = 0 := by
        intro z
        have h := fourierInv_even_real_eq_cos b
          (fun ξ => by rw [hb_apply]; simp)
          (fun ξ => by rw [hb_apply, hb_apply, norm_neg]) z
        change ((𝓕⁻ b) z).im = 0
        rw [h]; simp
      -- Normalization constant `c = ∫ z, ‖η z‖² = ∫ ξ, ‖b ξ‖² > 0`
      let c : ℝ := ∫ z : E4, ‖η z‖ ^ 2
      have hc_eq : c = ∫ ξ : E4, (b1D (‖ξ‖ ^ 2)) ^ 2 := by
        dsimp [c, η]
        rw [SchwartzMap.integral_norm_sq_fourierInv]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [hb_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hc_pos : 0 < c := by
        rw [hc_eq]
        have hball_pos : 0 < (volume (Metric.ball (0 : E4) (ε / 4))).toReal := by
          rw [volume_ball_e4_kernel (ε / 4) (by positivity)]
          exact mul_pos (by positivity) volume_ball1_e4_kernel_pos
        have hint_b2 : Integrable (fun ξ : E4 => (b1D (‖ξ‖ ^ 2)) ^ 2) := by
          have h1 : Integrable (fun ξ : E4 => ‖b ξ‖ ^ 2) := by
            refine (b.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 b)).mono'
              (b.continuous.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _), sq]
            exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ b ξ) (norm_nonneg _)
          exact h1.congr (Filter.Eventually.of_forall fun ξ => by
            dsimp only
            rw [hb_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs])
        have hle_int : (volume (Metric.ball (0 : E4) (ε / 4))).toReal ≤
            ∫ ξ : E4, (b1D (‖ξ‖ ^ 2)) ^ 2 := by
          have h1 : (volume (Metric.ball (0 : E4) (ε / 4))).toReal =
              ∫ _ξ in Metric.ball (0 : E4) (ε / 4), (1 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
          rw [h1]
          have h2 : ∫ _ξ in Metric.ball (0 : E4) (ε / 4), (1 : ℝ) ≤
              ∫ ξ in Metric.ball (0 : E4) (ε / 4), (b1D (‖ξ‖ ^ 2)) ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const MeasureTheory.measure_ball_lt_top.ne)
              hint_b2.integrableOn Metric.isOpen_ball.measurableSet fun ξ hξ => ?_
            have hlt : ‖ξ‖ < ε / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
            have h1b : b1D (‖ξ‖ ^ 2) = 1 :=
              b1D.one_of_mem_closedBall (by
                simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖ξ‖), b1D]
                nlinarith [norm_nonneg ξ])
            rw [h1b]; norm_num
          exact h2.trans (setIntegral_le_integral hint_b2 (Filter.Eventually.of_forall fun _ => sq_nonneg _))
        linarith
      -- Define probability density `φ(z) = ‖η z‖² / c` and its complex Schwartz lift `φC`
      let φC : 𝓢(E4, ℂ) := ((c⁻¹ : ℝ) : ℂ) • SchwartzMap.smulLeftCLM ℂ (η : E4 → ℂ) η
      let φ : E4 → ℝ := fun z => ‖η z‖ ^ 2 / c
      have hφC_apply : ∀ z : E4, φC z = ((φ z : ℝ) : ℂ) := by
        intro z
        have hη_eq : η z = (((η z).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hη_real z])
        have hnorm_sq : ‖η z‖ ^ 2 = (η z).re ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hη_real z]; ring
        simp only [φC, smul_apply, smul_eq_mul,
          SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth]
        rw [hη_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1; dsimp [φ]; rw [hnorm_sq]; ring
      have hφ_nn : ∀ z : E4, 0 ≤ φ z := fun z => by dsimp [φ]; positivity
      have hφ_int : Integrable φ := by
        have h1 : Integrable (fun z : E4 => (φC z).re) volume := (φC.integrable (μ := volume)).re
        exact h1.congr (Filter.Eventually.of_forall fun z => by dsimp only; rw [hφC_apply]; simp)
      have hφ_int_eq_one : ∫ z : E4, φ z = 1 := by
        dsimp [φ]
        rw [integral_div]
        exact div_self hc_pos.ne'
      -- Compute `𝓕 φC` as the convolution `hConv(ξ) = c⁻¹ * ∫ y, b y * b (ξ - y)`
      let hConv : E4 → ℂ := fun ξ => ((c⁻¹ : ℝ) : ℂ) * ∫ y : E4, b y * b (ξ - y)
      have hhConv_supp : ∀ ξ : E4, ε ≤ ‖ξ‖ → hConv ξ = 0 := by
        intro ξ hξ
        dsimp [hConv]
        have hzero : ∀ y : E4, b y * b (ξ - y) = 0 := fun y => by
          by_cases hy : ε / 2 ≤ ‖y‖
          · rw [hb_supp y hy, zero_mul]
          · push Not at hy
            have hsub : ε / 2 ≤ ‖ξ - y‖ := by
              have htri : ‖ξ‖ ≤ ‖ξ - y‖ + ‖y‖ := by simpa using norm_add_le (ξ - y) y
              linarith
            rw [hb_supp (ξ - y) hsub, mul_zero]
        simp [hzero]
      have hhConv_cont : Continuous hConv := by
        dsimp [hConv]
        refine continuous_const.mul ?_
        have hbd : ∃ B : ℝ, ∀ y : E4, ‖b y‖ ≤ B :=
          ⟨SchwartzMap.seminorm ℝ 0 0 b, fun y => SchwartzMap.norm_le_seminorm ℝ b y⟩
        obtain ⟨B, hB⟩ := hbd
        refine continuous_of_dominated (bound := fun y : E4 => B * ‖b y‖) ?_ ?_ ?_ ?_
        · intro ξ
          exact (b.continuous.mul (b.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        · intro ξ
          refine Filter.Eventually.of_forall fun y => ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hB (ξ - y)) (norm_nonneg _)
        · exact b.integrable.norm.const_mul B
        · refine Filter.Eventually.of_forall fun y => ?_
          exact continuous_const.mul (b.continuous.comp (continuous_id.sub continuous_const))
      have hhConv_int : Integrable hConv := by
        have hcs : HasCompactSupport hConv := by
          rw [HasCompactSupport]
          refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) ε) (isClosed_tsupport _) ?_
          refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
          simp only [Function.mem_support, ne_eq] at hξ
          simp only [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt; push Not at hgt
          exact hξ (hhConv_supp ξ hgt.le)
        exact hhConv_cont.integrable_of_hasCompactSupport hcs
      have hF_inv_conv : ∀ z : E4, 𝓕⁻ hConv z = φC z := by
        intro z
        rw [Real.fourierInv_eq']
        have hpull : (∫ ξ : E4, Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) • hConv ξ) =
            ((c⁻¹ : ℝ) : ℂ) * ∫ ξ : E4, ∫ y : E4,
              Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b y * b (ξ - y)) := by
          dsimp [hConv]
          have h1 : (fun ξ : E4 =>
              Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                (((c⁻¹ : ℝ) : ℂ) * ∫ y : E4, b y * b (ξ - y))) =
              fun ξ : E4 => ((c⁻¹ : ℝ) : ℂ) *
                ∫ y : E4, Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b y * b (ξ - y)) := by
            ext ξ
            rw [← mul_assoc, mul_comm (Complex.exp _) ((c⁻¹ : ℝ) : ℂ), mul_assoc,
              ← integral_const_mul]
          rw [h1, integral_const_mul]
        rw [hpull]
        have hint_prod : Integrable (fun p : E4 × E4 =>
            Complex.exp (((2 * Real.pi * ⟪p.1, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b p.2 * b (p.1 - p.2)))
            (volume.prod volume) := by
          have hcont_p : Continuous (fun p : E4 × E4 =>
              Complex.exp (((2 * Real.pi * ⟪p.1, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b p.2 * b (p.1 - p.2))) :=
            (Continuous.cexp (by fun_prop)).mul ((b.continuous.comp continuous_snd).mul
              (b.continuous.comp (continuous_fst.sub continuous_snd)))
          have hcs_p : HasCompactSupport (fun p : E4 × E4 =>
              Complex.exp (((2 * Real.pi * ⟪p.1, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b p.2 * b (p.1 - p.2))) := by
            rw [HasCompactSupport]
            refine IsCompact.of_isClosed_subset
              ((isCompact_closedBall (0 : E4) ε).prod (isCompact_closedBall (0 : E4) (ε / 2)))
              (isClosed_tsupport _) ?_
            refine closure_minimal (fun p hp => ?_)
              (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
            simp only [Function.mem_support, ne_eq] at hp
            have hp2 : ‖p.2‖ < ε / 2 := by
              by_contra hge; push Not at hge
              exact hp (by rw [hb_supp p.2 hge, zero_mul, mul_zero])
            have hp12 : ‖p.1 - p.2‖ < ε / 2 := by
              by_contra hge; push Not at hge
              exact hp (by rw [hb_supp (p.1 - p.2) hge, mul_zero, mul_zero])
            have hp1 : ‖p.1‖ ≤ ε := by
              have htri : ‖p.1‖ ≤ ‖p.1 - p.2‖ + ‖p.2‖ := by simpa using norm_add_le (p.1 - p.2) p.2
              linarith
            exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp1,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hp2.le⟩
          exact hcont_p.integrable_of_hasCompactSupport hcs_p
        rw [integral_integral_swap hint_prod]
        have hinner : ∀ y : E4,
            (∫ ξ : E4, Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b y * b (ξ - y))) =
            (Complex.exp (((2 * Real.pi * ⟪y, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * b y) * η z := by
          intro y
          have hsub := integral_sub_right_eq_self (μ := (volume : Measure E4))
            (fun ξ : E4 => Complex.exp (((2 * Real.pi * ⟪ξ + y, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b y * b ξ)) y
          have heq1 : (fun ξ : E4 =>
              Complex.exp (((2 * Real.pi * ⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b y * b (ξ - y))) =
              fun ξ : E4 =>
                Complex.exp (((2 * Real.pi * ⟪(ξ - y) + y, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b y * b (ξ - y)) := by
            ext ξ; simp
          rw [heq1, hsub]
          have hsep : (fun u : E4 =>
              Complex.exp (((2 * Real.pi * ⟪u + y, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (b y * b u)) =
              fun u : E4 => (Complex.exp (((2 * Real.pi * ⟪y, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * b y) *
                (Complex.exp (((2 * Real.pi * ⟪u, z⟫_ℝ : ℝ) : ℂ) * Complex.I) • b u) := by
            ext u
            rw [smul_eq_mul, inner_add_left]
            have hexp : Complex.exp (((2 * Real.pi * (⟪u, z⟫_ℝ + ⟪y, z⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
                Complex.exp (((2 * Real.pi * ⟪y, z⟫_ℝ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((2 * Real.pi * ⟪u, z⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [hexp]; ring
          rw [hsep, integral_const_mul]
          congr 1
          dsimp [η]
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
          simp_rw [smul_eq_mul]
        simp_rw [hinner, integral_mul_const]
        have hη_int : (∫ y : E4, Complex.exp (((2 * Real.pi * ⟪y, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * b y) = η z := by
          dsimp [η]
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
          simp_rw [smul_eq_mul]
        rw [hη_int]
        simp only [φC, smul_apply, smul_eq_mul,
          SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth]
      have hF_conv : ∀ z : E4, 𝓕 hConv z = φC (-z) := by
        intro z
        rw [← hF_inv_conv (-z), Real.fourier_eq', Real.fourierInv_eq']
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [inner_neg_right]; congr 3; push_cast; ring
      have hF_φC_eq : ∀ ξ : E4, (𝓕 φC) ξ = hConv ξ := by
        intro ξ
        have hF_int : Integrable (𝓕 hConv) := by
          have heq : 𝓕 hConv = fun z => φC (-z) := funext hF_conv
          rw [heq]
          exact φC.integrable.comp_neg
        have h1 : 𝓕 (𝓕⁻ hConv) ξ = hConv ξ :=
          congrFun (hhConv_cont.fourier_fourierInv_eq hhConv_int hF_int) ξ
        rw [← h1, SchwartzMap.fourier_coe]
        rw [show (φC : E4 → ℂ) = 𝓕⁻ hConv from (funext hF_inv_conv).symm]
      have hF_φC_norm_le : ∀ ξ : E4, ‖(𝓕 φC) ξ‖ ≤ 1 := by
        intro ξ
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']
        calc ‖∫ z : E4, Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φC z‖
            ≤ ∫ z : E4, ‖Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φC z‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ z : E4, φ z := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
              dsimp only
              rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, hφC_apply,
                Complex.norm_real, Real.norm_of_nonneg (hφ_nn z)]
          _ = 1 := hφ_int_eq_one
      -- Key pointwise spectral inequality: `lam * ‖(𝓕 φC) ξ‖² ≤ R̂_T(ξ)` for ALL `ξ : E4`
      have hspec : ∀ ξ : E4,
          lam * ‖(𝓕 φC) ξ‖ ^ 2 ≤ Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2) := by
        intro ξ
        by_cases hlt : ‖ξ‖ < ε
        · have hRge : lam ≤ Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2) :=
            (hε_sub (by simpa [Metric.mem_ball, dist_zero_right] using hlt)).le
          have hnorm1 : ‖(𝓕 φC) ξ‖ ^ 2 ≤ 1 := by
            have := hF_φC_norm_le ξ; nlinarith [norm_nonneg ((𝓕 φC) ξ)]
          nlinarith
        · push Not at hlt
          rw [hF_φC_eq ξ, hhConv_supp ξ hlt, norm_zero, zero_pow (by norm_num), mul_zero]
          exact hRhat_nn ξ
      -- For every `j`, prove the Plancherel + Cauchy-Schwarz lower bound
      let α : ℕ → ℝ := fun j => ∫ u in Metric.ball (0 : E4) (Real.sqrt (r j)), φ u
      have hstep_j : ∀ j,
          lam * (((P j).card : ℝ) / (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal) *
            (α j) ^ 2 ≤
          (1 / ((P j).card : ℝ)) * ∑ x ∈ P j, ∑ y ∈ P j, residualKernel T (x - y) := by
        intro j
        let FP : 𝓢(E4, ℂ) := ∑ x ∈ P j, SchwartzMap.compSubConstCLM ℂ x φC
        have hFP_apply : ∀ z : E4, FP z = ((∑ x ∈ P j, φ (z - x) : ℝ) : ℂ) := by
          intro z
          dsimp [FP]
          rw [sum_apply]
          push_cast
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [SchwartzMap.compSubConstCLM_apply, hφC_apply]
        have hF_FP : ∀ ξ : E4, (𝓕 FP) ξ =
            (∑ x ∈ P j, Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) * (𝓕 φC) ξ := by
          intro ξ
          dsimp [FP]
          have hsum_F : 𝓕 (∑ x ∈ P j, SchwartzMap.compSubConstCLM ℂ x φC) =
              ∑ x ∈ P j, 𝓕 (SchwartzMap.compSubConstCLM ℂ x φC) := by
            have := map_sum (SchwartzMap.fourierTransformCLM ℂ)
              (fun x => SchwartzMap.compSubConstCLM ℂ x φC) (P j)
            exact this
          rw [hsum_F, sum_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
          have hshift := integral_sub_right_eq_self (μ := (volume : Measure E4))
            (fun u : E4 => Complex.exp (((-2 * Real.pi * ⟪u + x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φC u) x
          have hlhs : (fun z : E4 =>
              Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
                (SchwartzMap.compSubConstCLM ℂ x φC) z) =
              fun z : E4 =>
                Complex.exp (((-2 * Real.pi * ⟪(z - x) + x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φC (z - x) := by
            ext z; simp [SchwartzMap.compSubConstCLM_apply]
          rw [hlhs, hshift]
          have hsep : (fun u : E4 =>
              Complex.exp (((-2 * Real.pi * ⟪u + x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φC u) =
              fun u : E4 => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) *
                (Complex.exp (((-2 * Real.pi * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φC u) := by
            ext u
            rw [smul_eq_mul, smul_eq_mul, inner_add_left, ← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [hsep, integral_const_mul]
        -- Plancherel: `lam * ∫ z, (∑ x ∈ P j, φ (z - x))² ≤ ∑_{x,y ∈ P j} R_T(x - y)`
        have hplanch : lam * (∫ z : E4, (∑ x ∈ P j, φ (z - x)) ^ 2) ≤
            ∑ x ∈ P j, ∑ y ∈ P j, residualKernel T (x - y) := by
          rw [residual_double_sum_eq_integral T hTpos (P j)]
          have hlhs_eq : ∫ z : E4, (∑ x ∈ P j, φ (z - x)) ^ 2 = ∫ z : E4, ‖FP z‖ ^ 2 := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [hFP_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [hlhs_eq, ← SchwartzMap.integral_norm_sq_fourier FP, ← integral_const_mul]
          have hint_L : Integrable (fun ξ : E4 => lam * ‖(𝓕 FP) ξ‖ ^ 2) := by
            refine (((𝓕 FP).integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 (𝓕 FP))).const_mul lam).mono'
              (continuous_const.mul ((𝓕 FP).continuous.norm.pow 2)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ξ => ?_)
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 := SchwartzMap.norm_le_seminorm ℝ (𝓕 FP) ξ
            have h2 : ‖(𝓕 FP) ξ‖ ^ 2 ≤ SchwartzMap.seminorm ℝ 0 0 (𝓕 FP) * ‖(𝓕 FP) ξ‖ := by
              rw [sq]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left h2 hlam_pos.le
          have hint_R : Integrable (fun ξ : E4 =>
              (Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)) *
                ‖∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2) := by
            have hcont_sum : Continuous (fun ξ : E4 =>
                ∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) := by
              fun_prop
            refine (((𝓕 (residualSchwartz T hTpos)).integrable.norm).const_mul
              (((P j).card : ℝ) ^ 2)).mono'
              ((hRhat_cont.mul (hcont_sum.norm.pow 2))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ξ => ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (hRhat_nn ξ) (sq_nonneg _)),
              fourier_residualSchwartz, Complex.norm_real, Real.norm_of_nonneg (hRhat_nn ξ)]
            have hsum_le : ‖∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ≤
                ((P j).card : ℝ) := by
              calc ‖∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖
                  ≤ ∑ x ∈ P j, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ :=
                    norm_sum_le _ _
                _ = ∑ _x ∈ P j, (1 : ℝ) := Finset.sum_congr rfl fun x _ => by
                    have : 2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫_ℝ : ℂ) =
                        ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
                    rw [this, Complex.norm_exp_ofReal_mul_I]
                _ = ((P j).card : ℝ) := by simp
            have hsq_le : ‖∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 ≤
                ((P j).card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right hsq_le (hRhat_nn ξ)
          refine integral_mono hint_L hint_R fun ξ => ?_
          rw [hF_FP ξ, norm_mul, mul_pow]
          have hconj_eq : ‖∑ x ∈ P j, Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ =
              ‖∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ := by
            rw [← Complex.norm_conj, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Complex.exp_conj]
            congr 1; simp [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          rw [hconj_eq]
          calc lam * (‖∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 *
                ‖(𝓕 φC) ξ‖ ^ 2)
              = (lam * ‖(𝓕 φC) ξ‖ ^ 2) *
                  ‖∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 := by ring
            _ ≤ (Real.exp (T * (1 - ‖ξ‖ ^ 2)) / T - hAux T (‖ξ‖ ^ 2)) *
                  ‖∑ x ∈ P j, Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (hspec ξ) (sq_nonneg _)
        -- Cauchy-Schwarz on `B_j = Metric.ball 0 (r j + √(r j))`
        let Bj : Set E4 := Metric.ball (0 : E4) (r j + Real.sqrt (r j))
        have hBj_vol_pos : 0 < (volume Bj).toReal := by
          have hrj : 0 < r j := hr_pos j
          dsimp [Bj]
          rw [volume_ball_e4_kernel _ (by positivity)]
          exact mul_pos (pow_pos (by positivity) 4) volume_ball1_e4_kernel_pos
        have hF_int : Integrable (fun z : E4 => ∑ x ∈ P j, φ (z - x)) :=
          integrable_finsetSum_q (P j) fun x _ => hφ_int.comp_sub_right x
        have hF2_int : Integrable (fun z : E4 => (∑ x ∈ P j, φ (z - x)) ^ 2) := by
          have h1 : Integrable (fun z : E4 => ‖FP z‖ ^ 2) := by
            refine (FP.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 FP)).mono'
              (FP.continuous.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _), sq]
            exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ FP z) (norm_nonneg _)
          exact h1.congr (Filter.Eventually.of_forall fun z => by
            dsimp only
            rw [hFP_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs])
        have hCS := sq_setIntegral_le_volume_mul_setIntegral_sq (B := Bj)
          (MeasureTheory.measure_ball_lt_top.ne) hF_int.integrableOn hF2_int.integrableOn
        have hset_le : ∫ z in Bj, (∑ x ∈ P j, φ (z - x)) ^ 2 ≤
            ∫ z : E4, (∑ x ∈ P j, φ (z - x)) ^ 2 :=
          setIntegral_le_integral hF2_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        -- Lower bound `∫ z in Bj, ∑ x ∈ P j, φ (z - x) ≥ |P j| * α j`
        have hint_Bj_ge : ((P j).card : ℝ) * α j ≤ ∫ z in Bj, ∑ x ∈ P j, φ (z - x) := by
          rw [integral_finsetSum (P j) fun x _ => (hφ_int.comp_sub_right x).integrableOn]
          have hterm_ge : ∀ x ∈ P j, α j ≤ ∫ z in Bj, φ (z - x) := by
            intro x hx
            have hx_norm : ‖x‖ < r j := by
              have := hP_sub j hx; simpa [Metric.mem_ball, dist_zero_right] using this
            have hsub_ball : Metric.ball x (Real.sqrt (r j)) ⊆ Bj := by
              intro z hz
              simp only [Bj, Metric.mem_ball, dist_zero_right] at hz ⊢
              have hzx : ‖z - x‖ < Real.sqrt (r j) := by simpa [dist_eq_norm] using hz
              have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa using norm_add_le (z - x) x
              linarith
            have h1 : α j = ∫ z in Metric.ball x (Real.sqrt (r j)), φ (z - x) := by
              dsimp [α]
              have hpre : (fun z : E4 => z - x) ⁻¹' Metric.ball (0 : E4) (Real.sqrt (r j)) =
                  Metric.ball x (Real.sqrt (r j)) := by
                ext z; simp [Metric.mem_ball, dist_eq_norm]
              have hmp : MeasurePreserving (fun z : E4 => z - x) volume volume :=
                measurePreserving_sub_right volume x
              rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_subRight x) φ
                (Metric.ball (0 : E4) (Real.sqrt (r j))), hpre]
            rw [h1]
            exact setIntegral_mono_set (hφ_int.comp_sub_right x).integrableOn
              (Filter.Eventually.of_forall fun _ => hφ_nn _)
              (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub_ball, measure_empty]))
          calc ((P j).card : ℝ) * α j
              = ∑ _x ∈ P j, α j := by simp
            _ ≤ ∑ x ∈ P j, ∫ z in Bj, φ (z - x) := Finset.sum_le_sum hterm_ge
        have hα_nn : 0 ≤ α j :=
          setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => hφ_nn _)
        have hcard_pos : (0 : ℝ) < ((P j).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hP_ne j))
        have hsq_ge : (((P j).card : ℝ) * α j) ^ 2 ≤ (volume Bj).toReal * ∫ z : E4, (∑ x ∈ P j, φ (z - x)) ^ 2 := by
          calc (((P j).card : ℝ) * α j) ^ 2
              ≤ (∫ z in Bj, ∑ x ∈ P j, φ (z - x)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hint_Bj_ge 2
            _ ≤ (volume Bj).toReal * ∫ z in Bj, (∑ x ∈ P j, φ (z - x)) ^ 2 := hCS
            _ ≤ (volume Bj).toReal * ∫ z : E4, (∑ x ∈ P j, φ (z - x)) ^ 2 :=
                mul_le_mul_of_nonneg_left hset_le ENNReal.toReal_nonneg
        have hdiv : ((P j).card : ℝ) * (((P j).card : ℝ) / (volume Bj).toReal) * (α j) ^ 2 ≤
            ∫ z : E4, (∑ x ∈ P j, φ (z - x)) ^ 2 := by
          have : ((P j).card : ℝ) * (((P j).card : ℝ) / (volume Bj).toReal) * (α j) ^ 2 =
              (((P j).card : ℝ) * α j) ^ 2 / (volume Bj).toReal := by ring
          rw [this, div_le_iff₀ hBj_vol_pos]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiv hlam_pos.le
        have hcomb : lam * (((P j).card : ℝ) * (((P j).card : ℝ) / (volume Bj).toReal) * (α j) ^ 2) ≤
            ∑ x ∈ P j, ∑ y ∈ P j, residualKernel T (x - y) := le_trans hmul hplanch
        have hrew : (1 / ((P j).card : ℝ)) *
            (lam * (((P j).card : ℝ) * (((P j).card : ℝ) / (volume Bj).toReal) * (α j) ^ 2)) =
            lam * (((P j).card : ℝ) / (volume Bj).toReal) * (α j) ^ 2 := by
          field_simp
        rw [← hrew]
        exact mul_le_mul_of_nonneg_left hcomb (by positivity)
      -- Pass to `liminf` as `j → ∞`: `α j → 1` and `vol(B(r_j)) / vol(B(r_j + √r_j)) → 1`
      have hα_tendsto : Tendsto α atTop (nhds 1) := by
        rw [← hφ_int_eq_one]
        have hsqrt_top : Tendsto (fun j => Real.sqrt (r j)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp hr_top
        have hdom := tendsto_integral_filter_of_dominated_convergence (F := fun j u =>
            Set.indicator (Metric.ball (0 : E4) (Real.sqrt (r j))) φ u)
            (f := φ) (bound := φ) (l := atTop) (μ := volume)
          (Filter.Eventually.of_forall fun j =>
            hφ_int.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet)
          (Filter.Eventually.of_forall fun j => Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hφ_nn _) u)]
            exact Set.indicator_le_self' (fun _ _ => hφ_nn _) u)
          hφ_int
          (Filter.Eventually.of_forall fun u => by
            have hev : ∀ᶠ j in atTop, ‖u‖ < Real.sqrt (r j) :=
              hsqrt_top.eventually (Filter.eventually_gt_atTop ‖u‖)
            refine tendsto_const_nhds.congr' (hev.mono fun j hj => ?_)
            symm
            exact Set.indicator_of_mem (by simpa [Metric.mem_ball, dist_zero_right] using hj) φ)
        refine hdom.congr fun j => ?_
        exact (integral_indicator Metric.isOpen_ball.measurableSet)
      have hratio_tendsto : Tendsto (fun j =>
          (volume (Metric.ball (0 : E4) (r j))).toReal /
            (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal) atTop (nhds 1) := by
        have heq : (fun j => (volume (Metric.ball (0 : E4) (r j))).toReal /
            (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal) =
            fun j => (1 / (1 + 1 / Real.sqrt (r j))) ^ 4 := by
          ext j
          have hrj : 0 < r j := hr_pos j
          have hsj : 0 < Real.sqrt (r j) := Real.sqrt_pos.mpr hrj
          rw [volume_ball_e4_kernel (r j) hrj.le, volume_ball_e4_kernel (r j + Real.sqrt (r j)) (by positivity)]
          have hvol1 : (volume (Metric.ball (0 : E4) 1)).toReal ≠ 0 := volume_ball1_e4_kernel_pos.ne'
          have hsq : Real.sqrt (r j) ^ 2 = r j := Real.sq_sqrt hrj.le
          have h1 : r j * (Real.sqrt (r j) + 1) = Real.sqrt (r j) * (r j + Real.sqrt (r j)) := by
            nlinarith [hsq]
          field_simp
          rw [← mul_pow, ← mul_pow, h1]
        rw [heq]
        have hsqrt_top : Tendsto (fun j => Real.sqrt (r j)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp hr_top
        have hinv0 : Tendsto (fun j => 1 / Real.sqrt (r j)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hsqrt_top
        have hden : Tendsto (fun j => 1 + 1 / Real.sqrt (r j)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add hinv0
        rw [add_zero] at hden
        have hdiv : Tendsto (fun j => 1 / (1 + 1 / Real.sqrt (r j))) atTop (nhds (1 / 1)) :=
          tendsto_const_nhds.div hden one_ne_zero
        rw [div_one] at hdiv
        simpa using hdiv.pow 4
      -- Combine `liminf` of `dens_j * factor_j` where `factor_j → lam`
      rw [Filter.le_liminf_iff]
      intro b hb
      -- Since `b < (1/2) * lam`, pick `δ > 0` so `(1/2 - δ) * (lam - δ) > b`
      by_cases hb_bot : b = ⊥
      · subst hb_bot
        exact Filter.Eventually.of_forall fun j => EReal.bot_lt_coe _
      · have hb_top : b ≠ ⊤ := ne_top_of_lt hb
        have hb_real : b.toReal < (1 / 2 : ℝ) * lam := by
          have := EReal.coe_toReal hb_top hb_bot
          rw [← this] at hb
          exact EReal.coe_lt_coe_iff.mp hb
        let c0 : ℝ := max 0 b.toReal
        have hc0_lt : c0 < (1 / 2 : ℝ) * lam := max_lt (by positivity) hb_real
        have hθ_lt : Real.sqrt (c0 / ((1 / 2 : ℝ) * lam)) < 1 := by
          rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by positivity)]
          exact hc0_lt
        let θ : ℝ := (1 + Real.sqrt (c0 / ((1 / 2 : ℝ) * lam))) / 2
        have hθ_pos : 0 < θ := by
          have : 0 ≤ Real.sqrt (c0 / ((1 / 2 : ℝ) * lam)) := Real.sqrt_nonneg _
          dsimp [θ]; linarith
        have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
        have hθ2_gt : c0 < θ ^ 2 * ((1 / 2 : ℝ) * lam) := by
          have h1 : Real.sqrt (c0 / ((1 / 2 : ℝ) * lam)) < θ := by dsimp [θ]; linarith
          have h2 : c0 / ((1 / 2 : ℝ) * lam) < θ ^ 2 := by
            have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt (div_nonneg (le_max_left _ _) (by positivity))] at this
          exact (div_lt_iff₀ (by positivity)).mp h2
        have hfactor_tendsto : Tendsto (fun j =>
            lam * ((volume (Metric.ball (0 : E4) (r j))).toReal /
              (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal) * (α j) ^ 2)
            atTop (nhds lam) := by
          have h1 := (hratio_tendsto.const_mul lam).mul (hα_tendsto.pow 2)
          simpa using h1
        have hev_fac : ∀ᶠ j in atTop, θ * lam <
            lam * ((volume (Metric.ball (0 : E4) (r j))).toReal /
              (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal) * (α j) ^ 2 :=
          hfactor_tendsto.eventually (Ioi_mem_nhds (by nlinarith))
        have hev_dens : ∀ᶠ j in atTop,
            ((θ * (1 / 2 : ℝ) : ℝ) : EReal) <
              ((((P j).card : ℝ) / (volume (Metric.ball (0 : E4) (r j))).toReal : ℝ) : EReal) :=
          Filter.eventually_lt_of_lt_liminf
            (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hdens)
        refine (hev_fac.and hev_dens).mono fun j ⟨hfac, hd⟩ => ?_
        have hd' : θ * (1 / 2 : ℝ) < ((P j).card : ℝ) / (volume (Metric.ball (0 : E4) (r j))).toReal :=
          EReal.coe_lt_coe_iff.mp hd
        have hvol_r_pos : 0 < (volume (Metric.ball (0 : E4) (r j))).toReal := by
          rw [volume_ball_e4_kernel (r j) (hr_pos j).le]
          exact mul_pos (pow_pos (hr_pos j) 4) volume_ball1_e4_kernel_pos
        have hvol_B_pos : 0 < (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal := by
          have hrj : 0 < r j := hr_pos j
          rw [volume_ball_e4_kernel _ (by positivity)]
          exact mul_pos (pow_pos (by positivity) 4) volume_ball1_e4_kernel_pos
        have hprod_eq : (((P j).card : ℝ) / (volume (Metric.ball (0 : E4) (r j))).toReal) *
            (lam * ((volume (Metric.ball (0 : E4) (r j))).toReal /
              (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal) * (α j) ^ 2) =
            lam * (((P j).card : ℝ) / (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal) *
              (α j) ^ 2 := by field_simp
        have hlt_real : b.toReal < (1 / ((P j).card : ℝ)) *
            ∑ x ∈ P j, ∑ y ∈ P j, residualKernel T (x - y) := by
          have hb_le_c0 : b.toReal ≤ c0 := le_max_right _ _
          have hmul_gt : θ ^ 2 * ((1 / 2 : ℝ) * lam) <
              (((P j).card : ℝ) / (volume (Metric.ball (0 : E4) (r j))).toReal) *
              (lam * ((volume (Metric.ball (0 : E4) (r j))).toReal /
                (volume (Metric.ball (0 : E4) (r j + Real.sqrt (r j)))).toReal) * (α j) ^ 2) := by
            have : θ ^ 2 * ((1 / 2 : ℝ) * lam) = (θ * (1 / 2 : ℝ)) * (θ * lam) := by ring
            rw [this]
            exact mul_lt_mul'' hd' hfac (by positivity) (by positivity)
          rw [hprod_eq] at hmul_gt
          exact lt_of_le_of_lt hb_le_c0 (lt_of_lt_of_le (lt_trans hθ2_gt hmul_gt) (hstep_j j))
        have hb_eq : (b.toReal : EReal) = b := EReal.coe_toReal hb_top hb_bot
        rw [← hb_eq]
        exact EReal.coe_lt_coe_iff.mpr hlt_real
    -- Take supremum over `lam < R0`
    rw [Filter.le_liminf_iff]
    intro b hb
    by_cases hb_bot : b = ⊥
    · subst hb_bot; exact Filter.Eventually.of_forall fun _ => EReal.bot_lt_coe _
    · have hb_top : b ≠ ⊤ := ne_top_of_lt hb
      have hb_real : b.toReal < (1 / 2 : ℝ) * R0 := by
        rw [← EReal.coe_toReal hb_top hb_bot] at hb
        exact EReal.coe_lt_coe_iff.mp hb
      let lam : ℝ := (max 0 (2 * b.toReal) + R0) / 2
      have hlam_pos : 0 < lam := by
        have : 0 ≤ max 0 (2 * b.toReal) := le_max_left _ _
        dsimp [lam]; linarith
      have hlam_lt : lam < R0 := by
        have : max 0 (2 * b.toReal) < R0 := max_lt hR0_pos (by linarith)
        dsimp [lam]; linarith
      have hb_lt_lam : b < (((1 / 2 : ℝ) * lam : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hb_top hb_bot, EReal.coe_lt_coe_iff]
        have : 2 * b.toReal ≤ max 0 (2 * b.toReal) := le_max_right _ _
        dsimp [lam]; linarith
      exact Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le hb_lt_lam (hfor_lam lam hlam_pos hlam_lt))

end Q4Residual

end D4GaussianOptimality
