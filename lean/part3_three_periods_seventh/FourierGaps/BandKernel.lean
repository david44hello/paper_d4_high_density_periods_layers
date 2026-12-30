-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band
public import FourierGaps.LineDecay
import all FourierGaps.LineIBP

@[expose] public section
noncomputable section
namespace FourierGaps.Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical ContDiff

set_option autoImplicit false

private theorem band_deriv_zero {r : ℝ} (f : ℝ → ℂ)
    (hf : ∀ s : ℝ, s ∉ Set.Icc (-r) r → f s = 0) :
    ∀ s : ℝ, s ∉ Set.Icc (-r) r → deriv f s = 0 := by
  intro s hs
  have hu : (Set.Icc (-r) r)ᶜ ∈ 𝓝 s :=
    isClosed_Icc.isOpen_compl.mem_nhds hs
  have he : f =ᶠ[𝓝 s] fun _ : ℝ => (0 : ℂ) := by
    filter_upwards [hu] with t ht
    exact hf t ht
  exact he.deriv_eq.trans (deriv_const s (0 : ℂ))

private theorem band_freq_continuous (z : ℂ) :
    Continuous (fun s : ℝ => freq s z) :=
  continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_freq_ibp s z).continuousAt

private theorem band_mul_freq_le {r : ℝ} (f : ℝ → ℂ)
    (hf : ∀ s : ℝ, s ∉ Set.Icc (-r) r → f s = 0)
    (s : ℝ) (z : ℂ) :
    ‖f s * freq s z‖ ≤ ‖f s‖ * Real.exp (2 * Real.pi * r * |z.im|) := by
  by_cases hs : s ∈ Set.Icc (-r) r
  · have hsr : |s| ≤ r := abs_le.mpr hs
    rw [norm_mul, norm_freq]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (f s))
    apply Real.exp_le_exp.mpr
    calc
      -2 * Real.pi * s * z.im ≤ |-2 * Real.pi * s * z.im| :=
        le_abs_self _
      _ = 2 * Real.pi * |s| * |z.im| := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * Real.pi * r * |z.im| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsr (by positivity))
          (abs_nonneg z.im)
  · simp [hf s hs]

private theorem band_interval_bound {r : ℝ} (f : ℝ → ℂ)
    (hc : Continuous f)
    (hf : ∀ s : ℝ, s ∉ Set.Icc (-r) r → f s = 0)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖∫ s in a..b, f s * freq s z‖ ≤
        C * Real.exp (2 * Real.pi * r * |z.im|) := by
  let M : ℝ := ∫ s in a..b, ‖f s‖
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro z
  let E : ℝ := Real.exp (2 * Real.pi * r * |z.im|)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hg : Continuous (fun s : ℝ => ‖f s‖ * E) :=
    hc.norm.mul continuous_const
  have hi :
      ‖∫ s in a..b, f s * freq s z‖ ≤
        ∫ s in a..b, ‖f s‖ * E := by
    refine intervalIntegral.norm_integral_le_of_norm_le
      (μ := volume) (f := fun s : ℝ => f s * freq s z)
      (g := fun s : ℝ => ‖f s‖ * E) hab ?_
      (hg.intervalIntegrable (μ := volume) a b)
    exact Eventually.of_forall fun s _ => band_mul_freq_le f hf s z
  rw [intervalIntegral.integral_mul_const] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)) hE)

private theorem band_interval_entire {r : ℝ} (hr : 0 < r)
    (f : ℝ → ℂ) (hc : Continuous f)
    (hf : ∀ s : ℝ, s ∉ Set.Icc (-r) r → f s = 0)
    {a b : ℝ} (hab : a ≤ b) :
    Differentiable ℂ (fun z : ℂ => ∫ s in a..b, f s * freq s z) := by
  intro z
  let A : ℝ → ℂ := fun s => 2 * Real.pi * Complex.I * (s : ℂ)
  let F : ℂ → ℝ → ℂ := fun w s => f s * freq s w
  let D : ℂ → ℝ → ℂ := fun w s => F w s * A s
  have hA : Continuous A := by
    unfold A
    fun_prop
  have hF (w : ℂ) : Continuous (F w) :=
    hc.mul (band_freq_continuous w)
  have hD (w : ℂ) : Continuous (D w) :=
    (hF w).mul hA
  have hd (s : ℝ) (w : ℂ) :
      HasDerivAt (fun u : ℂ => F u s) (D w s) w := by
    have ha : HasDerivAt (fun u : ℂ => A s * u) (A s) w :=
      hasDerivAt_const_mul (A s)
    change HasDerivAt (fun u : ℂ => f s * freq s u)
      (f s * freq s w * A s) w
    rw [mul_assoc]
    exact ha.cexp.const_mul (f s)
  let U : Set ℂ := {w | |w.im| < |z.im| + 1}
  have hU : U ∈ 𝓝 z := by
    have ho : IsOpen U :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact ho.mem_nhds
      (show z ∈ U from lt_add_of_pos_right |z.im| zero_lt_one)
  let E : ℝ := Real.exp (2 * Real.pi * r * (|z.im| + 1))
  let B : ℝ → ℝ := fun s => ‖f s‖ * E * ‖A s‖
  have hB : Continuous B :=
    (hc.norm.mul continuous_const).mul hA.norm
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hb : ∀ᵐ s ∂μ, ∀ w ∈ U, ‖D w s‖ ≤ B s := by
    refine Eventually.of_forall fun s w hw => ?_
    change |w.im| < |z.im| + 1 at hw
    change ‖f s * freq s w * A s‖ ≤ ‖f s‖ * E * ‖A s‖
    rw [norm_mul (f s * freq s w) (A s)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (A s))
    refine (band_mul_freq_le f hf s w).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (f s))
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hw.le (by positivity : 0 ≤ 2 * Real.pi * r))
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (x₀ := z) (s := U)
    (bound := B) hU
    (Eventually.of_forall fun w => (hF w).aestronglyMeasurable)
    ((hF z).intervalIntegrable (μ := volume) a b).1
    (hD z).aestronglyMeasurable
    hb
    (hB.intervalIntegrable (μ := volume) a b).1
    (Eventually.of_forall fun s w _ => hd s w)
  change DifferentiableAt ℂ (fun w : ℂ => ∫ s in a..b, F w s) z
  simp only [intervalIntegral.integral_of_le hab]
  exact hint.2.differentiableAt

private theorem band_interval_ibp (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) {a b : ℝ}
    (ha : f a = 0) (hb : f b = 0) (z : ℂ) :
    (∫ s in a..b, deriv f s * freq s z) =
      -((∫ s in a..b, f s * freq s z) *
        (2 * Real.pi * Complex.I * z)) := by
  obtain ⟨hdf, hsf⟩ := contDiff_infty_iff_deriv.mp hf
  have hv' : Continuous (fun s : ℝ =>
      freq s z * (2 * Real.pi * Complex.I * z)) :=
    (band_freq_continuous z).mul continuous_const
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b)
    (u := f) (v := fun s : ℝ => freq s z)
    (u' := deriv f)
    (v' := fun s : ℝ => freq s z * (2 * Real.pi * Complex.I * z))
    (fun s _ => (hdf s).hasDerivAt)
    (fun s _ => hasDerivAt_freq_ibp s z)
    (hsf.continuous.intervalIntegrable a b)
    (hv'.intervalIntegrable a b)
  rw [← intervalIntegral.integral_mul_const
    (2 * Real.pi * Complex.I * z) (fun s : ℝ => f s * freq s z)]
  simp only [mul_assoc] at hp ⊢
  rw [hp, hb, ha]
  ring

theorem band_kernel {r : ℝ} (hr : 0 < r) (φ : 𝓢(ℝ,ℂ))
    (h : tsupport φ ⊆ Set.Icc (-r) r) :
    Differentiable ℂ (bandKernel φ) ∧ ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
      ‖bandKernel φ z‖ * (1 + ‖z‖^2) ≤ C * Real.exp (2 * Real.pi * r * |z.im|) := by
  let a : ℝ := -r - 1
  let b : ℝ := r + 1
  have ha : a < -r := sub_lt_self (-r) zero_lt_one
  have hb : r < b := lt_add_of_pos_right r zero_lt_one
  have hab : a ≤ b :=
    ha.le.trans ((neg_nonpos.mpr hr.le).trans (hr.le.trans hb.le))
  have hna : a ∉ Set.Icc (-r) r := fun hs => ha.not_ge hs.1
  have hnb : b ∉ Set.Icc (-r) r := fun hs => hb.not_ge hs.2
  have hzero (s : ℝ) (hs : s ∉ Set.Icc (-r) r) : φ s = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun ht => hs (h ht)
  have hzero' := band_deriv_zero (r := r) φ hzero
  have hzero'' := band_deriv_zero (r := r) (deriv φ) hzero'
  have hφ : ContDiff ℝ ∞ (φ : ℝ → ℂ) := φ.smooth ⊤
  have hφ' : ContDiff ℝ ∞ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp hφ).2
  have hφ'' : ContDiff ℝ ∞ (deriv (deriv φ)) :=
    (contDiff_infty_iff_deriv.mp hφ').2
  have heq : bandKernel φ =
      fun z : ℂ => ∫ s in a..b, φ s * freq s z := by
    funext z
    unfold bandKernel
    symm
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have hs' : s ∉ Set.Icc (-r) r :=
      fun ht => hs ⟨ha.trans_le ht.1, ht.2.trans hb.le⟩
    rw [hzero s hs', zero_mul]
  rw [heq]
  refine ⟨band_interval_entire hr φ hφ.continuous hzero hab, ?_⟩
  obtain ⟨B, hB, hBz⟩ :=
    band_interval_bound (r := r) φ hφ.continuous hzero hab
  obtain ⟨D, hD, hDz⟩ :=
    band_interval_bound (r := r) (deriv (deriv φ)) hφ''.continuous hzero'' hab
  let k : ℂ := 2 * Real.pi * Complex.I
  have hk0 : k ≠ 0 := by
    norm_num [k, mul_eq_zero, Real.pi_ne_zero, Complex.I_ne_zero]
  have hk : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk0) 2
  refine ⟨B + D / ‖k‖ ^ 2, add_pos hB (div_pos hD hk), ?_⟩
  intro z
  -- Keep the frequency factor on the integral so the identity also holds at zero.
  have htwice :
      (∫ s in a..b, deriv (deriv φ) s * freq s z) =
        (∫ s in a..b, φ s * freq s z) * (k * z) ^ 2 := by
    rw [band_interval_ibp (deriv φ) hφ' (hzero' a hna) (hzero' b hnb) z,
      band_interval_ibp φ hφ (hzero a hna) (hzero b hnb) z]
    dsimp only [k]
    ring
  rw [mul_add, mul_one, add_mul]
  refine add_le_add (hBz z) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  have he := hDz z
  rw [htwice, norm_mul, norm_pow, norm_mul k z] at he
  refine le_trans (le_of_eq ?_) he
  ring

end FourierGaps.Line
