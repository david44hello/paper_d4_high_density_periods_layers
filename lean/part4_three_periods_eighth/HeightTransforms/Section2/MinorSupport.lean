-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section2.MinorPoles
public import FourierGaps.TwinIdentity
public import FourierGaps.BandKernel
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Section 2: Contour-shift Fourier support bounds for weighted minors

1. General Paley–Wiener contour shift: an entire function `G` bounded on
   `|z.im| ≤ 1` with `UpBound (2 π α) G` has `∫ x, G x * (𝓕 φ) x = 0` for every
   compactly supported Schwartz test `φ` with `tsupport φ ⊆ (-∞, -α)`; and
   similarly `UpBound (2 π β) (LowerMirror G)` forces vanishing on `(β, ∞)`.
2. Upper and lower half-plane growth bounds for `minorA_support` and `minorIsubA_support`
   yielding equation `(1)` of Section 2:
   - `supp F[f det A_{E,F}] ⊆ [w_a(E, F) - q, q]`
   - `supp F[f det (I - A)_{E,F}] ⊆ [-q, q - w_a(E, F)]`
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section2

set_option autoImplicit false

open MeasureTheory FourierTransform FourierGaps FourierGaps.Line Filter
open scoped Topology SchwartzMap ComplexConjugate Classical Matrix ContDiff Real InnerProductSpace

variable {I : Type}

private lemma bandKernel_neg_eq_fourier (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bandKernel φ (-(x : ℂ)) = (𝓕 φ) x := by
  rw [bandKernel, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul, Real.inner_apply, freq]
  rw [mul_comm (φ s)]
  congr 2
  push_cast
  ring

private lemma bandKernel_neg_upper_bound (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
    {b : ℝ} (hb : ∀ s ∈ tsupport φ, s ≤ b) :
    Differentiable ℂ (fun z : ℂ => bandKernel φ (-z)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 ≤ z.im →
        ‖bandKernel φ (-z)‖ * (1 + ‖z‖ ^ 2) ≤ C * Real.exp (2 * Real.pi * b * z.im) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsubR : tsupport φ ⊆ Set.Icc (-R') R' := by
    intro s hs
    have h1 := Metric.mem_closedBall.mp (hR hs)
    rw [Real.dist_eq, sub_zero] at h1
    exact abs_le.mp (h1.trans (le_max_left R 1))
  have hdiff : Differentiable ℂ (fun z : ℂ => bandKernel φ (-z)) :=
    (band_kernel hR'_pos φ hsubR).1.comp differentiable_neg
  -- Bound `‖bandKernel φ (-z)‖ * (1 + ‖z‖^2)` on `z.im ≥ 0` using two IBPs on `[a, d]`.
  let a : ℝ := min (-R') b - 1
  let d : ℝ := b + 1
  have hab : a ≤ d := by
    dsimp only [a, d]
    linarith [min_le_right (-R') b]
  have hzero (f : ℝ → ℂ) (hf_sub : ∀ s, s ∉ Set.Icc (min (-R') b) b → f s = 0) :
      ∀ s, s ∉ Set.Icc (min (-R') b) b → deriv f s = 0 := by
    intro s hs
    have hu : (Set.Icc (min (-R') b) b)ᶜ ∈ 𝓝 s :=
      isClosed_Icc.isOpen_compl.mem_nhds hs
    have he : f =ᶠ[𝓝 s] fun _ : ℝ => (0 : ℂ) := by
      filter_upwards [hu] with t ht
      exact hf_sub t ht
    exact he.deriv_eq.trans (deriv_const s (0 : ℂ))
  have hφ_zero (s : ℝ) (hs : s ∉ Set.Icc (min (-R') b) b) : φ s = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    apply hs
    exact ⟨(min_le_left (-R') b).trans (hsubR ht).1, hb s ht⟩
  have hφ'_zero := hzero φ hφ_zero
  have hφ''_zero := hzero (deriv φ) hφ'_zero
  have hφ_sm : ContDiff ℝ ∞ (φ : ℝ → ℂ) := φ.smooth ⊤
  have hφ'_sm : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ_sm).2
  have hφ''_sm : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hφ'_sm).2
  have hfreq_deriv (s : ℝ) (z : ℂ) :
      HasDerivAt (fun t : ℝ => freq t (-z)) (freq s (-z) * (-(2 * Real.pi * Complex.I * z))) s := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (-z))
        (2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (-z)) s := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s :=
        Complex.ofRealCLM.hasDerivAt
      exact (h1.const_mul (2 * (Real.pi : ℂ) * Complex.I)).mul_const (-z)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (-z)))
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (-z)) *
          (2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (-z))) s :=
      hlin.cexp
    have hval : freq s (-z) * (-(2 * Real.pi * Complex.I * z)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (-z)) *
          (2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) * (-z)) := by
      unfold freq; ring
    rw [hval]
    exact hexp
  have hfreq_cont (z : ℂ) : Continuous (fun s : ℝ => freq s (-z)) :=
    continuous_iff_continuousAt.mpr fun s => (hfreq_deriv s z).continuousAt
  have hibp (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (ha0 : f a = 0) (hd0 : f d = 0) (z : ℂ) :
      (∫ s in a..d, deriv f s * freq s (-z)) =
        (∫ s in a..d, f s * freq s (-z)) * (2 * Real.pi * Complex.I * z) := by
    obtain ⟨hdf, hsf⟩ := contDiff_infty_iff_deriv.mp hf
    have hv' : Continuous (fun s : ℝ => freq s (-z) * (-(2 * Real.pi * Complex.I * z))) :=
      (hfreq_cont z).mul continuous_const
    have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := d) (u := f) (v := fun s => freq s (-z))
      (u' := deriv f) (v' := fun s => freq s (-z) * (-(2 * Real.pi * Complex.I * z)))
      (fun s _ => (hdf s).hasDerivAt)
      (fun s _ => hfreq_deriv s z)
      (hsf.continuous.intervalIntegrable a d)
      (hv'.intervalIntegrable a d)
    have hmul : (∫ s in a..d, f s * (freq s (-z) * -(2 * Real.pi * Complex.I * z))) =
        (∫ s in a..d, f s * freq s (-z)) * -(2 * Real.pi * Complex.I * z) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hmul, hd0, ha0] at hp
    linear_combination hp
  have hbound (f : ℝ → ℂ) (hfc : Continuous f)
      (hf0 : ∀ s, s ∉ Set.Icc (min (-R') b) b → f s = 0) :
      ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, 0 ≤ z.im →
        ‖∫ s in a..d, f s * freq s (-z)‖ ≤ M * Real.exp (2 * Real.pi * b * z.im) := by
    let M0 : ℝ := ∫ s in a..d, ‖f s‖
    refine ⟨|M0| + 1, by positivity, fun z hzim => ?_⟩
    let E : ℝ := Real.exp (2 * Real.pi * b * z.im)
    have hE : 0 ≤ E := (Real.exp_pos _).le
    have hi : ‖∫ s in a..d, f s * freq s (-z)‖ ≤ ∫ s in a..d, ‖f s‖ * E := by
      refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
        ((hfc.norm.mul continuous_const).intervalIntegrable a d)
      refine Eventually.of_forall fun s _ => ?_
      by_cases hs : s ∈ Set.Icc (min (-R') b) b
      · rw [norm_mul, norm_freq, Complex.neg_im]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have h1 : -2 * Real.pi * s * -z.im = 2 * Real.pi * s * z.im := by ring
        rw [h1]
        have h2 : 2 * Real.pi * s ≤ 2 * Real.pi * b :=
          mul_le_mul_of_nonneg_left hs.2 (by positivity)
        exact mul_le_mul_of_nonneg_right h2 hzim
      · simp [hf0 s hs]
    rw [intervalIntegral.integral_mul_const] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self M0).trans (le_add_of_nonneg_right zero_le_one)) hE)
  have hband_eq (z : ℂ) : bandKernel φ (-z) = ∫ s in a..d, φ s * freq s (-z) := by
    unfold bandKernel
    symm
    rw [intervalIntegral.integral_of_le hab]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have hnot : s ∉ Set.Icc (min (-R') b) b := fun ht =>
      hs ⟨by dsimp only [a]; linarith only [ht.1], by dsimp only [d]; linarith only [ht.2]⟩
    rw [hφ_zero s hnot, zero_mul]
  obtain ⟨B0, hB0, hB0z⟩ := hbound φ hφ_sm.continuous hφ_zero
  obtain ⟨B2, hB2, hB2z⟩ := hbound (deriv (deriv φ)) hφ''_sm.continuous hφ''_zero
  let k : ℂ := 2 * Real.pi * Complex.I
  have hk0 : k ≠ 0 := by
    norm_num [k, mul_eq_zero, Real.pi_ne_zero, Complex.I_ne_zero]
  have hkpos : 0 < ‖k‖ ^ 2 := pow_pos (norm_pos_iff.mpr hk0) 2
  refine ⟨hdiff, B0 + B2 / ‖k‖ ^ 2, add_pos hB0 (div_pos hB2 hkpos), fun z hzim => ?_⟩
  rw [hband_eq z, mul_add, mul_one, add_mul]
  refine add_le_add (hB0z z hzim) ?_
  have ha_not : a ∉ Set.Icc (min (-R') b) b := fun h => by dsimp only [a] at h; linarith only [h.1]
  have hd_not : d ∉ Set.Icc (min (-R') b) b := fun h => by dsimp only [d] at h; linarith only [h.2]
  have htwice : (∫ s in a..d, deriv (deriv φ) s * freq s (-z)) =
      (∫ s in a..d, φ s * freq s (-z)) * (k * z) ^ 2 := by
    rw [hibp (deriv φ) hφ'_sm (hφ'_zero a ha_not) (hφ'_zero d hd_not) z,
      hibp φ hφ_sm (hφ_zero a ha_not) (hφ_zero d hd_not) z]
    dsimp only [k]
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]
  have he := hB2z z hzim
  rw [htwice, norm_mul, norm_pow, norm_mul k z] at he
  refine le_trans (le_of_eq ?_) he
  ring

/-- Paley–Wiener upper contour shift: if `G` is entire, bounded on `|z.im| ≤ 1`,
and satisfies `UpBound (2 π α) G`, then `∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x = 0` for
every compactly supported `φ : 𝓢(ℝ, ℂ)` with `tsupport φ ⊆ Set.Iio (-α)`. -/
theorem entire_fourier_vanish_left {G : ℂ → ℂ} {α : ℝ}
    (hG : Differentiable ℂ G)
    (hstrip : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C)
    (hup : UpBound (2 * Real.pi * α) G)
    (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Set.Iio (-α)) :
    ∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x = 0 := by
  by_cases hemp : tsupport φ = ∅
  · have hφ0 : ∀ s, φ s = 0 := fun s => by
      by_contra hne
      have hs := subset_tsupport φ hne
      rw [hemp] at hs
      exact hs
    have hF0 : ∀ x, (𝓕 φ) x = 0 := fun x => by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simp [hφ0]
    simp [hF0]
  have hne : (tsupport φ).Nonempty := Set.ne_empty_iff_nonempty.mp hemp
  obtain ⟨b, hb_mem, hb_max⟩ := hc.isCompact.exists_isMaxOn hne continuousOn_id
  have hb_lt : b < -α := hsupp hb_mem
  set δ : ℝ := -α - b
  have hδ_pos : 0 < δ := sub_pos.mpr hb_lt
  obtain ⟨hK_diff, CK, hCK_pos, hK_bound⟩ := bandKernel_neg_upper_bound φ hc (fun s hs => hb_max hs)
  obtain ⟨C0, hC0⟩ := hstrip
  obtain ⟨B, hB_pos, hB⟩ := hup
  let F : ℂ → ℂ := fun z => G z * bandKernel φ (-z)
  have hF_diff : Differentiable ℂ F := hG.mul hK_diff
  -- Helper: horizontal shift invariance `∫ x, F x = ∫ x, F (x + Y * I)` for any `Y ≥ 1`.
  have hshift (Y : ℝ) (hY : 1 ≤ Y) :
      (∫ x : ℝ, F (x : ℂ)) = ∫ x : ℝ, F ((x : ℂ) + (Y : ℂ) * Complex.I) := by
    let MG : ℝ := max (max C0 1) (B * Real.exp (max (2 * Real.pi * α) 0 * Y))
    have hMG_pos : 0 < MG := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
    have hG_rect (z : ℂ) (hy0 : 0 ≤ z.im) (hyY : z.im ≤ Y) : ‖G z‖ ≤ MG := by
      rcases le_total z.im 1 with hy1 | hy1
      · have habs : |z.im| ≤ 1 := abs_le.mpr ⟨by linarith only [hy0], hy1⟩
        exact (hC0 z habs).trans ((le_max_left C0 1).trans (le_max_left _ _))
      · refine (hB z hy1).trans (le_trans ?_ (le_max_right _ _))
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB_pos.le
        calc 2 * Real.pi * α * z.im
            ≤ max (2 * Real.pi * α) 0 * z.im :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hy0
          _ ≤ max (2 * Real.pi * α) 0 * Y :=
              mul_le_mul_of_nonneg_left hyY (le_max_right _ _)
    let EK : ℝ := Real.exp (max (2 * Real.pi * b) 0 * Y)
    have hEK_pos : 0 < EK := Real.exp_pos _
    let M : ℝ := MG * (CK * EK)
    have hM_nn : 0 ≤ M := by positivity
    have hF_rect (x y : ℝ) (hy0 : 0 ≤ y) (hyY : y ≤ Y) :
        ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M * (1 + x ^ 2)⁻¹ := by
      let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
      have hzim : z.im = y := by simp [z]
      have hG1 : ‖G z‖ ≤ MG := hG_rect z (hzim ▸ hy0) (hzim ▸ hyY)
      have hK1 : ‖bandKernel φ (-z)‖ * (1 + ‖z‖ ^ 2) ≤ CK * EK := by
        refine (hK_bound z (hzim ▸ hy0)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCK_pos.le)
        rw [hzim]
        calc 2 * Real.pi * b * y
            ≤ max (2 * Real.pi * b) 0 * y := mul_le_mul_of_nonneg_right (le_max_left _ _) hy0
          _ ≤ max (2 * Real.pi * b) 0 * Y := mul_le_mul_of_nonneg_left hyY (le_max_right _ _)
      have hx_le : 1 + x ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
        have hre : z.re = x := by simp [z]
        have h1 : |x| ≤ ‖z‖ := by rw [← hre]; exact Complex.abs_re_le_norm z
        have h2 : x ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith only [h2]
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hK2 : ‖bandKernel φ (-z)‖ ≤ CK * EK * (1 + x ^ 2)⁻¹ := by
        have hle := (mul_le_mul_of_nonneg_left hx_le (norm_nonneg (bandKernel φ (-z)))).trans hK1
        have hdiv := (le_div_iff₀ hpos).mpr hle
        rwa [div_eq_mul_inv] at hdiv
      dsimp only [F, M]
      rw [norm_mul]
      calc ‖G z‖ * ‖bandKernel φ (-z)‖
          ≤ MG * (CK * EK * (1 + x ^ 2)⁻¹) := mul_le_mul hG1 hK2 (norm_nonneg _) hMG_pos.le
        _ = MG * (CK * EK) * (1 + x ^ 2)⁻¹ := by ring
    have hint_bot : Integrable (fun x : ℝ => F (x : ℂ)) volume := by
      refine Integrable.mono' (integrable_inv_one_add_sq.const_mul M)
        (hF_diff.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      simpa using hF_rect x 0 le_rfl (zero_le_one.trans hY)
    have hint_top : Integrable (fun x : ℝ => F ((x : ℂ) + (Y : ℂ) * Complex.I)) volume := by
      refine Integrable.mono' (integrable_inv_one_add_sq.const_mul M)
        (hF_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => hF_rect x Y (zero_le_one.trans hY) le_rfl)
    -- Apply Cauchy's theorem on `[-R, R] × [0, Y]` and let `R → ∞`.
    have hrect (R : ℝ) :
        (∫ x : ℝ in -R..R, F (x : ℂ)) - (∫ x : ℝ in -R..R, F ((x : ℂ) + (Y : ℂ) * Complex.I)) =
          Complex.I * (∫ y : ℝ in (0 : ℝ)..Y, F ((-R : ℝ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (0 : ℝ)..Y, F ((R : ℝ) + (y : ℂ) * Complex.I)) := by
      have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        F (-(R : ℂ)) ((R : ℂ) + (Y : ℂ) * Complex.I) hF_diff.differentiableOn
      have hzre : (-(R : ℂ)).re = -R := by simp
      have hzim : (-(R : ℂ)).im = 0 := by simp
      have hwre : ((R : ℂ) + (Y : ℂ) * Complex.I).re = R := by simp
      have hwim : ((R : ℂ) + (Y : ℂ) * Complex.I).im = Y := by simp
      rw [hzre, hzim, hwre, hwim] at hcauchy
      simp only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul, Complex.ofReal_neg] at hcauchy ⊢
      linear_combination hcauchy
    have hvert_tend (s : ℝ) (hs : s = 1 ∨ s = -1) :
        Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..Y, F (((s * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      have hbound_R (R : ℝ) :
          ‖∫ y : ℝ in (0 : ℝ)..Y, F (((s * R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (M * Y) * (1 + R ^ 2)⁻¹ := by
        have hY0 : (0 : ℝ) ≤ Y := zero_le_one.trans hY
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Y)
          (C := M * (1 + R ^ 2)⁻¹) (f := fun y : ℝ => F (((s * R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          (fun y hy => by
            rw [Set.uIoc_of_le hY0] at hy
            have h1 := hF_rect (s * R) y hy.1.le hy.2
            have hs2 : (s * R) ^ 2 = R ^ 2 := by
              rcases hs with rfl | rfl <;> ring
            rwa [hs2] at h1)
        rw [sub_zero, abs_of_nonneg hY0] at hle
        exact hle.trans_eq (by ring)
      have hlim_rhs : Tendsto (fun R : ℝ => (M * Y) * (1 + R ^ 2)⁻¹) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ => 1 + R ^ 2) atTop atTop :=
          tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
        simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (M * Y)
      exact squeeze_zero_norm hbound_R hlim_rhs
    have hL_tend : Tendsto (fun R : ℝ =>
        (∫ x : ℝ in -R..R, F (x : ℂ)) - (∫ x : ℝ in -R..R, F ((x : ℂ) + (Y : ℂ) * Complex.I)))
        atTop (𝓝 ((∫ x : ℝ, F (x : ℂ)) - (∫ x : ℝ, F ((x : ℂ) + (Y : ℂ) * Complex.I)))) :=
      (MeasureTheory.intervalIntegral_tendsto_integral hint_bot tendsto_neg_atTop_atBot tendsto_id).sub
        (MeasureTheory.intervalIntegral_tendsto_integral hint_top tendsto_neg_atTop_atBot tendsto_id)
    have hR_tend : Tendsto (fun R : ℝ =>
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Y, F ((-R : ℝ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Y, F ((R : ℝ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 0) := by
      have h1 := (hvert_tend (-1) (Or.inr rfl)).const_mul Complex.I
      have h2 := (hvert_tend 1 (Or.inl rfl)).const_mul Complex.I
      have hsub := h1.sub h2
      simp only [neg_one_mul, one_mul, mul_zero, sub_zero] at hsub
      exact hsub
    have hL_eq : (fun R : ℝ =>
        (∫ x : ℝ in -R..R, F (x : ℂ)) - (∫ x : ℝ in -R..R, F ((x : ℂ) + (Y : ℂ) * Complex.I))) =
        (fun R : ℝ =>
          Complex.I * (∫ y : ℝ in (0 : ℝ)..Y, F ((-R : ℝ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (0 : ℝ)..Y, F ((R : ℝ) + (y : ℂ) * Complex.I))) :=
      funext hrect
    rw [hL_eq] at hL_tend
    exact sub_eq_zero.mp (tendsto_nhds_unique hL_tend hR_tend)
  -- Bound `‖∫ x, F (x + Y * I)‖ ≤ K * exp (-2 π δ Y)` and send `Y → ∞`.
  have hdecay (Y : ℝ) (hY : 1 ≤ Y) :
      ‖∫ x : ℝ, F (x : ℂ)‖ ≤
        (B * CK * ∫ x : ℝ, (1 + x ^ 2)⁻¹) * Real.exp (-2 * Real.pi * δ * Y) := by
    rw [hshift Y hY]
    have hpw (x : ℝ) :
        ‖F ((x : ℂ) + (Y : ℂ) * Complex.I)‖ ≤
          (B * CK * Real.exp (-2 * Real.pi * δ * Y)) * (1 + x ^ 2)⁻¹ := by
      let z : ℂ := (x : ℂ) + (Y : ℂ) * Complex.I
      have hzim : z.im = Y := by simp [z]
      have hG1 : ‖G z‖ ≤ B * Real.exp (2 * Real.pi * α * Y) := by
        simpa [hzim] using hB z (hzim.symm ▸ hY)
      have hK1 : ‖bandKernel φ (-z)‖ * (1 + ‖z‖ ^ 2) ≤ CK * Real.exp (2 * Real.pi * b * Y) := by
        simpa [hzim] using hK_bound z (hzim.symm ▸ zero_le_one.trans hY)
      have hx_le : 1 + x ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
        have hre : z.re = x := by simp [z]
        have h1 : |x| ≤ ‖z‖ := by rw [← hre]; exact Complex.abs_re_le_norm z
        have h2 : x ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith only [h2]
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hK2 : ‖bandKernel φ (-z)‖ ≤ CK * Real.exp (2 * Real.pi * b * Y) * (1 + x ^ 2)⁻¹ := by
        have hle := (mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)).trans hK1
        have hdiv := (le_div_iff₀ hpos).mpr hle
        rwa [div_eq_mul_inv] at hdiv
      dsimp only [F]
      rw [norm_mul]
      calc ‖G z‖ * ‖bandKernel φ (-z)‖
          ≤ (B * Real.exp (2 * Real.pi * α * Y)) *
              (CK * Real.exp (2 * Real.pi * b * Y) * (1 + x ^ 2)⁻¹) :=
                mul_le_mul hG1 hK2 (norm_nonneg _) (by positivity)
        _ = B * CK * (Real.exp (2 * Real.pi * α * Y) * Real.exp (2 * Real.pi * b * Y)) *
              (1 + x ^ 2)⁻¹ := by ring
        _ = (B * CK * Real.exp (-2 * Real.pi * δ * Y)) * (1 + x ^ 2)⁻¹ := by
              rw [← Real.exp_add]
              congr 2
              dsimp only [δ]; ring
    have hint_le := MeasureTheory.norm_integral_le_of_norm_le
      (integrable_inv_one_add_sq.const_mul (B * CK * Real.exp (-2 * Real.pi * δ * Y)))
      (Eventually.of_forall hpw)
    rw [integral_const_mul] at hint_le
    exact hint_le.trans_eq (by ring)
  have hlim_zero : Tendsto (fun Y : ℝ =>
      (B * CK * ∫ x : ℝ, (1 + x ^ 2)⁻¹) * Real.exp (-2 * Real.pi * δ * Y)) atTop (𝓝 0) := by
    have hneg : -2 * Real.pi * δ < 0 := by nlinarith only [Real.pi_pos, hδ_pos]
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)).const_mul _
  have hnorm_zero : ‖∫ x : ℝ, F (x : ℂ)‖ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY; exact hdecay Y hY))
      (norm_nonneg _)
  have hF_zero : (∫ x : ℝ, F (x : ℂ)) = 0 := norm_eq_zero.mp hnorm_zero
  simpa [F, bandKernel_neg_eq_fourier] using hF_zero

/-- Paley–Wiener lower contour shift: if `G` is entire, bounded on `|z.im| ≤ 1`,
and satisfies `UpBound (2 π β) (LowerMirror G)`, then
`∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x = 0` for every compactly supported `φ : 𝓢(ℝ, ℂ)`
with `tsupport φ ⊆ Set.Ioi β`. -/
theorem entire_fourier_vanish_right {G : ℂ → ℂ} {β : ℝ}
    (hG : Differentiable ℂ G)
    (hstrip : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C)
    (hlow : UpBound (2 * Real.pi * β) (LowerMirror G))
    (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Set.Ioi β) :
    ∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x = 0 := by
  have hG'_diff : Differentiable ℂ (LowerMirror G) :=
    fun z => by
      change DifferentiableAt ℂ (mirror G) z
      exact (mirror_deriv (hG (conj z)).hasDerivAt).differentiableAt
  have hG'_strip : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖LowerMirror G z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hstrip
    refine ⟨C, fun z hz => ?_⟩
    simp only [LowerMirror, Complex.norm_conj]
    exact hC (conj z) (by simpa using hz)
  let g : ℝ → ℂ := fun s => conj (φ (-s))
  have hg_pre : tsupport g ⊆ (fun s : ℝ => -s) ⁻¹' tsupport φ := by
    refine closure_minimal ?_ ((isClosed_tsupport φ).preimage continuous_neg)
    intro s hs
    change conj (φ (-s)) ≠ 0 at hs
    exact subset_tsupport φ (fun h0 => hs (by rw [h0, map_zero]))
  have hg_sub : tsupport g ⊆ Set.Iio (-β) := by
    intro s hs
    have h1 : β < -s := hsupp (hg_pre hs)
    exact lt_neg.mp h1
  have hgc : HasCompactSupport g := by
    have himg : (fun s : ℝ => -s) ⁻¹' tsupport φ = (fun s : ℝ => -s) '' tsupport φ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨-s, h, neg_neg s⟩, by rintro ⟨t, ht, rfl⟩; simpa using ht⟩
    rw [himg] at hg_pre
    exact IsCompact.of_isClosed_subset (hc.isCompact.image continuous_neg) (isClosed_tsupport g) hg_pre
  have hgd : ContDiff ℝ ∞ g :=
    Complex.conjCLE.contDiff.comp ((φ.smooth ⊤).comp contDiff_neg)
  let ψ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hgc hgd
  have hψ_fourier (x : ℝ) : (𝓕 ψ) x = conj ((𝓕 φ) x) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hch := MeasureTheory.integral_neg_eq_self
      (fun u : ℝ =>
        Complex.exp (((-2 * Real.pi * ⟪-u, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • conj (φ u))
      (volume : Measure ℝ)
    have h1 : (∫ s : ℝ,
        Complex.exp (((-2 * Real.pi * ⟪s, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • ψ s) =
        ∫ u : ℝ,
          Complex.exp (((-2 * Real.pi * ⟪-u, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • conj (φ u) := by
      rw [← hch]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      have hψs : ψ s = conj (φ (-s)) := rfl
      rw [hψs, neg_neg]
    rw [h1]
    have hconj : (∫ u : ℝ,
        Complex.exp (((-2 * Real.pi * ⟪-u, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • conj (φ u)) =
        ∫ u : ℝ, conj (Complex.exp (((-2 * Real.pi * ⟪u, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ u) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_I,
        Complex.conj_ofReal, Real.inner_apply]
      congr 2
      push_cast; ring
    rw [hconj, integral_conj]
  have hzero := entire_fourier_vanish_left hG'_diff hG'_strip hlow ψ hgc hg_sub
  have hconj_eq : (∫ x : ℝ, LowerMirror G (x : ℂ) * (𝓕 ψ) x) =
      conj (∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [LowerMirror, Complex.conj_ofReal, hψ_fourier, map_mul]
  rw [hconj_eq] at hzero
  exact (map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp hzero

/-- Minimum permutation sum of window decay rates `a(i, j)` on `row, col : Fin r → Fin n`. -/
def windowPermSum {n r : ℕ} (a : Fin n → Fin n → ℝ)
    (row col : Fin r → Fin n) : ℝ :=
  Finset.inf' (Finset.univ : Finset (Equiv.Perm (Fin r))) Finset.univ_nonempty
    (fun σ => ∑ i : Fin r, a (row i) (col (σ i)))

private lemma windowPermSum_le {n r : ℕ} (a : Fin n → Fin n → ℝ)
    (row col : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    windowPermSum a row col ≤ ∑ i : Fin r, a (row i) (col (σ i)) := by
  unfold windowPermSum
  exact Finset.inf'_le (f := fun τ : Equiv.Perm (Fin r) => ∑ i : Fin r, a (row i) (col (τ i)))
    (Finset.mem_univ σ)

private lemma upBound_const (c : ℂ) : UpBound 0 (fun _ => c) := by
  refine ⟨‖c‖ + 1, by positivity, fun z _ => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  linarith [norm_nonneg c]

private lemma upBound_finset_sum {α : Type*} (s : Finset α) {a : ℝ} (F : α → ℂ → ℂ)
    (h : ∀ x ∈ s, UpBound a (F x)) :
    UpBound a (fun z => ∑ x ∈ s, F x z) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun z _ => ?_⟩
    simp only [Finset.sum_empty, norm_zero, one_mul]
    exact (Real.exp_pos _).le
  | insert x s hx ih =>
    have heq : (fun z => ∑ y ∈ insert x s, F y z) = fun z => F x z + ∑ y ∈ s, F y z := by
      funext z; exact Finset.sum_insert hx
    rw [heq]
    exact (h x (Finset.mem_insert_self x s)).add
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private lemma upBound_finset_prod {α : Type*} (s : Finset α) (a : α → ℝ) (F : α → ℂ → ℂ)
    (h : ∀ x ∈ s, UpBound (a x) (F x)) :
    UpBound (∑ x ∈ s, a x) (fun z => ∏ x ∈ s, F x z) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using upBound_const (1 : ℂ)
  | insert x s hx ih =>
    have heq : (fun z => ∏ y ∈ insert x s, F y z) = fun z => F x z * ∏ y ∈ s, F y z := by
      funext z; exact Finset.prod_insert hx
    rw [heq, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).mul
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

private lemma upBound_det_entries {r : ℕ} (M : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (α : Fin r → Fin r → ℝ) (hM : ∀ i j, UpBound (α i j) (fun z => M z i j))
    {γ : ℝ} (hγ : ∀ σ : Equiv.Perm (Fin r), (∑ i : Fin r, α i (σ i)) ≤ γ) :
    UpBound γ (fun z => (M z).det) := by
  have heq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin r, M z i (σ i) := by
    funext z
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine upBound_finset_sum Finset.univ _ fun σ _ => ?_
  have hprod := upBound_finset_prod Finset.univ (fun i => α i (σ i)) (fun i z => M z i (σ i))
    (fun i _ => hM i (σ i))
  exact (hprod.scale (Equiv.Perm.sign σ : ℂ)).mono (hγ σ)

private lemma upper_clear {p : I → ℝ} {z : ℂ} (hz : 1 ≤ z.im) : clear p z := by
  intro i hi
  have := congrArg Complex.im hi
  simp at this
  linarith only [hz, this]

private lemma upper_conj_clear {p : I → ℝ} {z : ℂ} (hz : 1 ≤ z.im) : clear p (conj z) := by
  intro i hi
  have := congrArg Complex.im hi
  simp at this
  linarith only [hz, this]

set_option maxHeartbeats 400000 in
/-- Upper and lower half-plane growth bounds for `minorA` (`f det A_{row, col}`),
giving equation `(1)` for `A`. -/
theorem minorA_support {n r : ℕ} (W : Window) (V : Fin n → Fin n → Window)
    {p : I → ℝ} {u : ℝ} {w : Fin n → I → ℂ} {f G : ℂ → ℂ}
    {hmat : Fin n → Fin n → ℝ}
    (hu : 0 < u) (ht : LineTB p) (hw : ∀ i s, ‖w i s‖ = 1)
    (hW : W.c < 1) (hV : ∀ i j, i ≠ j → (V i j).c < hmat i j)
    (hVsym : ∀ i j, V i j = V j i)
    (hg0 : heightGap p (fun _ => 1) u 1)
    (hgoff : ∀ i j, i ≠ j → heightGap p (fun s => w i s * conj (w j s)) 0 (hmat i j))
    (hf_up : UpBound (Real.pi * u) f)
    (hf_mir : ∀ z, conj (f (conj z)) = f z)
    (hG : Differentiable ℂ G)
    (hstrip : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C)
    {row col : Fin r → Fin n}
    (heq : ∀ z, clear p z → G z = f z * ((Amat W V p u w z).submatrix row col).det) :
    let a : Fin n → Fin n → ℝ := fun i j => if i = j then W.a else (V i j).a
    let wEF := windowPermSum a row col
    (∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Iio (wEF - u / 2) →
      ∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x = 0) ∧
    (∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioi (u / 2) →
      ∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x = 0) := by
  intro a wEF
  let k : ℂ := -spin u
  have hw_prod (i j : Fin n) (s : I) : ‖w i s * conj (w j s)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hw i s, hw j s, mul_one]
  -- Entrywise upper bound for `Amat`: `UpBound (-2 π a i j)`.
  have hA_entry (i j : Fin n) : UpBound (-(2 * Real.pi * a i j)) (fun z => Amat W V p u w z i j) := by
    by_cases hij : i = j
    · subst hij
      have h1 : (fun z => Amat W V p u w z i i) = fun z => (-(2 * k)⁻¹) * field W p z := by
        funext z
        simp only [Amat, Cmat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.of_apply, ite_true, smul_eq_mul, k]
        ring
      rw [h1]
      have hfu : UpBound (-(2 * Real.pi * W.a)) (field W p) := field_upper W ht
      simpa [a] using hfu.scale (-(2 * k)⁻¹)
    · have h1 : (fun z => Amat W V p u w z i j) =
          fun z => (-(2 * k)⁻¹) * weighted (V i j) p (fun s => w i s * conj (w j s)) z := by
        funext z
        simp only [Amat, Cmat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
          Matrix.of_apply, ite_eq_right hij, smul_eq_mul, k]
        ring
      rw [h1]
      simpa [a, hij] using (weighted_upper (V i j) ht (hw_prod i j)).scale (-(2 * k)⁻¹)
  -- Upper bound for `G`: `UpBound (2 π (u / 2 - wEF)) G`.
  have hG_up : UpBound (2 * Real.pi * (u / 2 - wEF)) G := by
    have hdet : UpBound (-(2 * Real.pi * wEF))
        (fun z => ((Amat W V p u w z).submatrix row col).det) := by
      refine upBound_det_entries (fun z => (Amat W V p u w z).submatrix row col)
        (fun i j => -(2 * Real.pi * a (row i) (col j)))
        (fun i j => hA_entry (row i) (col j)) ?_
      intro σ
      have hinf : windowPermSum a row col ≤ ∑ i : Fin r, a (row i) (col (σ i)) :=
        windowPermSum_le a row col σ
      have hsum : (∑ i : Fin r, -(2 * Real.pi * a (row i) (col (σ i)))) =
          -(2 * Real.pi * ∑ i : Fin r, a (row i) (col (σ i))) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hsum]
      change -(2 * Real.pi * ∑ i : Fin r, a (row i) (col (σ i))) ≤ -(2 * Real.pi * windowPermSum a row col)
      nlinarith only [hinf, Real.pi_pos]
    have hprod := hf_up.mul hdet
    have hexp : Real.pi * u + -(2 * Real.pi * wEF) = 2 * Real.pi * (u / 2 - wEF) := by ring
    rw [hexp] at hprod
    exact hprod.congr fun z hz => heq z (upper_clear hz)
  -- LowerMirror bound for `Amat`: every entry has `UpBound 0`.
  have hA_mir_entry (i j : Fin n) :
      UpBound 0 (fun z => conj (Amat W V p u w (conj z) i j)) := by
    have hk_ne : k ≠ 0 := by
      dsimp only [k, spin]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hpi) hu')
    by_cases hij : i = j
    · subst hij
      have h1 : (fun z => conj (Amat W V p u w (conj z) i i)) =
          fun z => (1 : ℂ) + (2 * k)⁻¹ * field W p z := by
        funext z
        simp only [Amat, Cmat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.of_apply, ite_true, smul_eq_mul, map_mul, map_inv₀, map_ofNat, map_sub,
          map_one, map_neg, spin_conj]
        rw [field_mirror W ht hW hg0 z]
        have hsp : spin u = -k := by simp [k]
        rw [hsp]
        field_simp [hk_ne]
        ring
      rw [h1]
      have hfu : UpBound (-(2 * Real.pi * W.a)) (field W p) := field_upper W ht
      exact (upBound_const 1).add
        ((hfu.scale (2 * k)⁻¹).mono (by nlinarith only [Real.pi_pos, W.pos]))
    · have h1 : (fun z => conj (Amat W V p u w (conj z) i j)) =
          fun z => (2 * k)⁻¹ * weighted (V j i) p (fun s => w j s * conj (w i s)) z := by
        funext z
        simp only [Amat, Cmat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hij,
          Matrix.of_apply, ite_eq_right hij, smul_eq_mul, map_mul, map_inv₀, map_ofNat,
          map_neg, mul_zero, zero_sub, spin_conj]
        have hwm : conj (weighted (V i j) p (fun s => w i s * conj (w j s)) (conj z)) =
            weighted (V j i) p (fun s => w j s * conj (w i s)) z := by
          rw [hVsym i j]
          have hconj_w : (fun s => conj (w j s * conj (w i s))) =
              fun s => w i s * conj (w j s) := by
            funext s
            simp only [map_mul, starRingEnd_self_apply]
            ring
          rw [← hconj_w]
          exact weighted_mirror (V j i) ht (hw_prod j i) (hV j i (Ne.symm hij))
            (hgoff j i (Ne.symm hij)) z
        rw [hwm]
        have hsp : spin u = -k := by simp [k]
        rw [hsp]
        field_simp [hk_ne]
      rw [h1]
      exact ((weighted_upper (V j i) ht (hw_prod j i)).scale (2 * k)⁻¹).mono
        (by nlinarith only [Real.pi_pos, (V j i).pos])
  have hG_low : UpBound (2 * Real.pi * (u / 2)) (LowerMirror G) := by
    have hdet : UpBound 0 (fun z => conj (((Amat W V p u w (conj z)).submatrix row col).det)) := by
      have hconj_det (z : ℂ) :
          conj (((Amat W V p u w (conj z)).submatrix row col).det) =
            (Matrix.of fun i j => conj (Amat W V p u w (conj z) (row i) (col j))).det := by
        rw [RingHom.map_det (starRingEnd ℂ)]
        rfl
      simp_rw [hconj_det]
      exact upBound_det_entries
        (fun z => Matrix.of fun i j => conj (Amat W V p u w (conj z) (row i) (col j)))
        (fun _ _ => 0) (fun i j => hA_mir_entry (row i) (col j)) (fun _ => by simp)
    have hprod := hf_up.mul hdet
    have hexp : Real.pi * u + 0 = 2 * Real.pi * (u / 2) := by ring
    rw [hexp] at hprod
    refine hprod.congr fun z hz => ?_
    simp only [LowerMirror, heq (conj z) (upper_conj_clear hz), map_mul, hf_mir z]
  constructor
  · intro φ hc hs
    have hs' : tsupport φ ⊆ Set.Iio (-(u / 2 - wEF)) := by
      simpa only [neg_sub] using hs
    exact entire_fourier_vanish_left hG hstrip hG_up φ hc hs'
  · intro φ hc hs
    exact entire_fourier_vanish_right hG hstrip hG_low φ hc hs

set_option maxHeartbeats 400000 in
/-- Upper and lower half-plane growth bounds for `f * det (I - A)_{row, col}`,
giving equation `(1)` for `I - A`. -/
theorem minorIsubA_support {n r : ℕ} (W : Window) (V : Fin n → Fin n → Window)
    {p : I → ℝ} {u : ℝ} {w : Fin n → I → ℂ} {f G : ℂ → ℂ}
    {hmat : Fin n → Fin n → ℝ}
    (hu : 0 < u) (ht : LineTB p) (hw : ∀ i s, ‖w i s‖ = 1)
    (hW : W.c < 1) (hV : ∀ i j, i ≠ j → (V i j).c < hmat i j)
    (hVsym : ∀ i j, V i j = V j i)
    (hg0 : heightGap p (fun _ => 1) u 1)
    (hgoff : ∀ i j, i ≠ j → heightGap p (fun s => w i s * conj (w j s)) 0 (hmat i j))
    (hf_up : UpBound (Real.pi * u) f)
    (hf_mir : ∀ z, conj (f (conj z)) = f z)
    (hG : Differentiable ℂ G)
    (hstrip : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C)
    {row col : Fin r → Fin n}
    (heq : ∀ z, clear p z → G z = f z * ((1 - Amat W V p u w z).submatrix row col).det) :
    let a : Fin n → Fin n → ℝ := fun i j => if i = j then W.a else (V i j).a
    let wEF := windowPermSum a row col
    (∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Iio (-(u / 2)) →
      ∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x = 0) ∧
    (∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioi (u / 2 - wEF) →
      ∫ x : ℝ, G (x : ℂ) * (𝓕 φ) x = 0) := by
  intro a wEF
  let k : ℂ := -spin u
  have hk_ne : k ≠ 0 := by
    dsimp only [k, spin]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hpi) hu')
  have hw_prod (i j : Fin n) (s : I) : ‖w i s * conj (w j s)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hw i s, hw j s, mul_one]
  -- Entrywise upper bound for `1 - Amat`: `UpBound 0`.
  have hIA_entry (i j : Fin n) :
      UpBound 0 (fun z => (1 - Amat W V p u w z) i j) := by
    by_cases hij : i = j
    · subst hij
      have h1 : (fun z => (1 - Amat W V p u w z) i i) =
          fun z => (1 : ℂ) + (2 * k)⁻¹ * field W p z := by
        funext z
        simp only [Amat, Cmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.of_apply, ite_true, smul_eq_mul, k]
        ring
      rw [h1]
      have hfu : UpBound (-(2 * Real.pi * W.a)) (field W p) := field_upper W ht
      exact (upBound_const 1).add
        ((hfu.scale (2 * k)⁻¹).mono (by nlinarith only [Real.pi_pos, W.pos]))
    · have h1 : (fun z => (1 - Amat W V p u w z) i j) =
          fun z => (2 * k)⁻¹ * weighted (V i j) p (fun s => w i s * conj (w j s)) z := by
        funext z
        simp only [Amat, Cmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          Matrix.of_apply, ite_eq_right hij, smul_eq_mul, k]
        ring
      rw [h1]
      exact ((weighted_upper (V i j) ht (hw_prod i j)).scale (2 * k)⁻¹).mono
        (by nlinarith only [Real.pi_pos, (V i j).pos])
  have hG_up : UpBound (2 * Real.pi * (u / 2)) G := by
    have hdet : UpBound 0 (fun z => ((1 - Amat W V p u w z).submatrix row col).det) :=
      upBound_det_entries (fun z => (1 - Amat W V p u w z).submatrix row col)
        (fun _ _ => 0) (fun i j => hIA_entry (row i) (col j)) (fun _ => by simp)
    have hprod := hf_up.mul hdet
    have hexp : Real.pi * u + 0 = 2 * Real.pi * (u / 2) := by ring
    rw [hexp] at hprod
    exact hprod.congr fun z hz => heq z (upper_clear hz)
  -- LowerMirror bound for `1 - Amat`: entry `(i, j)` has `UpBound (-2 π a i j)`.
  have hIA_mir_entry (i j : Fin n) :
      UpBound (-(2 * Real.pi * a i j)) (fun z => conj ((1 - Amat W V p u w (conj z)) i j)) := by
    by_cases hij : i = j
    · subst hij
      have h1 : (fun z => conj ((1 - Amat W V p u w (conj z)) i i)) =
          fun z => (-(2 * k)⁻¹) * field W p z := by
        funext z
        simp only [Amat, Cmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Matrix.of_apply, ite_true, smul_eq_mul, map_sub, map_one, map_mul, map_inv₀,
          map_ofNat, map_neg, spin_conj]
        rw [field_mirror W ht hW hg0 z]
        have hsp : spin u = -k := by simp [k]
        rw [hsp]
        field_simp [hk_ne]
        ring
      rw [h1]
      have hfu : UpBound (-(2 * Real.pi * W.a)) (field W p) := field_upper W ht
      simpa [a] using hfu.scale (-(2 * k)⁻¹)
    · have h1 : (fun z => conj ((1 - Amat W V p u w (conj z)) i j)) =
          fun z => (-(2 * k)⁻¹) * weighted (V j i) p (fun s => w j s * conj (w i s)) z := by
        funext z
        simp only [Amat, Cmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          Matrix.of_apply, ite_eq_right hij, smul_eq_mul, map_sub, map_zero, zero_sub, map_neg,
          map_mul, map_inv₀, map_ofNat, mul_zero, spin_conj]
        have hwm : conj (weighted (V i j) p (fun s => w i s * conj (w j s)) (conj z)) =
            weighted (V j i) p (fun s => w j s * conj (w i s)) z := by
          rw [hVsym i j]
          have hconj_w : (fun s => conj (w j s * conj (w i s))) =
              fun s => w i s * conj (w j s) := by
            funext s
            simp only [map_mul, starRingEnd_self_apply]
            ring
          rw [← hconj_w]
          exact weighted_mirror (V j i) ht (hw_prod j i) (hV j i (Ne.symm hij))
            (hgoff j i (Ne.symm hij)) z
        rw [hwm]
        have hsp : spin u = -k := by simp [k]
        rw [hsp]
        field_simp [hk_ne]
      rw [h1]
      have ha_sym : a i j = (V j i).a := by
        simp [a, hij, hVsym i j]
      rw [ha_sym]
      exact (weighted_upper (V j i) ht (hw_prod j i)).scale (-(2 * k)⁻¹)
  have hG_low : UpBound (2 * Real.pi * (u / 2 - wEF)) (LowerMirror G) := by
    have hdet : UpBound (-(2 * Real.pi * wEF))
        (fun z => conj (((1 - Amat W V p u w (conj z)).submatrix row col).det)) := by
      have hconj_det (z : ℂ) :
          conj (((1 - Amat W V p u w (conj z)).submatrix row col).det) =
            (Matrix.of fun i j => conj ((1 - Amat W V p u w (conj z)) (row i) (col j))).det := by
        rw [RingHom.map_det (starRingEnd ℂ)]
        rfl
      simp_rw [hconj_det]
      refine upBound_det_entries
        (fun z => Matrix.of fun i j => conj ((1 - Amat W V p u w (conj z)) (row i) (col j)))
        (fun i j => -(2 * Real.pi * a (row i) (col j)))
        (fun i j => hIA_mir_entry (row i) (col j)) ?_
      intro σ
      have hinf : windowPermSum a row col ≤ ∑ i : Fin r, a (row i) (col (σ i)) :=
        windowPermSum_le a row col σ
      have hsum : (∑ i : Fin r, -(2 * Real.pi * a (row i) (col (σ i)))) =
          -(2 * Real.pi * ∑ i : Fin r, a (row i) (col (σ i))) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [hsum]
      change -(2 * Real.pi * ∑ i : Fin r, a (row i) (col (σ i))) ≤ -(2 * Real.pi * windowPermSum a row col)
      nlinarith only [hinf, Real.pi_pos]
    have hprod := hf_up.mul hdet
    have hexp : Real.pi * u + -(2 * Real.pi * wEF) = 2 * Real.pi * (u / 2 - wEF) := by ring
    rw [hexp] at hprod
    refine hprod.congr fun z hz => ?_
    simp only [LowerMirror, heq (conj z) (upper_conj_clear hz), map_mul, hf_mir z]
  constructor
  · intro φ hc hs
    exact entire_fourier_vanish_left hG hstrip hG_up φ hc hs
  · intro φ hc hs
    exact entire_fourier_vanish_right hG hstrip hG_low φ hc hs

end HeightTransforms.Section2
