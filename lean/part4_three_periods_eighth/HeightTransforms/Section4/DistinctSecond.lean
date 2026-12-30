-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section4.WidthEstimate
public import FourierGaps.SharpPhase
public import FourierGaps.ArbitraryArc
public import FourierGaps.LowerLabel
public import FourierGaps.WaveUnique

/-!
# Section 4: Second generator recovery for distinct heights (`P.τ > 0`)

Given `√6 ≤ u ≤ √8`, `b = ‖v₁‖ ≥ R / 2`, `y = v₂` a reduced shortest lift off `v₁`
with `‖y‖ ≥ R` and width estimate `h_y + h_- + h₂ / 2 > q`:
- Case 1 (non-half-stagger `P.τ ≠ 1 / u`): the spectra of `A_y` and `B_y` lie in
  two disjoint closed arcs contained in a common arc of length `< q / 2`, so
  `ArbitraryArc` makes both pure with the same frequency (`P.coherent y`).
- Case 2 (half stagger `P.τ = 1 / u`): the combined period-`2q` sequence has
  spectrum in an arc of length `< q`, so `ArbitraryArc` gives purity and common
  frequency modulo `q` (`P.coherent y`).
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section4

set_option autoImplicit false

open D4GaussianOptimality FourierGaps FourierGaps.Line Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix Classical ComplexConjugate Topology SchwartzMap ContDiff

private lemma freq_int_real (k n : ℤ) : freq (k : ℝ) (n : ℂ) = 1 := by
  rw [freq, Complex.ofReal_intCast]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (n : ℂ) =
      ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (k * n)

private lemma summable_inv_one_add_sq_int' :
    Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun k : ℕ => (1 + (k : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
      simp [Real.summable_nat_pow_inv]
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (h2.add (summable_of_ne_finset_zero (s := {0}) (f := fun k => if k = 0 then (1 : ℝ) else 0)
        (fun b hb => ite_eq_right (by simpa using hb))))
    by_cases hk : k = 0
    · subst hk; norm_num
    · rw [ite_eq_right hk, add_zero]
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      exact inv_anti₀ hkpos (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

private lemma summable_fourier_int_compact (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) :
    Summable (fun n : ℤ => ‖(𝓕 φ) (n : ℝ)‖) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : tsupport φ ⊆ Set.Icc (-R') R' := by
    intro x hx
    have h1 := Metric.mem_closedBall.mp (hR hx)
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : |x| ≤ R' := h1.trans (le_max_left R 1)
    exact abs_le.mp h2
  obtain ⟨_, C, _, hK⟩ := band_kernel hR'_pos φ hsub
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_inv_one_add_sq_int'.mul_left C)
  have h1 := hK (-(n : ℂ))
  have him : (-(n : ℂ)).im = 0 := by simp
  have hnorm : ‖-(n : ℂ)‖ = |(n : ℝ)| := by simp
  rw [him, abs_zero, mul_zero, Real.exp_zero, mul_one, hnorm, sq_abs] at h1
  have hsh : bandKernel φ (-(n : ℂ)) = (𝓕 φ) (n : ℝ) := by
    simpa using band_shift φ 0 n
  rw [hsh] at h1
  have hpos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  have h2 := (le_div_iff₀ hpos).mpr h1
  rwa [div_eq_mul_inv] at h2

private lemma freq_symm (s t : ℝ) : freq s (t : ℂ) = freq t (s : ℂ) := by
  unfold freq
  congr 1
  ring

private lemma wave_int_shift {a : SeqC} {x : ℝ} (k : ℤ) (h : Wave a x) :
    Wave a (x + (k : ℝ)) := by
  have h1 := wave_mod (r := (k : ℝ)) h
  have heq : (fun n : ℤ => freq (k : ℝ) (n : ℂ) * a n) = a := by
    funext n
    rw [freq_int_real, one_mul]
  rwa [heq] at h1

private lemma fourier_compSubConstCLM_neg' (s : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ (-s) φ)) x = freq s (x : ℂ) * (𝓕 φ) x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
    (fun t : ℝ =>
      Complex.exp (((-2 * Real.pi * ⟪t, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ t)
    (-s)
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, smul_eq_mul, freq]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  apply congrArg (fun z : ℂ => Complex.exp z * φ (t - (-s)))
  simp only [Real.inner_apply]
  push_cast
  ring

private lemma bandKernel_neg_eq_fourier (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    bandKernel φ (-(x : ℂ)) = (𝓕 φ) x := by
  rw [bandKernel, SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul, Real.inner_apply, freq]
  rw [mul_comm (φ s)]
  congr 2
  push_cast
  ring

private lemma shifted_test_fourier (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) (δ : ℝ) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport φ ∧
      ∀ n : ℤ, (𝓕 ψ) (n : ℝ) = (𝓕 φ) ((n : ℝ) + δ) := by
  obtain ⟨ψ, hψc, hψs, hψ⟩ := modulated φ hc (-(δ : ℂ))
  refine ⟨ψ, hψc, hψs, fun n => ?_⟩
  rw [hψ (n : ℝ)]
  have heq : (-(δ : ℂ)) - (n : ℂ) = -(((n : ℝ) + δ : ℝ) : ℂ) := by
    push_cast; ring
  rw [Complex.ofReal_intCast, heq, bandKernel_neg_eq_fourier]

private lemma shifted_test_fourier_back (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) (δ : ℝ) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport φ ∧
      ∀ n : ℤ, (𝓕 ψ) ((n : ℝ) + δ) = (𝓕 φ) (n : ℝ) := by
  obtain ⟨ψ, hψc, hψs, hψ⟩ := modulated φ hc (δ : ℂ)
  refine ⟨ψ, hψc, hψs, fun n => ?_⟩
  rw [hψ ((n : ℝ) + δ)]
  have heq : (δ : ℂ) - (((n : ℝ) + δ : ℝ) : ℂ) = -((n : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, bandKernel_neg_eq_fourier]

private lemma doubleGap_translate_freq {a b : SeqC} {H δ : ℝ} (s : ℝ)
    (hg : DoubleGap H δ a b)
    (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Set.Ioo (s - H) (s + H)) :
    HasSum (fun n : ℤ =>
      freq s (n : ℂ) * a n * (𝓕 φ) (n : ℝ) +
      freq s (δ : ℂ) * (freq s (n : ℂ) * b n) * (𝓕 φ) ((n : ℝ) + δ)) 0 := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (-s) φ
  have hpre : tsupport ψ ⊆ (fun t : ℝ => t - (-s)) ⁻¹' tsupport φ := by
    have hcont : Continuous (fun t : ℝ => t - (-s)) := continuous_id.sub continuous_const
    refine closure_minimal ?_ ((isClosed_tsupport φ).preimage hcont)
    intro t ht
    change (SchwartzMap.compSubConstCLM ℂ (-s) φ) t ≠ 0 at ht
    rw [SchwartzMap.compSubConstCLM_apply] at ht
    exact subset_tsupport φ ht
  have hψs : tsupport ψ ⊆ Set.Ioo (-H) H := by
    intro t ht
    have ht' := hs (hpre ht)
    exact ⟨by linarith only [ht'.1], by linarith only [ht'.2]⟩
  have hψc : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport ψ)
      (hψs.trans Set.Ioo_subset_Icc_self)
  refine (hg ψ hψc hψs).congr_fun fun n => ?_
  dsimp only [ψ]
  rw [fourier_compSubConstCLM_neg', fourier_compSubConstCLM_neg',
    Complex.ofReal_intCast, Complex.ofReal_add, Complex.ofReal_intCast, freq_arg_add]
  ring

private lemma no_wave_of_two_local_gaps {a b : SeqC} {δ t ε : ℝ} {c₁ c₂ : ℂ}
    (hε : 0 < ε) (hc : c₁ ≠ c₂)
    (h1 : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (t - ε) (t + ε) →
      HasSum (fun n : ℤ => a n * (𝓕 φ) (n : ℝ) + c₁ * b n * (𝓕 φ) ((n : ℝ) + δ)) 0)
    (h2 : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (t - ε) (t + ε) →
      HasSum (fun n : ℤ => a n * (𝓕 φ) (n : ℝ) + c₂ * b n * (𝓕 φ) ((n : ℝ) + δ)) 0) :
    ¬ Wave a t ∧ ¬ Wave b t := by
  have hne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr hc.symm
  constructor
  · intro hwa
    obtain ⟨φ, hφc, hφs, hφn⟩ := hwa ε hε
    have hs1 := (h1 φ hφc hφs).const_smul c₂
    have hs2 := (h2 φ hφc hφs).const_smul c₁
    have hsub := (hs1.sub hs2).const_smul (c₂ - c₁)⁻¹
    simp only [smul_zero, sub_zero] at hsub
    apply hφn
    refine hsub.congr_fun fun n => ?_
    change a n * (𝓕 φ) (n : ℝ) =
      (c₂ - c₁)⁻¹ * (c₂ * (a n * (𝓕 φ) (n : ℝ) + c₁ * b n * (𝓕 φ) ((n : ℝ) + δ)) -
      c₁ * (a n * (𝓕 φ) (n : ℝ) + c₂ * b n * (𝓕 φ) ((n : ℝ) + δ)))
    have hring : c₂ * (a n * (𝓕 φ) (n : ℝ) + c₁ * b n * (𝓕 φ) ((n : ℝ) + δ)) -
        c₁ * (a n * (𝓕 φ) (n : ℝ) + c₂ * b n * (𝓕 φ) ((n : ℝ) + δ)) =
        (c₂ - c₁) * (a n * (𝓕 φ) (n : ℝ)) := by ring
    rw [hring, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · intro hwb
    obtain ⟨φ, hφc, hφs, hφn⟩ := hwb ε hε
    obtain ⟨ψ, hψc, hψs, hψ⟩ := shifted_test_fourier_back φ hφc δ
    have hψs' : tsupport ψ ⊆ Set.Ioo (t - ε) (t + ε) := hψs.trans hφs
    have hsub := ((h2 ψ hψc hψs').sub (h1 ψ hψc hψs')).const_smul (c₂ - c₁)⁻¹
    simp only [sub_zero, smul_zero] at hsub
    apply hφn
    refine hsub.congr_fun fun n => ?_
    change b n * (𝓕 φ) (n : ℝ) =
      (c₂ - c₁)⁻¹ * ((a n * (𝓕 ψ) (n : ℝ) + c₂ * b n * (𝓕 ψ) ((n : ℝ) + δ)) -
      (a n * (𝓕 ψ) (n : ℝ) + c₁ * b n * (𝓕 ψ) ((n : ℝ) + δ)))
    rw [hψ n]
    have hring : (a n * (𝓕 ψ) (n : ℝ) + c₂ * b n * (𝓕 φ) (n : ℝ)) -
        (a n * (𝓕 ψ) (n : ℝ) + c₁ * b n * (𝓕 φ) (n : ℝ)) =
        (c₂ - c₁) * (b n * (𝓕 φ) (n : ℝ)) := by ring
    rw [hring, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma wave_of_local_gap {a b : SeqC} {δ t ε : ℝ} {c : ℂ}
    (hε : 0 < ε)
    (h1 : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (t - ε) (t + ε) →
      HasSum (fun n : ℤ => a n * (𝓕 φ) (n : ℝ) + c * b n * (𝓕 φ) ((n : ℝ) + δ)) 0)
    (hnb : ∀ x ∈ Set.Ioo (t - ε) (t + ε), ¬ Wave b x) :
    ¬ Wave a t := by
  intro hwa
  obtain ⟨φ, hφc, hφs, hφn⟩ := hwa ε hε
  obtain ⟨ψ, hψc, hψs, hψ⟩ := shifted_test_fourier φ hφc δ
  have hB0 : HasSum (fun n : ℤ => b n * (𝓕 ψ) (n : ℝ)) 0 :=
    wave_local hnb ψ hψc (hψs.trans hφs)
  have hBc : HasSum (fun n : ℤ => c * b n * (𝓕 φ) ((n : ℝ) + δ)) 0 := by
    have hsc := hB0.const_smul c
    rw [smul_zero] at hsc
    refine hsc.congr_fun fun n => ?_
    change c * b n * (𝓕 φ) ((n : ℝ) + δ) = c * (b n * (𝓕 ψ) (n : ℝ))
    rw [hψ n, mul_assoc]
  have hA0 := (h1 φ hφc hφs).sub hBc
  rw [sub_zero] at hA0
  apply hφn
  exact hA0.congr_fun fun n => (add_sub_cancel_right _ _).symm

private lemma pure_wave_iff {a : SeqC} {s : ℝ}
    (ha : ∀ n : ℤ, a n = a 0 * freq s (n : ℂ)) (ha0 : a 0 ≠ 0) (x : ℝ) :
    Wave a x → ∃ k : ℤ, x - s = (k : ℝ) := by
  intro hwx
  have h1 : Wave (fun _ : ℤ => (1 : ℂ)) (x - s) := by
    have hsc := wave_scale (inv_ne_zero ha0) hwx
    have hmod := wave_mod (r := -s) hsc
    rw [← sub_eq_add_neg] at hmod
    convert hmod using 1
    funext n
    rw [ha n]
    calc (1 : ℂ)
        = (freq (-s) (n : ℂ) * freq s (n : ℂ)) * ((a 0)⁻¹ * a 0) := by
          rw [← freq_add, neg_add_cancel, inv_mul_cancel₀ ha0]; simp [freq]
      _ = freq (-s) (n : ℂ) * ((a 0)⁻¹ * (a 0 * freq s (n : ℂ))) := by ring
  have h_arc : ArcAt 0 0 (fun _ : ℤ => (1 : ℂ)) := by
    rw [arcAt_zero_iff]
    refine ⟨fun _ => by simp, ?_⟩
    intro φ hc hs
    have hps := SchwartzMap.tsum_eq_tsum_fourier φ 0
    have hzero (n : ℤ) : φ (0 + (n : ℝ)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hmem := hs hm
      rw [zero_add, sub_zero] at hmem
      have hlt : (0 : ℝ) < (n : ℝ) := hmem.1
      have hgt : (n : ℝ) < 1 := hmem.2
      have h1' : (0 : ℤ) < n := by exact_mod_cast hlt
      have h2' : n < 1 := by exact_mod_cast hgt
      omega
    have hsum_zero : (∑' n : ℤ, (𝓕 φ) (n : ℝ)) = 0 := by
      have hL : (∑' n : ℤ, φ (0 + (n : ℝ))) = 0 := (tsum_congr hzero).trans tsum_zero
      rw [hL] at hps
      symm
      refine hps.trans (tsum_congr fun n => ?_)
      simp
    have hsumm : Summable (fun n : ℤ => (1 : ℂ) * (𝓕 φ) (n : ℝ)) := by
      simpa using (summable_fourier_int_compact φ hc).of_norm
    rw [← hsum_zero]
    simpa using hsumm.hasSum
  obtain ⟨k, hk⟩ := ((arcAt_iff_spectrum 0 0 _).mp h_arc).2 (x - s) h1
  refine ⟨k, ?_⟩
  have h0 : x - s - 0 - (k : ℝ) = 0 := abs_nonpos_iff.mp hk
  linarith only [h0]

private def combineSeq (a b : SeqC) : SeqC :=
  fun k => if k % 2 = 0 then a (k / 2) else b (k / 2)

private lemma combineSeq_even (a b : SeqC) (n : ℤ) :
    combineSeq a b (2 * n) = a n := by
  unfold combineSeq
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  rw [ite_eq_left h1, h2]

private lemma combineSeq_odd (a b : SeqC) (n : ℤ) :
    combineSeq a b (2 * n + 1) = b n := by
  unfold combineSeq
  have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [ite_eq_right h1, h2]

private lemma doubleGap_half_combine {a b : SeqC} {H : ℝ}
    (ha : BoundedSeq a) (hb : BoundedSeq b)
    (hg : DoubleGap H (1 / 2) a b)
    (x : ℝ) (hx : x ∈ Set.Ioo (-(H / 2)) (H / 2)) :
    ¬ Wave (combineSeq a b) x := by
  intro hwx
  let ε : ℝ := min (x - (-(H / 2))) (H / 2 - x)
  have hε : 0 < ε := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  obtain ⟨ψ, hψc, hψs, hψn⟩ := hwx ε hε
  have hψH : tsupport ψ ⊆ Set.Ioo (-(H / 2)) (H / 2) := by
    refine hψs.trans (Set.Ioo_subset_Ioo ?_ ?_)
    · have : ε ≤ x - (-(H / 2)) := min_le_left _ _
      linarith only [this]
    · have : ε ≤ H / 2 - x := min_le_right _ _
      linarith only [this]
  let g : ℝ → ℂ := fun t => ψ (t / 2)
  have hg_pre : tsupport g ⊆ (fun t : ℝ => t / 2) ⁻¹' tsupport ψ := by
    have hcont : Continuous (fun t : ℝ => t / 2) := continuous_id.div_const 2
    refine closure_minimal ?_ ((isClosed_tsupport ψ).preimage hcont)
    intro t ht
    exact subset_tsupport ψ ht
  have hg_sub : tsupport g ⊆ Set.Ioo (-H) H := by
    intro t ht
    have ht' := hψH (hg_pre ht)
    exact ⟨by linarith only [ht'.1], by linarith only [ht'.2]⟩
  have hgc : HasCompactSupport g :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport g)
      (hg_sub.trans Set.Ioo_subset_Icc_self)
  have hgd : ContDiff ℝ ∞ g :=
    (ψ.smooth ⊤).comp (contDiff_id.div_const 2)
  let φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hgc hgd
  have hφ_fourier (ξ : ℝ) : (𝓕 φ) ξ = (2 : ℂ) * (𝓕 ψ) (2 * ξ) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hsub := MeasureTheory.Measure.integral_comp_mul_left (g := fun u : ℝ =>
      Complex.exp (((-2 * Real.pi * ⟪u, 2 * ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • ψ u) ((2 : ℝ)⁻¹)
    rw [inv_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsub
    have h1 : (∫ t : ℝ,
        Complex.exp (((-2 * Real.pi * ⟪t, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ t) =
        ∫ t : ℝ,
          Complex.exp (((-2 * Real.pi * ⟪(2 : ℝ)⁻¹ * t, 2 * ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            ψ ((2 : ℝ)⁻¹ * t) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      have hφt : φ t = ψ ((2 : ℝ)⁻¹ * t) := by
        change ψ (t / 2) = ψ ((2 : ℝ)⁻¹ * t)
        rw [div_eq_inv_mul]
      rw [hφt]
      congr 2
      simp only [Real.inner_apply]
      ring
    rw [h1, hsub]
    simp only [Complex.real_smul, Complex.ofReal_ofNat]
  have hgap := hg φ hgc hg_sub
  have hcomb_bdd (k : ℤ) : ‖combineSeq a b k‖ ≤ 1 := by
    unfold combineSeq
    split_ifs
    · exact ha _
    · exact hb _
  have hsumm : Summable (fun k : ℤ => combineSeq a b k * (𝓕 ψ) (k : ℝ)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_fourier_int_compact ψ hψc)
    rw [norm_mul]
    calc ‖combineSeq a b k‖ * ‖(𝓕 ψ) (k : ℝ)‖
        ≤ 1 * ‖(𝓕 ψ) (k : ℝ)‖ := mul_le_mul_of_nonneg_right (hcomb_bdd k) (norm_nonneg _)
      _ = ‖(𝓕 ψ) (k : ℝ)‖ := one_mul _
  let e : ℤ × Bool ≃ ℤ :=
    { toFun := fun p => if p.2 then 2 * p.1 + 1 else 2 * p.1
      invFun := fun k => (k / 2, decide (k % 2 ≠ 0))
      left_inv := fun ⟨n, b⟩ => by
        cases b <;> ext <;> simp <;> omega
      right_inv := fun k => by
        by_cases hk : k % 2 = 0
        · simp [hk]; omega
        · simp [hk]; omega }
  have hsum_eq : (∑' k : ℤ, combineSeq a b k * (𝓕 ψ) (k : ℝ)) = 0 := by
    rw [← e.tsum_eq]
    have hprod_sum : Summable (fun p : ℤ × Bool => combineSeq a b (e p) * (𝓕 ψ) ((e p : ℤ) : ℝ)) :=
      hsumm.comp_injective e.injective
    rw [hprod_sum.tsum_prod' (fun n => hprod_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
    have hpair (n : ℤ) :
        (∑' i : Bool, combineSeq a b (e (n, i)) * (𝓕 ψ) ((e (n, i) : ℤ) : ℝ)) =
          (2 : ℂ)⁻¹ * (a n * (𝓕 φ) (n : ℝ) + b n * (𝓕 φ) ((n : ℝ) + 1 / 2)) := by
      rw [tsum_fintype, Fintype.sum_bool]
      have heT : e (n, true) = 2 * n + 1 := rfl
      have heF : e (n, false) = 2 * n := rfl
      have h1 : ((2 * n : ℤ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      have h2 : ((2 * n + 1 : ℤ) : ℝ) = 2 * ((n : ℝ) + 1 / 2) := by push_cast; ring
      rw [heT, heF, combineSeq_odd, combineSeq_even, hφ_fourier, hφ_fourier, h1, h2]
      ring
    simp_rw [hpair]
    rw [tsum_mul_left, hgap.tsum_eq, mul_zero]
  apply hψn
  rw [← hsum_eq]
  exact hsumm.hasSum

/-- Section 4 distinct-height recovery: under `√6 ≤ u ≤ √8`, `0 < P.τ`,
`‖v₁‖ ≥ R/2`, and a reduced lift `y` off `v₁` with `c² ≤ 1 / (√3 u b)`,
we have `P.coherent y`. -/
theorem distinct_second_generator {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b)
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hτ : 0 < P.τ)
    {v₁ y : E4} (hv₁ : v₁ ∈ spectrum3 D.v b) (hv₁0 : v₁ ≠ 0)
    (hy : y ∈ spectrum3 D.v b) (hy0 : y ≠ 0)
    (hb_lo : Real.sqrt (1 - u ^ 2 / 16) / 2 ≤ ‖v₁‖)
    (hb_top : ‖v₁‖ ^ 2 ≤ 7 / 16)
    (hz0 : 0 ≤ ⟪y, v₁⟫_ℝ) (hz_hi : 2 * ⟪y, v₁⟫_ℝ ≤ ‖v₁‖ ^ 2)
    (hc_hi : ‖y‖ ^ 2 - (⟪y, v₁⟫_ℝ / ‖v₁‖) ^ 2 ≤ 1 / (Real.sqrt 3 * u * ‖v₁‖)) :
    P.coherent y := by
  have hs6_gt2 : (2 : ℝ) < Real.sqrt 6 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have hu2_ge : (2 : ℝ) ≤ u := hs6_gt2.le.trans hu1
  have hu_pos : 0 < u := by linarith only [hu2_ge]
  have hq_pos : 0 < u / 2 := half_pos hu_pos
  have hu_sq_hi : u ^ 2 ≤ 8 := by
    have h := pow_le_pow_left₀ hu_pos.le hu2 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at h
  -- Short case: `‖y‖² < 1 - u²/16` directly gives coherence.
  by_cases hy_short : ‖y‖ ^ 2 < 1 - u ^ 2 / 16
  · exact P.short_coherent hu2_ge ht hg hτ hy hy0 hy_short
  push Not at hy_short
  -- Set up `(b, z, c)` for the width estimate.
  set bv : ℝ := ‖v₁‖
  have hbv_pos : 0 < bv := norm_pos_iff.mpr hv₁0
  set zv : ℝ := ⟪y, v₁⟫_ℝ / bv
  have hzv0 : 0 ≤ zv := div_nonneg hz0 hbv_pos.le
  have hzv_hi : zv ≤ bv / 2 := by
    rw [div_le_div_iff₀ hbv_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hz_hi]
  have hcs : 0 ≤ ‖y‖ ^ 2 - zv ^ 2 := by
    have h1 := abs_real_inner_le_norm y v₁
    have h2 : ⟪y, v₁⟫_ℝ ^ 2 ≤ (‖y‖ * bv) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : zv ^ 2 ≤ ‖y‖ ^ 2 := by
      dsimp only [zv]
      rw [div_pow, div_le_iff₀ (pow_pos hbv_pos 2)]
      nlinarith only [h2]
    linarith only [h3]
  set cv : ℝ := Real.sqrt (‖y‖ ^ 2 - zv ^ 2)
  have hcv0 : 0 ≤ cv := Real.sqrt_nonneg _
  have hcv_sq : cv ^ 2 = ‖y‖ ^ 2 - zv ^ 2 := Real.sq_sqrt hcs
  have hcv_hi : cv ^ 2 ≤ 1 / (Real.sqrt 3 * u * bv) := by
    rw [hcv_sq]; exact hc_hi
  have hp_width : 1 - u ^ 2 / 16 ≤ 1 / (Real.sqrt 3 * u * bv) + bv ^ 2 / 4 := by
    have hzv_sq : zv ^ 2 ≤ bv ^ 2 / 4 := by
      have h := pow_le_pow_left₀ hzv0 hzv_hi 2
      linarith only [h]
    linarith only [hy_short, hcv_sq, hcv_hi, hzv_sq]
  have hbv_lt : bv < 46 / 100 := width_b_lt_46 hu1 hu2 hbv_pos hb_top hp_width
  obtain ⟨hh2_q4, _⟩ := width_h2_gt_q4 hu2 hbv_pos.le hbv_lt
  obtain ⟨hy_lt1, hym_lt1, _, hwidth⟩ :=
    width_essential_bound hu1 hu2 hb_lo hbv_lt hcv0 hcv_hi hzv0 hzv_hi
  have hy_norm_sq : ‖y‖ ^ 2 = cv ^ 2 + zv ^ 2 := by linarith only [hcv_sq]
  have hy_lt1' : ‖y‖ < 1 := by
    have : ‖y‖ ^ 2 < 1 ^ 2 := by linarith only [hy_lt1, hy_norm_sq]
    nlinarith only [this, norm_nonneg y]
  have hym_norm_sq : ‖y - v₁‖ ^ 2 = cv ^ 2 + (bv - zv) ^ 2 := by
    rw [norm_sub_sq_real]
    have hbz : bv * zv = ⟪y, v₁⟫_ℝ := mul_div_cancel₀ _ hbv_pos.ne'
    have h1 : ‖y‖ ^ 2 - 2 * ⟪y, v₁⟫_ℝ + bv ^ 2 = (cv ^ 2 + zv ^ 2) - 2 * (bv * zv) + bv ^ 2 := by
      rw [hy_norm_sq, hbz]
    rw [h1]; ring
  have hym_lt1' : ‖y - v₁‖ < 1 := by
    have : ‖y - v₁‖ ^ 2 < 1 ^ 2 := by linarith only [hym_lt1, hym_norm_sq]
    nlinarith only [this, norm_nonneg (y - v₁)]
  have hym_ne : y - v₁ ≠ 0 := by
    intro h
    have hy_eq : y = v₁ := sub_eq_zero.mp h
    rw [hy_eq, real_inner_self_eq_norm_sq] at hz_hi
    have : 0 < bv ^ 2 := pow_pos hbv_pos 2
    linarith only [hz_hi, this]
  have hym_mem : y - v₁ ∈ spectrum3 D.v b := by
    rw [sub_eq_add_neg]
    exact spectrum3_add hy (spectrum3_neg hv₁)
  -- `v₁` is short (`‖v₁‖² < 1 - u²/16`), so `P.phase_bound` gives its frequency `t₁`.
  have hv₁_short : ‖v₁‖ ^ 2 < 1 - u ^ 2 / 16 := by
    have h1 : bv ^ 2 < (46 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ hbv_lt hbv_pos.le two_ne_zero
    norm_num at h1
    linarith only [h1, hu_sq_hi]
  obtain ⟨β, hβ_bound, hβ_eq⟩ := P.phase_bound hu2_ge ht hg hτ hv₁ hv₁0 hv₁_short
  set t₁ : ℝ := -β / (u / 2)
  have hv₁_seq (i : Bool) (n : ℤ) : P.seq v₁ i n = P.seq v₁ i 0 * freq t₁ (n : ℂ) := hβ_eq i n
  -- Short `y - v₁` shortcut: if `‖y - v₁‖² < 1 - u²/16`, combine `y - v₁` and `v₁` directly.
  by_cases hym_short : ‖y - v₁‖ ^ 2 < 1 - u ^ 2 / 16
  · obtain ⟨_, tm, hmf, hmt⟩ := P.short_coherent hu2_ge ht hg hτ hym_mem hym_ne hym_short
    refine ⟨hy, tm + t₁, ?_, ?_⟩
    · intro n
      have h1 : P.seq y false n = P.seq (y - v₁) false n * P.seq v₁ false n := by
        rw [← P.seq_add, sub_add_cancel]
      have h0 : P.seq y false 0 = P.seq (y - v₁) false 0 * P.seq v₁ false 0 := by
        rw [← P.seq_add, sub_add_cancel]
      rw [h1, h0, hmf n, hv₁_seq false n, freq_add]
      ring
    · intro n
      have h1 : P.seq y true n = P.seq (y - v₁) true n * P.seq v₁ true n := by
        rw [← P.seq_add, sub_add_cancel]
      have h0 : P.seq y true 0 = P.seq (y - v₁) true 0 * P.seq v₁ true 0 := by
        rw [← P.seq_add, sub_add_cancel]
      rw [h1, h0, hmt n, hv₁_seq true n, freq_add]
      ring
  push Not at hym_short
  -- Now work in cycles: `Hy, Hm, H2, δ`.
  set Hy : ℝ := Real.sqrt (1 - (cv ^ 2 + zv ^ 2)) / (u / 2)
  set Hm : ℝ := Real.sqrt (1 - (cv ^ 2 + (bv - zv) ^ 2)) / (u / 2)
  set H₂ : ℝ := Real.sqrt (1 - 4 * bv ^ 2) / (u / 2)
  set δ : ℝ := P.delta
  have hδ_pos : 0 < δ := mul_pos hq_pos hτ
  have hδ_lt1 : δ < 1 := P.delta_lt hu_pos
  have hHy_le : Hy ≤ 1 / 2 := by
    rw [div_le_iff₀ hq_pos]
    have h1 : 1 - (cv ^ 2 + zv ^ 2) ≤ (u / 4) ^ 2 := by rw [← hy_norm_sq]; linarith only [hy_short]
    have h2 : Real.sqrt (1 - (cv ^ 2 + zv ^ 2)) ≤ u / 4 :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hu_pos], h1⟩
    linarith only [h2]
  have hHm_le : Hm ≤ 1 / 2 := by
    rw [div_le_iff₀ hq_pos]
    have h1 : 1 - (cv ^ 2 + (bv - zv) ^ 2) ≤ (u / 4) ^ 2 := by
      rw [← hym_norm_sq]; linarith only [hym_short]
    have h2 : Real.sqrt (1 - (cv ^ 2 + (bv - zv) ^ 2)) ≤ u / 4 :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hu_pos], h1⟩
    linarith only [h2]
  have hH₂_gt_q4 : 1 / 4 < H₂ := by
    dsimp only [H₂]
    rw [lt_div_iff₀ hq_pos]
    linarith only [hh2_q4]
  have hwidth_cyc : 1 < Hy + Hm + H₂ / 2 := by
    have h1 : 1 < (Real.sqrt (1 - (cv ^ 2 + zv ^ 2)) +
        Real.sqrt (1 - (cv ^ 2 + (bv - zv) ^ 2)) +
        (1 / 2 : ℝ) * Real.sqrt (1 - 4 * bv ^ 2)) / (u / 2) :=
      (one_lt_div hq_pos).mpr hwidth
    have h2 : (Real.sqrt (1 - (cv ^ 2 + zv ^ 2)) +
        Real.sqrt (1 - (cv ^ 2 + (bv - zv) ^ 2)) +
        (1 / 2 : ℝ) * Real.sqrt (1 - 4 * bv ^ 2)) / (u / 2) = Hy + Hm + H₂ / 2 := by
      dsimp only [Hy, Hm, H₂]; ring
    linarith only [h1, h2]
  have ht₁_lt_half : |t₁| < 1 / 2 := by
    have hrad : 1 / 2 < DoubleStack.radius u v₁ := (DoubleStack.cutoff hu2_ge hv₁_short).2.1
    have h1 : |t₁| ≤ 1 - DoubleStack.radius u v₁ := by
      dsimp only [t₁, DoubleStack.radius]
      rw [abs_div, abs_neg, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
      have h2 : (1 - Real.sqrt (1 - ‖v₁‖ ^ 2) / (u / 2)) * (u / 2) =
          u / 2 - Real.sqrt (1 - ‖v₁‖ ^ 2) := by field_simp [hq_pos.ne']
      linarith only [hβ_bound, h2]
    linarith only [h1, hrad]
  -- Phase ratio at `v₁` via `double_sign`, and `2 v₁` lower bound `H₂ / 2 ≤ |t₁|`.
  have hv₁_sign : P.seq v₁ false 0 + P.seq v₁ true 0 * freq (-δ) (t₁ : ℂ) = 0 := by
    have hrad := DoubleStack.cutoff hu2_ge hv₁_short
    have hgap := P.gap hu_pos ht hg hv₁ hv₁0 hrad.1
    exact double_sign hgap (hv₁_seq false) (hv₁_seq true) (ht₁_lt_half.trans hrad.2.1)
  have hc0_ne : P.seq v₁ false 0 ≠ 0 :=
    norm_pos_iff.mp (by rw [P.seq_unit v₁ false 0]; exact zero_lt_one)
  have hc1_ne : P.seq v₁ true 0 ≠ 0 :=
    norm_pos_iff.mp (by rw [P.seq_unit v₁ true 0]; exact zero_lt_one)
  have hratio_v₁ : P.seq v₁ true 0 * freq (-δ) (t₁ : ℂ) = -P.seq v₁ false 0 := by
    linear_combination hv₁_sign
  have hv2_norm_sq : ‖v₁ + v₁‖ ^ 2 = 4 * bv ^ 2 := by
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq]; ring
  have hv2_lt1 : ‖v₁ + v₁‖ < 1 := by
    have h1 : bv ^ 2 < (46 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ hbv_lt hbv_pos.le two_ne_zero
    have h2 : ‖v₁ + v₁‖ ^ 2 < 1 ^ 2 := by rw [hv2_norm_sq]; nlinarith only [h1]
    nlinarith only [h2, norm_nonneg (v₁ + v₁)]
  have hv2_ne : v₁ + v₁ ≠ 0 := by
    intro h
    have : ‖v₁ + v₁‖ ^ 2 = 0 := by rw [h, norm_zero, zero_pow two_ne_zero]
    rw [hv2_norm_sq] at this
    nlinarith only [this, hbv_pos]
  have hv2_gap : DoubleGap H₂ δ (P.seq (v₁ + v₁) false) (P.seq (v₁ + v₁) true) := by
    have h := P.gap hu_pos ht hg (spectrum3_add hv₁ hv₁) hv2_ne hv2_lt1
    have hrad : DoubleStack.radius u (v₁ + v₁) = H₂ := by
      rw [DoubleStack.radius, hv2_norm_sq]
    rwa [hrad] at h
  have hv2_seq (i : Bool) (k : ℤ) (n : ℤ) :
      P.seq (v₁ + v₁) i n = P.seq (v₁ + v₁) i 0 * freq (2 * t₁ + (k : ℝ)) (n : ℂ) := by
    rw [P.seq_add, P.seq_add, hv₁_seq i n, freq_add, freq_int_real, mul_one, two_mul, freq_add]
    ring
  have hv2_ratio_sq :
      P.seq (v₁ + v₁) true 0 * freq (-δ) ((2 * t₁ : ℝ) : ℂ) = P.seq (v₁ + v₁) false 0 := by
    rw [P.seq_add, P.seq_add]
    have hf2 : freq (-δ) ((2 * t₁ : ℝ) : ℂ) = freq (-δ) (t₁ : ℂ) * freq (-δ) (t₁ : ℂ) := by
      rw [show ((2 * t₁ : ℝ) : ℂ) = (t₁ : ℂ) + (t₁ : ℂ) by push_cast; ring, freq_arg_add]
    rw [hf2]
    calc P.seq v₁ true 0 * P.seq v₁ true 0 * (freq (-δ) (t₁ : ℂ) * freq (-δ) (t₁ : ℂ))
        = (P.seq v₁ true 0 * freq (-δ) (t₁ : ℂ)) * (P.seq v₁ true 0 * freq (-δ) (t₁ : ℂ)) := by ring
      _ = (-P.seq v₁ false 0) * (-P.seq v₁ false 0) := by rw [hratio_v₁]
      _ = P.seq v₁ false 0 * P.seq v₁ false 0 := by ring
  have ht₁_ge_H2 : H₂ / 2 ≤ |t₁| := by
    by_contra hlt
    push Not at hlt
    have h2lt : |2 * t₁| < H₂ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hlt]
    have hds := double_sign hv2_gap (by simpa using hv2_seq false 0) (by simpa using hv2_seq true 0) h2lt
    rw [hv2_ratio_sq] at hds
    have hnz : P.seq (v₁ + v₁) false 0 ≠ 0 :=
      norm_pos_iff.mp (by rw [P.seq_unit (v₁ + v₁) false 0]; exact zero_lt_one)
    have h2z : (2 : ℂ) * P.seq (v₁ + v₁) false 0 = 0 := by linear_combination hds
    exact (mul_ne_zero two_ne_zero hnz) h2z
  -- Gap equations for `y` and `y - v₁`.
  let A : SeqC := P.seq y false
  let B : SeqC := P.seq y true
  have hA_unit (n : ℤ) : ‖A n‖ = 1 := P.seq_unit y false n
  have hB_unit (n : ℤ) : ‖B n‖ = 1 := P.seq_unit y true n
  have hA_bdd : BoundedSeq A := fun n => (hA_unit n).le
  have hB_bdd : BoundedSeq B := fun n => (hB_unit n).le
  have hy_gap : DoubleGap Hy δ A B := by
    have h := P.gap hu_pos ht hg hy hy0 hy_lt1'
    have hrad : DoubleStack.radius u y = Hy := by rw [DoubleStack.radius, hy_norm_sq]
    rwa [hrad] at h
  have hym_gap : DoubleGap Hm δ (P.seq (y - v₁) false) (P.seq (y - v₁) true) := by
    have h := P.gap hu_pos ht hg hym_mem hym_ne hym_lt1'
    have hrad : DoubleStack.radius u (y - v₁) = Hm := by rw [DoubleStack.radius, hym_norm_sq]
    rwa [hrad] at h
  -- Split on half-stagger `δ = 1/2` vs non-half-stagger `δ ≠ 1/2`.
  by_cases hhalf : δ = 1 / 2
  · -- **CASE 2: HALF STAGGER (`δ = 1/2`)**
    rw [hhalf] at hy_gap hym_gap hratio_v₁
    let C : SeqC := combineSeq A B
    have hC_unit (k : ℤ) : ‖C k‖ = 1 := by
      dsimp only [C, combineSeq]
      split_ifs
      · exact hA_unit _
      · exact hB_unit _
    have hC_bdd : BoundedSeq C := fun k => (hC_unit k).le
    have hC_avoid1 : ∀ x ∈ Set.Ioo (-(Hy / 2)) (Hy / 2), ¬ Wave C x :=
      doubleGap_half_combine hA_bdd hB_bdd hy_gap
    -- Express `combineSeq (P.seq (y - v₁) false) (P.seq (y - v₁) true)` via `C` and `s₁ = (t₁ + 1)/2`.
    set s₁ : ℝ := (t₁ + 1) / 2
    have hC_ym (k : ℤ) :
        combineSeq (P.seq (y - v₁) false) (P.seq (y - v₁) true) k =
          (P.seq v₁ false 0)⁻¹ * (freq (-s₁) (k : ℂ) * C k) := by
      have hdiv : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
      rcases hdiv with hk | hk
      · rw [hk, combineSeq_even]
        dsimp only [C]
        rw [combineSeq_even]
        have h1 : P.seq (y - v₁) false (k / 2) * (P.seq v₁ false 0 * freq t₁ ((k / 2 : ℤ) : ℂ)) =
            A (k / 2) := by
          dsimp only [A]
          rw [← hv₁_seq false (k / 2), ← P.seq_add, sub_add_cancel]
        have hfr : freq (-s₁) ((2 * (k / 2) : ℤ) : ℂ) = freq (-t₁) ((k / 2 : ℤ) : ℂ) := by
          dsimp only [s₁]
          rw [freq, freq]
          have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((-((t₁ + 1) / 2) : ℝ) : ℂ)) *
                ((2 * (k / 2) : ℤ) : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * ((-t₁ : ℝ) : ℂ) * ((k / 2 : ℤ) : ℂ) +
              ((-(k / 2) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hfr, ← h1]
        have hfr_inv : freq (-t₁) ((k / 2 : ℤ) : ℂ) * freq t₁ ((k / 2 : ℤ) : ℂ) = 1 := by
          rw [← freq_add, neg_add_cancel]; simp [freq]
        calc P.seq (y - v₁) false (k / 2)
            = ((P.seq v₁ false 0)⁻¹ * P.seq v₁ false 0) *
                (freq (-t₁) ((k / 2 : ℤ) : ℂ) * freq t₁ ((k / 2 : ℤ) : ℂ)) *
                P.seq (y - v₁) false (k / 2) := by
                  rw [inv_mul_cancel₀ hc0_ne, hfr_inv, mul_one, one_mul]
          _ = (P.seq v₁ false 0)⁻¹ * (freq (-t₁) ((k / 2 : ℤ) : ℂ) *
                (P.seq (y - v₁) false (k / 2) * (P.seq v₁ false 0 * freq t₁ ((k / 2 : ℤ) : ℂ)))) := by
                  ring
      · rw [hk, combineSeq_odd]
        dsimp only [C]
        rw [combineSeq_odd]
        have h1 : P.seq (y - v₁) true (k / 2) * (P.seq v₁ true 0 * freq t₁ ((k / 2 : ℤ) : ℂ)) =
            B (k / 2) := by
          dsimp only [B]
          rw [← hv₁_seq true (k / 2), ← P.seq_add, sub_add_cancel]
        have hfr : freq (-s₁) ((2 * (k / 2) + 1 : ℤ) : ℂ) =
            -(freq (-(1 / 2 : ℝ)) (t₁ : ℂ) * freq (-t₁) ((k / 2 : ℤ) : ℂ)) := by
          dsimp only [s₁]
          rw [freq, freq, freq]
          have hneg : (-1 : ℂ) = Complex.exp (Real.pi * Complex.I) := by
            rw [Complex.exp_pi_mul_I]
          have hmul_neg : -(Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 2 : ℝ) : ℝ) : ℂ) * (t₁ : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-t₁ : ℝ) : ℂ) * ((k / 2 : ℤ) : ℂ))) =
              Complex.exp ((Real.pi : ℂ) * Complex.I +
                (2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 2 : ℝ) : ℝ) : ℂ) * (t₁ : ℂ) +
                  2 * (Real.pi : ℂ) * Complex.I * ((-t₁ : ℝ) : ℂ) * ((k / 2 : ℤ) : ℂ))) := by
            rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
          rw [hmul_neg]
          have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((-((t₁ + 1) / 2) : ℝ) : ℂ)) *
                ((2 * (k / 2) + 1 : ℤ) : ℂ) =
              ((Real.pi : ℂ) * Complex.I +
                (2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 2 : ℝ) : ℝ) : ℂ) * (t₁ : ℂ) +
                  2 * (Real.pi : ℂ) * Complex.I * ((-t₁ : ℝ) : ℂ) * ((k / 2 : ℤ) : ℂ))) +
              ((-(k / 2 + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hfr, ← h1]
        have hfr_inv : freq (-t₁) ((k / 2 : ℤ) : ℂ) * freq t₁ ((k / 2 : ℤ) : ℂ) = 1 := by
          rw [← freq_add, neg_add_cancel]; simp [freq]
        calc P.seq (y - v₁) true (k / 2)
            = ((P.seq v₁ false 0)⁻¹ * (-(P.seq v₁ true 0 * freq (-(1 / 2 : ℝ)) (t₁ : ℂ)))) *
                (freq (-t₁) ((k / 2 : ℤ) : ℂ) * freq t₁ ((k / 2 : ℤ) : ℂ)) *
                P.seq (y - v₁) true (k / 2) := by
                  rw [hratio_v₁, neg_neg, inv_mul_cancel₀ hc0_ne, hfr_inv, mul_one, one_mul]
          _ = (P.seq v₁ false 0)⁻¹ *
                (-(freq (-(1 / 2 : ℝ)) (t₁ : ℂ) * freq (-t₁) ((k / 2 : ℤ) : ℂ)) *
                  (P.seq (y - v₁) true (k / 2) * (P.seq v₁ true 0 * freq t₁ ((k / 2 : ℤ) : ℂ)))) := by
                  ring
    have hC_avoid2 : ∀ x ∈ Set.Ioo (s₁ - Hm / 2) (s₁ + Hm / 2), ¬ Wave C x := by
      intro x hx hwx
      have h1 : Wave (combineSeq (P.seq (y - v₁) false) (P.seq (y - v₁) true)) (x + (-s₁)) := by
        have hmod := wave_mod (r := -s₁) hwx
        have hsc := wave_scale (inv_ne_zero hc0_ne) hmod
        convert hsc using 1
        funext k
        exact hC_ym k
      exact doubleGap_half_combine (fun n => (P.seq_unit _ false n).le)
        (fun n => (P.seq_unit _ true n).le) hym_gap (x + (-s₁))
        ⟨by linarith only [hx.1], by linarith only [hx.2]⟩ h1
    -- Confine `Wave C` to a single arc of radius `< 1/4`.
    have hH₂_lt1 : H₂ < 1 := by
      dsimp only [H₂]
      rw [div_lt_one hq_pos]
      have hs1 : Real.sqrt (1 - 4 * bv ^ 2) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith only [sq_nonneg bv]⟩
      have hq_gt1 : 1 < u / 2 := by
        have h2 : (2 : ℝ) < Real.sqrt 6 := hs6_gt2
        linarith only [hu1, h2]
      linarith only [hs1, hq_gt1]
    have hHyHm_gt_half : 1 / 2 < Hy + Hm := by
      linarith only [hwidth_cyc, hH₂_lt1]
    have hC_pure : pure C := by
      rcases le_or_gt 0 t₁ with ht_pos | ht_neg
      · have ht_ge : H₂ / 2 ≤ t₁ := by rwa [abs_of_nonneg ht_pos] at ht₁_ge_H2
        have ht_lt : t₁ < 1 / 2 := (abs_lt.mp ht₁_lt_half).2
        let lo : ℝ := Hy / 2
        let hi : ℝ := s₁ - Hm / 2
        let c : ℝ := (lo + hi) / 2
        let d : ℝ := (hi - lo) / 2
        have hd_lt : d < 1 / 4 := by
          dsimp only [d, lo, hi, s₁]
          linarith only [ht_lt, hHyHm_gt_half]
        have hC_arc : ArcAt c d C := by
          refine ⟨hC_bdd, ?_⟩
          intro x hx hwx
          have h1 : hi < x := by dsimp only [c, d] at hx; linarith only [hx.1]
          have h2 : x < lo + 1 := by dsimp only [c, d] at hx; linarith only [hx.2]
          by_cases hxmid : x < s₁ + Hm / 2
          · exact hC_avoid2 x ⟨h1, hxmid⟩ hwx
          · push Not at hxmid
            have hx_lo : 1 - Hy / 2 < x := by
              dsimp only [s₁] at hxmid
              linarith only [hxmid, ht_ge, hwidth_cyc]
            have hsh := wave_int_shift (-1 : ℤ) hwx
            rw [Int.cast_neg, Int.cast_one] at hsh
            exact hC_avoid1 (x + -1) ⟨by linarith only [hx_lo], by dsimp only [lo] at h2; linarith only [h2]⟩ hsh
        exact ArcAt.character c d C hC_arc hd_lt hC_unit
      · have ht_ge : H₂ / 2 ≤ -t₁ := by rwa [abs_of_neg ht_neg] at ht₁_ge_H2
        have ht_gt : -(1 / 2) < t₁ := (abs_lt.mp ht₁_lt_half).1
        let lo : ℝ := s₁ + Hm / 2
        let hi : ℝ := 1 - Hy / 2
        let c : ℝ := (lo + hi) / 2
        let d : ℝ := (hi - lo) / 2
        have hd_lt : d < 1 / 4 := by
          dsimp only [d, lo, hi, s₁]
          linarith only [ht_gt, hHyHm_gt_half]
        have hC_arc : ArcAt c d C := by
          refine ⟨hC_bdd, ?_⟩
          intro x hx hwx
          have h1 : hi < x := by dsimp only [c, d] at hx; linarith only [hx.1]
          have h2 : x < lo + 1 := by dsimp only [c, d] at hx; linarith only [hx.2]
          by_cases hxmid : x < 1 + Hy / 2
          · have hsh := wave_int_shift (-1 : ℤ) hwx
            rw [Int.cast_neg, Int.cast_one] at hsh
            exact hC_avoid1 (x + -1) ⟨by dsimp only [hi] at h1; linarith only [h1], by linarith only [hxmid]⟩ hsh
          · push Not at hxmid
            have hx_lo : s₁ + 1 - Hm / 2 < x := by
              dsimp only [s₁]
              linarith only [hxmid, ht_ge, hwidth_cyc]
            have hsh := wave_int_shift (-1 : ℤ) hwx
            rw [Int.cast_neg, Int.cast_one] at hsh
            exact hC_avoid2 (x + -1) ⟨by linarith only [hx_lo], by dsimp only [lo] at h2; linarith only [h2]⟩ hsh
        exact ArcAt.character c d C hC_arc hd_lt hC_unit
    obtain ⟨sc, hsc⟩ := hC_pure
    refine ⟨hy, 2 * sc, ?_, ?_⟩
    · intro n
      change A n = A 0 * freq (2 * sc) (n : ℂ)
      have h1 := hsc (2 * n)
      dsimp only [C] at h1
      rw [combineSeq_even, show (0 : ℤ) = 2 * 0 by rfl, combineSeq_even] at h1
      rw [h1]
      congr 1
      rw [freq, freq]
      congr 1; push_cast; ring
    · intro n
      change B n = B 0 * freq (2 * sc) (n : ℂ)
      have h1 : B n = A 0 * freq sc ((2 * n + 1 : ℤ) : ℂ) := by
        have h := hsc (2 * n + 1)
        have hC0 : C 0 = A 0 := by simpa [C] using combineSeq_even A B 0
        have hCn : C (2 * n + 1) = B n := combineSeq_odd A B n
        rwa [hC0, hCn] at h
      have h0 : B 0 = A 0 * freq sc ((1 : ℤ) : ℂ) := by
        have h := hsc 1
        have hC0 : C 0 = A 0 := by simpa [C] using combineSeq_even A B 0
        have hC1 : C 1 = B 0 := by simpa [C] using combineSeq_odd A B 0
        rwa [hC0, hC1] at h
      rw [h1, h0, mul_assoc]
      congr 1
      rw [freq, freq, freq, ← Complex.exp_add]
      congr 1; push_cast; ring
  · -- **CASE 1: NON-HALF STAGGER (`δ ≠ 1/2`)**
    have hfreq_pm_ne_neg1 (k : ℤ) (hk : k = -1 ∨ k = 0 ∨ k = 1) :
        freq (-(k : ℝ)) (δ : ℂ) ≠ -1 := by
      rcases hk with rfl | rfl | rfl
      · intro heq
        have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((δ - 1 / 2 : ℝ) : ℂ)) = 1 := by
          rw [freq] at heq
          have hpi : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
            rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
          have hsub : 2 * (Real.pi : ℂ) * Complex.I * ((δ - 1 / 2 : ℝ) : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * ((-((-1 : ℤ) : ℝ) : ℝ) : ℂ) * (δ : ℂ) +
                (-((Real.pi : ℂ) * Complex.I)) := by
            push_cast; ring
          rw [hsub, Complex.exp_add, heq, hpi]; norm_num
        obtain ⟨m, hm⟩ := (exp_two_pi_I_mul_real_eq_one_iff (δ - 1 / 2)).mp h1
        have hlo : (-1 : ℝ) < (m : ℝ) := by linarith only [hδ_pos, hm]
        have hhi : (m : ℝ) < 1 := by linarith only [hδ_lt1, hm]
        have hm0 : m = 0 := by
          have : (-1 : ℤ) < m := by exact_mod_cast hlo
          have : m < 1 := by exact_mod_cast hhi
          omega
        rw [hm0, Int.cast_zero] at hm
        exact hhalf (by linarith only [hm])
      · rw [Int.cast_zero, neg_zero]
        simp [freq]
        norm_num
      · intro heq
        have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(δ - 1 / 2) : ℝ) : ℂ)) = 1 := by
          rw [freq] at heq
          have hsub : 2 * (Real.pi : ℂ) * Complex.I * ((-(δ - 1 / 2) : ℝ) : ℂ) =
              2 * (Real.pi : ℂ) * Complex.I * ((-((1 : ℤ) : ℝ) : ℝ) : ℂ) * (δ : ℂ) +
                ((Real.pi : ℂ) * Complex.I) := by
            push_cast; ring
          rw [hsub, Complex.exp_add, heq, Complex.exp_pi_mul_I]; norm_num
        obtain ⟨m, hm⟩ := (exp_two_pi_I_mul_real_eq_one_iff (-(δ - 1 / 2))).mp h1
        have hlo : (-1 : ℝ) < (m : ℝ) := by linarith only [hδ_lt1, hm]
        have hhi : (m : ℝ) < 1 := by linarith only [hδ_pos, hm]
        have hm0 : m = 0 := by
          have : (-1 : ℤ) < m := by exact_mod_cast hlo
          have : m < 1 := by exact_mod_cast hhi
          omega
        rw [hm0, Int.cast_zero] at hm
        exact hhalf (by linarith only [hm])
    -- Adjacent lifts of `2 v₁` give `|t₁| ≤ (1 - H₂) / 2`.
    have ht₁_le_hi : |t₁| ≤ (1 - H₂) / 2 := by
      have hadj (k : ℤ) (hk : k = -1 ∨ k = 1) : H₂ ≤ |2 * t₁ + (k : ℝ)| := by
        by_contra hlt
        push Not at hlt
        have hds := double_sign hv2_gap (hv2_seq false k) (hv2_seq true k) hlt
        have hf : freq (-δ) ((2 * t₁ + (k : ℝ) : ℝ) : ℂ) =
            freq (-δ) ((2 * t₁ : ℝ) : ℂ) * freq (-(k : ℝ)) (δ : ℂ) := by
          rw [Complex.ofReal_add, freq_arg_add]
          congr 1
          rw [freq, freq]; congr 1; push_cast; ring
        rw [hf, ← mul_assoc, hv2_ratio_sq] at hds
        have hnz : P.seq (v₁ + v₁) false 0 ≠ 0 :=
          norm_pos_iff.mp (by rw [P.seq_unit (v₁ + v₁) false 0]; exact zero_lt_one)
        have hfac : P.seq (v₁ + v₁) false 0 * (1 + freq (-(k : ℝ)) (δ : ℂ)) = 0 := by
          linear_combination hds
        have h0 := (mul_eq_zero.mp hfac).resolve_left hnz
        have hneg1 : freq (-(k : ℝ)) (δ : ℂ) = -1 := by linear_combination h0
        exact hfreq_pm_ne_neg1 k (hk.elim Or.inl (fun h => Or.inr (Or.inr h))) hneg1
      have h1 := hadj (-1) (Or.inl rfl)
      have h2 := hadj 1 (Or.inr rfl)
      rw [Int.cast_neg, Int.cast_one] at h1
      rw [Int.cast_one] at h2
      have hlo := (abs_lt.mp ht₁_lt_half).1
      have hhi := (abs_lt.mp ht₁_lt_half).2
      rw [abs_of_nonpos (by linarith only [hhi])] at h1
      rw [abs_of_nonneg (by linarith only [hlo])] at h2
      exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
    -- Translated gap equation for `y - v₁` at any `k : ℤ`.
    have hym_gap_k (k : ℤ) (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ)
        (hs : tsupport φ ⊆ Set.Ioo (t₁ + (k : ℝ) - Hm) (t₁ + (k : ℝ) + Hm)) :
        HasSum (fun n : ℤ =>
          A n * (𝓕 φ) (n : ℝ) + (-freq (k : ℝ) (δ : ℂ)) * B n * (𝓕 φ) ((n : ℝ) + δ)) 0 := by
      have htr := doubleGap_translate_freq (t₁ + (k : ℝ)) hym_gap φ hc hs
      have hsc := htr.const_smul (P.seq v₁ false 0)
      rw [smul_zero] at hsc
      refine hsc.congr_fun fun n => ?_
      change A n * (𝓕 φ) (n : ℝ) + (-freq (k : ℝ) (δ : ℂ)) * B n * (𝓕 φ) ((n : ℝ) + δ) =
        P.seq v₁ false 0 *
          (freq (t₁ + (k : ℝ)) (n : ℂ) * P.seq (y - v₁) false n * (𝓕 φ) (n : ℝ) +
           freq (t₁ + (k : ℝ)) (δ : ℂ) * (freq (t₁ + (k : ℝ)) (n : ℂ) * P.seq (y - v₁) true n) *
            (𝓕 φ) ((n : ℝ) + δ))
      symm
      have hfrn : freq (t₁ + (k : ℝ)) (n : ℂ) = freq t₁ (n : ℂ) := by
        rw [freq_add, freq_int_real, mul_one]
      have hAn : P.seq v₁ false 0 * (freq t₁ (n : ℂ) * P.seq (y - v₁) false n) = A n := by
        dsimp only [A]
        calc P.seq v₁ false 0 * (freq t₁ (n : ℂ) * P.seq (y - v₁) false n)
            = P.seq (y - v₁) false n * (P.seq v₁ false 0 * freq t₁ (n : ℂ)) := by ring
          _ = P.seq (y - v₁) false n * P.seq v₁ false n := by rw [hv₁_seq false n]
          _ = P.seq y false n := by rw [← P.seq_add, sub_add_cancel]
      have hBn : P.seq v₁ true 0 * (freq t₁ (n : ℂ) * P.seq (y - v₁) true n) = B n := by
        dsimp only [B]
        calc P.seq v₁ true 0 * (freq t₁ (n : ℂ) * P.seq (y - v₁) true n)
            = P.seq (y - v₁) true n * (P.seq v₁ true 0 * freq t₁ (n : ℂ)) := by ring
          _ = P.seq (y - v₁) true n * P.seq v₁ true n := by rw [hv₁_seq true n]
          _ = P.seq y true n := by rw [← P.seq_add, sub_add_cancel]
      have hcoeff : P.seq v₁ false 0 * freq (t₁ + (k : ℝ)) (δ : ℂ) =
          (-freq (k : ℝ) (δ : ℂ)) * P.seq v₁ true 0 := by
        have h1 : P.seq v₁ false 0 = -(P.seq v₁ true 0 * freq (-δ) (t₁ : ℂ)) := by
          linear_combination hratio_v₁
        have hcancel : freq (-δ) (t₁ : ℂ) * freq t₁ (δ : ℂ) = 1 := by
          rw [freq, freq, ← Complex.exp_add]
          have h0 : 2 * (Real.pi : ℂ) * Complex.I * ((-δ : ℝ) : ℂ) * (t₁ : ℂ) +
              2 * (Real.pi : ℂ) * Complex.I * (t₁ : ℂ) * (δ : ℂ) = 0 := by
            push_cast; ring
          rw [h0, Complex.exp_zero]
        rw [h1, freq_add]
        calc -(P.seq v₁ true 0 * freq (-δ) (t₁ : ℂ)) * (freq t₁ (δ : ℂ) * freq (k : ℝ) (δ : ℂ))
            = -((freq (-δ) (t₁ : ℂ) * freq t₁ (δ : ℂ)) * freq (k : ℝ) (δ : ℂ) * P.seq v₁ true 0) := by
              ring
          _ = (-freq (k : ℝ) (δ : ℂ)) * P.seq v₁ true 0 := by rw [hcancel, one_mul]; ring
      rw [hfrn, mul_add]
      congr 1
      · rw [← mul_assoc, ← mul_assoc, mul_assoc (P.seq v₁ false 0), hAn]
      · calc P.seq v₁ false 0 * (freq (t₁ + (k : ℝ)) (δ : ℂ) *
              (freq t₁ (n : ℂ) * P.seq (y - v₁) true n) * (𝓕 φ) ((n : ℝ) + δ))
            = (P.seq v₁ false 0 * freq (t₁ + (k : ℝ)) (δ : ℂ)) *
                (freq t₁ (n : ℂ) * P.seq (y - v₁) true n) * (𝓕 φ) ((n : ℝ) + δ) := by ring
          _ = (-freq (k : ℝ) (δ : ℂ)) * (P.seq v₁ true 0 *
                (freq t₁ (n : ℂ) * P.seq (y - v₁) true n)) * (𝓕 φ) ((n : ℝ) + δ) := by
                rw [hcoeff]; ring
          _ = (-freq (k : ℝ) (δ : ℂ)) * B n * (𝓕 φ) ((n : ℝ) + δ) := by rw [hBn]
    -- Show that outside both closed arcs, neither `A` nor `B` has wave support.
    set α : ℝ := 1 / 2 - Hy
    set γ : ℝ := 1 / 2 - Hm
    have hα : 0 ≤ α := sub_nonneg.mpr hHy_le
    have hγ : 0 ≤ γ := sub_nonneg.mpr hHm_le
    have hαγ_lt_t1 : α + γ < |t₁| := by
      dsimp only [α, γ]
      linarith only [hwidth_cyc, ht₁_ge_H2]
    have hαγ_t1_lt_half : α + γ + |t₁| < 1 / 2 := by
      dsimp only [α, γ]
      linarith only [hwidth_cyc, ht₁_le_hi]
    have hno_both (x : ℝ) (m₁ m₂ : ℤ)
        (h1 : |x - (m₁ : ℝ)| < Hy) (h2 : |x - t₁ - (m₂ : ℝ)| < Hm) :
        ¬ Wave A x ∧ ¬ Wave B x := by
      set x' : ℝ := x - (m₁ : ℝ)
      set k : ℤ := m₂ - m₁
      have hx'1 : |x'| < Hy := h1
      have hx'2 : |x' - (t₁ + (k : ℝ))| < Hm := by
        have heq : x' - (t₁ + (k : ℝ)) = x - t₁ - (m₂ : ℝ) := by
          dsimp only [x', k]; push_cast; ring
        rwa [heq]
      have hk_abs : |(k : ℝ)| < 3 / 2 := by
        have htri : (k : ℝ) = x' - (x' - (t₁ + (k : ℝ))) - t₁ := by ring
        rw [htri]
        have h1' := abs_sub x' (x' - (t₁ + (k : ℝ)))
        have h2' := abs_sub (x' - (x' - (t₁ + (k : ℝ)))) t₁
        linarith only [h1', h2', hx'1, hx'2, hHy_le, hHm_le, ht₁_lt_half]
      have hk_mem : k = -1 ∨ k = 0 ∨ k = 1 := by
        have hlo : (-2 : ℝ) < (k : ℝ) := by linarith only [(abs_lt.mp hk_abs).1]
        have hhi : (k : ℝ) < 2 := by linarith only [(abs_lt.mp hk_abs).2]
        have hlo' : (-2 : ℤ) < k := by exact_mod_cast hlo
        have hhi' : k < 2 := by exact_mod_cast hhi
        omega
      let ε : ℝ := min (Hy - |x'|) (Hm - |x' - (t₁ + (k : ℝ))|)
      have hε : 0 < ε := lt_min (sub_pos.mpr hx'1) (sub_pos.mpr hx'2)
      have hε1 : ε ≤ Hy - |x'| := min_le_left _ _
      have hε2 : ε ≤ Hm - |x' - (t₁ + (k : ℝ))| := min_le_right _ _
      have hne_c : (1 : ℂ) ≠ -freq (k : ℝ) (δ : ℂ) := by
        intro heq
        have hneg_mem : -k = -1 ∨ -k = 0 ∨ -k = 1 := by omega
        have h1 := hfreq_pm_ne_neg1 (-k) hneg_mem
        rw [Int.cast_neg, neg_neg] at h1
        exact h1 (by linear_combination heq)
      have hpair := no_wave_of_two_local_gaps (a := A) (b := B) (δ := δ) (t := x') (ε := ε) hε hne_c
        (fun φ hc hs => by
          have hs' : tsupport φ ⊆ Set.Ioo (-Hy) Hy :=
            hs.trans (Set.Ioo_subset_Ioo
              (by linarith only [hε1, neg_le_abs x'])
              (by linarith only [hε1, le_abs_self x']))
          simpa using hy_gap φ hc hs')
        (fun φ hc hs => by
          have hs' : tsupport φ ⊆ Set.Ioo (t₁ + (k : ℝ) - Hm) (t₁ + (k : ℝ) + Hm) :=
            hs.trans (Set.Ioo_subset_Ioo
              (by linarith only [hε2, neg_le_abs (x' - (t₁ + (k : ℝ)))])
              (by linarith only [hε2, le_abs_self (x' - (t₁ + (k : ℝ)))]))
          exact hym_gap_k k φ hc hs')
      constructor
      · intro hwa
        have hwa' := wave_int_shift (-m₁) hwa
        rw [Int.cast_neg, show x + -(m₁ : ℝ) = x' by dsimp only [x']; ring] at hwa'
        exact hpair.1 hwa'
      · intro hwb
        have hwb' := wave_int_shift (-m₁) hwb
        rw [Int.cast_neg, show x + -(m₁ : ℝ) = x' by dsimp only [x']; ring] at hwb'
        exact hpair.2 hwb'
    -- Both `A` and `B` have spectra inside a common arc of radius `< 1/4`.
    have hAB_pure : pure A ∧ pure B := by
      rcases le_or_gt 0 t₁ with ht_pos | ht_neg
      · have habs_eq : |t₁| = t₁ := abs_of_nonneg ht_pos
        let lo : ℝ := 1 / 2 - α
        let hi : ℝ := 1 / 2 + t₁ + γ
        let c : ℝ := (lo + hi) / 2
        let d : ℝ := (hi - lo) / 2
        have hd_lt : d < 1 / 4 := by
          dsimp only [d, lo, hi]
          linarith only [hαγ_t1_lt_half, habs_eq]
        have houtside (x : ℝ) (hx : x ∈ Set.Ioo (c + d) (c + 1 - d)) :
            ¬ Wave A x ∧ ¬ Wave B x := by
          have h1 : hi < x := by dsimp only [c, d] at hx; linarith only [hx.1]
          have h2 : x < lo + 1 := by dsimp only [c, d] at hx; linarith only [hx.2]
          refine hno_both x 1 1 ?_ ?_
          · rw [Int.cast_one]
            exact abs_lt.mpr ⟨by dsimp only [hi] at h1; dsimp only [α, γ] at h1 hα hγ hαγ_lt_t1; linarith only [h1, hγ, hαγ_lt_t1, habs_eq],
                              by dsimp only [lo] at h2; dsimp only [α] at h2; linarith only [h2]⟩
          · rw [Int.cast_one]
            exact abs_lt.mpr ⟨by dsimp only [hi] at h1; dsimp only [γ] at h1; linarith only [h1],
                              by dsimp only [lo] at h2; dsimp only [α, γ] at h2 hα hαγ_lt_t1; linarith only [h2, hα, hαγ_lt_t1, habs_eq]⟩
        exact ⟨ArcAt.character c d A ⟨hA_bdd, fun x hx => (houtside x hx).1⟩ hd_lt hA_unit,
               ArcAt.character c d B ⟨hB_bdd, fun x hx => (houtside x hx).2⟩ hd_lt hB_unit⟩
      · have habs_eq : |t₁| = -t₁ := abs_of_neg ht_neg
        let lo : ℝ := 1 / 2 + t₁ - γ
        let hi : ℝ := 1 / 2 + α
        let c : ℝ := (lo + hi) / 2
        let d : ℝ := (hi - lo) / 2
        have hd_lt : d < 1 / 4 := by
          dsimp only [d, lo, hi]
          linarith only [hαγ_t1_lt_half, habs_eq]
        have houtside (x : ℝ) (hx : x ∈ Set.Ioo (c + d) (c + 1 - d)) :
            ¬ Wave A x ∧ ¬ Wave B x := by
          have h1 : hi < x := by dsimp only [c, d] at hx; linarith only [hx.1]
          have h2 : x < lo + 1 := by dsimp only [c, d] at hx; linarith only [hx.2]
          refine hno_both x 1 1 ?_ ?_
          · rw [Int.cast_one]
            exact abs_lt.mpr ⟨by dsimp only [hi] at h1; dsimp only [α] at h1; linarith only [h1],
                              by dsimp only [lo] at h2; dsimp only [α, γ] at h2 hγ hαγ_lt_t1; linarith only [h2, hγ, hαγ_lt_t1, habs_eq]⟩
          · rw [Int.cast_one]
            exact abs_lt.mpr ⟨by dsimp only [hi] at h1; dsimp only [α, γ] at h1 hα hαγ_lt_t1; linarith only [h1, hα, hαγ_lt_t1, habs_eq],
                              by dsimp only [lo] at h2; dsimp only [γ] at h2; linarith only [h2]⟩
        exact ⟨ArcAt.character c d A ⟨hA_bdd, fun x hx => (houtside x hx).1⟩ hd_lt hA_unit,
               ArcAt.character c d B ⟨hB_bdd, fun x hx => (houtside x hx).2⟩ hd_lt hB_unit⟩
    obtain ⟨⟨sA, hsA⟩, ⟨sB, hsB⟩⟩ := hAB_pure
    -- Show `sA - sB ∈ ℤ`: every point is outside at least one of the two disjoint arcs.
    have hA0_ne : A 0 ≠ 0 := norm_pos_iff.mp (by rw [hA_unit 0]; exact zero_lt_one)
    have hB0_ne : B 0 ≠ 0 := norm_pos_iff.mp (by rw [hB_unit 0]; exact zero_lt_one)
    have hsame_mod : ∃ m : ℤ, sB - sA = (m : ℝ) := by
      by_contra hdiff
      push Not at hdiff
      -- Distance from `sA` to `sB + ℤ` is positive.
      let mB : ℤ := ⌊sA - sB⌋
      have hloB : (mB : ℝ) ≤ sA - sB := Int.floor_le (sA - sB)
      have hhiB : sA - sB < (mB : ℝ) + 1 := Int.lt_floor_add_one (sA - sB)
      have hne1 : sA - sB ≠ (mB : ℝ) := fun heq => hdiff (-mB) (by push_cast; linarith only [heq])
      have hgt1 : (mB : ℝ) < sA - sB := lt_of_le_of_ne hloB hne1.symm
      let δB : ℝ := min (sA - sB - (mB : ℝ)) ((mB : ℝ) + 1 - (sA - sB))
      have hδB : 0 < δB := lt_min (sub_pos.mpr hgt1) (sub_pos.mpr hhiB)
      have hnoB_near (z : ℝ) (hz : |z - sA| < δB) : ¬ Wave B z := by
        intro hwb
        obtain ⟨j, hj⟩ := pure_wave_iff hsB hB0_ne z hwb
        have h1 : (mB : ℝ) < (j : ℝ) := by
          have : δB ≤ sA - sB - (mB : ℝ) := min_le_left _ _
          linarith only [(abs_lt.mp hz).1, hj, this]
        have h2 : (j : ℝ) < (mB : ℝ) + 1 := by
          have : δB ≤ (mB : ℝ) + 1 - (sA - sB) := min_le_right _ _
          linarith only [(abs_lt.mp hz).2, hj, this]
        have hj1 : mB < j := by exact_mod_cast h1
        have hj2 : j < mB + 1 := by exact_mod_cast h2
        omega
      -- Show `sA` is outside at least one of the two closed arcs.
      have houtside_one : (∃ m₁ : ℤ, |sA - (m₁ : ℝ)| < Hy) ∨ (∃ m₂ : ℤ, |sA - t₁ - (m₂ : ℝ)| < Hm) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨h1, h2⟩ := hboth
        -- Pick integer `k₁` closest to `sA - 1/2` and `k₂` closest to `sA - t₁ - 1/2`.
        let k₁ : ℤ := ⌊sA⌋
        have hlo1 : (k₁ : ℝ) ≤ sA := Int.floor_le sA
        have hhi1 : sA < (k₁ : ℝ) + 1 := Int.lt_floor_add_one sA
        have h1a := h1 k₁
        have h1b := h1 (k₁ + 1)
        rw [abs_of_nonneg (sub_nonneg.mpr hlo1)] at h1a
        rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith only [hhi1])] at h1b
        have hsA_arc1 : |sA - (k₁ : ℝ) - 1 / 2| ≤ α :=
          abs_le.mpr ⟨by dsimp only [α]; linarith only [h1a], by dsimp only [α]; linarith only [h1b]⟩
        let k₂ : ℤ := ⌊sA - t₁⌋
        have hlo2 : (k₂ : ℝ) ≤ sA - t₁ := Int.floor_le (sA - t₁)
        have hhi2 : sA - t₁ < (k₂ : ℝ) + 1 := Int.lt_floor_add_one (sA - t₁)
        have h2a := h2 k₂
        have h2b := h2 (k₂ + 1)
        rw [abs_of_nonneg (sub_nonneg.mpr hlo2)] at h2a
        rw [Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith only [hhi2])] at h2b
        have hsA_arc2 : |sA - t₁ - (k₂ : ℝ) - 1 / 2| ≤ γ :=
          abs_le.mpr ⟨by dsimp only [γ]; linarith only [h2a], by dsimp only [γ]; linarith only [h2b]⟩
        have hsum_dist : |t₁ + ((k₂ - k₁ : ℤ) : ℝ)| ≤ α + γ := by
          have heq : t₁ + ((k₂ - k₁ : ℤ) : ℝ) =
              (sA - (k₁ : ℝ) - 1 / 2) - (sA - t₁ - (k₂ : ℝ) - 1 / 2) := by
            push_cast; ring
          rw [heq]
          exact (abs_sub _ _).trans (add_le_add hsA_arc1 hsA_arc2)
        set j : ℤ := k₂ - k₁
        rcases eq_or_ne j 0 with hj0 | hjne
        · rw [hj0, Int.cast_zero, add_zero] at hsum_dist
          linarith only [hsum_dist, hαγ_lt_t1]
        · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hjne
          have hrev : |(j : ℝ)| - |t₁| ≤ |t₁ + (j : ℝ)| := by
            have := abs_sub_abs_le_abs_sub (j : ℝ) (-t₁)
            simpa [add_comm, sub_neg_eq_add] using this
          linarith only [hj1, hrev, hsum_dist, hαγ_t1_lt_half]
      rcases houtside_one with ⟨m₁, hm₁⟩ | ⟨m₂, hm₂⟩
      · set x' : ℝ := sA - (m₁ : ℝ)
        let ε : ℝ := min (Hy - |x'|) δB
        have hε : 0 < ε := lt_min (sub_pos.mpr hm₁) hδB
        have hε1 : ε ≤ Hy - |x'| := min_le_left _ _
        have hε2 : ε ≤ δB := min_le_right _ _
        have hnotA := wave_of_local_gap (a := A) (b := B) (δ := δ) (t := x') (ε := ε) (c := 1) hε
          (fun φ hc hs => by
            have hs' : tsupport φ ⊆ Set.Ioo (-Hy) Hy :=
              hs.trans (Set.Ioo_subset_Ioo
                (by linarith only [hε1, neg_le_abs x'])
                (by linarith only [hε1, le_abs_self x']))
            simpa using hy_gap φ hc hs')
          (fun z hz hwb => by
            have hwb' := wave_int_shift m₁ hwb
            refine hnoB_near (z + (m₁ : ℝ)) ?_ hwb'
            have : z + (m₁ : ℝ) - sA = z - x' := by dsimp only [x']; ring
            rw [this]
            exact abs_lt.mpr ⟨by linarith only [hz.1, hε2], by linarith only [hz.2, hε2]⟩)
        have hwa' := wave_int_shift (-m₁) (wave_mode hA0_ne hsA)
        rw [Int.cast_neg, show sA + -(m₁ : ℝ) = x' by dsimp only [x']; ring] at hwa'
        exact hnotA hwa'
      · let ε : ℝ := min (Hm - |sA - (t₁ + (m₂ : ℝ))|) δB
        have hε : 0 < ε := by
          refine lt_min (sub_pos.mpr ?_) hδB
          simpa [sub_add_eq_sub_sub] using hm₂
        have hε1 : ε ≤ Hm - |sA - (t₁ + (m₂ : ℝ))| := min_le_left _ _
        have hε2 : ε ≤ δB := min_le_right _ _
        have hnotA := wave_of_local_gap (a := A) (b := B) (δ := δ) (t := sA) (ε := ε)
          (c := -freq (m₂ : ℝ) (δ : ℂ)) hε
          (fun φ hc hs => by
            have hs' : tsupport φ ⊆ Set.Ioo (t₁ + (m₂ : ℝ) - Hm) (t₁ + (m₂ : ℝ) + Hm) :=
              hs.trans (Set.Ioo_subset_Ioo
                (by linarith only [hε1, neg_le_abs (sA - (t₁ + (m₂ : ℝ)))])
                (by linarith only [hε1, le_abs_self (sA - (t₁ + (m₂ : ℝ)))]))
            exact hym_gap_k m₂ φ hc hs')
          (fun z hz hwb =>
            hnoB_near z (abs_lt.mpr ⟨by linarith only [hz.1, hε2], by linarith only [hz.2, hε2]⟩) hwb)
        exact hnotA (wave_mode hA0_ne hsA)
    obtain ⟨m, hm⟩ := hsame_mod
    refine ⟨hy, sA, hsA, fun n => ?_⟩
    change B n = B 0 * freq sA (n : ℂ)
    rw [hsB n, show sB = sA + (m : ℝ) by linarith only [hm], freq_add, freq_int_real, mul_one]

end HeightTransforms.Section4
