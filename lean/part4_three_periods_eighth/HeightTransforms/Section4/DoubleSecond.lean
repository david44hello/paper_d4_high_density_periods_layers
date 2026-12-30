-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section4.WidthEstimate
public import FourierGaps.DoublePhase
public import FourierGaps.ArbitraryArc
public import FourierGaps.LowerLabel
public import FourierGaps.FinalFrame

/-!
# Section 4: Second generator recovery for double heights (`P.τ = 0`)

When `P.τ = 0`, `X = P.seq v₁ false` satisfies `P.seq v₁ true = -X`, and
`X²` is pure with frequency at distance at least `h₂` from `0` modulo `q`.
Setting `U = (a(y) + b(y)) / 2` and `W = (a(y) - b(y)) * conj X / 2`, unit
moduli give `U * conj W = -conj U * W * X²`. By the width estimate `(1)`,
the two spectral arcs are disjoint, so `U * conj W = 0`. Lifting the two
spectral factors to intervals whose sum fits inside one period forces the
entire Fourier transform of their convolution to vanish, so one of `U, W`
vanishes identically (`P.sameSign y`).
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section4

set_option autoImplicit false

open D4GaussianOptimality FourierGaps FourierGaps.Line Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix Classical ComplexConjugate Topology SchwartzMap ContDiff

private lemma freq_neg_one_int (n : ℤ) : freq (-1 : ℝ) (n : ℂ) = 1 := by
  rw [freq]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℝ) : ℂ) * (n : ℂ) =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I (-n)

private lemma freq_unit_real (s : ℝ) (n : ℤ) :
    freq s (n : ℂ) * conj (freq s (n : ℂ)) = 1 := by
  rw [Complex.mul_conj', norm_freq]
  simp

private lemma doubleGap_zero_arcAt_half {a b : SeqC} {H : ℝ}
    (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (_hH : H ≤ 1 / 2)
    (hg : DoubleGap H 0 a b) :
    ArcAt (1 / 2) (1 / 2 - H) (fun n => (a n + b n) / 2) := by
  let U : SeqC := fun n => (a n + b n) / 2
  have hU_bdd : BoundedSeq U := by
    intro n
    dsimp only [U]
    calc ‖(a n + b n) / 2‖
        = ‖a n + b n‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖a n‖ + ‖b n‖) / 2 := div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ = 1 := by rw [ha n, hb n]; norm_num
  refine ⟨hU_bdd, ?_⟩
  intro x hx hwx
  have h1 : 1 - H < x := by linarith only [hx.1]
  have h2 : x < 1 + H := by linarith only [hx.2]
  have hmod : Wave U (x + (-1 : ℝ)) := by
    have h := wave_mod (r := (-1 : ℝ)) hwx
    have heq : (fun n : ℤ => freq (-1 : ℝ) (n : ℂ) * U n) = U := by
      funext n
      rw [freq_neg_one_int, one_mul]
    rwa [heq] at h
  have hsc : Wave (fun n => a n + b n) (x + (-1 : ℝ)) := by
    have h := wave_scale (c := (2 : ℂ)) two_ne_zero hmod
    have heq : (fun n : ℤ => (2 : ℂ) * U n) = fun n => a n + b n := by
      funext n
      dsimp only [U]
      ring
    rwa [heq] at h
  have hge := wave_exclude hg hsc
  have habs : |x + (-1 : ℝ)| < H := abs_lt.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  linarith only [hge, habs]

private lemma fourier_compSubConstCLM_neg (s : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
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

private lemma arc_conj {d : ℝ} {a : SeqC} (h : Arc d a) :
    Arc d (fun n => conj (a n)) := by
  refine ⟨fun n => by rw [Complex.norm_conj]; exact h.1 n, ?_⟩
  intro φ hc hs
  let g : ℝ → ℂ := fun t => conj (φ (1 - t))
  have hg_sub : tsupport g ⊆ Set.Ioo d (1 - d) := by
    have hcont : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
    have hpre : tsupport g ⊆ (fun t : ℝ => 1 - t) ⁻¹' tsupport φ := by
      refine closure_minimal ?_ ((isClosed_tsupport φ).preimage hcont)
      intro t ht
      change conj (φ (1 - t)) ≠ 0 at ht
      have hne : φ (1 - t) ≠ 0 := by
        intro hz
        apply ht
        rw [hz, map_zero]
      exact subset_tsupport φ hne
    intro t ht
    have h1 := hs (hpre ht)
    exact ⟨by linarith only [h1.2], by linarith only [h1.1]⟩
  have hgc : HasCompactSupport g := by
    have hcont : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
    have hpre : tsupport g ⊆ (fun t : ℝ => 1 - t) ⁻¹' tsupport φ := by
      refine closure_minimal ?_ ((isClosed_tsupport φ).preimage hcont)
      intro t ht
      change conj (φ (1 - t)) ≠ 0 at ht
      exact subset_tsupport φ (fun hz => ht (by rw [hz, map_zero]))
    have himg : (fun t : ℝ => 1 - t) ⁻¹' tsupport φ = (fun t : ℝ => 1 - t) '' tsupport φ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ht => ⟨1 - t, ht, by ring⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
    rw [himg] at hpre
    exact IsCompact.of_isClosed_subset (hc.isCompact.image hcont) (isClosed_tsupport g) hpre
  have hgd : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
    exact Complex.conjCLE.contDiff.comp ((φ.smooth ⊤).comp h1)
  let ψ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hgc hgd
  have hψ_fourier (n : ℤ) : (𝓕 ψ) (n : ℝ) = conj ((𝓕 φ) (n : ℝ)) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hch := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ =>
        Complex.exp (((-2 * Real.pi * ⟪1 - u, (n : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          conj (φ u))
      (volume : Measure ℝ) (1 : ℝ)
    have h1 : (∫ t : ℝ,
        Complex.exp (((-2 * Real.pi * ⟪t, (n : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) • ψ t) =
        ∫ u : ℝ,
          Complex.exp (((-2 * Real.pi * ⟪1 - u, (n : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
            conj (φ u) := by
      rw [← hch]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      have hψt : ψ t = conj (φ (1 - t)) := rfl
      rw [hψt, sub_sub_cancel]
    rw [h1]
    have hconj : (∫ u : ℝ,
        Complex.exp (((-2 * Real.pi * ⟪1 - u, (n : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          conj (φ u)) =
        ∫ u : ℝ, conj (Complex.exp (((-2 * Real.pi * ⟪u, (n : ℝ)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          φ u) := by
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, Real.inner_apply]
      congr 1
      have hphase : Complex.exp ((-2 * (Real.pi : ℂ) * (1 - (u : ℂ)) * (n : ℂ)) * Complex.I) =
          Complex.exp (((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) *
            Complex.exp ((-2 * (Real.pi : ℂ) * (u : ℂ) * (n : ℂ)) * (-Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h1' : (((-2 * Real.pi * ((1 - u) * (n : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (-2 * (Real.pi : ℂ) * (1 - (u : ℂ)) * (n : ℂ)) * Complex.I := by
        push_cast; ring
      have h2' : (((-2 * Real.pi * (u * (n : ℝ)) : ℝ) : ℂ) * -Complex.I) =
          (-2 * (Real.pi : ℂ) * (u : ℂ) * (n : ℂ)) * (-Complex.I) := by
        push_cast; ring
      rw [h1', h2', hphase, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [hconj, integral_conj]
  have hz := h.2 ψ hgc hg_sub
  have hzc : HasSum (fun n : ℤ => conj (a n * (𝓕 ψ) (n : ℝ))) (conj (0 : ℂ)) :=
    hz.map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
  rw [map_zero] at hzc
  refine hzc.congr_fun ?_
  intro n
  rw [map_mul, hψ_fourier, starRingEnd_self_apply]

private lemma summable_inv_one_add_sq_int :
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
  refine ⟨hnat, ?_⟩
  simpa using hnat

private lemma summable_fourier_int (φ : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : 0 < R)
    (hsub : tsupport φ ⊆ Set.Icc (-R) R) :
    Summable (fun n : ℤ => ‖(𝓕 φ) (n : ℝ)‖) := by
  obtain ⟨_, C, hC, hK⟩ := band_kernel hR φ hsub
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_inv_one_add_sq_int.mul_left C)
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

set_option maxHeartbeats 400000 in
private lemma arc_mul {d₁ d₂ : ℝ} {a b : SeqC}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hsum : d₁ + d₂ < 1 / 2)
    (ha : Arc d₁ a) (hb : Arc d₂ b) :
    Arc (d₁ + d₂) (fun n => a n * b n) := by
  refine ⟨fun n => by
    rw [norm_mul]
    calc ‖a n‖ * ‖b n‖ ≤ 1 * 1 := mul_le_mul (ha.1 n) (hb.1 n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1, ?_⟩
  intro φ hc hs
  by_cases hemp : tsupport φ = ∅
  · have hφ0 : ∀ x, φ x = 0 := fun x => by
      by_contra hne
      have hx : x ∈ tsupport φ := subset_tsupport φ hne
      rw [hemp] at hx
      exact hx
    have hF0 : ∀ x, (𝓕 φ) x = 0 := fun x => by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      simp [hφ0]
    simp [hF0]
  have hne : (tsupport φ).Nonempty := Set.ne_empty_iff_nonempty.mp hemp
  obtain ⟨m, hm_mem, hm_min⟩ := hc.isCompact.exists_isMinOn hne continuousOn_id
  obtain ⟨M, hM_mem, hM_max⟩ := hc.isCompact.exists_isMaxOn hne continuousOn_id
  have hm_gt : d₁ + d₂ < m := (hs hm_mem).1
  have hM_lt : M < 1 - (d₁ + d₂) := (hs hM_mem).2
  let ε : ℝ := min ((m - (d₁ + d₂)) / 2) (min ((1 - (d₁ + d₂) - M) / 2) ((1 / 2 - d₁) / 2))
  have hε : 0 < ε := by
    unfold ε
    refine lt_min (by linarith only [hm_gt]) (lt_min (by linarith only [hM_lt]) ?_)
    linarith only [hsum, hd₂]
  have hε1 : ε ≤ (m - (d₁ + d₂)) / 2 := min_le_left _ _
  have hε2 : ε ≤ (1 - (d₁ + d₂) - M) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (1 / 2 - d₁) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let r₁ : ℝ := d₁ + ε
  have hr₁_gt : d₁ < r₁ := lt_add_of_pos_right d₁ hε
  have hr₁_pos : 0 < r₁ := hd₁.trans_lt hr₁_gt
  have hr₁_lt : r₁ < 1 / 2 := by
    dsimp only [r₁]
    linarith only [hε3, hsum, hd₂]
  obtain ⟨φ₁, ψ₁, hφ₁, hcψ₁, hψ₁, hw₁⟩ := arc_window hd₁ hr₁_gt hr₁_lt
  have hcard₁ := window_cardinal hr₁_lt hφ₁ hw₁
  have ha_rep (n : ℤ) : a n = ∑' k : ℤ, a k * bandKernel φ₁ ((n : ℂ) - k) :=
    (arc_samples ha hcψ₁ hψ₁ hcard₁ n).symm
  have hφ_sub1 : tsupport φ ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    have h1 := hs ht
    exact ⟨by linarith only [h1.1, hd₁, hd₂], by linarith only [h1.2, hd₁, hd₂]⟩
  have hFφ_sum : Summable (fun n : ℤ => ‖(𝓕 φ) (n : ℝ)‖) :=
    summable_fourier_int φ zero_lt_one hφ_sub1
  obtain ⟨_, C₁, hC₁, hK₁⟩ := band_kernel hr₁_pos φ₁ hφ₁
  have hK₁_sum : Summable (fun j : ℤ => ‖bandKernel φ₁ (j : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      (summable_inv_one_add_sq_int.mul_left C₁)
    have h1 := hK₁ (j : ℂ)
    have him : (j : ℂ).im = 0 := by simp
    have hnorm : ‖(j : ℂ)‖ = |(j : ℝ)| := by simp
    rw [him, abs_zero, mul_zero, Real.exp_zero, mul_one, hnorm, sq_abs] at h1
    have hpos : (0 : ℝ) < 1 + (j : ℝ) ^ 2 := by positivity
    have h2 := (le_div_iff₀ hpos).mpr h1
    rwa [div_eq_mul_inv] at h2
  -- Absolute summability of the double series in (n, k).
  let term : ℤ × ℤ → ℂ := fun p =>
    a p.2 * bandKernel φ₁ ((p.1 : ℂ) - p.2) * b p.1 * (𝓕 φ) (p.1 : ℝ)
  have hterm_norm : Summable (fun p : ℤ × ℤ => ‖term p‖) := by
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (p.1, p.1 - p.2)
        invFun := fun q => (q.1, q.1 - q.2)
        left_inv := fun ⟨n, k⟩ => by ext <;> simp
        right_inv := fun ⟨n, j⟩ => by ext <;> simp }
    rw [← e.summable_iff]
    have hprod : Summable (fun q : ℤ × ℤ =>
        ‖(𝓕 φ) (q.1 : ℝ)‖ * ‖bandKernel φ₁ (q.2 : ℂ)‖) :=
      hFφ_sum.mul_of_nonneg hK₁_sum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hprod
    change ‖term (q.1, q.1 - q.2)‖ ≤ ‖(𝓕 φ) (q.1 : ℝ)‖ * ‖bandKernel φ₁ (q.2 : ℂ)‖
    dsimp only [term]
    have hsub : (q.1 : ℂ) - ((q.1 - q.2 : ℤ) : ℂ) = (q.2 : ℂ) := by push_cast; ring
    rw [hsub]
    have hmul : ‖a (q.1 - q.2) * bandKernel φ₁ (q.2 : ℂ) * b q.1 * (𝓕 φ) (q.1 : ℝ)‖ =
        ‖a (q.1 - q.2)‖ * ‖bandKernel φ₁ (q.2 : ℂ)‖ * ‖b q.1‖ * ‖(𝓕 φ) (q.1 : ℝ)‖ := by
      simp [norm_mul]
    rw [hmul]
    calc ‖a (q.1 - q.2)‖ * ‖bandKernel φ₁ (q.2 : ℂ)‖ * ‖b q.1‖ * ‖(𝓕 φ) (q.1 : ℝ)‖
        ≤ 1 * ‖bandKernel φ₁ (q.2 : ℂ)‖ * 1 * ‖(𝓕 φ) (q.1 : ℝ)‖ := by
          gcongr
          · exact ha.1 _
          · exact hb.1 _
      _ = ‖(𝓕 φ) (q.1 : ℝ)‖ * ‖bandKernel φ₁ (q.2 : ℂ)‖ := by ring
  have hterm_sum : Summable term := hterm_norm.of_norm
  -- For each k, the inner sum over n is 0 via integral_tsum and hb.
  have hinner_zero (k : ℤ) :
      (∑' n : ℤ, term (n, k)) = 0 := by
    have hfactor : ∀ n : ℤ,
        term (n, k) = a k * ∫ s : ℝ,
          (φ₁ s * freq (-s) (k : ℂ)) * (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ)) := by
      intro n
      dsimp only [term]
      rw [bandKernel, mul_assoc (a k), mul_assoc (a k), ← integral_mul_const, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      have hfreq : freq s ((n : ℂ) - (k : ℂ)) = freq (-s) (k : ℂ) * freq s (n : ℂ) := by
        rw [freq, freq, freq, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hfreq]
      ring
    simp_rw [hfactor]
    rw [tsum_mul_left]
    suffices hzero : (∑' n : ℤ, ∫ s : ℝ,
        (φ₁ s * freq (-s) (k : ℂ)) * (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ))) = 0 by
      rw [hzero, mul_zero]
    have hφ₁_lint_lt : (∫⁻ s : ℝ, ‖φ₁ s‖ₑ) < ⊤ := φ₁.integrable.2
    have hf_meas (n : ℤ) : AEStronglyMeasurable
        (fun s : ℝ => (φ₁ s * freq (-s) (k : ℂ)) * (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ)))
        (volume : Measure ℝ) := by
      refine Continuous.aestronglyMeasurable ?_
      have hc1 : Continuous (fun s : ℝ => freq (-s) (k : ℂ)) := by
        unfold freq; fun_prop
      have hc2 : Continuous (fun s : ℝ => freq s (n : ℂ)) := by
        unfold freq; fun_prop
      exact (φ₁.continuous.mul hc1).mul ((continuous_const.mul hc2).mul continuous_const)
    have hofReal_enorm (z : ℂ) : ENNReal.ofReal ‖z‖ = ‖z‖ₑ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z), enorm_eq_nnnorm]
      rfl
    have hlint_le (n : ℤ) :
        (∫⁻ s : ℝ, ‖(φ₁ s * freq (-s) (k : ℂ)) *
            (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ))‖ₑ) ≤
          (∫⁻ s : ℝ, ‖φ₁ s‖ₑ) * ‖(𝓕 φ) (n : ℝ)‖ₑ := by
      rw [← lintegral_mul_const _ (φ₁.continuous.eNorm.measurable)]
      refine lintegral_mono fun s => ?_
      have hnorm_le : ‖(φ₁ s * freq (-s) (k : ℂ)) *
          (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ))‖ ≤ ‖φ₁ s‖ * ‖(𝓕 φ) (n : ℝ)‖ := by
        have hfr1 : ‖freq (-s) (k : ℂ)‖ = 1 := by simp [norm_freq]
        have hfr2 : ‖freq s (n : ℂ)‖ = 1 := by simp [norm_freq]
        simp only [norm_mul, hfr1, hfr2, mul_one]
        calc ‖φ₁ s‖ * (‖b n‖ * ‖(𝓕 φ) (n : ℝ)‖)
            ≤ ‖φ₁ s‖ * (1 * ‖(𝓕 φ) (n : ℝ)‖) := by gcongr; exact hb.1 n
          _ = ‖φ₁ s‖ * ‖(𝓕 φ) (n : ℝ)‖ := by rw [one_mul]
      calc ‖(φ₁ s * freq (-s) (k : ℂ)) * (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ))‖ₑ
          = ENNReal.ofReal ‖(φ₁ s * freq (-s) (k : ℂ)) *
              (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ))‖ := (hofReal_enorm _).symm
        _ ≤ ENNReal.ofReal (‖φ₁ s‖ * ‖(𝓕 φ) (n : ℝ)‖) := ENNReal.ofReal_le_ofReal hnorm_le
        _ = ‖φ₁ s‖ₑ * ‖(𝓕 φ) (n : ℝ)‖ₑ := by
            rw [ENNReal.ofReal_mul (norm_nonneg _), hofReal_enorm, hofReal_enorm]
    have htsum_ne_top :
        (∑' n : ℤ, ∫⁻ s : ℝ, ‖(φ₁ s * freq (-s) (k : ℂ)) *
            (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ))‖ₑ) ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hlint_le) ?_)
      rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_lt_top hφ₁_lint_lt ?_
      have hfin : (∑' n : ℤ, ENNReal.ofReal ‖(𝓕 φ) (n : ℝ)‖) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hFφ_sum]
        exact ENNReal.ofReal_lt_top
      simpa [hofReal_enorm] using hfin
    rw [← MeasureTheory.integral_tsum hf_meas htsum_ne_top]
    have hint_zero : ∀ s : ℝ,
        (∑' n : ℤ, (φ₁ s * freq (-s) (k : ℂ)) *
          (b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ))) = 0 := by
      intro s
      rw [tsum_mul_left]
      by_cases hs1 : s ∈ Set.Icc (-r₁) r₁
      · let φs : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ (-s) φ
        have hφs_pre : tsupport φs ⊆ (fun t : ℝ => t - (-s)) ⁻¹' tsupport φ := by
          have hcont : Continuous (fun t : ℝ => t - (-s)) := continuous_id.sub continuous_const
          refine closure_minimal ?_ ((isClosed_tsupport φ).preimage hcont)
          intro t ht
          change (SchwartzMap.compSubConstCLM ℂ (-s) φ) t ≠ 0 at ht
          rw [SchwartzMap.compSubConstCLM_apply] at ht
          exact subset_tsupport φ ht
        have hφs_sub : tsupport φs ⊆ Set.Ioo d₂ (1 - d₂) := by
          intro t ht
          have ht' : t - (-s) ∈ tsupport φ := hφs_pre ht
          have hlo : m ≤ t - (-s) := hm_min ht'
          have hhi : t - (-s) ≤ M := hM_max ht'
          have hs_lo : -(d₁ + ε) ≤ s := hs1.1
          have hs_hi : s ≤ d₁ + ε := hs1.2
          exact ⟨by linarith only [hlo, hs_hi, hε1, hm_gt],
                 by linarith only [hhi, hs_lo, hε2, hM_lt]⟩
        have hφs_c : HasCompactSupport φs :=
          IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φs)
            (hφs_sub.trans Set.Ioo_subset_Icc_self)
        have hsum0 := hb.2 φs hφs_c hφs_sub
        have htsum0 : (∑' n : ℤ, b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ)) = 0 := by
          have hcongr : (fun n : ℤ => b n * freq s (n : ℂ) * (𝓕 φ) (n : ℝ)) =
              fun n : ℤ => b n * (𝓕 φs) (n : ℝ) := by
            funext n
            dsimp only [φs]
            rw [fourier_compSubConstCLM_neg, Complex.ofReal_intCast, mul_assoc]
          rw [hcongr]
          exact hsum0.tsum_eq
        rw [htsum0, mul_zero]
      · have hφ₁0 : φ₁ s = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hs1 (hφ₁ ht))
        rw [hφ₁0, zero_mul, zero_mul]
    simp [hint_zero]
  -- Swap sums via tsum_comm and conclude.
  have houter_sum : Summable (fun n : ℤ => a n * b n * (𝓕 φ) (n : ℝ)) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hFφ_sum
    simp only [norm_mul]
    calc ‖a n‖ * ‖b n‖ * ‖(𝓕 φ) (n : ℝ)‖
        ≤ 1 * 1 * ‖(𝓕 φ) (n : ℝ)‖ := by gcongr; exact ha.1 n; exact hb.1 n
      _ = ‖(𝓕 φ) (n : ℝ)‖ := by ring
  have htsum_eq : (∑' n : ℤ, a n * b n * (𝓕 φ) (n : ℝ)) = 0 := by
    have hrew (n : ℤ) : a n * b n * (𝓕 φ) (n : ℝ) = ∑' k : ℤ, term (n, k) := by
      rw [ha_rep n, mul_assoc, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      dsimp only [term]
      ring
    simp_rw [hrew]
    have hcomm := Summable.tsum_comm' (f := fun n k => term (n, k)) hterm_sum
      (fun n => hterm_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).2))
      (fun k => hterm_sum.comp_injective (fun _ _ h => (Prod.mk.inj h).1))
    rw [← hcomm]
    simp [hinner_zero]
  rw [← htsum_eq]
  exact houter_sum.hasSum

/-- Spectral disjoint-product lemma on `ℤ`: if bounded sequences `U, W : ℤ → ℂ`
have spectra in closed arcs centered at `1/2` of radii `α, γ ≥ 0` with
`α + γ < 1/2`, and `∀ n, U n * conj (W n) = 0`, then `(∀ n, U n = 0) ∨ (∀ n, W n = 0)`. -/
theorem bandlimited_product_zero {U W : SeqC} {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hsum : α + γ < 1 / 2)
    (hU : ArcAt (1 / 2) α U) (hW : ArcAt (1 / 2) γ W)
    (hprod : ∀ n : ℤ, U n * conj (W n) = 0) :
    (∀ n : ℤ, U n = 0) ∨ (∀ n : ℤ, W n = 0) := by
  have _ := hα
  have _ := hγ
  by_contra hboth
  push_neg at hboth
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hboth
  let U' : SeqC := fun k => freq (-(1 / 2 : ℝ)) (k : ℂ) * U k
  let W' : SeqC := fun k => freq (-(1 / 2 : ℝ)) (k : ℂ) * W k
  have hU' : Arc α U' := ArcAt.center (1 / 2) α U hU
  have hW' : Arc γ W' := ArcAt.center (1 / 2) γ W hW
  have hfr_ne (k : ℤ) : freq (-(1 / 2 : ℝ)) (k : ℂ) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨k, hkU, hkW⟩ := Arc.intersection hU' hW' hsum
    ⟨m, mul_ne_zero (hfr_ne m) hm⟩ ⟨n, mul_ne_zero (hfr_ne n) hn⟩
  have hUk : U k ≠ 0 := right_ne_zero_of_mul hkU
  have hWk : W k ≠ 0 := right_ne_zero_of_mul hkW
  have hconjWk : conj (W k) ≠ 0 := by
    intro hc
    exact hWk ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp hc)
  exact mul_ne_zero hUk hconjWk (hprod k)

/-- Section 4 double-height recovery: under `√6 ≤ u ≤ √8`, `P.τ = 0`,
`‖v₁‖ ≥ R/2`, and a reduced lift `y` off `v₁` with `c² ≤ 1 / (√3 u b)`,
we have `P.sameSign y`. -/
theorem double_second_generator {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b)
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hτ : P.τ = 0)
    {v₁ y : E4} (hv₁ : v₁ ∈ spectrum3 D.v b) (hv₁0 : v₁ ≠ 0)
    (hy : y ∈ spectrum3 D.v b) (hy0 : y ≠ 0)
    (hb_lo : Real.sqrt (1 - u ^ 2 / 16) / 2 ≤ ‖v₁‖)
    (hb_top : ‖v₁‖ ^ 2 ≤ 7 / 16)
    (hz0 : 0 ≤ ⟪y, v₁⟫_ℝ) (hz_hi : 2 * ⟪y, v₁⟫_ℝ ≤ ‖v₁‖ ^ 2)
    (hc_hi : ‖y‖ ^ 2 - (⟪y, v₁⟫_ℝ / ‖v₁‖) ^ 2 ≤ 1 / (Real.sqrt 3 * u * ‖v₁‖)) :
    P.sameSign y := by
  have hs6_gt2 : (2 : ℝ) < Real.sqrt 6 := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have hu2_ge : (2 : ℝ) ≤ u := hs6_gt2.le.trans hu1
  have hu_pos : 0 < u := by linarith only [hu2_ge]
  have hq_pos : 0 < u / 2 := half_pos hu_pos
  have hu_sq_hi : u ^ 2 ≤ 8 := by
    have h := pow_le_pow_left₀ hu_pos.le hu2 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at h
  -- Short case: `‖y‖² < 1 - u²/16` directly gives cancellation.
  by_cases hy_short : ‖y‖ ^ 2 < 1 - u ^ 2 / 16
  · have hcan := P.short_cancel hu2_ge ht hg hτ hy hy0 hy_short
    refine ⟨hy, -1, Or.inr rfl, fun n => ?_⟩
    have h := hcan n
    linear_combination h
  push_neg at hy_short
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
    rw [hcv_sq]
    exact hc_hi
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
    rw [h1]
    ring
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
  -- `v₁` has `‖v₁‖² < 1 - u²/16`, so `P.seq v₁ true = -X`.
  have hv₁_short : ‖v₁‖ ^ 2 < 1 - u ^ 2 / 16 := by
    have h1 : bv ^ 2 < (46 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ hbv_lt hbv_pos.le two_ne_zero
    norm_num at h1
    linarith only [h1, hu_sq_hi]
  have hv₁_can := P.short_cancel hu2_ge ht hg hτ hv₁ hv₁0 hv₁_short
  let Xseq : SeqC := P.seq v₁ false
  have hX_true (n : ℤ) : P.seq v₁ true n = -Xseq n := by
    have h := hv₁_can n
    linear_combination h
  have hX_unit (n : ℤ) : ‖Xseq n‖ = 1 := P.seq_unit v₁ false n
  -- `2 v₁` has `X²` pure with frequency `s ∈ [h₂/q, 1 - h₂/q]`.
  have hv2_norm_sq : ‖v₁ + v₁‖ ^ 2 = 4 * bv ^ 2 := by
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq]
    ring
  have hv2_lt1 : ‖v₁ + v₁‖ < 1 := by
    have h1 : bv ^ 2 < (46 / 100 : ℝ) ^ 2 := pow_lt_pow_left₀ hbv_lt hbv_pos.le two_ne_zero
    have h2 : ‖v₁ + v₁‖ ^ 2 < 1 ^ 2 := by rw [hv2_norm_sq]; nlinarith only [h1]
    nlinarith only [h2, norm_nonneg (v₁ + v₁)]
  have hv2_ne : v₁ + v₁ ≠ 0 := by
    intro h
    have : ‖v₁ + v₁‖ ^ 2 = 0 := by rw [h, norm_zero, zero_pow two_ne_zero]
    rw [hv2_norm_sq] at this
    nlinarith only [this, hbv_pos]
  have hv2_gap := P.gap hu_pos ht hg (spectrum3_add hv₁ hv₁) hv2_ne hv2_lt1
  rw [DoubleStack.delta, hτ, mul_zero] at hv2_gap
  have hX2_eq_f (n : ℤ) : P.seq (v₁ + v₁) false n = Xseq n ^ 2 := by
    rw [P.seq_add, sq]
  have hX2_eq_t (n : ℤ) : P.seq (v₁ + v₁) true n = Xseq n ^ 2 := by
    rw [P.seq_add, hX_true, neg_mul_neg, sq]
  have hv2_gap' : DoubleGap (Real.sqrt (1 - 4 * bv ^ 2) / (u / 2)) 0
      (fun n => Xseq n ^ 2) (fun n => Xseq n ^ 2) := by
    have hrad : DoubleStack.radius u (v₁ + v₁) = Real.sqrt (1 - 4 * bv ^ 2) / (u / 2) := by
      rw [DoubleStack.radius, hv2_norm_sq]
    rw [hrad] at hv2_gap
    convert hv2_gap using 1 <;> (funext n; simp [hX2_eq_f, hX2_eq_t])
  set h₂ : ℝ := Real.sqrt (1 - 4 * bv ^ 2)
  have hh2_le_half : h₂ / (u / 2) ≤ 1 / 2 := by
    by_contra hgt
    push_neg at hgt
    have hc := double_cancel hgt hv2_gap' 0
    have hnz : Xseq 0 ≠ 0 := norm_pos_iff.mp (by rw [hX_unit 0]; exact zero_lt_one)
    have : (2 : ℂ) * Xseq 0 ^ 2 = 0 := by linear_combination hc
    exact (mul_ne_zero two_ne_zero (pow_ne_zero 2 hnz)) this
  have hX2_unit (n : ℤ) : ‖Xseq n ^ 2‖ = 1 := by
    rw [norm_pow, hX_unit n, one_pow]
  have hX2_arc : ArcAt (1 / 2) (1 / 2 - h₂ / (u / 2)) (fun n => Xseq n ^ 2) := by
    have h := doubleGap_zero_arcAt_half hX2_unit hX2_unit hh2_le_half hv2_gap'
    convert h using 1
    funext n
    ring
  have hd2_lt : 1 / 2 - h₂ / (u / 2) < 1 / 4 := by
    have h1 : 1 / 4 < h₂ / (u / 2) := by
      rw [lt_div_iff₀ hq_pos]
      linarith only [hh2_q4]
    linarith only [h1]
  obtain ⟨s, hs_arc, hs_eq⟩ :=
    ArcAt.character_in_arc (1 / 2) (1 / 2 - h₂ / (u / 2)) (fun n => Xseq n ^ 2)
      hX2_arc hd2_lt hX2_unit
  have hs_lo : h₂ / (u / 2) ≤ s := by
    have h := (abs_le.mp hs_arc).1
    linarith only [h]
  have hs_hi : s ≤ 1 - h₂ / (u / 2) := by
    have h := (abs_le.mp hs_arc).2
    linarith only [h]
  -- Now set up `a, b, U, W` for `y` and `y - v₁`.
  let aseq : SeqC := P.seq y false
  let bseq : SeqC := P.seq y true
  have ha_unit (n : ℤ) : ‖aseq n‖ = 1 := P.seq_unit y false n
  have hb_unit (n : ℤ) : ‖bseq n‖ = 1 := P.seq_unit y true n
  have hX_inv (n : ℤ) : (Xseq n)⁻¹ = conj (Xseq n) := by
    have h1 : Xseq n * conj (Xseq n) = 1 := by
      rw [Complex.mul_conj', hX_unit n]; norm_num
    exact inv_eq_of_mul_eq_one_right h1
  have hym_seq_f (n : ℤ) : P.seq (y - v₁) false n = aseq n * conj (Xseq n) := by
    have h1 : P.seq (y - v₁) false n * Xseq n = aseq n := by
      dsimp only [aseq, Xseq]
      rw [← P.seq_add, sub_add_cancel]
    calc P.seq (y - v₁) false n
        = P.seq (y - v₁) false n * Xseq n * (Xseq n)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mp (by rw [hX_unit n]; exact zero_lt_one)),
            mul_one]
      _ = aseq n * conj (Xseq n) := by rw [h1, hX_inv n]
  have hym_seq_t (n : ℤ) : P.seq (y - v₁) true n = -(bseq n * conj (Xseq n)) := by
    have h1 : P.seq (y - v₁) true n * (-Xseq n) = bseq n := by
      dsimp only [bseq]
      rw [← hX_true n, ← P.seq_add, sub_add_cancel]
    calc P.seq (y - v₁) true n
        = -(P.seq (y - v₁) true n * (-Xseq n) * (Xseq n)⁻¹) := by
          have hnz : Xseq n ≠ 0 := norm_pos_iff.mp (by rw [hX_unit n]; exact zero_lt_one)
          field_simp [hnz]
      _ = -(bseq n * conj (Xseq n)) := by rw [h1, hX_inv n]
  -- If `h_- / q > 1/2`, `y - v₁` already gives `bseq = aseq` (`sameSign` with `r = 1`).
  set hy_rad : ℝ := Real.sqrt (1 - (cv ^ 2 + zv ^ 2))
  set hm_rad : ℝ := Real.sqrt (1 - (cv ^ 2 + (bv - zv) ^ 2))
  have hym_gap := P.gap hu_pos ht hg hym_mem hym_ne hym_lt1'
  rw [DoubleStack.delta, hτ, mul_zero] at hym_gap
  have hym_gap' : DoubleGap (hm_rad / (u / 2)) 0
      (fun n => aseq n * conj (Xseq n)) (fun n => -(bseq n * conj (Xseq n))) := by
    have hrad : DoubleStack.radius u (y - v₁) = hm_rad / (u / 2) := by
      rw [DoubleStack.radius, hym_norm_sq]
    rw [hrad] at hym_gap
    convert hym_gap using 1 <;> (funext n; simp [hym_seq_f, hym_seq_t])
  by_cases hm_big : 1 / 2 < hm_rad / (u / 2)
  · have hc := double_cancel hm_big hym_gap'
    refine ⟨hy, 1, Or.inl rfl, fun n => ?_⟩
    have h1 := hc n
    have hnz : conj (Xseq n) ≠ 0 := by
      rw [← hX_inv n]
      exact inv_ne_zero (norm_pos_iff.mp (by rw [hX_unit n]; exact zero_lt_one))
    have h2 : (aseq n - bseq n) * conj (Xseq n) = 0 := by linear_combination h1
    have h3 : aseq n - bseq n = 0 := (mul_eq_zero.mp h2).resolve_right hnz
    rw [one_mul]
    exact (sub_eq_zero.mp h3).symm
  push_neg at hm_big
  -- Otherwise both `α = 1/2 - hy_rad/q ≥ 0` and `γ = 1/2 - hm_rad/q ≥ 0`.
  have hy_le_half : hy_rad / (u / 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hq_pos]
    have h1 : 1 - (cv ^ 2 + zv ^ 2) ≤ (u / 4) ^ 2 := by
      rw [← hy_norm_sq]
      linarith only [hy_short]
    have h2 : hy_rad ≤ u / 4 := Real.sqrt_le_iff.mpr ⟨by linarith only [hu_pos], h1⟩
    linarith only [h2]
  set α : ℝ := 1 / 2 - hy_rad / (u / 2)
  set γ : ℝ := 1 / 2 - hm_rad / (u / 2)
  have hα : 0 ≤ α := sub_nonneg.mpr hy_le_half
  have hγ : 0 ≤ γ := sub_nonneg.mpr hm_big
  have hαγ_lt_h2 : α + γ < h₂ / (2 * (u / 2)) := by
    have h1 : 1 < (hy_rad + hm_rad + (1 / 2 : ℝ) * h₂) / (u / 2) :=
      (one_lt_div hq_pos).mpr hwidth
    dsimp only [α, γ]
    have h2 : (hy_rad + hm_rad + (1 / 2 : ℝ) * h₂) / (u / 2) =
        hy_rad / (u / 2) + hm_rad / (u / 2) + h₂ / (2 * (u / 2)) := by ring
    linarith only [h1, h2]
  have hαγ_half : α + γ < 1 / 2 := by
    have h1 : h₂ / (2 * (u / 2)) = (h₂ / (u / 2)) / 2 := by ring
    linarith only [hαγ_lt_h2, hh2_le_half, h1]
  -- `U` and `W` have `ArcAt (1/2) α U` and `ArcAt (1/2) γ W`.
  let U : SeqC := fun n => (aseq n + bseq n) / 2
  let W : SeqC := fun n => (aseq n - bseq n) * conj (Xseq n) / 2
  have hU_arc : ArcAt (1 / 2) α U := by
    have hy_gap := P.gap hu_pos ht hg hy hy0 hy_lt1'
    rw [DoubleStack.delta, hτ, mul_zero] at hy_gap
    have hrad : DoubleStack.radius u y = hy_rad / (u / 2) := by
      rw [DoubleStack.radius, hy_norm_sq]
    rw [hrad] at hy_gap
    exact doubleGap_zero_arcAt_half ha_unit hb_unit hy_le_half hy_gap
  have hW_arc : ArcAt (1 / 2) γ W := by
    have h1 (n : ℤ) : ‖aseq n * conj (Xseq n)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ha_unit n, hX_unit n, mul_one]
    have h2 (n : ℤ) : ‖-(bseq n * conj (Xseq n))‖ = 1 := by
      rw [norm_neg, norm_mul, Complex.norm_conj, hb_unit n, hX_unit n, mul_one]
    have h := doubleGap_zero_arcAt_half h1 h2 hm_big hym_gap'
    convert h using 1
    funext n
    dsimp only [W]
    ring
  -- Show `U n * conj (W n) = 0` via disjoint spectra of `U * conj W = -X0^2 * freq s * conj U * W`.
  let U' : SeqC := fun n => freq (-(1 / 2 : ℝ)) (n : ℂ) * U n
  let W' : SeqC := fun n => freq (-(1 / 2 : ℝ)) (n : ℂ) * W n
  have hU'_arc : Arc α U' := ArcAt.center (1 / 2) α U hU_arc
  have hW'_arc : Arc γ W' := ArcAt.center (1 / 2) γ W hW_arc
  have hP_arc : Arc (α + γ) (fun n => U n * conj (W n)) := by
    have h := arc_mul hα hγ hαγ_half hU'_arc (arc_conj hW'_arc)
    convert h using 1
    funext n
    dsimp only [U', W']
    rw [map_mul]
    calc U n * conj (W n)
        = (freq (-(1 / 2 : ℝ)) (n : ℂ) * conj (freq (-(1 / 2 : ℝ)) (n : ℂ))) *
            (U n * conj (W n)) := by rw [freq_unit_real, one_mul]
      _ = freq (-(1 / 2 : ℝ)) (n : ℂ) * U n *
            (conj (freq (-(1 / 2 : ℝ)) (n : ℂ)) * conj (W n)) := by ring
  have hQ_arc : Arc (α + γ) (fun n => conj (U n) * W n) := by
    have h := arc_mul hα hγ hαγ_half (arc_conj hU'_arc) hW'_arc
    convert h using 1
    funext n
    dsimp only [U', W']
    rw [map_mul]
    calc conj (U n) * W n
        = (freq (-(1 / 2 : ℝ)) (n : ℂ) * conj (freq (-(1 / 2 : ℝ)) (n : ℂ))) *
            (conj (U n) * W n) := by rw [freq_unit_real, one_mul]
      _ = conj (freq (-(1 / 2 : ℝ)) (n : ℂ)) * conj (U n) *
            (freq (-(1 / 2 : ℝ)) (n : ℂ) * W n) := by ring
  have hident (n : ℤ) :
      U n * conj (W n) = (-(Xseq 0 ^ 2)) * (freq s (n : ℂ) * (conj (U n) * W n)) := by
    have ha1 : aseq n * conj (aseq n) = 1 := by
      rw [Complex.mul_conj', ha_unit n]; norm_num
    have hb1 : bseq n * conj (bseq n) = 1 := by
      rw [Complex.mul_conj', hb_unit n]; norm_num
    have hX1 : Xseq n * conj (Xseq n) = 1 := by
      rw [Complex.mul_conj', hX_unit n]; norm_num
    have hX2 : Xseq 0 ^ 2 * freq s (n : ℂ) = Xseq n ^ 2 := (hs_eq n).symm
    dsimp only [U, W]
    simp only [map_div₀, map_add, map_sub, map_mul, starRingEnd_self_apply, map_ofNat]
    calc (aseq n + bseq n) / 2 * ((conj (aseq n) - conj (bseq n)) * Xseq n / 2)
        = ((aseq n * conj (aseq n) - bseq n * conj (bseq n)) +
            (bseq n * conj (aseq n) - aseq n * conj (bseq n))) * Xseq n / 4 := by ring
      _ = (bseq n * conj (aseq n) - aseq n * conj (bseq n)) * Xseq n / 4 := by
            rw [ha1, hb1, sub_self, zero_add]
      _ = -((aseq n * conj (aseq n) - bseq n * conj (bseq n)) +
            (aseq n * conj (bseq n) - bseq n * conj (aseq n))) * Xseq n / 4 := by
            rw [ha1, hb1, sub_self, zero_add]; ring
      _ = -((conj (aseq n) + conj (bseq n)) / 2 * ((aseq n - bseq n) * (Xseq n * conj (Xseq n)) *
            Xseq n / 2)) := by rw [hX1, mul_one]; ring
      _ = -(Xseq n ^ 2) * ((conj (aseq n) + conj (bseq n)) / 2 *
            ((aseq n - bseq n) * conj (Xseq n) / 2)) := by ring
      _ = (-(Xseq 0 ^ 2)) * (freq s (n : ℂ) * ((conj (aseq n) + conj (bseq n)) / 2 *
            ((aseq n - bseq n) * conj (Xseq n) / 2))) := by
            rw [← hX2]; ring
  have hprod_zero : ∀ n : ℤ, U n * conj (W n) = 0 := by
    intro n
    refine absent_zero (a := fun k => U k * conj (W k)) ?_ n
    intro x hwx
    have h1 := ((arcAt_iff_spectrum 0 (α + γ) _).mp ((arcAt_zero_iff _ _).mpr hP_arc)).2 x hwx
    obtain ⟨k, hk⟩ := h1
    have hQ_arcAt : ArcAt s (α + γ) (fun m => freq s (m : ℂ) * (conj (U m) * W m)) := by
      rw [arcAt_iff_modulation]
      convert hQ_arc using 1
      funext m
      rw [← mul_assoc, ← freq_add, neg_add_cancel]
      simp [freq]
    have hX0_ne : (-(Xseq 0 ^ 2)) ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 (norm_pos_iff.mp (by rw [hX_unit 0]; exact zero_lt_one)))
    have hwx_Q : Wave (fun m => freq s (m : ℂ) * (conj (U m) * W m)) x := by
      have hsc := wave_scale (inv_ne_zero hX0_ne) hwx
      convert hsc using 1
      funext m
      rw [hident m, ← mul_assoc (-Xseq 0 ^ 2)⁻¹, inv_mul_cancel₀ hX0_ne, one_mul]
    obtain ⟨m, hm⟩ := ((arcAt_iff_spectrum s (α + γ) _).mp hQ_arcAt).2 x hwx_Q
    have hdiff : |s + ((m - k : ℤ) : ℝ)| ≤ 2 * (α + γ) := by
      have htri : s + ((m - k : ℤ) : ℝ) = (x - 0 - (k : ℝ)) - (x - s - (m : ℝ)) := by
        push_cast; ring
      rw [htri]
      have := (abs_sub (x - 0 - (k : ℝ)) (x - s - (m : ℝ))).trans (add_le_add hk hm)
      linarith only [this]
    have h2ag : 2 * (α + γ) < h₂ / (u / 2) := by
      have h : h₂ / (2 * (u / 2)) = (h₂ / (u / 2)) / 2 := by ring
      linarith only [hαγ_lt_h2, h]
    set j : ℤ := m - k
    rcases le_or_gt (0 : ℤ) j with hj | hj
    · have hjr : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hpos : h₂ / (u / 2) ≤ s + (j : ℝ) := by linarith only [hs_lo, hjr]
      have hle := (abs_le.mp hdiff).2
      linarith only [hpos, hle, h2ag]
    · have hj1 : j ≤ -1 := by omega
      have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast hj1
      have hneg : s + (j : ℝ) ≤ -(h₂ / (u / 2)) := by linarith only [hs_hi, hjr]
      have hge := (abs_le.mp hdiff).1
      linarith only [hneg, hge, h2ag]
  rcases bandlimited_product_zero hα hγ hαγ_half hU_arc hW_arc hprod_zero with hU0 | hW0
  · refine ⟨hy, -1, Or.inr rfl, fun n => ?_⟩
    have h := hU0 n
    dsimp only [U] at h
    linear_combination 2 * h
  · refine ⟨hy, 1, Or.inl rfl, fun n => ?_⟩
    have h := hW0 n
    dsimp only [W] at h
    have hnz : conj (Xseq n) ≠ 0 := by
      rw [← hX_inv n]
      exact inv_ne_zero (norm_pos_iff.mp (by rw [hX_unit n]; exact zero_lt_one))
    have h1 : (aseq n - bseq n) * conj (Xseq n) = 0 := by linear_combination 2 * h
    have h2 : aseq n - bseq n = 0 := (mul_eq_zero.mp h1).resolve_right hnz
    rw [one_mul]
    exact (sub_eq_zero.mp h2).symm

end HeightTransforms.Section4
