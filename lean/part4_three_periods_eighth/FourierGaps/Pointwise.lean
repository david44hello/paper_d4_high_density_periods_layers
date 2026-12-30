-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Detection
public import FourierGaps.Frequency
public import FourierGaps.Parseval
public import FourierGaps.Residual
public import FourierGaps.ResidualModes
public import FourierGaps.ProbeSeries
public import FourierGaps.DualOrthogonality
public import FourierGaps.ProbeMean
public import FourierGaps.PeriodicCounting
public import FourierGaps.PairingLimit

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory FourierTransform Filter
open scoped InnerProductSpace SchwartzMap Classical

/-!
# Pointwise Parseval and exponential decay in Section 5.2

The spatial test associated with a probe is 𝓕 φ.test. The final two
theorems use a spatial Schwartz function and its forward Fourier transform,
as in equation (14).
-/

private theorem pointwise_wave_orthogonality {X : Config}
    (P : Presentation X) (ξ η : P.modes) :
    Integrable (fun t : E4 => wave t ξ.val * star (wave t η.val)) P.law ∧
      (∫ t : E4, wave t ξ.val * star (wave t η.val) ∂P.law) =
        if ξ = η then 1 else 0 := by
  have hc (ζ : P.modes) : Continuous (fun t : E4 => wave t ζ.val) := by
    unfold wave
    fun_prop
  constructor
  · refine (integrable_const (μ := P.law) (1 : ℝ)).mono'
      ((hc ξ).mul (hc η).star).aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro t
    simp [wave_norm]
  · calc
      (∫ t : E4, wave t ξ.val * star (wave t η.val) ∂P.law) =
          ∫ t : E4, reverseWave t η.val * star (reverseWave t ξ.val)
            ∂P.law := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        change wave t ξ.val * star (wave t η.val) =
          reverseWave t η.val * star (reverseWave t ξ.val)
        rw [← wave_star t η.val, ← wave_star t ξ.val, star_star, mul_comm]
      _ = (if η = ξ then (1 : ℂ) else 0) :=
        dual_orthogonality P η ξ
      _ = (if ξ = η then (1 : ℂ) else 0) := by
        by_cases h : ξ = η
        · subst η
          rfl
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

set_option maxHeartbeats 1000000 in
/-- Parseval in the translation variable at a fixed spatial point.
The finite Fourier expansion also proves integrability of the square. -/
theorem pointwise_parseval_hasSum {X : Config} (P : Presentation X)
    (hd : X.HalfDensity) (φ : Probe) (x : E4) :
    Integrable (fun t : E4 => ‖discrepancy φ (X.translate t) x‖ ^ 2)
      P.law ∧
    HasSum (fun ξ : P.modes =>
      (1 / 4 : ℝ) * ‖φ.test ξ.val * P.amplitude ξ.val‖ ^ 2)
      (∫ t : E4, ‖discrepancy φ (X.translate t) x‖ ^ 2 ∂P.law) := by
  obtain ⟨A, hz, hs⟩ :=
    probe_series P (P.size_pos hd) (P.density_eq hd) φ
  let c : P.modes → ℂ := fun ξ =>
    (1 / 2 : ℂ) * φ.test ξ.val * star (P.amplitude ξ.val) *
      reverseWave x ξ.val
  let e : P.modes → E4 → ℂ := fun ξ t => wave t ξ.val
  have he (ξ : P.modes) (t : E4) : ‖e ξ t‖ = 1 :=
    wave_norm t ξ.val
  have hexp (t : E4) :
      discrepancy φ (X.translate t) x = ∑ ξ ∈ A, c ξ * e ξ t :=
    hs x t
  have hsq :
      (fun t : E4 => ‖discrepancy φ (X.translate t) x‖ ^ 2) =
        (fun t : E4 => ‖∑ ξ ∈ A, c ξ * e ξ t‖ ^ 2) := by
    funext t
    rw [hexp t]
  rw [hsq]
  constructor
  · have hcont :
        Continuous (fun t : E4 => ∑ ξ ∈ A, c ξ * e ξ t) := by
      unfold e wave
      fun_prop
    refine (integrable_const (μ := P.law)
      ((∑ ξ ∈ A, ‖c ξ‖) ^ 2)).mono'
      (hcont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall ?_)
    intro t
    have hbound : ‖∑ ξ ∈ A, c ξ * e ξ t‖ ≤ ∑ ξ ∈ A, ‖c ξ‖ := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, he, mul_one, le_refl]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  · rw [finite_parseval P.law A e (pointwise_wave_orthogonality P) c]
    have hc (ξ : P.modes) :
        ‖c ξ‖ ^ 2 =
          (1 / 4 : ℝ) * ‖φ.test ξ.val * P.amplitude ξ.val‖ ^ 2 := by
      have hn : ‖c ξ‖ =
          1 / 2 * ‖φ.test ξ.val‖ * ‖P.amplitude ξ.val‖ := by
        simp [c, reverseWave_norm]
      rw [hn, norm_mul (φ.test ξ.val) (P.amplitude ξ.val)]
      ring
    simp_rw [hc]
    refine hasSum_sum_of_ne_finset_zero ?_
    intro ξ hξ
    simp [hz ξ hξ]

/-- The pointwise Parseval identity in the project's probe convention. -/
theorem pointwise_parseval {X : Config} (P : Presentation X)
    (hd : X.HalfDensity) (φ : Probe) (x : E4) :
    (∫ t : E4, ‖discrepancy φ (X.translate t) x‖ ^ 2 ∂P.law) =
      (1 / 4 : ℝ) *
        ∑' ξ : P.modes, ‖φ.test ξ.val * P.amplitude ξ.val‖ ^ 2 := by
  have h := (pointwise_parseval_hasSum P hd φ x).2.tsum_eq
  rw [tsum_mul_left] at h
  exact h.symm

/-- Exponential domination of the squared test coefficient by the
residual profile, uniformly over the whole frequency space. -/
theorem pointwise_probe_domination (φ : Probe) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ᶠ T : ℝ in atTop, ∀ ξ : E4,
        (1 / 4 : ℝ) * ‖φ.test ξ‖ ^ 2 ≤
          K * Real.exp (-c * T) *
            ((1 / 2 : ℝ) * residual T (‖ξ‖ ^ 2)) := by
  obtain ⟨M, hM⟩ := φ.compact.isCompact.exists_bound_of_continuousOn
    (f := fun ξ : E4 => ‖φ.test ξ‖ ^ 2)
    (φ.test.continuous.norm.pow 2).continuousOn
  obtain ⟨c, hc, hg⟩ :=
    residual_compact_growth φ.compact.isCompact φ.support
  let K : ℝ := max M 1
  have hK : 0 < K :=
    lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨K, c, hK, hc, ?_⟩
  filter_upwards [hg, eventually_ge_atTop T₀] with T hgt hT ξ
  by_cases hξ : ξ ∈ tsupport φ.test
  · have hb : ‖φ.test ξ‖ ^ 2 ≤ K :=
      (Real.norm_of_nonneg (sq_nonneg ‖φ.test ξ‖)).symm.le.trans
        ((hM ξ hξ).trans (le_max_left M 1))
    have hr : K ≤ K * Real.exp (-c * T) * residual T (‖ξ‖ ^ 2) := by
      calc
        K = K * Real.exp (-c * T) * Real.exp (c * T) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel,
            Real.exp_zero, mul_one]
        _ ≤ K * Real.exp (-c * T) * residual T (‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hgt ξ hξ)
            (mul_nonneg hK.le (Real.exp_pos _).le)
    calc
      (1 / 4 : ℝ) * ‖φ.test ξ‖ ^ 2 ≤ (1 / 2 : ℝ) * K := by
        linarith only [hb, hK]
      _ ≤ (1 / 2 : ℝ) *
          (K * Real.exp (-c * T) * residual T (‖ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = K * Real.exp (-c * T) *
          ((1 / 2 : ℝ) * residual T (‖ξ‖ ^ 2)) := by ring
  · rw [image_eq_zero_of_notMem_tsupport hξ, norm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
    exact mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le)
      (mul_nonneg (by norm_num) (residual_nonneg hT (sq_nonneg ‖ξ‖)))

/-- The exponential estimate relative to J. Both constants and the
threshold are uniform in the presentation and the spatial point. -/
theorem pointwise_decay_remainder (φ : Probe) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ᶠ T : ℝ in atTop, ∀ (X : Config) (P : Presentation X),
        X.HalfDensity → ∀ x : E4,
          (∫ t : E4, ‖discrepancy φ (X.translate t) x‖ ^ 2 ∂P.law) ≤
            K * Real.exp (-c * T) * P.remainder T := by
  obtain ⟨K, c, hK, hc, hg⟩ := pointwise_probe_domination φ
  refine ⟨K, c, hK, hc, ?_⟩
  filter_upwards [hg, eventually_ge_atTop T₀] with T hdom hT
  intro X P hd x
  have hJ := residual_modes P (P.size_pos hd) (P.density_eq hd) T hT
  refine hasSum_le ?_ (pointwise_parseval_hasSum P hd φ x).2
    (hJ.mul_left (K * Real.exp (-c * T)))
  intro ξ
  rw [norm_mul (φ.test ξ.val) (P.amplitude ξ.val), mul_pow,
    ← mul_assoc (1 / 4 : ℝ), ← mul_assoc (K * Real.exp (-c * T))]
  exact mul_le_mul_of_nonneg_right (hdom ξ.val)
    (sq_nonneg ‖P.amplitude ξ.val‖)

/-- The pointwise exponential estimate whenever J ≤ C b.
The estimate includes the case b = 0. -/
theorem pointwise_decay (φ : Probe) (C : ℝ) :
    ∃ Cφ cφ : ℝ, 0 < Cφ ∧ 0 < cφ ∧
      ∀ᶠ T : ℝ in atTop, ∀ (X : Config) (P : Presentation X),
        X.HalfDensity → ∀ b : ℝ, 0 ≤ b → P.remainder T ≤ C * b →
          ∀ x : E4,
            (∫ t : E4, ‖discrepancy φ (X.translate t) x‖ ^ 2 ∂P.law) ≤
              Cφ * Real.exp (-cφ * T) * b := by
  obtain ⟨K, c, hK, hc, hg⟩ := pointwise_decay_remainder φ
  have hC : 0 < max C 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨K * max C 1, c, mul_pos hK hC, hc, ?_⟩
  filter_upwards [hg] with T hT
  intro X P hd b hb hJ x
  have hJ' : P.remainder T ≤ max C 1 * b :=
    hJ.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hb)
  calc
    (∫ t : E4, ‖discrepancy φ (X.translate t) x‖ ^ 2 ∂P.law) ≤
        K * Real.exp (-c * T) * P.remainder T :=
      hT X P hd x
    _ ≤ K * Real.exp (-c * T) * (max C 1 * b) :=
      mul_le_mul_of_nonneg_left hJ'
        (mul_nonneg hK.le (Real.exp_pos _).le)
    _ = K * max C 1 * Real.exp (-c * T) * b := by ring

/-! ## The spatial Schwartz test convention of equation (14) -/

private theorem pointwise_amplitude_neg {X : Config}
    (P : Presentation X) (ξ : E4) :
    P.amplitude (-ξ) = star (P.amplitude ξ) := by
  have hw (y : E4) :
      reverseWave y (-ξ) = starRingEnd ℂ (reverseWave y ξ) := by
    change reverseWave y (-ξ) = star (reverseWave y ξ)
    rw [← wave_star y ξ, star_star]
    unfold reverseWave wave
    rw [inner_neg_right, Complex.ofReal_neg]
    congr 1
    ring
  change (P.size : ℂ)⁻¹ *
      (∑ j : Fin P.size, reverseWave (P.motif j) (-ξ)) =
    starRingEnd ℂ ((P.size : ℂ)⁻¹ *
      (∑ j : Fin P.size, reverseWave (P.motif j) ξ))
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  simp only [hw]

/-- Negating the nonzero dual modes preserves the amplitude norms. -/
private theorem pointwise_reflected_sum {X : Config}
    (P : Presentation X) (g : 𝓢(E4, ℂ)) :
    (∑' ξ : P.modes, ‖g (-ξ.val) * P.amplitude ξ.val‖ ^ 2) =
      ∑' ξ : P.modes, ‖g ξ.val * P.amplitude ξ.val‖ ^ 2 := by
  let n : P.modes → P.modes := fun ξ =>
    ⟨-ξ.val, ⟨neg_ne_zero.mpr ξ.property.1, by
      intro i
      obtain ⟨k, hk⟩ := ξ.property.2 i
      exact ⟨-k, by rw [inner_neg_left, hk, Int.cast_neg]⟩⟩⟩
  have hn (ξ : P.modes) : n (n ξ) = ξ :=
    Subtype.ext (neg_neg ξ.val)
  let e : P.modes ≃ P.modes :=
    { toFun := n
      invFun := n
      left_inv := hn
      right_inv := hn }
  refine Eq.trans ?_ (e.tsum_eq
    (fun ξ : P.modes => ‖g ξ.val * P.amplitude ξ.val‖ ^ 2))
  refine tsum_congr fun ξ => ?_
  change ‖g (-ξ.val) * P.amplitude ξ.val‖ ^ 2 =
    ‖g (-ξ.val) * P.amplitude (-ξ.val)‖ ^ 2
  rw [norm_mul (g (-ξ.val)) (P.amplitude ξ.val),
    norm_mul (g (-ξ.val)) (P.amplitude (-ξ.val)),
    pointwise_amplitude_neg P ξ.val, norm_star]

/-- Fourier inversion supplies the probe representing a given spatial
Schwartz test. Reflection preserves compact support inside the unit ball. -/
private theorem pointwise_spatial_probe (f : 𝓢(E4, ℂ))
    (hk : HasCompactSupport (𝓕 f : 𝓢(E4, ℂ)))
    (hs : tsupport (𝓕 f : 𝓢(E4, ℂ)) ⊆ Metric.ball (0 : E4) 1) :
    ∃ φ : Probe, (∀ ξ : E4, φ.test ξ = (𝓕 f) (-ξ)) ∧
      ∀ (Y : Config) (x : E4), discrepancy φ Y x =
        (∑' j : Y.Site, f (x - Y.pos j)) -
          (1 / 2 : ℂ) * (𝓕 f) 0 := by
  let F : 𝓢(E4, ℂ) := 𝓕 f
  let g : 𝓢(E4, ℂ) := 𝓕⁻ f
  have hg (ξ : E4) : g ξ = F (-ξ) := rfl
  have hK : IsCompact ((fun ξ : E4 => -ξ) '' tsupport F) :=
    hk.isCompact.image continuous_neg
  have hsub : tsupport g ⊆ (fun ξ : E4 => -ξ) '' tsupport F := by
    refine closure_minimal (fun ξ hξ => ?_) hK.isClosed
    change g ξ ≠ 0 at hξ
    rw [hg ξ] at hξ
    exact ⟨-ξ, subset_tsupport F
      (show -ξ ∈ Function.support F from hξ), neg_neg ξ⟩
  have hcomp : HasCompactSupport g := by
    rw [HasCompactSupport]
    exact hK.of_isClosed_subset (isClosed_tsupport g) hsub
  have hball : tsupport g ⊆ Metric.ball (0 : E4) 1 := by
    intro ξ hξ
    obtain ⟨η, hη, rfl⟩ := hsub hξ
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hs hη
  refine ⟨⟨g, hcomp, hball⟩, hg, ?_⟩
  intro Y x
  have hfg : 𝓕 g = f := FourierTransform.fourier_fourierInv_eq f
  change (∑' j : Y.Site, (𝓕 g) (x - Y.pos j)) -
      (1 / 2 : ℂ) * g 0 =
    (∑' j : Y.Site, f (x - Y.pos j)) -
      (1 / 2 : ℂ) * F 0
  rw [hfg, hg 0, neg_zero]

set_option maxHeartbeats 800000 in
/-- The equality in (14), for every spatial point and every Schwartz
test whose Fourier transform is compactly supported in the open unit ball. -/
theorem pointwise_parseval_schwartz {X : Config} (P : Presentation X)
    (hd : X.HalfDensity) (f : 𝓢(E4, ℂ))
    (hk : HasCompactSupport (𝓕 f : 𝓢(E4, ℂ)))
    (hs : tsupport (𝓕 f : 𝓢(E4, ℂ)) ⊆ Metric.ball (0 : E4) 1)
    (x : E4) :
    (∫ t : E4,
      ‖(∑' j : X.Site, f (x - (X.pos j + t))) -
        (1 / 2 : ℂ) * (𝓕 f) 0‖ ^ 2 ∂P.law) =
      (1 / 4 : ℝ) *
        ∑' ξ : P.modes, ‖(𝓕 f) ξ.val * P.amplitude ξ.val‖ ^ 2 := by
  obtain ⟨φ, hφ, hdφ⟩ := pointwise_spatial_probe f hk hs
  have he := pointwise_parseval P hd φ x
  simp_rw [hdφ, hφ] at he
  rw [pointwise_reflected_sum P (𝓕 f)] at he
  exact he

set_option maxHeartbeats 1000000 in
/-- Equation (14) with the bad mass of the presentation as b.
The constants are independent of the configuration, period, motif,
bad-cube tolerance and spatial point. -/
theorem pointwise_fourteen (f : 𝓢(E4, ℂ))
    (hk : HasCompactSupport (𝓕 f : 𝓢(E4, ℂ)))
    (hs : tsupport (𝓕 f : 𝓢(E4, ℂ)) ⊆ Metric.ball (0 : E4) 1)
    (C : ℝ) :
    ∃ Cφ cφ : ℝ, 0 < Cφ ∧ 0 < cφ ∧
      ∀ᶠ T : ℝ in atTop, ∀ (X : Config) (P : Presentation X),
        X.HalfDensity → ∀ θ : ℝ,
        P.remainder T ≤ C * P.badMass θ → ∀ x : E4,
          (∫ t : E4,
            ‖(∑' j : X.Site, f (x - (X.pos j + t))) -
              (1 / 2 : ℂ) * (𝓕 f) 0‖ ^ 2 ∂P.law) =
            (1 / 4 : ℝ) *
              (∑' ξ : P.modes,
                ‖(𝓕 f) ξ.val * P.amplitude ξ.val‖ ^ 2) ∧
          (1 / 4 : ℝ) *
              (∑' ξ : P.modes,
                ‖(𝓕 f) ξ.val * P.amplitude ξ.val‖ ^ 2) ≤
            Cφ * Real.exp (-cφ * T) * P.badMass θ := by
  obtain ⟨φ, _, hdφ⟩ := pointwise_spatial_probe f hk hs
  obtain ⟨Cφ, cφ, hCφ, hcφ, hg⟩ := pointwise_decay φ C
  refine ⟨Cφ, cφ, hCφ, hcφ, ?_⟩
  filter_upwards [hg] with T hT
  intro X P hd θ hJ x
  have he := pointwise_parseval_schwartz P hd f hk hs x
  have hb := hT X P hd (P.badMass θ) (P.badMass_nonneg θ) hJ x
  simp_rw [hdφ] at hb
  exact ⟨he, he.symm.le.trans hb⟩

end FourierGaps
