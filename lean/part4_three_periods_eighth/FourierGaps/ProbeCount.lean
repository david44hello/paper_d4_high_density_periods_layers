-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ProbeSeries
public import FourierGaps.Parseval

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory FourierTransform Filter
open scoped InnerProductSpace SchwartzMap Topology

set_option maxHeartbeats 1800000 in
theorem probe_count (φ : Probe) (c : ℝ) (hc : 0 < c)
    (hp : ∀ x : E4, 0 ≤ ((𝓕 φ.test) x).re)
    (hb : ∀ x : E4, ‖x‖ ≤ 5 → c ≤ ((𝓕 φ.test) x).re) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : Config) (P : Presentation X),
      0 < P.size →
      volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ) →
      ∀ p : E4,
        (((X.translate (-p)).window 3).card : ℝ) ^ 2 ≤
          K * (1 + (2 + ‖p‖) ^ 8 * φ.error X) := by
  classical
  let a : ℂ := (1 / 2 : ℂ) * φ.test 0
  let V : ℝ := volume.real (Metric.ball (0 : E4) 1)
  have hV : 0 < V := by
    change 0 < (volume (Metric.ball (0 : E4) 1)).toReal
    exact ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume
        (Metric.nonempty_ball.mpr (by norm_num))).ne'
      measure_ball_lt_top.ne
  refine ⟨2 * (V * ‖a‖ ^ 2 + 1) / (V * c ^ 2), by positivity, ?_⟩
  intro X P hm hv p
  let W : Finset X.Site := (X.translate (-p)).window 3
  let f : E4 → X.Site → ℂ := fun x j => (𝓕 φ.test) (x - X.pos j)
  let S : E4 → ℂ := fun x => ∑' j : X.Site, f x j
  let D : E4 → ℂ := fun x => S x - a
  let F : E4 → ℝ := fun x => (1 + ‖x‖)⁻¹ ^ 8 * ‖D x‖ ^ 2
  have hF0 (x : E4) : 0 ≤ F x := by
    dsimp only [F]
    positivity

  -- The finite Fourier expansion gives a uniform bound for the discrepancy.
  have hF : Integrable F volume := by
    obtain ⟨A, _, hA⟩ := probe_series P hm hv φ
    let b : P.modes → ℂ := fun ξ =>
      (1 / 2 : ℂ) * φ.test ξ.val * star (P.amplitude ξ.val)
    let e : P.modes → E4 → ℂ := fun ξ x =>
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ.val⟫_ℝ : ℂ))
    have hD : D = fun x : E4 => ∑ ξ ∈ A, b ξ * e ξ x := by
      funext x
      simpa only [D, S, f, a, b, e, add_zero, inner_zero_left,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hA x 0
    have he (ξ : P.modes) (x : E4) : ‖e ξ x‖ = 1 := by
      simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hDc : Continuous D := by
      rw [hD]
      dsimp only [e]
      fun_prop
    refine (spatial_weight_integrable.mul_const
      ((∑ ξ ∈ A, ‖b ξ‖) ^ 2)).mono' ?_ ?_
    · have hw : Continuous (fun x : E4 => (1 + ‖x‖)⁻¹ ^ 8) := by
        fun_prop (disch := intro x; positivity)
      exact (hw.mul (hDc.norm.pow 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      have hsum : ‖D x‖ ≤ ∑ ξ ∈ A, ‖b ξ‖ := by
        rw [hD]
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_mul, he, mul_one, le_refl]
      change ‖F x‖ ≤ (1 + ‖x‖)⁻¹ ^ 8 * (∑ ξ ∈ A, ‖b ξ‖) ^ 2
      rw [Real.norm_of_nonneg (hF0 x)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg (D x)) hsum 2) (by positivity)

  -- Absolute convergence permits comparison with any finite set of occurrences.
  have hs (x : E4) : Summable (f x) := by
    rw [← P.label.summable_iff]
    refine Summable.of_norm ?_
    change Summable (fun q : Fin P.size × (Fin 4 → ℤ) =>
      ‖(𝓕 φ.test) (x - X.pos (P.label q))‖)
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨?_, (hasSum_fintype _).summable⟩
    intro i
    refine (summable_lattice_norm_schwartz P.basis P.independent
      (𝓕⁻ φ.test) (P.motif i - x)).congr ?_
    intro n
    change ‖(𝓕 φ.test) (-(P.motif i - x + latticeShift P.basis n))‖ =
      ‖(𝓕 φ.test) (x - X.pos (P.label (i, n)))‖
    rw [P.sites, show -(P.motif i - x + latticeShift P.basis n) =
      x - (P.motif i + latticeShift P.basis n) by abel]

  have hcount (x : E4) (hx : x ∈ Metric.ball p 1) :
      (W.card : ℝ) * c ≤ (S x).re := by
    have ht : Tendsto (fun s : Finset X.Site => ∑ j ∈ s, f x j)
        atTop (𝓝 (S x)) := (hs x).hasSum
    refine ge_of_tendsto ((Complex.continuous_re.tendsto (S x)).comp ht) ?_
    filter_upwards [eventually_ge_atTop W] with s hWs
    change (W.card : ℝ) * c ≤ (∑ j ∈ s, f x j).re
    have hre : (∑ j ∈ s, f x j).re = ∑ j ∈ s, (f x j).re :=
      map_sum Complex.reCLM (f x) s
    rw [hre]
    calc
      (W.card : ℝ) * c = ∑ _j ∈ W, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ W, (f x j).re := by
        refine Finset.sum_le_sum fun j hj => ?_
        refine hb (x - X.pos j) ?_
        have hj' : ‖X.pos j + -p‖ < 3 :=
          (Config.mem_window (X := X.translate (-p)) (r := 3) (i := j)).mp hj
        rw [← sub_eq_add_neg, ← dist_eq_norm, dist_comm] at hj'
        rw [← dist_eq_norm]
        linarith only [Metric.mem_ball.mp hx, hj', dist_triangle x p (X.pos j)]
      _ ≤ ∑ j ∈ s, (f x j).re :=
        Finset.sum_le_sum_of_subset_of_nonneg hWs
          (fun j _ _ => hp (x - X.pos j))

  let R : ℝ := (2 + ‖p‖) ^ 8
  let L : ℝ := ((W.card : ℝ) * c) ^ 2 - 2 * ‖a‖ ^ 2
  have hR : 0 ≤ R := by
    dsimp only [R]
    positivity

  -- On the unit ball the reciprocal weight costs at most R.
  have hlocal (x : E4) (hx : x ∈ Metric.ball p 1) :
      L ≤ 2 * R * F x := by
    have hsc : (W.card : ℝ) * c ≤ ‖D x‖ + ‖a‖ := by
      calc
        (W.card : ℝ) * c ≤ (S x).re := hcount x hx
        _ ≤ ‖S x‖ := Complex.re_le_norm (S x)
        _ = ‖D x + a‖ := by
          dsimp only [D]
          rw [sub_add_cancel]
        _ ≤ ‖D x‖ + ‖a‖ := norm_add_le _ _
    have hsq : ((W.card : ℝ) * c) ^ 2 ≤ (‖D x‖ + ‖a‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsc 2
    have hxp : ‖x - p‖ < 1 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hnorm : 1 + ‖x‖ ≤ 2 + ‖p‖ := by
      have ht := norm_add_le (x - p) p
      rw [sub_add_cancel] at ht
      linarith only [hxp, ht]
    have hpow : (1 + ‖x‖) ^ 8 ≤ R :=
      pow_le_pow_left₀ (by positivity) hnorm 8
    have hw : ‖D x‖ ^ 2 ≤ R * F x := by
      calc
        ‖D x‖ ^ 2 = (1 + ‖x‖) ^ 8 * F x := by
          have hne : (1 + ‖x‖) ^ 8 ≠ 0 := by positivity
          dsimp only [F]
          rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ ≤ R * F x := mul_le_mul_of_nonneg_right hpow (hF0 x)
    dsimp only [L]
    nlinarith only [hsq, sq_nonneg (‖D x‖ - ‖a‖), hw]

  -- Integrate the constant lower bound on the ball and use positivity outside.
  have hvol : volume.real (Metric.ball p 1) = V := by
    simp only [V, Measure.real_def, InnerProductSpace.volume_ball]
  have hbound : V * L ≤ 2 * R * φ.error X := by
    have hmeas : MeasurableSet (Metric.ball p 1) :=
      Metric.isOpen_ball.measurableSet
    have hi : Integrable ((Metric.ball p 1).indicator (fun _ : E4 => L)) volume :=
      (integrable_indicator_iff hmeas).mpr
        (integrableOn_const measure_ball_lt_top.ne)
    calc
      V * L = ∫ x : E4, (Metric.ball p 1).indicator (fun _ : E4 => L) x := by
        rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul]
        change V * L = volume.real (Metric.ball p 1) * L
        rw [hvol]
      _ ≤ ∫ x : E4, 2 * R * F x := by
        refine integral_mono hi (hF.const_mul (2 * R)) ?_
        intro x
        by_cases hx : x ∈ Metric.ball p 1
        · rw [Set.indicator_of_mem hx]
          exact hlocal x hx
        · rw [Set.indicator_of_notMem hx]
          exact mul_nonneg (mul_nonneg (by norm_num) hR) (hF0 x)
      _ = 2 * R * φ.error X := by
        change (∫ x : E4, 2 * R * F x) = 2 * R * (∫ x : E4, F x)
        rw [integral_const_mul]

  have herr : 0 ≤ φ.error X := by
    change 0 ≤ ∫ x : E4, F x
    exact integral_nonneg hF0
  change (W.card : ℝ) ^ 2 ≤
    2 * (V * ‖a‖ ^ 2 + 1) / (V * c ^ 2) * (1 + R * φ.error X)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (show 0 < V * c ^ 2 by positivity)).mpr
  calc
    (W.card : ℝ) ^ 2 * (V * c ^ 2) = V * L + 2 * V * ‖a‖ ^ 2 := by
      dsimp only [L]
      ring
    _ ≤ 2 * R * φ.error X + 2 * V * ‖a‖ ^ 2 :=
      add_le_add hbound le_rfl
    _ ≤ 2 * R * φ.error X + 2 * V * ‖a‖ ^ 2 +
        (2 + 2 * V * ‖a‖ ^ 2 * (R * φ.error X)) :=
      le_add_of_nonneg_right (by positivity)
    _ = 2 * (V * ‖a‖ ^ 2 + 1) * (1 + R * φ.error X) := by ring

end FourierGaps
