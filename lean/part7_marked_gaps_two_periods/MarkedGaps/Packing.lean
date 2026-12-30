-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.WindowBump
public import MarkedGaps.WindowMeasure

/-!
# The unweighted planar intensity bound

Version 1.00. Apply the planar Fourier certificate to normalized windows.
The diagonal gives the lower estimate, and the gap leaves only a small
error near the unit circle in the upper estimate.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.Packing

set_option autoImplicit false

open FourierTransform MeasureTheory Metric
open scoped ComplexConjugate InnerProductSpace SchwartzMap

variable {X : Marked} {c : X.Site → ℂ} {u ε : ℝ}

private theorem countable_site (X : Marked) : Countable X.Site := by
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n : ℕ => (X.finite n).countable)).mono ?_
  intro i _
  obtain ⟨n, hn⟩ := exists_nat_gt ‖X.pos i‖
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

private theorem continuous_wave (p : Plane) : Continuous (Window.wave p) := by
  unfold Window.wave
  exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))

private theorem wave_sub (p q x : Plane) :
    Window.wave (p - q) x = Window.wave p x * conj (Window.wave q x) := by
  unfold Window.wave
  rw [inner_sub_right, show -(⟪x, p⟫_ℝ - ⟪x, q⟫_ℝ) = -⟪x, p⟫_ℝ - -⟪x, q⟫_ℝ by abel,
    AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

private theorem continuous_amp (hc : Summable c) :
    Continuous (Window.amp X (fun _ => 1) c) := by
  unfold Window.amp
  exact continuous_tsum (fun i => continuous_const.mul (continuous_wave (X.pos i)))
    hc.norm (fun i x => by simp [Window.wave])

private def pairTerm (X : Marked) (c : X.Site → ℂ) (f : 𝓢(Plane, ℂ))
    (ij : X.Site × X.Site) (x : Plane) : ℂ :=
  c ij.1 * conj (c ij.2) * (Window.wave (X.pos ij.1 - X.pos ij.2) x * f x)

private theorem hasSum_pairTerm (hc : Summable c) (f : 𝓢(Plane, ℂ)) (x : Plane) :
    HasSum (fun ij => pairTerm X c f ij x)
      (f x * (↑(‖Window.amp X (fun _ => 1) c x‖ ^ 2) : ℂ)) := by
  let a := fun i => c i * (1 : ℂ) * Window.wave (X.pos i) x
  have ha : Summable a := hc.norm.of_norm_bounded fun i => by simp [a, Window.wave]
  have hconj := Complex.hasSum_conj'.mpr ha.hasSum
  have hs := (ha.hasSum.mul hconj
    (summable_mul_of_summable_norm ha.norm hconj.summable.norm)).mul_left (f x)
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  change HasSum _ (f x * ((∑' i, a i) * conj (∑' i, a i)))
  refine hs.congr_fun fun ij => ?_
  simp only [pairTerm, wave_sub, a, map_mul, mul_one]
  ring

private theorem integral_pairTerm (X : Marked) (c : X.Site → ℂ)
    (f : 𝓢(Plane, ℂ)) (ij : X.Site × X.Site) :
    (∫ x, pairTerm X c f ij x) =
      c ij.1 * conj (c ij.2) * (𝓕 f) (X.pos ij.1 - X.pos ij.2) := by
  rw [SchwartzMap.fourier_coe f, Real.fourier_eq]
  simp only [pairTerm, Window.wave, Circle.smul_def, smul_eq_mul, integral_const_mul]

/-- Absolute summability over occurrences permits integration of the whole
pair expansion, including when two different occurrences coincide. -/
theorem hasSum_fourier_pairs (hc : Summable c) (f : 𝓢(Plane, ℂ))
    (hreal : ∀ x, (f x).im = 0) :
    HasSum (fun ij : X.Site × X.Site =>
      (c ij.1 * conj (c ij.2) * (𝓕 f) (X.pos ij.1 - X.pos ij.2)).re)
      (∫ x, (f x).re * ‖Window.amp X (fun _ => 1) c x‖ ^ 2) := by
  let _ : Countable X.Site := countable_site X
  let b (ij : X.Site × X.Site) := ‖c ij.1‖ * ‖c ij.2‖
  have hb : Summable b :=
    hc.norm.mul_of_nonneg hc.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs : HasSum (fun ij => ∫ x, pairTerm X c f ij x)
      (∫ x, f x * (↑(‖Window.amp X (fun _ => 1) c x‖ ^ 2) : ℂ)) := by
    refine hasSum_integral_of_dominated_convergence (F := pairTerm X c f)
      (fun ij x => b ij * ‖f x‖) ?_ ?_ ?_ ?_ (ae_of_all _ (hasSum_pairTerm hc f))
    · intro ij
      exact (continuous_const.mul ((continuous_wave _).mul f.continuous)).aestronglyMeasurable
    · intro ij
      exact ae_of_all _ fun x => by simp [pairTerm, b, Window.wave]
    · exact ae_of_all _ fun x => hb.mul_right ‖f x‖
    · simp_rw [tsum_mul_right]
      exact (f.integrable (μ := volume)).norm.const_mul _
  have heq (x : Plane) :
      f x * (↑(‖Window.amp X (fun _ => 1) c x‖ ^ 2) : ℂ) =
        ↑((f x).re * ‖Window.amp X (fun _ => 1) c x‖ ^ 2) := by
    rw [Complex.ofReal_mul]
    exact congrArg (· * _) (Complex.ext rfl (hreal x))
  simp_rw [integral_pairTerm, heq] at hs
  rw [integral_complex_ofReal] at hs
  exact Complex.hasSum_re hs

/-- The diagonal contribution of a normalized window is exactly the intensity. -/
theorem diagonal_bound (hc : Window.Normalized X u c) (f : 𝓢(Plane, ℂ))
    (hreal : ∀ x, (f x).im = 0) (hzero : (𝓕 f) 0 = 1)
    (hpos : ∀ ξ, 0 ≤ ((𝓕 f) ξ).re) :
    u ≤ ∫ x, (f x).re * ‖Window.amp X (fun _ => 1) c x‖ ^ 2 := by
  let P (ij : X.Site × X.Site) :=
    (c ij.1 * conj (c ij.2) * (𝓕 f) (X.pos ij.1 - X.pos ij.2)).re
  have hP (ij : X.Site × X.Site) : 0 ≤ P ij := by
    simp only [P, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      (hc.2.1 _).2, neg_zero, mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_nonneg (mul_nonneg (hc.2.1 _).1 (hc.2.1 _).1) (hpos _)
  have hd : P ∘ (fun i => (i, i)) = fun i => ‖c i‖ ^ 2 := by
    funext i
    simp only [Function.comp_apply, P, sub_self, hzero, mul_one,
      Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hs := hasSum_fourier_pairs hc.1 f hreal
  have h := tsum_comp_le_tsum_of_inj hs.summable hP
    (i := fun i => (i, i)) (fun _ _ he => congrArg Prod.fst he)
  change (∑' i, (P ∘ fun i => (i, i)) i) ≤ ∑' ij, P ij at h
  rw [hd, hc.2.2.tsum_eq] at h
  exact h.trans_eq hs.tsum_eq

/-- The same finite cover works for all locally finite measures satisfying
the half-disc cap. In particular the constant is independent of the window. -/
theorem compact_cap {K : Set Plane} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure Plane, IsLocallyFiniteMeasure μ →
      (∀ z : Plane, μ.real (ball z (1 / 2)) ≤ 1) → μ.real K ≤ C := by
  let B := fun z : Plane => ball z (1 / 2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B (fun _ => isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩)
  refine ⟨s.card + 1, by positivity, ?_⟩
  intro μ hμ hcap
  have hfin : μ (⋃ z ∈ s, B z) ≠ ⊤ :=
    (measure_biUnion_lt_top (μ := μ) (f := B) s.finite_toSet
      (fun _ _ => measure_ball_lt_top)).ne
  calc
    μ.real K ≤ μ.real (⋃ z ∈ s, B z) := measureReal_mono hs hfin
    _ ≤ ∑ z ∈ s, μ.real (B z) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ s, (1 : ℝ) := Finset.sum_le_sum fun z _ => hcap z
    _ ≤ s.card + 1 := by simp

/-- A positive superlevel set of the test is a compact subset of the
open unit disc, so it misses an entire inner boundary layer. -/
private theorem small_layer {g : Plane → ℝ} (hg : Continuous g)
    (hout : ∀ x, 1 ≤ ‖x‖ → g x ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      (∀ x, ‖x‖ < ε → g x ≤ g 0 + δ) ∧
      (∀ x, 1 - ε ≤ ‖x‖ → g x ≤ δ) := by
  obtain ⟨r, hr, hr0⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) δ hδ
  let K := {x : Plane | δ ≤ g x}
  have hsmall (x : Plane) (hx : x ∈ K) : ‖x‖ < 1 :=
    lt_of_not_ge fun h => hδ.not_ge ((show δ ≤ g x from hx).trans (hout x h))
  have hK : IsCompact K := (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
    (isClosed_le continuous_const hg) fun x hx => by
      rw [mem_closedBall, dist_zero_right]
      exact (hsmall x hx).le
  obtain ⟨R, hR, hRK⟩ : ∃ R : ℝ, R < 1 ∧ ∀ x ∈ K, ‖x‖ ≤ R := by
    by_cases h : K.Nonempty
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
      exact ⟨‖x‖, hsmall x hx, fun _ hy => hmax hy⟩
    · exact ⟨0, zero_lt_one, fun x hx => (h ⟨x, hx⟩).elim⟩
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (show (0 : ℝ) < min (1 / 2) (min r (1 - R)) by
      exact lt_min (by norm_num) (lt_min hr (sub_pos.mpr hR)))
  obtain ⟨hhalf, her, heR⟩ := (and_congr_right' lt_min_iff).mp (lt_min_iff.mp hε')
  refine ⟨ε, hε, hhalf, ?_, ?_⟩
  · intro x hx
    have hh := hr0 (x := x) (by rw [dist_zero_right]; exact hx.trans her)
    rw [Real.dist_eq] at hh
    linarith [(abs_lt.mp hh).2]
  · intro x hx
    exact le_of_not_gt fun h => by linarith [hRK x h.le]

private def density (X : Marked) (c : X.Site → ℂ) (u : ℝ) (x : Plane) : ℝ :=
  ‖Window.amp X (fun _ => 1) c x‖ ^ 2 / u ^ 2

private theorem continuous_density (hc : Summable c) (u : ℝ) :
    Continuous (density X c u) :=
  ((continuous_amp hc).norm.pow 2).div_const _

private theorem integrable_density_mul (hc : Summable c) (u : ℝ)
    {g : Plane → ℝ} (hg : Integrable g) :
    Integrable (fun x => g x * density X c u x) := by
  refine hg.mul_bdd (c := (∑' i, ‖c i‖) ^ 2 / u ^ 2)
    (continuous_density hc u).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h : ‖Window.amp X (fun _ => 1) c x‖ ≤ ∑' i, ‖c i‖ := by
    have hs : Summable (fun i => ‖c i * (1 : ℂ) * Window.wave (X.pos i) x‖) := by
      simpa [Window.wave] using hc.norm
    simpa [Window.wave, Window.amp] using norm_tsum_le_tsum_norm hs
  rw [density, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)

/-- On the intermediate region the spectral density vanishes. Thus the
error term only needs the mass of a fixed bounded disc. -/
private theorem density_majorant (hε : 0 < ε) (hu : 0 < u)
    (hgap : X.Gap (fun _ => 1) 1 (u : ℂ)) {g : Plane → ℝ} (h0 : 0 ≤ g 0)
    (hout : ∀ x, 1 ≤ ‖x‖ → g x ≤ 0) {δ : ℝ}
    (hnear : ∀ x, ‖x‖ < ε → g x ≤ g 0 + δ)
    (hlayer : ∀ x, 1 - ε ≤ ‖x‖ → g x ≤ δ) (x : Plane) :
    g x * density X (WindowBump.coeffs X hε) u x ≤
      g 0 * ‖WindowBump.bump hε x‖ ^ 2 +
      δ * (ball (0 : Plane) 1).indicator (density X (WindowBump.coeffs X hε) u) x := by
  have hd : 0 ≤ density X (WindowBump.coeffs X hε) u x :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb := mul_nonneg h0 (sq_nonneg ‖WindowBump.bump hε x‖)
  by_cases hx : x ∈ ball (0 : Plane) 1
  · rw [Set.indicator_of_mem hx]
    by_cases hs : ‖x‖ < 1 - ε
    · have he : density X (WindowBump.coeffs X hε) u x = ‖WindowBump.bump hε x‖ ^ 2 :=
        WindowBump.density_unmarked hε hu hgap hs
      rw [he, ← add_mul]
      by_cases hn : ‖x‖ < ε
      · exact mul_le_mul_of_nonneg_right (hnear x hn) (sq_nonneg _)
      · have hz : WindowBump.bump hε x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hm
          exact hn (by simpa [mem_ball] using WindowBump.tsupport_bump hε hm)
        simp [hz]
    · exact (mul_le_mul_of_nonneg_right (hlayer x (le_of_not_gt hs)) hd).trans
        (le_add_of_nonneg_left hb)
  · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
    rw [mem_ball, dist_zero_right, not_lt] at hx
    exact (mul_nonpos_of_nonpos_of_nonneg (hout x hx) hd).trans hb

/-- Test the spectral measure once the window fits the prescribed
neighborhoods of the origin and the unit circle. -/
theorem spectrum_upper (hε : 0 < ε) (hhalf : ε < 1 / 2) (hu : 0 < u)
    (hgap : X.Gap (fun _ => 1) 1 (u : ℂ)) {g : Plane → ℝ} (hg : Integrable g)
    (h0 : 0 ≤ g 0) (hout : ∀ x, 1 ≤ ‖x‖ → g x ≤ 0) {δ : ℝ}
    (hnear : ∀ x, ‖x‖ < ε → g x ≤ g 0 + δ)
    (hlayer : ∀ x, 1 - ε ≤ ‖x‖ → g x ≤ δ) :
    (∫ x, g x ∂Window.spectrum X (fun _ => 1) (WindowBump.coeffs X hε) u) ≤
      g 0 + δ * (Window.spectrum X (fun _ => 1) (WindowBump.coeffs X hε) u).real
        (ball (0 : Plane) 1) := by
  let c := WindowBump.coeffs X hε
  let d := density X c u
  let B := ball (0 : Plane) 1
  let b := fun x => ‖WindowBump.bump hε x‖ ^ 2
  have hc : Summable c := (WindowBump.normalized hε hhalf hgap).1
  have ha := continuous_amp hc
  have hb1 : (∫ x, b x) = 1 := WindowBump.integral_norm_sq_bump hε
  have hb : Integrable b := Integrable.of_integral_ne_zero (hb1.trans_ne one_ne_zero)
  have hdB : IntegrableOn d B :=
    ((continuous_density hc u).continuousOn.integrableOn_compact
      isBounded_ball.isCompact_closure).mono_set subset_closure
  have hd : Integrable (B.indicator d) := hdB.integrable_indicator measurableSet_ball
  calc
    _ = ∫ x, g x * d x := by
      rw [WindowMeasure.integral_spectrum u ha, ← integral_div]
      simp only [d, density, c, mul_div_assoc]
    _ ≤ ∫ x, g 0 * b x + δ * B.indicator d x :=
      integral_mono (integrable_density_mul hc u hg)
        ((hb.const_mul _).add (hd.const_mul _))
        (density_majorant hε hu hgap h0 hout hnear hlayer)
    _ = _ := by
      rw [integral_add (hb.const_mul _) (hd.const_mul _), integral_const_mul,
        integral_const_mul, integral_indicator measurableSet_ball,
        hb1, mul_one,
        WindowMeasure.spectrum_real u ha isOpen_ball isBounded_ball, ← integral_div]
      rfl

/-- A real Schwartz test with nonnegative transform normalized at zero
bounds the reciprocal intensity. The estimate uses no rotational symmetry. -/
theorem one_div_le_of_test (f : 𝓢(Plane, ℂ)) (hreal : ∀ x, (f x).im = 0)
    (h0 : 0 ≤ (f 0).re) (hzero : (𝓕 f) 0 = 1)
    (hout : ∀ x, 1 ≤ ‖x‖ → (f x).re ≤ 0) (hpos : ∀ ξ, 0 ≤ ((𝓕 f) ξ).re)
    (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 (u : ℂ))
    (hcap : ∀ {ε : ℝ} (hε : 0 < ε), ε < 1 / 2 → ∀ z : Plane,
      (Window.spectrum X (fun _ => 1) (WindowBump.coeffs X hε) u).real
        (Metric.ball z (1 / 2)) ≤ 1) :
    1 / u ≤ (f 0).re := by
  obtain ⟨C, hC, hbound⟩ := compact_cap (isCompact_closedBall (0 : Plane) 1)
  refine le_of_forall_pos_le_add fun t ht => ?_
  have hδ := div_pos ht hC
  obtain ⟨ε, hε, hhalf, hnear, hlayer⟩ :=
    small_layer (Complex.continuous_re.comp f.continuous) hout hδ
  let c := WindowBump.coeffs X hε
  let μ := Window.spectrum X (fun _ => 1) c u
  have hc : Window.Normalized X u c := WindowBump.normalized hε hhalf hgap
  have ha := continuous_amp hc.1
  have hμ : IsLocallyFiniteMeasure μ := WindowMeasure.isLocallyFiniteMeasure_spectrum u ha
  have hB : μ.real (ball (0 : Plane) 1) ≤ C :=
    (measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne).trans
      (hbound μ hμ (hcap hε hhalf))
  calc
    1 / u = u / u ^ 2 := by field_simp
    _ ≤ (∫ x, (f x).re * ‖Window.amp X (fun _ => 1) c x‖ ^ 2) / u ^ 2 :=
      div_le_div_of_nonneg_right (diagonal_bound hc f hreal hzero hpos) (sq_nonneg _)
    _ = ∫ x, (f x).re ∂μ := (WindowMeasure.integral_spectrum u ha (fun x => (f x).re)).symm
    _ ≤ (f 0).re + t / C * μ.real (ball (0 : Plane) 1) :=
      spectrum_upper hε hhalf hu hgap (g := fun x => (f x).re) f.integrable.re h0
        hout hnear hlayer
    _ ≤ (f 0).re + t / C * C :=
      add_le_add_right (mul_le_mul_of_nonneg_left hB hδ.le) _
    _ = (f 0).re + t := by rw [div_mul_cancel₀ _ hC.ne']

/-- The planar intensity bound of Part III, conditional on the sharp
planar Fourier certificate and the sampling cap for unmarked windows. -/
theorem intensity_bound (cert : OpenAICertificate) {X : Marked} {u : ℝ}
    (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 (u : ℂ))
    (hcap : ∀ {ε : ℝ} (hε : 0 < ε), ε < 1 / 2 → ∀ z : Plane,
      (Window.spectrum X (fun _ => 1) (WindowBump.coeffs X hε) u).real
        (Metric.ball z (1 / 2)) ≤ 1) :
    Real.sqrt 3 / 2 ≤ u := by
  obtain ⟨f, _, hreal, hf0, hzero, hout, hpos⟩ := cert
  have h0 : (f 0).re = 2 / Real.sqrt 3 := by rw [hf0, Complex.ofReal_re]
  have h := one_div_le_of_test f hreal (by rw [h0]; positivity) hzero hout
    (fun ξ => (hpos ξ).1) hu hgap hcap
  rw [h0, div_le_div_iff₀ hu (by positivity)] at h
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)

end MarkedGaps.Packing
