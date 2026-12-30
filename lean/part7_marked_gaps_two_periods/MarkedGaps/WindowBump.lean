-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Window

/-!
# Compactly supported windows for marked Fourier gaps
Version 1.00. A single normalized autocorrelation supplies the coefficients
for all weights. Translating the test costs only its support radius.

Use `coeffs X hε` and `bump hε` for the explicit construction, or `exists_window`
for the simultaneous conclusions. The translation formula `hasSum_wave_of_gap`
also applies to arbitrary Schwartz tests supported in the small disc.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.WindowBump

set_option autoImplicit false

open FourierTransform MeasureTheory
open scoped ComplexConjugate InnerProductSpace SchwartzMap

variable {X : Marked} {u ε k : ℝ} {g : 𝓢(Plane, ℂ)}

/-- Fourier samples indexed by occurrences, including any multiplicities. -/
def samples (X : Marked) (g : 𝓢(Plane, ℂ)) (i : X.Site) : ℂ := (𝓕 g) (X.pos i)

/-- Translate the test by `ξ`. The phase has the negative sign of `Window.wave`. -/
theorem hasSum_wave_of_gap {w : X.Site → ℂ} {mass : ℂ}
    (hgap : X.Gap w k mass) (hs : tsupport g ⊆ Metric.ball (0 : Plane) ε)
    {ξ : Plane} (hξ : ‖ξ‖ < k - ε) :
    HasSum (fun i => samples X g i * w i * Window.wave (X.pos i) ξ) (mass * g (-ξ)) := by
  have hc : HasCompactSupport (g ∘ fun x => x + -ξ) :=
    (DiscTrace.compact_of_disc hs).comp_homeomorph (Homeomorph.addRight (-ξ))
  let t := hc.toSchwartzMap ((g.smooth ⊤).comp (contDiff_id.add contDiff_const))
  have ht : tsupport t ⊆ Metric.ball (0 : Plane) k := by
    intro x hx
    have hx' : x + -ξ ∈ tsupport g :=
      tsupport_comp_subset_preimage g (f := fun y => y + -ξ) (by fun_prop) hx
    have hdist : dist x ξ < ε := by
      rw [dist_eq_norm, sub_eq_add_neg]
      simpa only [Metric.mem_ball, dist_zero_right] using hs hx'
    rw [Metric.mem_ball]
    exact (dist_triangle x ξ 0).trans_lt (by rw [dist_zero_right]; linarith)
  have hphase (p : Plane) : (𝓕 t) p = Window.wave p ξ * (𝓕 g) p := by
    have he := congrFun (VectorFourier.fourierIntegral_comp_add_right
      𝐞 volume (innerₗ Plane) (g : Plane → ℂ) (-ξ)) p
    simp only [innerₗ_apply_apply, inner_neg_left, Circle.smul_def, smul_eq_mul] at he
    exact he
  have hzero : t 0 = g (-ξ) := by change g (0 + -ξ) = _; rw [zero_add]
  have h := hgap t hc ht
  rw [hzero] at h
  refine h.congr_fun fun i => ?_
  rw [hphase, samples]
  ring

/-- The series for the windowed amplitude converges to the gap mass times
the reflected test throughout the smaller open ball. -/
theorem amp_samples {w : X.Site → ℂ} {mass : ℂ}
    (hgap : X.Gap w k mass) (hs : tsupport g ⊆ Metric.ball (0 : Plane) ε)
    {ξ : Plane} (hξ : ‖ξ‖ < k - ε) :
    Window.amp X w (samples X g) ξ = mass * g (-ξ) :=
  (hasSum_wave_of_gap hgap hs hξ).tsum_eq

/-- The ordinary gap provides both summability and exact normalization. -/
theorem normalized_samples (hgap : X.Gap (fun _ => 1) 1 (u : ℂ))
    (hs : tsupport g ⊆ Metric.ball (0 : Plane) ε) (hε : ε + ε ≤ 1)
    (hn : (∫ x : Plane, ‖g x‖ ^ 2) = 1)
    (hp : ∀ p, 0 ≤ ((𝓕 g) p).re ∧ ((𝓕 g) p).im = 0) :
    Window.Normalized X u (samples X g) := by
  have hs' := hs.trans (Metric.ball_subset_ball (show ε ≤ 1 by linarith))
  refine ⟨?_, fun i => hp (X.pos i), ?_⟩
  · unfold samples
    simpa only [one_mul] using (hgap g (DiscTrace.compact_of_disc hs) hs').summable
  · simpa only [hn, mul_one, samples] using DiscTrace.hasSum_unmarked_norm_sq hgap hs hε

section Construction

variable (hε : 0 < ε)

/-- Leave room between the closed support of the seed and radius `ε / 2`. -/
def seed : ContDiffBump (0 : Plane) where
  rIn := ε / 6
  rOut := ε / 3
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The real seed viewed as a complex Schwartz function. -/
def seedSchwartz : 𝓢(Plane, ℂ) :=
  ((seed hε).hasCompactSupport.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (seed hε).contDiff)

theorem tsupport_seedSchwartz :
    tsupport (seedSchwartz hε) ⊆ Metric.ball (0 : Plane) (ε / 2) := by
  have h : tsupport (seedSchwartz hε) ⊆ tsupport (seed hε) :=
    tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) (seed hε)
  rw [(seed hε).tsupport_eq] at h
  exact h.trans (Metric.closedBall_subset_ball (show ε / 3 < ε / 2 by linarith))

/-- The autocorrelation before normalization. -/
def raw : 𝓢(Plane, ℂ) := DiscTrace.correlation (seedSchwartz hε) (seedSchwartz hε)

theorem tsupport_raw : tsupport (raw hε) ⊆ Metric.ball (0 : Plane) ε := by
  refine (DiscTrace.correlation_support (f := seedSchwartz hε) (g := seedSchwartz hε)
    (h := ε) ?_).2
  intro x hx y hy
  have hx' := Metric.mem_ball.mp (tsupport_seedSchwartz hε hx)
  have hy' := Metric.mem_ball.mp (tsupport_seedSchwartz hε hy)
  exact (dist_triangle x 0 y).trans_lt (by rw [dist_comm 0 y]; linarith)

theorem raw_apply (x : Plane) :
    raw hε x = ((∫ t : Plane, seed hε t * seed hε (t - x) : ℝ) : ℂ) := by
  rw [raw, DiscTrace.correlation_apply, ← integral_complex_ofReal]
  change (∫ t : Plane, (seed hε t : ℂ) * conj (seed hε (t - x) : ℂ)) = _
  simp only [Complex.conj_ofReal, Complex.ofReal_mul]

theorem raw_neg (x : Plane) : raw hε (-x) = raw hε x := by
  rw [raw_apply, raw_apply]
  conv_lhs => rw [← integral_neg_eq_self]
  have hsub (t : Plane) : -t - -x = -(t - x) := by rw [neg_sub_neg, neg_sub]
  simp only [hsub, (seed hε).neg]

theorem fourier_raw (p : Plane) :
    (𝓕 (raw hε)) p = ((‖(𝓕 (seedSchwartz hε)) p‖ ^ 2 : ℝ) : ℂ) := by
  rw [raw, DiscTrace.fourier_correlation, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem fourier_seedSchwartz_zero :
    (𝓕 (seedSchwartz hε)) 0 = ((∫ t : Plane, seed hε t : ℝ) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_complex_ofReal]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rfl

theorem fourier_raw_zero_pos : 0 < ((𝓕 (raw hε)) 0).re := by
  rw [fourier_raw, Complex.ofReal_re, fourier_seedSchwartz_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr
    (Complex.ofReal_ne_zero.mpr (seed hε).integral_pos.ne'))

theorem raw_energy_pos : 0 < ∫ x : Plane, ‖raw hε x‖ ^ 2 := by
  rw [← SchwartzMap.integral_norm_sq_fourier]
  have h0 : (𝓕 (raw hε)) 0 ≠ 0 := fun he =>
    (fourier_raw_zero_pos hε).ne' (congrArg Complex.re he)
  exact integral_pos_of_integrable_nonneg_ne_zero
    ((𝓕 (raw hε)).continuous.norm.pow 2)
    (((𝓕 (raw hε)).memLp 2 (by norm_num)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
    (fun x => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))

/-- Positive normalizing factor for the autocorrelation. -/
def scale : ℝ := (Real.sqrt (∫ x : Plane, ‖raw hε x‖ ^ 2))⁻¹

theorem scale_pos : 0 < scale hε :=
  inv_pos.mpr (Real.sqrt_pos.mpr (raw_energy_pos hε))

/-- A real even Schwartz function of unit squared norm. -/
def bump : 𝓢(Plane, ℂ) := scale hε • raw hε

theorem bump_apply (x : Plane) : bump hε x = scale hε • raw hε x := rfl

theorem bump_neg (x : Plane) : bump hε (-x) = bump hε x := by
  rw [bump_apply, raw_neg, bump_apply]

theorem bump_nonneg (x : Plane) : 0 ≤ (bump hε x).re ∧ (bump hε x).im = 0 := by
  rw [bump_apply, Complex.real_smul, raw_apply, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (scale_pos hε).le
    (integral_nonneg fun _ => mul_nonneg (seed hε).nonneg (seed hε).nonneg), rfl⟩

theorem tsupport_bump : tsupport (bump hε) ⊆ Metric.ball (0 : Plane) ε :=
  (tsupport_smul_subset_right (fun _ => scale hε) (raw hε)).trans (tsupport_raw hε)

theorem integral_norm_sq_bump : (∫ x : Plane, ‖bump hε x‖ ^ 2) = 1 := by
  simp_rw [bump_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos hε), mul_pow]
  rw [integral_const_mul, scale, inv_pow, Real.sq_sqrt (raw_energy_pos hε).le,
    inv_mul_cancel₀ (raw_energy_pos hε).ne']

theorem fourier_bump (p : Plane) :
    (𝓕 (bump hε)) p = ((scale hε * ‖(𝓕 (seedSchwartz hε)) p‖ ^ 2 : ℝ) : ℂ) := by
  rw [bump, fourier_smul]
  change scale hε • (𝓕 (raw hε)) p = _
  rw [Complex.real_smul, fourier_raw, Complex.ofReal_mul]

theorem fourier_bump_nonneg (p : Plane) :
    0 ≤ ((𝓕 (bump hε)) p).re ∧ ((𝓕 (bump hε)) p).im = 0 := by
  rw [fourier_bump, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (scale_pos hε).le (sq_nonneg _), rfl⟩

theorem fourier_bump_zero_pos : 0 < ((𝓕 (bump hε)) 0).re := by
  have hp := fourier_raw_zero_pos hε
  rw [fourier_raw, Complex.ofReal_re] at hp
  rw [fourier_bump, Complex.ofReal_re]
  exact mul_pos (scale_pos hε) hp

end Construction

/-- A common choice of coefficients independent of the weights, gap radii and mass. -/
def coeffs (X : Marked) (hε : 0 < ε) : X.Site → ℂ := samples X (bump hε)

theorem coeffs_apply (X : Marked) (hε : 0 < ε) (i : X.Site) :
    coeffs X hε i = (𝓕 (bump hε)) (X.pos i) := rfl

theorem normalized (hε : 0 < ε) (hhalf : ε < 1 / 2)
    (hgap : X.Gap (fun _ => 1) 1 (u : ℂ)) :
    Window.Normalized X u (coeffs X hε) :=
  normalized_samples hgap (tsupport_bump hε) (by linarith)
    (integral_norm_sq_bump hε) (fourier_bump_nonneg hε)

theorem amp_eq_zero (hε : 0 < ε) {w : X.Site → ℂ} (hw : X.Gap w k 0)
    {ξ : Plane} (hξ : ‖ξ‖ < k - ε) :
    Window.amp X w (coeffs X hε) ξ = 0 :=
  (amp_samples hw (tsupport_bump hε) hξ).trans (zero_mul _)

theorem amp_unmarked (hε : 0 < ε) (hgap : X.Gap (fun _ => 1) 1 (u : ℂ))
    {ξ : Plane} (hξ : ‖ξ‖ < 1 - ε) :
    Window.amp X (fun _ => 1) (coeffs X hε) ξ = (u : ℂ) * bump hε (-ξ) :=
  amp_samples hgap (tsupport_bump hε) hξ

/-- Inside radius `1 - ε` the ordinary density is exactly the square of the bump. -/
theorem density_unmarked (hε : 0 < ε) (hu : 0 < u)
    (hgap : X.Gap (fun _ => 1) 1 (u : ℂ)) {ξ : Plane} (hξ : ‖ξ‖ < 1 - ε) :
    ‖Window.amp X (fun _ => 1) (coeffs X hε) ξ‖ ^ 2 / u ^ 2 = ‖bump hε ξ‖ ^ 2 := by
  rw [amp_unmarked hε hgap hξ, bump_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hu.ne')]

/-- Every intermediate disc contains exactly one unit of ordinary spectral mass. -/
theorem integral_density_unmarked (hε : 0 < ε) (hu : 0 < u)
    (hgap : X.Gap (fun _ => 1) 1 (u : ℂ)) {r : ℝ} (hl : ε ≤ r) (hr : r ≤ 1 - ε) :
    (∫ ξ in Metric.ball (0 : Plane) r,
      ‖Window.amp X (fun _ => 1) (coeffs X hε) ξ‖ ^ 2 / u ^ 2) = 1 := by
  calc
    _ = ∫ ξ in Metric.ball (0 : Plane) r, ‖bump hε ξ‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun ξ hξ => density_unmarked hε hu hgap ?_
      rw [Metric.mem_ball, dist_zero_right] at hξ
      exact hξ.trans_le hr
    _ = ∫ ξ : Plane, ‖bump hε ξ‖ ^ 2 := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_
      have hz : bump hε ξ = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hξ (Metric.ball_subset_ball hl (tsupport_bump hε hm))
      simp [hz]
    _ = 1 := integral_norm_sq_bump hε

/-- One choice works simultaneously for every marked gap. The unweighted gap
already guarantees summability, so no separate growth bound on the sites is needed. -/
theorem exists_window (hε : 0 < ε) (hhalf : ε < 1 / 2)
    (hgap : X.Gap (fun _ => 1) 1 (u : ℂ)) :
    ∃ (c : X.Site → ℂ) (g : 𝓢(Plane, ℂ)),
      Window.Normalized X u c ∧
      (∀ (w : X.Site → ℂ) (k : ℝ), X.Gap w k 0 →
        ∀ ξ : Plane, ‖ξ‖ < k - ε → Window.amp X w c ξ = 0) ∧
      tsupport g ⊆ Metric.ball (0 : Plane) ε ∧
      (∫ x : Plane, ‖g x‖ ^ 2) = 1 ∧
      (∀ i, c i = (𝓕 g) (X.pos i)) ∧
      (∀ p, 0 ≤ ((𝓕 g) p).re ∧ ((𝓕 g) p).im = 0) ∧
      0 < ((𝓕 g) 0).re ∧
      (∀ x, g (-x) = g x) ∧
      (∀ x, 0 ≤ (g x).re ∧ (g x).im = 0) ∧
      (∀ ξ : Plane, ‖ξ‖ < 1 - ε →
        Window.amp X (fun _ => 1) c ξ = (u : ℂ) * g (-ξ)) :=
  ⟨coeffs X hε, bump hε, normalized hε hhalf hgap,
    fun _ _ hw _ hξ => amp_eq_zero hε hw hξ,
    tsupport_bump hε, integral_norm_sq_bump hε, coeffs_apply X hε,
    fourier_bump_nonneg hε, fourier_bump_zero_pos hε, bump_neg hε, bump_nonneg hε,
    fun _ hξ => amp_unmarked hε hgap hξ⟩

end MarkedGaps.WindowBump
