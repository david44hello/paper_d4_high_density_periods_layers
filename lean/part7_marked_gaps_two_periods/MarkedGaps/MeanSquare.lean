-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Fields
public import MarkedGaps.Residual
public import MarkedGaps.WindowLimit
public import MarkedGaps.WindowScale
public import MarkedGaps.Tail

/-!
# Removing the window from a sampled residual

Version 1.00. Expand the filtered amplitude at each site and bound the effect
of replacing the window by its central value uniformly over the sampling disk.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.MeanSquare

open Filter FourierTransform MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

variable {X : Marked} {u : ℝ}

private theorem wave_pos_sub (p q ξ : Plane) :
    Window.wave (p - q) ξ = Window.wave p ξ * conj (Window.wave q ξ) := by
  unfold Window.wave
  rw [inner_sub_right, show -(⟪ξ, p⟫_ℝ - ⟪ξ, q⟫_ℝ) = -⟪ξ, p⟫_ℝ - -⟪ξ, q⟫_ℝ by abel,
    AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- Absolute convergence permits evaluation of the filtered amplitude as a
sum of translates of the Fourier transform, with one term per occurrence. -/
theorem mul_field_eq_tsum (hu : 0 < u) {c : X.Site → ℂ} (hc : Summable c)
    (f : Fields.Test) (i : X.Site) :
    (u : ℂ) * Residual.field X X.mark c u f i =
      ∑' j, c j * X.mark j * (𝓕 f) (X.pos j - X.pos i) := by
  let _ : Countable X.Site := by
    apply Set.countable_univ_iff.mp
    refine (Set.countable_iUnion (fun n : ℕ => (X.finite n).countable)).mono ?_
    intro j _
    obtain ⟨n, hn⟩ := exists_nat_gt ‖X.pos j‖
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  let F (j : X.Site) (ξ : Plane) :=
    c j * X.mark j * (Window.wave (X.pos j - X.pos i) ξ * f ξ)
  have hi (j) : Integrable (F j) := by
    apply Integrable.const_mul
    simpa only [Window.wave, Circle.smul_def, smul_eq_mul] using
      (Real.fourierIntegral_convergent_iff (X.pos j - X.pos i)).mpr f.integrable
  have hs : Summable (fun j => ∫ ξ, ‖F j ξ‖) := by
    simp only [F, norm_mul, X.unit, WindowLimit.norm_wave, one_mul, mul_one, integral_const_mul]
    exact hc.norm.mul_right _
  have hterm (j) : (∫ ξ, F j ξ) =
      c j * X.mark j * (𝓕 f) (X.pos j - X.pos i) := by
    rw [SchwartzMap.fourier_coe f, Real.fourier_eq]
    simp only [F, Window.wave, Circle.smul_def, smul_eq_mul, integral_const_mul]
  have hsum (ξ) : ∑' j, F j ξ =
      f ξ * Window.amp X X.mark c ξ * conj (Window.wave (X.pos i) ξ) := by
    apply HasSum.tsum_eq
    refine (((WindowLimit.hasSum_amp X X.unit hc ξ).mul_left (f ξ)).mul_right
      (conj (Window.wave (X.pos i) ξ))).congr_fun fun j => ?_
    simp only [F, wave_pos_sub]
    ring
  have h := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [hterm, hsum] at h
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [Residual.field, mul_inv_cancel_left₀ hu']
  exact h.symm

/-- Freezing the window at a site has cost bounded by a constant times
the square of the scale, uniformly over all sites and positive scales. -/
theorem uniform_field_error (hu : 0 < u) (hX : X.TranslationBounded) (f : Fields.Test) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ} (hδ : 0 < δ) (i : X.Site),
      let c := WindowBump.coeffs X hδ
      ‖(u : ℂ) * Residual.field X X.mark c u f i - c i * Fields.value X f (X.pos i)‖
        ≤ K * δ ^ 2 := by
  obtain ⟨N, hN⟩ := hX
  obtain ⟨B, hB, h⟩ := Tail.uniform_window_error N (𝓕 f)
  refine ⟨WindowScale.C * B, mul_nonneg WindowScale.C_pos.le hB, ?_⟩
  intro δ hδ i
  have hc : Summable (WindowBump.coeffs X hδ) := by
    apply summable_norm_iff.mp
    simpa only [WindowBump.coeffs_apply, sub_zero] using Tail.summable_norm (X := X) ⟨N, hN⟩
      (𝓕 (WindowBump.bump hδ)) 0
  dsimp only
  rw [mul_field_eq_tsum hu hc]
  simp_rw [WindowBump.coeffs_apply]
  have hL := mul_nonneg WindowScale.C_pos.le (sq_nonneg δ)
  exact (h X hN X.mark (fun j => (X.unit j).le) (fun y => (𝓕 (WindowBump.bump hδ)) y)
    _ hL (WindowScale.fourier_bump_lipschitz hδ) (X.pos i)).2.trans_eq (mul_right_comm _ _ _)

/-- Compare one physical error with its weighted residual. The normalization
by the intensity cancels exactly in the central term. -/
private theorem error_sq_le (hu : 0 < u) {s t : ℝ} (hs : 0 ≤ s)
    {b z a : ℂ} (hb : s ≤ ‖b‖) (h : ‖(u : ℂ) * z - b * a‖ ≤ t) (d w : ℂ) :
    s ^ 2 * ‖a - d * w‖ ^ 2 ≤
      2 * u ^ 2 * ‖z - b * (d / (u : ℂ)) * w‖ ^ 2 + 2 * t ^ 2 := by
  let r := z - b * (d / (u : ℂ)) * w
  have heq : b * (a - d * w) = (u : ℂ) * r - ((u : ℂ) * z - b * a) := by
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    dsimp only [r]
    field_simp
    ring
  have hle : s * ‖a - d * w‖ ≤ u * ‖r‖ + t := by
    calc
      _ ≤ ‖b‖ * ‖a - d * w‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = ‖(u : ℂ) * r - ((u : ℂ) * z - b * a)‖ := by rw [← norm_mul, heq]
      _ ≤ ‖(u : ℂ) * r‖ + ‖(u : ℂ) * z - b * a‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
        exact add_le_add le_rfl h
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hs (norm_nonneg _)) hle 2).trans ?_
  change (u * ‖r‖ + t) ^ 2 ≤ 2 * u ^ 2 * ‖r‖ ^ 2 + 2 * t ^ 2
  nlinarith only [sq_nonneg (u * ‖r‖ - t)]

/-- Sum the squared uniform error over the disk and cancel two powers of
the scale against its area. -/
private theorem window_cost_le {N : ℕ} (hN : Tail.UnitBound X N) {δ : ℝ}
    (hδ : 0 < δ) (K : ℝ) :
    ((Fields.window X δ).card : ℝ) * (2 * (K * δ ^ 2) ^ 2) ≤
      8 * N * K ^ 2 * (1 / 8 + δ) ^ 2 * δ ^ 2 := by
  have hwin : Fields.window X δ = ((X.translate (-0)).finite (1 / (8 * δ))).toFinset := by
    ext i
    simp [Fields.window, Marked.translate]
  rw [hwin]
  have hcard := Tail.card_le hN 0 (R := 1 / (8 * δ)) (by positivity)
  refine (mul_le_mul_of_nonneg_right hcard
    (by positivity : 0 ≤ 2 * (K * δ ^ 2) ^ 2)).trans_eq ?_
  field_simp
  ring

/-- A finite-scale bound for the physical mean square. The remainder is
quadratic in the scale near zero, independently of the residual. -/
theorem mean_square_le (hu : 0 < u) (hX : X.TranslationBounded) (q : Fields.Observation) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {δ : ℝ} (hδ : 0 < δ),
      let c := WindowBump.coeffs X hδ
      δ ^ 2 * (∑ i ∈ Fields.window X δ, ‖Fields.error X q i‖ ^ 2) ≤
        (2 * u ^ 2 * (∑ i ∈ Fields.window X δ,
          ‖Residual.field X X.mark c u q.1 i - c i * (q.2 / (u : ℂ)) * X.mark i‖ ^ 2)
          + A * (1 / 8 + δ) ^ 2 * δ ^ 2) / WindowScale.c ^ 2 := by
  obtain ⟨K, _, hK⟩ := uniform_field_error hu hX q.1
  obtain ⟨N, hN⟩ := hX
  refine ⟨8 * N * K ^ 2, by positivity, ?_⟩
  intro δ hδ
  let c := WindowBump.coeffs X hδ
  let r (i : X.Site) := Residual.field X X.mark c u q.1 i - c i * (q.2 / (u : ℂ)) * X.mark i
  have hsq (i : X.Site) (hi : i ∈ Fields.window X δ) :
      (WindowScale.c * δ) ^ 2 * ‖Fields.error X q i‖ ^ 2 ≤
        2 * u ^ 2 * ‖r i‖ ^ 2 + 2 * (K * δ ^ 2) ^ 2 := by
    have hi' : ‖X.pos i‖ < 1 / (8 * δ) := (X.finite _).mem_toFinset.mp hi
    have hb : WindowScale.c * δ ≤ ‖c i‖ := by
      simpa only [c, WindowBump.coeffs_apply] using
        WindowScale.fourier_bump_lower hδ (X.pos i) hi'.le
    exact error_sq_le hu (mul_pos WindowScale.c_pos hδ).le hb (hK hδ i) q.2 (X.mark i)
  have hsum := Finset.sum_le_sum hsq
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hsum
  dsimp only
  rw [le_div_iff₀ (pow_pos WindowScale.c_pos 2), mul_comm _ (WindowScale.c ^ 2),
    ← mul_assoc, ← mul_pow]
  exact hsum.trans (add_le_add le_rfl (window_cost_le (X := X) hN hδ K))

/-- Vanishing of the weighted residual on the expanding windows implies
vanishing of the physical mean-square error along any positive null sequence. -/
theorem vanishes_of_residual {X : Marked} {u : ℝ} (hu : 0 < u)
    (hX : X.TranslationBounded) (q : Fields.Observation) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (hres : Tendsto (fun n =>
      let c := WindowBump.coeffs X (hε n)
      ∑ i ∈ Fields.window X (ε n),
        ‖Residual.field X X.mark c u q.1 i - c i * (q.2 / (u : ℂ)) * X.mark i‖ ^ 2)
      atTop (𝓝 0)) :
    Fields.Vanishes X ε q := by
  obtain ⟨A, _, hA⟩ := mean_square_le hu hX q
  have herr := (((hlim.const_add (1 / 8)).pow 2).const_mul A).mul (hlim.pow 2)
  have h := ((hres.const_mul (2 * u ^ 2)).add herr).div_const (WindowScale.c ^ 2)
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero, zero_div] at h
  unfold Fields.Vanishes
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ (fun n => hA (hε n))
  exact fun n => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end MarkedGaps.MeanSquare
