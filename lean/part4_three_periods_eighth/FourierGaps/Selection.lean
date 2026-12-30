-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Defects
public import FourierGaps.Reduction

/-!
# Concentrating on a defective cube
Version 1.00. A single pointwise inequality absorbs large populations and exceptional translations.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open MeasureTheory Filter D4GaussianOptimality
open scoped Classical Topology

/-- The integral of D is the bad mass. At bad points D is at most K times one
plus the error of the first, positive test. On a nonexceptional bad point,
failure of the selection gives ε ≤ e. This suffices even for very small bad mass. -/
theorem select_bad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D e q : Ω → ℝ} {bad : Ω → Prop} {K ε : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (he : ∀ x, 0 ≤ e x) (hq : ∀ x, 0 ≤ q x)
    (hD : Integrable D μ) (hi : Integrable e μ) (hj : Integrable q μ)
    (hb : ∀ x, bad x → D x ≤ K * (1 + e x))
    (hg : ∀ x, ¬ bad x → D x = 0)
    (hsmall : K * ((∫ x, q x ∂μ) + (1 + ε⁻¹) * (∫ x, e x ∂μ)) <
      ∫ x, D x ∂μ) :
    ∃ x, bad x ∧ q x < 1 ∧ e x < ε := by
  by_contra hn
  have hle (x : Ω) : D x ≤ K * (q x + (1 + ε⁻¹) * e x) := by
    have hx := he x
    have hy := hq x
    by_cases h : bad x
    · refine (hb x h).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
      rcases lt_or_ge (q x) 1 with hq' | hq'
      · have ht : ε ≤ e x := le_of_not_gt (fun h' => hn ⟨x, h, hq', h'⟩)
        have : 1 ≤ ε⁻¹ * e x := by rwa [le_inv_mul_iff₀ hε, mul_one]
        linarith
      · linarith [mul_nonneg (inv_nonneg.mpr hε.le) hx]
    · rw [hg x h]
      positivity
  have h := integral_mono hD ((hj.add (hi.const_mul (1 + ε⁻¹))).const_mul K) hle
  simp only [Pi.add_apply, integral_const_mul, integral_add hj (hi.const_mul (1 + ε⁻¹))] at h
  exact hsmall.not_ge h

/-- Normalized Lebesgue averaging in the given cell. -/
def Presentation.law {X : Config} (P : Presentation X) : Measure E4 :=
  (volume (latticeFundDomain P.basis))⁻¹ • volume.restrict (latticeFundDomain P.basis)

theorem Presentation.badMass_integral {X : Config} (P : Presentation X) (θ : ℝ) :
    P.badMass θ = ∫ t, (X.translate t).defect θ ∂P.law := by
  rw [Presentation.law, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

/-- A convenient scalar form of (13), before conditioning. -/
theorem positive_bad_mass {E J gain S b c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hS : 0 ≤ S) (hJ : 0 ≤ J) (hGain : 0 ≤ gain)
    (hs : c * S - C * b ≤ E) (hbetter : E + J ≤ -gain)
    (hn : b = 0 → S = 0 → gain ≠ 0) :
    0 < b ∧ J + gain + c * S ≤ C * b ∧ J ≤ C * b ∧ gain ≤ C * b := by
  have hcs := mul_nonneg hc.le hS
  have h : J + gain + c * S ≤ C * b := by linarith
  refine ⟨?_, h, by linarith, by linarith⟩
  by_contra! hb
  have h' := mul_nonpos_of_nonneg_of_nonpos hC.le hb
  have hb0 : b = 0 := by
    have he : C * b = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left hC.ne'
  have hs0 : S = 0 := by
    have he : c * S = 0 := by linarith
    exact (mul_eq_zero.mp he).resolve_left hc.ne'
  exact hn hb0 hs0 (by linarith)

theorem select_translation {X : Config} (P : Presentation X) {e q : E4 → ℝ}
    {K ε θ : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (he : ∀ x, 0 ≤ e x) (hq : ∀ x, 0 ≤ q x)
    (hD : Integrable (fun t => (X.translate t).defect θ) P.law)
    (hi : Integrable e P.law) (hj : Integrable q P.law)
    (hb : ∀ t, 1 + ((X.translate t).population : ℝ) ^ 2 ≤ K * (1 + e t))
    (hs : K * ((∫ t, q t ∂P.law) + (1 + ε⁻¹) * (∫ t, e t ∂P.law)) < P.badMass θ) :
    ∃ t, ¬ (X.translate t).Good θ ∧ q t < 1 ∧ e t < ε := by
  rw [P.badMass_integral] at hs
  apply select_bad P.law hK hε he hq hD hi hj _ _ hs
  · intro x h
    simpa [Config.defect, h] using hb x
  · intro x h
    simp [Config.defect, not_not.mp h]

end FourierGaps
