-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Tactic
public import MarkedGaps.Fields
public import MarkedGaps.FiniteJointTest
public import MarkedGaps.Tail

@[expose] public section
noncomputable section

namespace MarkedGaps.Modulation

open FourierTransform MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap

/-- Multiplication by a scalar function cannot enlarge the support. -/
theorem tsupport_product (f : Fields.Test) (m : Plane → ℂ) :
    tsupport (fun ξ => m ξ * f ξ) ⊆ tsupport f := by
  apply closure_mono
  intro ξ hξ
  change m ξ * f ξ ≠ 0 at hξ
  change f ξ ≠ 0
  exact right_ne_zero_of_mul hξ

/-- A smooth multiplier applied to a compactly supported Schwartz test. -/
def mulTest (f : Fields.Test) (hf : HasCompactSupport f)
    (m : Plane → ℂ) (hm : ContDiff ℝ ∞ m) : Fields.Test :=
  let hk : HasCompactSupport (fun ξ => m ξ * f ξ) :=
    IsCompact.of_isClosed_subset hf.isCompact
      (isClosed_tsupport _) (tsupport_product f m)
  HasCompactSupport.toSchwartzMap (f := fun ξ => m ξ * f ξ)
    hk (hm.mul (f.smooth ⊤))

theorem mulTest_apply (f : Fields.Test) (hf : HasCompactSupport f)
    (m : Plane → ℂ) (hm : ContDiff ℝ ∞ m) (ξ : Plane) :
    mulTest f hf m hm ξ = m ξ * f ξ := rfl

theorem tsupport_mulTest (f : Fields.Test) (hf : HasCompactSupport f)
    (m : Plane → ℂ) (hm : ContDiff ℝ ∞ m) :
    tsupport (mulTest f hf m hm) ⊆ tsupport f :=
  tsupport_product f m

theorem compactSupport_mulTest (f : Fields.Test) (hf : HasCompactSupport f)
    (m : Plane → ℂ) (hm : ContDiff ℝ ∞ m) :
    HasCompactSupport (mulTest f hf m hm) :=
  IsCompact.of_isClosed_subset hf.isCompact
    (isClosed_tsupport _) (tsupport_mulTest f hf m hm)

/-- The conjugated wave gives the positive translation phase. -/
def modulate (f : Fields.Test) (hf : HasCompactSupport f)
    (a : Plane) : Fields.Test :=
  mulTest f hf (fun ξ => star (Window.wave a ξ))
    (Complex.conjCLE.contDiff.comp (FiniteJoint.contDiff_wave a))

@[simp]
theorem modulate_apply (f : Fields.Test) (hf : HasCompactSupport f)
    (a ξ : Plane) :
    modulate f hf a ξ = f ξ * star (Window.wave a ξ) := by
  exact mul_comm (star (Window.wave a ξ)) (f ξ)

theorem modulates_modulate (f : Fields.Test) (hf : HasCompactSupport f)
    (a : Plane) :
    Fields.Modulates f (modulate f hf a) a :=
  modulate_apply f hf a

theorem tsupport_modulate (f : Fields.Test) (hf : HasCompactSupport f)
    (a : Plane) :
    tsupport (modulate f hf a) ⊆ tsupport f :=
  tsupport_product f (fun ξ => star (Window.wave a ξ))

theorem compactSupport_modulate (f : Fields.Test) (hf : HasCompactSupport f)
    (a : Plane) :
    HasCompactSupport (modulate f hf a) :=
  IsCompact.of_isClosed_subset hf.isCompact
    (isClosed_tsupport _) (tsupport_modulate f hf a)

/-- Subtraction in the position variable conjugates the second wave. -/
theorem wave_sub (y a ξ : Plane) :
    Window.wave (y - a) ξ =
      Window.wave y ξ * star (Window.wave a ξ) := by
  change Window.wave (y - a) ξ =
    Window.wave y ξ * conj (Window.wave a ξ)
  unfold Window.wave
  rw [inner_sub_right,
    show -(⟪ξ, y⟫_ℝ - ⟪ξ, a⟫_ℝ) =
      -⟪ξ, y⟫_ℝ - -⟪ξ, a⟫_ℝ by abel,
    AddChar.map_sub_eq_div, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- The Fourier integral with the wave convention used by the fields. -/
theorem fourier_eq_integral (f : Fields.Test) (y : Plane) :
    (𝓕 f) y = ∫ ξ : Plane, Window.wave y ξ * f ξ := by
  rw [SchwartzMap.fourier_coe f, Real.fourier_eq]
  simp only [Window.wave, Circle.smul_def, smul_eq_mul]

/-- Pointwise modulation translates the Fourier transform by subtraction. -/
theorem fourier_of_modulates {f g : Fields.Test} {a : Plane}
    (hg : Fields.Modulates f g a) (y : Plane) :
    (𝓕 g) y = (𝓕 f) (y - a) := by
  rw [fourier_eq_integral g y, fourier_eq_integral f (y - a)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [hg ξ, wave_sub, mul_assoc, mul_comm (f ξ)]

/-- The field identity follows term by term for every marked structure. -/
theorem value_of_modulates {f g : Fields.Test} {a : Plane}
    (hg : Fields.Modulates f g a) (X : Marked) (x : Plane) :
    Fields.value X g x = Fields.value X f (x + a) := by
  unfold Fields.value
  refine tsum_congr fun i => ?_
  rw [fourier_of_modulates hg,
    show X.pos i - x - a = X.pos i - (x + a) by abel]

theorem value_modulate (f : Fields.Test) (hf : HasCompactSupport f)
    (a : Plane) (X : Marked) (x : Plane) :
    Fields.value X (modulate f hf a) x = Fields.value X f (x + a) :=
  value_of_modulates (modulates_modulate f hf a) X x

/-- A single compactly supported test implements the translation
simultaneously for every marked structure and every observation point. -/
theorem exists_modulates (f : Fields.Test) (hf : HasCompactSupport f)
    (a : Plane) :
    ∃ g : Fields.Test, Fields.Modulates f g a ∧
      HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧
      ∀ (X : Marked) (x : Plane),
        Fields.value X g x = Fields.value X f (x + a) :=
  ⟨modulate f hf a, modulates_modulate f hf a,
    compactSupport_modulate f hf a, tsupport_modulate f hf a,
    value_modulate f hf a⟩

private theorem integrable_wave_mul (f : Fields.Test) (y : Plane) :
    Integrable (fun ξ : Plane => Window.wave y ξ * f ξ) := by
  simpa only [Window.wave, Circle.smul_def, smul_eq_mul] using
    (Real.fourierIntegral_convergent_iff y).mpr f.integrable

/-- Subtraction of Schwartz tests commutes with Fourier evaluation. -/
theorem fourier_sub_apply (f g : Fields.Test) (y : Plane) :
    (𝓕 (f - g)) y = (𝓕 f) y - (𝓕 g) y := by
  rw [fourier_eq_integral (f - g) y, fourier_eq_integral f y,
    fourier_eq_integral g y,
    ← integral_sub (integrable_wave_mul f y) (integrable_wave_mul g y)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  exact mul_sub (Window.wave y ξ) (f ξ) (g ξ)

/-- Translation boundedness gives absolute summability of the marked
Fourier samples at every center. -/
theorem summable_value {X : Marked} (hX : X.TranslationBounded)
    (f : Fields.Test) (x : Plane) :
    Summable (fun i : X.Site => X.mark i * (𝓕 f) (X.pos i - x)) :=
  Tail.summable_mul hX (w := X.mark) (fun i => (X.unit i).le) (𝓕 f) x

/-- Absolute convergence permits subtraction of the two field sums. -/
theorem value_sub {X : Marked} (hX : X.TranslationBounded)
    (f g : Fields.Test) (x : Plane) :
    Fields.value X (f - g) x = Fields.value X f x - Fields.value X g x := by
  have hf := summable_value hX f x
  have hg := summable_value hX g x
  unfold Fields.value
  rw [← hf.tsum_sub hg]
  refine tsum_congr fun i => ?_
  rw [fourier_sub_apply, mul_sub]

/-- A field difference expressed using a modulated test. -/
theorem value_sub_of_modulates {X : Marked} (hX : X.TranslationBounded)
    {f g : Fields.Test} {a : Plane} (hg : Fields.Modulates f g a)
    (x : Plane) :
    Fields.value X (f - g) x =
      Fields.value X f x - Fields.value X f (x + a) := by
  rw [value_sub hX, value_of_modulates hg]

/-- The squared norm is smooth everywhere, including at the origin. -/
theorem contDiff_norm_sq :
    ContDiff ℝ ∞ (fun ξ : Plane => ‖ξ‖ ^ 2) := by
  have hi : ContDiff ℝ ∞ (fun ξ : Plane => ⟪ξ, ξ⟫_ℝ) :=
    contDiff_id.inner ℝ contDiff_id
  simpa only [real_inner_self_eq_norm_sq] using hi

theorem contDiff_radial_multiplier (h : ℝ) :
    ContDiff ℝ ∞ (fun ξ : Plane => ((‖ξ‖ ^ 2 - h ^ 2 : ℝ) : ℂ)) := by
  have hr : ContDiff ℝ ∞ (fun ξ : Plane => ‖ξ‖ ^ 2 - h ^ 2) :=
    contDiff_norm_sq.sub contDiff_const
  exact Complex.ofRealCLM.contDiff.comp hr

/-- Multiply a compactly supported test by the radial polynomial
that vanishes on the circle of radius `h`. -/
def radialFactor (f : Fields.Test) (hf : HasCompactSupport f)
    (h : ℝ) : Fields.Test :=
  mulTest f hf (fun ξ => ((‖ξ‖ ^ 2 - h ^ 2 : ℝ) : ℂ))
    (contDiff_radial_multiplier h)

@[simp]
theorem radialFactor_apply (f : Fields.Test) (hf : HasCompactSupport f)
    (h : ℝ) (ξ : Plane) :
    radialFactor f hf h ξ = ((‖ξ‖ ^ 2 - h ^ 2 : ℝ) : ℂ) * f ξ := rfl

theorem tsupport_radialFactor (f : Fields.Test) (hf : HasCompactSupport f)
    (h : ℝ) :
    tsupport (radialFactor f hf h) ⊆ tsupport f :=
  tsupport_product f (fun ξ => ((‖ξ‖ ^ 2 - h ^ 2 : ℝ) : ℂ))

theorem compactSupport_radialFactor (f : Fields.Test)
    (hf : HasCompactSupport f) (h : ℝ) :
    HasCompactSupport (radialFactor f hf h) :=
  IsCompact.of_isClosed_subset hf.isCompact
    (isClosed_tsupport _) (tsupport_radialFactor f hf h)

theorem radialFactor_eq_zero (f : Fields.Test) (hf : HasCompactSupport f)
    {h : ℝ} {ξ : Plane} (hξ : ‖ξ‖ = h) :
    radialFactor f hf h ξ = 0 := by
  rw [radialFactor_apply, hξ, sub_self, Complex.ofReal_zero, zero_mul]

theorem exists_radial_factor (f : Fields.Test) (hf : HasCompactSupport f)
    (h : ℝ) :
    ∃ g : Fields.Test, HasCompactSupport g ∧ tsupport g ⊆ tsupport f ∧
      ∀ ξ : Plane, g ξ = ((‖ξ‖ ^ 2 - h ^ 2 : ℝ) : ℂ) * f ξ :=
  ⟨radialFactor f hf h, compactSupport_radialFactor f hf h,
    tsupport_radialFactor f hf h, radialFactor_apply f hf h⟩

end MarkedGaps.Modulation

end

end
