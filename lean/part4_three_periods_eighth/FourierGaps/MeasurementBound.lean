-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.Measurements

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

private def BoundAt (x : L) (F : Field4 L ℝ → ℝ) : Prop :=
  ∃ (R C : ℝ), 1 ≤ R ∧ 1 ≤ C ∧ ∀ (f : L → E4) (d : ℝ), 0 ≤ d →
    (∀ v : L, ‖v.val‖ ≤ R → ‖f v‖ ≤ d) →
    |F (movedField (fun v i => f v i) x)| ≤ C * d

theorem Measurement.local_bound (a : Measurement) (x : L) :
    ∃ (R C : ℝ), 1 ≤ R ∧ 1 ≤ C ∧ ∀ (f : L → E4) (d : ℝ), 0 ≤ d →
      (∀ v : L, ‖v.val‖ ≤ R → ‖f v‖ ≤ d) →
      |a.read (movedField (fun v i => f v i) x)| ≤ C * d := by
  have hcoord (y : L) (i : Fin 4) : BoundAt x (fun V => V y i) := by
    refine ⟨max 1 ‖(y + x).val‖, 1, le_max_left _ _, le_rfl, ?_⟩
    intro f d _ hf
    change |f (y + x) i| ≤ 1 * d
    rw [one_mul, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (f (y + x)) i).trans
      (hf (y + x) (le_max_right _ _))
  have hcombine (op : ℝ → ℝ → ℝ)
      (hop : ∀ p q : ℝ, |op p q| ≤ |p| + |q|)
      {F G : Field4 L ℝ → ℝ} (hF : BoundAt x F) (hG : BoundAt x G) :
      BoundAt x (fun V => op (F V) (G V)) := by
    obtain ⟨R, C, hR, hC, h₁⟩ := hF
    obtain ⟨S, D, _, hD, h₂⟩ := hG
    refine ⟨max R S, C + D, hR.trans (le_max_left _ _),
      hC.trans (le_add_of_nonneg_right (zero_le_one.trans hD)), ?_⟩
    intro f d hd hf
    have h₃ := h₁ f d hd (fun v hv => hf v (hv.trans (le_max_left R S)))
    have h₄ := h₂ f d hd (fun v hv => hf v (hv.trans (le_max_right R S)))
    rw [add_mul]
    exact (hop _ _).trans (add_le_add h₃ h₄)
  have hadd {F G : Field4 L ℝ → ℝ} (hF : BoundAt x F) (hG : BoundAt x G) :
      BoundAt x (fun V => F V + G V) :=
    hcombine (fun p q => p + q) (fun p q => abs_add_le p q) hF hG
  have hsub {F G : Field4 L ℝ → ℝ} (hF : BoundAt x F) (hG : BoundAt x G) :
      BoundAt x (fun V => F V - G V) :=
    hcombine (fun p q => p - q) (fun p q => abs_sub p q) hF hG
  have hsmul (c : ℝ) {F : Field4 L ℝ → ℝ} (hF : BoundAt x F) :
      BoundAt x (fun V => c • F V) := by
    obtain ⟨R, C, hR, _, h⟩ := hF
    refine ⟨R, max 1 (|c| * C), hR, le_max_left _ _, ?_⟩
    intro f d hd hf
    simp only [smul_eq_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left (h f d hd hf) (abs_nonneg c)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hd
  have hsum (s : Finset (Fin 4)) (F : Fin 4 → Field4 L ℝ → ℝ)
      (hF : ∀ i : Fin 4, BoundAt x (F i)) :
      BoundAt x (fun V => ∑ i ∈ s, F i V) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
      intro f d hd _
      simpa only [Finset.sum_empty, abs_zero, one_mul] using hd
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact hadd (hF i) ih
  have hdiff (i j : Fin 4) :
      BoundAt x (fun V => halfDiff ℝ plusEnd minusEnd i j V) := by
    simp only [halfDiff, LinearMap.smul_apply, LinearMap.sub_apply,
      coordAt, LinearMap.coe_mk, AddHom.coe_mk]
    exact hsmul (1 / 2) (hsub (hcoord (plusEnd j) i) (hcoord (minusEnd j) i))
  have hmean (j i : Fin 4) :
      BoundAt x (fun V => halfMean ℝ plusEnd minusEnd j i V) := by
    simp only [halfMean, LinearMap.smul_apply, LinearMap.add_apply,
      coordAt, LinearMap.coe_mk, AddHom.coe_mk]
    exact hsmul (1 / 2) (hadd (hcoord (plusEnd j) i) (hcoord (minusEnd j) i))
  change BoundAt x (fun V => a.read V)
  cases a with
  | second u v i =>
    simp only [Measurement.read, mixedStep, LinearMap.coe_mk, AddHom.coe_mk]
    exact hsub (hsub (hcoord (u + v) i) (hcoord u i))
      (hsub (hcoord v i) (hcoord 0 i))
  | length v =>
    simp only [Measurement.read, longitudinal, LinearMap.coe_mk, AddHom.coe_mk]
    exact hsum Finset.univ (fun i V => v.val i • (V v i - V 0 i))
      (fun i => hsmul (v.val i) (hsub (hcoord v i) (hcoord 0 i)))
  | diagonal i =>
    exact hdiff i i
  | symmetric i j =>
    simp only [Measurement.read, LinearMap.add_apply]
    exact hadd (hdiff i j) (hdiff j i)
  | midpoint j k i =>
    simp only [Measurement.read, LinearMap.sub_apply]
    exact hsub (hmean j i) (hmean k i)

end FourierGaps
