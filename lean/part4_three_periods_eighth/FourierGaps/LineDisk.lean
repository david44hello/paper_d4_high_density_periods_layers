-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineWindow
public import FourierGaps.LineSmooth
public import FourierGaps.LineDecay
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Local normal convergence
Version 1.00. Regularize a finite set of terms on a disk. Every other term
is bounded by a common summable majorant on the entire disk.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ}

theorem finite_part (W : Window) (p : I → ℝ) (S : Finset I) (z : ℂ) (i : I) :
    W.K (z - p i) = regularized W p S z i + (if i ∈ S then (z - (p i:ℂ))⁻¹ else 0) := by
  by_cases hi : i ∈ S
  · simp [Window.K,regularized,hi,add_comm]
  · simp [regularized,hi]

theorem finite_sum (W : Window) (p : I → ℝ) (S : Finset I) (z : ℂ)
    (h : Summable (regularized W p S z)) :
    Summable (fun i => W.K (z - p i)) ∧
    (∑' i, W.K (z - p i)) = (∑' i, regularized W p S z i) + ∑ i ∈ S, (z - (p i:ℂ))⁻¹ := by
  let d (i : I) := if i ∈ S then (z - (p i:ℂ))⁻¹ else 0
  have hf (i : I) (hi : i ∉ S) : d i = 0 := ite_eq_right hi
  have hd : Summable d := summable_of_ne_finset_zero hf
  have he : (fun i => W.K (z-p i)) = fun i => regularized W p S z i + d i :=
    funext (finite_part W p S z)
  rw [he, h.tsum_add hd, tsum_eq_sum hf]
  exact ⟨h.add hd, congrArg _ (Finset.sum_congr rfl (fun i hi => ite_eq_left hi))⟩

private theorem far_weight {z : ℂ} {t A : ℝ} (ha : ‖z‖ ≤ A)
    (ht : 2 * (A+1) < |t|) :
    z - t ≠ 0 ∧ 1 + t^2 ≤ 5 * ‖z-t‖ ^ 2 := by
  have h := norm_sub_le z (z - (t:ℂ))
  rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at h
  have hd : 1 ≤ ‖z-t‖ := by linarith only [ha,ht,h,norm_nonneg z]
  have he : |t| ≤ 2 * ‖z-t‖ := by linarith only [h,ht,ha]
  refine ⟨norm_pos_iff.mp (zero_lt_one.trans_le hd),?_⟩
  have hw := pow_le_pow_left₀ (abs_nonneg t) he 2
  rw [sq_abs] at hw
  nlinarith only [hw,hd]

theorem disk_sum (W : Window) (ht : LineTB p) (ρ x R : ℝ) (hr : 0 < R) :
    ∃ S : Finset I,
      (∀ i, (p i:ℂ) ∈ Metric.ball (x:ℂ) R → i ∈ S) ∧
      (∀ z ∈ Metric.ball (x:ℂ) R, Summable (regularized W p S z)) ∧
      DifferentiableOn ℂ (logField W p ρ S) (Metric.ball (x:ℂ) R) := by
  let A := |x| + R
  have ha : 0 < A := add_pos_of_nonneg_of_pos (abs_nonneg _) hr
  let S := (ht.bounded_finite (2*(A+1))).toFinset
  have hz (z : ℂ) (h : z ∈ Metric.ball (x:ℂ) R) : ‖z‖ ≤ A := by
    have hh := norm_le_norm_sub_add z (x:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at hh
    rw [Metric.mem_ball,dist_eq_norm] at h
    unfold A
    linarith only [hh,h]
  have hS (i) (hi : i ∉ S) : 2*(A+1) < |p i| :=
    lt_of_not_ge fun h => hi (Set.Finite.mem_toFinset _ |>.mpr h)
  have hh (i) (hi : (p i:ℂ) ∈ Metric.ball (x:ℂ) R) : i ∈ S := by
    by_contra h
    exact (far_weight (hz _ hi) (hS i h)).1 (sub_self _)
  obtain ⟨B,hB,hj⟩ := W.J_bound A
  obtain ⟨C,hC,hk⟩ := W.K_strip A ha
  let u (i) := (if i ∈ S then B else 0) + (5*C) * (1+(p i)^2)⁻¹
  have hu : Summable u := by
    obtain ⟨_,_,hw⟩ := ht.weights
    have h0 : Summable (fun i => (1+(p i)^2)⁻¹) := by simpa using (hw 0).1
    exact (summable_of_ne_finset_zero (s := S) (f := fun i => if i ∈ S then B else 0)
      (fun _ hi => ite_eq_right hi)).add (h0.mul_left (5*C))
  have hb (i : I) (z : ℂ) (h : z ∈ Metric.ball (x:ℂ) R) :
      ‖regularized W p S z i‖ ≤ u i := by
    have him : -A ≤ (z - p i).im := by
      rw [Complex.sub_im,Complex.ofReal_im,sub_zero]
      exact (abs_le.mp ((Complex.abs_im_le_norm z).trans (hz z h))).1
    unfold regularized u
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact (hj _ him).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hi, ite_eq_right hi,zero_add,← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      obtain ⟨hne,hk'⟩ := far_weight (hz _ h) (hS i hi)
      linarith only [hk _ hne him, mul_le_mul_of_nonneg_left hk' (norm_nonneg (W.K (z - p i)))]
  refine ⟨S,hh, fun z h => Summable.of_norm_bounded hu (fun i => hb i z h),?_⟩
  refine DifferentiableOn.sub (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun i z => regularized W p S z i) hu ?_ Metric.isOpen_ball hb) (differentiableOn_const _)
  intro i
  have hd := (W.entire.comp (differentiable_id.sub_const (p i:ℂ))).differentiableOn
    (s := Metric.ball (x:ℂ) R)
  by_cases hi : i ∈ S
  · simpa only [regularized,ite_eq_left hi, Function.comp_def,id_eq] using hd
  · simp only [regularized, ite_eq_right hi, Window.K]
    refine DifferentiableOn.add ?_ hd
    refine DifferentiableOn.inv (differentiableOn_id.sub_const (p i:ℂ)) ?_
    intro z h he
    change z - (p i:ℂ) = 0 at he
    exact hi (hh _ ((sub_eq_zero.mp he) ▸ h))

end FourierGaps.Line
