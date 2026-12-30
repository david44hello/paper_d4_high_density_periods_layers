-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band
public import FourierGaps.BandKernel
public import FourierGaps.LineWeights

-- Control on disks gives the exponential type of the interpolant.

@[expose] public section
noncomputable section
namespace FourierGaps
namespace Line

set_option autoImplicit false

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

private theorem band_integer_heights :
    LineTB (fun n : ℤ => (n : ℝ)) := by
  refine ⟨3, fun x => ⟨Finset.Icc (⌊x⌋ - 1) (⌊x⌋ + 1), ?_, ?_⟩⟩
  · rw [Int.card_Icc]
    omega
  · intro n hn
    change |(n : ℝ) - x| ≤ 1 at hn
    obtain ⟨hl, hu⟩ := abs_le.mp hn
    have hlo : (⌊x⌋ : ℝ) - 1 ≤ (n : ℝ) := by
      linarith only [hl, Int.floor_le x]
    have hhi : (n : ℝ) < (⌊x⌋ : ℝ) + 2 := by
      linarith only [hu, Int.lt_floor_add_one x]
    have hlt : n < ⌊x⌋ + 2 := by exact_mod_cast hhi
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast hlo
    · omega

private theorem band_disk_weight (z w : ℂ) (n : ℤ)
    (hw : w ∈ Metric.ball z 1) :
    1 + ((n : ℝ) - z.re) ^ 2 ≤ 3 * (1 + ‖w - (n : ℂ)‖ ^ 2) := by
  have hd : dist z w ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_ball.mp hw).le
  have hn : ‖z - (n : ℂ)‖ ≤ 1 + ‖w - (n : ℂ)‖ := by
    simpa only [dist_eq_norm] using
      (dist_triangle z w (n : ℂ)).trans (add_le_add hd le_rfl)
  have hr := (Complex.abs_re_le_norm (z - (n : ℂ))).trans hn
  have hs := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have hre : (z - (n : ℂ)).re = z.re - (n : ℝ) := by simp
  rw [sq_abs, hre] at hs
  rw [sub_sq_comm (n : ℝ) z.re]
  nlinarith only [hs, sq_nonneg (1 - ‖w - (n : ℂ)‖),
    sq_nonneg ‖w - (n : ℂ)‖]

private theorem band_disk_im (z w : ℂ) (hw : w ∈ Metric.ball z 1) :
    |w.im| ≤ 1 + |z.im| := by
  have hd : ‖w - z‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hw).le
  have hi := (Complex.abs_im_le_norm (w - z)).trans hd
  rw [Complex.sub_im] at hi
  simpa only [sub_add_cancel] using
    (abs_add_le (w.im - z.im) z.im).trans (add_le_add hi le_rfl)

theorem interpolate_growth {r : ℝ} (hr : 0 < r) {φ : 𝓢(ℝ,ℂ)}
    (h : tsupport φ ⊆ Set.Icc (-r) r) {a : SeqC} (ha : BoundedSeq a) :
    Growth r (interpolate φ a) := by
  obtain ⟨hhol, C, hC, hK⟩ := band_kernel hr φ h
  obtain ⟨D, hD, hw⟩ := band_integer_heights.weights
  let k : ℝ := 2 * Real.pi * r
  have hk : 0 ≤ k := by
    unfold k
    positivity
  let F (n : ℤ) (w : ℂ) := a n * bandKernel φ (w - (n : ℂ))
  let A (y : ℝ) := 3 * (C * Real.exp (k * y))
  have hA (y : ℝ) : 0 ≤ A y := by
    unfold A
    positivity
  have hterm (n : ℤ) (w : ℂ) :
      ‖F n w‖ * (1 + ‖w - (n : ℂ)‖ ^ 2) ≤
        C * Real.exp (k * |w.im|) := by
    have hkw := hK (w - (n : ℂ))
    have hi : (w - (n : ℂ)).im = w.im := by simp
    rw [hi] at hkw
    unfold F
    rw [norm_mul, mul_assoc]
    refine le_trans ?_ hkw
    exact mul_le_of_le_one_left (by positivity) (ha n)
  have hbound (z : ℂ) (y : ℝ) (n : ℤ) (w : ℂ)
      (hb : w ∈ Metric.ball z 1) (hy : |w.im| ≤ y) :
      ‖F n w‖ ≤ A y * (1 + ((n : ℝ) - z.re) ^ 2)⁻¹ := by
    have he : Real.exp (k * |w.im|) ≤ Real.exp (k * y) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hk)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (band_disk_weight z w n hb)
      (norm_nonneg (F n w))).trans ?_
    unfold A
    rw [mul_left_comm ‖F n w‖ (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((hterm n w).trans (mul_le_mul_of_nonneg_left he hC.le))
      (by norm_num)
  refine ⟨?_, 3 * C * D, by positivity, ?_⟩
  · intro z
    let y : ℝ := 1 + |z.im|
    let u (n : ℤ) := A y * (1 + ((n : ℝ) - z.re) ^ 2)⁻¹
    have hu : Summable u := (hw z.re).1.mul_left (A y)
    have hb (n : ℤ) (w : ℂ) (hwz : w ∈ Metric.ball z 1) :
        ‖F n w‖ ≤ u n :=
      hbound z y n w hwz (band_disk_im z w hwz)
    have hd (n : ℤ) : DifferentiableOn ℂ (F n) (Metric.ball z 1) := by
      exact ((hhol.comp (differentiable_id.sub_const (n : ℂ))).const_mul
        (a n)).differentiableOn
    have hl : DifferentiableOn ℂ (interpolate φ a) (Metric.ball z 1) := by
      exact Complex.differentiableOn_tsum_of_summable_norm
        (F := F) hu hd Metric.isOpen_ball hb
    exact hl.differentiableAt (Metric.ball_mem_nhds z zero_lt_one)
  · intro z
    obtain ⟨hs, hle⟩ := hw z.re
    have hb (n : ℤ) :
        ‖F n z‖ ≤ A (|z.im|) * (1 + ((n : ℝ) - z.re) ^ 2)⁻¹ :=
      hbound z (|z.im|) n z (Metric.mem_ball_self zero_lt_one) le_rfl
    have hsum : Summable (fun n : ℤ => ‖F n z‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg (F n z)) hb
        (hs.mul_left (A (|z.im|)))
    change ‖∑' n : ℤ, F n z‖ ≤ _
    refine (norm_tsum_le_tsum_norm hsum).trans
      ((hsum.tsum_le_tsum hb (hs.mul_left (A (|z.im|)))).trans ?_)
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left hle (hA (|z.im|))).trans_eq ?_
    unfold A k
    ring

end Line
end FourierGaps
