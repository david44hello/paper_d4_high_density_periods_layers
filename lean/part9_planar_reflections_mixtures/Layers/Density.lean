-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Foundation

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter MeasureTheory
open scoped Topology Classical

@[simp] theorem Config.mem_window {X : Config} {r : ℝ} {i : X.Site} :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := Set.Finite.mem_toFinset _
private lemma volume_ball_e4_kernel (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : E4) r)).toReal =
      r ^ 4 * (volume (Metric.ball (0 : E4) 1)).toReal := by
  rw [InnerProductSpace.volume_ball (0 : E4) r, InnerProductSpace.volume_ball (0 : E4) 1]
  have hdim : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
  rw [hdim]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

private lemma volume_ball1_e4_kernel_pos : 0 < (volume (Metric.ball (0 : E4) 1)).toReal := by
  have hne0 : volume (Metric.ball (0 : E4) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
  have hneTop : volume (Metric.ball (0 : E4) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  exact ENNReal.toReal_pos hne0 hneTop
theorem ball_volume_ratio (s : ℝ) :
    Tendsto (fun r : ℝ => volume.real (Metric.ball (0 : E4) (r + s)) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 1) := by
  have hr : Tendsto (fun r : ℝ => 1 + s / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := s) |>.div_atTop tendsto_id)
  have hl := hr.pow 4
  rw [one_pow] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-s)] with r hr0 hrs
  simp only [measureReal_def, volume_ball_e4_kernel _ hr0.le,
    volume_ball_e4_kernel (r + s) (by linarith : 0 ≤ r + s)]
  have hV := volume_ball1_e4_kernel_pos
  field_simp

private theorem density_shifted_limit (X : Config) (hx : X.HalfDensity) (a : ℝ) :
    Tendsto (fun r : ℝ => ((X.window (r + a)).card : ℝ) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hshift : Tendsto (fun r : ℝ => r + a) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b - a)] with r hr
    exact sub_le_iff_le_add.mp hr
  unfold Config.HalfDensity at hx
  have h := (hx.comp hshift).mul (ball_volume_ratio a)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hshift.eventually (eventually_gt_atTop (0 : ℝ))] with r hr
  have hv : 0 < volume.real (Metric.ball (0 : E4) (r + a)) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
      measure_ball_lt_top.ne
  exact div_mul_div_cancel₀ hv.ne'

private theorem density_window_card_le (X Y : Config) (ε : ℝ)
    (e : X.Site ≃ Y.Site)
    (he : ∀ i : X.Site, dist (X.pos i) (Y.pos (e i)) ≤ ε) (r : ℝ) :
    (X.window r).card ≤ (Y.window (r + ε)).card := by
  have hsub : (X.window r).map e.toEmbedding ⊆ Y.window (r + ε) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    apply Config.mem_window.mpr
    change ‖Y.pos (e i)‖ < r + ε
    have hi' : ‖X.pos i‖ < r := Config.mem_window.mp hi
    have hnorm : ‖Y.pos (e i)‖ - ‖X.pos i‖ ≤ ‖Y.pos (e i) - X.pos i‖ :=
      norm_sub_norm_le (Y.pos (e i)) (X.pos i)
    rw [← dist_eq_norm, dist_comm (Y.pos (e i)) (X.pos i)] at hnorm
    linarith only [hi', hnorm, he i]
  simpa only [Finset.card_map] using Finset.card_le_card hsub

/-- A uniformly bounded displacement preserves half-density, including multiplicities. -/
theorem Config.Displaced.halfDensity {X Y : Config} {ε : ℝ}
    (h : X.Displaced Y ε) (hx : X.HalfDensity) : Y.HalfDensity := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ j : Y.Site, dist (Y.pos j) (X.pos (e.symm j)) ≤ ε := by
    intro j
    rw [dist_comm]
    simpa only [e.apply_symm_apply] using he (e.symm j)
  have hinner : ∀ r : ℝ, (X.window (r + -ε)).card ≤ (Y.window r).card := by
    intro r
    have hc := density_window_card_le X Y ε e he (r + -ε)
    rw [show r + -ε + ε = r by ring] at hc
    exact hc
  have houter : ∀ r : ℝ, (Y.window r).card ≤ (X.window (r + ε)).card :=
    density_window_card_le Y X ε e.symm he'
  have hvol : ∀ r : ℝ, 0 ≤ volume.real (Metric.ball (0 : E4) r) := by
    intro r
    exact ENNReal.toReal_nonneg
  unfold Config.HalfDensity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (density_shifted_limit X hx (-ε)) (density_shifted_limit X hx ε) ?_ ?_
  · intro r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hinner r)) (hvol r)
  · intro r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (houter r)) (hvol r)

end FourierGaps
