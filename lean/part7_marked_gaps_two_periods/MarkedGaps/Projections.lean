-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.TraceBridge
public import MarkedGaps.Bessel
public import MarkedGaps.SpectralLimit

/-!
# Trace inequalities without boundary errors
Version 1.00. Weight the complementary Gram matrices by the same summable coefficients and pass from finite sets of occurrences to all occurrences.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Projections
open Filter Metric MeasureTheory Real Window WindowLimit Moving Bessel
open scoped Topology ComplexConjugate

theorem swap_area (s t : ℝ) (x : Plane) : overlap s t x = overlap t s x := by
  have he : (fun y => x - y) ⁻¹' (ball 0 t ∩ ball x s) = ball 0 s ∩ ball x t := by
    ext y
    simp only [Set.mem_preimage,Set.mem_inter_iff,mem_ball,dist_eq_norm,sub_zero,
      sub_right_comm x y x, sub_self,zero_sub,norm_neg]
    rw [norm_sub_rev x y,and_comm]
  unfold overlap Measure.real
  rw [← he, (volume.measurePreserving_sub_left x).measure_preimage
    (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]

theorem even_area (s t : ℝ) (x : Plane) : overlap s t (-x) = overlap s t x := by
  have he : Neg.neg ⁻¹' (ball (0 : Plane) s ∩ ball x t) = ball 0 s ∩ ball (-x) t := by
    ext y
    simp only [Set.mem_preimage,Set.mem_inter_iff,mem_ball,dist_zero_right,norm_neg,
      ← dist_neg_neg y (-x),neg_neg]
  unfold overlap Measure.real
  rw [← he, (Measure.measurePreserving_neg volume).measure_preimage
    (measurableSet_ball.inter measurableSet_ball).nullMeasurableSet]

variable {X : Marked} {u : ℝ} {w v q c : X.Site → ℂ}
  {s t r : ℝ}

theorem conjugate_amp (hc : Normalized X u c) (w : X.Site → ℂ) (x : Plane) :
    amp X (fun i => conj (w i)) c (-x) = conj (amp X w c x) := by
  unfold amp
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro i
  have h : conj (c i) = c i := by
    apply Complex.ext <;> simp [(hc.2.1 i).2]
  have hw : wave (X.pos i) (-x) = conj (wave (X.pos i) x) := by
    simp [wave]
  rw [hw,map_mul,map_mul,h]

theorem conjugate_overlap (hc : Normalized X u c) (hw : ∀ i, ‖w i‖ = 1) (s t : ℝ) :
    (∫ x, overlap s t x ∂(spectrum X (fun i => conj (w i)) c u)) =
      ∫ x, overlap s t x ∂(spectrum X w c u) := by
  have hw' : ∀ i, ‖conj (w i)‖ = 1 := by simp [hw]
  rw [WindowMeasure.integral_spectrum u (continuous_amp X hw' hc.1),
    WindowMeasure.integral_spectrum u (continuous_amp X hw hc.1)]
  congr 1
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by simp only [even_area,conjugate_amp hc,Complex.norm_conj])

theorem converge (hc : Normalized X u c) (hw : ∀ i, ‖w i‖ = 1) (s t : ℝ) :
    Tendsto (fun I : Finset X.Site => (∫ x in ball (0:Plane) s, ∫ y in ball (0:Plane) t,
      ‖poly X w c I (x-y)‖ ^ 2) / u ^ 2)
    atTop (𝓝 (∫ ξ, overlap s t ξ ∂(spectrum X w c u))) := by
  have ha := continuous_amp X hw hc.1
  rw [WindowMeasure.integral_spectrum u ha]
  have hl := (tendsto_integral_integral_norm_sq_poly X hw hc.1
    (E := ball 0 s) (F := ball 0 t) isBounded_ball isBounded_ball).div_const (u^2)
  rw [LensIntegral.integral_sub_balls s t (f := fun x => ‖amp X w c x‖ ^ 2) (ha.norm.pow 2)] at hl
  exact hl

private theorem lhs (hu : 0 < u) (hc : Normalized X u c) (A : ℝ) :
    Tendsto (fun I : Finset X.Site => ((A-u)*u)*(∑ i ∈ I, ‖c i‖^2)/u^2)
    atTop (𝓝 (A-u)) := by
  have h := ((tendsto_const_nhds (x := (A-u)*u)).mul hc.2.2).div_const (u^2)
  rwa [show (A-u)*u*u/u^2 = A-u by field_simp] at h

theorem three (hu : 0 < u) (hgap : X.Gap (fun _=>1) 1 u) (hc : Normalized X u c)
    (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hj : Window.Joint X u w v (ball 0 s) (ball 0 t)) :
    π*(s^2+t^2+r^2) - u ≤
      (∫ ξ, overlap s r ξ ∂(spectrum X (fun i => w i * conj (q i)) c u)) +
      (∫ ξ, overlap t r ξ ∂(spectrum X (fun i => v i * conj (q i)) c u)) := by
  have hq' := FiniteJoint.single hu hgap hq (narrow_ball 0 hr')
  refine le_of_tendsto_of_tendsto (lhs hu hc _) ((converge hc (unit_quotient hw hq) s r).add
    (converge hc (unit_quotient hv hq) t r)) (Eventually.of_forall fun I => ?_)
  have h := TraceBridge.three_projection hu hw hv hq (narrow_ball _ hs')
    (narrow_ball _ ht') (narrow_ball _ hr') hj hq' I c
  rw [Spectral.disk_area 0 hs,Spectral.disk_area 0 ht,Spectral.disk_area 0 hr,
    ← mul_add,← mul_add] at h
  exact (div_le_div_of_nonneg_right h (sq_nonneg u)).trans_eq (add_div _ _ _)

theorem one (hu : 0 < u) (hgap : X.Gap (fun _=>1) 1 u) (hc : Normalized X u c)
    (hw : ∀ i, ‖w i‖ = 1) (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    π/4 + gainAt (spectrum X w c u) s ≤ u := by
  have hp := FiniteJoint.single hu hgap hw (narrow_ball 0 hs')
  have hq := FiniteJoint.single hu hgap (w := fun _ => 1) (by simp) (narrow_ball 0 le_rfl)
  have hl : π*(s^2+(1/2)^2) - u ≤ ∫ ξ, overlap s (1/2) ξ ∂(spectrum X w c u) := by
    refine le_of_tendsto_of_tendsto (lhs hu hc _) (converge hc hw s (1/2))
      (Eventually.of_forall fun I => ?_)
    have h := TraceBridge.two_projection hu hw (by simp : ∀ _ : X.Site, ‖(1:ℂ)‖ = 1)
      (narrow_ball _ hs') (narrow_ball _ le_rfl) hp hq I c
    simp only [Spectral.disk_area 0 hs,Spectral.disk_area 0 (by norm_num : (0:ℝ) ≤ 1/2),
      ← mul_add,map_one,mul_one] at h
    exact div_le_div_of_nonneg_right h (sq_nonneg u)
  simp_rw [swap_area s (1/2)] at hl
  unfold gainAt
  linarith

end MarkedGaps.Projections
