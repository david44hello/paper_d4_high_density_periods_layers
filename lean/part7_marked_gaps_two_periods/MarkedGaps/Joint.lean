-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.CircleAverage
public import MarkedGaps.Sector
public import MarkedGaps.Square

/-!
# Sector exclusion at the square
Version 1.00. A weighted sum of the two vectors bounds their angle without choosing an argument branch.
-/
@[expose] public section
noncomputable section

namespace MarkedGaps.Joint
open Real MeasureTheory Set Metric CircleAverage
open scoped InnerProductSpace

/-- The joint Bessel estimate for transverse labels v and v-w. -/
def Bessel (η ν : Measure Plane) (k : ℝ) : Prop :=
  ∀ E F : Set Plane, IsOpen E → IsOpen F → Bornology.IsBounded E → Bornology.IsBounded F →
    (∀ x ∈ E, ∀ y ∈ E, dist x y < 1) →
    (∀ x ∈ F, ∀ y ∈ F, dist x y < 1) →
    (∀ x ∈ E, ∀ y ∈ F, dist x y < k) → η.real E + ν.real F ≤ 1

/-- Apply Cauchy to a sum with normalized lengths in ratio one to three. -/
theorem angle {x s v : Plane} (hv : ‖v‖ = 1) (hr : 0.70 ≤ ‖x‖)
    (hd : 0 < ‖s‖) (hx : ‖x‖^2 < ⟪x,v⟫_ℝ)
    (hs : ‖s‖ * cos 0.26 < ⟪s,v⟫_ℝ) :
    0.48 < ⟪x,s⟫_ℝ / (‖x‖ * ‖s‖) := by
  have hp : 0 < ‖x‖ := by linarith
  have ha : 0.70 * ‖x‖ ≤ ⟪x,v⟫_ℝ := by nlinarith
  have hb : 0.966 * ‖s‖ ≤ ⟪s,v⟫_ℝ := by
    have hc : 0.966 ≤ cos 0.26 := by linarith [Sector.cos_quadratic_lower 0.26]
    nlinarith
  let w := ‖s‖ • x + (3 * ‖x‖) • s
  have hproj : 3.598 * (‖x‖ * ‖s‖) ≤ ‖w‖ := by
    have hw := real_inner_le_norm w v
    rw [hv,mul_one] at hw
    apply le_trans _ hw
    dsimp only [w]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left ha hd.le, mul_le_mul_of_nonneg_left hb hp.le]
  have hsq := pow_le_pow_left₀ (by positivity) hproj 2
  dsimp only [w] at hsq
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (by positivity : 0 ≤ 3*‖x‖)] at hsq
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ ‖x‖ * ‖s‖ by positivity)
  nlinarith only [hsq, sq_pos_of_pos (mul_pos hp hd)]

theorem separation {e h k T H : ℝ} (he : 0 < e) (he' : e ≤ 1/4)
    (hT : T ≤ 2.35*e^4) (hh : h ≤ 1/√2) (hk : 0 < k) (hhk : h^2-k^2 ≤ T)
    (hH : H = h + 0.23*e) (θ : ℝ) {x s : Plane}
    (hx : x ∈ truncatedDisk H θ ∩ {x | 0.70 < ‖x‖}) (hs : s ∈ sector e θ) :
    dist x s < k := by
  obtain ⟨⟨hdisk,hr⟩,hr'⟩ := hx
  obtain ⟨hlo,hhi,hangle⟩ := hs
  have hr₀ : 0.70 < ‖x‖ := hr'
  have hd : 0 < ‖s‖ := lt_trans (by positivity) hlo
  have hq := angle (norm_n θ) hr₀.le hd ((mem_disk_iff x θ).mp hdisk) hangle
  have ht := Sector.distance_sq_with_slack he he' hT hh hhk hr₀.le
    ((show ‖x‖ < H from hr).le.trans_eq hH) hlo hhi hq
  rw [mul_assoc 2 ‖x‖ ‖s‖, mul_assoc 2, show ‖x‖ * ‖s‖ * (⟪x,s⟫_ℝ / (‖x‖ * ‖s‖)) = ⟪x,s⟫_ℝ from
      mul_div_cancel₀ _ (ne_of_gt (mul_pos (by linarith) hd))] at ht
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hk.le, norm_sub_sq_real]
  linarith

theorem sector_estimate (η ν : Measure Plane) [IsLocallyFiniteMeasure η]
    [IsLocallyFiniteMeasure ν] {e h k T : ℝ} (he : 0 < e) (he' : e ≤ 1/4)
    (hT : T ≤ 2.35*e^4) (hh : h ≤ 1/√2) (h0 : 0.70 < h)
    (hk : 0 < k) (hhk : h^2-k^2 ≤ T)
    (hν : ∀ᵐ s ∂ν, e ≤ ‖s‖) (hη : ∀ᵐ x ∂η, h ≤ ‖x‖) (hjoint : Bessel η ν k) :
    0.26 / π * ν.real {s | ‖s‖ < 0.40} ≤
      1 - ∫ r in Iio (h+0.23*e), Radial.G r ∂(η.map (fun x => ‖x‖)) := by
  apply sector_le_deficit_of_cutoff η ν he hν hη (sub_pos.mpr h0)
  rw [sub_sub_cancel]
  intro θ
  let E := truncatedDisk (h + 0.23*e) θ ∩ {x : Plane | 0.70 < ‖x‖}
  have subE : E ⊆ disk θ := fun _ hx => hx.1.1
  have subF := sector_subset e θ
  apply hjoint E (sector e θ)
  · exact (isOpen_ball.inter (isOpen_lt continuous_norm continuous_const)).inter
      (isOpen_lt continuous_const continuous_norm)
  · exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_norm.mul continuous_const) (continuous_id.inner continuous_const)))
  · exact isBounded_ball.subset subE
  · exact isBounded_ball.subset subF
  · intro x hx y hy
    have hi := Metric.mem_ball.mp (subE hx)
    have hj := Metric.mem_ball.mp (subE hy)
    linarith only [hi,hj,dist_triangle_right x y ((1/2:ℝ) • n θ)]
  · intro x hx y hy
    have hi := Metric.mem_ball.mp (subF hx)
    have hj := Metric.mem_ball.mp (subF hy)
    linarith only [hi,hj,dist_triangle_right x y 0]
  · exact fun _ hx _ hy => separation he he' hT hh hk hhk rfl θ hx hy

end MarkedGaps.Joint
