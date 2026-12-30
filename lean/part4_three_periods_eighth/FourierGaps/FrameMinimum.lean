-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ReducedLift

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

private theorem frame_minimum_add {b : Frame} {x z : E4}
    (hz : z ∈ Set.range (shift b)) (hx : x ∈ Set.range (shift b)) (m : ℤ) :
    z + (m : ℝ) • x ∈ Set.range (shift b) := by
  obtain ⟨n, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := hx
  refine ⟨n + (fun i => m * k i), ?_⟩
  rw [PeriodOrbits.shift_add b n (fun i => m * k i)]
  simp only [shift, Int.cast_mul, mul_smul, Finset.smul_sum]

private theorem frame_minimum_finite {b : Frame} {x : E4}
    (hi : LinearIndependent ℝ b) (hm : MinLength (Set.range (shift b)) ‖x‖)
    (R : ℝ) :
    (Set.range (shift b) ∩ Metric.closedBall 0 R).Finite := by
  apply LayerFrame.separated_finite (b := b) hm.1
  intro m hm0
  apply hm.2 (shift b m) (Set.mem_range_self m)
  intro he
  apply hm0
  apply PeriodOrbits.shift_injective b hi
  rw [he]
  simp [shift]

private theorem frame_minimum_off_line {b : Frame} {x : E4}
    (hi : LinearIndependent ℝ b) (hx0 : x ≠ 0) :
    ∃ p ∈ Set.range (shift b), shadow x p ≠ 0 := by
  by_contra! hh
  have hr : Set.range b ⊆ Submodule.span ℝ ({x} : Set E4) := by
    rintro _ ⟨i, rfl⟩
    have he : b i - (⟪x,b i⟫_ℝ / ‖x‖ ^ 2) • x = 0 :=
      hh (b i) (LayerFrame.mem b i)
    exact Submodule.mem_span_singleton.mpr
      ⟨⟪x,b i⟫_ℝ / ‖x‖ ^ 2, (sub_eq_zero.mp he).symm⟩
  have hd := Submodule.finrank_mono (Submodule.span_le.mpr hr)
  rw [finrank_span_eq_card hi, finrank_span_singleton hx0] at hd
  norm_num at hd

theorem frame_minimum {b : Frame} {x : E4} (hi : LinearIndependent ℝ b)
    (hx : x ∈ Set.range (shift b)) (hm : MinLength (Set.range (shift b)) ‖x‖) :
    ∃ y : E4, y ∈ Set.range (shift b) ∧ shadow x y ≠ 0 ∧
      ‖y‖^2 ≤ ‖shadow x y‖^2 + ‖x‖^2 / 4 ∧
      (∀ z ∈ Set.range (shift b), shadow x z ≠ 0 → ‖shadow x y‖ ≤ ‖shadow x z‖) ∧
      ∃ w ∈ Set.range (shift b), shadow x w ≠ 0 ∧
        ∀ z ∈ Set.range (shift b), shadow x z ≠ 0 → ‖w‖ ≤ ‖z‖ := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp hm.1
  obtain ⟨p, hp, hp0⟩ := frame_minimum_off_line hi hx0
  let R : ℝ := Real.sqrt (‖shadow x p‖^2 + ‖x‖^2 / 4)
  let S : Set E4 :=
    {z | z ∈ Set.range (shift b) ∧ shadow x z ≠ 0 ∧ ‖z‖ ≤ R}
  have hS : S.Finite := by
    refine (frame_minimum_finite hi hm R).subset ?_
    intro z hz
    refine ⟨hz.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.2.2
  -- Every sufficiently short shadow has a reduced representative in S.
  have reduce (z : E4) (hz : z ∈ Set.range (shift b)) (hz0 : shadow x z ≠ 0)
      (hle : ‖shadow x z‖ ≤ ‖shadow x p‖) :
      ∃ y ∈ S, shadow x y = shadow x z ∧
        ‖y‖^2 ≤ ‖shadow x y‖^2 + ‖x‖^2 / 4 := by
    obtain ⟨m, _, hred⟩ := reduce_along hx0 z
    have he : shadow x (z + (m : ℝ) • x) = shadow x z := by
      rw [shadow_add, shadow_smul, shadow_self, smul_zero, add_zero]
    have hR : ‖z + (m : ℝ) • x‖ ≤ R :=
      Real.le_sqrt_of_sq_le (hred.trans
        (add_le_add (pow_le_pow_left₀ (norm_nonneg (shadow x z)) hle 2) le_rfl))
    refine ⟨z + (m : ℝ) • x, ⟨frame_minimum_add hz hx m, ?_, hR⟩, he, ?_⟩
    · rw [he]
      exact hz0
    · rw [he]
      exact hred
  obtain ⟨p', hp', hep, _⟩ := reduce p hp hp0 le_rfl
  have hne : S.Nonempty := ⟨p', hp'⟩
  obtain ⟨a, ha, hmin⟩ :=
    Set.exists_min_image S (fun z : E4 => ‖shadow x z‖) hS hne
  have hap : ‖shadow x a‖ ≤ ‖shadow x p‖ := by
    rw [← hep]
    exact hmin p' hp'
  obtain ⟨y, hy, hey, hred⟩ := reduce a ha.1 ha.2.1 hap
  obtain ⟨w, hw, hwmin⟩ :=
    Set.exists_min_image S (fun z : E4 => ‖z‖) hS hne
  refine ⟨y, hy.1, hy.2.1, hred, ?_, w, hw.1, hw.2.1, ?_⟩
  · intro z hz hz0
    rw [hey]
    rcases le_total ‖shadow x z‖ ‖shadow x p‖ with hle | hle
    · obtain ⟨v, hv, hev, _⟩ := reduce z hz hz0 hle
      rw [← hev]
      exact hmin v hv
    · exact hap.trans hle
  · intro z hz hz0
    rcases le_total ‖z‖ R with hle | hle
    · exact hwmin z ⟨hz, hz0, hle⟩
    · exact hw.2.2.trans hle

end FourierGaps
end
end
