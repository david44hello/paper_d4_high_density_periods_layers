-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

private theorem binary_reduce_finite (x y : E4) (r R : ℝ) (hr : 0 < r)
    (hl : ∀ z ∈ binaryPlane x y, z ≠ 0 → r ≤ ‖z‖) :
    (binaryPlane x y ∩ Metric.closedBall (0 : E4) R).Finite := by
  have hdiff (a b : E4) (ha : a ∈ binaryPlane x y) (hb : b ∈ binaryPlane x y) :
      a - b ∈ binaryPlane x y := by
    obtain ⟨i, j, rfl⟩ := ha
    obtain ⟨k, l, rfl⟩ := hb
    refine ⟨i - k, j - l, ?_⟩
    simp only [Int.cast_sub, sub_smul]
    abel
  obtain ⟨A, _, hA, hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : E4) R) (half_pos hr)
  have hfin (z : E4) :
      (binaryPlane x y ∩ Metric.ball z (r / 2)).Finite := by
    apply Set.Subsingleton.finite
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    by_contra hne
    have h := hl (a - b) (hdiff a b ha hb) (sub_ne_zero.mpr hne)
    rw [← dist_eq_norm] at h
    rw [Metric.mem_ball] at ha' hb'
    linarith only [h, ha', hb', dist_triangle_right a b z]
  refine (hA.biUnion (fun z _ => hfin z)).subset ?_
  intro v hv
  obtain ⟨z, hz, hball⟩ := Set.mem_iUnion₂.mp (hc hv.2)
  exact Set.mem_iUnion₂.mpr ⟨z, hz, hv.1, hball⟩

-- Minimize the sum of squared lengths with both invariants fixed.
private theorem binary_reduce_min (x y : E4) (r : ℝ) (hr : 0 < r)
    (hl : ∀ z ∈ binaryPlane x y, z ≠ 0 → r ≤ ‖z‖) :
    ∃ p q : E4, binaryPlane p q = binaryPlane x y ∧ gramTwo p q = gramTwo x y ∧
      ‖p‖ ≤ ‖q‖ ∧
      ∀ u v : E4, binaryPlane u v = binaryPlane x y → gramTwo u v = gramTwo x y →
        ‖p‖ ^ 2 + ‖q‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  let cost : E4 × E4 → ℝ := fun p => ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  let S : Set (E4 × E4) :=
    {p | binaryPlane p.1 p.2 = binaryPlane x y ∧
      gramTwo p.1 p.2 = gramTwo x y ∧ cost p ≤ cost (x, y)}
  let V := binaryPlane x y ∩ Metric.closedBall (0 : E4) (Real.sqrt (cost (x, y)))
  have hV : V.Finite :=
    binary_reduce_finite x y r (Real.sqrt (cost (x, y))) hr hl
  have hS : S.Finite := by
    let _ : Fintype V := hV.fintype
    let f : V × V → E4 × E4 := fun p => (p.1.val, p.2.val)
    apply (Set.finite_range f).subset
    rintro ⟨u, v⟩ ⟨he, _, hc⟩
    change binaryPlane u v = binaryPlane x y at he
    change ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ cost (x, y) at hc
    have hu : u ∈ binaryPlane x y := by
      rw [← he]
      exact ⟨1, 0, by simp⟩
    have hv : v ∈ binaryPlane x y := by
      rw [← he]
      exact ⟨0, 1, by simp⟩
    refine ⟨(⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩), rfl⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le
        ((le_add_of_nonneg_right (sq_nonneg ‖v‖)).trans hc)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le
        ((le_add_of_nonneg_left (sq_nonneg ‖u‖)).trans hc)
  obtain ⟨⟨a, b⟩, ⟨he, hd, hc⟩, hmin⟩ :=
    Set.exists_min_image S cost hS ⟨(x, y), rfl, rfl, le_rfl⟩
  have hglobal (u v : E4) (huv : binaryPlane u v = binaryPlane x y)
      (hdv : gramTwo u v = gramTwo x y) :
      ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rcases le_total (cost (u, v)) (cost (x, y)) with hle | hle
    · exact hmin (u, v) ⟨huv, hdv, hle⟩
    · exact hc.trans hle
  rcases le_total ‖a‖ ‖b‖ with hab | hba
  · exact ⟨a, b, he, hd, hab, hglobal⟩
  · have hswap : binaryPlane b a = binaryPlane a b := by
      apply Set.ext
      intro z
      constructor
      · rintro ⟨i, j, rfl⟩
        exact ⟨j, i, add_comm _ _⟩
      · rintro ⟨i, j, rfl⟩
        exact ⟨j, i, add_comm _ _⟩
    have hgram : gramTwo b a = gramTwo a b := by
      unfold gramTwo
      rw [real_inner_comm, mul_comm (‖b‖ ^ 2) (‖a‖ ^ 2)]
    refine ⟨b, a, hswap.trans he, hgram.trans hd, hba, ?_⟩
    intro u v huv hdv
    rw [add_comm (‖b‖ ^ 2) (‖a‖ ^ 2)]
    exact hglobal u v huv hdv

private theorem binary_reduce_add (p q : E4) :
    binaryPlane p (q + p) = binaryPlane p q ∧
      gramTwo p (q + p) = gramTwo p q := by
  constructor
  · apply Set.ext
    intro z
    constructor
    · rintro ⟨i, j, rfl⟩
      refine ⟨i + j, j, ?_⟩
      simp only [Int.cast_add, add_smul, smul_add]
      abel
    · rintro ⟨i, j, rfl⟩
      refine ⟨i - j, j, ?_⟩
      simp only [Int.cast_sub, sub_smul, smul_add]
      abel
  · have hqp : ⟪q, p⟫_ℝ = ⟪p, q⟫_ℝ := real_inner_comm _ _
    unfold gramTwo
    rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, hqp]
    ring

theorem binary_reduce {x y : E4} {r : ℝ} (hr : 0 < r)
    (hg : 0 < gramTwo x y) (hl : ∀ z ∈ binaryPlane x y, z ≠ 0 → r ≤ ‖z‖) :
    ∃ p q : E4, binaryPlane p q = binaryPlane x y ∧ gramTwo p q = gramTwo x y ∧
      p ≠ 0 ∧ q ≠ 0 ∧ ‖p‖ ≤ ‖q‖ ∧ |2*⟪p,q⟫_ℝ| ≤ ‖p‖^2 := by
  obtain ⟨p, q, he, hd, hpq, hmin⟩ := binary_reduce_min x y r hr hl
  have hpos : 0 < gramTwo p q := by
    rw [hd]
    exact hg
  have hp : p ≠ 0 := by
    intro h
    simp [gramTwo, h] at hpos
  have hq : q ≠ 0 := by
    intro h
    simp [gramTwo, h] at hpos
  refine ⟨p, q, he, hd, hp, hq, hpq, ?_⟩
  obtain ⟨hpa, hga⟩ := binary_reduce_add p q
  obtain ⟨hps, hgs⟩ := binary_reduce_add p (q - p)
  rw [sub_add_cancel] at hps hgs
  have hadd : ‖q‖ ^ 2 ≤ ‖q + p‖ ^ 2 :=
    le_of_add_le_add_left (hmin p (q + p) (hpa.trans he) (hga.trans hd))
  have hsub : ‖q‖ ^ 2 ≤ ‖q - p‖ ^ 2 :=
    le_of_add_le_add_left (hmin p (q - p) (hps.symm.trans he) (hgs.symm.trans hd))
  have hqp : ⟪q, p⟫_ℝ = ⟪p, q⟫_ℝ := real_inner_comm _ _
  rw [norm_add_sq_real, hqp] at hadd
  rw [norm_sub_sq_real, hqp] at hsub
  exact abs_le.mpr ⟨by linarith only [hadd], by linarith only [hsub]⟩

end FourierGaps
end
end
