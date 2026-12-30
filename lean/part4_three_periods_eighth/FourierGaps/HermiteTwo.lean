-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coherence

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix Classical

private def twoOrbit (x y : E4) : AddSubgroup E4 where
  carrier := {z | ∃ m n : ℤ, (m : ℝ) • x + (n : ℝ) • y = z}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨p, q, rfl⟩
    refine ⟨m + p, n + q, ?_⟩
    simp only [Int.cast_add, add_smul]
    abel
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    refine ⟨-m, -n, ?_⟩
    simp only [Int.cast_neg, neg_smul]
    abel

private def twoGram (a b : E4) : ℝ :=
  ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2

private theorem twoGram_comm (a b : E4) :
    twoGram a b = twoGram b a := by
  unfold twoGram
  rw [real_inner_comm, mul_comm (‖a‖ ^ 2) (‖b‖ ^ 2)]

private theorem twoGram_pos (x y : E4)
    (hi : LinearIndependent ℝ ![x, y]) :
    0 < twoGram x y := by
  have hp : 0 < (Matrix.gram ℝ ![x, y]).det :=
    (Matrix.posDef_gram_iff_linearIndependent.mpr hi).det_pos
  rw [Matrix.det_fin_two] at hp
  have hxy : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm _ _
  simpa only [twoGram, Matrix.gram_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, real_inner_self_eq_norm_sq, hxy, sq] using hp

private def twoPoints (L : AddSubgroup E4) : Set E4 :=
  {z | z ∈ L ∧ z ≠ 0}

private theorem twoPoints_finite (L : AddSubgroup E4)
    (hs : MinLength (L : Set E4) 1) (R : ℝ) :
    (twoPoints L ∩ Metric.closedBall (0 : E4) R).Finite := by
  obtain ⟨A, _, hA, hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : E4) R) (half_pos hs.1)
  have hfin (z : E4) :
      (twoPoints L ∩ Metric.ball z (1 / 2)).Finite := by
    apply Set.Subsingleton.finite
    rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
    by_contra hne
    have hl := hs.2 (a - b) (L.sub_mem ha.1 hb.1) (sub_ne_zero.mpr hne)
    rw [← dist_eq_norm] at hl
    rw [Metric.mem_ball] at ha' hb'
    linarith only [hl, ha', hb', dist_triangle_right a b z]
  refine (hA.biUnion (fun z _ => hfin z)).subset ?_
  intro v hv
  obtain ⟨z, hz, hball⟩ := Set.mem_iUnion₂.mp (hc hv.2)
  exact Set.mem_iUnion₂.mpr ⟨z, hz, hv.1, hball⟩

-- Minimize over nonzero pairs in the original orbit with fixed Gram determinant.
-- Both elementary changes of a vector preserve these conditions.
private theorem twoGram_min (L : AddSubgroup E4)
    (hs : MinLength (L : Set E4) 1)
    (x y : E4) (hx : x ∈ twoPoints L) (hy : y ∈ twoPoints L) :
    ∃ a ∈ twoPoints L, ∃ b ∈ twoPoints L,
      twoGram a b = twoGram x y ∧
      ∀ u ∈ twoPoints L, ∀ v ∈ twoPoints L,
        twoGram u v = twoGram x y →
        ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  let cost : E4 × E4 → ℝ := fun p => ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  let S : Set (E4 × E4) :=
    {p | p.1 ∈ twoPoints L ∧ p.2 ∈ twoPoints L ∧
      twoGram p.1 p.2 = twoGram x y ∧ cost p ≤ cost (x, y)}
  let V := twoPoints L ∩ Metric.closedBall (0 : E4) (Real.sqrt (cost (x, y)))
  have hV : V.Finite := twoPoints_finite L hs _
  have hS : S.Finite := by
    let _ : Fintype V := hV.fintype
    let f : V × V → E4 × E4 := fun p => (p.1.val, p.2.val)
    apply (Set.finite_range f).subset
    rintro ⟨u, v⟩ ⟨hu, hv, _, hc⟩
    change ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ cost (x, y) at hc
    refine ⟨(⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩), rfl⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le
        ((le_add_of_nonneg_right (sq_nonneg ‖v‖)).trans hc)
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le
        ((le_add_of_nonneg_left (sq_nonneg ‖u‖)).trans hc)
  obtain ⟨⟨a, b⟩, ⟨ha, hb, he, hc⟩, hmin⟩ :=
    Set.exists_min_image S cost hS ⟨(x, y), hx, hy, rfl, le_rfl⟩
  refine ⟨a, ha, b, hb, he, ?_⟩
  intro u hu v hv huv
  rcases le_total (cost (u, v)) (cost (x, y)) with hle | hle
  · exact hmin (u, v) ⟨hu, hv, huv, hle⟩
  · exact hc.trans hle

private theorem twoGram_bound (L : AddSubgroup E4)
    (a b : E4) (ha : a ∈ twoPoints L) (hb : b ∈ twoPoints L)
    (hp : 0 < twoGram a b)
    (hmin : ∀ z ∈ twoPoints L, twoGram z b = twoGram a b →
      ‖a‖ ^ 2 ≤ ‖z‖ ^ 2) :
    |2 * ⟪a, b⟫_ℝ| ≤ ‖b‖ ^ 2 := by
  have hcomp (z : E4) (hz : z ∈ L) (he : twoGram z b = twoGram a b) :
      ‖a‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    refine hmin z ⟨hz, ?_⟩ he
    intro hzero
    have hp' : 0 < twoGram z b := by
      rw [he]
      exact hp
    simp [twoGram, hzero] at hp'
  have hadd := hcomp (a + b) (L.add_mem ha.1 hb.1) (by
    unfold twoGram
    rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq]
    ring)
  have hsub := hcomp (a - b) (L.sub_mem ha.1 hb.1) (by
    unfold twoGram
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
    ring)
  rw [norm_add_sq_real] at hadd
  rw [norm_sub_sq_real] at hsub
  exact abs_le.mpr ⟨by linarith only [hadd], by linarith only [hsub]⟩

theorem hermite_two (x y : E4) (hx : x ≠ 0) (hy : y ≠ 0)
    (hi : LinearIndependent ℝ ![x, y])
    (h : ∀ m n : ℤ, (m : ℝ) • x + (n : ℝ) • y ≠ 0 →
      1 ≤ ‖(m : ℝ) • x + (n : ℝ) • y‖) :
    3 / 4 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫_ℝ ^ 2 := by
  let L := twoOrbit x y
  have hs : MinLength (L : Set E4) 1 := by
    refine ⟨zero_lt_one, ?_⟩
    intro z hz
    change ∃ m n : ℤ, (m : ℝ) • x + (n : ℝ) • y = z at hz
    obtain ⟨m, n, rfl⟩ := hz
    exact h m n
  have hxL : x ∈ twoPoints L := ⟨⟨1, 0, by simp⟩, hx⟩
  have hyL : y ∈ twoPoints L := ⟨⟨0, 1, by simp⟩, hy⟩
  obtain ⟨a, ha, b, hb, he, hmin⟩ := twoGram_min L hs x y hxL hyL
  have hp : 0 < twoGram a b := by
    rw [he]
    exact twoGram_pos x y hi
  have hp' : 0 < twoGram b a := by
    rw [twoGram_comm b a]
    exact hp
  have h₁ := twoGram_bound L a b ha hb hp (by
    intro z hz hz'
    exact le_of_add_le_add_right (hmin z hz b hb (hz'.trans he)))
  have h₂ := twoGram_bound L b a hb ha hp' (by
    intro z hz hz'
    have he' : twoGram a z = twoGram x y := by
      rw [twoGram_comm a z, hz', twoGram_comm b a, he]
    exact le_of_add_le_add_left (hmin a ha z hz he'))
  rw [real_inner_comm] at h₂
  have hsq := mul_le_mul h₂ h₁ (abs_nonneg _) (sq_nonneg _)
  rw [← sq, sq_abs] at hsq
  have hprod : 1 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have ha' := pow_le_pow_left₀ zero_le_one (hs.2 a ha.1 ha.2) 2
    have hb' := pow_le_pow_left₀ zero_le_one (hs.2 b hb.1 hb.2) 2
    simpa only [one_pow, one_mul] using
      mul_le_mul ha' hb' (sq_nonneg _) (sq_nonneg _)
  change 3 / 4 ≤ twoGram x y
  rw [← he, twoGram]
  nlinarith only [hsq, hprod]

end FourierGaps
