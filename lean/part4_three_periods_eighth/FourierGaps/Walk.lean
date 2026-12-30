-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Atlas

/-!
# Accumulation of frame and location errors
Version 1.00. Along an arbitrary finite root word, the frame error is linear
and the endpoint error is quadratic in its length.
-/

@[expose] public section
noncomputable section
namespace FourierGaps.Atlas
open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ : ℝ} (A : Atlas X θ)

theorem word_norm (p : List Root) : ‖(p.map rootVec).sum.val‖ ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | cons r p ih =>
    rw [List.map_cons, List.sum_cons, AddSubgroup.coe_add, List.length_cons, Nat.cast_succ]
    exact (norm_add_le _ _).trans (by linarith [root_small _ (rootVec_mem r)])

theorem walk (E : ℝ) (hE : 0 ≤ E) (p : List Root) (i : X.Site) (g : latticeAut)
    (hc : X.Clear θ (2 * p.length + 7) i)
    (ht : ∀ j, dist (X.pos i) (X.pos j) ≤ 2 * p.length → X.tolerance θ j ≤ E) :
    ∃ (j : X.Site) (g' : latticeAut), dist (X.pos i) (X.pos j) ≤ 2 * p.length ∧
      ‖X.pos j - X.pos i - A.axes i g (p.map rootVec).sum‖ ≤
        10 ^ 6 * E * (p.length : ℝ) ^ 2 ∧
      ∀ v : L, ‖A.axes j g' v - A.axes i g v‖ ≤ 10 ^ 6 * E * p.length * ‖v.val‖ := by
  induction p generalizing i g with
  | nil => exact ⟨i, g, by simp, by simp [axes], by simp⟩
  | cons r p ih =>
    simp only [List.length_cons, Nat.cast_succ] at hc ht ⊢
    have hi : X.Clear θ 7 i := hc.shrink (by rw [dist_self]; linarith [Nat.cast_nonneg (α := ℝ) p.length])
    obtain ⟨j, f, hd, he, hu⟩ := A.step i hi g r
    have hlen := Nat.cast_nonneg (α := ℝ) p.length
    have ht₀ := ht i (by rw [dist_self]; linarith)
    have ht₁ := ht j (by linarith)
    have hstep (v : L) : ‖A.axes j f v - A.axes i g v‖ ≤ 10 ^ 6 * E * ‖v.val‖ :=
      (hu v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have hnext (k : X.Site) (hk : dist (X.pos j) (X.pos k) ≤ 2 * p.length) :
        X.tolerance θ k ≤ E := ht k (by linarith [dist_triangle (X.pos i) (X.pos j) (X.pos k)])
    obtain ⟨k, f', hd', he', hu'⟩ := ih j f (hc.shrink (by linarith)) hnext
    refine ⟨k, f', by linarith [dist_triangle (X.pos i) (X.pos j) (X.pos k)], ?_, ?_⟩
    · let v := (p.map rootVec).sum
      rw [List.map_cons, List.sum_cons, axes_add]
      have hiden : X.pos k - X.pos i - (A.axes i g (rootVec r) + A.axes i g v) =
          (X.pos k - X.pos j - A.axes j f v) + (X.pos j - X.pos i - A.axes i g (rootVec r)) +
          (A.axes j f v - A.axes i g v) := by abel
      rw [hiden]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add he' he))
        (hstep v)).trans ?_)
      have hsmall : ‖v.val‖ ≤ 2 * p.length := word_norm p
      linarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (10 : ℝ) ^ 6 * E by positivity), ht₀, hE]
    · intro v
      exact (norm_sub_le_norm_sub_add_norm_sub (A.axes k f' v) (A.axes j f v) (A.axes i g v)).trans
        ((add_le_add (hu' v) (hstep v)).trans_eq (by ring))

/-- Every reference vector of length at most R develops to an actual site and
a compatible frame as long as its surrounding ball is clear. -/
theorem reach {R E : ℝ} (hE : 0 ≤ E) (i : X.Site) (g : latticeAut)
    (hc : X.Clear θ (40 * R + 7) i)
    (ht : ∀ j, dist (X.pos i) (X.pos j) ≤ 40 * R → X.tolerance θ j ≤ E)
    (v : L) (hv : ‖v.val‖ ≤ R) :
    ∃ (j : X.Site) (g' : latticeAut), dist (X.pos i) (X.pos j) ≤ 40 * R ∧
      ‖X.pos j - X.pos i - A.axes i g v‖ ≤ 4 * 10 ^ 8 * E * R ^ 2 ∧
      ∀ u : L, ‖A.axes j g' u - A.axes i g u‖ ≤ 2 * 10 ^ 7 * E * R * ‖u.val‖ := by
  obtain ⟨p, hp, hl⟩ := root_walk v
  have hlen : (p.length : ℝ) ≤ 20 * R := by linarith
  obtain ⟨j, f, hd, he, hq⟩ := A.walk E hE p i g (hc.shrink (by rw [dist_self]; linarith))
    (fun j hj => ht j (by linarith))
  rw [hp] at he
  refine ⟨j, f, by linarith, he.trans ?_, fun u => (hq u).trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen 2)
      (by positivity : 0 ≤ (10 : ℝ) ^ 6 * E)).trans_eq (by ring)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ (10 : ℝ) ^ 6 * E)).trans_eq (by ring)

end FourierGaps.Atlas
