-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Moment

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open scoped InnerProductSpace Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def cellG (p q : Fin 4 → Fin 4 → H) (i j : Fin 4) := (1/2:ℝ) • (p j i - q j i)

def cellM (p q : Fin 4 → Fin 4 → H) (j i : Fin 4) := (1/2:ℝ) • (p j i + q j i)

def cellEdges (p q : Fin 4 → Fin 4 → H) : ℝ :=
  ∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
    ∑ i : Fin 4, (‖p j i - p k i‖ ^ 2 + ‖p j i - q k i‖ ^ 2 +
      ‖q j i - p k i‖ ^ 2 + ‖q j i - q k i‖ ^ 2)

def cellD (p q : Fin 4 → Fin 4 → H) := cellEdges p q - 24 * e₂ H (cellG p q)

/-- The parallelogram law in a real inner product space. -/
private theorem cell_parallelogram (x y : H) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 =
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [norm_add_sq_real x y, norm_sub_sq_real x y]
  ring

/-- The sum of squared distances from a point to an opposite pair. -/
private theorem cell_midpoint (a b z : H) :
    ‖a - z‖ ^ 2 + ‖b - z‖ ^ 2 =
      2 * (‖(1 / 2 : ℝ) • (a + b) - z‖ ^ 2 +
        ‖(1 / 2 : ℝ) • (a - b)‖ ^ 2) := by
  let m : H := (1 / 2 : ℝ) • (a + b)
  let g : H := (1 / 2 : ℝ) • (a - b)
  have hhalf (x : H) : (1 / 2 : ℝ) • (x + x) = x := by
    rw [smul_add, ← add_smul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  have ha : m - z + g = a - z := by
    calc
      m - z + g = m + g - z := by abel
      _ = a - z := by
        dsimp only [m, g]
        rw [← smul_add, show a + b + (a - b) = a + a by abel, hhalf a]
  have hb : m - z - g = b - z := by
    calc
      m - z - g = m - g - z := by abel
      _ = b - z := by
        dsimp only [m, g]
        rw [← smul_sub, show a + b - (a - b) = b + b by abel, hhalf b]
  have h := cell_parallelogram (m - z) g
  rw [ha, hb] at h
  exact h

/-- The four edges between two opposite pairs in one component. -/
private theorem cell_four_edges
    (p q : Fin 4 → Fin 4 → H) (j k i : Fin 4) :
    ‖p j i - p k i‖ ^ 2 + ‖p j i - q k i‖ ^ 2 +
      ‖q j i - p k i‖ ^ 2 + ‖q j i - q k i‖ ^ 2 =
    4 * (‖cellM p q j i - cellM p q k i‖ ^ 2 +
      ‖cellG p q i j‖ ^ 2 + ‖cellG p q i k‖ ^ 2) := by
  have hk (x : H) :
      ‖x - p k i‖ ^ 2 + ‖x - q k i‖ ^ 2 =
        2 * (‖x - cellM p q k i‖ ^ 2 + ‖cellG p q i k‖ ^ 2) := by
    rw [norm_sub_rev x (p k i), norm_sub_rev x (q k i),
      norm_sub_rev x (cellM p q k i)]
    exact cell_midpoint (p k i) (q k i) x
  have hj :
      ‖p j i - cellM p q k i‖ ^ 2 + ‖q j i - cellM p q k i‖ ^ 2 =
        2 * (‖cellM p q j i - cellM p q k i‖ ^ 2 +
          ‖cellG p q i j‖ ^ 2) :=
    cell_midpoint (p j i) (q j i) (cellM p q k i)
  linear_combination hk (p j i) + hk (q j i) + 2 * hj

/-- Split a square array into its diagonal and its unordered pairs. -/
private theorem cell_sum_split (f : Fin 4 → Fin 4 → ℝ) :
    (∑ j : Fin 4, ∑ k : Fin 4, f j k) =
      (∑ j : Fin 4, f j j) +
      ∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
        (f j k + f k j) := by
  have hswap :
      (∑ j : Fin 4, ∑ k : Fin 4, if j < k then f k j else 0) =
        ∑ j : Fin 4, ∑ k : Fin 4, if k < j then f j k else 0 := by
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  simp only [Finset.sum_filter]
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hd : f j j = ∑ k : Fin 4, if k = j then f j k else 0 := by
    simp
  rw [hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rcases lt_trichotomy j k with h | h | h
  · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  · subst k
    simp
  · simp [h, ne_of_lt h, not_lt_of_ge h.le]

/-- Each of the four indices occurs in three unordered pairs. -/
private theorem cell_pair_count (f : Fin 4 → ℝ) :
    (∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
      (f j + f k)) = 3 * ∑ j : Fin 4, f j := by
  have h := cell_sum_split (fun j _ => f j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum] at h
  linarith only [h]

/-- Sum the four-edge identity and count the half-diagonal terms. -/
theorem cell_edges_eq (p q : Fin 4 → Fin 4 → H) :
    cellEdges p q =
      12 * (∑ j : Fin 4, ∑ i : Fin 4, ‖cellG p q i j‖ ^ 2) +
      ∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
        4 * ∑ i : Fin 4, ‖cellM p q j i - cellM p q k i‖ ^ 2 := by
  have h := cell_pair_count
    (fun j => ∑ i : Fin 4, ‖cellG p q i j‖ ^ 2)
  simp only [Finset.sum_add_distrib] at h
  simp only [cellEdges, cell_four_edges p q]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  linear_combination 4 * h

/-- The principal minors complete the off-diagonal symmetric squares. -/
private theorem cell_increment_identity (A : Fin 4 → Fin 4 → H) :
    12 * (∑ j : Fin 4, ∑ i : Fin 4, ‖A i j‖ ^ 2) - 24 * e₂ H A =
      12 * (∑ i : Fin 4, ‖A i i‖ ^ 2) +
      ∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
        (12 * ‖A j k + A k j‖ ^ 2 -
         24 * ⟪A j j, A k k⟫_ℝ) := by
  rw [cell_sum_split (fun j k => ‖A k j‖ ^ 2), mul_add, add_sub_assoc]
  refine congrArg (fun t : ℝ => 12 * (∑ i : Fin 4, ‖A i i‖ ^ 2) + t) ?_
  simp only [e₂, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [norm_add_sq_real (A j k) (A k j)]
  ring

/-- The Hilbert space observation identity for an individual cell. -/
theorem cellD_observations (p q : Fin 4 → Fin 4 → H) :
    cellD p q = 12 * (∑ i : Fin 4, ‖cellG p q i i‖ ^ 2) +
      ∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
        (12 * ‖cellG p q j k + cellG p q k j‖ ^ 2 -
         24 * ⟪cellG p q j j, cellG p q k k⟫_ℝ +
         4 * ∑ i : Fin 4, ‖cellM p q j i - cellM p q k i‖ ^ 2) := by
  rw [cellD, cell_edges_eq p q]
  simp only [Finset.sum_add_distrib]
  linear_combination cell_increment_identity (cellG p q)

end FourierGaps
