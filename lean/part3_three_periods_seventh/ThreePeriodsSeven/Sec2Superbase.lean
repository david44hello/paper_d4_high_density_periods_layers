-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Reciprocal
public import FourierGaps.ShortestLabel
public import FourierGaps.FrameMinimum
public import ThreePeriodsSeven.Sec2CertCore

/-!
# Section 2.1: Three-dimensional obtuse superbase and 16-tree determinant
Version 1.00. Proves that every 3D lattice in `vᗮ ⊂ ℝ⁴` admits an obtuse superbase
`(v₀', v₁', v₂', v₃')` summing to zero with pairwise inner products `≤ 0`,
verifies the quadratic form `B_x(c)` and the 16-tree determinant identity `D(x) = 1/(4u²)`,
and establishes the initial upper bound `x_e < 0.55` when (1) fails for `5/2 ≤ u ≤ √7`.
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps Real
open scoped InnerProductSpace Matrix Classical

/-- Real 16-tree determinant polynomial `D(x)` on `Fin 6 → ℝ` (edges `01,02,03,12,13,23`). -/
def detReal (x : Fin 6 → ℝ) : ℝ :=
  x 0 * (x 1 * (x 2 + x 4 + x 5) + x 2 * (x 3 + x 5) + x 3 * (x 4 + x 5) + x 4 * x 5) +
  x 1 * (x 2 * (x 3 + x 4) + x 3 * (x 4 + x 5) + x 4 * x 5) +
  x 2 * (x 3 * (x 4 + x 5) + x 4 * x 5)

/-- Quadratic form `B_x(c) = ∑_{i<j} x_{ij} (c_i - c_j)²` for `c : Fin 4 → ℤ`. -/
def formReal (x : Fin 6 → ℝ) (c : Fin 4 → ℤ) : ℝ :=
  x 0 * ((c 0 - c 1 : ℤ) : ℝ) ^ 2 +
  x 1 * ((c 0 - c 2 : ℤ) : ℝ) ^ 2 +
  x 2 * ((c 0 - c 3 : ℤ) : ℝ) ^ 2 +
  x 3 * ((c 1 - c 2 : ℤ) : ℝ) ^ 2 +
  x 4 * ((c 1 - c 3 : ℤ) : ℝ) ^ 2 +
  x 5 * ((c 2 - c 3 : ℤ) : ℝ) ^ 2

private lemma superbase_diag (w : Fin 4 → E4) (hsum : w 0 + w 1 + w 2 + w 3 = 0) :
    ⟪w 0, w 0⟫_ℝ = -(⟪w 0, w 1⟫_ℝ + ⟪w 0, w 2⟫_ℝ + ⟪w 0, w 3⟫_ℝ) ∧
    ⟪w 1, w 1⟫_ℝ = -(⟪w 0, w 1⟫_ℝ + ⟪w 1, w 2⟫_ℝ + ⟪w 1, w 3⟫_ℝ) ∧
    ⟪w 2, w 2⟫_ℝ = -(⟪w 0, w 2⟫_ℝ + ⟪w 1, w 2⟫_ℝ + ⟪w 2, w 3⟫_ℝ) ∧
    ⟪w 3, w 3⟫_ℝ = -(⟪w 0, w 3⟫_ℝ + ⟪w 1, w 3⟫_ℝ + ⟪w 2, w 3⟫_ℝ) := by
  have d0 := congrArg (fun u => ⟪w 0, u⟫_ℝ) hsum
  have d1 := congrArg (fun u => ⟪w 1, u⟫_ℝ) hsum
  have d2 := congrArg (fun u => ⟪w 2, u⟫_ℝ) hsum
  have d3 := congrArg (fun u => ⟪w 3, u⟫_ℝ) hsum
  simp only [inner_add_right, inner_zero_right] at d0 d1 d2 d3
  have c10 : ⟪w 1, w 0⟫_ℝ = ⟪w 0, w 1⟫_ℝ := real_inner_comm (w 0) (w 1)
  have c20 : ⟪w 2, w 0⟫_ℝ = ⟪w 0, w 2⟫_ℝ := real_inner_comm (w 0) (w 2)
  have c30 : ⟪w 3, w 0⟫_ℝ = ⟪w 0, w 3⟫_ℝ := real_inner_comm (w 0) (w 3)
  have c21 : ⟪w 2, w 1⟫_ℝ = ⟪w 1, w 2⟫_ℝ := real_inner_comm (w 1) (w 2)
  have c31 : ⟪w 3, w 1⟫_ℝ = ⟪w 1, w 3⟫_ℝ := real_inner_comm (w 1) (w 3)
  have c32 : ⟪w 3, w 2⟫_ℝ = ⟪w 2, w 3⟫_ℝ := real_inner_comm (w 2) (w 3)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- For four vectors summing to zero with `x_{ij} = -⟨v_i, v_j⟩`, `‖∑ c_i v_i‖² = B_x(c)`. -/
theorem norm_sq_eq_formReal (w : Fin 4 → E4) (hsum : w 0 + w 1 + w 2 + w 3 = 0)
    (c : Fin 4 → ℤ) :
    ‖∑ i : Fin 4, (c i : ℝ) • w i‖ ^ 2 =
      formReal (fun e => match e with
        | 0 => -⟪w 0, w 1⟫_ℝ | 1 => -⟪w 0, w 2⟫_ℝ | 2 => -⟪w 0, w 3⟫_ℝ
        | 3 => -⟪w 1, w 2⟫_ℝ | 4 => -⟪w 1, w 3⟫_ℝ | 5 => -⟪w 2, w 3⟫_ℝ) c := by
  obtain ⟨h0, h1, h2, h3⟩ := superbase_diag w hsum
  have c10 : ⟪w 1, w 0⟫_ℝ = ⟪w 0, w 1⟫_ℝ := real_inner_comm (w 0) (w 1)
  have c20 : ⟪w 2, w 0⟫_ℝ = ⟪w 0, w 2⟫_ℝ := real_inner_comm (w 0) (w 2)
  have c30 : ⟪w 3, w 0⟫_ℝ = ⟪w 0, w 3⟫_ℝ := real_inner_comm (w 0) (w 3)
  have c21 : ⟪w 2, w 1⟫_ℝ = ⟪w 1, w 2⟫_ℝ := real_inner_comm (w 1) (w 2)
  have c31 : ⟪w 3, w 1⟫_ℝ = ⟪w 1, w 3⟫_ℝ := real_inner_comm (w 1) (w 3)
  have c32 : ⟪w 3, w 2⟫_ℝ = ⟪w 2, w 3⟫_ℝ := real_inner_comm (w 2) (w 3)
  rw [← real_inner_self_eq_norm_sq]
  simp only [Fin.sum_univ_four, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, formReal]
  rw [c10, c20, c30, c21, c31, c32, h0, h1, h2, h3]
  push_cast
  ring

/-- 16-tree determinant identity: the `3×3` Gram determinant of `(w 0, w 1, w 2)`
equals `detReal x` where `x_{ij} = -⟨w_i, w_j⟩` and `w 0 + w 1 + w 2 + w 3 = 0`. -/
theorem gram_det_eq_detReal (w : Fin 4 → E4) (hsum : w 0 + w 1 + w 2 + w 3 = 0) :
    Matrix.det (Matrix.of fun i j : Fin 3 => ⟪w (Fin.castSucc i), w (Fin.castSucc j)⟫_ℝ) =
      detReal (fun e => match e with
        | 0 => -⟪w 0, w 1⟫_ℝ | 1 => -⟪w 0, w 2⟫_ℝ | 2 => -⟪w 0, w 3⟫_ℝ
        | 3 => -⟪w 1, w 2⟫_ℝ | 4 => -⟪w 1, w 3⟫_ℝ | 5 => -⟪w 2, w 3⟫_ℝ) := by
  obtain ⟨h0, h1, h2, _⟩ := superbase_diag w hsum
  have c10 : ⟪w 1, w 0⟫_ℝ = ⟪w 0, w 1⟫_ℝ := real_inner_comm (w 0) (w 1)
  have c20 : ⟪w 2, w 0⟫_ℝ = ⟪w 0, w 2⟫_ℝ := real_inner_comm (w 0) (w 2)
  have c21 : ⟪w 2, w 1⟫_ℝ = ⟪w 1, w 2⟫_ℝ := real_inner_comm (w 1) (w 2)
  rw [Matrix.det_fin_three]
  have hcs0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
  have hcs1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have hcs2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  simp only [Matrix.of_apply, hcs0, hcs1, hcs2, detReal]
  rw [c10, c20, c21, h0, h1, h2]
  ring

/-- Elementary triangle-contraction lower bound: if `a, b, c ≥ 0` and every pair sums to
at least `m ≥ 0`, then `ab + bc + ca ≥ (3/4) m²`. -/
lemma triangle_pair_sum_ge {a b c m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : 0 ≤ m) (hab : m ≤ a + b) (hbc : m ≤ b + c) (hca : m ≤ c + a) :
    3 / 4 * m ^ 2 ≤ a * b + b * c + c * a := by
  suffices h : ∀ p q r : ℝ, 0 ≤ p → p ≤ q → p ≤ r → m ≤ p + q → m ≤ p + r → m ≤ q + r →
      3 / 4 * m ^ 2 ≤ p * q + q * r + r * p by
    rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;>
      rcases le_total b c with h3 | h3
    · exact h a b c ha h1 h2 hab (by linarith) hbc
    · exact h a b c ha h1 h2 hab (by linarith) hbc
    · have := h c a b hc h2 (by linarith) (by linarith) (by linarith) (by linarith); linarith
    · have := h c a b hc h2 h3 (by linarith) (by linarith) (by linarith); linarith
    · have := h b a c hb h1 h3 (by linarith) (by linarith) (by linarith); linarith
    · have := h c b a hc h3 (by linarith) (by linarith) (by linarith) (by linarith); linarith
    · have := h b c a hb h3 h1 (by linarith) (by linarith) (by linarith); linarith
    · have := h c b a hc h3 h2 (by linarith) (by linarith) (by linarith); linarith
  intro p q r hp hpq hpr hmq hmr hqr
  by_cases hhalf : m / 2 ≤ p
  · nlinarith
  · have hlt : p < m / 2 := lt_of_not_ge hhalf
    have hq : m - p ≤ q := by linarith
    have hr : m - p ≤ r := by linarith
    have hmp : 0 ≤ m - p := by linarith
    have h1 : (m - p) ^ 2 ≤ q * r := by nlinarith
    have h2 : p * (m - p) ≤ p * q := by nlinarith
    have h3 : p * (m - p) ≤ r * p := by nlinarith
    nlinarith [sq_nonneg (p - m / 2)]

/-- Upper bound `x_e < 0.55` for all six superbase parameters when all seven binary cuts
are `≥ 0.322671` and `D(x) ≤ 0.04` (which holds for `5/2 ≤ u ≤ √7`). -/
theorem superbase_edge_lt (x : Fin 6 → ℝ) (hnn : ∀ e, 0 ≤ x e)
    (h1 : (0.322671 : ℝ) ≤ x 0 + x 1 + x 2)
    (h2 : (0.322671 : ℝ) ≤ x 0 + x 3 + x 4)
    (h3 : (0.322671 : ℝ) ≤ x 1 + x 2 + x 3 + x 4)
    (h4 : (0.322671 : ℝ) ≤ x 1 + x 3 + x 5)
    (h5 : (0.322671 : ℝ) ≤ x 0 + x 2 + x 3 + x 5)
    (h6 : (0.322671 : ℝ) ≤ x 0 + x 1 + x 4 + x 5)
    (h7 : (0.322671 : ℝ) ≤ x 2 + x 4 + x 5)
    (hdet : detReal x ≤ 0.04) :
    ∀ e : Fin 6, x e < 0.55 := by
  have hm : (0 : ℝ) ≤ 0.322671 := by norm_num
  have hconst : (0.04 : ℝ) < 0.55 * (3 / 4 * (0.322671 : ℝ) ^ 2) := by norm_num
  have finish : ∀ (v a b c : ℝ), 0 ≤ v → 0 ≤ a → 0 ≤ b → 0 ≤ c →
      0.322671 ≤ a + b → 0.322671 ≤ b + c → 0.322671 ≤ c + a →
      v * (a * b + b * c + c * a) ≤ detReal x → v < 0.55 := by
    intro v a b c hv ha hb hc hab hbc hca hle
    have htri := triangle_pair_sum_ge ha hb hc hm hab hbc hca
    by_contra! hge
    have hmul : 0.55 * (3 / 4 * (0.322671 : ℝ) ^ 2) ≤ v * (a * b + b * c + c * a) := by
      nlinarith
    linarith
  intro e
  have hx0 := hnn 0; have hx1 := hnn 1; have hx2 := hnn 2
  have hx3 := hnn 3; have hx4 := hnn 4; have hx5 := hnn 5
  fin_cases e
  · apply finish (x 0) (x 1 + x 3) (x 2 + x 4) (x 5) hx0 (by linarith) (by linarith) hx5
      (by linarith) (by linarith) (by linarith)
    have hrem : 0 ≤ x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 + x 1 * x 3 * x 5 +
        x 1 * x 4 * x 5 + x 2 * x 3 * x 4 + x 2 * x 3 * x 5 + x 2 * x 4 * x 5 := by positivity
    unfold detReal; linarith
  · apply finish (x 1) (x 0 + x 3) (x 2 + x 5) (x 4) hx1 (by linarith) (by linarith) hx4
      (by linarith) (by linarith) (by linarith)
    have hrem : 0 ≤ x 0 * x 2 * x 3 + x 0 * x 2 * x 5 + x 0 * x 3 * x 4 + x 0 * x 3 * x 5 +
        x 0 * x 4 * x 5 + x 2 * x 3 * x 4 + x 2 * x 3 * x 5 + x 2 * x 4 * x 5 := by positivity
    unfold detReal; linarith
  · apply finish (x 2) (x 0 + x 4) (x 1 + x 5) (x 3) hx2 (by linarith) (by linarith) hx3
      (by linarith) (by linarith) (by linarith)
    have hrem : 0 ≤ x 0 * x 1 * x 4 + x 0 * x 1 * x 5 + x 0 * x 3 * x 4 + x 0 * x 3 * x 5 +
        x 0 * x 4 * x 5 + x 1 * x 3 * x 4 + x 1 * x 3 * x 5 + x 1 * x 4 * x 5 := by positivity
    unfold detReal; linarith
  · apply finish (x 3) (x 0 + x 1) (x 4 + x 5) (x 2) hx3 (by linarith) (by linarith) hx2
      (by linarith) (by linarith) (by linarith)
    have hrem : 0 ≤ x 0 * x 1 * x 2 + x 0 * x 1 * x 4 + x 0 * x 1 * x 5 + x 0 * x 2 * x 5 +
        x 0 * x 4 * x 5 + x 1 * x 2 * x 4 + x 1 * x 4 * x 5 + x 2 * x 4 * x 5 := by positivity
    unfold detReal; linarith
  · apply finish (x 4) (x 0 + x 2) (x 3 + x 5) (x 1) hx4 (by linarith) (by linarith) hx1
      (by linarith) (by linarith) (by linarith)
    have hrem : 0 ≤ x 0 * x 1 * x 2 + x 0 * x 1 * x 5 + x 0 * x 2 * x 3 + x 0 * x 2 * x 5 +
        x 0 * x 3 * x 5 + x 1 * x 2 * x 3 + x 1 * x 3 * x 5 + x 2 * x 3 * x 5 := by positivity
    unfold detReal; linarith
  · apply finish (x 5) (x 1 + x 2) (x 3 + x 4) (x 0) hx5 (by linarith) (by linarith) hx0
      (by linarith) (by linarith) (by linarith)
    have hrem : 0 ≤ x 0 * x 1 * x 2 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3 + x 0 * x 3 * x 4 +
        x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 + x 2 * x 3 * x 4 := by positivity
    unfold detReal; linarith

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i <;> assumption

private def pairOf : Fin 4 → Fin 4 → Fin 4 × Fin 4
  | 0, 1 => (2, 3) | 0, 2 => (1, 3) | 0, 3 => (1, 2)
  | 1, 0 => (2, 3) | 1, 2 => (0, 3) | 1, 3 => (0, 2)
  | 2, 0 => (1, 3) | 2, 1 => (0, 3) | 2, 3 => (0, 1)
  | 3, 0 => (1, 2) | 3, 1 => (0, 2) | 3, 2 => (0, 1)
  | _, _ => (0, 0)

/-- Existence of an obtuse superbase for any 3-frame `b` of a lattice `Λ = range (shift b)`.
Uses finiteness of lattice points inside a closed ball to minimize `∑_{i=0}^3 ‖w_i‖²`. -/
theorem exists_obtuse_superbase (b : Frame) (hi : LinearIndependent ℝ b)
    {r₀ : ℝ} (hm : MinLength (Set.range (shift b)) r₀) :
    ∃ w : Fin 4 → E4,
      w 0 + w 1 + w 2 + w 3 = 0 ∧
      LayerFrame.Same b (fun i : Fin 3 => w (Fin.castSucc i)) ∧
      (∀ i j : Fin 4, i ≠ j → ⟪w i, w j⟫_ℝ ≤ 0) := by
  let wInit : Fin 4 → E4 := fun i => match i with
    | 0 => b 0 | 1 => b 1 | 2 => b 2 | 3 => -(b 0 + b 1 + b 2)
  let R : ℝ := ∑ i : Fin 4, ‖wInit i‖ ^ 2
  let L : Set E4 := Set.range (shift b)
  have hfinL : (L ∩ Metric.closedBall (0 : E4) (Real.sqrt R + 1)).Finite := by
    apply LayerFrame.separated_finite (b := b) hm.1
    intro m hm0
    apply hm.2 (shift b m) (Set.mem_range_self m)
    intro he
    apply hm0
    apply PeriodOrbits.shift_injective b hi
    rw [he]; simp [shift]
  let S : Set (Fin 4 → E4) :=
    {w | w 0 + w 1 + w 2 + w 3 = 0 ∧
         LayerFrame.Same b (fun i : Fin 3 => w (Fin.castSucc i)) ∧
         ∑ i : Fin 4, ‖w i‖ ^ 2 ≤ R}
  have hS_ne : S.Nonempty := by
    refine ⟨wInit, ?_, ?_, le_rfl⟩
    · simp only [wInit]
      have : b 0 + b 1 + b 2 + -(b 0 + b 1 + b 2) = 0 := add_neg_cancel _
      exact this
    · have heq : (fun i : Fin 3 => wInit (Fin.castSucc i)) = b := by
        funext i; fin_cases i <;> rfl
      rw [heq]; exact ⟨rfl, rfl⟩
  have hS_fin : S.Finite := by
    refine (Set.Finite.pi fun _ : Fin 4 => hfinL).subset ?_
    intro w ⟨hsum, hsame, hle⟩ i _
    refine ⟨?_, ?_⟩
    · fin_cases i
      · dsimp; change w 0 ∈ Set.range (shift b); rw [← hsame.2]; exact LayerFrame.mem _ 0
      · dsimp; change w 1 ∈ Set.range (shift b); rw [← hsame.2]; exact LayerFrame.mem _ 1
      · dsimp; change w 2 ∈ Set.range (shift b); rw [← hsame.2]; exact LayerFrame.mem _ 2
      · dsimp; change w 3 ∈ Set.range (shift b)
        have h3 : w 3 = -(w 0 + w 1 + w 2) := eq_neg_of_add_eq_zero_right hsum
        rw [h3, ← hsame.2]
        exact ⟨fun _ => -1, by simp [shift, Fin.sum_univ_three, add_assoc]⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖w i‖ ^ 2 ≤ R :=
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖w j‖) (Finset.mem_univ i)).trans hle
      have hle' : ‖w i‖ ≤ Real.sqrt R := Real.le_sqrt_of_sq_le hsq
      linarith
  have hS_fin_ne : hS_fin.toFinset.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
  obtain ⟨w, hwSf, hwMin⟩ := Finset.exists_min_image hS_fin.toFinset (fun w => ∑ i : Fin 4, ‖w i‖ ^ 2) hS_fin_ne
  have hwS : w ∈ S := hS_fin.mem_toFinset.mp hwSf
  obtain ⟨hsum, hsame, hR⟩ := hwS
  refine ⟨w, hsum, hsame, ?_⟩
  -- Helper: Selling flip on `(a, b, c, d)` preserves `detReal` and reduces `∑ ‖·‖²` by `2⟨a, b⟩`.
  have hflip_det : ∀ (a b c d : E4), a + b + c + d = 0 →
      detReal (fun e => match e with
        | 0 => -⟪-a, b⟫_ℝ | 1 => -⟪-a, c + a⟫_ℝ | 2 => -⟪-a, d + a⟫_ℝ
        | 3 => -⟪b, c + a⟫_ℝ | 4 => -⟪b, d + a⟫_ℝ | 5 => -⟪c + a, d + a⟫_ℝ) =
      detReal (fun e => match e with
        | 0 => -⟪a, b⟫_ℝ | 1 => -⟪a, c⟫_ℝ | 2 => -⟪a, d⟫_ℝ
        | 3 => -⟪b, c⟫_ℝ | 4 => -⟪b, d⟫_ℝ | 5 => -⟪c, d⟫_ℝ) := by
    intro a b c d hs
    have haa : ⟪a, a⟫_ℝ = -(⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ + ⟪a, d⟫_ℝ) := by
      have := congrArg (fun u => ⟪a, u⟫_ℝ) hs
      simp only [inner_add_right, inner_zero_right] at this; linarith
    have hca : ⟪c, a⟫_ℝ = ⟪a, c⟫_ℝ := real_inner_comm a c
    have hda : ⟪d, a⟫_ℝ = ⟪a, d⟫_ℝ := real_inner_comm a d
    have hba : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm a b
    simp only [detReal, inner_neg_left, inner_add_left, inner_add_right, haa, hca, hba]
    ring
  have hflip_sq : ∀ (a b c d : E4), a + b + c + d = 0 →
      ‖-a‖ ^ 2 + ‖b‖ ^ 2 + ‖c + a‖ ^ 2 + ‖d + a‖ ^ 2 =
        (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) - 2 * ⟪a, b⟫_ℝ := by
    intro a b c d hs
    have haa : ⟪a, a⟫_ℝ = -(⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ + ⟪a, d⟫_ℝ) := by
      have := congrArg (fun u => ⟪a, u⟫_ℝ) hs
      simp only [inner_add_right, inner_zero_right] at this; linarith
    rw [norm_neg, norm_add_sq_real, norm_add_sq_real, ← real_inner_self_eq_norm_sq a,
      real_inner_comm a c, real_inner_comm a d]
    linarith
  -- Permuting the 4 vectors of `w` preserves `detReal` and `∑ ‖·‖²`!
  intro i j hij
  by_contra! hpos
  have c10 : ⟪w 1, w 0⟫_ℝ = ⟪w 0, w 1⟫_ℝ := real_inner_comm (w 0) (w 1)
  have c20 : ⟪w 2, w 0⟫_ℝ = ⟪w 0, w 2⟫_ℝ := real_inner_comm (w 0) (w 2)
  have c30 : ⟪w 3, w 0⟫_ℝ = ⟪w 0, w 3⟫_ℝ := real_inner_comm (w 0) (w 3)
  have c21 : ⟪w 2, w 1⟫_ℝ = ⟪w 1, w 2⟫_ℝ := real_inner_comm (w 1) (w 2)
  have c31 : ⟪w 3, w 1⟫_ℝ = ⟪w 1, w 3⟫_ℝ := real_inner_comm (w 1) (w 3)
  have c32 : ⟪w 3, w 2⟫_ℝ = ⟪w 2, w 3⟫_ℝ := real_inner_comm (w 2) (w 3)
  have hperm_ex : ∃ (k l : Fin 4),
      (∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l) ∧
      w i + w j + w k + w l = 0 ∧
      ∑ m : Fin 4, ‖w m‖ ^ 2 = ‖w i‖ ^ 2 + ‖w j‖ ^ 2 + ‖w k‖ ^ 2 + ‖w l‖ ^ 2 ∧
      detReal (fun e => match e with
        | 0 => -⟪w i, w j⟫_ℝ | 1 => -⟪w i, w k⟫_ℝ | 2 => -⟪w i, w l⟫_ℝ
        | 3 => -⟪w j, w k⟫_ℝ | 4 => -⟪w j, w l⟫_ℝ | 5 => -⟪w k, w l⟫_ℝ) =
      detReal (fun e => match e with
        | 0 => -⟪w 0, w 1⟫_ℝ | 1 => -⟪w 0, w 2⟫_ℝ | 2 => -⟪w 0, w 3⟫_ℝ
        | 3 => -⟪w 1, w 2⟫_ℝ | 4 => -⟪w 1, w 3⟫_ℝ | 5 => -⟪w 2, w 3⟫_ℝ) := by
    clear hpos
    refine ⟨(pairOf i j).1, (pairOf i j).2, ?_, ?_, ?_, ?_⟩
    · intro m; revert i j hij m
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        intro hij m <;> first | exact absurd rfl hij | (fin_cases m <;> decide)
    · revert i j hij
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        intro hij <;> first | exact absurd rfl hij | (simp only [pairOf]; exact (by abel : _ = w 0 + w 1 + w 2 + w 3).trans hsum)
    · revert i j hij
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        intro hij <;> first | exact absurd rfl hij | (apply sub_eq_zero.mp; simp only [pairOf, Fin.sum_univ_four]; ring)
    · revert i j hij
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        intro hij <;> first | exact absurd rfl hij | (apply sub_eq_zero.mp; simp only [pairOf, detReal, c10, c20, c30, c21, c31, c32]; ring)
  obtain ⟨k, l, hcover, hsum_ijkl, hsq_ijkl, hdet_perm⟩ := hperm_ex
  let w' : Fin 4 → E4 := fun m => match m with
    | 0 => -w i | 1 => w j | 2 => w k + w i | 3 => w l + w i
  have hsum' : w' 0 + w' 1 + w' 2 + w' 3 = 0 := by
    simp only [w']
    calc -w i + w j + (w k + w i) + (w l + w i) = w i + w j + w k + w l := by abel
      _ = 0 := hsum_ijkl
  have hw_mem : ∀ m : Fin 4, w m ∈ Set.range (shift (fun t : Fin 3 => w (Fin.castSucc t))) := by
    intro m; fin_cases m
    · exact LayerFrame.mem _ 0
    · exact LayerFrame.mem _ 1
    · exact LayerFrame.mem _ 2
    · have h3 : w 3 = -(w 0 + w 1 + w 2) := eq_neg_of_add_eq_zero_right hsum
      change w 3 ∈ _; rw [h3]; exact ⟨fun _ => -1, by simp [shift, Fin.sum_univ_three, add_assoc]⟩
  have hw'_mem : ∀ m : Fin 4, w' m ∈ Set.range (shift (fun t : Fin 3 => w' (Fin.castSucc t))) := by
    intro m; fin_cases m
    · exact LayerFrame.mem _ 0
    · exact LayerFrame.mem _ 1
    · exact LayerFrame.mem _ 2
    · have h3 : w' 3 = -(w' 0 + w' 1 + w' 2) := eq_neg_of_add_eq_zero_right hsum'
      change w' 3 ∈ _; rw [h3]; exact ⟨fun _ => -1, by simp [shift, Fin.sum_univ_three, add_assoc]⟩
  have hsub_gen : ∀ m : Fin 4, w' m ∈ Set.range (shift (fun t : Fin 3 => w (Fin.castSucc t))) := by
    intro m; fin_cases m
    · obtain ⟨n, hn⟩ := hw_mem i
      refine ⟨-n, ?_⟩
      change shift (fun t : Fin 3 => w (Fin.castSucc t)) (-n) = -w i
      simp only [shift, Pi.neg_apply, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]
      exact congrArg Neg.neg hn
    · exact hw_mem j
    · obtain ⟨n1, hn1⟩ := hw_mem k; obtain ⟨n2, hn2⟩ := hw_mem i
      exact ⟨n1 + n2, by rw [PeriodOrbits.shift_add, hn1, hn2]⟩
    · obtain ⟨n1, hn1⟩ := hw_mem l; obtain ⟨n2, hn2⟩ := hw_mem i
      exact ⟨n1 + n2, by rw [PeriodOrbits.shift_add, hn1, hn2]⟩
  have hrev_gen : ∀ m : Fin 4, w m ∈ Set.range (shift (fun t : Fin 3 => w' (Fin.castSucc t))) := by
    intro m
    rcases hcover m with rfl | rfl | rfl | rfl
    · obtain ⟨n, hn⟩ := hw'_mem 0
      refine ⟨-n, ?_⟩
      simp only [shift, Pi.neg_apply, Int.cast_neg, neg_smul, Finset.sum_neg_distrib]
      have : -w' 0 = w m := by simp [w']
      rw [← this]; exact congrArg Neg.neg hn
    · exact hw'_mem 1
    · obtain ⟨n1, hn1⟩ := hw'_mem 2; obtain ⟨n2, hn2⟩ := hw'_mem 0
      refine ⟨n1 + n2, ?_⟩
      rw [PeriodOrbits.shift_add, hn1, hn2]; simp [w']
    · obtain ⟨n1, hn1⟩ := hw'_mem 3; obtain ⟨n2, hn2⟩ := hw'_mem 0
      refine ⟨n1 + n2, ?_⟩
      rw [PeriodOrbits.shift_add, hn1, hn2]; simp [w']
  have hrange_eq : Set.range (shift (fun t : Fin 3 => w' (Fin.castSucc t))) = Set.range (shift b) := by
    rw [← hsame.2]
    apply Set.Subset.antisymm
    · rintro _ ⟨m, rfl⟩
      rw [shift, Fin.sum_univ_three]
      obtain ⟨n0, hn0⟩ := hsub_gen 0; obtain ⟨n1, hn1⟩ := hsub_gen 1; obtain ⟨n2, hn2⟩ := hsub_gen 2
      refine ⟨fun t => m 0 * n0 t + m 1 * n1 t + m 2 * n2 t, ?_⟩
      simp only [shift] at hn0 hn1 hn2 ⊢
      simp only [Int.cast_add, Int.cast_mul, add_smul, mul_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, hn0, hn1, hn2]
      rfl
    · rintro _ ⟨m, rfl⟩
      rw [shift, Fin.sum_univ_three]
      obtain ⟨n0, hn0⟩ := hrev_gen 0; obtain ⟨n1, hn1⟩ := hrev_gen 1; obtain ⟨n2, hn2⟩ := hrev_gen 2
      refine ⟨fun t => m 0 * n0 t + m 1 * n1 t + m 2 * n2 t, ?_⟩
      simp only [shift] at hn0 hn1 hn2 ⊢
      simp only [Int.cast_add, Int.cast_mul, add_smul, mul_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, hn0, hn1, hn2]
      rfl
  have hcovol' : covol (fun t : Fin 3 => w' (Fin.castSucc t)) = covol b := by
    rw [← hsame.1, covol, covol]
    congr 1
    rw [gram_det_eq_detReal w' hsum', gram_det_eq_detReal w hsum]
    simpa only [w'] using (hflip_det (w i) (w j) (w k) (w l) hsum_ijkl).trans hdet_perm
  have hdec : ∑ m : Fin 4, ‖w' m‖ ^ 2 = (∑ m : Fin 4, ‖w m‖ ^ 2) - 2 * ⟪w i, w j⟫_ℝ := by
    rw [Fin.sum_univ_four, hsq_ijkl]
    simpa only [w'] using hflip_sq (w i) (w j) (w k) (w l) hsum_ijkl
  have hw'S : w' ∈ S := ⟨hsum', ⟨hcovol', hrange_eq⟩, by linarith⟩
  have hle_min := hwMin w' (hS_fin.mem_toFinset.mpr hw'S)
  linarith

end ThreePeriodsSeven
