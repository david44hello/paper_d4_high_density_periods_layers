-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import FourierGaps.FiniteQuadratic

@[expose] public section
noncomputable section
namespace FourierGaps

open scoped InnerProductSpace Classical

set_option autoImplicit false

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup E]

private theorem abs_inner_sub_le_squares (a b c d : H) :
    |⟪a - b, c - d⟫_ℝ| ≤
      (‖a‖ ^ 2 + ‖c‖ ^ 2) + (‖b‖ ^ 2 + ‖d‖ ^ 2) := by
  calc
    _ ≤ ‖a - b‖ * ‖c - d‖ := abs_real_inner_le_norm (a - b) (c - d)
    _ ≤ (‖a‖ + ‖b‖) * (‖c‖ + ‖d‖) :=
      mul_le_mul (norm_sub_le a b) (norm_sub_le c d)
        (norm_nonneg (c - d)) (add_nonneg (norm_nonneg a) (norm_nonneg b))
    _ ≤ _ := by
      nlinarith only [sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
        sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖)]

private theorem summable_form_entry {B : E → Coeff4} (hB : Summable4 B)
    (V : Field4 E H) (hV : V.support.Finite) (i j : Fin 4) :
    Summable (fun p : E × E =>
      B p.2 i j * ⟪displacement V p.1 p.2 i, displacement V p.1 p.2 j⟫_ℝ) := by
  -- The two coordinate squares give a finitely supported bound at each endpoint.
  let w : E → ℝ := fun x => ‖V x i‖ ^ 2 + ‖V x j‖ ^ 2
  have hw : Summable w := by
    apply summable_of_hasFiniteSupport
    change (Function.support w).Finite
    apply hV.subset
    intro x hx
    change w x ≠ 0 at hx
    change V x ≠ 0
    intro hv
    exact hx (by simp [w, hv])
  have hw0 : 0 ≤ w :=
    fun x => add_nonneg (sq_nonneg ‖V x i‖) (sq_nonneg ‖V x j‖)
  have hbase : Summable (fun p : E × E => w p.1 * |B p.2 i j|) :=
    hw.mul_of_nonneg (hB i j).abs hw0 (fun v => abs_nonneg (B v i j))
  have hshift : Summable (fun p : E × E => w (p.1 + p.2) * |B p.2 i j|) := by
    refine hbase.comp_injective (i := fun p : E × E => (p.1 + p.2, p.2)) ?_
    intro p q hpq
    have h₁ : p.1 + p.2 = q.1 + q.2 := congrArg Prod.fst hpq
    have h₂ := congrArg Prod.snd hpq
    change p.2 = q.2 at h₂
    rw [h₂] at h₁
    exact Prod.ext (add_right_cancel h₁) h₂
  refine Summable.of_norm_bounded (hshift.add hbase) ?_
  rintro ⟨x, v⟩
  change ‖B v i j * ⟪V (x + v) i - V x i, V (x + v) j - V x j⟫_ℝ‖ ≤
    w (x + v) * |B v i j| + w x * |B v i j|
  rw [Real.norm_eq_abs, abs_mul, mul_comm |B v i j|, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (abs_inner_sub_le_squares (V (x + v) i) (V x i) (V (x + v) j) (V x j))
    (abs_nonneg (B v i j))

theorem Summable4.form {B : E → Coeff4} (hB : Summable4 B)
    (V : Field4 E H) (hV : V.support.Finite) :
    Summable (fun p : E × E => quad4 (B p.2) (displacement V p.1 p.2)) := by
  let summand (i j : Fin 4) (p : E × E) : ℝ :=
    B p.2 i j * ⟪displacement V p.1 p.2 i, displacement V p.1 p.2 j⟫_ℝ
  change Summable (fun p : E × E => ∑ i, ∑ j, summand i j p)
  refine summable_sum (s := Finset.univ)
    (f := fun i p => ∑ j, summand i j p) ?_
  intro i _
  refine summable_sum (s := Finset.univ) (f := summand i) ?_
  intro j _
  exact summable_form_entry hB V hV i j

theorem Summable4.rows {B : E → Coeff4} (hB : Summable4 B)
    (V : Field4 E H) (hV : V.support.Finite) : Summable (rowForm B V) := by
  exact (hB.form V hV).prod

theorem Summable4.at_site {B : E → Coeff4} (hB : Summable4 B)
    (V : Field4 E H) (hV : V.support.Finite) (x : E) :
    Summable (fun v => quad4 (B v) (displacement V x v)) := by
  exact (hB.form V hV).prod_factor x

end FourierGaps
