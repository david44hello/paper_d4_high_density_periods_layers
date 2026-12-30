-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData

/-!
# Finite averages over labeled sites
Version 1.00. The first marginal is the empirical distribution on the motif.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {X : Config} {P : Presentation X}

theorem expectation_mono {f g : Sample P → ℝ} (h : ∀ p, f p ≤ g p) :
    expectation P f ≤ expectation P g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => h p) (by positivity)

theorem expectation_add (P : Presentation X) (f g : Sample P → ℝ) :
    expectation P (fun p => f p + g p) = expectation P f + expectation P g := by
  rw [expectation, Finset.sum_add_distrib, mul_add]
  rfl

theorem expectation_sub (P : Presentation X) (f g : Sample P → ℝ) :
    expectation P (fun p => f p - g p) = expectation P f - expectation P g := by
  rw [expectation, Finset.sum_sub_distrib, mul_sub]
  rfl

theorem expectation_mul (P : Presentation X) (c : ℝ) (f : Sample P → ℝ) :
    expectation P (fun p => c * f p) = c * expectation P f := by
  rw [expectation, ← Finset.mul_sum, mul_left_comm]
  rfl

theorem expectation_sum {ι : Type} (P : Presentation X) (s : Finset ι)
    (f : ι → Sample P → ℝ) :
    expectation P (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, expectation P (f i) := by
  unfold expectation
  rw [Finset.sum_comm, Finset.mul_sum]

theorem expectation_abs_le {f g : Sample P → ℝ} (h : ∀ p, |f p| ≤ g p) :
    |expectation P f| ≤ expectation P g := by
  unfold expectation
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (Fintype.card (Sample P) : ℝ)⁻¹ by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => h p)) (by positivity)

theorem expectation_perm (P : Presentation X) (f : Sample P → ℝ)
    (e : Equiv.Perm (Sample P)) : expectation P (fun p => f (e p)) = expectation P f := by
  unfold expectation
  rw [Equiv.sum_comp e f]

theorem expectation_site (P : Presentation X) (w : X.Site → ℝ) :
    expectation P (fun p => w (P.label (p.1,0))) = P.siteMean w := by
  have ha : (Fintype.card latticeAut : ℝ) ≠ 0 := by positivity
  unfold expectation Presentation.siteMean Sample
  rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_inv_rev, mul_assoc, mul_left_comm (P.size : ℝ)⁻¹, ← mul_assoc,
    inv_mul_cancel₀ ha, one_mul]

theorem expectation_nonneg {f : Sample P → ℝ} (h : ∀ p, 0 ≤ f p) :
    0 ≤ expectation P f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => h p)

theorem expectation_diff {f g z : Sample P → ℝ} (h : ∀ p, |f p - g p| ≤ z p) :
    |expectation P f - expectation P g| ≤ expectation P z := by
  rw [← expectation_sub]
  exact expectation_abs_le h

end FourierGaps
