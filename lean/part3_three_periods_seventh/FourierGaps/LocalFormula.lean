-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineKernel
public import FourierGaps.LocalProduct

@[expose] public section
noncomputable section
namespace FourierGaps
namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate ContDiff

set_option autoImplicit false

private theorem local_poly_zero_iff {I : Type} (p : I → ℝ) (S : Finset I)
    (z : ℂ) :
    poly p S z = 0 ↔ ∃ i ∈ S, z = (p i : ℂ) := by
  classical
  simp only [poly, Finset.prod_eq_zero_iff, sub_eq_zero]

private theorem local_poly_deriv {I : Type} (p : I → ℝ) (S : Finset I)
    (z : ℂ) :
    DifferentiableAt ℂ (poly p S) z ∧
      (poly p S z ≠ 0 →
        HasDerivAt (poly p S)
          ((∑ i ∈ S, (z - (p i : ℂ))⁻¹) * poly p S z) z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have he : poly p ∅ = fun _ : ℂ => (1 : ℂ) := by
        funext w
        simp [poly]
      rw [he, Finset.sum_empty, zero_mul]
      have hc : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 z :=
        hasDerivAt_const z (1 : ℂ)
      exact ⟨hc.differentiableAt, fun _ => hc⟩
  | @insert i S hi ih =>
      have he : poly p (insert i S) =
          fun w : ℂ => (w - (p i : ℂ)) * poly p S w := by
        funext w
        simp only [poly, Finset.prod_insert hi]
      have hl : HasDerivAt (fun w : ℂ => w - (p i : ℂ)) 1 z :=
        (hasDerivAt_id z).sub_const (p i : ℂ)
      rw [he, Finset.sum_insert hi]
      refine ⟨hl.differentiableAt.mul ih.1, ?_⟩
      intro hn
      have ha : z - (p i : ℂ) ≠ 0 := by
        intro h
        apply hn
        simp only [h, zero_mul]
      have hb : poly p S z ≠ 0 := by
        intro h
        apply hn
        simp only [h, mul_zero]
      have hcalc (t : ℂ) :
          ((z - (p i : ℂ))⁻¹ + t) * ((z - (p i : ℂ)) * poly p S z) =
            1 * poly p S z + (z - (p i : ℂ)) * (t * poly p S z) := by
        rw [add_mul, ← mul_assoc, inv_mul_cancel₀ ha, mul_left_comm t]
      rw [hcalc]
      exact hl.mul (ih.2 hb)

private theorem local_poly_double {I : Type} (p : I → ℝ) (S : Finset I)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (heq : p i = p j) :
    HasDerivAt (poly p S) 0 (p i : ℂ) := by
  classical
  have hj' : j ∈ S.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, hj⟩
  have hz : poly p (S.erase i) (p i : ℂ) = 0 := by
    apply (local_poly_zero_iff p (S.erase i) (p i : ℂ)).2
    exact ⟨j, hj', congrArg Complex.ofReal heq⟩
  have he : poly p S =
      fun w : ℂ => (w - (p i : ℂ)) * poly p (S.erase i) w := by
    funext w
    exact (Finset.mul_prod_erase S (fun k => w - (p k : ℂ)) hi).symm
  have hl : HasDerivAt (fun w : ℂ => w - (p i : ℂ)) 1 (p i : ℂ) :=
    (hasDerivAt_id (p i : ℂ)).sub_const (p i : ℂ)
  have hq := (local_poly_deriv p (S.erase i) (p i : ℂ)).1.hasDerivAt
  have hprod := hl.mul hq
  simp only [hz, sub_self, mul_zero, zero_mul, add_zero] at hprod
  rw [he]
  exact hprod

private theorem localF_hasDerivAt {I : Type} {p : I → ℝ} {S : Finset I}
    (x : ℝ) {G : ℂ → ℂ} {z a b : ℂ}
    (hg : HasDerivAt G a z) (hp : HasDerivAt (poly p S) b z) :
    HasDerivAt (localF p S x G)
      ((Complex.exp (G z) * a * poly p S z + Complex.exp (G z) * b) /
        poly p S x) z := by
  exact (hg.cexp.mul hp).div_const (poly p S x)

theorem local_formula {I : Type} {p : I → ℝ} {D : ℂ → ℂ} {x R : ℝ} (S : Finset I)
    (hx : ∀ i, p i ≠ x) (hs : ∀ i, (p i:ℂ) ∈ Metric.ball (x : ℂ) R → i ∈ S)
    {G : ℂ → ℂ} (hg : G x = 0)
    (hd : ∀ z ∈ Metric.ball (x : ℂ) R, HasDerivAt G
      (D z - ∑ i ∈ S, (z - (p i:ℂ))⁻¹) z)
    (hm : ∀ z ∈ Metric.ball (x : ℂ) R, conj (G (conj z)) = G z) :
    LocalSolution p D x R (localF p S x G) := by
  classical
  have hbase : poly p S (x : ℂ) ≠ 0 := by
    intro h
    obtain ⟨i, _, hi⟩ := (local_poly_zero_iff p S (x : ℂ)).1 h
    exact hx i (Complex.ofReal_injective hi.symm)
  have hzero (z : ℂ) : localF p S x G z = 0 ↔ poly p S z = 0 := by
    simp only [localF, div_eq_zero_iff, mul_eq_zero, Complex.exp_ne_zero,
      hbase, false_or, or_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hp := (local_poly_deriv p S z).1.hasDerivAt
    exact (localF_hasDerivAt x (hd z hz) hp).differentiableAt.differentiableWithinAt
  · rw [localF, hg, Complex.exp_zero, one_mul, div_self hbase]
  · intro z hz
    rw [localF, localF, map_div₀, map_mul, ← Complex.exp_conj, hm z hz]
    simp [poly, map_prod]
  · intro z hz
    rw [hzero z, local_poly_zero_iff p S z]
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, hs i hz, rfl⟩
  · intro i j hne heq hz
    have hi : i ∈ S := hs i hz
    have hj : j ∈ S := by
      apply hs j
      rw [← heq]
      exact hz
    have hp : poly p S (p i : ℂ) = 0 :=
      (local_poly_zero_iff p S (p i : ℂ)).2 ⟨i, hi, rfl⟩
    have hq := local_poly_double p S hi hj hne heq
    have hf := localF_hasDerivAt x (hd (p i : ℂ) hz) hq
    rw [hf.deriv]
    simp only [hp, mul_zero, add_zero, zero_div]
  · intro z hz hn
    have hp : poly p S z ≠ 0 := mt (hzero z).2 hn
    have hq := (local_poly_deriv p S z).2 hp
    have hcalc (t : ℂ) :
        D z * localF p S x G z =
          (Complex.exp (G z) * (D z - t) * poly p S z +
            Complex.exp (G z) * (t * poly p S z)) / poly p S x := by
      rw [localF, ← mul_div_assoc]
      ring
    rw [hcalc (∑ i ∈ S, (z - (p i : ℂ))⁻¹)]
    exact localF_hasDerivAt x (hd z hz) hq

end Line
end FourierGaps
