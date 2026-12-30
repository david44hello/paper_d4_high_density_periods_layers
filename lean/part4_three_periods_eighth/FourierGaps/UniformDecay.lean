-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.AveragingBalls

/-!
# Uniform bounds with polynomial losses
Version 1.00. Absorb any fixed power of the reference radius into the signed kernel's
Schwartz bounds, including on segments staying outside half that radius.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality

def decayWeight (v : E4) := ((1 + ‖v‖) ^ 8)⁻¹

theorem decay_pos (v : E4) : 0 < decayWeight v := by
  unfold decayWeight
  positivity

theorem summable_decay : Summable fun v : checkerGroup => decayWeight v.val := by
  let emb : D4 → (Fin 4 → ℤ) := fun v => v.2.choose
  have hinj : Function.Injective emb := fun a b h => Subtype.ext (by
    ext i
    rw [a.2.choose_spec.1 i, b.2.choose_spec.1 i]
    exact congrArg (fun z : Fin 4 → ℤ => (z i : ℝ)) h)
  refine Summable.of_nonneg_of_le (fun v => (decay_pos _).le) (fun v => ?_)
    (summable_int4_prod_rpow.comp_injective hinj)
  have he : intVec (emb v) = v.val := by
    ext i
    exact (v.property.choose_spec.1 i).symm
  have h := one_add_norm_shift_rpow_le (emb v) 0
  rw [add_zero, he, norm_zero, add_zero, one_pow, one_mul,
    show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast] at h
  exact h

theorem uniform_derivatives (k j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (v y : E4), ‖v‖ ≤ 2 * ‖y‖ →
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fStar T) y‖ * (1 + ‖v‖) ^ k ≤ C * decayWeight v := by
  have hunif : ∀ m : ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (ht : 1 ≤ T),
      SchwartzMap.seminorm ℝ m.1 m.2 (fStarSchwartzReal T (zero_lt_one.trans_le ht)) ≤ C :=
    fun m => fStarSchwartzReal_seminorm_uniform m.1 m.2
  choose c hc h using hunif
  let B : ℝ := ∑ m ∈ Finset.Iic (k + 8, j), c m
  have hB : 0 ≤ B := Finset.sum_nonneg fun m _ => hc m
  refine ⟨2 ^ (k + 8) * (2 ^ (k + 8) * B) + 1, by positivity, ?_⟩
  intro T ht v y hv i hi
  have ht1 : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 200).trans (T0_ge_200.trans ht)
  let f := fStarSchwartzReal T (zero_lt_one.trans_le ht1)
  have he : fStar T = (f : E4 → ℝ) := (funext (fStarSchwartzReal_apply T _)).symm
  have hs : ((Finset.Iic (k + 8, j)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f ≤ B := by
    refine Seminorm.finset_sup_apply_le hB fun m hm => ?_
    exact (h m T ht1).trans (Finset.single_le_sum (fun q _ => hc q) hm)
  have hb := (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + 8, j))
    (k := k + 8) (n := i) le_rfl hi f y).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [he, decayWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add,
      mul_comm]
  have hp : 1 + ‖v‖ ≤ 2 * (1 + ‖y‖) := by linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp (k + 8))
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_add_of_nonneg_right zero_le_one)

/-- The pressure lives in a fixed compact interval once the threshold is passed. -/
theorem pressure_bounds {T : ℝ} (ht : T₀ ≤ T) : 3 ≤ pStar T ∧ pStar T ≤ M_aux + 1 := by
  refine ⟨pStar_ge_three _ ht, ?_⟩
  have hu := (abs_le.mp (pStar_tail_abs_le ht)).2
  have h : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    ((by norm_num : (1 : ℝ) ≤ 200).trans (T0_ge_200.trans ht))
  unfold pStar
  linarith [M_aux_ge_20]

end FourierGaps
