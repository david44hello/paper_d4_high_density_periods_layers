-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Profile

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped InnerProductSpace Matrix Classical

set_option autoImplicit false

private theorem coefficient_le_of_sq_mul {a b r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r)
    (h : a * r ^ 2 ≤ b * r) : a ≤ b := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hrr : r ≤ r ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right hp.le hr
  by_contra! hba
  exact (mul_lt_mul_of_pos_right hba hp).not_ge
    ((mul_le_mul_of_nonneg_left hrr ha).trans h)

private theorem radial_coefficient_bounds {T : ℝ} (ht : T₀ ≤ T) (v : checkerGroup) :
    |slopeCoeff T v| ≤ ‖fderiv ℝ (fStar T) v.val‖ ∧
    |longCoeff T v| ≤ ‖iteratedFDeriv ℝ 2 (fStar T) v.val‖ + |slopeCoeff T v| := by
  by_cases hv : v = 0
  · simp only [slopeCoeff, longCoeff, ite_eq_left hv, abs_zero, add_zero]
    exact ⟨norm_nonneg _, norm_nonneg _⟩
  have hr0 : 0 < ‖v.val‖ :=
    norm_pos_iff.mpr (fun h => hv (Subtype.ext h))
  obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property
  have hmp : (0 : ℝ) < (m : ℝ) := by
    linarith only [hm, pow_pos hr0 2]
  have hm1 : 1 ≤ m :=
    Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hmp.ne')
  have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hr2 : 1 ≤ ‖v.val‖ ^ 2 := by
    linarith only [hm, hm1']
  have hr : 1 ≤ ‖v.val‖ := by
    apply (sq_le_sq₀ zero_le_one hr0.le).mp
    rwa [one_pow]
  obtain ⟨h₁, h₂⟩ := radial_coefficients ht v v.val (fun h => (hv h).elim)
  rw [real_inner_self_eq_norm_sq] at h₁ h₂
  constructor
  · refine coefficient_le_of_sq_mul (abs_nonneg (slopeCoeff T v)) hr ?_
    have hop := ContinuousLinearMap.le_opNorm (fderiv ℝ (fStar T) v.val) v.val
    rw [h₁, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg ‖v.val‖)] at hop
    refine le_trans ?_ hop
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (abs_nonneg (slopeCoeff T v)) (by norm_num))
      (sq_nonneg ‖v.val‖)
  · refine coefficient_le_of_sq_mul (abs_nonneg (longCoeff T v)) hr2 ?_
    have hop : |iteratedFDeriv ℝ 2 (fStar T) v.val ![v.val, v.val]| ≤
        ‖iteratedFDeriv ℝ 2 (fStar T) v.val‖ * ‖v.val‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ← sq]
    have he : longCoeff T v * (‖v.val‖ ^ 2) ^ 2 =
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) v.val ![v.val, v.val] -
          slopeCoeff T v * ‖v.val‖ ^ 2 := by
      rw [h₂, add_sub_cancel_left]
    calc
      |longCoeff T v| * (‖v.val‖ ^ 2) ^ 2 =
          |longCoeff T v * (‖v.val‖ ^ 2) ^ 2| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (‖v.val‖ ^ 2))]
      _ ≤ (‖iteratedFDeriv ℝ 2 (fStar T) v.val‖ + |slopeCoeff T v|) *
          ‖v.val‖ ^ 2 := by
            rw [he, add_mul]
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              refine le_trans ?_ hop
              exact mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
            · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v.val‖)]

theorem coefficient_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ v : checkerGroup,
      (|slopeCoeff T v| + |longCoeff T v|) * (1 + ‖v.val‖) ^ k ≤ C * decayWeight v.val := by
  obtain ⟨C, hC, h⟩ := uniform_derivatives k 2
  refine ⟨3 * C, by positivity, ?_⟩
  intro T ht v
  have hv : ‖v.val‖ ≤ 2 * ‖v.val‖ := by linarith [norm_nonneg v.val]
  have h₁ := h T ht v.val v.val hv 1 (by norm_num)
  have h₂ := h T ht v.val v.val hv 2 le_rfl
  rw [norm_iteratedFDeriv_one] at h₁
  obtain ⟨hs, hl⟩ := radial_coefficient_bounds ht v
  have hsum : |slopeCoeff T v| + |longCoeff T v| ≤
      ‖fderiv ℝ (fStar T) v.val‖ +
        (‖iteratedFDeriv ℝ 2 (fStar T) v.val‖ + ‖fderiv ℝ (fStar T) v.val‖) :=
    add_le_add hs (hl.trans (add_le_add le_rfl hs))
  have hp : 0 ≤ (1 + ‖v.val‖) ^ k := by positivity
  refine (mul_le_mul_of_nonneg_right hsum hp).trans ?_
  rw [add_mul, add_mul]
  exact (add_le_add h₁ (add_le_add h₂ h₁)).trans_eq (by ring)

private theorem coefficient_moment {T : ℝ} (ht : T₀ ≤ T) (k : ℕ)
    (c : checkerGroup → ℝ)
    (hc : ∀ v : checkerGroup, |c v| ≤ |slopeCoeff T v| + |longCoeff T v|) :
    Summable (fun v : checkerGroup => c v * (1 + ‖v.val‖) ^ k) := by
  obtain ⟨C, _, h⟩ := coefficient_decay k
  apply Summable.of_norm_bounded (summable_decay.mul_left C)
  intro v
  have hp : 0 ≤ (1 + ‖v.val‖) ^ k := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_right (hc v) hp).trans (h T ht v)

theorem slope_moment {T : ℝ} (ht : T₀ ≤ T) (k : ℕ) :
    Summable (fun v : checkerGroup => slopeCoeff T v * (1 + ‖v.val‖) ^ k) := by
  refine coefficient_moment ht k (slopeCoeff T) ?_
  intro v
  exact le_add_of_nonneg_right (abs_nonneg (longCoeff T v))

theorem long_moment {T : ℝ} (ht : T₀ ≤ T) (k : ℕ) :
    Summable (fun v : checkerGroup => longCoeff T v * (1 + ‖v.val‖) ^ k) := by
  refine coefficient_moment ht k (longCoeff T) ?_
  intro v
  exact le_add_of_nonneg_left (abs_nonneg (slopeCoeff T v))

end FourierGaps
