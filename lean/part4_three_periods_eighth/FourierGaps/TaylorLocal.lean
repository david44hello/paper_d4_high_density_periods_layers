-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.Taylor3
public import FourierGaps.Profile
public import FourierGaps.UniformDecay

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

theorem taylor_local (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ (v : L) (u : E4), ‖u‖ ≤ 1/10 → (v = 0 → u = 0) →
      |fStar T (v.val + u) - fStar T v.val -
        (slopeCoeff T v * (‖v.val + u‖ ^ 2 - ‖v.val‖ ^ 2) +
          longCoeff T v * ⟪v.val,u⟫_ℝ ^ 2)| * (1 + ‖v.val‖) ^ k ≤
        C * decayWeight v.val * ‖u‖ ^ 3 := by
  obtain ⟨C, hC, hder⟩ := uniform_derivatives k 3
  obtain ⟨_, _, hdiff⟩ := fStar_C3_decay
  refine ⟨C, hC, ?_⟩
  intro T ht v u hu hu0
  have hhalf : ‖u‖ ≤ ‖v.val‖ / 2 := by
    by_cases hv : v = 0
    · rw [hu0 hv, norm_zero]
      exact div_nonneg (norm_nonneg v.val) (by norm_num)
    have hr0 : 0 < ‖v.val‖ :=
      norm_pos_iff.mpr (fun h => hv (Subtype.ext h))
    obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property
    have hmp : (0 : ℝ) < (m : ℝ) := by
      linarith only [hm, pow_pos hr0 2]
    have hm1 : 1 ≤ m :=
      Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hmp.ne')
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hr : 1 ≤ ‖v.val‖ := by
      apply (sq_le_sq₀ zero_le_one hr0.le).mp
      rw [one_pow]
      linarith only [hm, hm1']
    linarith only [hu, hr]
  have hseg (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
      ‖v.val‖ ≤ 2 * ‖v.val + s • u‖ := by
    have hsu : ‖s • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs]
      exact mul_le_of_le_one_left (norm_nonneg u) hs'
    have htri := norm_sub_le (v.val + s • u) (s • u)
    rw [add_sub_cancel_right] at htri
    linarith only [htri, hsu, hhalf]
  have hp : 0 < (1 + ‖v.val‖) ^ k := by positivity
  let M : ℝ := C * decayWeight v.val / (1 + ‖v.val‖) ^ k
  have hM : 0 ≤ M :=
    div_nonneg (mul_nonneg hC.le (decay_pos v.val).le) hp.le
  have hrem := third_order_estimate (fStar T) (hdiff T ht).1 v.val u M hM
    (fun s hs hs' => (le_div_iff₀ hp).mpr
      (hder T ht v.val (v.val + s • u) (hseg s hs hs') 3 le_rfl))
  obtain ⟨h₁, h₂⟩ := radial_coefficients ht v u hu0
  have hpoly :
      slopeCoeff T v * (‖v.val + u‖ ^ 2 - ‖v.val‖ ^ 2) +
          longCoeff T v * ⟪v.val,u⟫_ℝ ^ 2 =
        fderiv ℝ (fStar T) v.val u +
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) v.val ![u,u] := by
    rw [h₁, h₂, norm_add_sq_real v.val u]
    ring
  rw [hpoly, sub_add_eq_sub_sub]
  refine (mul_le_mul_of_nonneg_right hrem hp.le).trans_eq ?_
  rw [mul_right_comm M (‖u‖ ^ 3) ((1 + ‖v.val‖) ^ k)]
  unfold M
  rw [div_mul_cancel₀ (C * decayWeight v.val) hp.ne']

end FourierGaps
