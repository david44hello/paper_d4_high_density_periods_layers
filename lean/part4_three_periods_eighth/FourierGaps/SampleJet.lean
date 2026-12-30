-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.SampleScale
public import FourierGaps.SampleQuadratics
public import FourierGaps.Profile
public import FourierGaps.CoefficientDecay
public import FourierGaps.TaylorLocal

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

theorem Atlas.jet_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ {X : Config} {θ : ℝ} (A : Atlas X θ)
      (P : Presentation X), X.HalfDensity → ∀ v : L,
      |expectation P (fun p => fStar T (v.val + A.obs P p v) - fStar T v.val) -
          (A.data P).taylor (P.strain θ) T v| ≤
        C * (θ * P.strain θ + P.badMass θ) * decayWeight v.val := by
  obtain ⟨C, hC, hlocal⟩ := taylor_local 12
  obtain ⟨D, hD, hcoeff⟩ := coefficient_decay 12
  refine ⟨C * 10 ^ 72 + D * 10 ^ 61, by positivity, ?_⟩
  intro T ht X θ A P hd v
  let R : ℝ := 1 + ‖v.val‖
  have hr : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg v.val)
  have hv : ‖v.val‖ ≤ R := le_add_of_nonneg_left zero_le_one
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hpow : 0 < R ^ 12 := pow_pos hR 12
  let F (p : Sample P) : ℝ :=
    fStar T (v.val + A.obs P p v) - fStar T v.val
  let Z (p : Sample P) : ℝ :=
    ‖v.val + A.obs P p v‖ ^ 2 - ‖v.val‖ ^ 2
  let Q (p : Sample P) : ℝ :=
    ⟪v.val, A.obs P p v⟫_ℝ ^ 2
  let J (p : Sample P) : ℝ :=
    slopeCoeff T v * Z p + longCoeff T v * Q p
  have herror : |expectation P F - expectation P J| ≤
      C * 10 ^ 72 * (θ * P.strain θ + P.badMass θ) * decayWeight v.val := by
    have hpoint (p : Sample P) :
        |R ^ 12 * (F p - J p)| ≤
          C * decayWeight v.val * sampleError P θ R p ^ 3 := by
      have hu : ‖A.obs P p v‖ ≤ 1 / 10 :=
        A.delta_bound (P.label (p.1, 0)) p.2 v
      have hu0 : v = 0 → A.obs P p v = 0 := by
        intro he
        rw [he, Atlas.obs, Atlas.delta_zero]
      rw [abs_mul, abs_of_pos hpow, mul_comm (R ^ 12)]
      exact (hlocal T ht v (A.obs P p v) hu hu0).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg (A.obs P p v))
            (A.obs_bound P p hr hv) 3)
          (mul_nonneg hC.le (decay_pos v.val).le))
    have havg := expectation_abs_le (P := P)
      (f := fun p => R ^ 12 * (F p - J p))
      (g := fun p => C * decayWeight v.val * sampleError P θ R p ^ 3)
      hpoint
    rw [expectation_mul P (R ^ 12) (fun p => F p - J p),
      expectation_sub P F J, abs_mul, abs_of_pos hpow,
      expectation_mul P (C * decayWeight v.val)
        (fun p => sampleError P θ R p ^ 3)] at havg
    apply le_of_mul_le_mul_left _ hpow
    refine havg.trans ?_
    refine (mul_le_mul_of_nonneg_left (sampleError_cube P hd A.pos A.small hr)
      (mul_nonneg hC.le (decay_pos v.val).le)).trans_eq ?_
    ring
  have hq (p : Sample P) :
      |Q p| ≤ R ^ 2 * sampleError P θ R p ^ 2 := by
    unfold Q
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_real_inner_le_norm v.val (A.obs P p v)).trans
        (mul_le_mul hv (A.obs_bound P p hr hv)
          (norm_nonneg (A.obs P p v)) hR.le)) 2
  have hscale :
      |P.strain θ * longSq (A.field P) v - expectation P Q| ≤
        R ^ 2 * (10 ^ 61 * R ^ 10) * P.badMass θ := by
    rw [A.longSq_sample P v]
    exact sample_scale_cost P hd A.pos A.small hr Q (K := R ^ 2)
      (sq_nonneg R) hq
  have hlong : |longCoeff T v| * R ^ 12 ≤ D * decayWeight v.val := by
    refine le_trans ?_ (hcoeff T ht v)
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (abs_nonneg (slopeCoeff T v))) hpow.le
  have hb : P.badMass θ ≤ θ * P.strain θ + P.badMass θ :=
    le_add_of_nonneg_left (mul_nonneg A.pos.le (P.strain_nonneg θ))
  have hcost :
      |longCoeff T v * (P.strain θ * longSq (A.field P) v - expectation P Q)| ≤
        D * 10 ^ 61 * (θ * P.strain θ + P.badMass θ) * decayWeight v.val := by
    rw [abs_mul]
    calc
      _ ≤ |longCoeff T v| * (R ^ 2 * (10 ^ 61 * R ^ 10) * P.badMass θ) :=
        mul_le_mul_of_nonneg_left hscale (abs_nonneg (longCoeff T v))
      _ = |longCoeff T v| * R ^ 12 * (10 ^ 61 * P.badMass θ) := by ring
      _ ≤ D * decayWeight v.val * (10 ^ 61 * (θ * P.strain θ + P.badMass θ)) :=
        mul_le_mul hlong (mul_le_mul_of_nonneg_left hb (by positivity))
          (mul_nonneg (by positivity) (P.badMass_nonneg θ))
          (mul_nonneg hD.le (decay_pos v.val).le)
      _ = _ := by ring
  have hJ : expectation P J =
      slopeCoeff T v * A.changeSq P v + longCoeff T v * expectation P Q := by
    change expectation P (fun p => slopeCoeff T v * Z p + longCoeff T v * Q p) =
      slopeCoeff T v * expectation P Z + longCoeff T v * expectation P Q
    rw [expectation_add P (fun p => slopeCoeff T v * Z p)
      (fun p => longCoeff T v * Q p),
      expectation_mul P (slopeCoeff T v) Z,
      expectation_mul P (longCoeff T v) Q]
  have heq : expectation P F - (A.data P).taylor (P.strain θ) T v =
      (expectation P F - expectation P J) -
        longCoeff T v * (P.strain θ * longSq (A.field P) v - expectation P Q) := by
    change expectation P F -
      (slopeCoeff T v * A.changeSq P (latticePoint v.val) +
        P.strain θ * (longCoeff T v * longSq (A.field P) v)) = _
    rw [latticePoint_coe v, hJ]
    ring
  change |expectation P F - (A.data P).taylor (P.strain θ) T v| ≤ _
  rw [heq]
  refine (abs_sub _ _).trans ((add_le_add herror hcost).trans_eq ?_)
  ring

end FourierGaps
