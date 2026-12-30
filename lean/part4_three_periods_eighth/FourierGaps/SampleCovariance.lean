-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SampleScale
public import FourierGaps.ReadPatch

/-!
# Approximate invariance of the measured covariance
Version 1.00. Each fixed pair of measurements has a constant independent
of the configuration, period and tolerance.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {X : Config} {θ : ℝ}

theorem Atlas.read_inner (A : Atlas X θ) (P : Presentation X) (a b : Measurement) (x y : L) :
    ⟪a.read (movedField (A.field P) x), b.read (movedField (A.field P) y)⟫_ℝ =
      (P.strain θ + P.badMass θ)⁻¹ * expectation P (A.readPair P a b x y) := by
  have h : 0 ≤ (Fintype.card (Sample P) : ℝ) * (P.strain θ + P.badMass θ) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (P.strain_nonneg θ) (P.badMass_nonneg θ))
  have h' (p : Sample P) :
      ⟪(a.read (movedField (A.field P) x)) p, (b.read (movedField (A.field P) y)) p⟫_ℝ =
        amplitude P θ ^ 2 * A.readPair P a b x y p := by
    rw [Real.inner_apply, Measurement.sample_read, Measurement.sample_read, readPair,
      Measurement.atPatch, Measurement.atPatch]
    ring
  rw [PiLp.inner_apply]
  simp only [h']
  rw [← Finset.mul_sum, amplitude, inv_pow, Real.sq_sqrt h, mul_inv_rev,
    expectation, mul_assoc]

theorem sample_covariance :
    ∃ K : DriftBound, ∀ {X : Config} {θ : ℝ} {A : Atlas X θ} {P : Presentation X},
      A.Periodic P → X.HalfDensity → ∀ (a b : Measurement) (x y t : L),
      P.strain θ * |drift (A.field P) a b x y t| ≤
        K a b x y t * (θ * P.strain θ + P.badMass θ) := by
  choose R K hr hk he using pair_close
  refine ⟨fun a b x y t => K a b x y t * (10 ^ 72 * R a b x y t ^ 12), ?_⟩
  intro X θ A P ha hd a b x y t
  obtain ⟨e,h⟩ := he a b x y t ha
  let f := A.readPair P a b (x+t) (y+t)
  let g := A.readPair P a b x y
  have h1 := expectation_diff (P := P) (f := f) (g := fun p => g (e p))
    (z := fun p => K a b x y t * sampleError P θ (R a b x y t) p ^ 3) h
  rw [expectation_perm P g e, expectation_mul] at h1
  rw [drift, A.read_inner, A.read_inner, ← mul_sub, mul_assoc (K a b x y t)]
  exact (scale_le (P.strain_nonneg θ) (P.badMass_nonneg θ) _).trans
    (h1.trans (mul_le_mul_of_nonneg_left
      (sampleError_cube P hd A.pos A.small (hr a b x y t)) (hk a b x y t)))

end FourierGaps
