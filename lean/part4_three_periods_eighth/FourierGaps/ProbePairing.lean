-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ProbeSeries
public import FourierGaps.ProbeMean

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap

private theorem probe_pairing_double (f : 𝓢(E4, ℂ)) (x : E4) :
    (𝓕 (𝓕 f)) x = f (-x) := by
  have he : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  have h := congrArg (fun g : 𝓢(E4, ℂ) => g (-x)) he
  change (𝓕 (𝓕 f)) (- -x) = f (-x) at h
  rwa [neg_neg] at h

private theorem probe_pairing_mode (g : 𝓢(E4, ℂ)) (ξ : E4) :
    Integrable (fun x : E4 => reverseWave x ξ * g x) volume ∧
      (∫ x : E4, reverseWave x ξ * g x) = (𝓕 g) ξ := by
  constructor
  · have hw : Continuous (fun x : E4 => reverseWave x ξ) := by
      unfold reverseWave
      fun_prop
    refine (g.integrable (μ := volume)).norm.mono'
      (hw.mul g.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simp [reverseWave_norm]
  · rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [reverseWave, smul_eq_mul]
    congr 2
    push_cast
    ring

private theorem probe_pairing_reflect (f : 𝓢(E4, ℂ))
    (hk : HasCompactSupport f) (hs : tsupport f ⊆ Metric.ball (0 : E4) 1) :
    ∃ ψ : Probe, (∀ y : E4, ψ.test y = f (-y)) ∧
      ∀ y : E4, (𝓕 ψ.test) (-y) = (𝓕 f) y := by
  let g : 𝓢(E4, ℂ) := 𝓕 (𝓕 f)
  have hg (y : E4) : g y = f (-y) :=
    probe_pairing_double f y
  have hK : IsCompact ((fun y : E4 => -y) '' tsupport f) :=
    hk.isCompact.image continuous_neg
  have hsub : tsupport g ⊆ (fun y : E4 => -y) '' tsupport f := by
    refine closure_minimal (fun y hy => ?_) hK.isClosed
    change g y ≠ 0 at hy
    rw [hg y] at hy
    exact ⟨-y, subset_tsupport f (show -y ∈ Function.support f from hy), neg_neg y⟩
  have hgk : HasCompactSupport g := by
    rw [HasCompactSupport]
    exact hK.of_isClosed_subset (isClosed_tsupport g) hsub
  have hgs : tsupport g ⊆ Metric.ball (0 : E4) 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hsub hy
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hs hz
  let ψ : Probe := ⟨g, hgk, hgs⟩
  refine ⟨ψ, hg, ?_⟩
  intro y
  change (𝓕 (𝓕 (𝓕 f))) (-y) = (𝓕 f) y
  rw [probe_pairing_double (𝓕 f) (-y), neg_neg]

set_option maxHeartbeats 1200000 in
theorem probe_pairing {X : Config} (P : Presentation X) (hm : 0 < P.size)
    (hv : volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ))
    (φ : Probe) (f : 𝓢(E4, ℂ)) (hk : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball (0 : E4) 1)
    (hφ : ∀ y, f (-y) ≠ 0 → φ.test y = 1) :
    (∫ x : E4, ((∑' j : X.Site, (𝓕 φ.test) (x - X.pos j)) -
        (1 / 2 : ℂ) * φ.test 0) * (𝓕 f) x) =
      (∑' j : X.Site, (𝓕 f) (X.pos j)) - (1 / 2 : ℂ) * f 0 := by
  classical
  obtain ⟨ψ, hψ, hψF⟩ := probe_pairing_reflect f hk hs
  let c (ρ : Probe) (ξ : P.modes) : ℂ :=
    (1 / 2 : ℂ) * ρ.test ξ.val * star (P.amplitude ξ.val)
  have hseries (ρ : Probe) :
      ∃ S : Finset P.modes, (∀ ξ : P.modes, ξ ∉ S → ρ.test ξ.val = 0) ∧
        ∀ x : E4,
          (∑' j : X.Site, (𝓕 ρ.test) (x - X.pos j)) -
              (1 / 2 : ℂ) * ρ.test 0 =
            ∑ ξ ∈ S, c ρ ξ * reverseWave x ξ.val := by
    obtain ⟨S, hS, he⟩ := probe_series P hm hv ρ
    refine ⟨S, hS, ?_⟩
    intro x
    simpa [c, reverseWave] using he x 0
  obtain ⟨A, hA, heA⟩ := hseries φ
  obtain ⟨B, hB, heB⟩ := hseries ψ
  have hcoeff (ξ : P.modes) : c φ ξ * f (-ξ.val) = c ψ ξ := by
    dsimp only [c]
    rw [hψ ξ.val]
    by_cases hz : f (-ξ.val) = 0
    · simp only [hz, mul_zero, zero_mul]
    · rw [hφ ξ.val hz, mul_one]
      exact mul_right_comm (1 / 2 : ℂ) (star (P.amplitude ξ.val)) (f (-ξ.val))
  let term (ξ : P.modes) (x : E4) : ℂ :=
    c φ ξ * (reverseWave x ξ.val * (𝓕 f) x)
  have hint (ξ : P.modes) : Integrable (term ξ) volume :=
    (probe_pairing_mode (𝓕 f) ξ.val).1.const_mul (c φ ξ)
  have hterm (ξ : P.modes) : (∫ x : E4, term ξ x) = c ψ ξ := by
    dsimp only [term]
    rw [integral_const_mul, (probe_pairing_mode (𝓕 f) ξ.val).2,
      probe_pairing_double f ξ.val, hcoeff ξ]
  have hzero (ξ : E4) : reverseWave 0 ξ = 1 := by
    simp [reverseWave]
  have hrhs :
      (∑' j : X.Site, (𝓕 f) (X.pos j)) - (1 / 2 : ℂ) * f 0 =
        ∑ ξ ∈ B, c ψ ξ := by
    simpa only [zero_sub, hψF, hψ, neg_zero, hzero, mul_one] using heB 0
  calc
    (∫ x : E4, ((∑' j : X.Site, (𝓕 φ.test) (x - X.pos j)) -
        (1 / 2 : ℂ) * φ.test 0) * (𝓕 f) x) =
        ∫ x : E4, ∑ ξ ∈ A, term ξ x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [heA x, Finset.sum_mul, term, mul_assoc]
    _ = ∑ ξ ∈ A, ∫ x : E4, term ξ x :=
      integral_finsetSum A (fun ξ _ => hint ξ)
    _ = ∑ ξ ∈ A, c ψ ξ :=
      Finset.sum_congr rfl fun ξ _ => hterm ξ
    _ = ∑' ξ : P.modes, c ψ ξ := by
      symm
      refine tsum_eq_sum (s := A) fun ξ hξ => ?_
      rw [← hcoeff ξ]
      simp only [c, hA ξ hξ, mul_zero, zero_mul]
    _ = ∑ ξ ∈ B, c ψ ξ := by
      refine tsum_eq_sum (s := B) fun ξ hξ => ?_
      simp only [c, hB ξ hξ, mul_zero, zero_mul]
    _ = (∑' j : X.Site, (𝓕 f) (X.pos j)) - (1 / 2 : ℂ) * f 0 :=
      hrhs.symm

end FourierGaps
