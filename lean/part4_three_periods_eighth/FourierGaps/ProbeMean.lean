-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Parseval
public import FourierGaps.ResidualModes

/-!
# Mean squared probe error
Version 1.00. Orthogonal integration over the cell gives the normalized weighted error series.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap Classical

def wave (x ξ : E4) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))

def reverseWave (x ξ : E4) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))

theorem wave_norm (x ξ : E4) : ‖wave x ξ‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_star (x ξ : E4) : star (wave x ξ) = reverseWave x ξ := by
  unfold wave reverseWave
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem reverseWave_norm (x ξ : E4) : ‖reverseWave x ξ‖ = 1 := by
  rw [← wave_star, norm_star, wave_norm]

theorem probe_mean {X : Config} (P : Presentation X) (φ : Probe)
    (hμ : P.law Set.univ = 1)
    (ho : ∀ ξ η : P.modes,
      (∫ t, reverseWave t ξ.val * star (reverseWave t η.val) ∂P.law) =
        if ξ = η then 1 else 0)
    (A : Finset P.modes) (hz : ∀ ξ : P.modes, ξ ∉ A → φ.test ξ.val = 0)
    (hexp : ∀ x t : E4,
      (∑' j : X.Site, (𝓕 φ.test) (x - (X.pos j + t))) - (1 / 2 : ℂ) * φ.test 0 =
        ∑ ξ ∈ A, ((1 / 2 : ℂ) * φ.test ξ.val * star (P.amplitude ξ.val) *
          reverseWave x ξ.val) * wave t ξ.val) :
    Integrable (fun t => φ.error (X.translate t)) P.law ∧
      HasSum (fun ξ : P.modes =>
        (weight / 4 * ‖φ.test ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2)
        (∫ t, φ.error (X.translate t) ∂P.law) := by
  let _ : IsProbabilityMeasure P.law := ⟨hμ⟩
  let e := fun ξ : P.modes => fun t : E4 => wave t ξ.val
  let c := fun ξ : P.modes => fun x : E4 => (1 / 2 : ℂ) * φ.test ξ.val *
    star (P.amplitude ξ.val) * reverseWave x ξ.val
  let b := fun ξ : P.modes => 1 / 2 * ‖φ.test ξ.val‖ * ‖P.amplitude ξ.val‖
  have he (i : P.modes) : Continuous (e i) := by unfold e wave; fun_prop
  have hc (i : P.modes) : Continuous (c i) := by unfold c reverseWave; fun_prop
  have hb (i : P.modes) (x : E4) : ‖c i x‖ = b i := by
    simp [c, b, reverseWave_norm]
  have horth (i j : P.modes) :
      (∫ t, e i t * star (e j t) ∂P.law) = if i = j then 1 else 0 := by
    have h := ho j i
    simp only [← wave_star, star_star, mul_comm (star _), eq_comm] at h
    exact h.symm
  have heq : (fun t => φ.error (X.translate t)) =
      (fun t => ∫ x : E4, (1 + ‖x‖)⁻¹ ^ 8 * ‖∑ i ∈ A, c i x * e i t‖ ^ 2) := by
    funext t
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [Config.translate]
    rw [hexp]
  rw [heq]
  obtain ⟨hi, heval⟩ := weighted_parseval P.law A e he (fun i t => wave_norm _ _)
    horth c hc b hb
  refine ⟨hi, ?_⟩
  rw [heval, Finset.mul_sum]
  have hterm (i : P.modes) : weight * b i ^ 2 =
      weight / 4 * ‖φ.test i.val‖ ^ 2 * ‖P.amplitude i.val‖ ^ 2 := by
    unfold b
    ring
  simp_rw [hterm]
  refine hasSum_sum_of_ne_finset_zero ?_
  intro i hi
  simp [hz i hi]

end FourierGaps
