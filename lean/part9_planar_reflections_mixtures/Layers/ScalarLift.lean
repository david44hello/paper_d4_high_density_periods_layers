-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.CommonLimit

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open MeasureTheory Sampling ContinuousLinearMap FourierTransform
open scoped ENNReal InnerProduct ComplexConjugate SchwartzMap

namespace MarkTests
variable {P Q : Type} (e : P ↪ Q)

def projectSamples : ScalarSamples Q →ₗ[ℂ] ScalarSamples P where
  toFun f := ⟨fun p => f (e p), (memℓp_gen_iff (by simp)).mpr
    (((memℓp_gen_iff (by simp)).mp f.memℓp).comp_injective e.injective)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_bound (f : ScalarSamples Q) : ‖projectSamples e f‖ ≤ ‖f‖ := by
  have h := (memℓp_gen_iff (by simp)).mp f.memℓp
  have hv := (h.comp_injective e.injective).tsum_le_tsum_of_inj e e.injective
    (fun i _ => by positivity) (fun i => le_rfl) h
  rw [← lp.norm_rpow_eq_tsum (by simp) f] at hv
  have hp := lp.norm_rpow_eq_tsum (by simp) (projectSamples e f)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he : ‖projectSamples e f‖ ^ (2:ℝ≥0∞).toReal ≤ ‖f‖ ^ (2:ℝ≥0∞).toReal := hp.trans_le hv
  simpa using he

def restrictSamples : ScalarSamples Q →L[ℂ] ScalarSamples P :=
  (projectSamples e).mkContinuous 1 (by simpa using project_bound e)

theorem restrict_single (A : ScalarSpace →L[ℂ] ScalarSamples Q) (p : P) (z : ℂ) :
    (restrictSamples e ∘L A).adjoint (lp.single 2 p z) = A.adjoint (lp.single 2 (e p) z) := by
  apply ext_inner_left ℂ
  intro f
  rw [adjoint_inner_right,adjoint_inner_right,lp.inner_single_right,lp.inner_single_right]
  rfl

def multiplyLin (m : P → ℂ) (hm : ∀ p, ‖m p‖ ≤ 1) : ScalarSamples P →ₗ[ℂ] ScalarSamples P where
  toFun f := ⟨fun p => m p * f p, f.memℓp.mono' fun p => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm p)⟩
  map_add' x y := lp.ext (funext fun p => mul_add _ _ _)
  map_smul' c x := lp.ext (funext fun p => mul_left_comm _ _ _)

def multiply (m : P → ℂ) (hm : ∀ p, ‖m p‖ ≤ 1) : ScalarSamples P →L[ℂ] ScalarSamples P :=
  (multiplyLin m hm).mkContinuous 1 fun f => by
    rw [one_mul]
    apply lp.norm_mono (by norm_num)
    intro p
    change ‖m p * f p‖ ≤ ‖f p‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm p)

/-- Smooth samples have a product given by a Schwartz test on the
difference region. The pairing for all inputs follows by continuity. -/
theorem pairing_limit {pos : P → E2} {m : P → ℂ} {d u : ℝ}
    (hm : ∀ p, ‖m p‖ ≤ 1) (hg : ScalarGap pos d m)
    {A B : ScalarSamples P} {f g : ℕ → ScalarSamples P}
    (hf : Tendsto f atTop (𝓝 A)) (hk : Tendsto g atTop (𝓝 B))
    (hprod : ∀ n, ∃ φ : 𝓢(E2,ℂ), Test d φ ∧
      ∀ p, g n p * conj (f n p) = (𝓕 φ) (pos p) / (u:ℂ)) :
    HasSum (fun p => m p * B p * conj (A p)) 0 := by
  let L := multiply m hm
  have hsum (x y : ScalarSamples P) :
      HasSum (fun p => m p * y p * conj (x p)) ⟪x,L y⟫_ℂ := by
    apply (lp.hasSum_inner (𝕜 := ℂ) x (L y)).congr_fun
    intro p
    rw [RCLike.inner_apply]
    rfl
  have hz (n : ℕ) : ⟪f n,L (g n)⟫_ℂ = 0 := by
    obtain ⟨φ, ht,he⟩ := hprod n
    have h0 := (hg φ ht).mul_right (u:ℂ)⁻¹
    rw [zero_mul] at h0
    apply (hsum (f n) (g n)).unique
    refine h0.congr_fun fun p => ?_
    rw [mul_assoc,he]
    ring
  have hh := hf.inner (𝕜 := ℂ) ((L.continuous.tendsto _).comp hk)
  have hzero : ⟪A,L B⟫_ℂ = 0 :=
    tendsto_nhds_unique hh (tendsto_const_nhds.congr fun n => (hz n).symm)
  exact hzero ▸ hsum A B

end MarkTests
end Layers
