-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Expansions
public import FourierGaps.PeriodicCounting

/-!
# Energy normalization for the collar argument
Version 1.00. Split the periodic Gaussian row into the signed kernel and spectral remainder.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory Real
open scoped SchwartzMap Classical

def gaussian (a : ℝ) (x : E4) := Real.exp (-a * ‖x‖ ^ 2)
def factor (T : ℝ) := (π / T) ^ 2 * (Real.exp T / T)

theorem factor_pos {T : ℝ} (h : 0 < T) : 0 < factor T := by unfold factor; positivity

theorem normalized_gaussian {a : ℝ} (ha : 0 < a) (x : E4) :
    gaussNorm (scale a) x = factor (scale a) * gaussian a x := by
  have h : π ^ 2 / scale a = a := by unfold scale; field_simp
  rw [gaussNorm, h]
  rfl

theorem summable_row {X : Config} (P : Presentation X) (f : 𝓢(E4, ℂ))
    {g : E4 → ℝ} (hg : ∀ x, f x = (g x : ℂ)) (y : E4) :
    Summable fun i : X.Site => g (X.pos i - y) := by
  apply Summable.of_norm
  rw [← P.label.summable_iff]
  change Summable (fun p : Fin P.size × (Fin 4 → ℤ) => ‖g (X.pos (P.label p) - y)‖)
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun i => ?_, (hasSum_fintype _).summable⟩
  refine (summable_lattice_norm_schwartz P.basis P.independent f (P.motif i - y)).congr ?_
  intro z
  simp only [hg, Complex.norm_real, P.sites]
  rw [sub_add_eq_add_sub]

theorem summable_reference (f : 𝓢(E4, ℂ)) {g : E4 → ℝ} (hg : ∀ x, f x = (g x : ℂ)) :
    Summable fun v : D4 => g (v : E4) := by
  apply Summable.of_norm
  simpa only [hg, Complex.norm_real] using summable_D4_norm_schwartz f

theorem gaussian_reference {a : ℝ} (ha : 0 < a) :
    (∑' v : D4, gaussian a (v : E4)) = 1 + energyD4 a := by
  let z : D4 := ⟨0, d4_zero_mem⟩
  let e : D4Nonzero ≃ {v : D4 // v ≠ z} :=
    { toFun := fun v => ⟨⟨v.val, v.2.1⟩, fun h => v.2.2 (congrArg Subtype.val h)⟩
      invFun := fun v => ⟨v.val.val, v.val.2, fun h => v.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : Summable fun v : D4 => gaussian a (v : E4) :=
    summable_reference (gaussianSchwartz a ha) (gaussianSchwartz_apply a ha)
  have h0 : gaussian a (z : E4) = 1 := by simp [gaussian, z]
  have hn : (∑' i : {v : D4 // v ≠ z}, gaussian a (i.val : E4)) = energyD4 a :=
    (e.tsum_eq (fun i => gaussian a (i.val : E4))).symm
  rw [hsum.tsum_eq_add_tsum_ite z, h0, ← hn]
  apply congrArg (fun x : ℝ => 1 + x)
  refine Eq.trans ?_ (tsum_subtype {v : D4 | v ≠ z} (fun v => gaussian a (v : E4))).symm
  refine tsum_congr fun v => ?_
  by_cases h : v = z <;> simp [Set.indicator, h]

theorem signed_split {X : Config} (P : Presentation X) (T : ℝ) (ht : T₀ ≤ T) :
    P.signedExcess T + P.remainder T =
      P.rows (gaussNorm T) - ∑' v : D4, gaussNorm T (v : E4) := by
  have hp := T0_pos.trans_le ht
  have hadd (x : E4) : fStar T x + residualKernel T x = gaussNorm T x :=
    add_sub_cancel _ _
  have hper : P.rows (fStar T) + P.rows (residualKernel T) = P.rows (gaussNorm T) := by
    unfold Presentation.rows
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (summable_row P (fStarSchwartz T hp) (fStarSchwartz_apply T hp) (P.motif i)).tsum_add
      (summable_row P (residualSchwartz T hp) (residualSchwartz_apply T hp) (P.motif i))]
    exact tsum_congr fun _ => hadd _
  have hstd :
      (∑' v : D4, fStar T (v : E4)) + (∑' v : D4, residualKernel T (v : E4)) =
        ∑' v : D4, gaussNorm T (v : E4) := by
    rw [← (summable_reference (fStarSchwartz T hp) (fStarSchwartz_apply T hp)).tsum_add
      (summable_reference (residualSchwartz T hp) (residualSchwartz_apply T hp))]
    exact tsum_congr fun _ => hadd _
  rw [Presentation.signedExcess, Presentation.remainder, ← residual_D4_sum_eq T ht,
    ← hper, ← hstd]
  ring

theorem signed_normalization {X : Config} (P : Presentation X) (a : ℝ) (ha : 0 < a)
    (ht : T₀ ≤ scale a) :
    P.signedExcess (scale a) + P.remainder (scale a) =
      factor (scale a) * (P.rows (gaussian a) - 1 - energyD4 a) := by
  rw [signed_split P _ ht]
  have hm : P.rows (gaussNorm (scale a)) = factor (scale a) * P.rows (gaussian a) := by
    unfold Presentation.rows
    simp_rw [normalized_gaussian ha, tsum_mul_left, ← Finset.mul_sum]
    ring
  rw [hm]
  simp_rw [normalized_gaussian ha, tsum_mul_left, gaussian_reference ha]
  ring

end FourierGaps
