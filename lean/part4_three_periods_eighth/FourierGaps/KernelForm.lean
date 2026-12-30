-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.AveragingBalls
public import FourierGaps.FiniteQuadratic
public import FourierGaps.Normalization
public import FourierGaps.Grid

/-!
# Real quadratic forms for the signed kernel
Version 1.00. Sum the four by four coefficient arrays using Schwartz directional derivatives.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped LineDeriv InnerProductSpace Classical SchwartzMap

def kernelForm (T : ℝ) (v : checkerGroup) : Coeff4 :=
  fun i j => (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) v.val ![gridBasis i, gridBasis j]

theorem kernelForm_summable {T : ℝ} (ht : T₀ ≤ T) : Summable4 (kernelForm T) := by
  intro i j
  let f := fStarSchwartzReal T (T0_pos.trans_le ht)
  let m := (![gridBasis i, gridBasis j] : Fin 2 → E4)
  have he : (f : E4 → ℝ) = fStar T := funext (fStarSchwartzReal_apply T _)
  apply Summable.mul_left (1 / 2 : ℝ)
  refine summable_reference (g := fun x => iteratedFDeriv ℝ 2 (fStar T) x m)
    (SchwartzMap.postcompCLM Complex.ofRealCLM (∂^{m} f)) ?_
  intro x
  rw [SchwartzMap.postcompCLM_apply, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, he]
  rfl

theorem kernelForm_eq (T : ℝ) (v : checkerGroup) (u : Fin 4 → ℝ) :
    quad4 (kernelForm T v) u =
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) v.val
        ![WithLp.toLp 2 u, WithLp.toLp 2 u] := by
  let x : E4 := WithLp.toLp 2 u
  let A := fderiv ℝ (fderiv ℝ (fStar T)) v.val
  rw [iteratedFDeriv_two_apply]
  change _ = 1 / 2 * A x x
  have he : A x x = ∑ i, ∑ j, u i * (u j * A (gridBasis i) (gridBasis j)) := by
    let E : (E4 →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => f x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change E (A x) = _
    conv_lhs => rw [← gridBasis_sum x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    change u i * A (gridBasis i) x = _
    conv_lhs => rw [← gridBasis_sum x, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    rfl
  rw [he]
  unfold quad4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [kernelForm, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.inner_apply, A]
  ring

def roots4 : Finset checkerGroup :=
  (d4Shell 1).attach.map
    ⟨fun x : ↥(d4Shell 1) => ⟨x.val, (mem_d4Shell_iff.mp x.property).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : checkerGroup => x.val) h)⟩

def rootForm (v : checkerGroup) : Coeff4 :=
  fun i j => if v ∈ roots4 ∧ i = j then 1 else 0

theorem rootForm_summable : Summable4 rootForm := by
  intro i j
  exact summable_of_ne_finset_zero (s := roots4) (fun v hv => by simp [rootForm, hv])

theorem rootForm_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : Fin 4 → H) (v : checkerGroup) :
    quad4 (rootForm v) u = if v ∈ roots4 then ∑ i, ‖u i‖ ^ 2 else 0 := by
  by_cases hv : v ∈ roots4
  · simp [quad4, rootForm, hv]
  · simp [quad4, rootForm, hv]

end FourierGaps
