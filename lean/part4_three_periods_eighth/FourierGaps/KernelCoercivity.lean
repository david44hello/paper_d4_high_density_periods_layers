-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.KernelForm
public import FourierGaps.SummableForm

/-!
# The signed kernel on finite fields
Version 1.00. Subtract a fixed multiple of the root energy before passing to a stationary field.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

def excessForm (T c : ℝ) (v : checkerGroup) : Coeff4 :=
  fun i j => kernelForm T v i j - c * rootForm v i j

theorem excess_summable {T : ℝ} (ht : T₀ ≤ T) (c : ℝ) : Summable4 (excessForm T c) :=
  fun i j => (kernelForm_summable ht i j).sub ((rootForm_summable i j).mul_left c)

theorem excess_quad {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T c : ℝ) (v : checkerGroup) (u : Fin 4 → H) :
    quad4 (excessForm T c v) u = quad4 (kernelForm T v) u - c * quad4 (rootForm v) u := by
  simp only [quad4, excessForm, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

private theorem hasSum_ite_eq_finset {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    HasSum (fun i => if i ∈ s then f i else 0) (∑ i ∈ s, f i) := by
  have he : (∑ i ∈ s, if i ∈ s then f i else 0) = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left hi
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun _ h => ite_eq_right h

theorem excess_rows {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T c : ℝ) (V : Field4 checkerGroup H) (x : checkerGroup)
    (hs : Summable fun v => quad4 (kernelForm T v) (displacement V x v)) :
    rowForm (excessForm T c) V x = rowForm (kernelForm T) V x -
      c * ∑ v ∈ roots4, ∑ i, ‖displacement V x v i‖ ^ 2 := by
  have hroot : HasSum (fun v => quad4 (rootForm v) (displacement V x v))
      (∑ v ∈ roots4, ∑ i, ‖displacement V x v i‖ ^ 2) := by
    simp_rw [rootForm_eq]
    exact hasSum_ite_eq_finset roots4 (fun v => ∑ i, ‖displacement V x v i‖ ^ 2)
  simp only [rowForm, excess_quad]
  exact (hs.hasSum.sub (hroot.mul_left c)).tsum_eq

def realField (V : Field4 checkerGroup ℝ) (x : D4) : E4 := WithLp.toLp 2 (V x)

theorem realField_finite (V : Field4 checkerGroup ℝ) (hv : V.support.Finite) :
    (realField V).support.Finite := by
  apply hv.subset
  intro x hx
  change V x ≠ 0
  intro he
  exact hx (by simp [realField, he])

theorem realField_rows (T : ℝ) (V : Field4 checkerGroup ℝ) (x : checkerGroup) :
    rowForm (kernelForm T) V x =
      ∑' v : D4Nonzero, (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 (fStar T) v.val
        ![realField V ⟨x.val + v.val, d4_add_mem x.property v.property.1⟩ - realField V x,
          realField V ⟨x.val + v.val, d4_add_mem x.property v.property.1⟩ - realField V x] := by
  let j : D4Nonzero → checkerGroup := fun v => ⟨v.val, v.property.1⟩
  have hj : Function.Injective j :=
    fun _ _ h => Subtype.ext (congrArg (fun z : checkerGroup => z.val) h)
  let f (v : checkerGroup) := quad4 (kernelForm T v) (displacement V x v)
  have hf : f.support ⊆ Set.range j := by
    intro v hv
    by_cases he : v.val = 0
    · have hv0 : v = 0 := Subtype.ext he
      exact (hv (by simp [f, hv0, displacement, quad4])).elim
    exact ⟨⟨v.val, v.property, he⟩, rfl⟩
  change (∑' v, f v) = _
  rw [← hj.tsum_eq hf]
  refine tsum_congr fun v => ?_
  exact kernelForm_eq T (j v) (displacement V x (j v))

theorem realField_roots (V : Field4 checkerGroup ℝ) (x : checkerGroup) :
    (∑ v ∈ roots4, ∑ i, ‖displacement V x v i‖ ^ 2) =
      ∑ r ∈ (d4Shell 1).attach, ‖realField V
        ⟨x.val + r.val, d4_add_mem x.property (mem_d4Shell_iff.mp r.property).1⟩ -
        realField V x‖ ^ 2 := by
  rw [roots4, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem finite_kernel_coercive :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ T₀, finiteCoercive (excessForm T c) := by
  obtain ⟨c, hc, h⟩ := fStar_displacement_coercive
  refine ⟨c, hc, fun T ht V hv => ?_⟩
  let f := rowForm (kernelForm T) V
  let g (x : checkerGroup) := ∑ v ∈ roots4, ∑ i, ‖displacement V x v i‖ ^ 2
  have hf : Summable f := (kernelForm_summable ht).rows V hv
  have hg : Summable g := by
    refine (rootForm_summable.rows V hv).congr fun x => ?_
    simp only [rowForm, rootForm_eq]
    exact (hasSum_ite_eq_finset roots4 (fun v => ∑ i, ‖displacement V x v i‖ ^ 2)).tsum_eq
  have hfg (x : checkerGroup) : rowForm (excessForm T c) V x = f x - c * g x :=
    excess_rows T c V x ((kernelForm_summable ht).at_site V hv x)
  rw [tsum_congr hfg, hf.tsum_sub (hg.mul_left c), tsum_mul_left]
  apply sub_nonneg.mpr
  unfold g f
  simp_rw [realField_roots, realField_rows]
  exact h T ht (realField V) (realField_finite V hv)

end FourierGaps
