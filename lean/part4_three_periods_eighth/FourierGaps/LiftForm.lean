-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import FourierGaps.SummableForm

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false
open scoped InnerProductSpace Classical

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [AddCommGroup E]

theorem quad4_coordinates {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ H) (C : Coeff4) (u : Fin 4 → H) :
    quad4 C u = ∑ k, quad4 C (fun i => ⟪b k, u i⟫_ℝ) := by
  unfold quad4
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← b.sum_inner_mul_inner (u i) (u j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.inner_apply, real_inner_comm (b k) (u i)]

theorem finiteCoercive.lift {B : E → Coeff4} (h : finiteCoercive B) (hb : Summable4 B)
    (V : Field4 E H) (hV : V.support.Finite) :
    0 ≤ ∑' x, rowForm B V x := by
  let : Fintype V.support := hV.fintype
  let f : V.support × Fin 4 → H := fun p => V p.1.val p.2
  let K : Submodule ℝ H := Submodule.span ℝ (Set.range f)
  let : FiniteDimensional ℝ K :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have hmem (x : E) (i : Fin 4) : V x i ∈ K := by
    by_cases hx : V x = 0
    · rw [hx, Pi.zero_apply]
      exact K.zero_mem
    · exact Submodule.subset_span
        (show V x i ∈ Set.range f from ⟨(⟨x, hx⟩, i), rfl⟩)
  let b := stdOrthonormalBasis ℝ K
  let W : Fin (Module.finrank ℝ K) → Field4 E ℝ :=
    fun k x i => ⟪(b k : H), V x i⟫_ℝ
  have hW (k : Fin (Module.finrank ℝ K)) : (W k).support.Finite := by
    refine hV.subset ?_
    intro x hx
    change W k x ≠ 0 at hx
    change V x ≠ 0
    intro hx0
    apply hx
    funext i
    simp [W, hx0]
  have hquad (x v : E) :
      quad4 (B v) (displacement V x v) =
        ∑ k, quad4 (B v) (displacement (W k) x v) := by
    let u : Fin 4 → K := fun i =>
      ⟨displacement V x v i, K.sub_mem (hmem (x + v) i) (hmem x i)⟩
    have hcoord (k : Fin (Module.finrank ℝ K)) :
        (fun i => ⟪b k, u i⟫_ℝ) = displacement (W k) x v := by
      funext i
      change ⟪(b k : H), V (x + v) i - V x i⟫_ℝ =
        ⟪(b k : H), V (x + v) i⟫_ℝ - ⟪(b k : H), V x i⟫_ℝ
      exact inner_sub_right (𝕜 := ℝ) (b k : H) (V (x + v) i) (V x i)
    calc
      quad4 (B v) (displacement V x v) = quad4 (B v) u := rfl
      _ = ∑ k, quad4 (B v) (fun i => ⟪b k, u i⟫_ℝ) :=
        quad4_coordinates b (B v) u
      _ = ∑ k, quad4 (B v) (displacement (W k) x v) :=
        Finset.sum_congr rfl fun k _ =>
          congrArg (quad4 (H := ℝ) (B v)) (hcoord k)
  have hrow (x : E) : rowForm B V x = ∑ k, rowForm B (W k) x := by
    unfold rowForm
    calc
      _ = ∑' v, ∑ k, quad4 (B v) (displacement (W k) x v) :=
        tsum_congr (hquad x)
      _ = ∑ k, ∑' v, quad4 (B v) (displacement (W k) x v) :=
        Summable.tsum_finsetSum
          (f := fun k v => quad4 (B v) (displacement (W k) x v))
          (s := Finset.univ) (fun k _ => hb.at_site (W k) (hW k) x)
  calc
    0 ≤ ∑ k, ∑' x, rowForm B (W k) x :=
      Finset.sum_nonneg fun k _ => h (W k) (hW k)
    _ = ∑' x, ∑ k, rowForm B (W k) x := by
      symm
      exact Summable.tsum_finsetSum
        (f := fun k => rowForm B (W k))
        (s := Finset.univ) (fun k _ => hb.rows (W k) (hW k))
    _ = ∑' x, rowForm B V x := tsum_congr (fun x => (hrow x).symm)

end FourierGaps
