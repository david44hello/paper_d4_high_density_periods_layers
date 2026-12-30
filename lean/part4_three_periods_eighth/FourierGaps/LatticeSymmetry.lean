-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LocalLabels
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped Classical InnerProductSpace

set_option autoImplicit false

-- Write composition multiplicatively while retaining the ambient type L ≃+ L.
local instance : Group (L ≃+ L) :=
  inferInstanceAs (Group (Multiplicative (AddAut L)))

def latticeAut : Subgroup (L ≃+ L) where
  carrier := {g | ∀ v, ‖(g v).val‖ = ‖v.val‖}
  one_mem' := by
    intro v
    rfl
  mul_mem' := by
    intro g h hg hh v
    change ‖(g (h v)).val‖ = ‖v.val‖
    exact (hg (h v)).trans (hh v)
  inv_mem' := by
    intro g hg v
    change ‖(g.symm v).val‖ = ‖v.val‖
    have hv := hg (g.symm v)
    rw [g.apply_symm_apply v] at hv
    exact hv.symm

theorem latticeAut_norm (g : latticeAut) :
    ∀ v : L, ‖(g.val v).val‖ = ‖v.val‖ :=
  g.property

private theorem latticeAut_inner (g : latticeAut) (v w : L) :
    ⟪(g.val v).val, (g.val w).val⟫_ℝ = ⟪v.val, w.val⟫_ℝ := by
  have hd := latticeAut_norm g (v - w)
  rw [map_sub g.val v w] at hd
  change ‖(g.val v).val - (g.val w).val‖ = ‖v.val - w.val‖ at hd
  have hs : ‖(g.val v).val - (g.val w).val‖ ^ 2 = ‖v.val - w.val‖ ^ 2 := by
    rw [hd]
  rw [norm_sub_sq_real, norm_sub_sq_real, latticeAut_norm g v,
    latticeAut_norm g w] at hs
  linarith only [hs]

def rootAction (g : latticeAut) (r : d4Shell 1) : d4Shell 1 :=
  ⟨(g.val (rootVec r)).val, by
    rw [mem_d4Shell_iff]
    refine ⟨(g.val (rootVec r)).property, ?_⟩
    rw [latticeAut_norm g (rootVec r)]
    exact ((mem_d4Shell_iff (m := 1)).mp r.property).2⟩

private theorem rootAction_inner (g : latticeAut) (r s : d4Shell 1) :
    ⟪(rootAction g r).val, (rootAction g s).val⟫_ℝ =
      ⟪r.val, s.val⟫_ℝ :=
  latticeAut_inner g (rootVec r) (rootVec s)

private theorem agree_on_lattice (g : latticeAut) (O : E4 ≃ₗᵢ[ℝ] E4)
    (hO : ∀ r : d4Shell 1, O r.val = (rootAction g r).val) (v : L) :
    O v.val = (g.val v).val := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by
    simp [finrank_euclideanSpace]
  let B : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank linearIndependent_d4BasisVec hcard
  have htest (i : Fin 4) :
      ⟪O v.val - (g.val v).val, O (d4BasisVec i)⟫_ℝ = 0 := by
    have hi : O (d4BasisVec i) =
        (g.val (rootVec (d4BasisRoot i))).val :=
      hO (d4BasisRoot i)
    rw [inner_sub_left, O.inner_map_map, hi]
    exact sub_eq_zero.mpr
      (latticeAut_inner g v (rootVec (d4BasisRoot i))).symm
  have hall (y : E4) : ⟪O v.val - (g.val v).val, y⟫_ℝ = 0 := by
    rw [← O.apply_symm_apply y, ← B.sum_repr (O.symm y), map_sum, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : B i = d4BasisVec i := by simp [B]
    rw [map_smul, inner_smul_right, hi, htest i, mul_zero]
  exact sub_eq_zero.mp
    (inner_self_eq_zero.mp (hall (O v.val - (g.val v).val)))

theorem extend_aut (g : latticeAut) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ v : L, O v.val = (g.val v).val := by
  obtain ⟨O, hO⟩ :=
    linearIsometry_of_root_isometry (rootAction g) (rootAction_inner g)
  exact ⟨O, agree_on_lattice g O hO⟩

theorem rootAction_injective : Function.Injective rootAction := by
  intro g h hgh
  obtain ⟨O, hO⟩ := extend_aut g
  have hh : ∀ r : d4Shell 1, O r.val = (rootAction h r).val := by
    intro r
    rw [← congrFun hgh r]
    exact hO (rootVec r)
  apply Subtype.ext
  apply AddEquiv.ext
  intro v
  apply Subtype.ext
  exact (hO v).symm.trans (agree_on_lattice h O hh v)

instance latticeAut_finite : Finite latticeAut :=
  Finite.of_injective rootAction rootAction_injective

end FourierGaps
