-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ChartDisplacement

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ : ℝ} {A : Atlas X θ}

theorem realizeAut_mul (g h : latticeAut) (x : E4) :
    realizeAut (g * h) x = realizeAut g (realizeAut h x) := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by
    simp [finrank_euclideanSpace]
  let B : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank linearIndependent_d4BasisVec hcard
  have hB (k : Fin 4) :
      realizeAut (g * h) (B k) = realizeAut g (realizeAut h (B k)) := by
    have hk : B k = d4BasisVec k := by simp [B]
    rw [hk]
    let v : L := rootVec (d4BasisRoot k)
    change realizeAut (g * h) v.val = realizeAut g (realizeAut h v.val)
    rw [realizeAut_apply (g * h) v, realizeAut_apply h v]
    exact (realizeAut_apply g (h.val v)).symm
  rw [← B.sum_repr x]
  simp only [map_sum, map_smul, hB]

theorem Atlas.Link.relabel {v : L} {i j : X.Site} {g h : latticeAut}
    (e : A.Link v i g j h) (s : latticeAut) :
    A.Link (s.val.symm v) i (g * s) j (h * s) := by
  have haxes (k : X.Site) (f : latticeAut) (w : L) :
      A.axes k (f * s) w = A.axes k f (s.val w) := rfl
  refine ⟨e.source, e.target, ?_, ?_, fun w => ?_⟩
  · rw [haxes i g, s.val.apply_symm_apply v]
    exact e.forward
  · rw [haxes j h, map_neg s.val, s.val.apply_symm_apply v]
    exact e.backward
  · rw [haxes j h, haxes i g, ← latticeAut_norm s w]
    exact e.close (s.val w)

theorem Atlas.delta_relabel (i : X.Site) (g s : latticeAut) (v : L) :
    A.delta i (g * s) v = (realizeAut s).symm (A.delta i g (s.val v)) := by
  by_cases hex : ∃ j f, A.Link (s.val v) i g j f
  · obtain ⟨j, f, e⟩ := hex
    have e' := e.relabel s
    rw [s.val.symm_apply_apply v] at e'
    have haxes : A.axes i (g * s) v = A.axes i g (s.val v) := rfl
    have hrot (x : E4) :
        A.rotation i (g * s) x = A.rotation i g (realizeAut s x) :=
      congrArg (A.frame i) (realizeAut_mul g s x)
    rw [e'.delta_eq, e.delta_eq, haxes]
    apply (A.rotation i (g * s)).injective
    rw [(A.rotation i (g * s)).apply_symm_apply, hrot,
      (realizeAut s).apply_symm_apply, (A.rotation i g).apply_symm_apply]
  · have hn : ¬ ∃ j f, A.Link v i (g * s) j f := by
      rintro ⟨j, f, e⟩
      have e' := e.relabel (s⁻¹)
      change A.Link (s.val v) i (g * s * s⁻¹) j (f * s⁻¹) at e'
      rw [mul_assoc g s s⁻¹, mul_inv_cancel s, mul_one g] at e'
      exact hex ⟨j, f * s⁻¹, e'⟩
    unfold Atlas.delta
    rw [dite_eq_right hn, dite_eq_right hex, map_zero]

end FourierGaps
