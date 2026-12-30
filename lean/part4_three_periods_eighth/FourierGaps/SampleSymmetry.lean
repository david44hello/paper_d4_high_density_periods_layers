-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

variable {X : Config} {θ : ℝ} (A : Atlas X θ) (P : Presentation X)

private def samplePerm (s : latticeAut) : Equiv.Perm (Sample P) :=
  Equiv.prodCongr (Equiv.refl (Fin P.size)) (Equiv.mulRight s)

private theorem sample_obs_aut (s : latticeAut) (p : Sample P) (v : L) :
    A.obs P p (s.val v) = realizeAut s (A.obs P (samplePerm P s p) v) := by
  have h : A.obs P (samplePerm P s p) v =
      (realizeAut s).symm (A.obs P p (s.val v)) :=
    Atlas.delta_relabel (A := A) (P.label (p.1, 0)) p.2 s v
  rw [h, (realizeAut s).apply_symm_apply]

private theorem sample_gramTrace (x y : L) :
    gramTrace (A.field P) x y =
      ∑ p : Sample P, ⟪Atlas.amplitude P θ • A.obs P p x,
        Atlas.amplitude P θ • A.obs P p y⟫_ℝ := by
  simp only [gramTrace, PiLp.inner_apply, Atlas.field,
    PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_comm

theorem Atlas.trace_symmetry : TraceSymmetry (A.field P) := by
  intro e he x y
  let s : latticeAut := ⟨e, he⟩
  change gramTrace (A.field P) (s.val x) (s.val y) =
    gramTrace (A.field P) x y
  rw [sample_gramTrace A P (s.val x) (s.val y), sample_gramTrace A P x y]
  refine Finset.sum_equiv (samplePerm P s) (fun _ => by simp) ?_
  intro p _
  rw [sample_obs_aut A P s p x, sample_obs_aut A P s p y]
  simp only [real_inner_smul_left, inner_smul_right, (realizeAut s).inner_map_map]

theorem Atlas.changeSq_aut (s : latticeAut) (v : L) :
    A.changeSq P (s.val v) = A.changeSq P v := by
  unfold Atlas.changeSq expectation
  apply congrArg (fun z : ℝ => (Fintype.card (Sample P) : ℝ)⁻¹ * z)
  refine Finset.sum_equiv (samplePerm P s) (fun _ => by simp) ?_
  intro p _
  rw [latticeAut_norm s v, ← realizeAut_apply s v, sample_obs_aut A P s p v,
    ← map_add (realizeAut s), (realizeAut s).norm_map]

theorem Atlas.data_roots : ∀ r ∈ D4Roots, (A.data P).z r = (A.data P).root := by
  have hroot : (plusEnd 1).val ∈ D4Roots := by
    have h : (plusEnd 0 - minusEnd 1).val = (plusEnd 1).val := by
      change (plusEnd 0).val - (minusEnd 1).val = (plusEnd 1).val
      rw [plusEnd_val 0, minusEnd_val 1, plusEnd_val 1]
      abel
    rw [← h]
    exact (cell_roots 0 1 (by decide)).2.1
  intro r hr
  let x : L := ⟨r, hr.1⟩
  obtain ⟨e, he, hx⟩ := root_transitive (plusEnd 1) x hroot hr
  change A.changeSq P (latticePoint x.val) = A.changeSq P (plusEnd 1)
  rw [latticePoint_coe x, ← hx]
  exact A.changeSq_aut P ⟨e, he⟩ (plusEnd 1)

theorem Atlas.data_symmetry : D4SignedInvariant (A.data P).z := by
  intro v hv σ s hs
  obtain ⟨e, he, hcoord⟩ := signed_aut σ s hs
  let x : L := ⟨v, hv⟩
  have hi : WithLp.toLp 2 (fun i => s i * v (σ i)) = (e x).val := by
    ext i
    exact (hcoord x i).symm
  rw [hi]
  change A.changeSq P (latticePoint (e x).val) = A.changeSq P (latticePoint x.val)
  rw [latticePoint_coe (e x), latticePoint_coe x]
  exact A.changeSq_aut P ⟨e, he⟩ x

end FourierGaps
