-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CompactFrame

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

private theorem frame_span_finrank {b : Frame} (hi : LinearIndependent ℝ b) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range b)) = 3 := by
  rw [finrank_span_eq_card hi, Fintype.card_fin]

theorem frame_span_eq_of_normal {b : Frame} {v : E4}
    (hi : LinearIndependent ℝ b) (hv : ‖v‖ = 1)
    (ho : ∀ i : Fin 3, ⟪v, b i⟫_ℝ = 0) :
    (↑(Submodule.span ℝ (Set.range b)) : Set E4) =
      {x : E4 | ⟪v, x⟫_ℝ = 0} := by
  have hv0 : v ≠ 0 := by
    intro he
    rw [he, norm_zero] at hv
    exact zero_ne_one hv
  let _ : Fact (Module.finrank ℝ E4 = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)⟩
  have hsub : Submodule.span ℝ (Set.range b) ≤
      (Submodule.span ℝ ({v} : Set E4)).orthogonal := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ho i)
  have hdim : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E4)).orthogonal = 3 :=
    Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 3) hv0
  have heq : Submodule.span ℝ (Set.range b) =
      (Submodule.span ℝ ({v} : Set E4)).orthogonal :=
    Submodule.eq_of_le_of_finrank_eq hsub ((frame_span_finrank hi).trans hdim.symm)
  rw [heq]
  exact Set.ext fun x =>
    Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ) (u := v) (v := x)

/-- An independent three-frame in four dimensions spans the hyperplane
orthogonal to a unit normal. -/
theorem frame_normal {b : Frame} (hi : LinearIndependent ℝ b) :
    ∃ v : E4, ‖v‖ = 1 ∧
      (↑(Submodule.span ℝ (Set.range b)) : Set E4) =
        {x : E4 | ⟪v, x⟫_ℝ = 0} := by
  let S : Submodule ℝ E4 := Submodule.span ℝ (Set.range b)
  have hS : Module.finrank ℝ S = 3 := frame_span_finrank hi
  have hE : Module.finrank ℝ E4 = 3 + 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)
  have hd : Module.finrank ℝ S.orthogonal = 1 := by
    apply Submodule.finrank_add_finrank_orthogonal' (K := S) (n := 1)
    rw [hS, hE]
  let e := stdOrthonormalBasis ℝ S.orthogonal
  let j : Fin (Module.finrank ℝ S.orthogonal) := ⟨0, by simp [hd]⟩
  have hv : ‖(e j : E4)‖ = 1 := e.orthonormal.norm_eq_one j
  refine ⟨(e j : E4), hv, frame_span_eq_of_normal hi hv ?_⟩
  intro i
  have hmem : b i ∈ S :=
    Submodule.subset_span (R := ℝ) (s := Set.range b) ⟨i, rfl⟩
  exact Submodule.inner_left_of_mem_orthogonal hmem (e j).property

/-- A limiting unit normal determines the span of an independent limiting frame. -/
theorem frame_normal_limit {b : ℕ → Frame} {B : Frame} {v : ℕ → E4} {w : E4}
    (hb : Tendsto b atTop (𝓝 B)) (hv : Tendsto v atTop (𝓝 w))
    (hi : LinearIndependent ℝ B) (hw : ‖w‖ = 1)
    (ho : ∀ᶠ k in atTop, ∀ i, ⟪v k, b k i⟫_ℝ = 0) :
    (↑(Submodule.span ℝ (Set.range B)) : Set E4) =
      {x : E4 | ⟪w, x⟫_ℝ = 0} := by
  refine frame_span_eq_of_normal hi hw ?_
  intro i
  have hbi : Tendsto (fun k : ℕ => b k i) atTop (𝓝 (B i)) :=
    tendsto_pi_nhds.mp hb i
  have hinner : Tendsto (fun k : ℕ => ⟪v k, b k i⟫_ℝ) atTop
      (𝓝 (⟪w, B i⟫_ℝ)) :=
    hv.inner (𝕜 := ℝ) hbi
  have heq : (fun k : ℕ => ⟪v k, b k i⟫_ℝ) =ᶠ[atTop] (fun _ : ℕ => (0 : ℝ)) :=
    ho.mono fun k hk => hk i
  exact tendsto_nhds_unique_of_eventuallyEq hinner tendsto_const_nhds heq

end FourierGaps
