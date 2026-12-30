-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open scoped InnerProductSpace Classical

theorem shift_extension {E H I : Type} [AddCommGroup E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : I → E → H)
    (h : ∀ i j x y z, ⟪V i (x + z), V j (y + z)⟫_ℝ = ⟪V i x, V j y⟫_ℝ) :
    ∃ T : E → H ≃ₗᵢ[ℝ] H, (∀ x y u, T (x + y) u = T x (T y u)) ∧
      ∀ i x z, T z (V i x) = V i (x + z) := by
  -- Adjoin every vector in the orthogonal complement as a constant family.
  let K : Submodule ℝ H :=
    Submodule.span ℝ (Set.range (fun p : I × E => V p.1 p.2))
  have hK (i : I) (x : E) : V i x ∈ K := by
    apply Submodule.subset_span
    exact ⟨(i, x), rfl⟩
  let J : Type := Sum I ↥(Kᗮ)
  let W : J → E → H :=
    Sum.elim V (fun (u : ↥(Kᗮ)) (_ : E) => (u : H))
  have hW : ∀ (i j : J) (x y z : E),
      ⟪W i (x + z), W j (y + z)⟫_ℝ = ⟪W i x, W j y⟫_ℝ := by
    rintro (i | u) (j | v) x y z
    · exact h i j x y z
    · exact (Submodule.inner_right_of_mem_orthogonal
        (hK i (x + z)) v.property).trans
        (Submodule.inner_right_of_mem_orthogonal (hK i x) v.property).symm
    · exact (Submodule.inner_left_of_mem_orthogonal
        (hK j (y + z)) u.property).trans
        (Submodule.inner_left_of_mem_orthogonal (hK j y) u.property).symm
    · rfl
  -- Evaluate finitely supported coefficients against each translated family.
  let F : E → ((J × E) →₀ ℝ) →ₗ[ℝ] H :=
    fun z => Finsupp.linearCombination ℝ
      (fun p : J × E => W p.1 (p.2 + z))
  have hsingle (z : E) (i : J) (x : E) :
      F z (Finsupp.single (i, x) 1) = W i (x + z) := by
    simp only [F, Finsupp.linearCombination_single, one_smul]
  -- A vector orthogonal to the range belongs to the added constant family.
  have hd (z : E) : DenseRange (F z) := by
    have hm (i : J) (x : E) : W i x ∈ LinearMap.range (F z) := by
      refine ⟨Finsupp.single (i, x - z) 1, ?_⟩
      rw [hsingle, sub_add_cancel]
    have hle : K ≤ LinearMap.range (F z) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      exact hm (Sum.inl p.1) p.2
    change Dense (↑(LinearMap.range (F z)) : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff]
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    have huK : u ∈ Kᗮ := Submodule.orthogonal_le hle hu
    have hur : u ∈ LinearMap.range (F z) :=
      hm (Sum.inr ⟨u, huK⟩) 0
    exact inner_self_eq_zero.mp
      (Submodule.inner_right_of_mem_orthogonal hur hu)
  -- Gram invariance gives equal norms for all finite linear combinations.
  have hn (z : E) (c : (J × E) →₀ ℝ) : ‖F z c‖ = ‖F 0 c‖ := by
    simp only [norm_eq_sqrt_real_inner, F, Finsupp.linearCombination_apply,
      Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hW]
  -- Extend the identity on coefficients through the two dense evaluation maps.
  let e := LinearEquiv.refl ℝ ((J × E) →₀ ℝ)
  let T : E → H ≃ₗᵢ[ℝ] H :=
    fun z => LinearEquiv.extendOfIsometry e (F 0) (F z)
      (hd 0) (hd z) (hn z)
  have hTF (z : E) (c : (J × E) →₀ ℝ) : T z (F 0 c) = F z c :=
    LinearEquiv.extendOfIsometry_eq e (F 0) (F z)
      (hd 0) (hd z) (hn z) c
  have hTW (z : E) (i : J) (x : E) :
      T z (W i x) = W i (x + z) := by
    simpa only [hsingle, add_zero] using hTF z (Finsupp.single (i, x) 1)
  refine ⟨T, ?_, fun i x z => hTW z (Sum.inl i) x⟩
  -- Prove the group law on the dense range and pass to its closure.
  intro x y u
  refine (hd 0).induction_on
    (p := fun v : H => T (x + y) v = T x (T y v)) u ?_ ?_
  · exact isClosed_eq (T (x + y)).continuous
      ((T x).continuous.comp (T y).continuous)
  · intro c
    rw [hTF (x + y) c, hTF y c, add_comm x y]
    simp only [F, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul, hTW, add_assoc]

end FourierGaps
