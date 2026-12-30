-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Mordell
public import FourierGaps.AcuteFrame
public import FourierGaps.DualGeneration
public import FourierGaps.DualHalf
public import FourierGaps.RigidDual

/-!
# Equality in the four-dimensional lattice bound
Version 1.00. The dual minimum forces every reduced coordinate of a lift to be
a half-integer. Its three lifted vectors and the normal give the checkerboard basis.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

theorem section_triangle {b : Basis4} (hb : LinearIndependent ℝ b)
    (hm : MinLength (orbit4 b) 1) (hv : vol4 b = 1/2)
    {y : E4} (hy : y ∈ dual4 b) (hy' : ‖y‖ ^ 2 = 2) :
    ∃ (d : Basis4) (u : Frame), Same4 b d ∧ LayerFrame.Same (fullTail d) u ∧
      Triangular u ∧ |⟪y,d 0⟫_ℝ| = 1 ∧ ∀ i, ⟪y,u i⟫_ℝ = 0 := by
  obtain ⟨d,he,hd,hp,hs⟩ := extremal_section hb hm hv hy hy'
  have hsub := fullTail_orbit d
  rw [he.2] at hsub
  have hmin : MinLength (Set.range (shift (fullTail d))) 1 :=
    ⟨one_pos, fun x hx => hm.2 x (hsub hx)⟩
  have hi := (section_det (he.indep hb) hd).1
  obtain ⟨c,hc,hc',hu,hv',hg⟩ := extremal_three hi hmin hs.le
  obtain ⟨u,hu',ht⟩ := acute_frame hc' hu hg hv'
  have h := hc.trans hu'
  refine ⟨d,u,he,h,ht,hp, fun i => ?_⟩
  have hi' := LayerFrame.mem u i
  rw [h.2] at hi'
  obtain ⟨n,hn⟩ := hi'
  rw [← hn]
  simp [shift, inner_sum, real_inner_smul_right, hd.1]

/-- Equality determines the physical lattice directly by identifying its dual basis. -/
theorem hermite_equality {b : Basis4} (hb : LinearIndependent ℝ b)
    (hm : MinLength (orbit4 b) 1) (hv : vol4 b ≤ 1/2) :
    vol4 b = 1/2 ∧ ∃ U : E4 ≃ₗᵢ[ℝ] E4, dual4 b = U '' D4 := by
  obtain ⟨hv',y,hy,hs,hy'⟩ := extremal_four hb hm hv
  obtain ⟨d,u,hd,hu,ht,h₀,h⟩ := section_triangle hb hm hv' hy hy'
  rw [← hd.dual] at hs
  have hm' := halfLift_mem hu ht h hy' h₀ hs
  obtain ⟨hg,hq,hq'⟩ := halfLift_gram ht h hy'
  obtain ⟨U,h₁,h₂,h₃,h₄⟩ := dual_gram_isometry hy' hg hq
  have he : U ∘ d4BasisVec = ![halfLift u y 0, -halfLift u y 1, y, halfLift u y 2] := by
    funext i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  refine ⟨hv',U,?_⟩
  rw [← hd.dual, dual_generation (hd.indep hb) hu h₀ h hm' hq', ← he, orbit4_congr, d4_orbit]

theorem rigid_of_dual {X : Config} (hinj : Function.Injective X.pos)
    {b : Basis4} (hb : LinearIndependent ℝ b) (hm : MinLength (orbit4 b) 1)
    (hv : vol4 b ≤ 1/2) {a : E4} (h : Set.range X.pos = (fun z => a + z) '' dual4 b) :
    X.Rigid := by
  obtain ⟨_,U,hu⟩ := hermite_equality hb hm hv
  rw [hu, Set.image_image] at h
  exact rigid_of_orbit hinj a U h

end FourierGaps
