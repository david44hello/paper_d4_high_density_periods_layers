-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Selection
public import Layers.Examples

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open FourierTransform
open scoped SchwartzMap Matrix

section Geometry
variable {b : Frame2} (R : ReducedBasis2 (DualLattice2 b))

theorem unique_lines (hx : 1 / 2 < ‖R.v‖ ^ 2) (hxy : ‖R.v‖ ^ 2 < ‖R.w‖ ^ 2)
    (hyz : ‖R.w‖ ^ 2 < ‖R.v - R.w‖ ^ 2) :
    (‖R.v‖ ^ 2 < 1 → UniqueLine b R.v) ∧
    (‖R.w‖ ^ 2 < 1 → UniqueLine b R.w) ∧
    (‖R.v - R.w‖ ^ 2 < 1 → UniqueLine b (R.v - R.w)) := by
  have hneg {a : E2} (ha : a ∈ DualLattice2 b) : -a ∈ DualLattice2 b := by
    intro n
    obtain ⟨k,hk⟩ := ha n
    exact ⟨-k,by rw [inner_neg_left,hk,Int.cast_neg]⟩
  have aux {v : E2} (hv : v ∈ DualLattice2 b) (h1 : ‖v‖ ^ 2 < 1)
      (hp : (‖v‖ ^ 2 = ‖R.v‖ ^ 2 → R.v = v) ∧ (‖v‖ ^ 2 = ‖R.w‖ ^ 2 → R.w = v) ∧
        (‖v‖ ^ 2 = ‖R.v - R.w‖ ^ 2 → R.v - R.w = v)) : UniqueLine b v := by
    intro a ha hsq
    constructor
    · intro ham
      have hv1 : ‖a‖ < 1 := by nlinarith
      rcases short_vectors_in_reduced R hx ham ha hv1 with h | h | h | h | h | h
      · exact .inl (h.trans (hp.1 (by rw [← hsq,h])))
      · exact .inr (h.trans (congrArg Neg.neg (hp.1 (by rw [← hsq,h,norm_neg]))))
      · exact .inl (h.trans (hp.2.1 (by rw [← hsq,h])))
      · exact .inr (h.trans (congrArg Neg.neg (hp.2.1 (by rw [← hsq,h,norm_neg]))))
      · have he := hp.2.2 (by rw [← hsq,h,norm_sub_rev])
        exact .inr (by rw [← he,h,neg_sub])
      · have he := hp.2.2 (by rw [← hsq,h,norm_neg,norm_sub_rev])
        exact .inl (by rw [← he,h,neg_sub])
    · rintro (rfl|rfl)
      · exact hv
      · exact hneg hv
  have mem (n : Fin 2 → ℤ) : shift2 ![R.v,R.w] n ∈ DualLattice2 b :=
    R.gen.subset ⟨n,rfl⟩
  refine ⟨fun h => aux ?_ h ?_,fun h => aux ?_ h ?_,fun h => aux ?_ h ?_⟩
  · simpa [shift2] using mem ![1,0]
  · exact ⟨fun _ => rfl, fun e => (ne_of_lt hxy e).elim, fun e => (ne_of_lt (hxy.trans hyz) e).elim⟩
  · simpa [shift2] using mem ![0,1]
  · exact ⟨fun e => (ne_of_lt hxy e.symm).elim,fun _ => rfl,fun e => (ne_of_lt hyz e).elim⟩
  · simpa [shift2,sub_eq_add_neg] using mem ![1,-1]
  · exact ⟨fun e => (ne_of_lt (hxy.trans hyz) e.symm).elim,fun e => (ne_of_lt hyz e.symm).elim,fun _ => rfl⟩

end Geometry

variable {X : Config} {D : PlanarLayerDecomp X} {i : D.Layer}

abbrev samePositions (D : PlanarLayerDecomp X) (i : D.Layer) (j : Chosen D i) :=
  D.transverse j.val

/-- All three gaps and the pointwise loss, before taking any diffraction limits.
The third gap is imposed only for a positive gap radius. -/
structure MarkSystem {P : Type} (pos : P → E2) (x y z p : ℝ) where
  U : Marks.Signs → P → Marks.Mat
  V : Marks.Signs → P → Marks.Mat
  W : Marks.Signs → P → Marks.Mat
  uUnit : ∀ b j, U b j ∈ Matrix.unitaryGroup (Fin 2) ℂ
  vUnit : ∀ b j, V b j ∈ Matrix.unitaryGroup (Fin 2) ℂ
  wUnit : ∀ b j, W b j ∈ Matrix.unitaryGroup (Fin 2) ℂ
  uGap : ∀ b, SiteMarkGap pos x (U b)
  vGap : ∀ b, SiteMarkGap pos y (V b)
  wGap : z < 1 → ∀ b, SiteMarkGap pos z (W b)
  loss : ∀ j, (∑ b, Marks.hsSq (U b j * (V b j)ᴴ - W b j)) /
    (Fintype.card Marks.Signs : ℝ) ≤ p

theorem lines_selected (hH : Horizontal) (hX : Exact X) (hA : Areas D 2)
    (hx : Exclusive D i)
    (T : Chosen D i → E2 ≃ₗᵢ[ℝ] E2)
    (hT : ∀ j, Lattice2 (D.basis j.val) = T j '' Lattice2 (D.basis i))
    {v : E2} (hu : UniqueLine (D.basis i) v) (hv : ‖v‖ ^ 2 < 1)
    {φ : 𝓢(E2, ℂ)} (ht : Test (‖v‖ ^ 2) φ) :
    Summable (fun j : Chosen D i => (𝓕 φ) (D.transverse j.val)) ∧
    Marks.ScalarIdentities (fun j : Chosen D i => D.offset j.val)
      (fun j => T j v) (fun j => (𝓕 φ) (D.transverse j.val)) := by
  refine ⟨((hH hX D hA φ).1.subtype _),?_⟩
  apply Marks.ScalarIdentities.of_occurrences (fun j => DualLattice2 (D.basis j.val))
    (d := ‖v‖ ^ 2) (fun j => by rw [(T j).norm_map])
  · intro j a ha he
    exact unique_transport (hT j) hu a ha (by simpa using he)
  · intro a ha he
    exact selected_sum hH hX hA hx ha (by nlinarith) (by rwa [he])

theorem marks_selected (hH : Horizontal) (hX : Exact X) (hA : Areas D 2)
    (hx : Exclusive D i) (R : ReducedBasis2 (DualLattice2 (D.basis i)))
    (hv : 1 / 2 < ‖R.v‖ ^ 2) (hxy : ‖R.v‖ ^ 2 < ‖R.w‖ ^ 2)
    (hyz : ‖R.w‖ ^ 2 < ‖R.v - R.w‖ ^ 2) (hy : ‖R.w‖ ^ 2 < 1)
    (F : Marks.Frames) (p : ℝ)
    (he : ∀ (T : E2 ≃ₗᵢ[ℝ] E2) (x : E2),
      (∑ b, Marks.hsSq (F.U x (T R.v) b * (F.V x (T R.w) b)ᴴ -
        F.W x (T R.v - T R.w) b)) / (Fintype.card Marks.Signs : ℝ) ≤ p) :
    Nonempty (MarkSystem (samePositions D i) (‖R.v‖ ^ 2) (‖R.w‖ ^ 2) (‖R.v - R.w‖ ^ 2) p) := by
  choose T hT using fun j : Chosen D i => j.property
  have hv0 := norm_pos_iff.mp R.v_pos
  have hw0 : R.w ≠ 0 := by intro h; simp [h] at hxy; nlinarith
  have hd0 : R.v - R.w ≠ 0 := by intro h; simp [h] at hyz; nlinarith
  obtain ⟨hu,hv',hw⟩ := unique_lines R hv hxy hyz
  refine ⟨⟨(fun b j => F.U (D.offset j.val) (T j R.v) b),
    (fun b j => F.V (D.offset j.val) (T j R.w) b),
    (fun b j => F.W (D.offset j.val) (T j (R.v - R.w)) b),
    fun _ _ => F.U_unitary _ _ _,fun _ _ => F.V_unitary _ _ _,
    fun _ _ => F.W_unitary _ _ _,?_,?_,?_,?_⟩⟩
  · intro b φ ht
    obtain ⟨hs,hi⟩ := lines_selected hH hX hA hx T hT (hu (hxy.trans hy)) (hxy.trans hy) ht
    exact F.U_hasSum_zero (fun j => by simp [hv0]) hs hi b
  · intro b φ ht
    obtain ⟨hs,hi⟩ := lines_selected hH hX hA hx T hT (hv' hy) hy ht
    exact F.V_hasSum_zero (fun j => by simp [hw0]) hs hi b
  · intro hz b φ ht
    obtain ⟨hs,hi⟩ := lines_selected hH hX hA hx T hT (hw hz) hz ht
    exact F.W_hasSum_zero (fun j h => hd0 ((T j).map_eq_zero_iff.mp h)) hs hi b
  · intro j
    simpa only [map_sub] using he (T j) (D.offset j.val)

end Layers
