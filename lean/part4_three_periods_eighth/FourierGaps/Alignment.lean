-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FittedStar
public import FourierGaps.LatticeSymmetry
public import FourierGaps.StarAgreement

/-!
# Relabeling fitted stars at the two ends of an edge
Version 1.00. The matching at the initial site identifies the entire next star.
The coordinate change is a symmetry of the full lattice.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

def toAut (U : E4 ≃ₗᵢ[ℝ] E4) (h : ∀ v, U v ∈ D4 ↔ v ∈ D4) : latticeAut :=
  ⟨{ toFun := fun v => ⟨U v.val, (h _).mpr v.property⟩
     invFun := fun v => ⟨U.symm v.val, (h _).mp (by rw [U.apply_symm_apply]; exact v.property)⟩
     left_inv := fun v => Subtype.ext (U.symm_apply_apply v.val)
     right_inv := fun v => Subtype.ext (U.apply_symm_apply v.val)
     map_add' := fun v w => Subtype.ext (map_add U v.val w.val) },
    fun v => U.norm_map v.val⟩

def realizeAut (g : latticeAut) : E4 ≃ₗᵢ[ℝ] E4 := (extend_aut g).choose

theorem realizeAut_apply (g : latticeAut) (v : L) :
    realizeAut g v.val = (g.val v).val := (extend_aut g).choose_spec _

theorem realizeAut_root (g : latticeAut) (r : Root) :
    realizeAut g r.val = (rootAction g r).val :=
  realizeAut_apply g (rootVec r)

namespace FittedStar
variable {X : Config} {θ : ℝ} {i : X.Site} (a : FittedStar X θ i)

theorem align (hs : θ ≤ 1 / 10000000) (r : Root) (b : FittedStar X θ (a.site r)) :
    ∃ g : latticeAut, ∀ t : Root, X.pos (a.adjacent r t) = X.pos (b.site (rootAction g t)) := by
  have ha (s : Root) : ‖(X.pos (a.adjacent r s) - X.pos (a.site r)) -
      a.coarse s.val‖ ≤ 1/1000 := (a.adjacent_error r s).le.trans (by linarith)
  have hb (s : Root) : ‖(X.pos (b.site s) - X.pos (a.site r)) -
      b.coarse s.val‖ ≤ 1/1000 :=
    (b.near (rootVec s) ((root_small _ (rootVec_mem s)).trans (by norm_num))).le.trans (by linarith)
  have he : Set.range (X.pos ∘ a.adjacent r) = Set.range (X.pos ∘ b.site) := by
    rw [Set.range_comp, Set.range_comp, a.adjacent_range hs r b]
  obtain ⟨U, hu, h⟩ := star_agreement _ _ _ _ _ he ha hb
  refine ⟨toAut U hu, fun t => ?_⟩
  obtain ⟨s, hs', he'⟩ := h t
  have ht : rootAction (toAut U hu) t = s := Subtype.ext hs'
  rw [ht]
  exact he'

theorem drift (hθ : 0 < θ) (hs : θ ≤ 1 / 1000000000)
    (r : Root) (b : FittedStar X θ (a.site r)) :
    ∃ g : latticeAut, (∀ t : Root, X.pos (a.adjacent r t) = X.pos (b.site (rootAction g t))) ∧
      ∀ x : E4, ‖b.frame (realizeAut g x) - a.frame x‖ ≤
        24 * (4800 * (X.tolerance θ i + X.tolerance θ (a.site r))) * ‖x‖ := by
  obtain ⟨g, h⟩ := a.align (by linarith) r b
  refine ⟨g, h, ?_⟩
  obtain ⟨hl, hu⟩ := X.tolerance_bounds hθ i
  obtain ⟨hl', hu'⟩ := X.tolerance_bounds hθ (a.site r)
  let δ := 4800 * (X.tolerance θ i + X.tolerance θ (a.site r))
  have hd : 0 ≤ δ := by unfold δ; positivity
  have huδ : δ ≤ 1/1000 := by unfold δ; linarith
  let φ (t : Root) := X.pos (a.site t)
  let ψ (t : Root) := X.pos (a.adjacent r t)
  have hrev : ψ ⟨-r.val, root_neg_mem r.property⟩ = X.pos i := by
    have hneg : rootVec ⟨-r.val, root_neg_mem r.property⟩ = -rootVec r := rfl
    unfold ψ adjacent
    rw [hneg, add_neg_cancel, a.zero]
  have hco (s : Root) (hsr : s.val - r.val ∈ d4Shell 1) :
      ψ ⟨s.val - r.val, hsr⟩ = φ s := by
    have hsub : rootVec ⟨s.val - r.val, hsr⟩ = rootVec s - rootVec r := rfl
    unfold ψ adjacent φ site
    rw [hsub, add_sub_cancel]
  have hp (t : Root) : ‖(φ t - X.pos i) - a.frame t.val‖ ≤ δ :=
    (a.fit t).trans (by unfold δ; linarith)
  have hq (t : Root) : ‖(ψ t - φ r) - ((realizeAut g).trans b.frame) t.val‖ ≤ δ := by
    change ‖(X.pos (a.adjacent r t) - X.pos (a.site r)) - b.frame (realizeAut g t.val)‖ ≤ δ
    rw [h t, realizeAut_root]
    exact (b.fit _).trans (by unfold δ; linarith)
  exact (matched_edge_drift hd huδ r hrev hco hp hq).1

end FittedStar
end FourierGaps
