-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PatchStars
public import FourierGaps.PatchTolerance
public import FourierGaps.PatchMatch
public import FourierGaps.LocalLabels

/-!
# Fitted local coordinates at clear sites
Version 1.00. The matching supplies an initial frame. A second orthogonal fit
bounds the actual root displacements by the local edge strain.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

structure FittedStar (X : Config) (θ : ℝ) (i : X.Site) where
  f : L → X.Site
  coarse : E4 ≃ₗᵢ[ℝ] E4
  frame : E4 ≃ₗᵢ[ℝ] E4
  zero : f 0 = i
  inj : Set.InjOn f {v : L | ‖v.val‖ ≤ 5}
  near : ∀ v : L, ‖v.val‖ ≤ 5 → ‖(X.pos (f v) - X.pos i) - coarse v.val‖ < 2 * θ
  labels : ShortLabel X i (fun r => f (rootVec r))
  fit : ∀ r : Root, ‖(X.pos (f (rootVec r)) - X.pos i) - frame r.val‖ ≤
    4800 * X.tolerance θ i

variable {X : Config} {θ : ℝ} {i : X.Site}

theorem Config.Clear.star (hi : X.Clear θ 5 i) (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) :
    Nonempty (FittedStar X θ i) := by
  obtain ⟨hl, hu⟩ := X.tolerance_bounds hθ i
  obtain ⟨f, O, hz, hinj, he, hc, hp⟩ := local_patch_of_match hθ hs hl (by linarith)
    i (hi.visible (by norm_num)) (X.local_tolerance hθ hs i hi)
  obtain ⟨Q, hQ⟩ := hp.star_fit
  exact ⟨⟨f, O, Q, hz, hinj, he, matched_short_label hs i f O hz hinj he hc,
    fun r => hQ (rootVec r) (rootVec_mem r)⟩⟩

namespace FittedStar
variable (a : FittedStar X θ i)

def site (r : Root) := a.f (rootVec r)

def adjacent (r s : Root) := a.f (rootVec r + rootVec s)

theorem sum_small (r s : Root) : ‖(rootVec r + rootVec s).val‖ ≤ 5 := by
  rw [AddSubgroup.coe_add]
  refine (norm_add_le _ _).trans ?_
  linarith [root_small _ (rootVec_mem r), root_small _ (rootVec_mem s)]

theorem adjacent_error (r s : Root) :
    ‖(X.pos (a.adjacent r s) - X.pos (a.site r)) - a.coarse s.val‖ < 4 * θ := by
  have h₁ := a.near _ (sum_small r s)
  have h₂ := a.near _ ((root_small _ (rootVec_mem r)).trans (by norm_num))
  rw [AddSubgroup.coe_add, map_add] at h₁
  have h := (norm_sub_le _ _).trans_lt (add_lt_add h₁ h₂)
  rw [show 2 * θ + 2 * θ = 4 * θ by ring] at h
  refine lt_of_eq_of_lt (congrArg norm ?_) h
  change (X.pos (a.f (rootVec r + rootVec s)) - X.pos (a.f (rootVec r))) -
      a.coarse (rootVec s).val = _
  abel

theorem adjacent_range (hs : θ ≤ 1 / 10000000) (r : Root)
    (b : FittedStar X θ (a.site r)) :
    Set.range (a.adjacent r) = Set.range b.site := by
  have inj (t u : Root) (h : a.adjacent r t = a.adjacent r u) : t = u := by
    have he : rootVec t = rootVec u :=
      add_left_cancel (a.inj (sum_small r t) (sum_small r u) h)
    exact Subtype.ext (congrArg (fun v : L => v.val) he)
  have hsub : Set.range (a.adjacent r) ⊆ Set.range b.site := by
    rintro _ ⟨s, rfl⟩
    apply (b.labels.2 _).mpr
    have hg := (abs_norm_sub_norm_le _ _).trans_lt (a.adjacent_error r s)
    rw [a.coarse.norm_map, show ‖s.val‖ = Real.sqrt 2 from rootVec_norm s] at hg
    constructor
    · intro h
      rw [h, sub_self, norm_zero] at hg
      have hx : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      linarith [(abs_lt.mp hg).1]
    · rw [dist_comm, dist_eq_norm]
      have hx : Real.sqrt 2 < 29/20 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith [(abs_lt.mp hg).2]
  apply Set.eq_of_subset_of_ncard_le hsub
  · rw [Set.ncard_range_of_injective (show Function.Injective b.site from b.labels.1),
      Set.ncard_range_of_injective (show Function.Injective (a.adjacent r) from fun _ _ => inj _ _)]

end FittedStar
end FourierGaps
