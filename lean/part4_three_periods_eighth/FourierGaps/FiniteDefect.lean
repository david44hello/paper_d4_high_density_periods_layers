-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Defects

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open MeasureTheory
open scoped Classical

namespace Config

/-- Two choices of the 24 nearest occurrences give the same strain sum.
Every occurrence in one difference is tied with every occurrence in the other. -/
theorem nearest_sum_eq (X : Config) (i : X.Site) (F G : Finset X.Site)
    (hF : X.nearest i F) (hG : X.nearest i G) :
    (∑ j ∈ F, (dist (X.pos i) (X.pos j) ^ 2 - 2) ^ 2) =
      ∑ j ∈ G, (dist (X.pos i) (X.pos j) ^ 2 - 2) ^ 2 := by
  let w : X.Site → ℝ := fun j => (dist (X.pos i) (X.pos j) ^ 2 - 2) ^ 2
  have hIF : F ∩ G ⊆ F :=
    fun _ hj => (Finset.mem_inter.mp hj).1
  have hIG : F ∩ G ⊆ G :=
    fun _ hj => (Finset.mem_inter.mp hj).2
  have hFdiff : F \ (F ∩ G) = F \ G := by
    ext j
    by_cases hj : j ∈ F <;> simp [hj]
  have hGdiff : G \ (F ∩ G) = G \ F := by
    ext j
    by_cases hj : j ∈ G <;> simp [hj]
  have hcard : (F \ G).card = (G \ F).card := by
    rw [← hFdiff, ← hGdiff, Finset.card_sdiff_of_subset hIF,
      Finset.card_sdiff_of_subset hIG, hF.1, hG.1]
  let e : ↥(F \ G : Finset X.Site) ≃ ↥(G \ F : Finset X.Site) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, hcard])
  have hdiff : (∑ j ∈ F \ G, w j) = ∑ k ∈ G \ F, w k := by
    refine Finset.sum_bij (fun j hj => (e ⟨j, hj⟩).val) ?_ ?_ ?_ ?_
    · intro j hj
      exact (e ⟨j, hj⟩).property
    · intro j hj k hk heq
      have he : e ⟨j, hj⟩ = e ⟨k, hk⟩ := Subtype.ext heq
      exact congrArg Subtype.val (e.injective he)
    · intro k hk
      obtain ⟨j, hj⟩ := e.surjective ⟨k, hk⟩
      exact ⟨j.val, j.property, congrArg Subtype.val hj⟩
    · intro j hj
      let k : X.Site := (e ⟨j, hj⟩).val
      have hk : k ∈ G \ F := (e ⟨j, hj⟩).property
      obtain ⟨hjF, hjG⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨hkG, hkF⟩ := Finset.mem_sdiff.mp hk
      have hji : j ≠ i := fun h => hF.2.1 (h ▸ hjF)
      have hki : k ≠ i := fun h => hG.2.1 (h ▸ hkG)
      have hdist : dist (X.pos i) (X.pos j) = dist (X.pos i) (X.pos k) :=
        le_antisymm (hF.2.2 j hjF k hkF hki) (hG.2.2 k hkG j hjG hji)
      exact congrArg (fun d : ℝ => (d ^ 2 - 2) ^ 2) hdist
  change (∑ j ∈ F, w j) = ∑ j ∈ G, w j
  rw [← Finset.sum_sdiff hIF, ← Finset.sum_sdiff hIG, hFdiff, hGdiff, hdiff]

/-- Any actual choice of the 24 nearest occurrences realizes the supremum,
including when there are ties at the last distance. -/
theorem strainAt_eq_sum (X : Config) (i : X.Site) (F : Finset X.Site)
    (hF : X.nearest i F) :
    X.strainAt i = ∑ j ∈ F, (dist (X.pos i) (X.pos j) ^ 2 - 2) ^ 2 := by
  unfold strainAt
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨F, hF, rfl⟩
  · rintro s ⟨G, hG, hs⟩
    exact le_of_eq (hs.trans (X.nearest_sum_eq i G F hG hF))

/-- If there is no choice of 24 nearest occurrences, the real supremum
is the supremum of the empty set and hence zero. -/
theorem strainAt_nonneg (X : Config) (i : X.Site) : 0 ≤ X.strainAt i := by
  by_cases h : ∃ F : Finset X.Site, X.nearest i F
  · obtain ⟨F, hF⟩ := h
    rw [X.strainAt_eq_sum i F hF]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  · have hnone : ∀ F : Finset X.Site, ¬ X.nearest i F :=
      fun F hF => h ⟨F, hF⟩
    simp [strainAt, hnone, Real.sSup_empty]

theorem strain_nonneg (X : Config) (θ : ℝ) : 0 ≤ X.strain θ := by
  unfold strain
  split
  · refine mul_nonneg (by norm_num) ?_
    apply tsum_nonneg
    intro i
    split
    · exact X.strainAt_nonneg i
    · exact le_rfl
  · exact le_rfl

theorem defect_nonneg (X : Config) (θ : ℝ) : 0 ≤ X.defect θ := by
  unfold defect
  split
  · exact le_rfl
  · exact add_nonneg zero_le_one (sq_nonneg _)

end Config

namespace Presentation

variable {X : Config}

/-- Averaging a pointwise nonnegative statistic preserves nonnegativity. -/
theorem mean_nonneg (P : Presentation X) (stat : Config → ℝ)
    (hstat : ∀ Y : Config, 0 ≤ stat Y) : 0 ≤ P.mean stat := by
  unfold mean
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ?_
  apply integral_nonneg
  intro t
  exact hstat (X.translate t)

theorem strain_nonneg (P : Presentation X) (θ : ℝ) : 0 ≤ P.strain θ := by
  unfold strain
  exact P.mean_nonneg (fun Y : Config => Y.strain θ)
    (fun Y => Y.strain_nonneg θ)

theorem badMass_nonneg (P : Presentation X) (θ : ℝ) : 0 ≤ P.badMass θ := by
  unfold badMass
  exact P.mean_nonneg (fun Y : Config => Y.defect θ)
    (fun Y => Y.defect_nonneg θ)

end Presentation

end FourierGaps
