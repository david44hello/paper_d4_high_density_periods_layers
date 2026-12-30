-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.ChartDisplacement
public import FourierGaps.StarBounds
public import FourierGaps.Neighbors

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

private theorem root_match_injective (r s : Root) (x y : E4)
    (hx : ‖x‖ ≤ 1 / 100) (hy : ‖y‖ ≤ 1 / 100)
    (h : r.val + x = s.val + y) : r = s := by
  have hsmall : ‖r.val - s.val‖ ≤ 1 / 100 + 1 / 100 := by
    rw [← add_sub_add_right_eq_sub r.val s.val x, h, add_sub_add_left_eq_sub]
    exact (norm_sub_le y x).trans (add_le_add hy hx)
  obtain ⟨m, hm⟩ := d4_norm_sq_even (r.val - s.val)
    (d4_sub_mem (mem_d4Shell_iff.mp r.property).1
      (mem_d4Shell_iff.mp s.property).1)
  have hm1 : (m : ℝ) < 1 := by
    linarith only [hm, pow_le_pow_left₀ (norm_nonneg (r.val - s.val)) hsmall 2]
  have hm0 : m = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hm1))
  rw [hm0, Nat.cast_zero, mul_zero] at hm
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hm)))

theorem Atlas.root_match {X : Config} {θ : ℝ} (A : Atlas X θ) (hd : X.HalfDensity)
    {i : X.Site} (hi : X.Reliable θ 2 i) (g : latticeAut) :
    (∑ v ∈ roots4, (‖v.val + A.delta i g v‖ ^ 2 - ‖v.val‖ ^ 2) ^ 2) =
      X.strainAt i := by
  have hs : θ ≤ 1 / 10000000 := A.small.trans (by norm_num)
  have links (r : Root) :
      ∃ j : X.Site, (rootVec r).val + A.delta i g (rootVec r) =
        (A.rotation i g).symm (X.pos j - X.pos i) ∧
        ‖A.delta i g (rootVec r)‖ ≤ 1 / 100 := by
    obtain ⟨j, f, e, _, _⟩ :=
      A.reliable_link (R := 2) (by norm_num) hi g (rootVec r)
        (root_small (rootVec r) (rootVec_mem r))
    refine ⟨j, e.actual, ?_⟩
    rw [e.delta_eq, LinearIsometryEquiv.norm_map]
    exact (e.estimates (by norm_num : (1:ℝ) ≤ 2) hi (root_small (rootVec r) (rootVec_mem r))).1
  choose φ hφ hδ using links
  have hinj : Function.Injective φ := by
    intro r s hrs
    have he := hφ r
    rw [hrs, ← hφ s] at he
    exact root_match_injective r s (A.delta i g (rootVec r))
      (A.delta i g (rootVec s)) (hδ r) (hδ s) he
  have hdist (r : Root) :
      ‖(rootVec r).val + A.delta i g (rootVec r)‖ =
        dist (X.pos i) (X.pos (φ r)) := by
    rw [hφ r, LinearIsometryEquiv.norm_map, dist_comm, dist_eq_norm]
  have hnear (r : Root) :
      |dist (X.pos i) (X.pos (φ r)) - Real.sqrt 2| ≤ 1 / 100 := by
    rw [← hdist r, ← rootVec_norm r]
    have he := abs_norm_sub_norm_le
      ((rootVec r).val + A.delta i g (rootVec r)) (rootVec r).val
    rw [add_sub_cancel_left] at he
    exact he.trans (hδ r)
  -- The visible center supplies the nearest star and the gap to all other sites.
  obtain ⟨t, ht, hg⟩ := hi.1.visible (by norm_num)
  obtain ⟨F, hF, _, hfar⟩ := star_distances A.pos hs i t ht hg
  have hlo : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hhi : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hmem (r : Root) : φ r ∈ F := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hnear r)
    have hne : φ r ≠ i := by
      intro he
      rw [he, dist_self] at hl
      linarith only [hl, hlo]
    by_contra hout
    linarith only [hu, hhi, hfar (φ r) hne hout, hs]
  -- The 24 distinct linked occurrences exhaust the nearest star.
  let e : Root ↪ X.Site := ⟨φ, hinj⟩
  have hmap : (d4Shell 1).attach.map e = F := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hj
      exact hmem r
    · exact le_of_eq (by
        rw [hF.1, Finset.card_map, Finset.card_attach, card_d4Shell_one])
  obtain ⟨G, hG, hstrain⟩ := hd.strainAt_attained i
  rw [hstrain, X.nearest_sum_eq i G F hG hF, ← hmap,
    roots4, Finset.sum_map, Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  intro r _
  change (‖(rootVec r).val + A.delta i g (rootVec r)‖ ^ 2 -
      ‖(rootVec r).val‖ ^ 2) ^ 2 =
    (dist (X.pos i) (X.pos (φ r)) ^ 2 - 2) ^ 2
  rw [hdist r, (rootVec_mem r).2]

end FourierGaps
