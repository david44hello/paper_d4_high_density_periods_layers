-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.RootFace

/-!
# Labeling a short star
Version 1.00. A local matching through radius five labels exactly the occurrences
other than the center within distance three halves.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

abbrev Root := ↥(d4Shell 1)

def rootVec (r : Root) : L := ⟨r.val, (mem_d4Shell_iff.mp r.property).1⟩

theorem rootVec_mem (r : Root) : (rootVec r).val ∈ D4Roots := by
  exact coe_d4Shell_one_eq_D4Roots ▸ Finset.mem_coe.mpr r.property

theorem rootVec_norm (r : Root) : ‖(rootVec r).val‖ = Real.sqrt 2 := by
  have h := (rootVec_mem r).2
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

variable {X : Config}

def ShortLabel (X : Config) (i : X.Site) (φ : Root → X.Site) : Prop :=
  Function.Injective φ ∧
    ∀ j, j ∈ Set.range φ ↔ j ≠ i ∧ dist (X.pos i) (X.pos j) ≤ 3 / 2

theorem matched_short_label {θ : ℝ} (hs : θ ≤ 1 / 10000000)
    (i : X.Site) (f : L → X.Site) (O : E4 ≃ₗᵢ[ℝ] E4)
    (hz : f 0 = i) (hi : Set.InjOn f {v : L | ‖v.val‖ ≤ 5})
    (he : ∀ v : L, ‖v.val‖ ≤ 5 → ‖(X.pos (f v) - X.pos i) - O v.val‖ < 2 * θ)
    (hc : ∀ j, dist (X.pos i) (X.pos j) ≤ 4 → ∃ v : L, ‖v.val‖ ≤ 5 ∧ f v = j) :
    ShortLabel X i (fun r => f (rootVec r)) := by
  have h5 (r : Root) : ‖(rootVec r).val‖ ≤ 5 :=
    (root_small _ (rootVec_mem r)).trans (by norm_num)
  have hnorm (v : L) (hv : ‖v.val‖ ≤ 5) :
      |dist (X.pos i) (X.pos (f v)) - ‖v.val‖| < 2 * θ := by
    have h := (abs_norm_sub_norm_le _ _).trans_lt (he v hv)
    rw [O.norm_map] at h
    rwa [dist_comm, dist_eq_norm]
  refine ⟨?_, ?_⟩
  · intro r s hrs
    exact Subtype.ext (congrArg (fun v : L => v.val) (hi (h5 r) (h5 s) hrs))
  intro j
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      have h0 := hi (h5 r) (show ‖(0:L).val‖ ≤ 5 by simp) (h.trans hz.symm)
      have hr := (rootVec_mem r).2
      rw [h0] at hr
      norm_num at hr
    · have hr := hnorm _ (h5 r)
      rw [rootVec_norm] at hr
      have hh : Real.sqrt 2 < 29 / 20 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith [(abs_lt.mp hr).2]
  · rintro ⟨hne, hd⟩
    obtain ⟨v, hv, rfl⟩ := hc j (hd.trans (by norm_num))
    have hv0 : v.val ≠ 0 := fun h => hne ((congrArg f (show v = 0 from Subtype.ext h)).trans hz)
    have hv2 : ‖v.val‖ < 2 := by linarith [(abs_lt.mp (hnorm v hv)).1]
    obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property
    have hm1 : m = 1 := by
      have hl : (0 : ℝ) < (m : ℝ) := by linarith [pow_pos (norm_pos_iff.mpr hv0) 2]
      have hu : (m : ℝ) < 2 := by nlinarith [norm_nonneg v.val]
      have hl' : 0 < m := by exact_mod_cast hl
      have hu' : m < 2 := by exact_mod_cast hu
      omega
    subst m
    exact ⟨⟨v.val, mem_d4Shell_iff.mpr ⟨v.property, hm⟩⟩, rfl⟩

end FourierGaps
