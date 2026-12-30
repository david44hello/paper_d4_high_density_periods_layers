-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Star

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

theorem approx_star {X : Config} {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (i : X.Site) (t : E4) (ht : X.pos i + t ∈ originCube) (hg : (X.translate t).Good θ) :
    ∃ (O : E4 ≃ₗᵢ[ℝ] E4) (φ : ↥(d4Shell 1) → X.Site),
      Function.Injective φ ∧ (∀ r, φ r ≠ i) ∧
      (∀ r, ‖(X.pos (φ r) - X.pos i) - O r.val‖ < 2 * θ) ∧
      (∀ j : X.Site, j ≠ i → j ∉ Set.range φ → 2 - 2 * θ ≤ dist (X.pos i) (X.pos j)) := by
  dsimp only [Config.Good, Config.translate] at hg
  obtain ⟨g, A, B, e, hA, hB, he⟩ := hg
  have hc : originCube.Nonempty := ⟨X.pos i + t, ht⟩
  have hinside (j : X.Site) (hj : dist (X.pos i) (X.pos j) < 2) : j ∈ A := by
    apply hA j
    apply le_of_lt
    rw [Metric.infDist_lt_iff hc]
    refine ⟨X.pos i + t, ht, ?_⟩
    rw [dist_add_right, dist_comm]
    linarith only [hj]
  let a : A := ⟨i, hinside i (by
    rw [dist_self]
    norm_num)⟩
  let v : A → E4 := fun k => (e k).val.val
  have hv (k : A) : v k ∈ D4 := (e k).val.property
  have hcenter : dist (X.pos i + t) (g (v a)) < θ := he a
  let d : A → E4 := fun k => v k - v a
  have hd : Function.Injective d := by
    intro j k hjk
    change v j - v a = v k - v a at hjk
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact sub_left_inj.mp hjk
  have hd0 : d a = 0 := sub_self (v a)
  let O : E4 ≃ₗᵢ[ℝ] E4 := g.toRealLinearIsometryEquiv
  have hO (z : E4) : O z = g z - g 0 :=
    IsometryEquiv.toRealLinearIsometryEquiv_apply g z
  have hsub (x y : E4) : O (x - y) = g x - g y := by
    rw [map_sub, hO x, hO y]
    abel
  have herr (k : A) : ‖(X.pos k.val - X.pos i) - O (d k)‖ < 2 * θ := by
    have hx : dist (X.pos k.val + t) (g (v k)) < θ := he k
    have hy := hcenter
    have hdk : O (d k) = g (v k) - g (v a) := hsub (v k) (v a)
    have hid : (X.pos k.val - X.pos i) - O (d k) =
        (X.pos k.val + t - g (v k)) - (X.pos i + t - g (v a)) := by
      rw [hdk]
      abel
    rw [hid, two_mul]
    rw [dist_eq_norm] at hx hy
    exact (norm_sub_le _ _).trans_lt (add_lt_add hx hy)
  have hsq (r : ↥(d4Shell 1)) : ‖r.val‖ ^ 2 = 2 := by
    simpa using ((mem_d4Shell_iff (m := 1)).mp r.property).2
  have hwD (r : ↥(d4Shell 1)) : v a + r.val ∈ D4 := by
    have hneg : -r.val ∈ D4 :=
      ((mem_d4Shell_iff (m := 1)).mp (root_neg_mem r.property)).1
    simpa only [sub_neg_eq_add] using d4_sub_mem (hv a) hneg
  let w : ↥(d4Shell 1) → D4 := fun r => ⟨v a + r.val, hwD r⟩
  -- Every reference root neighbor belongs to the matched reference set.
  have hw (r : ↥(d4Shell 1)) : w r ∈ B := by
    apply hB (w r)
    apply le_of_lt
    rw [Metric.infDist_lt_iff hc]
    refine ⟨X.pos i + t, ht, ?_⟩
    have hdist : dist (g (w r).val) (g (v a)) = ‖r.val‖ := by
      rw [dist_eq_norm, ← hsub (w r).val (v a), O.norm_map]
      change ‖v a + r.val - v a‖ = ‖r.val‖
      rw [add_sub_cancel_left]
    have hroot : ‖r.val‖ < 2 := by
      nlinarith only [hsq r, norm_nonneg r.val]
    apply lt_of_le_of_lt (dist_triangle (g (w r).val) (g (v a)) (X.pos i + t))
    rw [hdist, dist_comm (g (v a)) (X.pos i + t)]
    linarith only [hroot, hcenter, hs]
  -- Invert the matching on the reference neighbors to obtain actual occurrences.
  let b : ↥(d4Shell 1) → A := fun r => e.symm ⟨w r, hw r⟩
  have hb (r : ↥(d4Shell 1)) : d (b r) = r.val := by
    change (e (e.symm ⟨w r, hw r⟩)).val.val - v a = r.val
    rw [e.apply_symm_apply]
    change v a + r.val - v a = r.val
    rw [add_sub_cancel_left]
  let φ : ↥(d4Shell 1) → X.Site := fun r => (b r).val
  refine ⟨O, φ, ?_, ?_, ?_, ?_⟩
  · intro r s hrs
    have hbs : b r = b s := Subtype.ext hrs
    apply Subtype.ext
    exact (hb r).symm.trans ((congrArg d hbs).trans (hb s))
  · intro r hri
    have hba : b r = a := Subtype.ext hri
    have hz : r.val = 0 :=
      (hb r).symm.trans ((congrArg d hba).trans hd0)
    have hr := hsq r
    rw [hz, norm_zero] at hr
    norm_num at hr
  · intro r
    have h := herr (b r)
    rw [hb r] at h
    exact h
  · intro j hji hout
    by_contra hfar
    have hnear : dist (X.pos i) (X.pos j) < 2 - 2 * θ :=
      lt_of_not_ge hfar
    let c : A := ⟨j, hinside j (by linarith only [hnear, hθ])⟩
    have hne : d c ≠ 0 := by
      intro hz
      have hca : c = a := hd (hz.trans hd0.symm)
      exact hji (congrArg (fun k : A => k.val) hca)
    have hshort : ‖d c‖ < 2 := by
      have htri :=
        norm_add_le (O (d c) - (X.pos c.val - X.pos i)) (X.pos c.val - X.pos i)
      rw [sub_add_cancel, norm_sub_rev (O (d c)) (X.pos c.val - X.pos i),
        O.norm_map] at htri
      have hclose : ‖X.pos c.val - X.pos i‖ < 2 - 2 * θ := by
        rw [← dist_eq_norm, dist_comm]
        exact hnear
      linarith only [htri, herr c, hclose]
    -- A nonzero lattice difference of norm less than two is a root.
    have hmem : d c ∈ D4 := d4_sub_mem (hv c) (hv a)
    obtain ⟨m, hm⟩ := d4_norm_sq_even (d c) hmem
    have hp : 0 < ‖d c‖ := norm_pos_iff.mpr hne
    have hmp : (0 : ℝ) < (m : ℝ) := by
      linarith only [hm, pow_pos hp 2]
    have hml : (m : ℝ) < 2 := by
      nlinarith only [hm, hp, hshort]
    have hm0 : 0 < m := by exact_mod_cast hmp
    have hm2 : m < 2 := by exact_mod_cast hml
    have hm1 : m = 1 := by omega
    rw [hm1] at hm
    have hroot : d c ∈ d4Shell 1 := mem_d4Shell_iff.mpr ⟨hmem, hm⟩
    let r : ↥(d4Shell 1) := ⟨d c, hroot⟩
    have hbc : b r = c := by
      apply hd
      exact hb r
    exact hout ⟨r, congrArg (fun k : A => k.val) hbc⟩

end FourierGaps
