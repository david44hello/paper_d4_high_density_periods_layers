-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Patch
public import FourierGaps.ClearSites

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

set_option maxHeartbeats 800000 in
theorem local_patch_of_match {X : Config} {θ ε : ℝ}
    (_hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (hε : 0 ≤ ε) (he : ε ≤ 1/50000)
    (i : X.Site) (hi : X.Visible θ i)
    (hb : ∀ j : X.Site, dist (X.pos i) (X.pos j) ≤ 5 →
      ∀ k : X.Site, j ≠ k → dist (X.pos j) (X.pos k) ≤ 3/2 →
        |dist (X.pos j) (X.pos k) ^ 2 - 2| ≤ ε) :
    ∃ (f : L → X.Site) (O : E4 ≃ₗᵢ[ℝ] E4), f 0 = i ∧
      Set.InjOn f {v : L | ‖v.val‖ ≤ 5} ∧
      (∀ v : L, ‖v.val‖ ≤ 5 → ‖(X.pos (f v) - X.pos i) - O v.val‖ < 2 * θ) ∧
      (∀ j, dist (X.pos i) (X.pos j) ≤ 4 → ∃ v : L, ‖v.val‖ ≤ 5 ∧ f v = j) ∧
      Patch (fun v => X.pos (f v) - X.pos i) ε := by
  obtain ⟨t, ht, hg⟩ := hi
  dsimp only [Config.Good, Config.translate] at hg
  obtain ⟨g, A, B, e, hA, hB, hm⟩ := hg
  have hc : originCube.Nonempty := ⟨X.pos i + t, ht⟩
  have hinside (j : X.Site) (hj : dist (X.pos i) (X.pos j) ≤ 4) : j ∈ A := by
    apply hA j
    apply le_of_lt
    rw [Metric.infDist_lt_iff hc]
    refine ⟨X.pos i + t, ht, ?_⟩
    rw [dist_add_right, dist_comm]
    linarith only [hj]
  let a : A := ⟨i, hinside i (by
    rw [dist_self]
    norm_num)⟩
  let p : A → L := fun k => ⟨(e k).val.val, (e k).val.property⟩
  have hp : Function.Injective p := by
    intro j k hjk
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : L => z.val) hjk
  let v : L := p a
  have hmatch (k : A) : dist (X.pos k.val + t) (g (p k).val) < θ := hm k
  have hcenter : dist (X.pos i + t) (g v.val) < θ := hmatch a
  let O : E4 ≃ₗᵢ[ℝ] E4 := g.toRealLinearIsometryEquiv
  have hO (z : E4) : O z = g z - g 0 :=
    IsometryEquiv.toRealLinearIsometryEquiv_apply g z
  have hsub (x y : L) : O (x - y).val = g x.val - g y.val := by
    rw [AddSubgroup.coe_sub, map_sub, hO x.val, hO y.val]
    abel
  -- Subtract the two matching errors to compare displacements.
  have herr (j k : A) :
      ‖(X.pos j.val - X.pos k.val) - O (p j - p k).val‖ < 2 * θ := by
    have hj := hmatch j
    have hk := hmatch k
    have hid : (X.pos j.val - X.pos k.val) - O (p j - p k).val =
        (X.pos j.val + t - g (p j).val) -
          (X.pos k.val + t - g (p k).val) := by
      rw [hsub (p j) (p k)]
      abel
    rw [hid, two_mul]
    rw [dist_eq_norm] at hj hk
    exact (norm_sub_le _ _).trans_lt (add_lt_add hj hk)
  have hlen (j k : A) :
      |dist (X.pos j.val) (X.pos k.val) - ‖(p j - p k).val‖| < 2 * θ := by
    have hh := (abs_norm_sub_norm_le _ _).trans_lt (herr j k)
    rw [O.norm_map] at hh
    rw [dist_eq_norm]
    exact hh
  -- Every reference vertex in the translated radius-five ball is matched.
  let w : L → D4 := fun x => ⟨(v + x).val, (v + x).property⟩
  have hw (x : L) (hx : ‖x.val‖ ≤ 5) : w x ∈ B := by
    apply hB (w x)
    apply le_of_lt
    rw [Metric.infDist_lt_iff hc]
    refine ⟨X.pos i + t, ht, ?_⟩
    have hd : dist (g (w x).val) (g v.val) = ‖x.val‖ := by
      change dist (g (v + x).val) (g v.val) = ‖x.val‖
      rw [dist_eq_norm, ← hsub (v + x) v, O.norm_map, add_sub_cancel_left]
    apply lt_of_le_of_lt (dist_triangle (g (w x).val) (g v.val) (X.pos i + t))
    rw [hd, dist_comm (g v.val) (X.pos i + t)]
    linarith only [hx, hcenter, hs]
  -- Invert the partial matching, using the center outside the ball.
  let b : L → A := fun x =>
    if hx : ‖x.val‖ ≤ 5 then e.symm ⟨w x, hw x hx⟩ else a
  have hpb (x : L) (hx : ‖x.val‖ ≤ 5) : p (b x) = v + x := by
    apply Subtype.ext
    change (e (b x)).val.val = (w x).val
    simp only [b, dite_eq_left hx, e.apply_symm_apply]
  let f : L → X.Site := fun x => (b x).val
  have hz : (0 : L).val = (0 : E4) := rfl
  have hz5 : ‖(0 : L).val‖ ≤ 5 := by
    rw [hz, norm_zero]
    norm_num
  have hzero : f 0 = i := by
    have hba : b 0 = a := hp ((hpb 0 hz5).trans (add_zero v))
    exact congrArg (fun k : A => k.val) hba
  have hinj : Set.InjOn f {x : L | ‖x.val‖ ≤ 5} := by
    intro x hx y hy hxy
    have hbxy : b x = b y := Subtype.ext hxy
    have heq : v + x = v + y :=
      (hpb x hx).symm.trans ((congrArg p hbxy).trans (hpb y hy))
    exact add_left_cancel heq
  have hclose (x : L) (hx : ‖x.val‖ ≤ 5) :
      ‖(X.pos (f x) - X.pos i) - O x.val‖ < 2 * θ := by
    have hd : p (b x) - p a = x := by
      change p (b x) - v = x
      rw [hpb x hx, add_sub_cancel_left]
    have hh := herr (b x) a
    rw [hd] at hh
    exact hh
  have hpair (x y : L) (hx : ‖x.val‖ ≤ 5) (hy : ‖y.val‖ ≤ 5) :
      |dist (X.pos (f x)) (X.pos (f y)) - ‖(x - y).val‖| < 2 * θ := by
    have hd : p (b x) - p (b y) = x - y := by
      rw [hpb x hx, hpb y hy]
      abel
    have hh := hlen (b x) (b y)
    rw [hd] at hh
    exact hh
  refine ⟨f, O, hzero, hinj, hclose, ?_, ?_⟩
  · -- Recover the reference displacement of each nearby occurrence.
    intro j hj
    let k : A := ⟨j, hinside j hj⟩
    let x : L := p k - v
    have hd : |dist (X.pos i) (X.pos j) - ‖x.val‖| < 2 * θ := by
      rw [dist_comm]
      exact hlen k a
    have hx : ‖x.val‖ ≤ 5 := by
      linarith only [(abs_lt.mp hd).1, hj, hs]
    have hbk : b x = k := by
      apply hp
      rw [hpb x hx]
      change v + (p k - v) = p k
      abel
    exact ⟨x, hx, congrArg (fun z : A => z.val) hbk⟩
  · let Y : L → E4 := fun x => X.pos (f x) - X.pos i
    have hY (x y : L) :
        ‖Y x - Y y‖ = dist (X.pos (f x)) (X.pos (f y)) := by
      have hid : Y x - Y y = X.pos (f x) - X.pos (f y) := by
        dsimp only [Y]
        abel
      rw [hid, dist_eq_norm]
    change Patch Y ε
    refine ⟨?_, hε, he, ?_, ?_⟩
    · change X.pos (f 0) - X.pos i = 0
      rw [hzero, sub_self]
    · intro x y hx hy hd
      have hx5 : ‖x.val‖ ≤ 5 := hx.trans (by norm_num)
      have hy5 : ‖y.val‖ ≤ 5 := hy.trans (by norm_num)
      have hnear : dist (X.pos i) (X.pos (f x)) ≤ 5 := by
        have hh := hpair x 0 hx5 hz5
        rw [hzero, sub_zero] at hh
        rw [dist_comm]
        linarith only [(abs_lt.mp hh).2, hx, hs]
      have hne : f x ≠ f y := by
        intro hf
        have hxy : x = y := hinj hx5 hy5 hf
        rw [hxy, sub_self, hz, norm_zero] at hd
        norm_num at hd
      have hshort : ‖(x - y).val‖ ≤ 29 / 20 := by
        nlinarith only [hd, norm_nonneg (x - y).val]
      have hdist : dist (X.pos (f x)) (X.pos (f y)) ≤ 3 / 2 := by
        have hh := hpair x y hx5 hy5
        linarith only [(abs_lt.mp hh).2, hshort, hs]
      rw [hY x y]
      exact hb (f x) hnear (f y) hne hdist
    · intro x y hx hy hd
      have hx5 : ‖x.val‖ ≤ 5 := hx.trans (by norm_num)
      have hy5 : ‖y.val‖ ≤ 5 := hy.trans (by norm_num)
      have hh := hpair x y hx5 hy5
      rw [hd] at hh
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hY x y]
      constructor <;> linarith only [(abs_lt.mp hh).1, (abs_lt.mp hh).2, hs]

end FourierGaps
