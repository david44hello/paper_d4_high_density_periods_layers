-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ChartDisplacement

/-!
# Overlap of reliable coordinate systems
Version 1.00. Three matches from the same initial site are compatible without
requiring an inverse theorem for a piecewise affine extension.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Atlas
open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ R : ℝ} {A : Atlas X θ} {i j k : X.Site}
    {g h f : latticeAut} {v w : L}

theorem Link.estimates (e : A.Link v i g j h) (hr : 1 ≤ R)
    (hi : X.Reliable θ R i) (hv : ‖v.val‖ ≤ R) :
    ‖X.pos j - X.pos i - A.axes i g v‖ ≤ 1/100 ∧
    (∀ u : L, ‖A.axes j h u - A.axes i g u‖ ≤ 1/100 * ‖u.val‖) ∧
    ∀ u : L, ‖u.val‖ ≤ R → ‖A.axes j h u - A.axes i g u‖ ≤ 1/100 := by
  obtain ⟨j', h', e', hp, hq⟩ := A.reliable_link hr hi g v hv
  obtain ⟨rfl, rfl⟩ := e.unique e'
  let d := X.radiusError θ (40 * R) i
  have hd : 0 ≤ d := (X.radiusError_bounds A.pos _ _).1
  have hs : 10 ^ 12 * d * R ^ 2 ≤ 1 := hi.2
  have hR := zero_lt_one.trans_le hr
  have h₀ : 0 ≤ d * R ^ 2 := by positivity
  have h₁ : 2 * 10 ^ 7 * d * R ≤ (1 : ℝ)/100 := by
    linarith [mul_le_mul_of_nonneg_left (show R ≤ R ^ 2 by nlinarith) hd]
  refine ⟨hp.trans (by linarith), fun u => (hq u).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)), fun u hu => (hq u).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * 10 ^ 7 * d * R)).trans
    (by linarith)

theorem Link.compatible (e : A.Link v i g j h) (e' : A.Link (v+w) i g k f)
    (hr : 1 ≤ R) (hi : X.Reliable θ R i)
    (hv : ‖v.val‖ ≤ R) (hw : ‖w.val‖ ≤ R) (hvw : ‖(v+w).val‖ ≤ R) :
    A.Link w j h k f := by
  obtain ⟨hp,hq,hs⟩ := e.estimates hr hi hv
  obtain ⟨hp',hq',hs'⟩ := e'.estimates hr hi hvw
  have h₁ : ‖X.pos k - X.pos j - A.axes i g w‖ ≤ 1 / 50 := by
    rw [A.axes_add] at hp'
    have he : X.pos k - X.pos j - A.axes i g w =
        X.pos k - X.pos i - (A.axes i g v + A.axes i g w) -
        (X.pos j - X.pos i - A.axes i g v) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add hp' hp).trans_eq (by norm_num))
  refine ⟨e.target, e'.target, ?_, ?_, fun u => ?_⟩
  · rw [show X.pos k - X.pos j - A.axes j h w =
        X.pos k - X.pos j - A.axes i g w - (A.axes j h w - A.axes i g w) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ (hs w hw)).trans (by norm_num))
  · have hn : A.axes k f (-w) = -A.axes k f w := by
      rw [axes, map_neg, AddSubgroup.coe_neg, map_neg]
      rfl
    rw [hn, show X.pos j - X.pos k - -A.axes k f w =
        A.axes k f w - A.axes i g w - (X.pos k - X.pos j - A.axes i g w) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add (hs' w hw) h₁).trans (by norm_num))
  · have htri := norm_sub_le_norm_sub_add_norm_sub (A.axes k f u) (A.axes i g u) (A.axes j h u)
    rw [norm_sub_rev (A.axes i g u)] at htri
    linarith [hq u, hq' u, norm_nonneg u.val]

theorem Link.increment (e : A.Link v i g j h) (e' : A.Link (v+w) i g k f)
    (hr : 1 ≤ R) (hi : X.Reliable θ R i)
    (hv : ‖v.val‖ ≤ R) (hw : ‖w.val‖ ≤ R) (hvw : ‖(v+w).val‖ ≤ R) :
    w.val + (A.delta i g (v+w) - A.delta i g v) =
      (A.rotation i g).symm (A.rotation j h (w.val + A.delta j h w)) := by
  have ha := (e.compatible e' hr hi hv hw hvw).actual
  rw [ha, LinearIsometryEquiv.apply_symm_apply,
    show X.pos k - X.pos j = (X.pos k - X.pos i) - (X.pos j - X.pos i) by abel,
    map_sub, ← e'.actual, ← e.actual, AddSubgroup.coe_add]
  abel

end FourierGaps.Atlas
