-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Walk

/-!
# Reversible recentering
Version 1.00. Accuracy at both ends of a displacement gives a symmetric relation.
Uniform separation turns it into a partial bijection.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

namespace Atlas
variable {X : Config} {θ : ℝ}
variable (A : Atlas X θ)

structure Link (v : L) (i : X.Site) (g : latticeAut) (j : X.Site) (h : latticeAut) : Prop where
  source : X.Visible θ i
  target : X.Visible θ j
  forward : ‖X.pos j - X.pos i - A.axes i g v‖ ≤ 1 / 10
  backward : ‖X.pos i - X.pos j - A.axes j h (-v)‖ ≤ 1 / 10
  close : ∀ w : L, ‖A.axes j h w - A.axes i g w‖ ≤ (1 / 10) * ‖w.val‖

variable {A} {v : L} {i j k : X.Site} {g h f : latticeAut}

theorem Link.reverse (e : A.Link v i g j h) : A.Link (-v) j h i g := by
  refine ⟨e.target, e.source, e.backward, by rw [neg_neg]; exact e.forward, fun w => ?_⟩
  rw [norm_sub_rev]
  exact e.close w

theorem Link.unique (e : A.Link v i g j h) (e' : A.Link v i g k f) : j = k ∧ h = f := by
  have hj : j = k := by
    by_contra he
    have hlo := visible_separated A.pos (A.small.trans (by norm_num)) e.target k (Ne.symm he)
    rw [dist_eq_norm] at hlo
    have heq : X.pos j - X.pos k =
        X.pos j - X.pos i - A.axes i g v - (X.pos k - X.pos i - A.axes i g v) := by abel
    rw [heq] at hlo
    linarith [(norm_sub_le _ _).trans (add_le_add e.forward e'.forward)]
  subst k
  refine ⟨rfl, rootAction_injective ?_⟩
  funext r
  let w := rootVec r
  have hd : ‖A.axes j h w - A.axes j f w‖ ≤ 1 / 5 * ‖w.val‖ := by
    have hr := norm_sub_le_norm_sub_add_norm_sub (A.axes j h w) (A.axes i g w) (A.axes j f w)
    rw [norm_sub_rev (A.axes i g w)] at hr
    exact hr.trans ((add_le_add (e.close w) (e'.close w)).trans_eq (by ring))
  rw [axes, axes, ← map_sub, LinearIsometryEquiv.norm_map] at hd
  obtain ⟨m, hm⟩ := d4_norm_sq_even _ (d4_sub_mem (h.val w).property (f.val w).property)
  have hsmall : ‖(h.val w).val - (f.val w).val‖ ≤ 1/5 * 2 :=
    hd.trans (mul_le_mul_of_nonneg_left (root_small w (rootVec_mem r)) (by norm_num))
  have hm' : (m : ℝ) < 1 := by
    nlinarith [norm_nonneg ((h.val w).val - (f.val w).val)]
  have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hm'))
  have ha : ‖(h.val w).val - (f.val w).val‖ ^ 2 = 0 := by simpa only [hm0, Nat.cast_zero, mul_zero] using hm
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ha)))

end Atlas
end FourierGaps
