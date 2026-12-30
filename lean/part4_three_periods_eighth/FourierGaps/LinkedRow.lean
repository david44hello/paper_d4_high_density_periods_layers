-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LinkSum
public import FourierGaps.VisibleCover
public import FourierGaps.LostMass
public import FourierGaps.VisibleDecay
public import FourierGaps.BadPairEnergy
public import FourierGaps.Normalization

/-!
# Comparison with complete signed rows
Version 1.00. Linked interactions cancel exactly. An unmatched visible interaction
implies failure at every sufficiently large radius, which pays for its kernel weight.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ T : ℝ}

def Atlas.linked (A : Atlas X θ) (T : ℝ) (i : X.Site) (g : latticeAut) (v : L) :=
  fStar T (v.val + A.delta i g v)

theorem Atlas.linked_sum (A : Atlas X θ) (ht : T₀ ≤ T) (i : X.Site) (g : latticeAut) :
    Summable (A.linked T i g) := by
  obtain ⟨C,hC,h⟩ := uniform_derivatives 0 0
  refine Summable.of_norm_bounded (summable_decay.mul_left (C * 2 ^ 8)) (fun v => ?_)
  let y := v.val + A.delta i g v
  have hy : 1 + ‖v.val‖ ≤ 2 * (1 + ‖y‖) := by
    have hu := norm_sub_le y (A.delta i g v)
    rw [show y - A.delta i g v = v.val from add_sub_cancel_right _ _] at hu
    linarith only [hu, A.delta_bound i g v, norm_nonneg y]
  have he := h T ht y y (by linarith only [norm_nonneg y]) 0 le_rfl
  rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at he
  refine he.trans ?_
  rw [decayWeight, decayWeight, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 8) hC.le

def Config.visibleTerm (X : Config) (θ T : ℝ) (i j : X.Site) : ℝ :=
  fStar T (X.pos j - X.pos i) - X.badInteraction θ T i j

theorem Config.visibleTerm_sum (P : Presentation X) (θ : ℝ) (ht : T₀ ≤ T) (i : X.Site) :
    Summable (X.visibleTerm θ T i) := by
  have hp := T0_pos.trans_le ht
  have h := summable_row P (fStarSchwartz T hp) (fStarSchwartz_apply T hp) (X.pos i)
  refine Summable.of_norm_bounded h.norm fun j => ?_
  unfold Config.visibleTerm Config.badInteraction
  split
  · rw [sub_self, norm_zero]
    exact norm_nonneg _
  · rw [sub_zero]

theorem linked_rows :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ {X : Config} {θ : ℝ} (A : Atlas X θ)
      (_P : Presentation X) (i : X.Site) (g : latticeAut),
      |(∑' v, A.linked T i g v) - ∑' j, X.visibleTerm θ T i j| ≤ C * lostMass X θ i := by
  obtain ⟨K,hK,hcost⟩ := lostMass_cost
  obtain ⟨B,hB,hvis⟩ := visible_decay
  let W := ∑' v : L, decayWeight v.val
  have hW : 0 ≤ W := tsum_nonneg fun _ => (decay_pos _).le
  refine ⟨K * (W+B), by positivity, ?_⟩
  intro T ht X θ A P i g
  let m := lostMass X θ i
  have hm : 0 ≤ m := lostMass_nonneg X θ i
  let w (j : X.Site) := if X.Visible θ j then decayWeight (X.pos j - X.pos i) else 0
  obtain ⟨hw,hw'⟩ := hvis (X := X) A.pos (A.small.trans (by norm_num)) i
  let r (v : L) (j : X.Site) := ∃ f, A.Link v i g j f
  have hc := hcost T ht (θ := θ) i
  refine (paired_tsum (A.linked T i g) (X.visibleTerm θ T i) r
    (A.linked_sum ht i g) (Config.visibleTerm_sum P θ ht i) ?_ ?_ ?_
    (fun v => K * m * decayWeight v.val) (fun j => K * m * w j)
    (summable_decay.mul_left _) (hw.mul_left _) ?_ ?_ ?_ ?_).trans ?_
  rotate_right
  · rw [tsum_mul_left, tsum_mul_left, ← mul_add]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hw' W) (by positivity : 0 ≤ K*m)).trans_eq
      (by unfold W m; ring)
  · rintro v j k ⟨f,hf⟩ ⟨h,hh⟩
    exact (hf.unique hh).1
  · rintro v u j ⟨f,hf⟩ ⟨h,hh⟩
    exact Atlas.link_inj hf hh
  · rintro v j ⟨f,he⟩
    have hgood : ¬ (¬ X.Visible θ i ∨ ¬ X.Visible θ j) := by
      exact not_or.mpr ⟨not_not.mpr he.source, not_not.mpr he.target⟩
    rw [Atlas.linked, Config.visibleTerm, Config.badInteraction, ite_eq_right hgood, sub_zero]
    apply fStar_radial
    rw [he.actual, LinearIsometryEquiv.norm_map]
  · exact fun v => mul_nonneg (by positivity) (decay_pos _).le
  · intro j
    apply mul_nonneg (by positivity)
    unfold w
    split
    · exact (decay_pos _).le
    · exact le_rfl
  · intro v hv
    have hn : ¬ ∃ j f, A.Link v i g j f := hv
    rw [Atlas.linked, Atlas.delta, dite_eq_right hn, add_zero]
    apply hc v.val
    intro R hr hvR h
    obtain ⟨j,f,e,_,_⟩ := A.reliable_link (by linarith only [hr] : 1 ≤ R) h g v
      (by linarith only [hvR])
    exact hv ⟨j,f,e⟩
  · intro j hj
    unfold Config.visibleTerm Config.badInteraction
    split
    · rw [sub_self, abs_zero]
      apply mul_nonneg (by positivity)
      unfold w
      split
      · exact (decay_pos _).le
      · exact le_rfl
    · rename_i h
      have hv : X.Visible θ j := by tauto
      rw [sub_zero, show w j = decayWeight (X.pos j - X.pos i) from ite_eq_left hv]
      apply hc _
      intro R hr hvR hi
      obtain ⟨v,f,_,he⟩ := A.link_cover hr hi g j hv (by rwa [dist_eq_norm])
      exact hj ⟨v,f,he⟩

end FourierGaps
