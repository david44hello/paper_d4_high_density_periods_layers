-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

/-- Local finiteness separates a center from all sites at other positions. -/
private theorem separatingRadius (X : Config) (x : E4) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : X.Site, X.pos i ≠ x → r ≤ dist (X.pos i) x := by
  let s : Set X.Site := {i | ‖X.pos i‖ < ‖x‖ + 1 ∧ X.pos i ≠ x}
  have hs : s.Finite :=
    (X.finite (‖x‖ + 1)).subset fun _ hi => hi.1
  have hx : x ∈ (X.pos '' s)ᶜ := by
    rintro ⟨i, hi, hix⟩
    exact hi.2 hix
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (hs.image X.pos).isClosed.isOpen_compl x hx
  refine ⟨min 1 r, lt_min zero_lt_one hr, ?_⟩
  intro i hix
  apply le_of_not_gt
  intro hd
  have hd₁ : dist (X.pos i) x < 1 :=
    lt_of_lt_of_le hd (min_le_left 1 r)
  have hdr : dist (X.pos i) x < r :=
    lt_of_lt_of_le hd (min_le_right 1 r)
  have hi : ‖X.pos i‖ < ‖x‖ + 1 := by
    calc
      ‖X.pos i‖ ≤ dist (X.pos i) x + ‖x‖ := by
        simpa only [dist_zero_right] using dist_triangle (X.pos i) x (0 : E4)
      _ < 1 + ‖x‖ := add_lt_add_of_lt_of_le hd₁ le_rfl
      _ = ‖x‖ + 1 := add_comm _ _
  have hb : X.pos i ∈ Metric.ball x r := Metric.mem_ball.mpr hdr
  exact (hball hb) ⟨i, ⟨hi, hix⟩, rfl⟩

/-- A continuous compactly supported tent of height one at its center. -/
private theorem compactTent (x : E4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : E4 → ℝ, Continuous f ∧ HasCompactSupport f ∧ f x = 1 ∧
      ∀ y : E4, δ ≤ dist y x → f y = 0 := by
  let f : E4 → ℝ := fun y => max (δ - dist y x) 0 / δ
  have hf : Continuous f := by
    have hd : Continuous (fun y : E4 => dist y x) :=
      continuous_id.dist continuous_const
    have hsub : Continuous (fun y : E4 => δ - dist y x) :=
      continuous_const.sub hd
    have hmax : Continuous (fun y : E4 => max (δ - dist y x) 0) :=
      hsub.max continuous_const
    exact hmax.div_const δ
  have hone : f x = 1 := by
    change max (δ - dist x x) 0 / δ = 1
    rw [dist_self, sub_zero, max_eq_left hδ.le, div_self hδ.ne']
  have hzero (y : E4) (hy : δ ≤ dist y x) : f y = 0 := by
    change max (δ - dist y x) 0 / δ = 0
    rw [max_eq_right (sub_nonpos.mpr hy), zero_div]
  have hs : Function.support f ⊆ Metric.closedBall x δ := by
    intro y hy
    change f y ≠ 0 at hy
    apply Metric.mem_closedBall.mpr
    exact le_of_not_gt fun hlt => hy (hzero y hlt.le)
  have hc : HasCompactSupport f := by
    have hK : IsCompact (Metric.closedBall x δ) :=
      isCompact_closedBall x δ
    change IsCompact (closure (Function.support f))
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal hs hK.isClosed)
  exact ⟨f, hf, hc, hone, hzero⟩

/-- Each position has only finitely many occurrences. -/
private theorem finiteSiteFiber (X : Config) (x : E4) :
    {i : X.Site | X.pos i = x}.Finite := by
  refine (X.finite (‖x‖ + 1)).subset ?_
  intro i hi
  change X.pos i = x at hi
  change ‖X.pos i‖ < ‖x‖ + 1
  rw [hi]
  exact lt_add_of_pos_right _ zero_lt_one

/-- A test equal to one on the fiber and zero elsewhere counts its occurrences. -/
private theorem testSumFiber (X : Config) (x : E4)
    [Fintype {i : X.Site // X.pos i = x}]
    (f : E4 → ℝ) (hone : f x = 1)
    (hzero : ∀ i : X.Site, X.pos i ≠ x → f (X.pos i) = 0) :
    (∑' i : X.Site, f (X.pos i)) =
      (Fintype.card {i : X.Site // X.pos i = x} : ℝ) := by
  let v : {i : X.Site // X.pos i = x} ↪ X.Site :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let s : Finset X.Site := Finset.univ.map v
  have hmem (i : X.Site) : i ∈ s ↔ X.pos i = x := by
    constructor
    · intro hi
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
      rw [← hj]
      exact j.property
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  calc
    (∑' i : X.Site, f (X.pos i)) = ∑ i ∈ s, f (X.pos i) := by
      apply tsum_eq_sum
      intro i hi
      exact hzero i fun hix => hi ((hmem i).mpr hix)
    _ = ∑ _i ∈ s, (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [(hmem i).mp hi, hone]
    _ = (Fintype.card {i : X.Site // X.pos i = x} : ℝ) := by
      simp [s]

theorem sameTestSums {X Y : Config}
    (h : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      (∑' i : X.Site, f (X.pos i)) = ∑' j : Y.Site, f (Y.pos j)) :
    ∃ e : X.Site ≃ Y.Site, ∀ i, Y.pos (e i) = X.pos i := by
  have hfiber (x : E4) :
      Nonempty ({i : X.Site // X.pos i = x} ≃
        {j : Y.Site // Y.pos j = x}) := by
    obtain ⟨r, hr, hX⟩ := separatingRadius X x
    obtain ⟨s, hs, hY⟩ := separatingRadius Y x
    obtain ⟨f, hf, hc, hone, hzero⟩ :=
      compactTent x (min r s) (lt_min hr hs)
    have hzeroX (i : X.Site) (hi : X.pos i ≠ x) :
        f (X.pos i) = 0 :=
      hzero (X.pos i) (le_trans (min_le_left r s) (hX i hi))
    have hzeroY (j : Y.Site) (hj : Y.pos j ≠ x) :
        f (Y.pos j) = 0 :=
      hzero (Y.pos j) (le_trans (min_le_right r s) (hY j hj))
    let _ : Fintype {i : X.Site // X.pos i = x} :=
      (finiteSiteFiber X x).fintype
    let _ : Fintype {j : Y.Site // Y.pos j = x} :=
      (finiteSiteFiber Y x).fintype
    have ht := h f hf hc
    rw [testSumFiber X x f hone hzeroX,
      testSumFiber Y x f hone hzeroY] at ht
    have hcard : Fintype.card {i : X.Site // X.pos i = x} =
        Fintype.card {j : Y.Site // Y.pos j = x} := by
      exact_mod_cast ht
    exact ⟨Fintype.equivOfCardEq hcard⟩
  let e (x : E4) :
      {i : X.Site // X.pos i = x} ≃ {j : Y.Site // Y.pos j = x} :=
    Classical.choice (hfiber x)
  refine ⟨(Equiv.sigmaFiberEquiv X.pos).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv Y.pos)), ?_⟩
  intro i
  exact (e (X.pos i) ⟨i, rfl⟩).property

end FourierGaps
