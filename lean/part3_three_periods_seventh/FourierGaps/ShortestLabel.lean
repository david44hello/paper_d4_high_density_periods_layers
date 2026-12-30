-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coherence
public import FourierGaps.Reciprocal
public import FourierGaps.CoherentPhase
public import FourierGaps.ModeIsolation
public import FourierGaps.HalfPeriod
public import FourierGaps.Mordell
public import FourierGaps.HermiteThree

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Line
open scoped InnerProductSpace Classical

namespace Progression

private theorem shortest_in_spectrum {v : E4} {b : Frame} (hb : NormalFrame v b) :
    ∃ x ∈ spectrum3 v b, MinLength (spectrum3 v b) ‖x‖ ∧
      ‖x‖ ^ 6 ≤ 2 / covol b ^ 2 := by
  let c : Frame := reciprocal v b
  obtain ⟨hc, hvol, hrange, _⟩ := reciprocal_frame hb
  have hi : LinearIndependent ℝ c := hc.2.1
  -- The full dual lattice supplies a positive separation for the labels.
  obtain ⟨z, _, hz⟩ := basis_dual_minimum hb.independent
  have hsep (m : Fin 3 → ℤ) (hm : m ≠ 0) : ‖z‖ ≤ ‖shift c m‖ := by
    have hmem : shift c m ∈ spectrum3 v b := by
      rw [← hrange]
      exact ⟨m, rfl⟩
    apply hz.2 (shift c m) (spectrum3_dual hmem)
    intro he
    apply hm
    apply PeriodOrbits.shift_injective c hi
    rw [he]
    simp [shift]
  let S : Set E4 := {x | x ∈ Set.range (shift c) ∧ x ≠ 0 ∧ ‖x‖ ≤ ‖c 0‖}
  have hS : S.Finite := by
    refine (LayerFrame.separated_finite hz.1 hsep ‖c 0‖).subset ?_
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.2
  have hne : S.Nonempty :=
    ⟨c 0, LayerFrame.mem c 0, hi.ne_zero 0, le_rfl⟩
  obtain ⟨x, hx, hmin⟩ :=
    Set.exists_min_image S (fun y : E4 => ‖y‖) hS hne
  have hm : MinLength (Set.range (shift c)) ‖x‖ := by
    refine ⟨norm_pos_iff.mpr hx.2.1, ?_⟩
    intro y hy hy0
    rcases le_total ‖y‖ ‖c 0‖ with h | h
    · exact hmin y ⟨hy, hy0, h⟩
    · exact hx.2.2.trans h
  rw [← hrange]
  refine ⟨x, hx.1, hm, ?_⟩
  rw [div_eq_mul_inv, ← inv_pow, ← hvol]
  exact hermite_three hi hm

private theorem shortest_cutoff {t r : ℝ} (ht : 1 ≤ t) (ht' : t < 4)
    (h : 2 * t * r ^ 6 ≤ 1) : r ^ 2 < 1 - t / 8 := by
  have hgap : 1 < 2 * t * (1 - t / 8) ^ 3 := by
    have h₁ : 0 ≤ t - 1 := sub_nonneg.mpr ht
    have h₄ : 0 < 4 - t := sub_pos.mpr ht'
    apply sub_pos.mp
    calc
      0 < (4 - t) * (116 + (t - 1) * ((2 * t - 19) ^ 2 + 11)) / 1024 := by
        positivity
      _ = 2 * t * (1 - t / 8) ^ 3 - 1 := by ring
  have hbase : 0 ≤ 1 - t / 8 := by linarith only [ht']
  have hfactor : 0 ≤ 2 * t := by linarith only [ht]
  apply lt_of_not_ge
  intro hr
  apply not_le_of_gt hgap
  calc
    2 * t * (1 - t / 8) ^ 3 ≤ 2 * t * (r ^ 2) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hr 3) hfactor
    _ = 2 * t * r ^ 6 := by ring
    _ ≤ 1 := h

theorem first_label {X : Config} {u : ℝ} {D : Stack X u} (P : Progression D)
    (hu : 0 < u) (hu' : u < 2) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    ∃ x : E4, x ≠ 0 ∧ P.coherent x ∧ (∀ n, MinLength (P.labels n) ‖x‖) ∧
      2 * u ^ 2 * ‖x‖ ^ 6 ≤ 1 ∧ ‖x‖ ^ 2 < 1-u^2/8 := by
  have hu₁ : 1 ≤ u := P.density_lower hu ht hg
  have ht₁ : 1 ≤ u ^ 2 := one_le_pow₀ hu₁
  have ht₄ : u ^ 2 < 4 := by nlinarith only [hu, hu']
  -- Every layer has a shortest label, and every such label persists.
  have layer (n : ℤ) :
      ∃ x : E4, x ≠ 0 ∧ P.common x ∧ MinLength (P.labels n) ‖x‖ ∧
        2 * u ^ 2 * ‖x‖ ^ 6 ≤ 1 ∧ ‖x‖ ^ 2 < 1 - u ^ 2 / 8 := by
    obtain ⟨x, hx, hm, h6⟩ := shortest_in_spectrum (D.normal (P.e n))
    rw [D.vol (P.e n)] at h6
    have hmul := (le_div_iff₀ (by positivity : 0 < (2 * u) ^ 2)).mp h6
    have hb : 2 * u ^ 2 * ‖x‖ ^ 6 ≤ 1 := by
      calc
        2 * u ^ 2 * ‖x‖ ^ 6 = ‖x‖ ^ 6 * (2 * u) ^ 2 / 2 := by ring
        _ ≤ 2 / 2 := div_le_div_of_nonneg_right hmul (by norm_num)
        _ = 1 := by norm_num
    have hr := shortest_cutoff ht₁ ht₄ hb
    have hx0 : x ≠ 0 := norm_pos_iff.mp hm.1
    have hcommon : P.common x := P.no_holes hu ht hg ⟨n, hx⟩ hx0 hr
    exact ⟨x, hx0, hcommon, hm, hb, hr⟩
  obtain ⟨x, hx0, hx, hm, hb, hr⟩ := layer 0
  have hc : P.coherent x :=
    P.short_coherent hu ht hg hx (by linarith only [hr, sq_nonneg u])
  refine ⟨x, hx0, hc, ?_, hb, hr⟩
  intro n
  obtain ⟨y, hy0, hy, hmy, _, _⟩ := layer n
  have hxy : ‖x‖ ≤ ‖y‖ := hm.2 y (hy 0) hy0
  exact ⟨hm.1, fun z hz hz0 => hxy.trans (hmy.2 z hz hz0)⟩

end Progression
end FourierGaps
