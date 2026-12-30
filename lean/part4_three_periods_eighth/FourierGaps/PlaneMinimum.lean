-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Adapted
public import FourierGaps.ShadowBasic

/-!
# Projected minima
Version 1.00. Reduce along the first column to search a bounded set of actual labels.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

variable {X : Config} {u : ℝ} {D : Stack X u} {P : Progression D} {x y z w : E4}

open Progression

structure LeastShadow (P : Progression D) (x : E4) (n : ℤ) (y : E4) : Prop where
  mem : y ∈ P.labels n
  nz : shadow x y ≠ 0
  reduced : ‖y‖^2 ≤ ‖shadow x y‖^2 + ‖x‖^2 / 4
  least : ∀ z ∈ P.labels n, shadow x z ≠ 0 → ‖shadow x y‖ ≤ ‖shadow x z‖

theorem shadow_ne_label (hn : shadow x y ≠ 0) : y ≠ 0 :=
  fun he => hn (he ▸ shadow_zero x)

namespace InitialLabel
variable (h : InitialLabel P x) {n : ℤ}
include h

theorem lower_projection (hy : y ∈ P.labels n) (hn : shadow x y ≠ 0) :
    ‖x‖ / 2 ≤ ‖shadow x y‖ := by
  obtain ⟨m,_,he⟩ := reduce_along h.nonzero y
  have hm := label_add hy (label_mul (h.coherent.1 n) m)
  have hn' : shadow x (y + (m:ℝ) • x) ≠ 0 := by
    rwa [shadow_add,shadow_smul,shadow_self,smul_zero,add_zero]
  have hl := (h.shortest n).2 _ hm (shadow_ne_label hn')
  nlinarith only [he,hl,h.norm,norm_nonneg (shadow x y)]

/-- A label on the first line has integral coefficient there. -/
theorem line (hy : y ∈ P.labels n) (he : shadow x y = 0) :
    ∃ m : ℤ, y = (m:ℝ) • x := by
  obtain ⟨m,_,hs⟩ := reduce_along h.nonzero y
  rw [he,norm_zero] at hs
  have hz : y + (m:ℝ) • x = 0 := by
    by_contra hn
    have hl := (h.shortest n).2 _
      (label_add hy (label_mul (h.coherent.1 n) m)) hn
    nlinarith only [hs,hl,h.norm]
  exact ⟨-m, by rw [Int.cast_neg,neg_smul]; exact eq_neg_of_add_eq_zero_left hz⟩

theorem finite (n : ℤ) (R : ℝ) :
    (P.labels n ∩ Metric.closedBall 0 R).Finite := by
  obtain ⟨hc,_,he,_⟩ := reciprocal_frame (D.normal (P.e n))
  change Set.range _ = P.labels n at he
  rw [← he]
  apply LayerFrame.separated_finite h.norm
  intro m hm
  apply (h.shortest n).2
  · rw [← he]
    exact Set.mem_range_self _
  · intro hz
    apply hm
    apply PeriodOrbits.shift_injective _ hc.2.1
    rw [hz]
    simp [shift]

theorem least (n : ℤ) : ∃ y : E4, LeastShadow P x n y := by
  obtain ⟨hc,_,he,_⟩ := reciprocal_frame (D.normal (P.e n))
  let b := reciprocal D.v (D.b (P.e n))
  change Set.range (shift b) = P.labels n at he
  have hne : ∃ p ∈ P.labels n, shadow x p ≠ 0 := by
    by_contra! hh
    have hb (i : Fin 3) : b i ∈ P.labels n := he ▸ LayerFrame.mem _ _
    have hr : Set.range b ⊆ Submodule.span ℝ ({x} : Set E4) := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨m,hm⟩ := h.line (hb i) (hh _ (hb i))
      exact Submodule.mem_span_singleton.mpr ⟨(m:ℝ),hm.symm⟩
    have hd := Submodule.finrank_mono (Submodule.span_le.mpr hr)
    rw [finrank_span_eq_card hc.2.1,finrank_span_singleton h.nonzero] at hd
    norm_num at hd
  obtain ⟨p,hp,hp0⟩ := hne
  let S := {z | z ∈ P.labels n ∧ shadow x z ≠ 0 ∧
    ‖z‖^2 ≤ ‖shadow x z‖^2 + ‖x‖^2/4 ∧ ‖shadow x z‖ ≤ ‖shadow x p‖}
  have hs : S.Finite := by
    refine (h.finite n (Real.sqrt (‖shadow x p‖^2 + ‖x‖^2/4))).subset ?_
    intro z hz
    refine ⟨hz.1,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (hz.2.2.1.trans
      (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hz.2.2.2 2) _))
  have reduce (z : E4) (hz : z ∈ P.labels n) (hz0 : shadow x z ≠ 0)
      (hsmall : ‖shadow x z‖ ≤ ‖shadow x p‖) :
      ∃ w ∈ S, shadow x w = shadow x z := by
    obtain ⟨m,_,hm⟩ := reduce_along h.nonzero z
    have eq : shadow x (z+(m:ℝ) • x) = shadow x z := by
      rw [shadow_add,shadow_smul,shadow_self,smul_zero,add_zero]
    refine ⟨_,⟨label_add hz (label_mul (h.coherent.1 n) m),?_⟩,eq⟩
    rw [eq]
    exact ⟨hz0,hm,hsmall⟩
  obtain ⟨p',hp',_⟩ := reduce p hp hp0 le_rfl
  obtain ⟨y,hy,hm⟩ := Set.exists_min_image S (fun z => ‖shadow x z‖) hs ⟨p',hp'⟩
  refine ⟨y,hy.1,hy.2.1,hy.2.2.1,fun z hz hz0 => ?_⟩
  rcases le_total ‖shadow x z‖ ‖shadow x p‖ with hs'|hs'
  · obtain ⟨w,hw,he'⟩ := reduce z hz hz0 hs'
    rw [← he']
    exact hm w hw
  · exact hy.2.2.2.trans hs'

theorem near : ∃ n y, LeastShadow P x n y ∧
    ∀ z, P.present z → shadow x z ≠ 0 → ‖shadow x y‖ ≤ (1001/1000) * ‖shadow x z‖ := by
  choose a ha using h.least
  let s := Set.range (fun i => ‖shadow x (a i)‖)
  have hbd : ‖x‖/2 ∈ lowerBounds s := by
    rintro _ ⟨i,rfl⟩
    exact h.lower_projection (ha i).mem (ha i).nz
  have hn : s.Nonempty := ⟨_,Set.mem_range_self (0 : ℤ)⟩
  have hpos := lt_of_lt_of_le (half_pos h.norm) (le_csInf hn hbd)
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt hn
    (show sInf s < (1001/1000)*sInf s by linarith)
  refine ⟨i,a i,ha i,?_⟩
  rintro z ⟨j,hj⟩ hz
  exact hi.le.trans (mul_le_mul_of_nonneg_left
    ((csInf_le (show BddBelow s from ⟨_,hbd⟩) (Set.mem_range_self j)).trans
      ((ha j).least z hj hz)) (by norm_num))

end InitialLabel
end FourierGaps
