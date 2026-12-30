-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.RootFace
public import FourierGaps.StarSpan
/-!
# From one fitted cell to a fitted star
Version 1.00. Extend the orthogonal alignment to the middle and negative coordinate faces
using the already controlled distances from the two shortest shells.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {Y : L → E4} {ε : ℝ}

theorem Patch.propagate (h : Patch Y ε) (O : E4 ≃ₗᵢ[ℝ] E4) {B : ℝ} (hb : 0 ≤ B)
    (w : L) (hw : w.val ∈ D4Roots) (hw0 : w.val 0 ≤ 0)
    (ha : ∀ u : L, u.val ∈ D4Roots → w.val 0 < u.val 0 → ‖Y u - O u.val‖ ≤ B * (24 * ε)) :
    ‖Y w - O w.val‖ ≤ 4 * (2 * B + 2) * (24 * ε) := by
  let δ := 24 * ε
  let y := Y w - O w.val
  let M := (2 * B + 2) * δ
  have hδ : 0 ≤ δ := mul_nonneg (by norm_num) h.tol
  have hm : 0 ≤ M := by unfold M; positivity
  have he (s : E4) (hs : s ∈ D4Roots) (h0 : w.val 0 < s 0) (hd : ‖w.val - s‖ ^ 2 ≤ 4) :
      |⟪s,O.symm y⟫_ℝ| ≤ M := by
    let u : L := ⟨s, hs.1⟩
    rw [← O.inner_map_map s (O.symm y), O.apply_symm_apply]
    exact anchor_projection O s w.val (Y w) (Y u) δ B hδ hb (h.anchor_norm w hw).2
      (ha u hs h0) (h.anchor_norm u hs).1 (h.anchor_norm w hw).1
      (h.two_shells w u (root_small _ hw) (root_small _ hs) hd)
  have hx := star_span w.val hw (O.symm y) M hm he hw0
  have hl : ‖O.symm y‖ ^ 2 ≤ (4 * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine le_trans (Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      (show ‖O.symm y j‖ ≤ 2 * M by rw [Real.norm_eq_abs]; exact hx j) 2)) ?_
    rw [Fin.sum_univ_four]
    exact le_of_eq (by ring)
  rw [O.symm.norm_map] at hl
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4 * M)).mp hl).trans_eq (mul_assoc _ _ _).symm

theorem Patch.star_fit (h : Patch Y ε) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ v : L, v.val ∈ D4Roots → ‖Y v - O v.val‖ ≤ 4800 * ε := by
  obtain ⟨O, ho⟩ := h.cell_fit
  have hp (v : L) (hv : v.val ∈ D4Roots) (h0 : 0 < v.val 0) :
      ‖Y v - O v.val‖ ≤ 2 * (24 * ε) := by
    obtain ⟨i,s,rfl⟩ := positive_face v hv h0
    exact (ho i s).trans (by linarith [h.tol])
  have hm (v : L) (hv : v.val ∈ D4Roots) (h0 : 0 ≤ v.val 0) :
      ‖Y v - O v.val‖ ≤ 24 * (24 * ε) := by
    rcases h0.eq_or_lt with he|hl
    · exact (h.propagate O (by norm_num : (0 : ℝ) ≤ 2) v hv he.symm.le
        (fun u hu h' => hp u hu (he.trans_lt h'))).trans_eq (by ring)
    · exact (hp v hv hl).trans (by linarith [h.tol])
  refine ⟨O, ?_⟩
  intro v hv
  rcases le_or_gt 0 (v.val 0) with h0|h0
  · exact (hm v hv h0).trans (by linarith [h.tol])
  refine (h.propagate O (by norm_num : (0 : ℝ) ≤ 24) v hv h0.le ?_).trans_eq (by ring)
  intro u hu h'
  apply hm u hu
  rcases root_axis_cases u hu 0 with h₁|h₁|h₁ <;>
    rcases root_axis_cases v hv 0 with h₂|h₂|h₂ <;> linarith

end FourierGaps
