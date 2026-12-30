-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Band

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical ContDiff

theorem arc_window {d r : ℝ} (hd : 0 ≤ d) (hr : d < r) (hs : r < 1/2) :
    ∃ φ ψ : 𝓢(ℝ,ℂ), tsupport φ ⊆ Set.Icc (-r) r ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Set.Ioo d (1-d) ∧
      ∀ t : ℝ, ψ t = if t ∈ Set.Icc (0:ℝ) 1 then 1 - φ t - φ (t-1) else 0 := by
  obtain ⟨a, hda, har⟩ := exists_between hr
  have ha : 0 < a := lt_of_le_of_lt hd hda
  have ha' : a < 1 / 2 := har.trans hs
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := a
      rOut := r
      rIn_pos := ha
      rIn_lt_rOut := har }
  let f : ℝ → ℂ := fun s => ((b s : ℝ) : ℂ)
  have hf_one (s : ℝ) (h : |s| ≤ a) : f s = 1 := by
    have hb : b s = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact h
    change ((b s : ℝ) : ℂ) = 1
    rw [hb, Complex.ofReal_one]
  have hf_zero (s : ℝ) (h : r ≤ |s|) : f s = 0 := by
    change ((b s : ℝ) : ℂ) = 0
    apply Complex.ofReal_eq_zero.mpr
    apply b.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    exact h
  have hf_sub : tsupport f ⊆ Set.Icc (-r) r := by
    refine closure_minimal (fun s h => ?_) isClosed_Icc
    change f s ≠ 0 at h
    have hlt : |s| < r := lt_of_not_ge (fun he => h (hf_zero s he))
    exact abs_le.mp hlt.le
  have hf_compact : HasCompactSupport f :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f) hf_sub
  have hf_smooth : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ : 𝓢(ℝ,ℂ) :=
    HasCompactSupport.toSchwartzMap (f := f) hf_compact hf_smooth
  let g : ℝ → ℂ := fun t => 1 - f t - f (t - 1)
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hone : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℂ)) :=
      contDiff_const
    have hshift : ContDiff ℝ ∞ (fun t : ℝ => t - 1) :=
      contDiff_id.sub contDiff_const
    exact (hone.sub hf_smooth).sub (hf_smooth.comp hshift)
  -- On the unit interval, the difference vanishes near both endpoints.
  have hmiddle (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hne : g t ≠ 0) :
      t ∈ Set.Icc a (1 - a) := by
    have h₀ : |t| = t := abs_of_nonneg ht.1
    have h₁ : |t - 1| = -(t - 1) :=
      abs_of_nonpos (sub_nonpos.mpr ht.2)
    change 1 - f t - f (t - 1) ≠ 0 at hne
    constructor
    · apply le_of_not_gt
      intro hta
      have hin : |t| ≤ a := by
        rw [h₀]
        exact hta.le
      have hout : r ≤ |t - 1| := by
        rw [h₁]
        linarith only [hta, ha', hs]
      apply hne
      rw [hf_one t hin, hf_zero (t - 1) hout, sub_self, sub_zero]
    · apply le_of_not_gt
      intro hta
      have hout : r ≤ |t| := by
        rw [h₀]
        linarith only [hta, ha', hs]
      have hin : |t - 1| ≤ a := by
        rw [h₁]
        linarith only [hta]
      apply hne
      rw [hf_zero t hout, hf_one (t - 1) hin, sub_zero, sub_self]
  -- The second bump equals one throughout the remaining closed interval.
  let c : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 2 - a
      rOut := 1 / 2
      rIn_pos := sub_pos.mpr ha'
      rIn_lt_rOut := sub_lt_self (1 / 2 : ℝ) ha }
  let w : ℝ → ℂ := fun t => ((c t : ℝ) : ℂ)
  have hw_smooth : ContDiff ℝ ∞ w :=
    Complex.ofRealCLM.contDiff.comp c.contDiff
  let p : ℝ → ℂ := fun t => w t * g t
  have hp_smooth : ContDiff ℝ ∞ p :=
    hw_smooth.mul hg_smooth
  have hp_eq (t : ℝ) :
      p t = if t ∈ Set.Icc (0 : ℝ) 1 then g t else 0 := by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [ite_eq_left ht]
      change w t * g t = g t
      by_cases hz : g t = 0
      · rw [hz, mul_zero]
      obtain ⟨hl, hu⟩ := hmiddle t ht hz
      have hc : c t = 1 := by
        apply c.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq]
        change |t - 1 / 2| ≤ 1 / 2 - a
        exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
      change ((c t : ℝ) : ℂ) * g t = g t
      rw [hc, Complex.ofReal_one, one_mul]
    · rw [ite_eq_right ht]
      have hc : c t = 0 := by
        apply c.zero_of_le_dist
        rw [Real.dist_eq]
        change (1 : ℝ) / 2 ≤ |t - 1 / 2|
        apply le_of_not_gt
        intro h
        obtain ⟨hl, hu⟩ := abs_lt.mp h
        exact ht ⟨by linarith only [hl], by linarith only [hu]⟩
      change ((c t : ℝ) : ℂ) * g t = 0
      rw [hc, Complex.ofReal_zero, zero_mul]
  have hp_sub : tsupport p ⊆ Set.Icc a (1 - a) := by
    refine closure_minimal (fun t ht => ?_) isClosed_Icc
    change p t ≠ 0 at ht
    by_cases hmem : t ∈ Set.Icc (0 : ℝ) 1
    · rw [hp_eq t, ite_eq_left hmem] at ht
      exact hmiddle t hmem ht
    · rw [hp_eq t, ite_eq_right hmem] at ht
      exact (ht rfl).elim
  have hp_compact : HasCompactSupport p :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport p) hp_sub
  let ψ : 𝓢(ℝ,ℂ) :=
    HasCompactSupport.toSchwartzMap (f := p) hp_compact hp_smooth
  refine ⟨φ, ψ, hf_sub, hp_compact, ?_, ?_⟩
  · intro t ht
    obtain ⟨hl, hu⟩ := hp_sub ht
    exact ⟨lt_of_lt_of_le hda hl, by linarith only [hu, hda]⟩
  · intro t
    exact hp_eq t

end Line
end FourierGaps
