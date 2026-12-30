-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

theorem safe_circle {I : Type} {p : I → ℝ} (ht : LineTB p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ w ∈ Metric.sphere z r, ∀ i, δ ≤ ‖w - (p i : ℂ)‖ := by
  classical
  obtain ⟨N, hN⟩ := ht
  let d : ℝ := (1 / 2 : ℝ) / ((N : ℝ) + 1)
  have hd : 0 < d := by
    unfold d
    positivity
  have htop : d * ((N : ℝ) + 1) = 1 / 2 := by
    unfold d
    exact div_mul_cancel₀ _ (by positivity)
  have hd_half : d ≤ 1 / 2 := by
    rw [← htop]
    exact le_mul_of_one_le_right hd.le
      (le_add_of_nonneg_left (Nat.cast_nonneg N))
  let r : Fin (N + 1) → ℝ := fun k => d * ((k.val : ℝ) + 1)
  have hr (k : Fin (N + 1)) : r k ≤ 1 / 2 := by
    have hk : (k.val : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ k.isLt
    unfold r
    rw [← htop]
    exact mul_le_mul_of_nonneg_left (add_le_add hk le_rfl) hd.le
  have hsep (k l : Fin (N + 1)) (hkl : k.val < l.val) :
      r k + d ≤ r l := by
    have h : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by
      exact_mod_cast (show k.val + 1 ≤ l.val from hkl)
    unfold r
    rw [mul_add d (l.val : ℝ) 1, mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left h hd.le) le_rfl
  refine ⟨d / 3, by positivity, ?_⟩
  intro z
  obtain ⟨s, hs, hcover⟩ := hN z.re
  have hgood : ∃ k : Fin (N + 1), ∀ i : I,
      d / 3 ≤ |r k - ‖(p i : ℂ) - z‖| := by
    by_contra! h
    have hbad (k : Fin (N + 1)) :
        ∃ i : ↥s, |r k - ‖(p i.val : ℂ) - z‖| < d / 3 := by
      obtain ⟨i, hi⟩ := h k
      have hre := Complex.abs_re_le_norm ((p i : ℂ) - z)
      rw [Complex.sub_re, Complex.ofReal_re] at hre
      have hnear : |p i - z.re| ≤ 1 := by
        linarith only [hre, (abs_lt.mp hi).1, hr k, hd_half]
      exact ⟨⟨i, hcover i hnear⟩, hi⟩
    choose f hf using hbad
    have hinj : Function.Injective f := by
      intro k l heq
      have hk := hf k
      rw [heq] at hk
      obtain ⟨hk₁, hk₂⟩ := abs_lt.mp hk
      obtain ⟨hl₁, hl₂⟩ := abs_lt.mp (hf l)
      rcases lt_trichotomy k.val l.val with hkl | hkl | hlk
      · linarith only [hk₁, hl₂, hsep k l hkl, hd]
      · exact Fin.ext hkl
      · linarith only [hl₁, hk₂, hsep l k hlk, hd]
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, Fintype.card_coe s] at hcard
    exact (Nat.not_succ_le_self N) (hcard.trans hs)
  obtain ⟨k, hk⟩ := hgood
  refine ⟨r k, ?_, (hr k).trans (by norm_num), ?_⟩
  · unfold r
    positivity
  · intro w hw i
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have h := abs_norm_sub_norm_le (w - z) ((p i : ℂ) - z)
    rw [hw, sub_sub_sub_cancel_right] at h
    exact (hk i).trans h

end FourierGaps.Line
