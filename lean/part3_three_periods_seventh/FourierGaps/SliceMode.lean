-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices

/-!
# Isolating a single frequency in each layer
Version 1.00. A common bound on direct bases gives uniform reciprocal separation.
The layers need not have a common horizontal period.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped InnerProductSpace Classical Topology

variable {v y : E4} {b : Frame} {M : ℝ}

theorem NormalFrame.isolate (h : NormalFrame v b) (hm : ‖b‖ ≤ M)
    {w z : E4} (hw : w ∈ spectrum3 v b) (hz : z ∈ spectrum3 v b)
    (hc : dist w z * M < 1) : w = z := by
  have he (i : Fin 3) : ⟪w-z,b i⟫_ℝ = 0 := by
    obtain ⟨k,hk⟩ := hw.2 i
    obtain ⟨l,hl⟩ := hz.2 i
    have hlt : |⟪w-z,b i⟫_ℝ| < 1 := by
      rw [dist_eq_norm] at hc
      exact (abs_real_inner_le_norm _ _).trans_lt
        ((mul_le_mul_of_nonneg_left ((norm_le_pi_norm b i).trans hm) (norm_nonneg _)).trans_lt hc)
    rw [inner_sub_left,hk,hl,← Int.cast_sub] at hlt ⊢
    have hint : |k-l| < 1 := by exact_mod_cast hlt
    have : k-l = 0 := abs_nonpos_iff.mp (by omega)
    rw [this, Int.cast_zero]
  have hmem : w - z ∈ Submodule.span ℝ (Set.range b) := by
    have hm' := frame_span_eq_of_normal h.2.1 h.1 h.2.2
    change w-z ∈ (↑(Submodule.span ℝ (Set.range b)) : Set E4)
    rw [hm']
    change ⟪v,w-z⟫_ℝ = 0
    rw [inner_sub_right,hw.1,hz.1,sub_self]
  have horth (x : E4) (hx : x ∈ Submodule.span ℝ (Set.range b)) : ⟪w-z,x⟫_ℝ = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact he i
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul a x _ hx => rw [real_inner_smul_right,hx,mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth _ hmem))

def modeAt (v : E4) (b : Frame) (p y : E4) : ℂ :=
  if y ∈ spectrum3 v b then phase4 p y else 0

def modePick (v : E4) (b : Frame) (p : E4) (χ : E4 → ℂ) : ℂ :=
  if h : ∃ ξ ∈ spectrum3 v b, χ ξ ≠ 0 then
    phase4 p h.choose * χ h.choose else 0

theorem phase_norm (p y : E4) : ‖phase4 p y‖ = 1 := by
  rw [phase4, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem modePick_bound (p : E4) {χ : E4 → ℂ} (hχ : ∀ x, ‖χ x‖ ≤ 1) :
    ‖modePick v b p χ‖ ≤ 1 := by
  unfold modePick
  split
  · rw [norm_mul, phase_norm, one_mul]
    exact hχ _
  · simp

theorem modePick_limit (h : NormalFrame v b) {M : ℝ} (hm : 0 < M) (hb : ‖b‖ ≤ M)
    (p y : E4) (χ : ℕ → E4 → ℂ) (h0 : ∀ n, χ n y = 1)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, χ n x ≠ 0 → dist x y < ε) :
    ∀ᶠ n in atTop, modePick v b p (χ n) = modeAt v b p y := by
  let δ := 1 / (3 * M)
  have hd : 0 < δ := by unfold δ; positivity
  have hunique {w z : E4} (hw : w ∈ spectrum3 v b) (hz : z ∈ spectrum3 v b)
      (h₁ : dist w y < δ) (h₂ : dist z y < δ) : w = z := by
    apply h.isolate hb hw hz
    have he := dist_triangle_right w z y
    have he' : dist w z < 3 * δ := by linarith only [he,h₁,h₂,hd]
    exact (mul_lt_mul_of_pos_right he' hm).trans_eq (by unfold δ; field_simp)
  by_cases he : ∃ w ∈ spectrum3 v b, dist w y < δ
  · obtain ⟨w,hw,hdw⟩ := he
    by_cases heq : w = y
    · subst w
      filter_upwards [hs δ hd] with n hn
      have hh : ∃ z ∈ spectrum3 v b, χ n z ≠ 0 :=
        ⟨y,hw,by rw [h0 n]; exact one_ne_zero⟩
      have hz := hunique hh.choose_spec.1 hw (hn _ hh.choose_spec.2) hdw
      rw [modePick, dite_eq_left hh, hz, h0, mul_one, modeAt, ite_eq_left hw]
    · have hp := dist_pos.mpr heq
      have hy : y ∉ spectrum3 v b := fun hy =>
        heq (hunique hw hy hdw (by rwa [dist_self]))
      filter_upwards [hs δ hd,hs _ hp] with n hn hn'
      have hn₀ : ¬ ∃ z ∈ spectrum3 v b, χ n z ≠ 0 := by
        rintro ⟨z,hz,hz'⟩
        have h' := hn' z hz'
        rw [hunique hz hw (hn _ hz') hdw] at h'
        exact lt_irrefl _ h'
      rw [modePick, dite_eq_right hn₀, modeAt, ite_eq_right hy]
  · have hy : y ∉ spectrum3 v b := fun hy => he ⟨y,hy,by rwa [dist_self]⟩
    filter_upwards [hs δ hd] with n hn
    have hn₀ : ¬ ∃ z ∈ spectrum3 v b, χ n z ≠ 0 := by
      rintro ⟨z,hz,hz'⟩
      exact he ⟨z,hz,hn _ hz'⟩
    rw [modePick, dite_eq_right hn₀, modeAt, ite_eq_right hy]

end FourierGaps
