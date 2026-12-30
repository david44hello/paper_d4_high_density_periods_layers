-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace MarkedGaps.Determinant

def det (x y z : ℝ) : ℝ :=
  4 * x * y - (max 0 (x + y - z)) ^ 2

theorem det_comm (x y z : ℝ) :
    det x y z = det y x z := by
  unfold det
  rw [add_comm x y]
  ring

theorem det_mono_z {x y z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    det x y z₁ ≤ det x y z₂ := by
  have h₀ : 0 ≤ max 0 (x + y - z₂) :=
    le_max_left _ _
  have h : max 0 (x + y - z₂) ≤ max 0 (x + y - z₁) :=
    max_le_max le_rfl (sub_le_sub_left hz _)
  unfold det
  exact sub_le_sub_left (pow_le_pow_left₀ h₀ h 2) _

theorem det_mono_x {x₁ x₂ y z : ℝ}
    (hx : x₁ ≤ x₂) (hy : 0 ≤ y) (hxz : x₂ ≤ z) :
    det x₁ y z ≤ det x₂ y z := by
  let a := max 0 (x₁ + y - z)
  let b := max 0 (x₂ + y - z)
  have ha₀ : 0 ≤ a := le_max_left _ _
  have hb₀ : 0 ≤ b := le_max_left _ _
  have ha : x₁ + y - z ≤ a := le_max_right _ _
  have hay : a ≤ y := by
    apply max_le
    · exact hy
    · linarith only [hx, hxz]
  have hby : b ≤ y := by
    apply max_le
    · exact hy
    · linarith only [hxz]
  have hdiff : b - a ≤ x₂ - x₁ := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · exact add_nonneg (sub_nonneg.mpr hx) ha₀
    · linarith only [ha]
  have hsum : b + a ≤ 4 * y := by
    linarith only [hay, hby, hy]
  have hprod : (b - a) * (b + a) ≤ (x₂ - x₁) * (4 * y) :=
    mul_le_mul hdiff hsum (add_nonneg hb₀ ha₀) (sub_nonneg.mpr hx)
  change 4 * x₁ * y - a ^ 2 ≤ 4 * x₂ * y - b ^ 2
  calc
    4 * x₁ * y - a ^ 2 =
        4 * x₁ * y - b ^ 2 + (b - a) * (b + a) := by ring
    _ ≤ 4 * x₁ * y - b ^ 2 + (x₂ - x₁) * (4 * y) :=
      add_le_add le_rfl hprod
    _ = 4 * x₂ * y - b ^ 2 := by ring

theorem det_mono_y {x y₁ y₂ z : ℝ}
    (hy : y₁ ≤ y₂) (hx : 0 ≤ x) (hyz : y₂ ≤ z) :
    det x y₁ z ≤ det x y₂ z := by
  rw [det_comm x y₁ z, det_comm x y₂ z]
  exact det_mono_x hy hx hyz

theorem det_mono {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hl : 0 ≤ x₁ ∧ x₁ ≤ y₁ ∧ y₁ ≤ z₁)
    (hr : 0 ≤ x₂ ∧ x₂ ≤ y₂ ∧ y₂ ≤ z₂)
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) :
    det x₁ y₁ z₁ ≤ det x₂ y₂ z₂ := by
  calc
    det x₁ y₁ z₁ ≤ det x₁ y₁ z₂ :=
      det_mono_z hz
    _ ≤ det x₁ y₂ z₂ :=
      det_mono_y hy hl.1 hr.2.2
    _ ≤ det x₂ y₂ z₂ :=
      det_mono_x hx (hr.1.trans hr.2.1) (hr.2.1.trans hr.2.2)

theorem det_xyy {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    det x y y = 4 * x * y - x ^ 2 := by
  unfold det
  rw [show x + y - y = x by ring, max_eq_right hx]

theorem det_diag {x : ℝ} (hx : 0 ≤ x) :
    det x x x = 3 * x ^ 2 := by
  rw [det_xyy hx x]
  ring

theorem det_eq_inv_sq {x y z dot u : ℝ}
    (hgram : 4 * (x * y - dot ^ 2) = 1 / u ^ 2)
    (hz : z = x + y - 2 * dot)
    (hdot : 0 ≤ dot ∧ dot ≤ x / 2) :
    det x y z = 1 / u ^ 2 := by
  have heq : x + y - z = 2 * dot := by
    linarith only [hz]
  have hnonneg : 0 ≤ 2 * dot :=
    mul_nonneg (by norm_num) hdot.1
  unfold det
  rw [heq, max_eq_right hnonneg, ← hgram]
  ring

theorem bounds_of_det_le {x y z : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ x + y) (hdet : det x y z ≤ 4 / 3) :
    x ≤ 2 / 3 ∧ y ≤ 19 / 24 ∧ z ≤ 3 / 2 := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hx₀ : 0 ≤ x := hhalf.trans hx
  have horder : 0 ≤ x ∧ x ≤ y ∧ y ≤ z :=
    ⟨hx₀, hxy, hyz⟩
  have hdiag : det x x x ≤ 4 / 3 := by
    calc
      det x x x ≤ det x y z :=
        det_mono ⟨hx₀, le_rfl, le_rfl⟩ horder
          le_rfl hxy (hxy.trans hyz)
      _ ≤ 4 / 3 := hdet
  rw [det_diag hx₀] at hdiag
  have hx' : x ≤ 2 / 3 := by
    nlinarith only [hdiag, sq_nonneg (x - 2 / 3)]
  have hside : det (1 / 2) y y ≤ 4 / 3 := by
    calc
      det (1 / 2) y y ≤ det x y z :=
        det_mono ⟨hhalf, hx.trans hxy, le_rfl⟩ horder
          hx le_rfl hyz
      _ ≤ 4 / 3 := hdet
  rw [det_xyy hhalf y] at hside
  have hy' : y ≤ 19 / 24 := by
    linarith only [hside]
  have hz' : z ≤ 3 / 2 := by
    linarith only [hz, hx', hy']
  exact ⟨hx', hy', hz'⟩

theorem bounds {x y z : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ x + y)
    (hdet : 1 ≤ det x y z ∧ det x y z ≤ 4 / 3) :
    x ≤ 2 / 3 ∧ y ≤ 19 / 24 ∧ z ≤ 3 / 2 :=
  bounds_of_det_le hx hxy hyz hz hdet.2

end MarkedGaps.Determinant

end
