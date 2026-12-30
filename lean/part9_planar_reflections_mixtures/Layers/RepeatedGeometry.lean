-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.LongPair
public import Layers.Scalene
public import Layers.Sector
public import Layers.Moving
public import Layers.DiskScaling
public import Layers.LensAgreement
public import Layers.Prior.Triangle

/-!
# The repeated-length cases use the same subdivision
Version 1.00. Use zero loss in the three tests, treating a right angle separately.
-/
@[expose] public section
noncomputable section

namespace Layers.LongPair
open Real MeasureTheory Integer
open scoped ENNReal

variable {x y z u : ℝ} {A B C : Measure E2}

private theorem radius_eq (d : ℝ) : radius d = √(1-d) := by
  rcases le_total 0 (1-d) with h | h
  · rw [radius, max_eq_right h]
  · rw [radius, max_eq_left h, sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

private theorem scalar_lower (h : Tests u x y z A B C) (hx : 1/2 ≤ x) (hx' : x ≤ 0.578) :
    π * √(x * (1 - x)) / (2 * arcsin (√x)) ≤ u := by
  have hg := h.first.gap
  rw [radius_eq] at hg
  apply label_lower_of_lens yLensUpper (by linarith) (by linarith) hg h.first.bound
  apply h.scalar.trans_eq
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (equal_disks_of_half yHalfLens).1

private theorem spectrum_gain {s : ℝ} (h : Spectrum A x)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hr : 1/2 ≤ √(1-x)) :
    gainL s (√(1-x)) ≤ π * s ^ 2 - overlap A (1/2) s := by
  have hg := h.gap
  rw [radius_eq] at hg
  exact LossTests.gain_exact (moving_center yGappedGain) hs hs' hr h.bound hg

private theorem zero_loss (h : Tests u x y z A B C) (hl : √3 / 2 ≤ u) :
    ScalarTests u x y z 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h3 : 1.7 ≤ √3 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [h3, hl, pi_lt_d2]
  · intro s hs hs' hr
    linarith only [h.single s hs hs', spectrum_gain h.first hs hs' hr]
  · intro s hs hs' hsep ha hb
    linarith only [h.joint s hs hs' hsep, spectrum_gain h.first hs hs' ha,
      spectrum_gain h.second hs hs' hb]
  · intro s t he ht hts hs ht' _ hsum
    have hraw := h.inner s t ht hts (by linarith) (by rw [radius_eq]; linarith)
      (by rw [radius_eq]; linarith)
    have hi : LossTests.InnerBound C (radius z) 0 := by
      intro c
      rw [Measure.restrict_apply measurableSet_ball, ENNReal.ofReal_zero]
      exact (measure_mono_null Set.inter_subset_right h.relative.gap).le
    apply LossTests.third (ht.le.trans hts) ht.le he.le le_rfl hsum h.relative.bound hi
    change π/4 + π * s^2 + π * t^2 - overlap C s t ≤ u
    linarith only [hraw]

private theorem angle_exists {a q : ℝ} (ha : 0 < a) (hq : a < q) :
    ∃ θ δ : ℝ, CornerData θ δ ∧ cot θ = a / q := by
  have hlo : π/4 < arctan (q/a) := by
    rw [← arctan_one]
    exact arctan_strictMono ((one_lt_div ha).mpr hq)
  obtain ⟨δ,hδ⟩ := exists_cornerData hlo (arctan_lt_pi_div_two _)
  refine ⟨_, _, hδ, ?_⟩
  rw [← tan_inv_eq_cot, tan_arctan, inv_div]

private theorem acute_boxes (ok : Integer.check = true)
    (ang : YAngleBound) (disk : YDiskBound) (pair : YPairBound)
    (hx : 1/2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < x + y)
    (hl : √3 / 2 ≤ u) (hu : u ≤ 1)
    (hd : u ^ (-2 : ℤ) = 4*x*y - (x+y-z)^2)
    (hD : 1/(2*u) ≤ x) (h : Tests u x y z A B C) :
    (y ≤ 0.52 ∧ 15/16 ≤ z) ∨ TriangleBox x y z := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hl
  have hd' := (Endpoint.determinant_forms hd).2
  have hprod : u^2 * (4*x*y - (x+y-z)^2) = 1 := by
    rw [(Endpoint.determinant_forms hd).1]
    field_simp
  let q := √(4*x*y - (x+y-z)^2)
  have hq : q = 2 * (1/(2*u)) := by
    unfold q
    rw [hd', sqrt_mul (by norm_num), sqrt_sq (by positivity)]
    norm_num
  have hlt : y+z-x < q := by
    rw [hq]
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ x)
    linarith only [hd', mul_pos (sub_pos.mpr hz) (by linarith : 0 < x-y+z),
      mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ 1/(2*u))]
  obtain ⟨_, δ₀, c₀, h₀⟩ := angle_exists (sub_pos.mpr hz) (by linarith : x+y-z < q)
  obtain ⟨_, δ₁, c₁, h₁⟩ := angle_exists (by linarith : 0 < x+z-y) (by linarith : x+z-y < q)
  obtain ⟨_, δ₂, c₂, h₂⟩ := angle_exists (by linarith : 0 < y+z-x) hlt
  have result := section6_retained ok hx hxy hyz hz.le hl hu hprod disk pair (zero_loss h hl)
    le_rfl (fun {_} hc hi ho {_} hv => by
      obtain ⟨p,hp,hb⟩ := hc.leakage_spec ang hi ho hxy hyz hz.le c₀ c₁ c₂ h₀ h₁ h₂ hv
      refine ⟨p,hp,le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num [M])) hb⟩
      linarith only [cos_le_one δ₀, cos_le_one δ₁, cos_le_one δ₂])
  rcases result with ⟨hxl,hzu⟩ | ⟨hy,hz'⟩
  · right
    unfold TriangleBox
    simp only [abs_le]
    exact ⟨⟨by linarith,by linarith⟩, ⟨by linarith,by linarith⟩, by linarith, by linarith⟩
  · left
    exact ⟨by linarith,hz'⟩

theorem repeated_geometry (ok : Integer.check = true)
    (ang : YAngleBound) (disk : YDiskBound) (pair : YPairBound) : YGeometry where
  boxes := by
    intro u x y z hx hxy hyz hz hl hu hd A B C h
    rcases hx.eq_or_lt with he | hx
    · have hu' := scalar_lower h hx (by linarith)
      rw [← lens_rewrite hx (by linarith), ← he] at hu'
      norm_num at hu'
      have hu1 := le_antisymm hu hu'
      subst u
      rcases hz.eq_or_lt with heq | hz'
      · subst z
        norm_num [← he] at hd
        exact Or.inl ⟨by linarith,by linarith⟩
      · exact acute_boxes ok ang disk pair hx hxy hyz hz' hl hu hd (by linarith) h
    · have S := make_shape hl hu hx hxy hyz hz hd (scalar_lower h hx.le)
      exact acute_boxes ok ang disk pair hx.le hxy hyz S.acute hl hu hd S.dx.le h
  triangle := by
    intro u x y z hxy hyz box hl _ hd A B ha hb s h
    obtain ⟨hx,hy,hz⟩ := box
    have hxl := (abs_le.mp hx).1
    have hzu := (abs_le.mp hz).2
    have hdet : 4*x*y - (max 0 (x+y-z))^2 = 1/u^2 := by
      rw [max_eq_right (by linarith : 0 ≤ x+y-z), (Endpoint.determinant_forms hd).1, div_pow, one_pow]
    have hs : 0 < radius z / 2 := half_pos (sqrt_pos.mpr (lt_max_of_lt_right (by linarith)))
    have hs' : radius z / 2 ≤ 1/2 := by
      rw [radius_eq, div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2), sqrt_le_iff]
      constructor <;> linarith
    have ha' : 1/2 ≤ √(1-x) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hb' : 1/2 ≤ √(1-y) := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hL : π / 4 + gainL (radius z / 2) (√(1-x)) + gainL (radius z / 2) (√(1-y)) ≤ u := by
      dsimp only [s] at h
      linarith only [h, spectrum_gain ha hs hs' ha', spectrum_gain hb hs hs' hb']
    rw [gainL_eq_lens hs ha', gainL_eq_lens hs hb'] at hL
    obtain ⟨h₁,h₂,h₃,_⟩ := MarkedGaps.Triangle.triangle_endpoint_of_inv_sq hx hy hz hxy hyz hl hdet hL
    exact ⟨h₁,h₂,h₃⟩

end Layers.LongPair
