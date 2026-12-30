-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Geometry
public import MarkedGaps.Joint
public import MarkedGaps.Moving

/-!
# From simultaneous diffraction estimates to the two endpoints
Version 1.00. All the disk estimates refer to the same three measures. Zero radii mean omitted disks.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Spectral
open MeasureTheory Metric Real Set Moving CircleAverage

/-- A relative marking with a gap. -/
structure Band (μ : Measure Plane) (h : ℝ) : Prop where
  support : ∀ᵐ ξ ∂μ, h ≤ ‖ξ‖
  cap : HalfDisks μ

/-- Orthogonality against the ordinary disk, allowing an empty disk. -/
def Fits (r h : ℝ) := r = 0 ∨ 1/2 + r ≤ h

/-- The ordinary label and the two reciprocal basis labels. The measures
are those of the two basis marks and the difference mark, respectively. -/
structure Estimates (μ ν ρ : Measure Plane) (h k e u : ℝ) : Prop where
  first : Band μ h
  second : Band ν k
  diff : Band ρ e
  joint : Joint.Bessel μ ρ k
  one : ∀ s, 0 ≤ s → s ≤ 1/2 → π/4 + gainAt μ s ≤ u
  two : ∀ s t, 0 ≤ s → s ≤ 1/2 → 0 ≤ t → t ≤ 1/2 → s+t ≤ e →
    π/4 + (gainAt μ s + gainAt ν t) ≤ u
  small : ∀ s t, 0 ≤ s → s ≤ 1/2 → 0 ≤ t → t ≤ 1/2 →
    Fits s h → Fits t k →
    π * ((1/2)^2 + s^2 + t^2) - (∫ ξ, overlap s t ξ ∂ρ) ≤ u

theorem disk_area (x : Plane) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (ball x s) = π*s^2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal pi_pos.le, mul_comm]

theorem overlap_cap {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (x : Plane) :
    overlap s t x ≤ π*s^2 :=
  (measureReal_mono inter_subset_left measure_ball_lt_top.ne).trans_eq (disk_area 0 hs)

theorem disjoint_overlap {s t : ℝ} {x : Plane} (h : s+t ≤ ‖x‖) :
    overlap s t x = 0 :=
  DiskArea.volumeReal_ball_inter_ball_eq_zero 0 x (by rwa [dist_zero_left])

theorem cost_bound {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (x : Plane) :
    overlap s t x ≤ PairRound.cost s t ‖x‖ := by
  have hc := PairRound.cost_nonneg (s := s) (t := t) (norm_nonneg x)
  by_cases h : s+t ≤ ‖x‖
  · rwa [disjoint_overlap h]
  by_cases ht0 : t = 0
  · simpa [ht0,overlap] using hc
  by_cases hx : ‖x‖ = 0
  · rw [PairRound.cost,ite_eq_right (not_or.mpr ⟨h,ht0⟩),ite_eq_left hx]
    exact overlap_cap (ht.trans hts) _ _
  have hsub : ball (0:Plane) s ∩ ball x t ⊆ ball 0 s ∩ ball x s :=
    inter_subset_inter_right _ (ball_subset_ball hts)
  have hfin : volume (ball (0:Plane) s ∩ ball x s) < ⊤ :=
    lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
  apply (measureReal_mono hsub hfin.ne).trans_eq
  rw [DiskArea.volumeReal_ball_inter_ball_eq_arctan _ _
    (by rw [dist_zero_left]; exact lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))
    (by rw [dist_zero_left]; linarith),dist_zero_left,
    PairRound.cost,ite_eq_right (not_or.mpr ⟨h,ht0⟩),ite_eq_right hx]

variable {μ ν ρ : Measure Plane} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
  [IsLocallyFiniteMeasure ρ] {h k e u x y z : ℝ}

theorem integral_cost_bound (hρ : Band ρ e) (he : 0 ≤ e)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hst : s+t ≤ 1/2) :
    (∫ ξ, overlap s t ξ ∂ρ) ≤ PairRound.cost s t e := by
  have hc := PairRound.cost_nonneg (s := s) (t := t) he
  by_cases hi : Integrable (overlap s t) ρ
  · let S := ball (0:Plane) (1/2)
    have hle : overlap s t ≤ᵐ[ρ] S.indicator (fun _ => PairRound.cost s t e) := by
      filter_upwards [hρ.support] with ξ hξ
      by_cases hin : ξ ∈ S
      · rw [indicator_of_mem hin]
        exact (cost_bound ht hts ξ).trans (PairRound.cost_antitoneOn _ _ he (norm_nonneg ξ) hξ)
      · have hh : 1/2 ≤ ‖ξ‖ := by simpa [S] using hin
        rw [indicator_of_notMem hin,disjoint_overlap (hst.trans hh)]
    have hfinite : ρ S ≠ ⊤ := measure_ball_lt_top.ne
    have hm := integral_mono_ae hi
      ((integrableOn_const hfinite).integrable_indicator measurableSet_ball) hle
    rw [integral_indicator_const _ measurableSet_ball,smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left hc (hρ.cap 0 (by simp)))
  · rw [integral_undef hi]
    exact hc

omit [IsLocallyFiniteMeasure μ] in
theorem two_disk (hμ : Band μ h) (hh : 0 < h)
    (hone : π/4 + gainAt μ (1/2) ≤ u) :
    π/2 - u ≤ ∫ r, Radial.F r ∂(radial μ) := by
  have he : (∫ r, Radial.F r ∂(radial μ)) = ∫ ξ, overlap (1/2) (1/2) ξ ∂μ := by
    rw [radial,integral_map (by fun_prop) Radial.measurable_F.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hμ.support] with ξ hξ
    simpa only [dist_zero_left,overlap] using
      (DiskArea.volumeReal_ball_inter_ball_eq_radial 0 ξ (by rw [dist_zero_left]; exact hh.trans_le hξ)).symm
  rw [he]
  unfold gainAt at hone
  linarith

theorem angular (hμ : Band μ h) : (∫ r, Radial.G r ∂(radial μ)) ≤ 1 :=
  integral_G_le_one μ (fun θ => hμ.cap _ (by rw [norm_smul,norm_n,mul_one,Real.norm_of_nonneg (by norm_num)]))

theorem marked_bound (hμ : Band μ h) (hh : 0 < h) (hh' : h < 1)
    (hone : π/4 + gainAt μ (1/2) ≤ u) : Radial.bound h ≤ u :=
  Radial.bound_le (η := radial μ) hh hh' (ae_map_norm_ge μ hμ.support) (two_disk hμ hh hone) (angular hμ)

theorem fits_of_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ max 0 (h - 1/2)) : Fits s h := by
  rcases le_max_iff.mp hs' with hz | hp
  · exact Or.inl (le_antisymm hz hs)
  · exact Or.inr (by linarith)

theorem real_gains (d : Estimates μ ν ρ (Square.h x) (Square.h y) (Square.e z) u)
    (hx : 1/2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) : Geometry.Gains x y z u := by
  have hh : Square.h x ≤ 1/√2 := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    exact ⟨by positivity,by linarith⟩
  have hk : Square.h y ≤ Square.h x := Real.sqrt_le_sqrt (by linarith)
  have he : 0 ≤ Square.e z := sqrt_nonneg _
  have he' : Square.e z ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,max_le (by norm_num) (by linarith)⟩
  constructor
  · obtain ⟨r,hr,hr',_,hl⟩ := choice_gain μ (by norm_num : (0:ℝ) ≤ 1/2) le_rfl
      d.first.support d.first.cap
    exact (add_le_add_right hl _).trans (d.one r hr hr')
  · intro s hs hse
    have hs' : s ≤ 1/2 := by linarith
    obtain ⟨r,hr,hr',_,hl⟩ := choice_gain μ hs hs' d.first.support d.first.cap
    obtain ⟨t,ht,ht',_,hm⟩ := choice_gain ν hs hs' d.second.support d.second.cap
    exact (add_le_add_right (add_le_add hl hm) _).trans
      (d.two r t hr (hr'.trans hs') ht (ht'.trans hs') (by linarith))
  · intro s t ht hts hsh htk
    have hs := ht.trans hts
    have hh' : 1/√2 ≤ (3/4:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]
    have hs' : s ≤ 1/4 := hsh.trans (max_le (by norm_num) (by unfold Square.h at *; linarith))
    have hsr : s ≤ 1/2 := by linarith
    have htr := hts.trans hsr
    have hsf := fits_of_le hs hsh
    have htf := fits_of_le ht htk
    have han := d.small s 0 hs hsr le_rfl (by norm_num) hsf (Or.inl rfl)
    have hab := d.small s t hs hsr ht htr hsf htf
    simp only [overlap,ball_zero,inter_empty,measureReal_empty,integral_zero] at han
    have hc := integral_cost_bound d.diff he ht hts (by linarith)
    rw [add_max]
    exact max_le (by linarith) (by linarith)

end MarkedGaps.Spectral
