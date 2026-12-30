-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Areas

/-!
# Saturation at the square and triangular endpoints
Version 1.00. A single limiting spectral measure suffices for both equality arguments.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps
open Real MeasureTheory Filter Metric WeakLimit Planar Moving CircleAverage Spectral

/-- Sharpness means that below tangency the spectral measure sees a single
circle, and a randomly oriented half-disk has mean mass one. -/
structure Peak (X : Marked) (u h s : ℝ) : Prop where
  positive : 0 < u
  inner : 0 < h
  outer : h < 1/2+s
  radius : 0 < s
  small : s ≤ 1/2
  admissible : X.Admissible u h
  witness : ∃ (φ : ℕ → ℕ) (μ : Measure Plane), StrictMono φ ∧ IsFiniteMeasure μ ∧
    LocalLimit (spec X u X.mark ∘ φ) μ ∧
    (∀ᵐ ξ ∂μ, ‖ξ‖ = h ∨ 1/2+s ≤ ‖ξ‖) ∧
    (∫ θ, μ.real (diskAt s θ) ∂angles) = 1

theorem peak_square {X : Marked} (hx : X.Admissible 1 (1/√2)) :
    Peak X 1 (1/√2) (1/2) := by
  obtain ⟨hp,h1⟩ := Radial.one_div_sqrt_two_mem
  obtain ⟨φ,μ,hm,hμ,hl,band,hone⟩ := extract zero_lt_one h1 hx.2.1 X.unit hx.2.2
  have hg : ∀ᵐ r ∂radial μ, 1/√2 ≤ r := ae_map_norm_ge μ band.support
  have hf := two_disk band hp hone
  obtain ⟨_,hs,he,_⟩ := Radial.square_equality le_rfl h1 hg hf (angular band)
  refine ⟨zero_lt_one,hp,by linarith,by norm_num,le_rfl,hx,φ,μ,hm,hμ,hl,?_,?_⟩
  · have ha := ae_of_ae_map (μ := μ) (f := fun x : Plane => ‖x‖) (by fun_prop) he
    filter_upwards [ha] with ξ hξ
    exact or_iff_not_imp_right.mpr (fun h => hξ (by linarith))
  · exact (integral_G_eq μ).symm.trans hs

def remark (X : Marked) (w : X.Site → ℂ) (hw : ∀ i, ‖w i‖ = 1) : Marked :=
  { X with mark := w, unit := hw }

theorem triangle_peak {X : Marked} {μ ν ρ : Measure Plane}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {φ : ℕ → ℕ}
    (hx : X.Admissible (√3/2) (1/√3)) (hm : StrictMono φ)
    (hμ : LocalLimit (spec X (√3/2) X.mark ∘ φ) μ)
    (d : Estimates μ ν ρ (1/√3) (1/√3) (1/√3) (√3/2)) :
    Peak X (√3/2) (1/√3) (1/√3/2) := by
  let r : ℝ := 1/√3
  let s := r/2
  have hr : 1/2 ≤ r := by
    unfold r
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hr' : r < 1 := by
    unfold r
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ)]
  have hs : 0 < s := by unfold s; linarith
  have hs' : s ≤ 1/2 := by unfold s; linarith
  have ht : r < 1/2+s := by unfold s; linarith
  have hg : ∀ᵐ ξ ∂μ, 1/2 ≤ ‖ξ‖ := d.first.support.mono fun _ h => hr.trans h
  have hg' : ∀ᵐ ξ ∂ν, 1/2 ≤ ‖ξ‖ := d.second.support.mono fun _ h => hr.trans h
  have hgμ := G_le μ hs hs' hg d.first.cap
  have hgν := G_le ν hs hs' hg' d.second.cap
  have hpair := d.two s s hs.le hs' hs.le hs' (by unfold s r; linarith)
  rw [gain_eq μ hs hs' hg,gain_eq ν hs hs' hg'] at hpair
  have hgap : ∀ᵐ t ∂radial μ, r ≤ t := ae_map_norm_ge μ d.first.support
  have hgap' : ∀ᵐ t ∂radial ν, r ≤ t := ae_map_norm_ge ν d.second.support
  have h1 := Lens.L_le_gain hs hs' hr hgap hgμ
  have h2 := Lens.L_le_gain hs hs' hr hgap' hgν
  have heq : Lens.gain s (radial μ) = Lens.L s r :=
    (Triangle.gains_eq_center h1 h2 (by rw [add_assoc]; exact hpair)).1
  obtain ⟨hav,hcircle,_⟩ := Lens.gain_eq_imp hs hs' hr ht hgap
    (Lens.integrable_G hs) hgμ heq
  refine ⟨by positivity,by positivity,ht,hs,hs',hx,φ,μ,hm,inferInstance,hμ,?_,?_⟩
  · have ha := ae_of_ae_map (μ := μ) (f := fun x : Plane => ‖x‖) (by fun_prop) hcircle
    filter_upwards [ha] with ξ hξ
    exact or_iff_not_imp_right.mpr (fun h => hξ (lt_of_not_ge h))
  · exact (Moving.integral_G μ hs hs' hg).symm.trans hav

end MarkedGaps
