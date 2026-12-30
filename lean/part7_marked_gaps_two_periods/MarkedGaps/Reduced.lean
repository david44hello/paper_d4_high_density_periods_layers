-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.ThreeLabels
public import MarkedGaps.Horizontal
public import MarkedGaps.Packing

/-!
# The two reciprocal shapes in four-space
Version 1.00. The planar certificate is used only in the lower bound for intensity.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Reduced
open FourierGaps D4GaussianOptimality MeasureTheory Real Window PeriodPlane Spectral

variable {X : Config} {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4} {p q v w : Plane}
    (hx : X.UnitGap) (h : Coordinates X a b ih iv p q v w)
    (D : Orbits.Decomposition X ih iv p q)

def label (r : Plane) (i : D.Y.Site) : ℂ := wave (D.off i) r

theorem label_unit (r : Plane) (i : D.Y.Site) : ‖label D r i‖ = 1 :=
  WindowLimit.norm_wave _ _

theorem height (x : ℝ) : √(max 0 (1-x)) = Square.h x := by
  unfold Square.h
  rcases le_total 0 (1-x) with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h,Real.sqrt_zero,Real.sqrt_eq_zero_of_nonpos h]

theorem height_cap (x : ℝ) (hx : 0 ≤ x) : Square.h x ≤ 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩

include hx h

theorem data : ThreeLabels.Data D.Y (label D v) (label D w) (area a b / 2)
    (Square.h (‖v‖^2)) (Square.h (‖w‖^2)) (Square.e (‖v-w‖^2)) := by
  have hi := h.toReducedPair.reciprocal_independent
  have hv : v ∈ Submodule.span ℤ ({v,w} : Set Plane) := Submodule.subset_span (by simp)
  have hw : w ∈ Submodule.span ℤ ({v,w} : Set Plane) := Submodule.subset_span (by simp)
  have hn : v ≠ w := hi.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨half_pos h.area_pos,Horizontal.unit_gap_real hx h D,label_unit D v,label_unit D w,?_,?_,
    Horizontal.cross_gap hx h D hv hw hn⟩
  · rw [← height]
    exact Horizontal.nonzero_gap hx h D hv (hi.ne_zero 0)
  · rw [← height]
    exact Horizontal.nonzero_gap hx h D hw (hi.ne_zero 1)

include D in
theorem lower (cert : Packing.OpenAICertificate) : √3 / 2 ≤ area a b / 2 := by
  have hd := data hx h D
  apply Packing.intensity_bound cert hd.hu hd.gap
  intro ε hε he z
  exact Bessel.half hd.hu hd.gap (WindowBump.normalized hε he hd.gap) (by simp) z

theorem measures :
    ∃ (φ : ℕ → ℕ) (μ ν ρ : Measure Plane), StrictMono φ ∧
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ IsFiniteMeasure ρ ∧
      WeakLimit.LocalLimit (Planar.spec D.Y (area a b/2) (label D v) ∘ φ) μ ∧
      Estimates μ ν ρ (Square.h (‖v‖^2)) (Square.h (‖w‖^2)) (Square.e (‖v-w‖^2))
        (area a b/2) := by
  have he : Square.e (‖v-w‖^2) ≤ 2 := by
    unfold Square.e
    rw [height]
    exact height_cap _ (sq_nonneg _)
  obtain ⟨φ,μ,ν,ρ,hφ,hμ,hν,hρ,hl,_,_,hd⟩ := ThreeLabels.exact_estimates (data hx h D)
    (height_cap _ (sq_nonneg _)) (height_cap _ (sq_nonneg _)) he
  exact ⟨φ,μ,ν,ρ,hφ,hμ,hν,hρ,hl,hd⟩

include D in
theorem shapes (cert : Packing.OpenAICertificate) (hle : area a b ≤ 2) :
    (‖v‖^2 = 2/3 ∧ ‖w‖^2 = 2/3 ∧ ‖v-w‖^2 = 2/3 ∧ area a b = √3) ∨
    (‖v‖^2 = 1/2 ∧ ‖w‖^2 = 1/2 ∧ ‖v-w‖^2 = 1 ∧ area a b = 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hd⟩ := measures hx h D
  obtain ⟨hxy,hyz,hz⟩ := h.toReducedPair.ordered
  have hl := lower hx h D cert
  rcases classify hd (sq_pos_of_pos h.toReducedPair.norm_pos) hxy hyz hz
      (half_pos h.area_pos) (by linarith) hl h.toReducedPair.det with
    ⟨hx',hy,hz',he⟩|⟨hx',hy,hz',he⟩
  · exact .inl ⟨hx',hy,hz',by linarith⟩
  · exact .inr ⟨hx',hy,hz',by linarith⟩

end MarkedGaps.Reduced
