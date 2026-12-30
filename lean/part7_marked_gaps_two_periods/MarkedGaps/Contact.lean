-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Peak

/-!
# The selected marking at an endpoint
Version 1.00. Both possible shapes attain the angular comparison. Retain the same horizontal offsets in the two cases.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Reduced
open MeasureTheory Real FourierGaps D4GaussianOptimality PeriodPlane

variable {X : Config} {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4} {p q v w : Plane}
    (hx : X.UnitGap) (h : Coordinates X a b ih iv p q v w)
    (D : Orbits.Decomposition X ih iv p q)

def transverse (v : Plane) := remark D.Y (label D v) (label_unit D v)

theorem third : Square.h (2/3) = 1/√3 := by
  rw [Square.h,show (1:ℝ)-2/3 = 1/3 by norm_num,Real.sqrt_div (by norm_num),Real.sqrt_one]

theorem half : Square.h (1/2) = 1/√2 := by
  rw [Square.h,show (1:ℝ)-1/2 = 1/2 by norm_num,Real.sqrt_div (by norm_num),Real.sqrt_one]

include hx h

theorem admitted : (transverse D v).Admissible (area a b/2) (Square.h (‖v‖^2)) :=
  ⟨D.bounded,(data hx h D).gap,(data hx h D).gw⟩

theorem contact (cert : Packing.OpenAICertificate) (hle : area a b ≤ 2) :
    Peak (transverse D v) 1 (1/√2) (1/2) ∨
    Peak (transverse D v) (√3/2) (1/√3) (1/√3/2) := by
  have hh := admitted hx h D
  obtain ⟨φ,μ,ν,ρ,hφ,hμ,hν,hρ,hl,hd⟩ := measures hx h D
  obtain ⟨hxy,hyz,hz⟩ := h.toReducedPair.ordered
  rcases Spectral.classify hd (sq_pos_of_pos h.toReducedPair.norm_pos) hxy hyz hz
    (half_pos h.area_pos) (by linarith) (lower hx h D cert) h.toReducedPair.det with
    ⟨h1,h2,h3,hu⟩|⟨h1,h2,h3,hu⟩
  · right
    rw [hu,h1,third] at hh
    rw [hu] at hl
    have he : Square.e (2/3) = 1/√3 := (height _).trans third
    rw [hu,h1,h2,h3,third,he] at hd
    exact triangle_peak hh hφ hl hd
  · left
    rw [hu,h1,half] at hh
    exact peak_square hh

end MarkedGaps.Reduced
