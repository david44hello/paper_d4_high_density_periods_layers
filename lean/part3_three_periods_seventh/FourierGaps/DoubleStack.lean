-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwinHeights
public import FourierGaps.CommonBasis
public import FourierGaps.DoubleGap
import all FourierGaps.ShortestLabel

/-!
# The horizontal period case
Version 1.00. A shortest reciprocal vector produces the weighted gap needed to
split the heights. Both phase sequences use one and the same horizontal lattice.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

structure DoubleStack (D : Stack X u) (b : Frame) where
  fixed : ∀ i, D.b i = b
  t : ℝ
  τ : ℝ
  lower : 0 ≤ τ
  upper : τ < 1/(u/2)
  e : ℤ × Bool ≃ D.I
  heights : ∀ n i, D.height (e (n,i)) = t + (n:ℝ)/(u/2) + if i then τ else 0

theorem double_stack (hu : 2 ≤ u) (hu' : u ≤ Real.sqrt 6)
    (hp : ThreePeriods X u) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    ∃ (D : Stack X u) (b : Frame), Nonempty (DoubleStack D b) := by
  obtain ⟨D,b,hb⟩ := Stack.fixed hp
  have hu0 : 0 < u := by linarith only [hu]
  have hi : Nonempty D.I := by
    by_contra! he
    have hI : Nonempty X.Site := gap_site hg
    obtain ⟨i⟩ := hI
    exact he.false (D.e.symm i).1
  obtain ⟨i⟩ := hi
  have hn := D.normal i
  rw [hb] at hn
  obtain ⟨x,hx,hm,hb'⟩ := Progression.shortest_in_spectrum hn
  have he : covol b = 2*u := (congrArg covol (hb i)).symm.trans (D.vol i)
  rw [he] at hb'
  have h6 := (le_div_iff₀ (by positivity : 0 < (2*u)^2)).mp hb'
  obtain ⟨hl,hr⟩ := twin_rates (b := ‖x‖) hu hu' (by linarith only [h6])
  have hw (j : D.I) : ‖D.mode x j‖ = 1 := by
    rw [Stack.mode,hb,modeAt,ite_eq_left hx,phase_norm]
  have hh : Real.sqrt (1-‖x‖^2) ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨zero_le_one,by nlinarith only [sq_nonneg ‖x‖]⟩
  obtain ⟨t,τ,hτ,hτ',e,he'⟩ := twin_heights hu hh hr (D.bounded ht) hw
    (D.unweighted hu0 ht hg) (D.weighted hu0 ht hg hx.1 (norm_pos_iff.mp hm.1)
      (by nlinarith only [hl]))
  exact ⟨D,b,⟨⟨hb,t,τ,hτ,hτ',e,he'⟩⟩⟩

namespace DoubleStack
variable (P : DoubleStack D b)

def point (n : ℤ) (i : Bool) := D.p (P.e (n,i))
def offset := P.point 0 true - P.point 0 false
def stepVector := P.point 1 false - P.point 0 false
def seq (x : E4) (i : Bool) (n : ℤ) := phase4 (P.point n i) x
def delta := u/2 * P.τ
def lift (x : E4) (m : ℤ) := x + (u/2 * ((m:ℝ) - ⟪P.stepVector,x⟫_ℝ)) • D.v
def coherent (x : E4) := x ∈ spectrum3 D.v b ∧ paired (P.seq x false) (P.seq x true)

include P in
theorem normal : NormalFrame D.v b := P.fixed (P.e (0,false)) ▸ D.normal (P.e (0,false))

include P in
theorem volume : covol b = 2*u := (congrArg covol (P.fixed (P.e (0,false)))).symm.trans (D.vol _)

theorem point_height (n : ℤ) (i : Bool) :
    ⟪D.v,P.point n i⟫_ℝ = P.t + (n:ℝ)/(u/2) + if i then P.τ else 0 := P.heights n i

theorem offset_height : ⟪D.v,P.offset⟫_ℝ = P.τ := by
  simp [offset,inner_sub_right,point_height]

theorem step_height : ⟪D.v,P.stepVector⟫_ℝ = 1/(u/2) := by
  simp [stepVector,inner_sub_right,point_height]

theorem seq_unit (x : E4) (i : Bool) (n : ℤ) : ‖P.seq x i n‖ = 1 := phase_norm _ _

theorem delta_lt (hu : 0 < u) : P.delta < 1 := by
  rw [delta,mul_comm]
  exact (lt_div_iff₀ (half_pos hu)).mp P.upper

end DoubleStack
end FourierGaps
