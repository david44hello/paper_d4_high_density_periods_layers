-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Vanish
public import MarkedGaps.FieldLimit

/-!
# From countably many tests to field identities
Version 1.00. The same family of tests works for every admissible configuration at a given contact.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Vanish.Arc
open Real Filter Fields ArcFTC Modulation TopologicalSpace FourierTransform
open scoped Topology

variable {X : Marked} {u h s α : ℝ} (a : Arc h s α)

/-- Test zero recovers the mark. The two following tests for each shift
recover the rotation and the vanishing radial factor. -/
def tests (u : ℝ) : ℕ → Observation
  | 0 => a.base u
  | n+1 => if n % 2 = 0 then a.shift (denseSeq Plane (n/2))
            else a.turnTest (denseSeq Plane (n/2))

theorem generated (u : ℝ) (n : ℕ) : Generated u h s (a.tests u n) := by
  cases n with
  | zero => exact a.generated_base u
  | succ n =>
    rw [tests]
    split
    · exact a.generated_shift _ _
    · exact a.generated_turn _ _

def Exact (X : Marked) (u : ℝ) := ∀ n, Matches X (a.tests u n)

theorem marks (hm : a.Exact X u) (i : X.Site) :
    value X a.χ (X.pos i) = (u : ℂ) * ((π/α : ℝ) : ℂ) * X.mark i :=
  sub_eq_zero.mp (hm 0 i)

include a in
theorem factor_ne (hu : 0 < u) : (u : ℂ) * ((π/α:ℝ):ℂ) ≠ 0 := by
  have ha := a.ha
  positivity

theorem continuous_value (hx : X.TranslationBounded) (f : Test) :
    Continuous (value X f) :=
  Tail.continuous_sum hx (fun i => (X.unit i).le) (𝓕 f)

theorem null (hx : X.Admissible u h) (hu : 0 < u) (hm : a.Exact X u) (x : Plane) :
    value X a.ψ x = 0 := by
  obtain ⟨i⟩ := Cutoff.nonempty_site_of_gap X u hu hx.2.1
  have hc : Continuous (fun t => value X a.ψ (X.pos i + t)) :=
    (continuous_value hx.1 _).comp (continuous_const.add continuous_id)
  have he : (fun t => value X a.ψ (X.pos i + t)) = fun _ => 0 := by
    apply (denseRange_denseSeq Plane).equalizer hc continuous_const
    funext n
    have htest : a.tests u (2*n+1) = a.shift (denseSeq Plane n) := by
      rw [tests,ite_eq_left (by omega),show 2*n/2 = n by omega]
    have hq := hm (2*n+1)
    rw [htest] at hq
    have hi := hq i
    simp only [error,shift,value_modulate,zero_mul,sub_zero] at hi
    exact hi
  simpa using congrFun he (x-X.pos i)

theorem rotation (hx : X.TranslationBounded) (hm : a.Exact X u) (i : X.Site) (x : Plane) :
    value X a.χ (X.pos i + x) = value X a.χ (X.pos i + rot (2*α) x) := by
  have hc : Continuous (fun t => value X a.χ (X.pos i + t)) :=
    (continuous_value hx _).comp (continuous_const.add continuous_id)
  have he : (fun t => value X a.χ (X.pos i + t)) =
      (fun t => value X a.χ (X.pos i + rot (2*α) t)) := by
    apply (denseRange_denseSeq Plane).equalizer hc (hc.comp (rot (2*α)).continuous)
    funext n
    have htest : a.tests u (2*n+1+1) = a.turnTest (denseSeq Plane n) := by
      rw [tests,ite_eq_right (by omega),show (2*n+1)/2 = n by omega]
    have hq := hm (2*n+1+1)
    rw [htest] at hq
    have hi := hq i
    simp only [error,turnTest,value_sub hx,value_modulate,zero_mul,sub_zero,sub_eq_zero] at hi
    exact hi
  exact congrFun he x

theorem realize (hx : X.Admissible u h) (t : ℕ → Plane)
    (ht : ∀ j, ∀ R δ : ℝ, 0<R → 0<δ →
      ∀ᶠ n in atTop, ∀ i : X.Site, ‖X.pos i + t n‖ < R → ‖error X (a.tests u j) i‖ < δ) :
    ∃ Y : Marked, X.TranslatedLimit Y ∧ Y.Admissible u h ∧ a.Exact Y u := by
  obtain ⟨Y,hl,hy,hm⟩ := FieldLimit.exists_matching_limit hx t
  exact ⟨Y,hl,hy,fun j => hm _ (fun R hR δ hδ => ht j R δ hR hδ)⟩

end MarkedGaps.Vanish.Arc
