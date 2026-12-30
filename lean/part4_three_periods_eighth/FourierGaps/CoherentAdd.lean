-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Coherence

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace

theorem spectrum3_zero (v : E4) (b : Frame) : (0 : E4) ∈ spectrum3 v b :=
  ⟨by simp, fun _ => ⟨0, by simp⟩⟩

theorem spectrum3_add {v : E4} {b : Frame} {x y : E4}
    (hx : x ∈ spectrum3 v b) (hy : y ∈ spectrum3 v b) :
    x + y ∈ spectrum3 v b := by
  refine ⟨?_, fun i => ?_⟩
  · rw [inner_add_right, hx.1, hy.1, add_zero]
  · obtain ⟨k, hk⟩ := hx.2 i
    obtain ⟨l, hl⟩ := hy.2 i
    refine ⟨k + l, ?_⟩
    rw [inner_add_left, hk, hl, Int.cast_add]

theorem spectrum3_neg {v : E4} {b : Frame} {x : E4}
    (hx : x ∈ spectrum3 v b) : -x ∈ spectrum3 v b := by
  refine ⟨?_, fun i => ?_⟩
  · rw [inner_neg_right, hx.1, neg_zero]
  · obtain ⟨k, hk⟩ := hx.2 i
    refine ⟨-k, ?_⟩
    rw [inner_neg_left, hk, Int.cast_neg]

theorem spectrum3_zsmul {v : E4} {b : Frame} {x : E4}
    (hx : x ∈ spectrum3 v b) (m : ℤ) :
    (m : ℝ) • x ∈ spectrum3 v b := by
  refine ⟨?_, fun i => ?_⟩
  · rw [real_inner_smul_right, hx.1, mul_zero]
  · obtain ⟨k, hk⟩ := hx.2 i
    refine ⟨m * k, ?_⟩
    rw [real_inner_smul_left, hk, Int.cast_mul]

namespace Progression

variable {X : Config} {u : ℝ} {D : Stack X u}

theorem coherent_zero (P : Progression D) : P.coherent (0 : E4) := by
  refine ⟨fun n => spectrum3_zero D.v (D.b (P.e n)), fun n => ?_⟩
  exact ⟨0, by simp⟩

variable {P : Progression D}

theorem coherent_add {x y : E4} (hx : P.coherent x) (hy : P.coherent y) :
    P.coherent (x + y) := by
  refine ⟨?_, fun n => ?_⟩
  · intro n
    exact spectrum3_add (v := D.v) (b := D.b (P.e n)) (hx.1 n) (hy.1 n)
  · obtain ⟨k, hk⟩ := hx.2 n
    obtain ⟨l, hl⟩ := hy.2 n
    refine ⟨k + l, ?_⟩
    rw [inner_add_right, hk, hl, Int.cast_add]

theorem coherent_neg {x : E4} (hx : P.coherent x) :
    P.coherent (-x) := by
  refine ⟨?_, fun n => ?_⟩
  · intro n
    exact spectrum3_neg (v := D.v) (b := D.b (P.e n)) (hx.1 n)
  · obtain ⟨k, hk⟩ := hx.2 n
    refine ⟨-k, ?_⟩
    rw [inner_neg_right, hk, Int.cast_neg]

theorem coherent_zsmul {x : E4} (hx : P.coherent x) (m : ℤ) :
    P.coherent ((m : ℝ) • x) := by
  refine ⟨?_, fun n => ?_⟩
  · intro n
    exact spectrum3_zsmul (v := D.v) (b := D.b (P.e n)) (hx.1 n) m
  · obtain ⟨k, hk⟩ := hx.2 n
    refine ⟨m * k, ?_⟩
    rw [real_inner_smul_right, hk, Int.cast_mul]

theorem coherent_span {b : Frame} (h : ∀ i, P.coherent (b i))
    {x : E4} (hx : x ∈ Set.range (shift b)) :
    P.coherent x := by
  obtain ⟨m, rfl⟩ := hx
  have hs (s : Finset (Fin 3)) :
      P.coherent (∑ i ∈ s, (m i : ℝ) • b i) := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty]
        exact coherent_zero P
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact coherent_add (coherent_zsmul (h i) (m i)) ih
  exact hs Finset.univ

end Progression
end FourierGaps
