-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame
import all FourierGaps.AcuteFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

private theorem double_period_rotate (b : Frame) (m : Fin 3 → ℤ) (i : Fin 3) :
    ∃ j k : Fin 3, LayerFrame.Same b ![b i, b j, b k] ∧
      shift b m = (m i : ℝ) • b i + (m j : ℝ) • b j + (m k : ℝ) • b k := by
  have h012 : LayerFrame.Same b ![b 0, b 1, b 2] := by
    have he : ![b 0, b 1, b 2] = b := by
      funext j
      fin_cases j <;> rfl
    rw [he]
    exact ⟨rfl, rfl⟩
  have h120 := h012.trans (acute_cycle (b 0) (b 1) (b 2))
  have h201 := h120.trans (acute_cycle (b 1) (b 2) (b 0))
  have hm : shift b m =
      (m 0 : ℝ) • b 0 + (m 1 : ℝ) • b 1 + (m 2 : ℝ) • b 2 := by
    simp [shift, Fin.sum_univ_three, add_assoc]
  fin_cases i
  · exact ⟨1, 2, h012, hm⟩
  · refine ⟨2, 0, h120, ?_⟩
    rw [hm,add_assoc,add_comm]
    rfl
  · refine ⟨0, 1, h201, ?_⟩
    rw [hm,add_comm _ ((m 2 : ℝ) • b 2),← add_assoc]
    rfl

private theorem double_period_shear (a u v : E4) (p q : ℤ) :
    LayerFrame.Same ![a, u, v]
      ![a + (p : ℝ) • u + (q : ℝ) • v, u, v] := by
  let d : Frame := LayerFrame.shear ![a, u, v] 0 1 p
  have he : LayerFrame.shear d 0 2 q =
      ![a + (p : ℝ) • u + (q : ℝ) • v, u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact (LayerFrame.shear_same ![a, u, v] (i := 0) (j := 1)
    (by decide) p).trans
      (LayerFrame.shear_same d (i := 0) (j := 2) (by decide) q)

-- An odd coordinate supplies a representative whose double is a basis vector.
private theorem double_period_pivot {b : Frame} {x : E4}
    (hx : x + x ∈ Set.range (shift b)) (hn : x ∉ Set.range (shift b)) :
    ∃ w u v : E4, LayerFrame.Same b ![w + w, u, v] ∧
      x - w ∈ Set.range (shift b) := by
  obtain ⟨m, hm⟩ := hx
  have hodd : ∃ i : Fin 3, Odd (m i) := by
    by_contra h
    have heven (i : Fin 3) : ∃ k : ℤ, m i = k + k :=
      (Int.even_or_odd (m i)).resolve_right (fun hi => h ⟨i, hi⟩)
    choose n hn' using heven
    have he : m = n + n := funext hn'
    rw [he, PeriodOrbits.shift_add] at hm
    apply hn
    refine ⟨n, ?_⟩
    apply smul_right_injective E4 (by norm_num : (2 : ℝ) ≠ 0)
    simpa only [two_smul] using hm
  obtain ⟨i, t, ht⟩ := hodd
  have ht' : m i = t + t + 1 := by omega
  obtain ⟨j, k, hs, he⟩ := double_period_rotate b m i
  let w : E4 := x - (t : ℝ) • b i
  have hw : w + w = b i + (m j : ℝ) • b j + (m k : ℝ) • b k := by
    calc
      w + w = x + x - ((t : ℝ) • b i + (t : ℝ) • b i) := by
        unfold w
        abel
      _ = b i + (m j : ℝ) • b j + (m k : ℝ) • b k := by
        rw [← hm, he, ht', Int.cast_add, Int.cast_add, Int.cast_one,
          add_smul, add_smul, one_smul]
        abel
  refine ⟨w, b j, b k, ?_, ?_⟩
  · rw [hw]
    exact hs.trans (double_period_shear (b i) (b j) (b k) (m j) (m k))
  · have hdiff : x - w = (t : ℝ) • b i := by
      unfold w
      abel
    rw [hdiff, ← hs.2]
    exact ⟨![t, 0, 0], by simp [shift, Fin.sum_univ_three]⟩

-- Doubling the first column multiplies the Gram determinant by four.
private theorem double_period_covol (w u v : E4) :
    covol ![w + w, u, v] = 2 * covol ![w, u, v] := by
  have hs (d : ℝ) :
      2 * Real.sqrt d = Real.sqrt ((2 : ℝ) ^ 2 * d) := by
    rw [Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  unfold covol
  rw [hs]
  apply congrArg Real.sqrt
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, inner_add_left, inner_add_right]
  ring

private theorem double_period_range (w u v y : E4) :
    y ∈ Set.range (shift ![w, u, v]) ↔
      y ∈ Set.range (shift ![w + w, u, v]) ∨
      y - w ∈ Set.range (shift ![w + w, u, v]) := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd (n 0) with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨![k, n 1, n 2], ?_⟩
      simp [shift, Fin.sum_univ_three, hk, add_smul, smul_add]
    · right
      have hk' : n 0 = k + k + 1 := by omega
      refine ⟨![k, n 1, n 2], ?_⟩
      simp [shift, Fin.sum_univ_three, hk', add_smul, smul_add]
      abel
  · rintro (⟨n, rfl⟩ | ⟨n, hn⟩)
    · refine ⟨![n 0 + n 0, n 1, n 2], ?_⟩
      simp [shift, Fin.sum_univ_three, add_smul, smul_add]
    · refine ⟨![n 0 + n 0 + 1, n 1, n 2], ?_⟩
      rw [← sub_add_cancel y w, ← hn]
      simp [shift, Fin.sum_univ_three, add_smul, smul_add]
      abel

theorem double_period {b : Frame} (hi : LinearIndependent ℝ b) {x : E4}
    (hx : x+x ∈ Set.range (shift b)) (hn : x ∉ Set.range (shift b)) :
    ∃ c : Frame, LinearIndependent ℝ c ∧ covol c = covol b / 2 ∧
      ∀ y, y ∈ Set.range (shift c) ↔ y ∈ Set.range (shift b) ∨ y-x ∈ Set.range (shift b) := by
  obtain ⟨w, u, v, hs, hw⟩ := double_period_pivot hx hn
  have hv : covol ![w, u, v] = covol b / 2 := by
    rw [← hs.1, double_period_covol]
    ring
  have hc : LinearIndependent ℝ ![w, u, v] := by
    apply LayerFrame.independent
    rw [hv]
    exact half_pos (LayerFrame.covol_pos hi)
  refine ⟨![w, u, v], hc, hv, ?_⟩
  intro y
  obtain ⟨n, hn'⟩ := hw
  have hcos : y - w ∈ Set.range (shift b) ↔
      y - x ∈ Set.range (shift b) := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m - n, ?_⟩
      have he : shift b (m - n) = shift b m - shift b n := by
        rw [eq_sub_iff_add_eq, ← PeriodOrbits.shift_add, sub_add_cancel]
      rw [he, hm, hn']
      abel
    · rintro ⟨m, hm⟩
      refine ⟨m + n, ?_⟩
      rw [PeriodOrbits.shift_add, hm, hn']
      abel
  rw [double_period_range, hs.2, hcos]

end FourierGaps
end
end
