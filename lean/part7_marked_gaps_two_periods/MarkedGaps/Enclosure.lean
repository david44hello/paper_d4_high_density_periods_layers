-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import MarkedGaps.Boxes
public import MarkedGaps.Determinant

/-!
# Soundness of the subdivision and its determinant tests
Version 1.00. The real variables are unscaled. Each integer gain is tested against the same real intensity.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Enclosure
open Boxes

theorem scaled_det {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (det a b c : ℝ) = Determinant.det a b c := by
  have hcut : a+b-c ≤ a := by omega
  have hsq : (a+b-c)*(a+b-c) ≤ 4*a*b := calc
    _ ≤ a*b := Nat.mul_le_mul hcut (hcut.trans hab)
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  unfold det Determinant.det
  rw [Nat.cast_sub hsq]
  by_cases h : c ≤ a + b
  · rw [Nat.cast_mul (a+b-c), Nat.cast_sub h, Nat.cast_add]
    rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
    push_cast
    ring
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), max_eq_left (sub_nonpos.mpr
      (by exact_mod_cast le_of_not_ge h))]
    push_cast
    ring

theorem scale (x y z : ℝ) :
    Determinant.det (x * M) (y * M) (z * M) = Determinant.det x y z * S := by
  unfold Determinant.det S
  have hm := max_mul_of_nonneg (0 : ℝ) (x+y-z) (Nat.cast_nonneg (α := ℝ) M)
  rw [zero_mul] at hm
  rw [← add_mul, ← sub_mul, ← hm]
  push_cast
  ring

theorem corners {x y z : ℝ} {B : Box} (hxy : x ≤ y) (hyz : y ≤ z)
    (hb : B.Valid) (hin : B.Contains x y z) :
    B.low ≤ Determinant.det x y z * (S : ℝ) ∧
      Determinant.det x y z * (S : ℝ) ≤ B.high := by
  obtain ⟨ha,hb,hc,hd,_⟩ := hb
  obtain ⟨hx,hx',hy,hy',hz,hz'⟩ := hin
  rw [Box.low, Box.high, scaled_det ha hb, scaled_det hc hd, ← scale]
  have hmid := And.intro ((Nat.cast_nonneg _).trans hx)
    (And.intro (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg M))
      (mul_le_mul_of_nonneg_right hyz (Nat.cast_nonneg M)))
  exact ⟨Determinant.det_mono ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb⟩
    hmid hx hy hz, Determinant.det_mono hmid
    ⟨Nat.cast_nonneg _,by exact_mod_cast hc,by exact_mod_cast hd⟩ hx' hy' hz'⟩

theorem gain_possible {u D : ℝ} {low extra : ℕ}
    (hu : 0 < u) (hu' : u ≤ 1) (hD : D = 1 / u ^ 2)
    (hlo : (low : ℝ) ≤ D * S)
    (gain : Real.pi / 4 + (extra : ℝ) / M ≤ u) : ¬ Excluded extra low := by
  have hm : 0 < (M : ℝ) := by norm_num [M]
  have hs : 0 < (S : ℝ) := by norm_num [S,M]
  have hp : ((Pi / 4 : ℕ) : ℝ) ≤ Real.pi / 4 * (M : ℝ) := by
    norm_num [Pi,M]
    linarith [Real.pi_gt_d20]
  have h : ((Pi / 4 + extra : ℕ) : ℝ) ≤ u * M := by
    rw [Nat.cast_add]
    have := (div_le_iff₀ hm).mp (le_sub_left_of_add_le gain)
    linarith
  have hup := h.trans (by simpa using mul_le_mul_of_nonneg_right hu' hm.le :
      u * M ≤ (M : ℝ))
  have hsq : ((Pi / 4 + extra : ℕ) : ℝ)^2 * low ≤ (S : ℝ)*S := by
    calc
      _ ≤ (u * (M : ℝ)) ^ 2 * (D * S) := mul_le_mul
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2) hlo (Nat.cast_nonneg _) (sq_nonneg _)
      _ = _ := by rw [hD]; unfold S; push_cast; field_simp
  intro hbad
  rcases hbad with hl | hg
  · exact (not_lt.mpr (show Pi / 4 + extra ≤ M by exact_mod_cast hup)) hl
  · rw [sq] at hsq
    exact (not_lt.mpr (show (Pi / 4 + extra) * (Pi / 4 + extra) * low ≤ S * S by
      exact_mod_cast hsq)) hg

/-- The tests leave only the two neighborhoods once all three integer gains
are bounded by their real counterparts. -/
theorem localize {x y z u : ℝ} (hx : 1/2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ x+y) (hu : 0 < u) (hu' : u ≤ 1) (hmin : Real.sqrt 3 / 2 ≤ u)
    (hd : Determinant.det x y z = 1/u^2)
    (hg : ∀ B : Box, B.Valid → B.Contains x y z →
      Real.pi/4 + (B.single : ℝ)/M ≤ u ∧ Real.pi/4 + (B.double : ℝ)/M ≤ u ∧
      Real.pi/4 + (B.pair : ℝ)/M ≤ u) : Hex x y z ∨ Square y z := by
  have hD : 1 ≤ Determinant.det x y z ∧ Determinant.det x y z ≤ 4/3 := by
    rw [hd, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have hlo := pow_le_pow_left₀ (by positivity) hmin 2
    rw [div_pow,Real.sq_sqrt (by norm_num)] at hlo
    constructor <;> nlinarith
  obtain ⟨h1,h2,h3⟩ := Determinant.bounds hx hxy hyz hz hD
  have hi : initial.Contains x y z := by
    norm_num [Box.Contains,initial,M]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rcases cover hxy hyz hi with ht|hs|⟨B,hb,hin,hrej⟩
  · exact .inl ht
  · exact .inr hs
  have ⟨hlo,hhi⟩ := corners hxy hyz hb hin
  have hs : 0 < (S:ℝ) := by norm_num [S,M]
  obtain ⟨g1,g2,g3⟩ := hg B hb hin
  exfalso
  rcases hrej with h|h|h|h|h
  · have h' : (B.high:ℝ) < S := by exact_mod_cast h
    nlinarith [hD.1]
  · have h' : 4*(S:ℝ) < 3*B.low := by exact_mod_cast h
    nlinarith [hD.2]
  · exact gain_possible hu hu' hd hlo g1 h
  · exact gain_possible hu hu' hd hlo g2 h
  · exact gain_possible hu hu' hd hlo g3 h

end MarkedGaps.Enclosure
