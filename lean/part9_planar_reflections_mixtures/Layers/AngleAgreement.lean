-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Shared
public import Layers.Prior.BoxesRounding

public section

namespace Layers.Integer
open MarkedGaps

/-! Version 1.00. The signed loop computes the rounded angle of Y.
Each new lower power is at most half its predecessor. Thus even a
subtraction leaves the total at least as large as the new lower power. -/

private theorem cast_ceil (a d : ℕ) (hd : 0 < d) :
    ceilRatio a d = (Boxes.ceilDiv a d : ℤ) := by
  rw [Boxes.ceilDiv, Int.natCast_ediv, Int.natCast_sub (by omega)]
  rfl

private theorem cast_half (n d : ℕ) (hd : 0 < d) :
    halfTangent n d = (Boxes.halfTan n d : ℤ) := by
  rw [Boxes.halfTan, Boxes.rt_eq, Nat.mul_comm Boxes.M]
  exact cast_ceil (n * Boxes.M) (d + Nat.sqrt (n * n + d * d)) (Nat.add_pos_left hd _)

private theorem power_halves (p q : ℕ) (hq : q ≤ 415000000) :
    2 * (p * q * q / Boxes.S) ≤ p := by
  have hs : 2 * (q * q) ≤ Boxes.S :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hq hq)).trans (by decide)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Boxes.S by decide)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)).trans (by
    rw [Nat.mul_assoc p, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left p hs)

private theorem step_agrees (q j fuel : ℕ) (t : Boxes.Taylor)
    (hq : q ≤ 415000000) (ht : t.p ≤ t.B) :
    (t.step q j).p ≤ (t.step q j).B ∧
    angleLoop (sq q) (fuel + 1) j t.p t.P t.B =
      angleLoop (sq q) fuel (j + 1) (t.step q j).p (t.step q j).P (t.step q j).B := by
  let p := t.p * q * q / Boxes.S
  let P := Boxes.ceilDiv (t.P * q * q) Boxes.S
  let d := 2 * j + 1
  have hp : 2 * p ≤ t.p := power_halves t.p q hq
  have hdiv := Nat.div_le_self p d
  have hP : ceilRatio (t.P * (q : ℤ) * q) S = P :=
    cast_ceil (t.P * q * q) Boxes.S (by decide)
  have hterm : ceilRatio P (2 * (j : ℤ) + 1) = (Boxes.ceilDiv P d : ℤ) :=
    cast_ceil P d (Nat.succ_pos _)
  rw [angleLoop]
  simp only [sq, ← mul_assoc, hP, hterm, Boxes.Taylor.step]
  change p ≤ (bif (j % 2).beq 1 then t.B - p / d else t.B + Boxes.ceilDiv P d) ∧
    angleLoop _ fuel _ ↑p ↑P
        (if (↑(j % 2) : ℤ) = ↑(1 : ℕ) then ↑t.B - ↑(p / d) else ↑(t.B + Boxes.ceilDiv P d)) =
      angleLoop _ fuel _ ↑p ↑P
        ↑(bif (j % 2).beq 1 then t.B - p / d else t.B + Boxes.ceilDiv P d)
  simp only [Int.natCast_inj, ← Nat.beq_eq]
  cases (j % 2).beq 1 <;>
    simp [Int.natCast_sub (show p / d ≤ t.B by omega)] <;> omega

private theorem loop_agrees (q fuel j : ℕ) (hq : q ≤ 415000000)
    (ht : (Boxes.series q j).p ≤ (Boxes.series q j).B) :
    angleLoop (sq q) fuel ↑(j + 1) (Boxes.series q j).p (Boxes.series q j).P
      (Boxes.series q j).B = (↑(4 * (Boxes.series q (j + fuel)).B) : ℤ) := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨hp, he⟩ := step_agrees q (j + 1) fuel (Boxes.series q j) hq ht
    rw [he, show j + (fuel + 1) = j + 1 + fuel by omega]
    exact ih (j + 1) hp

private theorem angle_nat (n d : ℕ) (hd : 0 < d) :
    angle n d = some (Boxes.angle n d : ℤ) := by
  let q := Boxes.quarter n d
  have hq : halfTangent (halfTangent n d) M = (q : ℤ) := by
    rw [cast_half n d hd]
    exact cast_half (Boxes.halfTan n d) Boxes.M (by decide)
  have hbound : (q : ℤ) ≤ 415000000 := by exact_mod_cast Boxes.quarter_le n d
  simp [angle, guard, hd, hq, hbound]
  exact loop_agrees q 10 0 (Boxes.quarter_le n d) le_rfl

/-- A successful signed angle equals the frozen natural-number angle. -/
theorem angle_eq {n d t : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (h : angle n d = some t) :
    t = (MarkedGaps.Boxes.angle n.toNat d.toNat : ℤ) := by
  have ha := angle_nat n.toNat d.toNat (by omega)
  rw [Int.toNat_of_nonneg hn, Int.toNat_of_nonneg hd.le, h] at ha
  exact Option.some.inj ha

/-- Transfer the certified arctangent upper bound from Y. -/
theorem yAngleBound : YAngleBound := by
  intro n d t hn hd h
  rw [angle_eq hn hd h, mul_comm]
  have ha := Boxes.angle_upper n.toNat d.toNat (by omega)
  rw [← Int.cast_natCast, ← Int.cast_natCast d.toNat, Int.toNat_of_nonneg hn,
    Int.toNat_of_nonneg hd.le] at ha
  rw [Int.cast_natCast]
  exact ha

end Layers.Integer
