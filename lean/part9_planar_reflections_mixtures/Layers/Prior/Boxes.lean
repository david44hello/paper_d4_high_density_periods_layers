-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace MarkedGaps.Boxes

/-! # Integer upper bounds for angles -/

def M : ℕ := 1000000000
def S : ℕ := M * M
def Pi : ℕ := 3141592653

/-- Four Newton steps, with no hypotheses on the starting value. -/
def refineRoot (n a : ℕ) : ℕ :=
  let b := (a + n / a) / 2
  let c := (b + n / b) / 2
  let d := (c + n / c) / 2
  (d + n / d) / 2

/-- Most radicands are on one of two scales. Check both squares after
eight steps and use the general square root if the estimate missed. -/
def rt (n : ℕ) : ℕ :=
  let a := bif n.ble (2 * S) then M else S
  let r := refineRoot n (refineRoot n a)
  bif (r * r).ble n && n.blt ((r + 1) * (r + 1)) then r else Nat.sqrt n

theorem rt_eq (n : ℕ) : rt n = Nat.sqrt n := by
  unfold rt
  dsimp only
  generalize refineRoot n _ = r
  cases h : (r * r).ble n && n.blt ((r + 1) * (r + 1)) with
  | false => rfl
  | true =>
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact Nat.eq_sqrt.mpr h

def ceilDiv (a d : ℕ) : ℕ := (a + d - 1) / d

def halfTan (n d : ℕ) : ℕ := ceilDiv (M * n) (d + rt (n * n + d * d))

def quarter (n d : ℕ) : ℕ := halfTan (halfTan n d) M

/-- Bounds on the current power, and upper bound on the partial sum. -/
structure Taylor where
  p : ℕ
  P : ℕ
  B : ℕ

def Taylor.step (t : Taylor) (q j : ℕ) : Taylor :=
  let p := t.p * q * q / S
  let P := ceilDiv (t.P * q * q) S
  let d := 2 * j + 1
  ⟨p, P, bif (j % 2).beq 1 then t.B - p / d else t.B + ceilDiv P d⟩

def series (q : ℕ) : ℕ → Taylor
  | 0 => ⟨q, q, q⟩
  | j + 1 => (series q j).step q (j + 1)

def angle (n d : ℕ) : ℕ := 4 * (series (quarter n d) 10).B

end MarkedGaps.Boxes
