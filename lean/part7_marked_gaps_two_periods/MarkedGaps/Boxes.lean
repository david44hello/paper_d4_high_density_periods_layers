-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace MarkedGaps.Boxes

/-!
# Integer subdivision for Part IV

Version 1.00. The input coordinates are squared lengths. The tree uses
integer arithmetic throughout. The theorem `certificate` computes the full
report, `leaf` gives the terminal box containing a point, and `cover` converts
the retention tests to real inequalities. The proof of the integer upper
bound for arctangents is in `MarkedGaps.BoxesRounding`.
-/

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

def disk (m : ℕ) : ℕ := Pi * m * m / S

/-- A squared height and a radius, both at scale M. -/
def gain (J m : ℕ) : ℕ :=
  bif J.blt (M / 4) || m.beq 0 then 0
  else bif ((m + M / 2) * (m + M / 2)).ble (J * M) then disk m
  else
    let a := J * M + S / 4 - m * m
    let b := J * M - S / 4 + m * m
    let c := rt (J * M * S - a * a)
    let N := 2 * (c / M) - angle (c + 1) a
    Pi * N / (4 * angle (c + 1) b)

/-- Two radii and a separation, all at scale M. Add the triangle
before subtracting the sector. A negative estimate can be replaced by zero. -/
def pairGain (m n E : ℕ) : ℕ :=
  let total := disk m + disk n
  bif (m + n).ble E || n.beq 0 then total
  else bif E.beq 0 then disk m
  else
    let c := rt (4 * m * m - E * E)
    total + E * c / (2 * M) - ceilDiv (2 * m * m * angle (c + 1) E) S

def det (x y z : ℕ) : ℕ := 4 * x * y - (x + y - z) * (x + y - z)

def Excluded (extra D : ℕ) : Prop :=
  let U := Pi / 4 + extra
  M < U ∨ S * S < U * U * D

def exclude (extra D : ℕ) : Bool :=
  let U := Pi / 4 + extra
  M.blt U || (S * S).blt (U * U * D)

theorem exclude_eq (extra D : ℕ) : exclude extra D = true ↔ Excluded extra D := by
  simp only [exclude, Excluded, Bool.or_eq_true, Nat.blt_eq]

structure Box where
  xl : ℕ
  yl : ℕ
  zl : ℕ
  xu : ℕ
  yu : ℕ
  zu : ℕ

def initial : Box := ⟨M / 2, M / 2, M / 2, 666666667, 800000000, 1500000000⟩

/-- A leaf accounts for one visit. An unresolved leaf has `ok = false`.
The seven counters record the first successful test in the prescribed order. -/
structure Report where
  ok : Bool := true
  visits : ℕ := 1
  depth : ℕ := 0
  empty : ℕ := 0
  determinant : ℕ := 0
  hexagon : ℕ := 0
  square : ℕ := 0
  single : ℕ := 0
  double : ℕ := 0
  pair : ℕ := 0
  deriving DecidableEq

def Report.join (l r : Report) : Report where
  ok := l.ok && r.ok
  visits := 1 + l.visits + r.visits
  depth := 1 + max l.depth r.depth
  empty := l.empty + r.empty
  determinant := l.determinant + r.determinant
  hexagon := l.hexagon + r.hexagon
  square := l.square + r.square
  single := l.single + r.single
  double := l.double + r.double
  pair := l.pair + r.pair

private theorem ok_cond (c : Bool) (l r : Report) :
    (bif c then l else r).ok = (bif c then l.ok else r.ok) := by cases c <;> rfl

private theorem cond_true_left (a b : Bool) :
    (bif a then true else b) = (a || b) := by cases a <;> rfl

namespace Box

def low (B : Box) := det B.xl B.yl B.zl
def high (B : Box) := det B.xu B.yu B.zu
def H (B : Box) := M - B.xu
def K (B : Box) := M - B.yu
def E (B : Box) := rt (M * (M - B.zu))
def single (B : Box) := gain B.H (M / 2)
def double (B : Box) := gain B.H (B.E / 2) + gain B.K (B.E / 2)
def pair (B : Box) := pairGain (rt (M * B.H) - M / 2) (rt (M * B.K) - M / 2) B.E

def Rejected (B : Box) : Prop :=
  B.high < S ∨ 4 * S < 3 * B.low ∨ Excluded B.single B.low ∨
  Excluded B.double B.low ∨ Excluded B.pair B.low

def tighten (B : Box) : Box :=
  let yl := max B.xl B.yl
  let yu := min B.yu B.zu
  ⟨B.xl, yl, max yl B.zl, min B.xu yu, yu, B.zu⟩

def classify (B : Box) : Report :=
  bif B.xu.blt B.xl || B.yu.blt B.yl || B.zu.blt B.zl then { empty := 1 }
  else bif B.high.blt S || (4 * S).blt (3 * B.low) then { determinant := 1 }
  else bif (2 * M - 3000000).ble (3 * B.xl) && (3 * B.zu).ble (2 * M + 3000000) then
    { hexagon := 1 }
  else bif B.yu.ble 520000000 && (937500000 : ℕ).ble B.zl then { square := 1 }
  else bif exclude B.single B.low then { single := 1 }
  else bif exclude B.double B.low then { double := 1 }
  else bif exclude B.pair B.low then { pair := 1 }
  else { ok := false }

def stop (B : Box) : Bool := B.classify.ok

inductive Axis where
  | x | y | z

def width (B : Box) : Axis → ℕ
  | .x => B.xu - B.xl
  | .y => B.yu - B.yl
  | .z => B.zu - B.zl

/-- Break ties by preferring the earlier coordinate. -/
def longest (B : Box) : Axis :=
  bif (B.width .y).ble (B.width .x) then
    bif (B.width .z).ble (B.width .x) then .x else .z
  else bif (B.width .z).ble (B.width .y) then .y else .z

def left (B : Box) : Axis → Box
  | .x => { B with xu := (B.xl + B.xu) / 2 }
  | .y => { B with yu := (B.yl + B.yu) / 2 }
  | .z => { B with zu := (B.zl + B.zu) / 2 }

def right (B : Box) : Axis → Box
  | .x => { B with xl := (B.xl + B.xu) / 2 }
  | .y => { B with yl := (B.yl + B.yu) / 2 }
  | .z => { B with zl := (B.zl + B.zu) / 2 }

end Box

/-- Fuel is the number of remaining bisections along one path. -/
def visit : ℕ → Box → Report
  | 0, B => B.tighten.classify
  | k + 1, B =>
    let T := B.tighten
    let i := T.longest
    bif T.stop then T.classify
    else bif (2 : ℕ).ble (T.width i) then
      (visit k (T.left i)).join (visit k (T.right i))
    else { ok := false }

def check (k : ℕ) (B : Box) : Bool := (visit k B).ok

theorem check_zero (B : Box) : check 0 B = B.tighten.stop := rfl

theorem check_succ (k : ℕ) (B : Box) :
    check (k + 1) B =
      (let T := B.tighten
       let i := T.longest
       T.stop || ((2 : ℕ).ble (T.width i) && check k (T.left i) && check k (T.right i))) := by
  simp only [check, visit, ok_cond, Report.join, Box.stop]
  cases B.tighten.classify.ok <;> cases (2 : ℕ).ble (B.tighten.width B.tighten.longest) <;> rfl

def Hex (x y z : ℝ) : Prop :=
  |x - 2/3| ≤ 1/1000 ∧ |y - 2/3| ≤ 1/1000 ∧ |z - 2/3| ≤ 1/1000

def Square (y z : ℝ) : Prop := y ≤ 52/100 ∧ 15/16 ≤ z

namespace Box

/-- The point is unscaled. Its multiple by M is enclosed by the integer corners. -/
def Contains (B : Box) (x y z : ℝ) : Prop :=
  B.xl ≤ x * (M : ℝ) ∧ x * (M : ℝ) ≤ B.xu ∧
  B.yl ≤ y * (M : ℝ) ∧ y * (M : ℝ) ≤ B.yu ∧
  B.zl ≤ z * (M : ℝ) ∧ z * (M : ℝ) ≤ B.zu

def Bounded (B : Box) : Prop :=
  M / 2 ≤ B.xl ∧ B.xu ≤ 666666667 ∧ B.yu ≤ 800000000 ∧ B.zu ≤ 1500000000

def Valid (B : Box) : Prop :=
  B.xl ≤ B.yl ∧ B.yl ≤ B.zl ∧ B.xu ≤ B.yu ∧ B.yu ≤ B.zu ∧ B.Bounded

variable {B : Box} {x y z : ℝ}

theorem Contains.corners (h : B.Contains x y z) :
    B.xl ≤ B.xu ∧ B.yl ≤ B.yu ∧ B.zl ≤ B.zu := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨Nat.cast_le.mp (h₁.trans h₂), Nat.cast_le.mp (h₃.trans h₄),
    Nat.cast_le.mp (h₅.trans h₆)⟩

theorem Contains.tighten (h : B.Contains x y z) (hxy : x ≤ y) (hyz : y ≤ z) :
    B.tighten.Contains x y z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hxy' := mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg (α := ℝ) M)
  have hyz' := mul_le_mul_of_nonneg_right hyz (Nat.cast_nonneg (α := ℝ) M)
  simp only [Contains, Box.tighten, Nat.cast_max, Nat.cast_min, max_le_iff, le_min_iff]
  exact ⟨h₁, ⟨h₂, hxy'.trans h₄, hxy'.trans (hyz'.trans h₆)⟩,
    ⟨h₁.trans hxy', h₃⟩, ⟨h₄, hyz'.trans h₆⟩,
    ⟨⟨h₁.trans (hxy'.trans hyz'), h₃.trans hyz'⟩, h₅⟩, h₆⟩

theorem Bounded.tighten (h : B.Bounded) : B.tighten.Valid := by
  simp only [Valid, Box.tighten, Bounded] at *
  omega

theorem Bounded.children (h : B.Bounded) (hin : B.Contains x y z) (i : Axis) :
    (B.left i).Bounded ∧ (B.right i).Bounded := by
  have := hin.corners
  cases i <;> simp only [left, right, Bounded] at * <;> omega

theorem Contains.children (h : B.Contains x y z) (i : Axis) :
    (B.left i).Contains x y z ∨ (B.right i).Contains x y z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  cases i with
  | x =>
    rcases le_total (x * (M : ℝ)) ↑((B.xl + B.xu) / 2) with h | h
    · exact .inl ⟨h₁,h,h₃,h₄,h₅,h₆⟩
    · exact .inr ⟨h,h₂,h₃,h₄,h₅,h₆⟩
  | y =>
    rcases le_total (y * (M : ℝ)) ↑((B.yl + B.yu) / 2) with h | h
    · exact .inl ⟨h₁,h₂,h₃,h,h₅,h₆⟩
    · exact .inr ⟨h₁,h₂,h,h₄,h₅,h₆⟩
  | z =>
    rcases le_total (z * (M : ℝ)) ↑((B.zl + B.zu) / 2) with h | h
    · exact .inl ⟨h₁,h₂,h₃,h₄,h₅,h⟩
    · exact .inr ⟨h₁,h₂,h₃,h₄,h,h₆⟩

def KeepHex (B : Box) : Prop := 2 * M - 3000000 ≤ 3 * B.xl ∧ 3 * B.zu ≤ 2 * M + 3000000

def KeepSquare (B : Box) : Prop := B.yu ≤ 520000000 ∧ 937500000 ≤ B.zl

def Resolved (B : Box) : Prop := B.KeepHex ∨ B.KeepSquare ∨ B.Rejected

theorem resolved_of_stop (hin : B.Contains x y z) (hs : B.stop = true) : B.Resolved := by
  obtain ⟨hx,hy,hz⟩ := hin.corners
  simp only [stop, classify, ok_cond, cond_true_left, Bool.or_false, exclude_eq,
    Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    not_lt.mpr hx, not_lt.mpr hy, not_lt.mpr hz, false_or, or_assoc] at hs
  rcases hs with h | h | h | h | h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr h)))

theorem KeepHex.bounds (h : B.KeepHex) (hin : B.Contains x y z)
    (hxy : x ≤ y) (hyz : y ≤ z) : Hex x y z := by
  obtain ⟨hl,hu⟩ := h
  have hl' : (1997000000 : ℝ) ≤ 3 * B.xl := by
    exact_mod_cast (show 1997000000 ≤ 3 * B.xl from hl)
  have hu' : 3 * (B.zu : ℝ) ≤ 2003000000 := by
    exact_mod_cast (show 3 * B.zu ≤ 2003000000 from hu)
  obtain ⟨hx,_,_,_,_,hz⟩ := hin
  norm_num [M] at hx hz
  simp only [Hex, abs_le]
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩ <;> linarith only [hl',hu',hx,hz,hxy,hyz]

theorem KeepSquare.bounds (h : B.KeepSquare) (hin : B.Contains x y z) : Square y z := by
  obtain ⟨hu,hl⟩ := h
  have hu' : (B.yu : ℝ) ≤ 520000000 := by exact_mod_cast hu
  have hl' : (937500000 : ℝ) ≤ B.zl := by exact_mod_cast hl
  obtain ⟨_,_,_,hy,hz,_⟩ := hin
  norm_num [M] at hy hz
  exact ⟨by linarith only [hy,hu'], by linarith only [hz,hl']⟩

end Box

/-- A successful check covers every ordered point by a nonempty terminal box.
No strictness or avoidance of splitting planes is required. -/
theorem leaf_of_check {k : ℕ} {B : Box} {x y z : ℝ} (h : check k B = true)
    (hb : B.Bounded) (hxy : x ≤ y) (hyz : y ≤ z) (hin : B.Contains x y z) :
    ∃ T : Box, T.Valid ∧ T.Contains x y z ∧ T.Resolved := by
  induction k generalizing B with
  | zero =>
    have ht := hin.tighten hxy hyz
    exact ⟨_, hb.tighten, ht, Box.resolved_of_stop ht h⟩
  | succ k ih =>
    have ht := hin.tighten hxy hyz
    have hv := hb.tighten
    simp only [check_succ, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with hs | ⟨⟨_,hl⟩,hr⟩
    · exact ⟨_, hv, ht, Box.resolved_of_stop ht hs⟩
    obtain ⟨bl,br⟩ := hv.2.2.2.2.children ht B.tighten.longest
    rcases ht.children B.tighten.longest with hleft | hright
    · exact ih hl bl hleft
    · exact ih hr br hright

theorem initial_bounded : initial.Bounded := by
  unfold Box.Bounded initial M
  decide

theorem cover_of_check (h : check 29 initial = true) {x y z : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hin : initial.Contains x y z) :
    Hex x y z ∨ Square y z ∨ ∃ B : Box, B.Valid ∧ B.Contains x y z ∧ B.Rejected := by
  obtain ⟨B,hb,ht,hh | hs | hr⟩ := leaf_of_check h initial_bounded hxy hyz hin
  · exact .inl (hh.bounds ht hxy hyz)
  · exact .inr (.inl (hs.bounds ht))
  · exact .inr (.inr ⟨B,hb,ht,hr⟩)

set_option maxHeartbeats 2000000 in
/-- The complete finite calculation, including the distribution of the leaves. -/
theorem certificate : visit 29 initial =
    { ok := true, visits := 2979, depth := 29, empty := 0, determinant := 115,
      hexagon := 12, square := 18, single := 422, double := 893, pair := 30 } := by
  decide +kernel

theorem accepted : check 29 initial = true := congrArg Report.ok certificate

theorem leaf {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hin : initial.Contains x y z) :
    ∃ B : Box, B.Valid ∧ B.Contains x y z ∧ B.Resolved :=
  leaf_of_check accepted initial_bounded hxy hyz hin

/-- The initial box is covered by the two retained regions and boxes
passing at least one determinant or density exclusion test. -/
theorem cover {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hin : initial.Contains x y z) :
    Hex x y z ∨ Square y z ∨ ∃ B : Box, B.Valid ∧ B.Contains x y z ∧ B.Rejected :=
  cover_of_check accepted hxy hyz hin

end MarkedGaps.Boxes
