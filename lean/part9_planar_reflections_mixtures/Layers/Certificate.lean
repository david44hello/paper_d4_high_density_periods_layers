-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Integer

@[expose] public section
noncomputable section

namespace Layers

namespace Integer.Certificate

/-!
# A kernel certificate for the finite comparison in Section 6

The evaluator below changes three arithmetic operations. A candidate floor root
is checked against its two defining inequalities, the ten alternating terms are
grouped into five pairs, and the parity obstruction at one third skips an initial
segment of the even denominator search. Each replacement has a proof of equality
with the original operation. In particular, `fastVisit_eq` preserves the entire
report, including rejection.

The suffix of a subtree lemma records the path from the initial box. A zero takes
the first child and a one takes the second. Each split verifies classification
and width. The kernel checks the stated child coordinates by definitional equality
when applying `combine`. No precomputed decision or count is assumed.
-/

def newton (n r : ℕ) : ℕ := Nat.div (Nat.add r (Nat.div n r)) 2

/-- A candidate root is used only after verifying both defining inequalities. -/
def nRoot (n : ℕ) : ℕ :=
  let seed := cond (Nat.ble n 10000000000000000000)
    (cond (Nat.ble n 10000000000000000) 100000000 1000000000)
    (cond (Nat.ble n 10000000000000000000000000000000000)
      100000000000000000 1000000000000000000)
  let f := newton n
  let r := f (f (f (f (f (f (f (f (f seed))))))))
  if Nat.ble (Nat.mul r r) n &&
      Nat.ble (Nat.add n 1) (Nat.mul (Nat.add r 1) (Nat.add r 1)) then r
  else n.sqrt

theorem nRoot_eq (n : ℕ) : nRoot n = n.sqrt := by
  unfold nRoot
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact Nat.le_antisymm (Nat.le_sqrt.mpr h.1)
      (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr h.2))
  · rfl

def root (a : ℤ) : ℤ := nRoot a.toNat

theorem root_eq (a : ℤ) : root a = rt a := congrArg Int.ofNat (nRoot_eq _)

def tangent (n d : ℕ) : ℕ :=
  let b := Nat.add d (nRoot (Nat.add (Nat.mul n n) (Nat.mul d d)))
  Nat.div (Nat.sub (Nat.add (Nat.mul n 1000000000) b) 1) b

theorem tangent_eq (n d : ℕ) (hd : 0 < d) : (tangent n d : ℤ) = halfTangent n d := by
  let b := d + nRoot (n * n + d * d)
  change (↑((n * 1000000000 + b - 1) / b : ℕ) : ℤ) = _
  have hb : 1 ≤ n * 1000000000 + b := by unfold b; omega
  rw [Int.natCast_ediv, Nat.cast_sub hb, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  unfold b halfTangent ceilRatio Integer.sq rt
  rw [Nat.cast_add, nRoot_eq, ← Nat.cast_mul n n, ← Nat.cast_mul d d,
    ← Nat.cast_add (n * n) (d * d), Int.toNat_natCast]
  rfl

def tanQuarter (n d : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 < d then (tangent (tangent n.toNat d.toNat) 1000000000 : ℕ)
  else halfTangent (halfTangent n d) M

theorem tanQuarter_eq (n d : ℤ) : tanQuarter n d = halfTangent (halfTangent n d) M := by
  unfold tanQuarter
  split
  · rename_i h
    rw [tangent_eq _ _ (by decide), tangent_eq _ _ (by omega), Int.toNat_of_nonneg h.1,
      Int.toNat_of_nonneg (le_of_lt h.2)]
    rfl
  · rfl

def down (s x : ℕ) := Nat.div (Nat.mul x s) 1000000000000000000
def up (s x : ℕ) := Nat.div (Nat.add (Nat.mul x s) 999999999999999999) 1000000000000000000

def series (s : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, a, b => 4 * ((a : ℤ) - b)
  | k + 1, d, x, y, a, b =>
    let u := down s x
    let v := up s (up s y)
    series s k (Nat.add d 4) (down s u) v
      (Nat.add a (Nat.div (Nat.add v (Nat.add d 2)) (Nat.add d 3)))
      (Nat.add b (Nat.div u (Nat.add d 1)))

/-- The fixed five pairs, unrolled to reduce kernel recursion. -/
def flatSeries (x : ℕ) : ℤ :=
  let s := Nat.mul x x
  let u1 := down s x
  let v1 := up s (up s x)
  let u2 := down s (down s u1)
  let v2 := up s (up s v1)
  let u3 := down s (down s u2)
  let v3 := up s (up s v2)
  let u4 := down s (down s u3)
  let v4 := up s (up s v3)
  let u5 := down s (down s u4)
  let v5 := up s (up s v4)
  let a := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add x
    (Nat.div (Nat.add v1 4) 5)) (Nat.div (Nat.add v2 8) 9))
    (Nat.div (Nat.add v3 12) 13)) (Nat.div (Nat.add v4 16) 17))
    (Nat.div (Nat.add v5 20) 21)
  let b := Nat.add (Nat.add (Nat.add (Nat.add (Nat.div u1 3)
    (Nat.div u2 7)) (Nat.div u3 11)) (Nat.div u4 15)) (Nat.div u5 19)
  4 * ((a : ℤ) - b)

theorem flatSeries_eq (x : ℕ) :
    flatSeries x = series (Nat.mul x x) 5 2 x x x 0 := by
  simp only [flatSeries, series, show ∀ n, Nat.add 0 n = n from Nat.zero_add]

def series10 (q : ℤ) : ℤ :=
  let x := q.toNat
  flatSeries x

/-- On a feasible fraction, parity forces either 3m ≤ n - 1 or 3m ≥ n + 1. -/
def spread (l r : ℤ) : ℤ := max 1 (max (Pi + 1 - 3 * l) (3 * r - Pi))

theorem spread_bound {l r n : ℤ} (hn : 8 ≤ n) (he : n % 2 = 0)
    (hf : Fits l r n) : Pi ≤ n * spread l r := by
  obtain ⟨m, hm, _, hl, _, hr⟩ := (fits_iff l r n).mp hf
  have h : 3 * m + 1 ≤ n ∨ n + 1 ≤ 3 * m := by omega
  have h₀ : 0 ≤ n := by omega
  rcases h with h|h
  · have hw : Pi + 1 - 3 * l ≤ spread l r :=
      le_max_of_le_right (le_max_left _ _)
    have hb := mul_le_mul_of_nonneg_left hw h₀
    unfold Pi at hl hb ⊢
    linarith only [hb, hl, h]
  · have hw : 3 * r - Pi ≤ spread l r :=
      le_max_of_le_right (le_max_right _ _)
    have hb := mul_le_mul_of_nonneg_left hw h₀
    unfold Pi at hr hb ⊢
    linarith only [hb, hr, h]

/-- Skip only even denominators strictly below the proven lower bound. -/
def offset (l r : ℤ) : ℕ :=
  min 508 (((Pi - 1) / (2 * spread l r) - 3).toNat)

def fastDenom (l r : ℤ) : ℤ :=
  let k := offset l r
  searchDenom l r (508 - k) (8 + 2 * k)

theorem fastDenom_eq (l r : ℤ) : fastDenom l r = denom l r := by
  obtain ⟨⟨h₁, h₂, he⟩, hd, hmin⟩ := denom_spec l r
  have hk : offset l r ≤ 508 := min_le_left _ _
  have hstart : 8 + 2 * (offset l r : ℤ) ≤ denom l r := by
    rcases hd with hd|hd
    · omega
    · have hw : 1 ≤ spread l r := le_max_left _ _
      have hb := spread_bound h₁ he hd
      have ht : (Pi - 1) / (2 * spread l r) < denom l r / 2 := by
        rw [Int.ediv_lt_iff_lt_mul (by omega),
          ← mul_assoc, show denom l r / 2 * 2 = denom l r by omega]
        omega
      unfold offset
      omega
  obtain ⟨⟨hlo, hhi, hp⟩, hv, hm⟩ :=
    searchDenom_spec l r (508 - offset l r) (8 + 2 * offset l r)
  unfold fastDenom
  dsimp only
  apply le_antisymm
  · rcases hd with hd|hd
    · omega
    · exact hm _ hstart (by omega) hd
  · rcases hv with hv|hv
    · omega
    · exact hmin _ (by omega) (by omega) hv

def sum10 (q : ℤ) : ℤ :=
  if 0 ≤ q then series10 q else angleLoop (Integer.sq q) 10 1 q q q

theorem down_eq (s x : ℕ) : (down s x : ℤ) = (x : ℤ) * s / S := by
  change (((x * s / 1000000000000000000 : ℕ) : ℤ)) = _
  rw [Int.natCast_ediv, Nat.cast_mul]
  rfl

theorem up_eq (s x : ℕ) : (up s x : ℤ) = ceilRatio ((x : ℤ) * s) S := by
  change ((((x * s + 999999999999999999) / 1000000000000000000 : ℕ) : ℤ)) = _
  rw [Int.natCast_ediv, Nat.cast_add, Nat.cast_mul]
  unfold ceilRatio
  rw [add_sub_assoc, show S - 1 = (↑(999999999999999999 : ℕ) : ℤ) by decide]
  rfl

theorem series_eq (s k d x y a b : ℕ) (j : ℤ)
    (hd : (d : ℤ) = 2 * j) (hj : j % 2 = 1) :
    series s k d x y a b = angleLoop s (k * 2) j x y ((a : ℤ) - b) := by
  induction k generalizing d x y a b j with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul, series, angleLoop]
    dsimp only
    rw [ite_eq_left hj, angleLoop]
    dsimp only
    rw [ite_eq_right (show ¬ (j + 1) % 2 = 1 by omega)]
    rw [ih _ _ _ _ _ (j + 1 + 1) (by change (↑(d + 4 : ℕ) : ℤ) = _; omega) (by omega)]
    simp only [show ∀ m n, Nat.add m n = m + n from fun _ _ => rfl,
      show ∀ m n, Nat.div m n = m / n from fun _ _ => rfl, Int.natCast_ediv, Nat.cast_add, Nat.cast_ofNat,
      hd, down_eq, up_eq]
    unfold ceilRatio
    ring_nf

theorem sum10_eq (q : ℤ) : sum10 q = angleLoop (Integer.sq q) 10 1 q q q := by
  unfold sum10
  split
  · rename_i h
    unfold series10
    rw [flatSeries_eq, series_eq _ _ _ _ _ _ _ 1 (by decide) (by decide)]
    simp only [show ∀ m n, Nat.mul m n = m * n from fun _ _ => rfl, Nat.cast_mul,
      Int.toNat_of_nonneg h, Nat.cast_zero, sub_zero]
    rfl
  · rfl

/-! ## Transport through the original guard and branch structure -/

def fastAngle (n d : ℤ) : Option ℤ := do
  guard (0 ≤ n ∧ 0 < d)
  let q := tanQuarter n d
  guard (q ≤ 415000000)
  return sum10 q

theorem fastAngle_eq : fastAngle = angle := by
  funext n d
  unfold fastAngle angle
  simp only [tanQuarter_eq, sum10_eq]

def fastGain (h m : ℤ) : Option ℤ := do
  if h < M / 4 ∨ m = 0 then return 0
  if h * M ≥ Integer.sq (m + M / 2) then return disk m
  let a := h * M + S / 4 - Integer.sq m
  let b := h * M - S / 4 + Integer.sq m
  let rad := h * M * S - Integer.sq a
  guard (0 ≤ rad)
  let c := root rad
  let alpha ← fastAngle (c + 1) a
  let beta ← fastAngle (c + 1) b
  let diff := 2 * (c / M) - alpha
  if diff ≤ 0 then return 0
  guard (0 < beta)
  return Pi * diff / (4 * beta)

theorem fastGain_eq : fastGain = gain := by
  funext h m
  unfold fastGain gain
  simp only [root_eq, fastAngle_eq]

def fastPairGain (p q e : ℤ) : Option ℤ := do
  let m := max 0 (p - M / 2)
  let n := max 0 (q - M / 2)
  let bound := disk m + disk n
  if m + n ≤ e ∨ n = 0 then return bound
  if e = 0 then return disk m
  let rad := 4 * Integer.sq m - Integer.sq e
  guard (0 ≤ rad)
  let c := root rad
  let theta ← fastAngle (c + 1) e
  return bound - ceilRatio (2 * Integer.sq m * theta) S + e * c / (2 * M)

theorem fastPairGain_eq : fastPairGain = pairGain := by
  funext p q e
  unfold fastPairGain pairGain
  simp only [root_eq, fastAngle_eq]

def fastShift (l r : ℤ) : ℤ :=
  min (min (ceilRatio (Pi + 1) (fastDenom l r)) (Pi + 1 - 2 * l))
    (min (4 * r - Pi) (max (Pi + 1 - 3 * l) (3 * r - Pi)))

theorem fastShift_eq : fastShift = shift := by
  funext l r
  unfold fastShift shift
  simp only [fastDenom_eq]

def fastCorner (lowerRoot upperRoot a b : ℤ) : Option Leakage := do
  if a ≤ 0 then return .impossible
  let t ← fastAngle a lowerRoot
  let l := max (Pi / 4) (Pi / 2 - t)
  let r ← if b = 0 then pure (Pi / 2 + 1) else do
    let u ← fastAngle upperRoot b
    pure (min (Pi / 2 + 1) u)
  if r < l then return .impossible
  let d := fastShift l r
  guard (0 ≤ d)
  return .penalty (ceilRatio (Integer.sq d) (2 * M))

theorem fastCorner_eq : fastCorner = corner := by
  funext lowerRoot upperRoot a b
  unfold fastCorner corner
  simp only [fastAngle_eq, fastShift_eq]

def fastE (b : Box) : ℤ := root (M * max 0 (M - b.hi.z))

theorem fastE_eq : fastE = Box.E := by
  funext b
  unfold fastE Box.E
  simp only [root_eq]

def fastLeakage (b : Box) : Option Leakage := do
  let l := b.lo
  let r := b.hi
  guard (0 < det l ∧ 0 ≤ det r)
  let lo := root (det l)
  let hi := root (det r) + 1
  let .penalty px ← fastCorner lo hi (r.y + r.z - l.x) (max 0 (l.y + l.z - r.x))
    | return .impossible
  let .penalty py ← fastCorner lo hi (r.z + r.x - l.y) (max 0 (l.z + l.x - r.y))
    | return .impossible
  let .penalty pz ← fastCorner lo hi (r.x + r.y - l.z) (max 0 (l.x + l.y - r.z))
    | return .impossible
  return .penalty (px + py + pz)

theorem fastLeakage_eq : fastLeakage = Box.leakage := by
  funext b
  unfold fastLeakage Box.leakage
  simp only [root_eq, fastCorner_eq]
  rfl

def fastSecondGain (b : Box) (p : ℤ) : Option ℤ := do
  let m := (fastE b) / 2
  let g ← fastGain b.H m
  let g' ← fastGain b.K m
  return g + max 0 (g' - cost m p)

theorem fastSecondGain_eq : fastSecondGain = Box.secondGain := by
  funext b p
  unfold fastSecondGain Box.secondGain
  simp only [fastGain_eq, fastE_eq]

def fastThirdGain (b : Box) (penalty : ℤ) : Option ℤ := do
  guard (0 ≤ b.H ∧ 0 ≤ b.K)
  let p := root (M * b.H)
  let q := root (M * b.K)
  let g ← fastPairGain p q (fastE b)
  return g - cost (max 0 (q - M / 2)) penalty

theorem fastThirdGain_eq : fastThirdGain = Box.thirdGain := by
  funext b penalty
  unfold fastThirdGain Box.thirdGain
  simp only [root_eq, fastPairGain_eq, fastE_eq]

def fastClassify (b : Box) : Decision :=
  if b.Empty then .empty
  else if b.BadDet then .stop .determinant
  else if b.Triangular then .stop .triangular
  else if b.Square then .stop .square
  else match fastGain b.H (M / 2) with
    | none => .reject
    | some g =>
      if b.Excludes g then .stop .single
      else match fastLeakage b with
        | none => .reject
        | some .impossible => .stop .impossible
        | some (.penalty p) =>
          match fastSecondGain b p with
          | none => .reject
          | some g₂ =>
            if b.Excludes g₂ then .stop .second
            else match fastThirdGain b p with
              | none => .reject
              | some g₃ =>
                if 0 ≤ g₃ ∧ b.Excludes g₃ then .stop .third else .split

theorem fastClassify_eq : fastClassify = Box.classify := by
  funext b
  unfold fastClassify Box.classify
  simp only [fastGain_eq, fastLeakage_eq, fastSecondGain_eq, fastThirdGain_eq]
  rfl

/-- The same visit as in Section 6, with the accelerated classification. -/
def fastVisit (fuel : ℕ) (raw : Box) : Option Report :=
  let b := raw.tighten
  match fastClassify b with
  | .reject => none
  | .empty => some { empty := 1 }
  | .stop reason => some (Report.leaf reason)
  | .split =>
    match fuel with
    | 0 => none
    | n + 1 => do
      guard (1 < b.width b.longest)
      let children := b.bisect b.longest
      let l ← fastVisit n children.1
      let r ← fastVisit n children.2
      return Report.join l r

/-- This equality holds for arbitrary input, including boxes rejected by a guard. -/
theorem fastVisit_eq (n : ℕ) (b : Box) : fastVisit n b = visit n b := by
  induction n generalizing b with
  | zero =>
    rw [fastVisit, visit, fastClassify_eq]
    rfl
  | succ n ih =>
    rw [fastVisit, visit, fastClassify_eq]
    simp only [ih]
    rfl

/-- For a verified split, the two subtrees can be reduced in independent kernel proofs. -/
def divides (raw : Box) : Bool :=
  let b := raw.tighten
  match fastClassify b with
  | .split => decide (1 < b.width b.longest)
  | _ => false

def children (raw : Box) : Box × Box :=
  let b := raw.tighten
  b.bisect b.longest

theorem combine (n : ℕ) (raw : Box) (hs : divides raw = true)
    {l r : Report}
    (hl : fastVisit n (children raw).1 = some l)
    (hr : fastVisit n (children raw).2 = some r) :
    fastVisit (n + 1) raw = some (Report.join l r) := by
  rw [fastVisit]
  unfold children at hl hr
  dsimp only at hl hr ⊢
  unfold divides at hs
  dsimp only at hs
  cases hc : fastClassify raw.tighten <;> simp [hc] at hs
  simp [guard, hs, hl, hr]

/-! ## Kernel reductions of the subdivision tree

Each terminal proof compares the ten fields by kernel reduction. Each internal
proof checks the split and the two child boxes, then reduces `Report.join`
on their certified reports to the displayed numerals.
-/

local instance : DecidableEq Report := by
  intro a b
  cases a
  cases b
  exact decidable_of_iff' _ (Iff.of_eq (Report.mk.injEq ..))

/- Independent subtree calculations. -/

private theorem part_000000 :
    fastVisit 23 ⟨⟨500000000, 500000000, 500000000⟩, ⟨562500000, 562500000, 625000000⟩⟩ =
      some ⟨5, 2, 0, 2, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_00000100 :
    fastVisit 21 ⟨⟨500000000, 562500000, 562500000⟩, ⟨531250000, 593750000, 625000000⟩⟩ =
      some ⟨1, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_000001010 :
    fastVisit 20 ⟨⟨500000000, 593750000, 593750000⟩, ⟨515625000, 625000000, 625000000⟩⟩ =
      some ⟨11, 5, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_000001011 :
    fastVisit 20 ⟨⟨515625000, 593750000, 593750000⟩, ⟨531250000, 625000000, 625000000⟩⟩ =
      some ⟨19, 5, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_00000110 :
    fastVisit 21 ⟨⟨531250000, 562500000, 562500000⟩, ⟨562500000, 593750000, 625000000⟩⟩ =
      some ⟨13, 5, 0, 1, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_000001110 :
    fastVisit 20 ⟨⟨531250000, 593750000, 593750000⟩, ⟨546875000, 625000000, 625000000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_000001111 :
    fastVisit 20 ⟨⟨546875000, 593750000, 593750000⟩, ⟨562500000, 625000000, 625000000⟩⟩ =
      some ⟨23, 4, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_00001000 :
    fastVisit 21 ⟨⟨562500000, 562500000, 562500000⟩, ⟨593750000, 593750000, 593750000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00001001 :
    fastVisit 21 ⟨⟨562500000, 562500000, 593750000⟩, ⟨593750000, 593750000, 625000000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_00001010 :
    fastVisit 21 ⟨⟨562500000, 593750000, 593750000⟩, ⟨578125000, 625000000, 625000000⟩⟩ =
      some ⟨21, 4, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00001011 :
    fastVisit 21 ⟨⟨578125000, 593750000, 593750000⟩, ⟨593750000, 625000000, 625000000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_00001100 :
    fastVisit 21 ⟨⟨593750000, 593750000, 593750000⟩, ⟨609375000, 609375000, 625000000⟩⟩ =
      some ⟨19, 5, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_00001101 :
    fastVisit 21 ⟨⟨593750000, 609375000, 593750000⟩, ⟨609375000, 625000000, 625000000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0000111 :
    fastVisit 22 ⟨⟨609375000, 593750000, 593750000⟩, ⟨625000000, 625000000, 625000000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0001000 :
    fastVisit 22 ⟨⟨500000000, 500000000, 625000000⟩, ⟨562500000, 562500000, 687500000⟩⟩ =
      some ⟨15, 5, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0001001 :
    fastVisit 22 ⟨⟨500000000, 500000000, 687500000⟩, ⟨562500000, 562500000, 750000000⟩⟩ =
      some ⟨23, 6, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_000101000 :
    fastVisit 20 ⟨⟨500000000, 562500000, 625000000⟩, ⟨531250000, 593750000, 687500000⟩⟩ =
      some ⟨27, 6, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_00010100100 :
    fastVisit 18 ⟨⟨500000000, 593750000, 625000000⟩, ⟨515625000, 625000000, 656250000⟩⟩ =
      some ⟨25, 6, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_000101001010 :
    fastVisit 17 ⟨⟨515625000, 593750000, 625000000⟩, ⟨531250000, 609375000, 656250000⟩⟩ =
      some ⟨7, 2, 0, 0, 0, 0, 0, 0, 4, 0⟩ :=
  by decide +kernel

private theorem part_000101001011 :
    fastVisit 17 ⟨⟨515625000, 609375000, 625000000⟩, ⟨531250000, 625000000, 656250000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_0001010011 :
    fastVisit 19 ⟨⟨500000000, 593750000, 656250000⟩, ⟨531250000, 625000000, 687500000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_0001010100 :
    fastVisit 19 ⟨⟨531250000, 562500000, 625000000⟩, ⟨562500000, 593750000, 656250000⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_0001010101 :
    fastVisit 19 ⟨⟨531250000, 562500000, 656250000⟩, ⟨562500000, 593750000, 687500000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_00010101100 :
    fastVisit 18 ⟨⟨531250000, 593750000, 625000000⟩, ⟨546875000, 625000000, 656250000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00010101101 :
    fastVisit 18 ⟨⟨546875000, 593750000, 625000000⟩, ⟨562500000, 625000000, 656250000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0001010111 :
    fastVisit 19 ⟨⟨531250000, 593750000, 656250000⟩, ⟨562500000, 625000000, 687500000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_000101100 :
    fastVisit 20 ⟨⟨500000000, 562500000, 687500000⟩, ⟨531250000, 593750000, 750000000⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_000101101 :
    fastVisit 20 ⟨⟨500000000, 593750000, 687500000⟩, ⟨531250000, 625000000, 750000000⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 3, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_000101110 :
    fastVisit 20 ⟨⟨531250000, 562500000, 687500000⟩, ⟨562500000, 593750000, 750000000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_00010111100 :
    fastVisit 18 ⟨⟨531250000, 593750000, 687500000⟩, ⟨546875000, 625000000, 718750000⟩⟩ =
      some ⟨15, 3, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00010111101 :
    fastVisit 18 ⟨⟨546875000, 593750000, 687500000⟩, ⟨562500000, 625000000, 718750000⟩⟩ =
      some ⟨13, 3, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_0001011111 :
    fastVisit 19 ⟨⟨531250000, 593750000, 718750000⟩, ⟨562500000, 625000000, 750000000⟩⟩ =
      some ⟨15, 3, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_000110000 :
    fastVisit 20 ⟨⟨562500000, 562500000, 625000000⟩, ⟨593750000, 593750000, 656250000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_000110001 :
    fastVisit 20 ⟨⟨562500000, 562500000, 656250000⟩, ⟨593750000, 593750000, 687500000⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_0001100100 :
    fastVisit 19 ⟨⟨562500000, 593750000, 625000000⟩, ⟨578125000, 625000000, 656250000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_0001100101 :
    fastVisit 19 ⟨⟨578125000, 593750000, 625000000⟩, ⟨593750000, 625000000, 656250000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_000110011 :
    fastVisit 20 ⟨⟨562500000, 593750000, 656250000⟩, ⟨593750000, 625000000, 687500000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_000110100 :
    fastVisit 20 ⟨⟨593750000, 593750000, 625000000⟩, ⟨609375000, 625000000, 656250000⟩⟩ =
      some ⟨21, 4, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_000110101 :
    fastVisit 20 ⟨⟨609375000, 593750000, 625000000⟩, ⟨625000000, 625000000, 656250000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_00011011 :
    fastVisit 21 ⟨⟨593750000, 593750000, 656250000⟩, ⟨625000000, 625000000, 687500000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_00011100 :
    fastVisit 21 ⟨⟨562500000, 562500000, 687500000⟩, ⟨593750000, 593750000, 750000000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_000111010 :
    fastVisit 20 ⟨⟨562500000, 593750000, 687500000⟩, ⟨593750000, 625000000, 718750000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_000111011 :
    fastVisit 20 ⟨⟨562500000, 593750000, 718750000⟩, ⟨593750000, 625000000, 750000000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0001111 :
    fastVisit 22 ⟨⟨593750000, 562500000, 687500000⟩, ⟨625000000, 625000000, 750000000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_001000000000 :
    fastVisit 17 ⟨⟨500000000, 625000000, 625000000⟩, ⟨520833333, 640625000, 640625000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_001000000001 :
    fastVisit 17 ⟨⟨500000000, 625000000, 640625000⟩, ⟨520833333, 640625000, 656250000⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_00100000001 :
    fastVisit 18 ⟨⟨500000000, 640625000, 625000000⟩, ⟨520833333, 656250000, 656250000⟩⟩ =
      some ⟨5, 2, 0, 0, 0, 0, 2, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_001000000100 :
    fastVisit 17 ⟨⟨520833333, 625000000, 625000000⟩, ⟨541666666, 640625000, 640625000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_001000000101 :
    fastVisit 17 ⟨⟨520833333, 625000000, 640625000⟩, ⟨541666666, 640625000, 656250000⟩⟩ =
      some ⟨25, 4, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_001000000110 :
    fastVisit 17 ⟨⟨520833333, 640625000, 640625000⟩, ⟨531249999, 656250000, 656250000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 4, 0, 4, 0⟩ :=
  by decide +kernel

private theorem part_001000000111 :
    fastVisit 17 ⟨⟨531249999, 640625000, 640625000⟩, ⟨541666666, 656250000, 656250000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 1, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0010000010 :
    fastVisit 19 ⟨⟨500000000, 625000000, 656250000⟩, ⟨520833333, 656250000, 687500000⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 4, 0, 2, 0⟩ :=
  by decide +kernel

private theorem part_00100000110 :
    fastVisit 18 ⟨⟨520833333, 625000000, 656250000⟩, ⟨541666666, 640625000, 687500000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00100000111 :
    fastVisit 18 ⟨⟨520833333, 640625000, 656250000⟩, ⟨541666666, 656250000, 687500000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 9, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_00100001 :
    fastVisit 21 ⟨⟨500000000, 656250000, 625000000⟩, ⟨541666666, 687500000, 687500000⟩⟩ =
      some ⟨17, 7, 0, 0, 0, 0, 9, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_00100010000 :
    fastVisit 18 ⟨⟨541666666, 625000000, 625000000⟩, ⟨562499999, 640625000, 656250000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_00100010001 :
    fastVisit 18 ⟨⟨541666666, 640625000, 625000000⟩, ⟨562499999, 656250000, 656250000⟩⟩ =
      some ⟨13, 4, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_00100010010 :
    fastVisit 18 ⟨⟨562499999, 625000000, 625000000⟩, ⟨583333333, 640625000, 656250000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_00100010011 :
    fastVisit 18 ⟨⟨562499999, 640625000, 625000000⟩, ⟨583333333, 656250000, 656250000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00100010100 :
    fastVisit 18 ⟨⟨541666666, 625000000, 656250000⟩, ⟨562499999, 640625000, 687500000⟩⟩ =
      some ⟨13, 5, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001000101010 :
    fastVisit 17 ⟨⟨541666666, 640625000, 656250000⟩, ⟨562499999, 656250000, 671875000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_001000101011 :
    fastVisit 17 ⟨⟨541666666, 640625000, 671875000⟩, ⟨562499999, 656250000, 687500000⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_0010001011 :
    fastVisit 19 ⟨⟨562499999, 625000000, 656250000⟩, ⟨583333333, 656250000, 687500000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_001000110000 :
    fastVisit 17 ⟨⟨541666666, 656250000, 656250000⟩, ⟨552083332, 671875000, 671875000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 4, 0, 4, 0⟩ :=
  by decide +kernel

private theorem part_001000110001 :
    fastVisit 17 ⟨⟨552083332, 656250000, 656250000⟩, ⟨562499999, 671875000, 671875000⟩⟩ =
      some ⟨13, 3, 0, 0, 0, 0, 1, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_00100011001 :
    fastVisit 18 ⟨⟨541666666, 656250000, 671875000⟩, ⟨562499999, 671875000, 687500000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 7, 0, 3, 0⟩ :=
  by decide +kernel

private theorem part_0010001101 :
    fastVisit 19 ⟨⟨541666666, 671875000, 656250000⟩, ⟨562499999, 687500000, 687500000⟩⟩ =
      some ⟨9, 4, 0, 0, 0, 0, 5, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_0010001110 :
    fastVisit 19 ⟨⟨562499999, 656250000, 656250000⟩, ⟨583333333, 671875000, 687500000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_0010001111 :
    fastVisit 19 ⟨⟨562499999, 671875000, 656250000⟩, ⟨583333333, 687500000, 687500000⟩⟩ =
      some ⟨17, 5, 0, 0, 0, 0, 4, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0010010 :
    fastVisit 22 ⟨⟨500000000, 625000000, 687500000⟩, ⟨541666666, 687500000, 750000000⟩⟩ =
      some ⟨25, 6, 0, 0, 0, 0, 12, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_0010011000 :
    fastVisit 19 ⟨⟨541666666, 625000000, 687500000⟩, ⟨562499999, 656250000, 718750000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0010011001 :
    fastVisit 19 ⟨⟨562499999, 625000000, 687500000⟩, ⟨583333333, 656250000, 718750000⟩⟩ =
      some ⟨13, 3, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001001101 :
    fastVisit 20 ⟨⟨541666666, 625000000, 718750000⟩, ⟨583333333, 656250000, 750000000⟩⟩ =
      some ⟨27, 4, 0, 0, 0, 0, 6, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0010011100 :
    fastVisit 19 ⟨⟨541666666, 656250000, 687500000⟩, ⟨562499999, 687500000, 718750000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 7, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_00100111010 :
    fastVisit 18 ⟨⟨562499999, 656250000, 687500000⟩, ⟨583333333, 671875000, 718750000⟩⟩ =
      some ⟨15, 5, 0, 0, 0, 0, 1, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001001110110 :
    fastVisit 17 ⟨⟨562499999, 671875000, 687500000⟩, ⟨583333333, 687500000, 703125000⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 4, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001001110111 :
    fastVisit 17 ⟨⟨562499999, 671875000, 703125000⟩, ⟨583333333, 687500000, 718750000⟩⟩ =
      some ⟨9, 4, 0, 0, 0, 0, 4, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_001001111 :
    fastVisit 20 ⟨⟨541666666, 656250000, 718750000⟩, ⟨583333333, 687500000, 750000000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 6, 0, 2, 0⟩ :=
  by decide +kernel

private theorem part_00101 :
    fastVisit 24 ⟨⟨500000000, 687500000, 625000000⟩, ⟨583333333, 750000000, 750000000⟩⟩ =
      some ⟨27, 10, 0, 0, 0, 0, 13, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_001100000000 :
    fastVisit 17 ⟨⟨583333333, 625000000, 625000000⟩, ⟨604166666, 640625000, 640625000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_001100000001 :
    fastVisit 17 ⟨⟨583333333, 625000000, 640625000⟩, ⟨604166666, 640625000, 656250000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_00110000001 :
    fastVisit 18 ⟨⟨583333333, 640625000, 625000000⟩, ⟨604166666, 656250000, 656250000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0011000001000 :
    fastVisit 16 ⟨⟨604166666, 625000000, 625000000⟩, ⟨614583333, 640625000, 640625000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0011000001001 :
    fastVisit 16 ⟨⟨614583333, 625000000, 625000000⟩, ⟨625000000, 640625000, 640625000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_001100000101 :
    fastVisit 17 ⟨⟨604166666, 625000000, 640625000⟩, ⟨625000000, 640625000, 656250000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00110000011 :
    fastVisit 18 ⟨⟨604166666, 640625000, 625000000⟩, ⟨625000000, 656250000, 656250000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_0011000010 :
    fastVisit 19 ⟨⟨583333333, 625000000, 656250000⟩, ⟨604166666, 656250000, 687500000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_00110000110 :
    fastVisit 18 ⟨⟨604166666, 625000000, 656250000⟩, ⟨625000000, 640625000, 687500000⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_00110000111 :
    fastVisit 18 ⟨⟨604166666, 640625000, 656250000⟩, ⟨625000000, 656250000, 687500000⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00110001000 :
    fastVisit 18 ⟨⟨583333333, 656250000, 656250000⟩, ⟨604166666, 671875000, 671875000⟩⟩ =
      some ⟨21, 4, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00110001001 :
    fastVisit 18 ⟨⟨583333333, 656250000, 671875000⟩, ⟨604166666, 671875000, 687500000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0011000101 :
    fastVisit 19 ⟨⟨583333333, 671875000, 656250000⟩, ⟨604166666, 687500000, 687500000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_00110001100 :
    fastVisit 18 ⟨⟨604166666, 656250000, 656250000⟩, ⟨625000000, 671875000, 671875000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_00110001101 :
    fastVisit 18 ⟨⟨604166666, 656250000, 671875000⟩, ⟨625000000, 671875000, 687500000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_00110001110 :
    fastVisit 18 ⟨⟨604166666, 671875000, 671875000⟩, ⟨614583333, 687500000, 687500000⟩⟩ =
      some ⟨13, 3, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_00110001111 :
    fastVisit 18 ⟨⟨614583333, 671875000, 671875000⟩, ⟨625000000, 687500000, 687500000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_001100100000 :
    fastVisit 17 ⟨⟨625000000, 625000000, 625000000⟩, ⟨640625000, 640625000, 640625000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_001100100001 :
    fastVisit 17 ⟨⟨625000000, 625000000, 640625000⟩, ⟨640625000, 640625000, 656250000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_001100100010 :
    fastVisit 17 ⟨⟨625000000, 640625000, 640625000⟩, ⟨632812500, 656250000, 656250000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_001100100011 :
    fastVisit 17 ⟨⟨632812500, 640625000, 640625000⟩, ⟨640625000, 656250000, 656250000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_001100100100 :
    fastVisit 17 ⟨⟨640625000, 640625000, 640625000⟩, ⟨648437500, 648437500, 656250000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_001100100101 :
    fastVisit 17 ⟨⟨640625000, 648437500, 640625000⟩, ⟨648437500, 656250000, 656250000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_001100100110 :
    fastVisit 17 ⟨⟨648437500, 648437500, 648437500⟩, ⟨652343750, 656250000, 656250000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_001100100111 :
    fastVisit 17 ⟨⟨652343750, 648437500, 648437500⟩, ⟨656250000, 656250000, 656250000⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_00110010100 :
    fastVisit 18 ⟨⟨625000000, 625000000, 656250000⟩, ⟨640625000, 640625000, 687500000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_00110010101 :
    fastVisit 18 ⟨⟨625000000, 640625000, 656250000⟩, ⟨640625000, 656250000, 687500000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_001100101100 :
    fastVisit 17 ⟨⟨640625000, 640625000, 656250000⟩, ⟨648437500, 656250000, 671875000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_001100101101 :
    fastVisit 17 ⟨⟨648437500, 640625000, 656250000⟩, ⟨656250000, 656250000, 671875000⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00110010111 :
    fastVisit 18 ⟨⟨640625000, 640625000, 671875000⟩, ⟨656250000, 656250000, 687500000⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_001100110000 :
    fastVisit 17 ⟨⟨625000000, 656250000, 656250000⟩, ⟨635416666, 671875000, 671875000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_0011001100010 :
    fastVisit 16 ⟨⟨635416666, 656250000, 656250000⟩, ⟨645833333, 664062500, 671875000⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_0011001100011 :
    fastVisit 16 ⟨⟨635416666, 664062500, 656250000⟩, ⟨645833333, 671875000, 671875000⟩⟩ =
      some ⟨13, 4, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001100110010 :
    fastVisit 17 ⟨⟨625000000, 656250000, 671875000⟩, ⟨635416666, 671875000, 687500000⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_001100110011 :
    fastVisit 17 ⟨⟨635416666, 656250000, 671875000⟩, ⟨645833333, 671875000, 687500000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_00110011010 :
    fastVisit 18 ⟨⟨625000000, 671875000, 671875000⟩, ⟨635416666, 687500000, 687500000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_001100110110 :
    fastVisit 17 ⟨⟨635416666, 671875000, 671875000⟩, ⟨645833333, 679687500, 687500000⟩⟩ =
      some ⟨17, 5, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_001100110111 :
    fastVisit 17 ⟨⟨635416666, 679687500, 671875000⟩, ⟨645833333, 687500000, 687500000⟩⟩ =
      some ⟨11, 4, 0, 4, 0, 0, 0, 0, 2, 0⟩ :=
  by decide +kernel

private theorem part_001100111000000 :
    fastVisit 14 ⟨⟨645833333, 656250000, 656250000⟩, ⟨651041666, 664062500, 664062500⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0011001110000010 :
    fastVisit 13 ⟨⟨651041666, 656250000, 656250000⟩, ⟨656250000, 660156250, 664062500⟩⟩ =
      some ⟨21, 6, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_0011001110000011 :
    fastVisit 13 ⟨⟨651041666, 660156250, 656250000⟩, ⟨656250000, 664062500, 664062500⟩⟩ =
      some ⟨13, 4, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_00110011100001 :
    fastVisit 15 ⟨⟨645833333, 656250000, 664062500⟩, ⟨656250000, 664062500, 671875000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_00110011100010 :
    fastVisit 15 ⟨⟨645833333, 664062500, 664062500⟩, ⟨651041666, 671875000, 671875000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00110011100011 :
    fastVisit 15 ⟨⟨651041666, 664062500, 664062500⟩, ⟨656250000, 671875000, 671875000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_00110011100100000 :
    fastVisit 12 ⟨⟨656250000, 656250000, 656250000⟩, ⟨660156250, 660156250, 660156250⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00110011100100001 :
    fastVisit 12 ⟨⟨656250000, 656250000, 660156250⟩, ⟨660156250, 660156250, 664062500⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_00110011100100010 :
    fastVisit 12 ⟨⟨656250000, 660156250, 660156250⟩, ⟨658203125, 664062500, 664062500⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_00110011100100011 :
    fastVisit 12 ⟨⟨658203125, 660156250, 660156250⟩, ⟨660156250, 664062500, 664062500⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_00110011100100100 :
    fastVisit 12 ⟨⟨660156250, 660156250, 660156250⟩, ⟨662109375, 662109375, 664062500⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00110011100100101 :
    fastVisit 12 ⟨⟨660156250, 662109375, 660156250⟩, ⟨662109375, 664062500, 664062500⟩⟩ =
      some ⟨15, 5, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00110011100100110 :
    fastVisit 12 ⟨⟨662109375, 662109375, 662109375⟩, ⟨663085937, 664062500, 664062500⟩⟩ =
      some ⟨21, 4, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00110011100100111 :
    fastVisit 12 ⟨⟨663085937, 662109375, 662109375⟩, ⟨664062500, 664062500, 664062500⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_001100111001010 :
    fastVisit 14 ⟨⟨656250000, 656250000, 664062500⟩, ⟨660156250, 664062500, 671875000⟩⟩ =
      some ⟨21, 6, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00110011100101100 :
    fastVisit 12 ⟨⟨660156250, 660156250, 664062500⟩, ⟨662109375, 664062500, 667968750⟩⟩ =
      some ⟨13, 4, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_00110011100101101 :
    fastVisit 12 ⟨⟨662109375, 660156250, 664062500⟩, ⟨664062500, 664062500, 667968750⟩⟩ =
      some ⟨17, 5, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0011001110010111 :
    fastVisit 13 ⟨⟨660156250, 660156250, 667968750⟩, ⟨664062500, 664062500, 671875000⟩⟩ =
      some ⟨5, 2, 0, 0, 0, 0, 0, 0, 3, 0⟩ :=
  by decide +kernel

private theorem part_00110011100110000 :
    fastVisit 12 ⟨⟨656250000, 664062500, 664062500⟩, ⟨658854166, 667968750, 667968750⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_00110011100110001 :
    fastVisit 12 ⟨⟨658854166, 664062500, 664062500⟩, ⟨661458333, 667968750, 667968750⟩⟩ =
      some ⟨23, 6, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011001 :
    fastVisit 13 ⟨⟨656250000, 664062500, 667968750⟩, ⟨661458333, 667968750, 671875000⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_001100111001101 :
    fastVisit 14 ⟨⟨656250000, 667968750, 664062500⟩, ⟨661458333, 671875000, 671875000⟩⟩ =
      some ⟨27, 5, 0, 1, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_00110011100111000000 :
    fastVisit 9 ⟨⟨661458333, 664062500, 664062500⟩, ⟨662760416, 666015625, 666015625⟩⟩ =
      some ⟨13, 4, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001100111001110000010 :
    fastVisit 8 ⟨⟨662760416, 664062500, 664062500⟩, ⟨664062500, 665039062, 666015625⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_001100111001110000011 :
    fastVisit 8 ⟨⟨662760416, 665039062, 664062500⟩, ⟨664062500, 666015625, 666015625⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100001 :
    fastVisit 10 ⟨⟨661458333, 664062500, 666015625⟩, ⟨664062500, 666015625, 667968750⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100010 :
    fastVisit 10 ⟨⟨661458333, 666015625, 666015625⟩, ⟨662760416, 667968750, 667968750⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100011 :
    fastVisit 10 ⟨⟨662760416, 666015625, 666015625⟩, ⟨664062500, 667968750, 667968750⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100100000 :
    fastVisit 7 ⟨⟨664062500, 664062500, 664062500⟩, ⟨665039062, 665039062, 665039062⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100100001 :
    fastVisit 7 ⟨⟨664062500, 664062500, 665039062⟩, ⟨665039062, 665039062, 666015625⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100100010 :
    fastVisit 7 ⟨⟨664062500, 665039062, 665039062⟩, ⟨665039062, 665527343, 666015625⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100100011 :
    fastVisit 7 ⟨⟨664062500, 665527343, 665039062⟩, ⟨665039062, 666015625, 666015625⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100100100 :
    fastVisit 7 ⟨⟨665039062, 665039062, 665039062⟩, ⟨665527343, 665527343, 666015625⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100100101 :
    fastVisit 7 ⟨⟨665039062, 665527343, 665039062⟩, ⟨665527343, 666015625, 666015625⟩⟩ =
      some ⟨17, 5, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_001100111001110010011 :
    fastVisit 8 ⟨⟨665527343, 665039062, 665039062⟩, ⟨666015625, 666015625, 666015625⟩⟩ =
      some ⟨19, 5, 0, 0, 1, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_00110011100111001010 :
    fastVisit 9 ⟨⟨664062500, 664062500, 666015625⟩, ⟨665039062, 666015625, 667968750⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_00110011100111001011 :
    fastVisit 9 ⟨⟨665039062, 664062500, 666015625⟩, ⟨666015625, 666015625, 667968750⟩⟩ =
      some ⟨27, 7, 0, 0, 2, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100110000 :
    fastVisit 7 ⟨⟨664062500, 666015625, 666015625⟩, ⟨664713541, 666992187, 666992187⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100110001 :
    fastVisit 7 ⟨⟨664713541, 666015625, 666015625⟩, ⟨665364583, 666992187, 666992187⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 0, 0, 10, 0⟩ :=
  by decide +kernel

private theorem part_001100111001110011001 :
    fastVisit 8 ⟨⟨664062500, 666015625, 666992187⟩, ⟨665364583, 666992187, 667968750⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00110011100111001101 :
    fastVisit 9 ⟨⟨664062500, 666992187, 666015625⟩, ⟨665364583, 667968750, 667968750⟩⟩ =
      some ⟨23, 5, 0, 1, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_00110011100111001110000 :
    fastVisit 6 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666015625, 666503906, 666992187⟩⟩ =
      some ⟨19, 6, 0, 0, 2, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00110011100111001110001 :
    fastVisit 6 ⟨⟨665364583, 666503906, 666015625⟩, ⟨666015625, 666992187, 666992187⟩⟩ =
      some ⟨11, 4, 0, 0, 1, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011100111001 :
    fastVisit 7 ⟨⟨666015625, 666015625, 666015625⟩, ⟨666666667, 666992187, 666992187⟩⟩ =
      some ⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_001100111001110011101 :
    fastVisit 8 ⟨⟨665364583, 666015625, 666992187⟩, ⟨666666667, 666992187, 667968750⟩⟩ =
      some ⟨27, 6, 0, 3, 3, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_00110011100111001111 :
    fastVisit 9 ⟨⟨665364583, 666992187, 666015625⟩, ⟨666666667, 667968750, 667968750⟩⟩ =
      some ⟨17, 5, 0, 4, 2, 0, 0, 0, 3, 0⟩ :=
  by decide +kernel

private theorem part_00110011100111010 :
    fastVisit 12 ⟨⟨661458333, 664062500, 667968750⟩, ⟨664062500, 667968750, 671875000⟩⟩ =
      some ⟨21, 6, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_001100111001110110 :
    fastVisit 11 ⟨⟨664062500, 664062500, 667968750⟩, ⟨666666667, 666015625, 671875000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011101110 :
    fastVisit 10 ⟨⟨664062500, 666015625, 667968750⟩, ⟨666666667, 667968750, 669921875⟩⟩ =
      some ⟨27, 5, 0, 5, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011101111 :
    fastVisit 10 ⟨⟨664062500, 666015625, 669921875⟩, ⟨666666667, 667968750, 671875000⟩⟩ =
      some ⟨5, 2, 0, 2, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011110 :
    fastVisit 13 ⟨⟨661458333, 667968750, 667968750⟩, ⟨664062500, 671875000, 671875000⟩⟩ =
      some ⟨23, 7, 0, 4, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0011001110011111 :
    fastVisit 13 ⟨⟨664062500, 667968750, 667968750⟩, ⟨666666667, 671875000, 671875000⟩⟩ =
      some ⟨15, 7, 0, 7, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_0011001110100 :
    fastVisit 16 ⟨⟨645833333, 656250000, 671875000⟩, ⟨656250000, 664062500, 687500000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0011001110101 :
    fastVisit 16 ⟨⟨645833333, 664062500, 671875000⟩, ⟨656250000, 671875000, 687500000⟩⟩ =
      some ⟨21, 5, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_0011001110110 :
    fastVisit 16 ⟨⟨656250000, 656250000, 671875000⟩, ⟨666666667, 664062500, 687500000⟩⟩ =
      some ⟨13, 4, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001100111011100 :
    fastVisit 14 ⟨⟨656250000, 664062500, 671875000⟩, ⟨661458333, 671875000, 679687500⟩⟩ =
      some ⟨17, 4, 0, 2, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001100111011101 :
    fastVisit 14 ⟨⟨661458333, 664062500, 671875000⟩, ⟨666666667, 671875000, 679687500⟩⟩ =
      some ⟨11, 4, 0, 3, 0, 0, 0, 0, 3, 0⟩ :=
  by decide +kernel

private theorem part_00110011101111 :
    fastVisit 15 ⟨⟨656250000, 664062500, 679687500⟩, ⟨666666667, 671875000, 687500000⟩⟩ =
      some ⟨5, 2, 0, 2, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_0011001111000 :
    fastVisit 16 ⟨⟨645833333, 671875000, 671875000⟩, ⟨656250000, 679687500, 679687500⟩⟩ =
      some ⟨23, 5, 0, 3, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0011001111001 :
    fastVisit 16 ⟨⟨645833333, 671875000, 679687500⟩, ⟨656250000, 679687500, 687500000⟩⟩ =
      some ⟨5, 2, 0, 2, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_001100111101 :
    fastVisit 17 ⟨⟨645833333, 679687500, 671875000⟩, ⟨656250000, 687500000, 687500000⟩⟩ =
      some ⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_00110011111 :
    fastVisit 18 ⟨⟨656250000, 671875000, 671875000⟩, ⟨666666667, 687500000, 687500000⟩⟩ =
      some ⟨19, 9, 0, 9, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_001101000 :
    fastVisit 20 ⟨⟨583333333, 625000000, 687500000⟩, ⟨625000000, 656250000, 718750000⟩⟩ =
      some ⟨23, 4, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_001101001 :
    fastVisit 20 ⟨⟨583333333, 625000000, 718750000⟩, ⟨625000000, 656250000, 750000000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0011010100 :
    fastVisit 19 ⟨⟨583333333, 656250000, 687500000⟩, ⟨604166666, 687500000, 718750000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_00110101010 :
    fastVisit 18 ⟨⟨604166666, 656250000, 687500000⟩, ⟨625000000, 671875000, 718750000⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_00110101011 :
    fastVisit 18 ⟨⟨604166666, 671875000, 687500000⟩, ⟨625000000, 687500000, 718750000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_001101011 :
    fastVisit 20 ⟨⟨583333333, 656250000, 718750000⟩, ⟨625000000, 687500000, 750000000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 0, 0, 13, 0⟩ :=
  by decide +kernel

private theorem part_001101100 :
    fastVisit 20 ⟨⟨625000000, 625000000, 687500000⟩, ⟨656250000, 656250000, 718750000⟩⟩ =
      some ⟨23, 4, 0, 0, 0, 0, 0, 0, 12, 0⟩ :=
  by decide +kernel

private theorem part_001101101 :
    fastVisit 20 ⟨⟨625000000, 625000000, 718750000⟩, ⟨656250000, 656250000, 750000000⟩⟩ =
      some ⟨5, 2, 0, 0, 0, 0, 0, 0, 3, 0⟩ :=
  by decide +kernel

private theorem part_00110111000 :
    fastVisit 18 ⟨⟨625000000, 656250000, 687500000⟩, ⟨645833333, 671875000, 718750000⟩⟩ =
      some ⟨13, 4, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_00110111001 :
    fastVisit 18 ⟨⟨625000000, 671875000, 687500000⟩, ⟨645833333, 687500000, 718750000⟩⟩ =
      some ⟨23, 5, 0, 3, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0011011101 :
    fastVisit 19 ⟨⟨645833333, 656250000, 687500000⟩, ⟨666666667, 687500000, 718750000⟩⟩ =
      some ⟨17, 6, 0, 6, 0, 0, 0, 0, 3, 0⟩ :=
  by decide +kernel

private theorem part_001101111 :
    fastVisit 20 ⟨⟨625000000, 656250000, 718750000⟩, ⟨666666667, 687500000, 750000000⟩⟩ =
      some ⟨9, 4, 0, 4, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_00111000000 :
    fastVisit 18 ⟨⟨583333333, 687500000, 687500000⟩, ⟨604166666, 703125000, 703125000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 1, 0, 4, 0⟩ :=
  by decide +kernel

private theorem part_00111000001 :
    fastVisit 18 ⟨⟨583333333, 687500000, 703125000⟩, ⟨604166666, 703125000, 718750000⟩⟩ =
      some ⟨19, 4, 0, 0, 0, 0, 5, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_0011100001 :
    fastVisit 19 ⟨⟨583333333, 703125000, 687500000⟩, ⟨604166666, 718750000, 718750000⟩⟩ =
      some ⟨7, 3, 0, 1, 0, 0, 1, 0, 2, 0⟩ :=
  by decide +kernel

private theorem part_001110001000 :
    fastVisit 17 ⟨⟨604166666, 687500000, 687500000⟩, ⟨614583333, 703125000, 703125000⟩⟩ =
      some ⟨13, 4, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_001110001001 :
    fastVisit 17 ⟨⟨614583333, 687500000, 687500000⟩, ⟨625000000, 703125000, 703125000⟩⟩ =
      some ⟨17, 4, 0, 2, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_00111000101 :
    fastVisit 18 ⟨⟨604166666, 687500000, 703125000⟩, ⟨625000000, 703125000, 718750000⟩⟩ =
      some ⟨7, 2, 0, 1, 0, 0, 0, 0, 3, 0⟩ :=
  by decide +kernel

private theorem part_0011100011 :
    fastVisit 19 ⟨⟨604166666, 703125000, 687500000⟩, ⟨625000000, 718750000, 718750000⟩⟩ =
      some ⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_00111001 :
    fastVisit 21 ⟨⟨583333333, 687500000, 718750000⟩, ⟨625000000, 718750000, 750000000⟩⟩ =
      some ⟨27, 6, 0, 7, 0, 0, 3, 0, 4, 0⟩ :=
  by decide +kernel

private theorem part_0011101 :
    fastVisit 22 ⟨⟨583333333, 718750000, 687500000⟩, ⟨625000000, 750000000, 750000000⟩⟩ =
      some ⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_001111 :
    fastVisit 23 ⟨⟨625000000, 687500000, 687500000⟩, ⟨666666667, 750000000, 750000000⟩⟩ =
      some ⟨21, 10, 0, 10, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_01000000 :
    fastVisit 21 ⟨⟨500000000, 500000000, 750000000⟩, ⟨537500000, 575000000, 812500000⟩⟩ =
      some ⟨21, 4, 0, 0, 0, 0, 0, 0, 11, 0⟩ :=
  by decide +kernel

private theorem part_01000001 :
    fastVisit 21 ⟨⟨537500000, 500000000, 750000000⟩, ⟨575000000, 575000000, 812500000⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_01000010 :
    fastVisit 21 ⟨⟨500000000, 500000000, 812500000⟩, ⟨537500000, 575000000, 875000000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 2, 0, 7, 5⟩ :=
  by decide +kernel

private theorem part_01000011 :
    fastVisit 21 ⟨⟨537500000, 500000000, 812500000⟩, ⟨575000000, 575000000, 875000000⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 0, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_01000100 :
    fastVisit 21 ⟨⟨500000000, 575000000, 750000000⟩, ⟨537500000, 650000000, 812500000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 5, 0, 3, 0⟩ :=
  by decide +kernel

private theorem part_010001010 :
    fastVisit 20 ⟨⟨537500000, 575000000, 750000000⟩, ⟨575000000, 612500000, 812500000⟩⟩ =
      some ⟨13, 3, 0, 0, 0, 0, 0, 0, 7, 0⟩ :=
  by decide +kernel

private theorem part_010001011 :
    fastVisit 20 ⟨⟨537500000, 612500000, 750000000⟩, ⟨575000000, 650000000, 812500000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 2, 0, 6, 0⟩ :=
  by decide +kernel

private theorem part_0100011 :
    fastVisit 22 ⟨⟨500000000, 575000000, 812500000⟩, ⟨575000000, 650000000, 875000000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 10, 0, 4, 0⟩ :=
  by decide +kernel

private theorem part_01001000 :
    fastVisit 21 ⟨⟨575000000, 575000000, 750000000⟩, ⟨612500000, 612500000, 812500000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 0, 0, 0, 5, 0⟩ :=
  by decide +kernel

private theorem part_01001001 :
    fastVisit 21 ⟨⟨575000000, 612500000, 750000000⟩, ⟨612500000, 650000000, 812500000⟩⟩ =
      some ⟨27, 5, 0, 0, 0, 0, 0, 0, 14, 0⟩ :=
  by decide +kernel

private theorem part_0100101 :
    fastVisit 22 ⟨⟨612500000, 575000000, 750000000⟩, ⟨650000000, 650000000, 812500000⟩⟩ =
      some ⟨19, 5, 0, 2, 0, 0, 0, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_010011 :
    fastVisit 23 ⟨⟨575000000, 575000000, 812500000⟩, ⟨650000000, 650000000, 875000000⟩⟩ =
      some ⟨21, 4, 0, 2, 0, 0, 0, 0, 9, 0⟩ :=
  by decide +kernel

private theorem part_0101000000 :
    fastVisit 19 ⟨⟨500000000, 500000000, 875000000⟩, ⟨537500000, 537500000, 906250000⟩⟩ =
      some ⟨9, 4, 0, 0, 0, 0, 0, 0, 0, 5⟩ :=
  by decide +kernel

private theorem part_0101000001 :
    fastVisit 19 ⟨⟨500000000, 500000000, 906250000⟩, ⟨537500000, 537500000, 937500000⟩⟩ =
      some ⟨25, 5, 0, 0, 0, 0, 3, 0, 0, 10⟩ :=
  by decide +kernel

private theorem part_010100001 :
    fastVisit 20 ⟨⟨500000000, 537500000, 875000000⟩, ⟨537500000, 575000000, 937500000⟩⟩ =
      some ⟨19, 5, 0, 0, 0, 0, 7, 0, 0, 3⟩ :=
  by decide +kernel

private theorem part_01010001 :
    fastVisit 21 ⟨⟨537500000, 500000000, 875000000⟩, ⟨575000000, 575000000, 937500000⟩⟩ =
      some ⟨11, 3, 0, 0, 0, 0, 0, 0, 1, 5⟩ :=
  by decide +kernel

private theorem part_01010010000 :
    fastVisit 18 ⟨⟨500000000, 500000000, 937500000⟩, ⟨518750000, 537500000, 968750000⟩⟩ =
      some ⟨13, 5, 0, 0, 0, 1, 5, 0, 0, 1⟩ :=
  by decide +kernel

private theorem part_01010010001 :
    fastVisit 18 ⟨⟨518750000, 500000000, 937500000⟩, ⟨537500000, 537500000, 968750000⟩⟩ =
      some ⟨17, 5, 0, 0, 0, 0, 7, 0, 0, 2⟩ :=
  by decide +kernel

private theorem part_01010010010 :
    fastVisit 18 ⟨⟨500000000, 500000000, 968750000⟩, ⟨518750000, 537500000, 1000000000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 1, 4, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_01010010011 :
    fastVisit 18 ⟨⟨518750000, 500000000, 968750000⟩, ⟨537500000, 537500000, 1000000000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 12, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_010100101 :
    fastVisit 20 ⟨⟨500000000, 537500000, 937500000⟩, ⟨537500000, 575000000, 1000000000⟩⟩ =
      some ⟨13, 5, 0, 0, 0, 0, 7, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_010100110 :
    fastVisit 20 ⟨⟨537500000, 537500000, 937500000⟩, ⟨575000000, 575000000, 968750000⟩⟩ =
      some ⟨15, 4, 0, 0, 0, 0, 7, 0, 0, 1⟩ :=
  by decide +kernel

private theorem part_010100111 :
    fastVisit 20 ⟨⟨537500000, 537500000, 968750000⟩, ⟨575000000, 575000000, 1000000000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 9, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_010101 :
    fastVisit 23 ⟨⟨500000000, 575000000, 875000000⟩, ⟨575000000, 650000000, 1000000000⟩⟩ =
      some ⟨25, 6, 0, 0, 0, 0, 12, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_010110 :
    fastVisit 23 ⟨⟨575000000, 575000000, 875000000⟩, ⟨650000000, 650000000, 937500000⟩⟩ =
      some ⟨19, 5, 0, 3, 0, 0, 2, 0, 4, 1⟩ :=
  by decide +kernel

private theorem part_010111 :
    fastVisit 23 ⟨⟨575000000, 575000000, 937500000⟩, ⟨650000000, 650000000, 1000000000⟩⟩ =
      some ⟨21, 7, 0, 4, 0, 0, 6, 0, 0, 1⟩ :=
  by decide +kernel

private theorem part_01100 :
    fastVisit 24 ⟨⟨500000000, 650000000, 750000000⟩, ⟨583333333, 800000000, 875000000⟩⟩ =
      some ⟨27, 9, 0, 0, 0, 0, 14, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_0110100000 :
    fastVisit 19 ⟨⟨583333333, 650000000, 750000000⟩, ⟨625000000, 687500000, 781250000⟩⟩ =
      some ⟨25, 4, 0, 3, 0, 0, 2, 0, 8, 0⟩ :=
  by decide +kernel

private theorem part_0110100001 :
    fastVisit 19 ⟨⟨583333333, 650000000, 781250000⟩, ⟨625000000, 687500000, 812500000⟩⟩ =
      some ⟨5, 2, 0, 2, 0, 0, 0, 0, 1, 0⟩ :=
  by decide +kernel

private theorem part_011010001 :
    fastVisit 20 ⟨⟨583333333, 687500000, 750000000⟩, ⟨625000000, 725000000, 812500000⟩⟩ =
      some ⟨11, 5, 0, 5, 0, 0, 1, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_01101001 :
    fastVisit 21 ⟨⟨625000000, 650000000, 750000000⟩, ⟨666666667, 725000000, 812500000⟩⟩ =
      some ⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_0110101 :
    fastVisit 22 ⟨⟨583333333, 650000000, 812500000⟩, ⟨666666667, 725000000, 875000000⟩⟩ =
      some ⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_011011 :
    fastVisit 23 ⟨⟨583333333, 725000000, 750000000⟩, ⟨666666667, 800000000, 875000000⟩⟩ =
      some ⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_0111 :
    fastVisit 25 ⟨⟨500000000, 650000000, 875000000⟩, ⟨666666667, 800000000, 1000000000⟩⟩ =
      some ⟨11, 4, 0, 2, 0, 0, 4, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_10000000000 :
    fastVisit 18 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨518750000, 537500000, 1031250000⟩⟩ =
      some ⟨9, 3, 0, 0, 0, 1, 4, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_10000000001 :
    fastVisit 18 ⟨⟨518750000, 500000000, 1000000000⟩, ⟨537500000, 537500000, 1031250000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 12, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_1000000001 :
    fastVisit 19 ⟨⟨500000000, 500000000, 1031250000⟩, ⟨537500000, 537500000, 1062500000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 1, 8, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_100000001 :
    fastVisit 20 ⟨⟨500000000, 537500000, 1000000000⟩, ⟨537500000, 575000000, 1062500000⟩⟩ =
      some ⟨7, 2, 0, 0, 0, 0, 4, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_100000010 :
    fastVisit 20 ⟨⟨537500000, 537500000, 1000000000⟩, ⟨575000000, 575000000, 1031250000⟩⟩ =
      some ⟨17, 4, 0, 0, 0, 0, 9, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_100000011 :
    fastVisit 20 ⟨⟨537500000, 537500000, 1031250000⟩, ⟨575000000, 575000000, 1062500000⟩⟩ =
      some ⟨11, 4, 0, 0, 0, 0, 6, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_10000010 :
    fastVisit 21 ⟨⟨500000000, 500000000, 1062500000⟩, ⟨537500000, 575000000, 1125000000⟩⟩ =
      some ⟨17, 5, 0, 0, 0, 0, 6, 3, 0, 0⟩ :=
  by decide +kernel

private theorem part_10000011 :
    fastVisit 21 ⟨⟨537500000, 500000000, 1062500000⟩, ⟨575000000, 575000000, 1125000000⟩⟩ =
      some ⟨23, 5, 0, 0, 0, 0, 12, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_100001 :
    fastVisit 23 ⟨⟨500000000, 575000000, 1000000000⟩, ⟨575000000, 650000000, 1125000000⟩⟩ =
      some ⟨13, 5, 0, 0, 0, 0, 7, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_100010 :
    fastVisit 23 ⟨⟨575000000, 575000000, 1000000000⟩, ⟨650000000, 650000000, 1062500000⟩⟩ =
      some ⟨17, 7, 0, 6, 0, 0, 3, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_100011 :
    fastVisit 23 ⟨⟨575000000, 575000000, 1062500000⟩, ⟨650000000, 650000000, 1125000000⟩⟩ =
      some ⟨11, 4, 0, 4, 0, 0, 2, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_10010 :
    fastVisit 24 ⟨⟨500000000, 500000000, 1125000000⟩, ⟨575000000, 650000000, 1250000000⟩⟩ =
      some ⟨19, 6, 0, 0, 0, 0, 6, 4, 0, 0⟩ :=
  by decide +kernel

private theorem part_10011 :
    fastVisit 24 ⟨⟨575000000, 500000000, 1125000000⟩, ⟨650000000, 650000000, 1250000000⟩⟩ =
      some ⟨23, 5, 0, 8, 0, 0, 4, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_101 :
    fastVisit 26 ⟨⟨500000000, 650000000, 1000000000⟩, ⟨666666667, 800000000, 1250000000⟩⟩ =
      some ⟨7, 2, 0, 2, 0, 0, 2, 0, 0, 0⟩ :=
  by decide +kernel

private theorem part_11 :
    fastVisit 27 ⟨⟨500000000, 500000000, 1250000000⟩, ⟨666666667, 800000000, 1500000000⟩⟩ =
      some ⟨19, 6, 0, 4, 0, 0, 2, 4, 0, 0⟩ :=
  by decide +kernel

/- Verified splits, from the deepest level back to the root. -/

private theorem part_0011001110011100111000 :
    fastVisit 7 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666015625, 666992187, 666992187⟩⟩ =
      some ⟨31, 7, 0, 0, 3, 0, 0, 0, 13, 0⟩ :=
  combine 6 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666015625, 666992187, 666992187⟩⟩
    (by decide +kernel) part_00110011100111001110000 part_00110011100111001110001

private theorem part_001100111001110010000 :
    fastVisit 8 ⟨⟨664062500, 664062500, 664062500⟩, ⟨665039062, 665039062, 666015625⟩⟩ =
      some ⟨33, 6, 0, 0, 0, 0, 0, 0, 17, 0⟩ :=
  combine 7 ⟨⟨664062500, 664062500, 664062500⟩, ⟨665039062, 665039062, 666015625⟩⟩
    (by decide +kernel) part_0011001110011100100000 part_0011001110011100100001

private theorem part_001100111001110010001 :
    fastVisit 8 ⟨⟨664062500, 665039062, 664062500⟩, ⟨665039062, 666015625, 666015625⟩⟩ =
      some ⟨31, 5, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 7 ⟨⟨664062500, 665039062, 664062500⟩, ⟨665039062, 666015625, 666015625⟩⟩
    (by decide +kernel) part_0011001110011100100010 part_0011001110011100100011

private theorem part_001100111001110010010 :
    fastVisit 8 ⟨⟨665039062, 665039062, 665039062⟩, ⟨665527343, 666015625, 666015625⟩⟩ =
      some ⟨41, 6, 0, 0, 0, 0, 0, 0, 21, 0⟩ :=
  combine 7 ⟨⟨665039062, 665039062, 665039062⟩, ⟨665527343, 666015625, 666015625⟩⟩
    (by decide +kernel) part_0011001110011100100100 part_0011001110011100100101

private theorem part_001100111001110011000 :
    fastVisit 8 ⟨⟨664062500, 666015625, 666015625⟩, ⟨665364583, 666992187, 666992187⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 7 ⟨⟨664062500, 666015625, 666015625⟩, ⟨665364583, 666992187, 666992187⟩⟩
    (by decide +kernel) part_0011001110011100110000 part_0011001110011100110001

private theorem part_001100111001110011100 :
    fastVisit 8 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666666667, 666992187, 666992187⟩⟩ =
      some ⟨33, 8, 0, 0, 4, 0, 0, 0, 13, 0⟩ :=
  combine 7 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666666667, 666992187, 666992187⟩⟩
    (by decide +kernel) part_0011001110011100111000 part_0011001110011100111001

private theorem part_00110011100111000001 :
    fastVisit 9 ⟨⟨662760416, 664062500, 664062500⟩, ⟨664062500, 666015625, 666015625⟩⟩ =
      some ⟨33, 6, 0, 0, 0, 0, 0, 0, 17, 0⟩ :=
  combine 8 ⟨⟨662760416, 664062500, 664062500⟩, ⟨664062500, 666015625, 666015625⟩⟩
    (by decide +kernel) part_001100111001110000010 part_001100111001110000011

private theorem part_00110011100111001000 :
    fastVisit 9 ⟨⟨664062500, 664062500, 664062500⟩, ⟨665039062, 666015625, 666015625⟩⟩ =
      some ⟨65, 7, 0, 0, 0, 0, 0, 0, 33, 0⟩ :=
  combine 8 ⟨⟨664062500, 664062500, 664062500⟩, ⟨665039062, 666015625, 666015625⟩⟩
    (by decide +kernel) part_001100111001110010000 part_001100111001110010001

private theorem part_00110011100111001001 :
    fastVisit 9 ⟨⟨665039062, 664062500, 664062500⟩, ⟨666015625, 666015625, 666015625⟩⟩ =
      some ⟨61, 7, 0, 0, 1, 0, 0, 0, 30, 0⟩ :=
  combine 8 ⟨⟨665039062, 664062500, 664062500⟩, ⟨666015625, 666015625, 666015625⟩⟩
    (by decide +kernel) part_001100111001110010010 part_001100111001110010011

private theorem part_00110011100111001100 :
    fastVisit 9 ⟨⟨664062500, 666015625, 666015625⟩, ⟨665364583, 666992187, 667968750⟩⟩ =
      some ⟨45, 6, 0, 0, 0, 0, 0, 0, 23, 0⟩ :=
  combine 8 ⟨⟨664062500, 666015625, 666015625⟩, ⟨665364583, 666992187, 667968750⟩⟩
    (by decide +kernel) part_001100111001110011000 part_001100111001110011001

private theorem part_00110011100111001110 :
    fastVisit 9 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666666667, 666992187, 667968750⟩⟩ =
      some ⟨61, 9, 0, 3, 7, 0, 0, 0, 21, 0⟩ :=
  combine 8 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666666667, 666992187, 667968750⟩⟩
    (by decide +kernel) part_001100111001110011100 part_001100111001110011101

private theorem part_0011001110011100000 :
    fastVisit 10 ⟨⟨661458333, 664062500, 664062500⟩, ⟨664062500, 666015625, 666015625⟩⟩ =
      some ⟨47, 7, 0, 0, 0, 0, 0, 0, 24, 0⟩ :=
  combine 9 ⟨⟨661458333, 664062500, 664062500⟩, ⟨664062500, 666015625, 666015625⟩⟩
    (by decide +kernel) part_00110011100111000000 part_00110011100111000001

private theorem part_0011001110011100100 :
    fastVisit 10 ⟨⟨664062500, 664062500, 664062500⟩, ⟨666015625, 666015625, 666015625⟩⟩ =
      some ⟨127, 8, 0, 0, 1, 0, 0, 0, 63, 0⟩ :=
  combine 9 ⟨⟨664062500, 664062500, 664062500⟩, ⟨666015625, 666015625, 666015625⟩⟩
    (by decide +kernel) part_00110011100111001000 part_00110011100111001001

private theorem part_0011001110011100101 :
    fastVisit 10 ⟨⟨664062500, 664062500, 666015625⟩, ⟨666015625, 666015625, 667968750⟩⟩ =
      some ⟨45, 8, 0, 0, 2, 0, 0, 0, 21, 0⟩ :=
  combine 9 ⟨⟨664062500, 664062500, 666015625⟩, ⟨666015625, 666015625, 667968750⟩⟩
    (by decide +kernel) part_00110011100111001010 part_00110011100111001011

private theorem part_0011001110011100110 :
    fastVisit 10 ⟨⟨664062500, 666015625, 666015625⟩, ⟨665364583, 667968750, 667968750⟩⟩ =
      some ⟨69, 7, 0, 1, 0, 0, 0, 0, 34, 0⟩ :=
  combine 9 ⟨⟨664062500, 666015625, 666015625⟩, ⟨665364583, 667968750, 667968750⟩⟩
    (by decide +kernel) part_00110011100111001100 part_00110011100111001101

private theorem part_0011001110011100111 :
    fastVisit 10 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666666667, 667968750, 667968750⟩⟩ =
      some ⟨79, 10, 0, 7, 9, 0, 0, 0, 24, 0⟩ :=
  combine 9 ⟨⟨665364583, 666015625, 666015625⟩, ⟨666666667, 667968750, 667968750⟩⟩
    (by decide +kernel) part_00110011100111001110 part_00110011100111001111

private theorem part_001100111001110000 :
    fastVisit 11 ⟨⟨661458333, 664062500, 664062500⟩, ⟨664062500, 666015625, 667968750⟩⟩ =
      some ⟨59, 8, 0, 0, 0, 0, 0, 0, 30, 0⟩ :=
  combine 10 ⟨⟨661458333, 664062500, 664062500⟩, ⟨664062500, 666015625, 667968750⟩⟩
    (by decide +kernel) part_0011001110011100000 part_0011001110011100001

private theorem part_001100111001110001 :
    fastVisit 11 ⟨⟨661458333, 666015625, 664062500⟩, ⟨664062500, 667968750, 667968750⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 10 ⟨⟨661458333, 666015625, 664062500⟩, ⟨664062500, 667968750, 667968750⟩⟩
    (by decide +kernel) part_0011001110011100010 part_0011001110011100011

private theorem part_001100111001110010 :
    fastVisit 11 ⟨⟨664062500, 664062500, 664062500⟩, ⟨666666667, 666015625, 667968750⟩⟩ =
      some ⟨173, 9, 0, 0, 3, 0, 0, 0, 84, 0⟩ :=
  combine 10 ⟨⟨664062500, 664062500, 664062500⟩, ⟨666666667, 666015625, 667968750⟩⟩
    (by decide +kernel) part_0011001110011100100 part_0011001110011100101

private theorem part_001100111001110011 :
    fastVisit 11 ⟨⟨664062500, 666015625, 664062500⟩, ⟨666666667, 667968750, 667968750⟩⟩ =
      some ⟨149, 11, 0, 8, 9, 0, 0, 0, 58, 0⟩ :=
  combine 10 ⟨⟨664062500, 666015625, 664062500⟩, ⟨666666667, 667968750, 667968750⟩⟩
    (by decide +kernel) part_0011001110011100110 part_0011001110011100111

private theorem part_001100111001110111 :
    fastVisit 11 ⟨⟨664062500, 666015625, 667968750⟩, ⟨666666667, 667968750, 671875000⟩⟩ =
      some ⟨33, 6, 0, 7, 0, 0, 0, 0, 10, 0⟩ :=
  combine 10 ⟨⟨664062500, 666015625, 667968750⟩, ⟨666666667, 667968750, 671875000⟩⟩
    (by decide +kernel) part_0011001110011101110 part_0011001110011101111

private theorem part_00110011100111000 :
    fastVisit 12 ⟨⟨661458333, 664062500, 664062500⟩, ⟨664062500, 667968750, 667968750⟩⟩ =
      some ⟨89, 9, 0, 0, 0, 0, 0, 0, 45, 0⟩ :=
  combine 11 ⟨⟨661458333, 664062500, 664062500⟩, ⟨664062500, 667968750, 667968750⟩⟩
    (by decide +kernel) part_001100111001110000 part_001100111001110001

private theorem part_00110011100111001 :
    fastVisit 12 ⟨⟨664062500, 664062500, 664062500⟩, ⟨666666667, 667968750, 667968750⟩⟩ =
      some ⟨323, 12, 0, 8, 12, 0, 0, 0, 142, 0⟩ :=
  combine 11 ⟨⟨664062500, 664062500, 664062500⟩, ⟨666666667, 667968750, 667968750⟩⟩
    (by decide +kernel) part_001100111001110010 part_001100111001110011

private theorem part_00110011100111011 :
    fastVisit 12 ⟨⟨664062500, 664062500, 667968750⟩, ⟨666666667, 667968750, 671875000⟩⟩ =
      some ⟨43, 7, 0, 7, 0, 0, 0, 0, 15, 0⟩ :=
  combine 11 ⟨⟨664062500, 664062500, 667968750⟩, ⟨666666667, 667968750, 671875000⟩⟩
    (by decide +kernel) part_001100111001110110 part_001100111001110111

private theorem part_0011001110010000 :
    fastVisit 13 ⟨⟨656250000, 656250000, 656250000⟩, ⟨660156250, 660156250, 664062500⟩⟩ =
      some ⟨31, 6, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 12 ⟨⟨656250000, 656250000, 656250000⟩, ⟨660156250, 660156250, 664062500⟩⟩
    (by decide +kernel) part_00110011100100000 part_00110011100100001

private theorem part_0011001110010001 :
    fastVisit 13 ⟨⟨656250000, 660156250, 656250000⟩, ⟨660156250, 664062500, 664062500⟩⟩ =
      some ⟨31, 5, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 12 ⟨⟨656250000, 660156250, 656250000⟩, ⟨660156250, 664062500, 664062500⟩⟩
    (by decide +kernel) part_00110011100100010 part_00110011100100011

private theorem part_0011001110010010 :
    fastVisit 13 ⟨⟨660156250, 660156250, 660156250⟩, ⟨662109375, 664062500, 664062500⟩⟩ =
      some ⟨37, 6, 0, 0, 0, 0, 0, 0, 19, 0⟩ :=
  combine 12 ⟨⟨660156250, 660156250, 660156250⟩, ⟨662109375, 664062500, 664062500⟩⟩
    (by decide +kernel) part_00110011100100100 part_00110011100100101

private theorem part_0011001110010011 :
    fastVisit 13 ⟨⟨662109375, 660156250, 660156250⟩, ⟨664062500, 664062500, 664062500⟩⟩ =
      some ⟨33, 5, 0, 0, 0, 0, 0, 0, 17, 0⟩ :=
  combine 12 ⟨⟨662109375, 660156250, 660156250⟩, ⟨664062500, 664062500, 664062500⟩⟩
    (by decide +kernel) part_00110011100100110 part_00110011100100111

private theorem part_0011001110010110 :
    fastVisit 13 ⟨⟨660156250, 660156250, 664062500⟩, ⟨664062500, 664062500, 667968750⟩⟩ =
      some ⟨31, 6, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 12 ⟨⟨660156250, 660156250, 664062500⟩, ⟨664062500, 664062500, 667968750⟩⟩
    (by decide +kernel) part_00110011100101100 part_00110011100101101

private theorem part_0011001110011000 :
    fastVisit 13 ⟨⟨656250000, 664062500, 664062500⟩, ⟨661458333, 667968750, 667968750⟩⟩ =
      some ⟨35, 7, 0, 0, 0, 0, 0, 0, 18, 0⟩ :=
  combine 12 ⟨⟨656250000, 664062500, 664062500⟩, ⟨661458333, 667968750, 667968750⟩⟩
    (by decide +kernel) part_00110011100110000 part_00110011100110001

private theorem part_0011001110011100 :
    fastVisit 13 ⟨⟨661458333, 664062500, 664062500⟩, ⟨666666667, 667968750, 667968750⟩⟩ =
      some ⟨413, 13, 0, 8, 12, 0, 0, 0, 187, 0⟩ :=
  combine 12 ⟨⟨661458333, 664062500, 664062500⟩, ⟨666666667, 667968750, 667968750⟩⟩
    (by decide +kernel) part_00110011100111000 part_00110011100111001

private theorem part_0011001110011101 :
    fastVisit 13 ⟨⟨661458333, 664062500, 667968750⟩, ⟨666666667, 667968750, 671875000⟩⟩ =
      some ⟨65, 8, 0, 7, 0, 0, 0, 0, 26, 0⟩ :=
  combine 12 ⟨⟨661458333, 664062500, 667968750⟩, ⟨666666667, 667968750, 671875000⟩⟩
    (by decide +kernel) part_00110011100111010 part_00110011100111011

private theorem part_001100111000001 :
    fastVisit 14 ⟨⟨651041666, 656250000, 656250000⟩, ⟨656250000, 664062500, 664062500⟩⟩ =
      some ⟨35, 7, 0, 0, 0, 0, 0, 0, 18, 0⟩ :=
  combine 13 ⟨⟨651041666, 656250000, 656250000⟩, ⟨656250000, 664062500, 664062500⟩⟩
    (by decide +kernel) part_0011001110000010 part_0011001110000011

private theorem part_001100111001000 :
    fastVisit 14 ⟨⟨656250000, 656250000, 656250000⟩, ⟨660156250, 664062500, 664062500⟩⟩ =
      some ⟨63, 7, 0, 0, 0, 0, 0, 0, 32, 0⟩ :=
  combine 13 ⟨⟨656250000, 656250000, 656250000⟩, ⟨660156250, 664062500, 664062500⟩⟩
    (by decide +kernel) part_0011001110010000 part_0011001110010001

private theorem part_001100111001001 :
    fastVisit 14 ⟨⟨660156250, 656250000, 656250000⟩, ⟨664062500, 664062500, 664062500⟩⟩ =
      some ⟨71, 7, 0, 0, 0, 0, 0, 0, 36, 0⟩ :=
  combine 13 ⟨⟨660156250, 656250000, 656250000⟩, ⟨664062500, 664062500, 664062500⟩⟩
    (by decide +kernel) part_0011001110010010 part_0011001110010011

private theorem part_001100111001011 :
    fastVisit 14 ⟨⟨660156250, 656250000, 664062500⟩, ⟨664062500, 664062500, 671875000⟩⟩ =
      some ⟨37, 7, 0, 0, 0, 0, 0, 0, 19, 0⟩ :=
  combine 13 ⟨⟨660156250, 656250000, 664062500⟩, ⟨664062500, 664062500, 671875000⟩⟩
    (by decide +kernel) part_0011001110010110 part_0011001110010111

private theorem part_001100111001100 :
    fastVisit 14 ⟨⟨656250000, 664062500, 664062500⟩, ⟨661458333, 667968750, 671875000⟩⟩ =
      some ⟨47, 8, 0, 0, 0, 0, 0, 0, 24, 0⟩ :=
  combine 13 ⟨⟨656250000, 664062500, 664062500⟩, ⟨661458333, 667968750, 671875000⟩⟩
    (by decide +kernel) part_0011001110011000 part_0011001110011001

private theorem part_001100111001110 :
    fastVisit 14 ⟨⟨661458333, 664062500, 664062500⟩, ⟨666666667, 667968750, 671875000⟩⟩ =
      some ⟨479, 14, 0, 15, 12, 0, 0, 0, 213, 0⟩ :=
  combine 13 ⟨⟨661458333, 664062500, 664062500⟩, ⟨666666667, 667968750, 671875000⟩⟩
    (by decide +kernel) part_0011001110011100 part_0011001110011101

private theorem part_001100111001111 :
    fastVisit 14 ⟨⟨661458333, 667968750, 664062500⟩, ⟨666666667, 671875000, 671875000⟩⟩ =
      some ⟨39, 8, 0, 11, 0, 0, 0, 0, 9, 0⟩ :=
  combine 13 ⟨⟨661458333, 667968750, 664062500⟩, ⟨666666667, 671875000, 671875000⟩⟩
    (by decide +kernel) part_0011001110011110 part_0011001110011111

private theorem part_00110011100000 :
    fastVisit 15 ⟨⟨645833333, 656250000, 656250000⟩, ⟨656250000, 664062500, 664062500⟩⟩ =
      some ⟨53, 8, 0, 0, 0, 0, 0, 0, 27, 0⟩ :=
  combine 14 ⟨⟨645833333, 656250000, 656250000⟩, ⟨656250000, 664062500, 664062500⟩⟩
    (by decide +kernel) part_001100111000000 part_001100111000001

private theorem part_00110011100100 :
    fastVisit 15 ⟨⟨656250000, 656250000, 656250000⟩, ⟨664062500, 664062500, 664062500⟩⟩ =
      some ⟨135, 8, 0, 0, 0, 0, 0, 0, 68, 0⟩ :=
  combine 14 ⟨⟨656250000, 656250000, 656250000⟩, ⟨664062500, 664062500, 664062500⟩⟩
    (by decide +kernel) part_001100111001000 part_001100111001001

private theorem part_00110011100101 :
    fastVisit 15 ⟨⟨656250000, 656250000, 664062500⟩, ⟨664062500, 664062500, 671875000⟩⟩ =
      some ⟨59, 8, 0, 0, 0, 0, 0, 0, 30, 0⟩ :=
  combine 14 ⟨⟨656250000, 656250000, 664062500⟩, ⟨664062500, 664062500, 671875000⟩⟩
    (by decide +kernel) part_001100111001010 part_001100111001011

private theorem part_00110011100110 :
    fastVisit 15 ⟨⟨656250000, 664062500, 664062500⟩, ⟨661458333, 671875000, 671875000⟩⟩ =
      some ⟨75, 9, 0, 1, 0, 0, 0, 0, 37, 0⟩ :=
  combine 14 ⟨⟨656250000, 664062500, 664062500⟩, ⟨661458333, 671875000, 671875000⟩⟩
    (by decide +kernel) part_001100111001100 part_001100111001101

private theorem part_00110011100111 :
    fastVisit 15 ⟨⟨661458333, 664062500, 664062500⟩, ⟨666666667, 671875000, 671875000⟩⟩ =
      some ⟨519, 15, 0, 26, 12, 0, 0, 0, 222, 0⟩ :=
  combine 14 ⟨⟨661458333, 664062500, 664062500⟩, ⟨666666667, 671875000, 671875000⟩⟩
    (by decide +kernel) part_001100111001110 part_001100111001111

private theorem part_00110011101110 :
    fastVisit 15 ⟨⟨656250000, 664062500, 671875000⟩, ⟨666666667, 671875000, 679687500⟩⟩ =
      some ⟨29, 5, 0, 5, 0, 0, 0, 0, 10, 0⟩ :=
  combine 14 ⟨⟨656250000, 664062500, 671875000⟩, ⟨666666667, 671875000, 679687500⟩⟩
    (by decide +kernel) part_001100111011100 part_001100111011101

private theorem part_0011001110000 :
    fastVisit 16 ⟨⟨645833333, 656250000, 656250000⟩, ⟨656250000, 664062500, 671875000⟩⟩ =
      some ⟨77, 9, 0, 0, 0, 0, 0, 0, 39, 0⟩ :=
  combine 15 ⟨⟨645833333, 656250000, 656250000⟩, ⟨656250000, 664062500, 671875000⟩⟩
    (by decide +kernel) part_00110011100000 part_00110011100001

private theorem part_0011001110001 :
    fastVisit 16 ⟨⟨645833333, 664062500, 656250000⟩, ⟨656250000, 671875000, 671875000⟩⟩ =
      some ⟨39, 6, 0, 0, 0, 0, 0, 0, 20, 0⟩ :=
  combine 15 ⟨⟨645833333, 664062500, 656250000⟩, ⟨656250000, 671875000, 671875000⟩⟩
    (by decide +kernel) part_00110011100010 part_00110011100011

private theorem part_0011001110010 :
    fastVisit 16 ⟨⟨656250000, 656250000, 656250000⟩, ⟨666666667, 664062500, 671875000⟩⟩ =
      some ⟨195, 9, 0, 0, 0, 0, 0, 0, 98, 0⟩ :=
  combine 15 ⟨⟨656250000, 656250000, 656250000⟩, ⟨666666667, 664062500, 671875000⟩⟩
    (by decide +kernel) part_00110011100100 part_00110011100101

private theorem part_0011001110011 :
    fastVisit 16 ⟨⟨656250000, 664062500, 656250000⟩, ⟨666666667, 671875000, 671875000⟩⟩ =
      some ⟨595, 16, 0, 27, 12, 0, 0, 0, 259, 0⟩ :=
  combine 15 ⟨⟨656250000, 664062500, 656250000⟩, ⟨666666667, 671875000, 671875000⟩⟩
    (by decide +kernel) part_00110011100110 part_00110011100111

private theorem part_0011001110111 :
    fastVisit 16 ⟨⟨656250000, 664062500, 671875000⟩, ⟨666666667, 671875000, 687500000⟩⟩ =
      some ⟨35, 6, 0, 7, 0, 0, 0, 0, 11, 0⟩ :=
  combine 15 ⟨⟨656250000, 664062500, 671875000⟩, ⟨666666667, 671875000, 687500000⟩⟩
    (by decide +kernel) part_00110011101110 part_00110011101111

private theorem part_001100000100 :
    fastVisit 17 ⟨⟨604166666, 625000000, 625000000⟩, ⟨625000000, 640625000, 640625000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 16 ⟨⟨604166666, 625000000, 625000000⟩, ⟨625000000, 640625000, 640625000⟩⟩
    (by decide +kernel) part_0011000001000 part_0011000001001

private theorem part_001100110001 :
    fastVisit 17 ⟨⟨635416666, 656250000, 656250000⟩, ⟨645833333, 671875000, 671875000⟩⟩ =
      some ⟨35, 6, 0, 0, 0, 0, 0, 0, 18, 0⟩ :=
  combine 16 ⟨⟨635416666, 656250000, 656250000⟩, ⟨645833333, 671875000, 671875000⟩⟩
    (by decide +kernel) part_0011001100010 part_0011001100011

private theorem part_001100111000 :
    fastVisit 17 ⟨⟨645833333, 656250000, 656250000⟩, ⟨656250000, 671875000, 671875000⟩⟩ =
      some ⟨117, 10, 0, 0, 0, 0, 0, 0, 59, 0⟩ :=
  combine 16 ⟨⟨645833333, 656250000, 656250000⟩, ⟨656250000, 671875000, 671875000⟩⟩
    (by decide +kernel) part_0011001110000 part_0011001110001

private theorem part_001100111001 :
    fastVisit 17 ⟨⟨656250000, 656250000, 656250000⟩, ⟨666666667, 671875000, 671875000⟩⟩ =
      some ⟨791, 17, 0, 27, 12, 0, 0, 0, 357, 0⟩ :=
  combine 16 ⟨⟨656250000, 656250000, 656250000⟩, ⟨666666667, 671875000, 671875000⟩⟩
    (by decide +kernel) part_0011001110010 part_0011001110011

private theorem part_001100111010 :
    fastVisit 17 ⟨⟨645833333, 656250000, 671875000⟩, ⟨656250000, 671875000, 687500000⟩⟩ =
      some ⟨31, 6, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 16 ⟨⟨645833333, 656250000, 671875000⟩, ⟨656250000, 671875000, 687500000⟩⟩
    (by decide +kernel) part_0011001110100 part_0011001110101

private theorem part_001100111011 :
    fastVisit 17 ⟨⟨656250000, 656250000, 671875000⟩, ⟨666666667, 671875000, 687500000⟩⟩ =
      some ⟨49, 7, 0, 7, 0, 0, 0, 0, 18, 0⟩ :=
  combine 16 ⟨⟨656250000, 656250000, 671875000⟩, ⟨666666667, 671875000, 687500000⟩⟩
    (by decide +kernel) part_0011001110110 part_0011001110111

private theorem part_001100111100 :
    fastVisit 17 ⟨⟨645833333, 671875000, 671875000⟩, ⟨656250000, 679687500, 687500000⟩⟩ =
      some ⟨29, 6, 0, 5, 0, 0, 0, 0, 10, 0⟩ :=
  combine 16 ⟨⟨645833333, 671875000, 671875000⟩, ⟨656250000, 679687500, 687500000⟩⟩
    (by decide +kernel) part_0011001111000 part_0011001111001

private theorem part_00010100101 :
    fastVisit 18 ⟨⟨515625000, 593750000, 625000000⟩, ⟨531250000, 625000000, 656250000⟩⟩ =
      some ⟨35, 6, 0, 0, 0, 0, 0, 0, 18, 0⟩ :=
  combine 17 ⟨⟨515625000, 593750000, 625000000⟩, ⟨531250000, 625000000, 656250000⟩⟩
    (by decide +kernel) part_000101001010 part_000101001011

private theorem part_00100000000 :
    fastVisit 18 ⟨⟨500000000, 625000000, 625000000⟩, ⟨520833333, 640625000, 656250000⟩⟩ =
      some ⟨35, 6, 0, 0, 0, 0, 0, 0, 18, 0⟩ :=
  combine 17 ⟨⟨500000000, 625000000, 625000000⟩, ⟨520833333, 640625000, 656250000⟩⟩
    (by decide +kernel) part_001000000000 part_001000000001

private theorem part_00100000010 :
    fastVisit 18 ⟨⟨520833333, 625000000, 625000000⟩, ⟨541666666, 640625000, 656250000⟩⟩ =
      some ⟨51, 6, 0, 0, 0, 0, 0, 0, 26, 0⟩ :=
  combine 17 ⟨⟨520833333, 625000000, 625000000⟩, ⟨541666666, 640625000, 656250000⟩⟩
    (by decide +kernel) part_001000000100 part_001000000101

private theorem part_00100000011 :
    fastVisit 18 ⟨⟨520833333, 640625000, 625000000⟩, ⟨541666666, 656250000, 656250000⟩⟩ =
      some ⟨35, 5, 0, 0, 0, 0, 5, 0, 13, 0⟩ :=
  combine 17 ⟨⟨520833333, 640625000, 625000000⟩, ⟨541666666, 656250000, 656250000⟩⟩
    (by decide +kernel) part_001000000110 part_001000000111

private theorem part_00100010101 :
    fastVisit 18 ⟨⟨541666666, 640625000, 656250000⟩, ⟨562499999, 656250000, 687500000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 17 ⟨⟨541666666, 640625000, 656250000⟩, ⟨562499999, 656250000, 687500000⟩⟩
    (by decide +kernel) part_001000101010 part_001000101011

private theorem part_00100011000 :
    fastVisit 18 ⟨⟨541666666, 656250000, 656250000⟩, ⟨562499999, 671875000, 671875000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 5, 0, 10, 0⟩ :=
  combine 17 ⟨⟨541666666, 656250000, 656250000⟩, ⟨562499999, 671875000, 671875000⟩⟩
    (by decide +kernel) part_001000110000 part_001000110001

private theorem part_00100111011 :
    fastVisit 18 ⟨⟨562499999, 671875000, 687500000⟩, ⟨583333333, 687500000, 718750000⟩⟩ =
      some ⟨31, 6, 0, 0, 0, 0, 8, 0, 8, 0⟩ :=
  combine 17 ⟨⟨562499999, 671875000, 687500000⟩, ⟨583333333, 687500000, 718750000⟩⟩
    (by decide +kernel) part_001001110110 part_001001110111

private theorem part_00110000000 :
    fastVisit 18 ⟨⟨583333333, 625000000, 625000000⟩, ⟨604166666, 640625000, 656250000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 17 ⟨⟨583333333, 625000000, 625000000⟩, ⟨604166666, 640625000, 656250000⟩⟩
    (by decide +kernel) part_001100000000 part_001100000001

private theorem part_00110000010 :
    fastVisit 18 ⟨⟨604166666, 625000000, 625000000⟩, ⟨625000000, 640625000, 656250000⟩⟩ =
      some ⟨45, 6, 0, 0, 0, 0, 0, 0, 23, 0⟩ :=
  combine 17 ⟨⟨604166666, 625000000, 625000000⟩, ⟨625000000, 640625000, 656250000⟩⟩
    (by decide +kernel) part_001100000100 part_001100000101

private theorem part_00110010000 :
    fastVisit 18 ⟨⟨625000000, 625000000, 625000000⟩, ⟨640625000, 640625000, 656250000⟩⟩ =
      some ⟨45, 6, 0, 0, 0, 0, 0, 0, 23, 0⟩ :=
  combine 17 ⟨⟨625000000, 625000000, 625000000⟩, ⟨640625000, 640625000, 656250000⟩⟩
    (by decide +kernel) part_001100100000 part_001100100001

private theorem part_00110010001 :
    fastVisit 18 ⟨⟨625000000, 640625000, 625000000⟩, ⟨640625000, 656250000, 656250000⟩⟩ =
      some ⟨43, 6, 0, 0, 0, 0, 0, 0, 22, 0⟩ :=
  combine 17 ⟨⟨625000000, 640625000, 625000000⟩, ⟨640625000, 656250000, 656250000⟩⟩
    (by decide +kernel) part_001100100010 part_001100100011

private theorem part_00110010010 :
    fastVisit 18 ⟨⟨640625000, 640625000, 640625000⟩, ⟨648437500, 656250000, 656250000⟩⟩ =
      some ⟨49, 6, 0, 0, 0, 0, 0, 0, 25, 0⟩ :=
  combine 17 ⟨⟨640625000, 640625000, 640625000⟩, ⟨648437500, 656250000, 656250000⟩⟩
    (by decide +kernel) part_001100100100 part_001100100101

private theorem part_00110010011 :
    fastVisit 18 ⟨⟨648437500, 640625000, 640625000⟩, ⟨656250000, 656250000, 656250000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 17 ⟨⟨648437500, 640625000, 640625000⟩, ⟨656250000, 656250000, 656250000⟩⟩
    (by decide +kernel) part_001100100110 part_001100100111

private theorem part_00110010110 :
    fastVisit 18 ⟨⟨640625000, 640625000, 656250000⟩, ⟨656250000, 656250000, 671875000⟩⟩ =
      some ⟨39, 6, 0, 0, 0, 0, 0, 0, 20, 0⟩ :=
  combine 17 ⟨⟨640625000, 640625000, 656250000⟩, ⟨656250000, 656250000, 671875000⟩⟩
    (by decide +kernel) part_001100101100 part_001100101101

private theorem part_00110011000 :
    fastVisit 18 ⟨⟨625000000, 656250000, 656250000⟩, ⟨645833333, 671875000, 671875000⟩⟩ =
      some ⟨55, 7, 0, 0, 0, 0, 0, 0, 28, 0⟩ :=
  combine 17 ⟨⟨625000000, 656250000, 656250000⟩, ⟨645833333, 671875000, 671875000⟩⟩
    (by decide +kernel) part_001100110000 part_001100110001

private theorem part_00110011001 :
    fastVisit 18 ⟨⟨625000000, 656250000, 671875000⟩, ⟨645833333, 671875000, 687500000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 17 ⟨⟨625000000, 656250000, 671875000⟩, ⟨645833333, 671875000, 687500000⟩⟩
    (by decide +kernel) part_001100110010 part_001100110011

private theorem part_00110011011 :
    fastVisit 18 ⟨⟨635416666, 671875000, 671875000⟩, ⟨645833333, 687500000, 687500000⟩⟩ =
      some ⟨29, 6, 0, 4, 0, 0, 0, 0, 11, 0⟩ :=
  combine 17 ⟨⟨635416666, 671875000, 671875000⟩, ⟨645833333, 687500000, 687500000⟩⟩
    (by decide +kernel) part_001100110110 part_001100110111

private theorem part_00110011100 :
    fastVisit 18 ⟨⟨645833333, 656250000, 656250000⟩, ⟨666666667, 671875000, 671875000⟩⟩ =
      some ⟨909, 18, 0, 27, 12, 0, 0, 0, 416, 0⟩ :=
  combine 17 ⟨⟨645833333, 656250000, 656250000⟩, ⟨666666667, 671875000, 671875000⟩⟩
    (by decide +kernel) part_001100111000 part_001100111001

private theorem part_00110011101 :
    fastVisit 18 ⟨⟨645833333, 656250000, 671875000⟩, ⟨666666667, 671875000, 687500000⟩⟩ =
      some ⟨81, 8, 0, 7, 0, 0, 0, 0, 34, 0⟩ :=
  combine 17 ⟨⟨645833333, 656250000, 671875000⟩, ⟨666666667, 671875000, 687500000⟩⟩
    (by decide +kernel) part_001100111010 part_001100111011

private theorem part_00110011110 :
    fastVisit 18 ⟨⟨645833333, 671875000, 671875000⟩, ⟨656250000, 687500000, 687500000⟩⟩ =
      some ⟨31, 7, 0, 6, 0, 0, 0, 0, 10, 0⟩ :=
  combine 17 ⟨⟨645833333, 671875000, 671875000⟩, ⟨656250000, 687500000, 687500000⟩⟩
    (by decide +kernel) part_001100111100 part_001100111101

private theorem part_00111000100 :
    fastVisit 18 ⟨⟨604166666, 687500000, 687500000⟩, ⟨625000000, 703125000, 703125000⟩⟩ =
      some ⟨31, 5, 0, 2, 0, 0, 0, 0, 14, 0⟩ :=
  combine 17 ⟨⟨604166666, 687500000, 687500000⟩, ⟨625000000, 703125000, 703125000⟩⟩
    (by decide +kernel) part_001110001000 part_001110001001

private theorem part_0001010010 :
    fastVisit 19 ⟨⟨500000000, 593750000, 625000000⟩, ⟨531250000, 625000000, 656250000⟩⟩ =
      some ⟨61, 7, 0, 0, 0, 0, 0, 0, 31, 0⟩ :=
  combine 18 ⟨⟨500000000, 593750000, 625000000⟩, ⟨531250000, 625000000, 656250000⟩⟩
    (by decide +kernel) part_00010100100 part_00010100101

private theorem part_0001010110 :
    fastVisit 19 ⟨⟨531250000, 593750000, 625000000⟩, ⟨562500000, 625000000, 656250000⟩⟩ =
      some ⟨31, 5, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 18 ⟨⟨531250000, 593750000, 625000000⟩, ⟨562500000, 625000000, 656250000⟩⟩
    (by decide +kernel) part_00010101100 part_00010101101

private theorem part_0001011110 :
    fastVisit 19 ⟨⟨531250000, 593750000, 687500000⟩, ⟨562500000, 625000000, 718750000⟩⟩ =
      some ⟨29, 4, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 18 ⟨⟨531250000, 593750000, 687500000⟩, ⟨562500000, 625000000, 718750000⟩⟩
    (by decide +kernel) part_00010111100 part_00010111101

private theorem part_0010000000 :
    fastVisit 19 ⟨⟨500000000, 625000000, 625000000⟩, ⟨520833333, 656250000, 656250000⟩⟩ =
      some ⟨41, 7, 0, 0, 0, 0, 2, 0, 19, 0⟩ :=
  combine 18 ⟨⟨500000000, 625000000, 625000000⟩, ⟨520833333, 656250000, 656250000⟩⟩
    (by decide +kernel) part_00100000000 part_00100000001

private theorem part_0010000001 :
    fastVisit 19 ⟨⟨520833333, 625000000, 625000000⟩, ⟨541666666, 656250000, 656250000⟩⟩ =
      some ⟨87, 7, 0, 0, 0, 0, 5, 0, 39, 0⟩ :=
  combine 18 ⟨⟨520833333, 625000000, 625000000⟩, ⟨541666666, 656250000, 656250000⟩⟩
    (by decide +kernel) part_00100000010 part_00100000011

private theorem part_0010000011 :
    fastVisit 19 ⟨⟨520833333, 625000000, 656250000⟩, ⟨541666666, 656250000, 687500000⟩⟩ =
      some ⟨43, 6, 0, 0, 0, 0, 9, 0, 13, 0⟩ :=
  combine 18 ⟨⟨520833333, 625000000, 656250000⟩, ⟨541666666, 656250000, 687500000⟩⟩
    (by decide +kernel) part_00100000110 part_00100000111

private theorem part_0010001000 :
    fastVisit 19 ⟨⟨541666666, 625000000, 625000000⟩, ⟨562499999, 656250000, 656250000⟩⟩ =
      some ⟨33, 5, 0, 0, 0, 0, 0, 0, 17, 0⟩ :=
  combine 18 ⟨⟨541666666, 625000000, 625000000⟩, ⟨562499999, 656250000, 656250000⟩⟩
    (by decide +kernel) part_00100010000 part_00100010001

private theorem part_0010001001 :
    fastVisit 19 ⟨⟨562499999, 625000000, 625000000⟩, ⟨583333333, 656250000, 656250000⟩⟩ =
      some ⟨41, 6, 0, 0, 0, 0, 0, 0, 21, 0⟩ :=
  combine 18 ⟨⟨562499999, 625000000, 625000000⟩, ⟨583333333, 656250000, 656250000⟩⟩
    (by decide +kernel) part_00100010010 part_00100010011

private theorem part_0010001010 :
    fastVisit 19 ⟨⟨541666666, 625000000, 656250000⟩, ⟨562499999, 656250000, 687500000⟩⟩ =
      some ⟨43, 6, 0, 0, 0, 0, 0, 0, 22, 0⟩ :=
  combine 18 ⟨⟨541666666, 625000000, 656250000⟩, ⟨562499999, 656250000, 687500000⟩⟩
    (by decide +kernel) part_00100010100 part_00100010101

private theorem part_0010001100 :
    fastVisit 19 ⟨⟨541666666, 656250000, 656250000⟩, ⟨562499999, 671875000, 687500000⟩⟩ =
      some ⟨49, 6, 0, 0, 0, 0, 12, 0, 13, 0⟩ :=
  combine 18 ⟨⟨541666666, 656250000, 656250000⟩, ⟨562499999, 671875000, 687500000⟩⟩
    (by decide +kernel) part_00100011000 part_00100011001

private theorem part_0010011101 :
    fastVisit 19 ⟨⟨562499999, 656250000, 687500000⟩, ⟨583333333, 687500000, 718750000⟩⟩ =
      some ⟨47, 7, 0, 0, 0, 0, 9, 0, 15, 0⟩ :=
  combine 18 ⟨⟨562499999, 656250000, 687500000⟩, ⟨583333333, 687500000, 718750000⟩⟩
    (by decide +kernel) part_00100111010 part_00100111011

private theorem part_0011000000 :
    fastVisit 19 ⟨⟨583333333, 625000000, 625000000⟩, ⟨604166666, 656250000, 656250000⟩⟩ =
      some ⟨47, 6, 0, 0, 0, 0, 0, 0, 24, 0⟩ :=
  combine 18 ⟨⟨583333333, 625000000, 625000000⟩, ⟨604166666, 656250000, 656250000⟩⟩
    (by decide +kernel) part_00110000000 part_00110000001

private theorem part_0011000001 :
    fastVisit 19 ⟨⟨604166666, 625000000, 625000000⟩, ⟨625000000, 656250000, 656250000⟩⟩ =
      some ⟨71, 7, 0, 0, 0, 0, 0, 0, 36, 0⟩ :=
  combine 18 ⟨⟨604166666, 625000000, 625000000⟩, ⟨625000000, 656250000, 656250000⟩⟩
    (by decide +kernel) part_00110000010 part_00110000011

private theorem part_0011000011 :
    fastVisit 19 ⟨⟨604166666, 625000000, 656250000⟩, ⟨625000000, 656250000, 687500000⟩⟩ =
      some ⟨33, 6, 0, 0, 0, 0, 0, 0, 17, 0⟩ :=
  combine 18 ⟨⟨604166666, 625000000, 656250000⟩, ⟨625000000, 656250000, 687500000⟩⟩
    (by decide +kernel) part_00110000110 part_00110000111

private theorem part_0011000100 :
    fastVisit 19 ⟨⟨583333333, 656250000, 656250000⟩, ⟨604166666, 671875000, 687500000⟩⟩ =
      some ⟨31, 5, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 18 ⟨⟨583333333, 656250000, 656250000⟩, ⟨604166666, 671875000, 687500000⟩⟩
    (by decide +kernel) part_00110001000 part_00110001001

private theorem part_0011000110 :
    fastVisit 19 ⟨⟨604166666, 656250000, 656250000⟩, ⟨625000000, 671875000, 687500000⟩⟩ =
      some ⟨43, 6, 0, 0, 0, 0, 0, 0, 22, 0⟩ :=
  combine 18 ⟨⟨604166666, 656250000, 656250000⟩, ⟨625000000, 671875000, 687500000⟩⟩
    (by decide +kernel) part_00110001100 part_00110001101

private theorem part_0011000111 :
    fastVisit 19 ⟨⟨604166666, 671875000, 656250000⟩, ⟨625000000, 687500000, 687500000⟩⟩ =
      some ⟨31, 5, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 18 ⟨⟨604166666, 671875000, 656250000⟩, ⟨625000000, 687500000, 687500000⟩⟩
    (by decide +kernel) part_00110001110 part_00110001111

private theorem part_0011001000 :
    fastVisit 19 ⟨⟨625000000, 625000000, 625000000⟩, ⟨640625000, 656250000, 656250000⟩⟩ =
      some ⟨89, 7, 0, 0, 0, 0, 0, 0, 45, 0⟩ :=
  combine 18 ⟨⟨625000000, 625000000, 625000000⟩, ⟨640625000, 656250000, 656250000⟩⟩
    (by decide +kernel) part_00110010000 part_00110010001

private theorem part_0011001001 :
    fastVisit 19 ⟨⟨640625000, 625000000, 625000000⟩, ⟨656250000, 656250000, 656250000⟩⟩ =
      some ⟨79, 7, 0, 0, 0, 0, 0, 0, 40, 0⟩ :=
  combine 18 ⟨⟨640625000, 625000000, 625000000⟩, ⟨656250000, 656250000, 656250000⟩⟩
    (by decide +kernel) part_00110010010 part_00110010011

private theorem part_0011001010 :
    fastVisit 19 ⟨⟨625000000, 625000000, 656250000⟩, ⟨640625000, 656250000, 687500000⟩⟩ =
      some ⟨37, 6, 0, 0, 0, 0, 0, 0, 19, 0⟩ :=
  combine 18 ⟨⟨625000000, 625000000, 656250000⟩, ⟨640625000, 656250000, 687500000⟩⟩
    (by decide +kernel) part_00110010100 part_00110010101

private theorem part_0011001011 :
    fastVisit 19 ⟨⟨640625000, 625000000, 656250000⟩, ⟨656250000, 656250000, 687500000⟩⟩ =
      some ⟨51, 7, 0, 0, 0, 0, 0, 0, 26, 0⟩ :=
  combine 18 ⟨⟨640625000, 625000000, 656250000⟩, ⟨656250000, 656250000, 687500000⟩⟩
    (by decide +kernel) part_00110010110 part_00110010111

private theorem part_0011001100 :
    fastVisit 19 ⟨⟨625000000, 656250000, 656250000⟩, ⟨645833333, 671875000, 687500000⟩⟩ =
      some ⟨85, 8, 0, 0, 0, 0, 0, 0, 43, 0⟩ :=
  combine 18 ⟨⟨625000000, 656250000, 656250000⟩, ⟨645833333, 671875000, 687500000⟩⟩
    (by decide +kernel) part_00110011000 part_00110011001

private theorem part_0011001101 :
    fastVisit 19 ⟨⟨625000000, 671875000, 656250000⟩, ⟨645833333, 687500000, 687500000⟩⟩ =
      some ⟨49, 7, 0, 4, 0, 0, 0, 0, 21, 0⟩ :=
  combine 18 ⟨⟨625000000, 671875000, 656250000⟩, ⟨645833333, 687500000, 687500000⟩⟩
    (by decide +kernel) part_00110011010 part_00110011011

private theorem part_0011001110 :
    fastVisit 19 ⟨⟨645833333, 656250000, 656250000⟩, ⟨666666667, 671875000, 687500000⟩⟩ =
      some ⟨991, 19, 0, 34, 12, 0, 0, 0, 450, 0⟩ :=
  combine 18 ⟨⟨645833333, 656250000, 656250000⟩, ⟨666666667, 671875000, 687500000⟩⟩
    (by decide +kernel) part_00110011100 part_00110011101

private theorem part_0011001111 :
    fastVisit 19 ⟨⟨645833333, 671875000, 656250000⟩, ⟨666666667, 687500000, 687500000⟩⟩ =
      some ⟨51, 10, 0, 15, 0, 0, 0, 0, 11, 0⟩ :=
  combine 18 ⟨⟨645833333, 671875000, 656250000⟩, ⟨666666667, 687500000, 687500000⟩⟩
    (by decide +kernel) part_00110011110 part_00110011111

private theorem part_0011010101 :
    fastVisit 19 ⟨⟨604166666, 656250000, 687500000⟩, ⟨625000000, 687500000, 718750000⟩⟩ =
      some ⟨39, 6, 0, 0, 0, 0, 0, 0, 20, 0⟩ :=
  combine 18 ⟨⟨604166666, 656250000, 687500000⟩, ⟨625000000, 687500000, 718750000⟩⟩
    (by decide +kernel) part_00110101010 part_00110101011

private theorem part_0011011100 :
    fastVisit 19 ⟨⟨625000000, 656250000, 687500000⟩, ⟨645833333, 687500000, 718750000⟩⟩ =
      some ⟨37, 6, 0, 3, 0, 0, 0, 0, 16, 0⟩ :=
  combine 18 ⟨⟨625000000, 656250000, 687500000⟩, ⟨645833333, 687500000, 718750000⟩⟩
    (by decide +kernel) part_00110111000 part_00110111001

private theorem part_0011100000 :
    fastVisit 19 ⟨⟨583333333, 687500000, 687500000⟩, ⟨604166666, 703125000, 718750000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 6, 0, 9, 0⟩ :=
  combine 18 ⟨⟨583333333, 687500000, 687500000⟩, ⟨604166666, 703125000, 718750000⟩⟩
    (by decide +kernel) part_00111000000 part_00111000001

private theorem part_0011100010 :
    fastVisit 19 ⟨⟨604166666, 687500000, 687500000⟩, ⟨625000000, 703125000, 718750000⟩⟩ =
      some ⟨39, 6, 0, 3, 0, 0, 0, 0, 17, 0⟩ :=
  combine 18 ⟨⟨604166666, 687500000, 687500000⟩, ⟨625000000, 703125000, 718750000⟩⟩
    (by decide +kernel) part_00111000100 part_00111000101

private theorem part_0101001000 :
    fastVisit 19 ⟨⟨500000000, 500000000, 937500000⟩, ⟨537500000, 537500000, 968750000⟩⟩ =
      some ⟨31, 6, 0, 0, 0, 1, 12, 0, 0, 3⟩ :=
  combine 18 ⟨⟨500000000, 500000000, 937500000⟩, ⟨537500000, 537500000, 968750000⟩⟩
    (by decide +kernel) part_01010010000 part_01010010001

private theorem part_0101001001 :
    fastVisit 19 ⟨⟨500000000, 500000000, 968750000⟩, ⟨537500000, 537500000, 1000000000⟩⟩ =
      some ⟨33, 6, 0, 0, 0, 1, 16, 0, 0, 0⟩ :=
  combine 18 ⟨⟨500000000, 500000000, 968750000⟩, ⟨537500000, 537500000, 1000000000⟩⟩
    (by decide +kernel) part_01010010010 part_01010010011

private theorem part_1000000000 :
    fastVisit 19 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨537500000, 537500000, 1031250000⟩⟩ =
      some ⟨33, 6, 0, 0, 0, 1, 16, 0, 0, 0⟩ :=
  combine 18 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨537500000, 537500000, 1031250000⟩⟩
    (by decide +kernel) part_10000000000 part_10000000001

private theorem part_000101001 :
    fastVisit 20 ⟨⟨500000000, 593750000, 625000000⟩, ⟨531250000, 625000000, 687500000⟩⟩ =
      some ⟨87, 8, 0, 0, 0, 0, 0, 0, 44, 0⟩ :=
  combine 19 ⟨⟨500000000, 593750000, 625000000⟩, ⟨531250000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_0001010010 part_0001010011

private theorem part_000101010 :
    fastVisit 20 ⟨⟨531250000, 562500000, 625000000⟩, ⟨562500000, 593750000, 687500000⟩⟩ =
      some ⟨39, 6, 0, 0, 0, 0, 0, 0, 20, 0⟩ :=
  combine 19 ⟨⟨531250000, 562500000, 625000000⟩, ⟨562500000, 593750000, 687500000⟩⟩
    (by decide +kernel) part_0001010100 part_0001010101

private theorem part_000101011 :
    fastVisit 20 ⟨⟨531250000, 593750000, 625000000⟩, ⟨562500000, 625000000, 687500000⟩⟩ =
      some ⟨49, 6, 0, 0, 0, 0, 0, 0, 25, 0⟩ :=
  combine 19 ⟨⟨531250000, 593750000, 625000000⟩, ⟨562500000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_0001010110 part_0001010111

private theorem part_000101111 :
    fastVisit 20 ⟨⟨531250000, 593750000, 687500000⟩, ⟨562500000, 625000000, 750000000⟩⟩ =
      some ⟨45, 5, 0, 0, 0, 0, 0, 0, 23, 0⟩ :=
  combine 19 ⟨⟨531250000, 593750000, 687500000⟩, ⟨562500000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_0001011110 part_0001011111

private theorem part_000110010 :
    fastVisit 20 ⟨⟨562500000, 593750000, 625000000⟩, ⟨593750000, 625000000, 656250000⟩⟩ =
      some ⟨39, 5, 0, 0, 0, 0, 0, 0, 20, 0⟩ :=
  combine 19 ⟨⟨562500000, 593750000, 625000000⟩, ⟨593750000, 625000000, 656250000⟩⟩
    (by decide +kernel) part_0001100100 part_0001100101

private theorem part_001000000 :
    fastVisit 20 ⟨⟨500000000, 625000000, 625000000⟩, ⟨541666666, 656250000, 656250000⟩⟩ =
      some ⟨129, 8, 0, 0, 0, 0, 7, 0, 58, 0⟩ :=
  combine 19 ⟨⟨500000000, 625000000, 625000000⟩, ⟨541666666, 656250000, 656250000⟩⟩
    (by decide +kernel) part_0010000000 part_0010000001

private theorem part_001000001 :
    fastVisit 20 ⟨⟨500000000, 625000000, 656250000⟩, ⟨541666666, 656250000, 687500000⟩⟩ =
      some ⟨55, 7, 0, 0, 0, 0, 13, 0, 15, 0⟩ :=
  combine 19 ⟨⟨500000000, 625000000, 656250000⟩, ⟨541666666, 656250000, 687500000⟩⟩
    (by decide +kernel) part_0010000010 part_0010000011

private theorem part_001000100 :
    fastVisit 20 ⟨⟨541666666, 625000000, 625000000⟩, ⟨583333333, 656250000, 656250000⟩⟩ =
      some ⟨75, 7, 0, 0, 0, 0, 0, 0, 38, 0⟩ :=
  combine 19 ⟨⟨541666666, 625000000, 625000000⟩, ⟨583333333, 656250000, 656250000⟩⟩
    (by decide +kernel) part_0010001000 part_0010001001

private theorem part_001000101 :
    fastVisit 20 ⟨⟨541666666, 625000000, 656250000⟩, ⟨583333333, 656250000, 687500000⟩⟩ =
      some ⟨63, 7, 0, 0, 0, 0, 0, 0, 32, 0⟩ :=
  combine 19 ⟨⟨541666666, 625000000, 656250000⟩, ⟨583333333, 656250000, 687500000⟩⟩
    (by decide +kernel) part_0010001010 part_0010001011

private theorem part_001000110 :
    fastVisit 20 ⟨⟨541666666, 656250000, 656250000⟩, ⟨562499999, 687500000, 687500000⟩⟩ =
      some ⟨59, 7, 0, 0, 0, 0, 17, 0, 13, 0⟩ :=
  combine 19 ⟨⟨541666666, 656250000, 656250000⟩, ⟨562499999, 687500000, 687500000⟩⟩
    (by decide +kernel) part_0010001100 part_0010001101

private theorem part_001000111 :
    fastVisit 20 ⟨⟨562499999, 656250000, 656250000⟩, ⟨583333333, 687500000, 687500000⟩⟩ =
      some ⟨41, 6, 0, 0, 0, 0, 4, 0, 17, 0⟩ :=
  combine 19 ⟨⟨562499999, 656250000, 656250000⟩, ⟨583333333, 687500000, 687500000⟩⟩
    (by decide +kernel) part_0010001110 part_0010001111

private theorem part_001001100 :
    fastVisit 20 ⟨⟨541666666, 625000000, 687500000⟩, ⟨583333333, 656250000, 718750000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 19 ⟨⟨541666666, 625000000, 687500000⟩, ⟨583333333, 656250000, 718750000⟩⟩
    (by decide +kernel) part_0010011000 part_0010011001

private theorem part_001001110 :
    fastVisit 20 ⟨⟨541666666, 656250000, 687500000⟩, ⟨583333333, 687500000, 718750000⟩⟩ =
      some ⟨63, 8, 0, 0, 0, 0, 16, 0, 16, 0⟩ :=
  combine 19 ⟨⟨541666666, 656250000, 687500000⟩, ⟨583333333, 687500000, 718750000⟩⟩
    (by decide +kernel) part_0010011100 part_0010011101

private theorem part_001100000 :
    fastVisit 20 ⟨⟨583333333, 625000000, 625000000⟩, ⟨625000000, 656250000, 656250000⟩⟩ =
      some ⟨119, 8, 0, 0, 0, 0, 0, 0, 60, 0⟩ :=
  combine 19 ⟨⟨583333333, 625000000, 625000000⟩, ⟨625000000, 656250000, 656250000⟩⟩
    (by decide +kernel) part_0011000000 part_0011000001

private theorem part_001100001 :
    fastVisit 20 ⟨⟨583333333, 625000000, 656250000⟩, ⟨625000000, 656250000, 687500000⟩⟩ =
      some ⟨59, 7, 0, 0, 0, 0, 0, 0, 30, 0⟩ :=
  combine 19 ⟨⟨583333333, 625000000, 656250000⟩, ⟨625000000, 656250000, 687500000⟩⟩
    (by decide +kernel) part_0011000010 part_0011000011

private theorem part_001100010 :
    fastVisit 20 ⟨⟨583333333, 656250000, 656250000⟩, ⟨604166666, 687500000, 687500000⟩⟩ =
      some ⟨49, 6, 0, 0, 0, 0, 0, 0, 25, 0⟩ :=
  combine 19 ⟨⟨583333333, 656250000, 656250000⟩, ⟨604166666, 687500000, 687500000⟩⟩
    (by decide +kernel) part_0011000100 part_0011000101

private theorem part_001100011 :
    fastVisit 20 ⟨⟨604166666, 656250000, 656250000⟩, ⟨625000000, 687500000, 687500000⟩⟩ =
      some ⟨75, 7, 0, 0, 0, 0, 0, 0, 38, 0⟩ :=
  combine 19 ⟨⟨604166666, 656250000, 656250000⟩, ⟨625000000, 687500000, 687500000⟩⟩
    (by decide +kernel) part_0011000110 part_0011000111

private theorem part_001100100 :
    fastVisit 20 ⟨⟨625000000, 625000000, 625000000⟩, ⟨656250000, 656250000, 656250000⟩⟩ =
      some ⟨169, 8, 0, 0, 0, 0, 0, 0, 85, 0⟩ :=
  combine 19 ⟨⟨625000000, 625000000, 625000000⟩, ⟨656250000, 656250000, 656250000⟩⟩
    (by decide +kernel) part_0011001000 part_0011001001

private theorem part_001100101 :
    fastVisit 20 ⟨⟨625000000, 625000000, 656250000⟩, ⟨656250000, 656250000, 687500000⟩⟩ =
      some ⟨89, 8, 0, 0, 0, 0, 0, 0, 45, 0⟩ :=
  combine 19 ⟨⟨625000000, 625000000, 656250000⟩, ⟨656250000, 656250000, 687500000⟩⟩
    (by decide +kernel) part_0011001010 part_0011001011

private theorem part_001100110 :
    fastVisit 20 ⟨⟨625000000, 656250000, 656250000⟩, ⟨645833333, 687500000, 687500000⟩⟩ =
      some ⟨135, 9, 0, 4, 0, 0, 0, 0, 64, 0⟩ :=
  combine 19 ⟨⟨625000000, 656250000, 656250000⟩, ⟨645833333, 687500000, 687500000⟩⟩
    (by decide +kernel) part_0011001100 part_0011001101

private theorem part_001100111 :
    fastVisit 20 ⟨⟨645833333, 656250000, 656250000⟩, ⟨666666667, 687500000, 687500000⟩⟩ =
      some ⟨1043, 20, 0, 49, 12, 0, 0, 0, 461, 0⟩ :=
  combine 19 ⟨⟨645833333, 656250000, 656250000⟩, ⟨666666667, 687500000, 687500000⟩⟩
    (by decide +kernel) part_0011001110 part_0011001111

private theorem part_001101010 :
    fastVisit 20 ⟨⟨583333333, 656250000, 687500000⟩, ⟨625000000, 687500000, 718750000⟩⟩ =
      some ⟨67, 7, 0, 0, 0, 0, 0, 0, 34, 0⟩ :=
  combine 19 ⟨⟨583333333, 656250000, 687500000⟩, ⟨625000000, 687500000, 718750000⟩⟩
    (by decide +kernel) part_0011010100 part_0011010101

private theorem part_001101110 :
    fastVisit 20 ⟨⟨625000000, 656250000, 687500000⟩, ⟨666666667, 687500000, 718750000⟩⟩ =
      some ⟨55, 7, 0, 9, 0, 0, 0, 0, 19, 0⟩ :=
  combine 19 ⟨⟨625000000, 656250000, 687500000⟩, ⟨666666667, 687500000, 718750000⟩⟩
    (by decide +kernel) part_0011011100 part_0011011101

private theorem part_001110000 :
    fastVisit 20 ⟨⟨583333333, 687500000, 687500000⟩, ⟨604166666, 718750000, 718750000⟩⟩ =
      some ⟨37, 6, 0, 1, 0, 0, 7, 0, 11, 0⟩ :=
  combine 19 ⟨⟨583333333, 687500000, 687500000⟩, ⟨604166666, 718750000, 718750000⟩⟩
    (by decide +kernel) part_0011100000 part_0011100001

private theorem part_001110001 :
    fastVisit 20 ⟨⟨604166666, 687500000, 687500000⟩, ⟨625000000, 718750000, 718750000⟩⟩ =
      some ⟨41, 7, 0, 4, 0, 0, 0, 0, 17, 0⟩ :=
  combine 19 ⟨⟨604166666, 687500000, 687500000⟩, ⟨625000000, 718750000, 718750000⟩⟩
    (by decide +kernel) part_0011100010 part_0011100011

private theorem part_010100000 :
    fastVisit 20 ⟨⟨500000000, 500000000, 875000000⟩, ⟨537500000, 537500000, 937500000⟩⟩ =
      some ⟨35, 6, 0, 0, 0, 0, 3, 0, 0, 15⟩ :=
  combine 19 ⟨⟨500000000, 500000000, 875000000⟩, ⟨537500000, 537500000, 937500000⟩⟩
    (by decide +kernel) part_0101000000 part_0101000001

private theorem part_010100100 :
    fastVisit 20 ⟨⟨500000000, 500000000, 937500000⟩, ⟨537500000, 537500000, 1000000000⟩⟩ =
      some ⟨65, 7, 0, 0, 0, 2, 28, 0, 0, 3⟩ :=
  combine 19 ⟨⟨500000000, 500000000, 937500000⟩, ⟨537500000, 537500000, 1000000000⟩⟩
    (by decide +kernel) part_0101001000 part_0101001001

private theorem part_011010000 :
    fastVisit 20 ⟨⟨583333333, 650000000, 750000000⟩, ⟨625000000, 687500000, 812500000⟩⟩ =
      some ⟨31, 5, 0, 5, 0, 0, 2, 0, 9, 0⟩ :=
  combine 19 ⟨⟨583333333, 650000000, 750000000⟩, ⟨625000000, 687500000, 812500000⟩⟩
    (by decide +kernel) part_0110100000 part_0110100001

private theorem part_100000000 :
    fastVisit 20 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨537500000, 537500000, 1062500000⟩⟩ =
      some ⟨51, 7, 0, 0, 0, 2, 24, 0, 0, 0⟩ :=
  combine 19 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨537500000, 537500000, 1062500000⟩⟩
    (by decide +kernel) part_1000000000 part_1000000001

private theorem part_00000101 :
    fastVisit 21 ⟨⟨500000000, 593750000, 562500000⟩, ⟨531250000, 625000000, 625000000⟩⟩ =
      some ⟨31, 6, 0, 0, 0, 0, 0, 0, 16, 0⟩ :=
  combine 20 ⟨⟨500000000, 593750000, 562500000⟩, ⟨531250000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_000001010 part_000001011

private theorem part_00000111 :
    fastVisit 21 ⟨⟨531250000, 593750000, 562500000⟩, ⟨562500000, 625000000, 625000000⟩⟩ =
      some ⟨41, 5, 0, 0, 0, 0, 0, 0, 21, 0⟩ :=
  combine 20 ⟨⟨531250000, 593750000, 562500000⟩, ⟨562500000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_000001110 part_000001111

private theorem part_00010100 :
    fastVisit 21 ⟨⟨500000000, 562500000, 625000000⟩, ⟨531250000, 625000000, 687500000⟩⟩ =
      some ⟨115, 9, 0, 0, 0, 0, 0, 0, 58, 0⟩ :=
  combine 20 ⟨⟨500000000, 562500000, 625000000⟩, ⟨531250000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_000101000 part_000101001

private theorem part_00010101 :
    fastVisit 21 ⟨⟨531250000, 562500000, 625000000⟩, ⟨562500000, 625000000, 687500000⟩⟩ =
      some ⟨89, 7, 0, 0, 0, 0, 0, 0, 45, 0⟩ :=
  combine 20 ⟨⟨531250000, 562500000, 625000000⟩, ⟨562500000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_000101010 part_000101011

private theorem part_00010110 :
    fastVisit 21 ⟨⟨500000000, 562500000, 687500000⟩, ⟨531250000, 625000000, 750000000⟩⟩ =
      some ⟨43, 6, 0, 0, 0, 0, 3, 0, 19, 0⟩ :=
  combine 20 ⟨⟨500000000, 562500000, 687500000⟩, ⟨531250000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_000101100 part_000101101

private theorem part_00010111 :
    fastVisit 21 ⟨⟨531250000, 562500000, 687500000⟩, ⟨562500000, 625000000, 750000000⟩⟩ =
      some ⟨73, 6, 0, 0, 0, 0, 0, 0, 37, 0⟩ :=
  combine 20 ⟨⟨531250000, 562500000, 687500000⟩, ⟨562500000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_000101110 part_000101111

private theorem part_00011000 :
    fastVisit 21 ⟨⟨562500000, 562500000, 625000000⟩, ⟨593750000, 593750000, 687500000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 20 ⟨⟨562500000, 562500000, 625000000⟩, ⟨593750000, 593750000, 687500000⟩⟩
    (by decide +kernel) part_000110000 part_000110001

private theorem part_00011001 :
    fastVisit 21 ⟨⟨562500000, 593750000, 625000000⟩, ⟨593750000, 625000000, 687500000⟩⟩ =
      some ⟨55, 6, 0, 0, 0, 0, 0, 0, 28, 0⟩ :=
  combine 20 ⟨⟨562500000, 593750000, 625000000⟩, ⟨593750000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_000110010 part_000110011

private theorem part_00011010 :
    fastVisit 21 ⟨⟨593750000, 593750000, 625000000⟩, ⟨625000000, 625000000, 656250000⟩⟩ =
      some ⟨39, 5, 0, 0, 0, 0, 0, 0, 20, 0⟩ :=
  combine 20 ⟨⟨593750000, 593750000, 625000000⟩, ⟨625000000, 625000000, 656250000⟩⟩
    (by decide +kernel) part_000110100 part_000110101

private theorem part_00011101 :
    fastVisit 21 ⟨⟨562500000, 593750000, 687500000⟩, ⟨593750000, 625000000, 750000000⟩⟩ =
      some ⟨33, 5, 0, 0, 0, 0, 0, 0, 17, 0⟩ :=
  combine 20 ⟨⟨562500000, 593750000, 687500000⟩, ⟨593750000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_000111010 part_000111011

private theorem part_00100000 :
    fastVisit 21 ⟨⟨500000000, 625000000, 625000000⟩, ⟨541666666, 656250000, 687500000⟩⟩ =
      some ⟨185, 9, 0, 0, 0, 0, 20, 0, 73, 0⟩ :=
  combine 20 ⟨⟨500000000, 625000000, 625000000⟩, ⟨541666666, 656250000, 687500000⟩⟩
    (by decide +kernel) part_001000000 part_001000001

private theorem part_00100010 :
    fastVisit 21 ⟨⟨541666666, 625000000, 625000000⟩, ⟨583333333, 656250000, 687500000⟩⟩ =
      some ⟨139, 8, 0, 0, 0, 0, 0, 0, 70, 0⟩ :=
  combine 20 ⟨⟨541666666, 625000000, 625000000⟩, ⟨583333333, 656250000, 687500000⟩⟩
    (by decide +kernel) part_001000100 part_001000101

private theorem part_00100011 :
    fastVisit 21 ⟨⟨541666666, 656250000, 625000000⟩, ⟨583333333, 687500000, 687500000⟩⟩ =
      some ⟨101, 8, 0, 0, 0, 0, 21, 0, 30, 0⟩ :=
  combine 20 ⟨⟨541666666, 656250000, 625000000⟩, ⟨583333333, 687500000, 687500000⟩⟩
    (by decide +kernel) part_001000110 part_001000111

private theorem part_00100110 :
    fastVisit 21 ⟨⟨541666666, 625000000, 687500000⟩, ⟨583333333, 656250000, 750000000⟩⟩ =
      some ⟨57, 6, 0, 0, 0, 0, 6, 0, 23, 0⟩ :=
  combine 20 ⟨⟨541666666, 625000000, 687500000⟩, ⟨583333333, 656250000, 750000000⟩⟩
    (by decide +kernel) part_001001100 part_001001101

private theorem part_00100111 :
    fastVisit 21 ⟨⟨541666666, 656250000, 687500000⟩, ⟨583333333, 687500000, 750000000⟩⟩ =
      some ⟨79, 9, 0, 0, 0, 0, 22, 0, 18, 0⟩ :=
  combine 20 ⟨⟨541666666, 656250000, 687500000⟩, ⟨583333333, 687500000, 750000000⟩⟩
    (by decide +kernel) part_001001110 part_001001111

private theorem part_00110000 :
    fastVisit 21 ⟨⟨583333333, 625000000, 625000000⟩, ⟨625000000, 656250000, 687500000⟩⟩ =
      some ⟨179, 9, 0, 0, 0, 0, 0, 0, 90, 0⟩ :=
  combine 20 ⟨⟨583333333, 625000000, 625000000⟩, ⟨625000000, 656250000, 687500000⟩⟩
    (by decide +kernel) part_001100000 part_001100001

private theorem part_00110001 :
    fastVisit 21 ⟨⟨583333333, 656250000, 625000000⟩, ⟨625000000, 687500000, 687500000⟩⟩ =
      some ⟨125, 8, 0, 0, 0, 0, 0, 0, 63, 0⟩ :=
  combine 20 ⟨⟨583333333, 656250000, 625000000⟩, ⟨625000000, 687500000, 687500000⟩⟩
    (by decide +kernel) part_001100010 part_001100011

private theorem part_00110010 :
    fastVisit 21 ⟨⟨625000000, 625000000, 625000000⟩, ⟨666666667, 656250000, 687500000⟩⟩ =
      some ⟨259, 9, 0, 0, 0, 0, 0, 0, 130, 0⟩ :=
  combine 20 ⟨⟨625000000, 625000000, 625000000⟩, ⟨666666667, 656250000, 687500000⟩⟩
    (by decide +kernel) part_001100100 part_001100101

private theorem part_00110011 :
    fastVisit 21 ⟨⟨625000000, 656250000, 625000000⟩, ⟨666666667, 687500000, 687500000⟩⟩ =
      some ⟨1179, 21, 0, 53, 12, 0, 0, 0, 525, 0⟩ :=
  combine 20 ⟨⟨625000000, 656250000, 625000000⟩, ⟨666666667, 687500000, 687500000⟩⟩
    (by decide +kernel) part_001100110 part_001100111

private theorem part_00110100 :
    fastVisit 21 ⟨⟨583333333, 625000000, 687500000⟩, ⟨625000000, 656250000, 750000000⟩⟩ =
      some ⟨39, 5, 0, 0, 0, 0, 0, 0, 20, 0⟩ :=
  combine 20 ⟨⟨583333333, 625000000, 687500000⟩, ⟨625000000, 656250000, 750000000⟩⟩
    (by decide +kernel) part_001101000 part_001101001

private theorem part_00110101 :
    fastVisit 21 ⟨⟨583333333, 656250000, 687500000⟩, ⟨625000000, 687500000, 750000000⟩⟩ =
      some ⟨93, 8, 0, 0, 0, 0, 0, 0, 47, 0⟩ :=
  combine 20 ⟨⟨583333333, 656250000, 687500000⟩, ⟨625000000, 687500000, 750000000⟩⟩
    (by decide +kernel) part_001101010 part_001101011

private theorem part_00110110 :
    fastVisit 21 ⟨⟨625000000, 625000000, 687500000⟩, ⟨666666667, 656250000, 750000000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 0, 0, 15, 0⟩ :=
  combine 20 ⟨⟨625000000, 625000000, 687500000⟩, ⟨666666667, 656250000, 750000000⟩⟩
    (by decide +kernel) part_001101100 part_001101101

private theorem part_00110111 :
    fastVisit 21 ⟨⟨625000000, 656250000, 687500000⟩, ⟨666666667, 687500000, 750000000⟩⟩ =
      some ⟨65, 8, 0, 13, 0, 0, 0, 0, 20, 0⟩ :=
  combine 20 ⟨⟨625000000, 656250000, 687500000⟩, ⟨666666667, 687500000, 750000000⟩⟩
    (by decide +kernel) part_001101110 part_001101111

private theorem part_00111000 :
    fastVisit 21 ⟨⟨583333333, 687500000, 687500000⟩, ⟨625000000, 718750000, 718750000⟩⟩ =
      some ⟨79, 8, 0, 5, 0, 0, 7, 0, 28, 0⟩ :=
  combine 20 ⟨⟨583333333, 687500000, 687500000⟩, ⟨625000000, 718750000, 718750000⟩⟩
    (by decide +kernel) part_001110000 part_001110001

private theorem part_01000101 :
    fastVisit 21 ⟨⟨537500000, 575000000, 750000000⟩, ⟨575000000, 650000000, 812500000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 2, 0, 13, 0⟩ :=
  combine 20 ⟨⟨537500000, 575000000, 750000000⟩, ⟨575000000, 650000000, 812500000⟩⟩
    (by decide +kernel) part_010001010 part_010001011

private theorem part_01010000 :
    fastVisit 21 ⟨⟨500000000, 500000000, 875000000⟩, ⟨537500000, 575000000, 937500000⟩⟩ =
      some ⟨55, 7, 0, 0, 0, 0, 10, 0, 0, 18⟩ :=
  combine 20 ⟨⟨500000000, 500000000, 875000000⟩, ⟨537500000, 575000000, 937500000⟩⟩
    (by decide +kernel) part_010100000 part_010100001

private theorem part_01010010 :
    fastVisit 21 ⟨⟨500000000, 500000000, 937500000⟩, ⟨537500000, 575000000, 1000000000⟩⟩ =
      some ⟨79, 8, 0, 0, 0, 2, 35, 0, 0, 3⟩ :=
  combine 20 ⟨⟨500000000, 500000000, 937500000⟩, ⟨537500000, 575000000, 1000000000⟩⟩
    (by decide +kernel) part_010100100 part_010100101

private theorem part_01010011 :
    fastVisit 21 ⟨⟨537500000, 500000000, 937500000⟩, ⟨575000000, 575000000, 1000000000⟩⟩ =
      some ⟨33, 5, 0, 0, 0, 0, 16, 0, 0, 1⟩ :=
  combine 20 ⟨⟨537500000, 500000000, 937500000⟩, ⟨575000000, 575000000, 1000000000⟩⟩
    (by decide +kernel) part_010100110 part_010100111

private theorem part_01101000 :
    fastVisit 21 ⟨⟨583333333, 650000000, 750000000⟩, ⟨625000000, 725000000, 812500000⟩⟩ =
      some ⟨43, 6, 0, 10, 0, 0, 3, 0, 9, 0⟩ :=
  combine 20 ⟨⟨583333333, 650000000, 750000000⟩, ⟨625000000, 725000000, 812500000⟩⟩
    (by decide +kernel) part_011010000 part_011010001

private theorem part_10000000 :
    fastVisit 21 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨537500000, 575000000, 1062500000⟩⟩ =
      some ⟨59, 8, 0, 0, 0, 2, 28, 0, 0, 0⟩ :=
  combine 20 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨537500000, 575000000, 1062500000⟩⟩
    (by decide +kernel) part_100000000 part_100000001

private theorem part_10000001 :
    fastVisit 21 ⟨⟨537500000, 500000000, 1000000000⟩, ⟨575000000, 575000000, 1062500000⟩⟩ =
      some ⟨29, 5, 0, 0, 0, 0, 15, 0, 0, 0⟩ :=
  combine 20 ⟨⟨537500000, 500000000, 1000000000⟩, ⟨575000000, 575000000, 1062500000⟩⟩
    (by decide +kernel) part_100000010 part_100000011

private theorem part_0000010 :
    fastVisit 22 ⟨⟨500000000, 562500000, 562500000⟩, ⟨531250000, 625000000, 625000000⟩⟩ =
      some ⟨33, 7, 0, 0, 0, 0, 0, 0, 17, 0⟩ :=
  combine 21 ⟨⟨500000000, 562500000, 562500000⟩, ⟨531250000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_00000100 part_00000101

private theorem part_0000011 :
    fastVisit 22 ⟨⟨531250000, 562500000, 562500000⟩, ⟨562500000, 625000000, 625000000⟩⟩ =
      some ⟨55, 6, 0, 1, 0, 0, 0, 0, 27, 0⟩ :=
  combine 21 ⟨⟨531250000, 562500000, 562500000⟩, ⟨562500000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_00000110 part_00000111

private theorem part_0000100 :
    fastVisit 22 ⟨⟨562500000, 562500000, 562500000⟩, ⟨593750000, 593750000, 625000000⟩⟩ =
      some ⟨41, 6, 0, 0, 0, 0, 0, 0, 21, 0⟩ :=
  combine 21 ⟨⟨562500000, 562500000, 562500000⟩, ⟨593750000, 593750000, 625000000⟩⟩
    (by decide +kernel) part_00001000 part_00001001

private theorem part_0000101 :
    fastVisit 22 ⟨⟨562500000, 593750000, 562500000⟩, ⟨593750000, 625000000, 625000000⟩⟩ =
      some ⟨49, 6, 0, 0, 0, 0, 0, 0, 25, 0⟩ :=
  combine 21 ⟨⟨562500000, 593750000, 562500000⟩, ⟨593750000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_00001010 part_00001011

private theorem part_0000110 :
    fastVisit 22 ⟨⟨593750000, 593750000, 593750000⟩, ⟨609375000, 625000000, 625000000⟩⟩ =
      some ⟨35, 6, 0, 0, 0, 0, 0, 0, 18, 0⟩ :=
  combine 21 ⟨⟨593750000, 593750000, 593750000⟩, ⟨609375000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_00001100 part_00001101

private theorem part_0001010 :
    fastVisit 22 ⟨⟨500000000, 562500000, 625000000⟩, ⟨562500000, 625000000, 687500000⟩⟩ =
      some ⟨205, 10, 0, 0, 0, 0, 0, 0, 103, 0⟩ :=
  combine 21 ⟨⟨500000000, 562500000, 625000000⟩, ⟨562500000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_00010100 part_00010101

private theorem part_0001011 :
    fastVisit 22 ⟨⟨500000000, 562500000, 687500000⟩, ⟨562500000, 625000000, 750000000⟩⟩ =
      some ⟨117, 7, 0, 0, 0, 0, 3, 0, 56, 0⟩ :=
  combine 21 ⟨⟨500000000, 562500000, 687500000⟩, ⟨562500000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_00010110 part_00010111

private theorem part_0001100 :
    fastVisit 22 ⟨⟨562500000, 562500000, 625000000⟩, ⟨593750000, 625000000, 687500000⟩⟩ =
      some ⟨85, 7, 0, 0, 0, 0, 0, 0, 43, 0⟩ :=
  combine 21 ⟨⟨562500000, 562500000, 625000000⟩, ⟨593750000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_00011000 part_00011001

private theorem part_0001101 :
    fastVisit 22 ⟨⟨593750000, 562500000, 625000000⟩, ⟨625000000, 625000000, 687500000⟩⟩ =
      some ⟨57, 6, 0, 0, 0, 0, 0, 0, 29, 0⟩ :=
  combine 21 ⟨⟨593750000, 562500000, 625000000⟩, ⟨625000000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_00011010 part_00011011

private theorem part_0001110 :
    fastVisit 22 ⟨⟨562500000, 562500000, 687500000⟩, ⟨593750000, 625000000, 750000000⟩⟩ =
      some ⟨57, 6, 0, 0, 0, 0, 0, 0, 29, 0⟩ :=
  combine 21 ⟨⟨562500000, 562500000, 687500000⟩, ⟨593750000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_00011100 part_00011101

private theorem part_0010000 :
    fastVisit 22 ⟨⟨500000000, 625000000, 625000000⟩, ⟨541666666, 687500000, 687500000⟩⟩ =
      some ⟨203, 10, 0, 0, 0, 0, 29, 0, 73, 0⟩ :=
  combine 21 ⟨⟨500000000, 625000000, 625000000⟩, ⟨541666666, 687500000, 687500000⟩⟩
    (by decide +kernel) part_00100000 part_00100001

private theorem part_0010001 :
    fastVisit 22 ⟨⟨541666666, 625000000, 625000000⟩, ⟨583333333, 687500000, 687500000⟩⟩ =
      some ⟨241, 9, 0, 0, 0, 0, 21, 0, 100, 0⟩ :=
  combine 21 ⟨⟨541666666, 625000000, 625000000⟩, ⟨583333333, 687500000, 687500000⟩⟩
    (by decide +kernel) part_00100010 part_00100011

private theorem part_0010011 :
    fastVisit 22 ⟨⟨541666666, 625000000, 687500000⟩, ⟨583333333, 687500000, 750000000⟩⟩ =
      some ⟨137, 10, 0, 0, 0, 0, 28, 0, 41, 0⟩ :=
  combine 21 ⟨⟨541666666, 625000000, 687500000⟩, ⟨583333333, 687500000, 750000000⟩⟩
    (by decide +kernel) part_00100110 part_00100111

private theorem part_0011000 :
    fastVisit 22 ⟨⟨583333333, 625000000, 625000000⟩, ⟨625000000, 687500000, 687500000⟩⟩ =
      some ⟨305, 10, 0, 0, 0, 0, 0, 0, 153, 0⟩ :=
  combine 21 ⟨⟨583333333, 625000000, 625000000⟩, ⟨625000000, 687500000, 687500000⟩⟩
    (by decide +kernel) part_00110000 part_00110001

private theorem part_0011001 :
    fastVisit 22 ⟨⟨625000000, 625000000, 625000000⟩, ⟨666666667, 687500000, 687500000⟩⟩ =
      some ⟨1439, 22, 0, 53, 12, 0, 0, 0, 655, 0⟩ :=
  combine 21 ⟨⟨625000000, 625000000, 625000000⟩, ⟨666666667, 687500000, 687500000⟩⟩
    (by decide +kernel) part_00110010 part_00110011

private theorem part_0011010 :
    fastVisit 22 ⟨⟨583333333, 625000000, 687500000⟩, ⟨625000000, 687500000, 750000000⟩⟩ =
      some ⟨133, 9, 0, 0, 0, 0, 0, 0, 67, 0⟩ :=
  combine 21 ⟨⟨583333333, 625000000, 687500000⟩, ⟨625000000, 687500000, 750000000⟩⟩
    (by decide +kernel) part_00110100 part_00110101

private theorem part_0011011 :
    fastVisit 22 ⟨⟨625000000, 625000000, 687500000⟩, ⟨666666667, 687500000, 750000000⟩⟩ =
      some ⟨95, 9, 0, 13, 0, 0, 0, 0, 35, 0⟩ :=
  combine 21 ⟨⟨625000000, 625000000, 687500000⟩, ⟨666666667, 687500000, 750000000⟩⟩
    (by decide +kernel) part_00110110 part_00110111

private theorem part_0011100 :
    fastVisit 22 ⟨⟨583333333, 687500000, 687500000⟩, ⟨625000000, 718750000, 750000000⟩⟩ =
      some ⟨107, 9, 0, 12, 0, 0, 10, 0, 32, 0⟩ :=
  combine 21 ⟨⟨583333333, 687500000, 687500000⟩, ⟨625000000, 718750000, 750000000⟩⟩
    (by decide +kernel) part_00111000 part_00111001

private theorem part_0100000 :
    fastVisit 22 ⟨⟨500000000, 500000000, 750000000⟩, ⟨575000000, 575000000, 812500000⟩⟩ =
      some ⟨33, 5, 0, 0, 0, 0, 0, 0, 17, 0⟩ :=
  combine 21 ⟨⟨500000000, 500000000, 750000000⟩, ⟨575000000, 575000000, 812500000⟩⟩
    (by decide +kernel) part_01000000 part_01000001

private theorem part_0100001 :
    fastVisit 22 ⟨⟨500000000, 500000000, 812500000⟩, ⟨575000000, 575000000, 875000000⟩⟩ =
      some ⟨39, 6, 0, 0, 0, 0, 2, 0, 13, 5⟩ :=
  combine 21 ⟨⟨500000000, 500000000, 812500000⟩, ⟨575000000, 575000000, 875000000⟩⟩
    (by decide +kernel) part_01000010 part_01000011

private theorem part_0100010 :
    fastVisit 22 ⟨⟨500000000, 575000000, 750000000⟩, ⟨575000000, 650000000, 812500000⟩⟩ =
      some ⟨45, 6, 0, 0, 0, 0, 7, 0, 16, 0⟩ :=
  combine 21 ⟨⟨500000000, 575000000, 750000000⟩, ⟨575000000, 650000000, 812500000⟩⟩
    (by decide +kernel) part_01000100 part_01000101

private theorem part_0100100 :
    fastVisit 22 ⟨⟨575000000, 575000000, 750000000⟩, ⟨612500000, 650000000, 812500000⟩⟩ =
      some ⟨37, 6, 0, 0, 0, 0, 0, 0, 19, 0⟩ :=
  combine 21 ⟨⟨575000000, 575000000, 750000000⟩, ⟨612500000, 650000000, 812500000⟩⟩
    (by decide +kernel) part_01001000 part_01001001

private theorem part_0101000 :
    fastVisit 22 ⟨⟨500000000, 500000000, 875000000⟩, ⟨575000000, 575000000, 937500000⟩⟩ =
      some ⟨67, 8, 0, 0, 0, 0, 10, 0, 1, 23⟩ :=
  combine 21 ⟨⟨500000000, 500000000, 875000000⟩, ⟨575000000, 575000000, 937500000⟩⟩
    (by decide +kernel) part_01010000 part_01010001

private theorem part_0101001 :
    fastVisit 22 ⟨⟨500000000, 500000000, 937500000⟩, ⟨575000000, 575000000, 1000000000⟩⟩ =
      some ⟨113, 9, 0, 0, 0, 2, 51, 0, 0, 4⟩ :=
  combine 21 ⟨⟨500000000, 500000000, 937500000⟩, ⟨575000000, 575000000, 1000000000⟩⟩
    (by decide +kernel) part_01010010 part_01010011

private theorem part_0110100 :
    fastVisit 22 ⟨⟨583333333, 650000000, 750000000⟩, ⟨666666667, 725000000, 812500000⟩⟩ =
      some ⟨45, 7, 0, 11, 0, 0, 3, 0, 9, 0⟩ :=
  combine 21 ⟨⟨583333333, 650000000, 750000000⟩, ⟨666666667, 725000000, 812500000⟩⟩
    (by decide +kernel) part_01101000 part_01101001

private theorem part_1000000 :
    fastVisit 22 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨575000000, 575000000, 1062500000⟩⟩ =
      some ⟨89, 9, 0, 0, 0, 2, 43, 0, 0, 0⟩ :=
  combine 21 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨575000000, 575000000, 1062500000⟩⟩
    (by decide +kernel) part_10000000 part_10000001

private theorem part_1000001 :
    fastVisit 22 ⟨⟨500000000, 500000000, 1062500000⟩, ⟨575000000, 575000000, 1125000000⟩⟩ =
      some ⟨41, 6, 0, 0, 0, 0, 18, 3, 0, 0⟩ :=
  combine 21 ⟨⟨500000000, 500000000, 1062500000⟩, ⟨575000000, 575000000, 1125000000⟩⟩
    (by decide +kernel) part_10000010 part_10000011

private theorem part_000001 :
    fastVisit 23 ⟨⟨500000000, 562500000, 500000000⟩, ⟨562500000, 625000000, 625000000⟩⟩ =
      some ⟨89, 8, 0, 1, 0, 0, 0, 0, 44, 0⟩ :=
  combine 22 ⟨⟨500000000, 562500000, 500000000⟩, ⟨562500000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_0000010 part_0000011

private theorem part_000010 :
    fastVisit 23 ⟨⟨562500000, 562500000, 562500000⟩, ⟨593750000, 625000000, 625000000⟩⟩ =
      some ⟨91, 7, 0, 0, 0, 0, 0, 0, 46, 0⟩ :=
  combine 22 ⟨⟨562500000, 562500000, 562500000⟩, ⟨593750000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_0000100 part_0000101

private theorem part_000011 :
    fastVisit 23 ⟨⟨593750000, 562500000, 562500000⟩, ⟨625000000, 625000000, 625000000⟩⟩ =
      some ⟨51, 7, 0, 0, 0, 0, 0, 0, 26, 0⟩ :=
  combine 22 ⟨⟨593750000, 562500000, 562500000⟩, ⟨625000000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_0000110 part_0000111

private theorem part_000100 :
    fastVisit 23 ⟨⟨500000000, 500000000, 625000000⟩, ⟨562500000, 562500000, 750000000⟩⟩ =
      some ⟨39, 7, 0, 0, 0, 0, 0, 0, 20, 0⟩ :=
  combine 22 ⟨⟨500000000, 500000000, 625000000⟩, ⟨562500000, 562500000, 750000000⟩⟩
    (by decide +kernel) part_0001000 part_0001001

private theorem part_000101 :
    fastVisit 23 ⟨⟨500000000, 562500000, 625000000⟩, ⟨562500000, 625000000, 750000000⟩⟩ =
      some ⟨323, 11, 0, 0, 0, 0, 3, 0, 159, 0⟩ :=
  combine 22 ⟨⟨500000000, 562500000, 625000000⟩, ⟨562500000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_0001010 part_0001011

private theorem part_000110 :
    fastVisit 23 ⟨⟨562500000, 562500000, 625000000⟩, ⟨625000000, 625000000, 687500000⟩⟩ =
      some ⟨143, 8, 0, 0, 0, 0, 0, 0, 72, 0⟩ :=
  combine 22 ⟨⟨562500000, 562500000, 625000000⟩, ⟨625000000, 625000000, 687500000⟩⟩
    (by decide +kernel) part_0001100 part_0001101

private theorem part_000111 :
    fastVisit 23 ⟨⟨562500000, 562500000, 687500000⟩, ⟨625000000, 625000000, 750000000⟩⟩ =
      some ⟨75, 7, 0, 0, 0, 0, 0, 0, 38, 0⟩ :=
  combine 22 ⟨⟨562500000, 562500000, 687500000⟩, ⟨625000000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_0001110 part_0001111

private theorem part_001000 :
    fastVisit 23 ⟨⟨500000000, 625000000, 625000000⟩, ⟨583333333, 687500000, 687500000⟩⟩ =
      some ⟨445, 11, 0, 0, 0, 0, 50, 0, 173, 0⟩ :=
  combine 22 ⟨⟨500000000, 625000000, 625000000⟩, ⟨583333333, 687500000, 687500000⟩⟩
    (by decide +kernel) part_0010000 part_0010001

private theorem part_001001 :
    fastVisit 23 ⟨⟨500000000, 625000000, 687500000⟩, ⟨583333333, 687500000, 750000000⟩⟩ =
      some ⟨163, 11, 0, 0, 0, 0, 40, 0, 42, 0⟩ :=
  combine 22 ⟨⟨500000000, 625000000, 687500000⟩, ⟨583333333, 687500000, 750000000⟩⟩
    (by decide +kernel) part_0010010 part_0010011

private theorem part_001100 :
    fastVisit 23 ⟨⟨583333333, 625000000, 625000000⟩, ⟨666666667, 687500000, 687500000⟩⟩ =
      some ⟨1745, 23, 0, 53, 12, 0, 0, 0, 808, 0⟩ :=
  combine 22 ⟨⟨583333333, 625000000, 625000000⟩, ⟨666666667, 687500000, 687500000⟩⟩
    (by decide +kernel) part_0011000 part_0011001

private theorem part_001101 :
    fastVisit 23 ⟨⟨583333333, 625000000, 687500000⟩, ⟨666666667, 687500000, 750000000⟩⟩ =
      some ⟨229, 10, 0, 13, 0, 0, 0, 0, 102, 0⟩ :=
  combine 22 ⟨⟨583333333, 625000000, 687500000⟩, ⟨666666667, 687500000, 750000000⟩⟩
    (by decide +kernel) part_0011010 part_0011011

private theorem part_001110 :
    fastVisit 23 ⟨⟨583333333, 687500000, 687500000⟩, ⟨625000000, 750000000, 750000000⟩⟩ =
      some ⟨109, 10, 0, 13, 0, 0, 10, 0, 32, 0⟩ :=
  combine 22 ⟨⟨583333333, 687500000, 687500000⟩, ⟨625000000, 750000000, 750000000⟩⟩
    (by decide +kernel) part_0011100 part_0011101

private theorem part_010000 :
    fastVisit 23 ⟨⟨500000000, 500000000, 750000000⟩, ⟨575000000, 575000000, 875000000⟩⟩ =
      some ⟨73, 7, 0, 0, 0, 0, 2, 0, 30, 5⟩ :=
  combine 22 ⟨⟨500000000, 500000000, 750000000⟩, ⟨575000000, 575000000, 875000000⟩⟩
    (by decide +kernel) part_0100000 part_0100001

private theorem part_010001 :
    fastVisit 23 ⟨⟨500000000, 575000000, 750000000⟩, ⟨575000000, 650000000, 875000000⟩⟩ =
      some ⟨73, 7, 0, 0, 0, 0, 17, 0, 20, 0⟩ :=
  combine 22 ⟨⟨500000000, 575000000, 750000000⟩, ⟨575000000, 650000000, 875000000⟩⟩
    (by decide +kernel) part_0100010 part_0100011

private theorem part_010010 :
    fastVisit 23 ⟨⟨575000000, 575000000, 750000000⟩, ⟨650000000, 650000000, 812500000⟩⟩ =
      some ⟨57, 7, 0, 2, 0, 0, 0, 0, 27, 0⟩ :=
  combine 22 ⟨⟨575000000, 575000000, 750000000⟩, ⟨650000000, 650000000, 812500000⟩⟩
    (by decide +kernel) part_0100100 part_0100101

private theorem part_010100 :
    fastVisit 23 ⟨⟨500000000, 500000000, 875000000⟩, ⟨575000000, 575000000, 1000000000⟩⟩ =
      some ⟨181, 10, 0, 0, 0, 2, 61, 0, 1, 27⟩ :=
  combine 22 ⟨⟨500000000, 500000000, 875000000⟩, ⟨575000000, 575000000, 1000000000⟩⟩
    (by decide +kernel) part_0101000 part_0101001

private theorem part_011010 :
    fastVisit 23 ⟨⟨583333333, 650000000, 750000000⟩, ⟨666666667, 725000000, 875000000⟩⟩ =
      some ⟨47, 8, 0, 12, 0, 0, 3, 0, 9, 0⟩ :=
  combine 22 ⟨⟨583333333, 650000000, 750000000⟩, ⟨666666667, 725000000, 875000000⟩⟩
    (by decide +kernel) part_0110100 part_0110101

private theorem part_100000 :
    fastVisit 23 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨575000000, 575000000, 1125000000⟩⟩ =
      some ⟨131, 10, 0, 0, 0, 2, 61, 3, 0, 0⟩ :=
  combine 22 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨575000000, 575000000, 1125000000⟩⟩
    (by decide +kernel) part_1000000 part_1000001

private theorem part_00000 :
    fastVisit 24 ⟨⟨500000000, 500000000, 500000000⟩, ⟨562500000, 625000000, 625000000⟩⟩ =
      some ⟨95, 9, 0, 3, 0, 0, 0, 0, 45, 0⟩ :=
  combine 23 ⟨⟨500000000, 500000000, 500000000⟩, ⟨562500000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_000000 part_000001

private theorem part_00001 :
    fastVisit 24 ⟨⟨562500000, 500000000, 500000000⟩, ⟨625000000, 625000000, 625000000⟩⟩ =
      some ⟨143, 8, 0, 0, 0, 0, 0, 0, 72, 0⟩ :=
  combine 23 ⟨⟨562500000, 500000000, 500000000⟩, ⟨625000000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_000010 part_000011

private theorem part_00010 :
    fastVisit 24 ⟨⟨500000000, 500000000, 625000000⟩, ⟨562500000, 625000000, 750000000⟩⟩ =
      some ⟨363, 12, 0, 0, 0, 0, 3, 0, 179, 0⟩ :=
  combine 23 ⟨⟨500000000, 500000000, 625000000⟩, ⟨562500000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_000100 part_000101

private theorem part_00011 :
    fastVisit 24 ⟨⟨562500000, 500000000, 625000000⟩, ⟨625000000, 625000000, 750000000⟩⟩ =
      some ⟨219, 9, 0, 0, 0, 0, 0, 0, 110, 0⟩ :=
  combine 23 ⟨⟨562500000, 500000000, 625000000⟩, ⟨625000000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_000110 part_000111

private theorem part_00100 :
    fastVisit 24 ⟨⟨500000000, 625000000, 625000000⟩, ⟨583333333, 687500000, 750000000⟩⟩ =
      some ⟨609, 12, 0, 0, 0, 0, 90, 0, 215, 0⟩ :=
  combine 23 ⟨⟨500000000, 625000000, 625000000⟩, ⟨583333333, 687500000, 750000000⟩⟩
    (by decide +kernel) part_001000 part_001001

private theorem part_00110 :
    fastVisit 24 ⟨⟨583333333, 625000000, 625000000⟩, ⟨666666667, 687500000, 750000000⟩⟩ =
      some ⟨1975, 24, 0, 66, 12, 0, 0, 0, 910, 0⟩ :=
  combine 23 ⟨⟨583333333, 625000000, 625000000⟩, ⟨666666667, 687500000, 750000000⟩⟩
    (by decide +kernel) part_001100 part_001101

private theorem part_00111 :
    fastVisit 24 ⟨⟨583333333, 687500000, 625000000⟩, ⟨666666667, 750000000, 750000000⟩⟩ =
      some ⟨131, 11, 0, 23, 0, 0, 10, 0, 33, 0⟩ :=
  combine 23 ⟨⟨583333333, 687500000, 625000000⟩, ⟨666666667, 750000000, 750000000⟩⟩
    (by decide +kernel) part_001110 part_001111

private theorem part_01000 :
    fastVisit 24 ⟨⟨500000000, 500000000, 750000000⟩, ⟨575000000, 650000000, 875000000⟩⟩ =
      some ⟨147, 8, 0, 0, 0, 0, 19, 0, 50, 5⟩ :=
  combine 23 ⟨⟨500000000, 500000000, 750000000⟩, ⟨575000000, 650000000, 875000000⟩⟩
    (by decide +kernel) part_010000 part_010001

private theorem part_01001 :
    fastVisit 24 ⟨⟨575000000, 500000000, 750000000⟩, ⟨650000000, 650000000, 875000000⟩⟩ =
      some ⟨79, 8, 0, 4, 0, 0, 0, 0, 36, 0⟩ :=
  combine 23 ⟨⟨575000000, 500000000, 750000000⟩, ⟨650000000, 650000000, 875000000⟩⟩
    (by decide +kernel) part_010010 part_010011

private theorem part_01010 :
    fastVisit 24 ⟨⟨500000000, 500000000, 875000000⟩, ⟨575000000, 650000000, 1000000000⟩⟩ =
      some ⟨207, 11, 0, 0, 0, 2, 73, 0, 2, 27⟩ :=
  combine 23 ⟨⟨500000000, 500000000, 875000000⟩, ⟨575000000, 650000000, 1000000000⟩⟩
    (by decide +kernel) part_010100 part_010101

private theorem part_01011 :
    fastVisit 24 ⟨⟨575000000, 500000000, 875000000⟩, ⟨650000000, 650000000, 1000000000⟩⟩ =
      some ⟨41, 8, 0, 7, 0, 0, 8, 0, 4, 2⟩ :=
  combine 23 ⟨⟨575000000, 500000000, 875000000⟩, ⟨650000000, 650000000, 1000000000⟩⟩
    (by decide +kernel) part_010110 part_010111

private theorem part_01101 :
    fastVisit 24 ⟨⟨583333333, 650000000, 750000000⟩, ⟨666666667, 800000000, 875000000⟩⟩ =
      some ⟨49, 9, 0, 13, 0, 0, 3, 0, 9, 0⟩ :=
  combine 23 ⟨⟨583333333, 650000000, 750000000⟩, ⟨666666667, 800000000, 875000000⟩⟩
    (by decide +kernel) part_011010 part_011011

private theorem part_10000 :
    fastVisit 24 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨575000000, 650000000, 1125000000⟩⟩ =
      some ⟨145, 11, 0, 0, 0, 2, 68, 3, 0, 0⟩ :=
  combine 23 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨575000000, 650000000, 1125000000⟩⟩
    (by decide +kernel) part_100000 part_100001

private theorem part_10001 :
    fastVisit 24 ⟨⟨575000000, 500000000, 1000000000⟩, ⟨650000000, 650000000, 1125000000⟩⟩ =
      some ⟨29, 8, 0, 10, 0, 0, 5, 0, 0, 0⟩ :=
  combine 23 ⟨⟨575000000, 500000000, 1000000000⟩, ⟨650000000, 650000000, 1125000000⟩⟩
    (by decide +kernel) part_100010 part_100011

private theorem part_0000 :
    fastVisit 25 ⟨⟨500000000, 500000000, 500000000⟩, ⟨625000000, 625000000, 625000000⟩⟩ =
      some ⟨239, 10, 0, 3, 0, 0, 0, 0, 117, 0⟩ :=
  combine 24 ⟨⟨500000000, 500000000, 500000000⟩, ⟨625000000, 625000000, 625000000⟩⟩
    (by decide +kernel) part_00000 part_00001

private theorem part_0001 :
    fastVisit 25 ⟨⟨500000000, 500000000, 625000000⟩, ⟨625000000, 625000000, 750000000⟩⟩ =
      some ⟨583, 13, 0, 0, 0, 0, 3, 0, 289, 0⟩ :=
  combine 24 ⟨⟨500000000, 500000000, 625000000⟩, ⟨625000000, 625000000, 750000000⟩⟩
    (by decide +kernel) part_00010 part_00011

private theorem part_0010 :
    fastVisit 25 ⟨⟨500000000, 625000000, 625000000⟩, ⟨583333333, 750000000, 750000000⟩⟩ =
      some ⟨637, 13, 0, 0, 0, 0, 103, 0, 216, 0⟩ :=
  combine 24 ⟨⟨500000000, 625000000, 625000000⟩, ⟨583333333, 750000000, 750000000⟩⟩
    (by decide +kernel) part_00100 part_00101

private theorem part_0011 :
    fastVisit 25 ⟨⟨583333333, 625000000, 625000000⟩, ⟨666666667, 750000000, 750000000⟩⟩ =
      some ⟨2107, 25, 0, 89, 12, 0, 10, 0, 943, 0⟩ :=
  combine 24 ⟨⟨583333333, 625000000, 625000000⟩, ⟨666666667, 750000000, 750000000⟩⟩
    (by decide +kernel) part_00110 part_00111

private theorem part_0100 :
    fastVisit 25 ⟨⟨500000000, 500000000, 750000000⟩, ⟨650000000, 650000000, 875000000⟩⟩ =
      some ⟨227, 9, 0, 4, 0, 0, 19, 0, 86, 5⟩ :=
  combine 24 ⟨⟨500000000, 500000000, 750000000⟩, ⟨650000000, 650000000, 875000000⟩⟩
    (by decide +kernel) part_01000 part_01001

private theorem part_0101 :
    fastVisit 25 ⟨⟨500000000, 500000000, 875000000⟩, ⟨650000000, 650000000, 1000000000⟩⟩ =
      some ⟨249, 12, 0, 7, 0, 2, 81, 0, 6, 29⟩ :=
  combine 24 ⟨⟨500000000, 500000000, 875000000⟩, ⟨650000000, 650000000, 1000000000⟩⟩
    (by decide +kernel) part_01010 part_01011

private theorem part_0110 :
    fastVisit 25 ⟨⟨500000000, 650000000, 750000000⟩, ⟨666666667, 800000000, 875000000⟩⟩ =
      some ⟨77, 10, 0, 13, 0, 0, 17, 0, 9, 0⟩ :=
  combine 24 ⟨⟨500000000, 650000000, 750000000⟩, ⟨666666667, 800000000, 875000000⟩⟩
    (by decide +kernel) part_01100 part_01101

private theorem part_1000 :
    fastVisit 25 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨650000000, 650000000, 1125000000⟩⟩ =
      some ⟨175, 12, 0, 10, 0, 2, 73, 3, 0, 0⟩ :=
  combine 24 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨650000000, 650000000, 1125000000⟩⟩
    (by decide +kernel) part_10000 part_10001

private theorem part_1001 :
    fastVisit 25 ⟨⟨500000000, 500000000, 1125000000⟩, ⟨650000000, 650000000, 1250000000⟩⟩ =
      some ⟨43, 7, 0, 8, 0, 0, 10, 4, 0, 0⟩ :=
  combine 24 ⟨⟨500000000, 500000000, 1125000000⟩, ⟨650000000, 650000000, 1250000000⟩⟩
    (by decide +kernel) part_10010 part_10011

private theorem part_000 :
    fastVisit 26 ⟨⟨500000000, 500000000, 500000000⟩, ⟨666666667, 625000000, 750000000⟩⟩ =
      some ⟨823, 14, 0, 3, 0, 0, 3, 0, 406, 0⟩ :=
  combine 25 ⟨⟨500000000, 500000000, 500000000⟩, ⟨666666667, 625000000, 750000000⟩⟩
    (by decide +kernel) part_0000 part_0001

private theorem part_001 :
    fastVisit 26 ⟨⟨500000000, 625000000, 500000000⟩, ⟨666666667, 750000000, 750000000⟩⟩ =
      some ⟨2745, 26, 0, 89, 12, 0, 113, 0, 1159, 0⟩ :=
  combine 25 ⟨⟨500000000, 625000000, 500000000⟩, ⟨666666667, 750000000, 750000000⟩⟩
    (by decide +kernel) part_0010 part_0011

private theorem part_010 :
    fastVisit 26 ⟨⟨500000000, 500000000, 750000000⟩, ⟨666666667, 650000000, 1000000000⟩⟩ =
      some ⟨477, 13, 0, 11, 0, 2, 100, 0, 92, 34⟩ :=
  combine 25 ⟨⟨500000000, 500000000, 750000000⟩, ⟨666666667, 650000000, 1000000000⟩⟩
    (by decide +kernel) part_0100 part_0101

private theorem part_011 :
    fastVisit 26 ⟨⟨500000000, 650000000, 750000000⟩, ⟨666666667, 800000000, 1000000000⟩⟩ =
      some ⟨89, 11, 0, 15, 0, 0, 21, 0, 9, 0⟩ :=
  combine 25 ⟨⟨500000000, 650000000, 750000000⟩, ⟨666666667, 800000000, 1000000000⟩⟩
    (by decide +kernel) part_0110 part_0111

private theorem part_100 :
    fastVisit 26 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨666666667, 650000000, 1250000000⟩⟩ =
      some ⟨219, 13, 0, 18, 0, 2, 83, 7, 0, 0⟩ :=
  combine 25 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨666666667, 650000000, 1250000000⟩⟩
    (by decide +kernel) part_1000 part_1001

private theorem part_00 :
    fastVisit 27 ⟨⟨500000000, 500000000, 500000000⟩, ⟨666666667, 800000000, 750000000⟩⟩ =
      some ⟨3569, 27, 0, 92, 12, 0, 116, 0, 1565, 0⟩ :=
  combine 26 ⟨⟨500000000, 500000000, 500000000⟩, ⟨666666667, 800000000, 750000000⟩⟩
    (by decide +kernel) part_000 part_001

private theorem part_01 :
    fastVisit 27 ⟨⟨500000000, 500000000, 750000000⟩, ⟨666666667, 800000000, 1000000000⟩⟩ =
      some ⟨567, 14, 0, 26, 0, 2, 121, 0, 101, 34⟩ :=
  combine 26 ⟨⟨500000000, 500000000, 750000000⟩, ⟨666666667, 800000000, 1000000000⟩⟩
    (by decide +kernel) part_010 part_011

private theorem part_10 :
    fastVisit 27 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨666666667, 800000000, 1250000000⟩⟩ =
      some ⟨227, 14, 0, 20, 0, 2, 85, 7, 0, 0⟩ :=
  combine 26 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨666666667, 800000000, 1250000000⟩⟩
    (by decide +kernel) part_100 part_101

private theorem part_0 :
    fastVisit 28 ⟨⟨500000000, 500000000, 500000000⟩, ⟨666666667, 800000000, 1000000000⟩⟩ =
      some ⟨4137, 28, 0, 118, 12, 2, 237, 0, 1666, 34⟩ :=
  combine 27 ⟨⟨500000000, 500000000, 500000000⟩, ⟨666666667, 800000000, 1000000000⟩⟩
    (by decide +kernel) part_00 part_01

private theorem part_1 :
    fastVisit 28 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨666666667, 800000000, 1500000000⟩⟩ =
      some ⟨247, 15, 0, 24, 0, 2, 87, 11, 0, 0⟩ :=
  combine 27 ⟨⟨500000000, 500000000, 1000000000⟩, ⟨666666667, 800000000, 1500000000⟩⟩
    (by decide +kernel) part_10 part_11

private theorem part_initial :
    fastVisit 29 initial =
      some ⟨4385, 29, 0, 142, 12, 4, 324, 11, 1666, 34⟩ :=
  combine 28 initial
    (by decide +kernel) part_0 part_1

end Integer.Certificate

/-- The full report of the Section 6 subdivision on the initial box. -/
theorem Integer.visit_report :
    Integer.visit 29 Integer.initial = some ⟨4385, 29, 0, 142, 12, 4, 324, 11, 1666, 34⟩ :=
  (Integer.Certificate.fastVisit_eq 29 Integer.initial).symm.trans
    Integer.Certificate.part_initial

/-- The Section 6 subdivision terminates successfully within the depth budget. -/
theorem Integer.check_eq_true : Integer.check = true :=
  congrArg Option.isSome Integer.visit_report

end Layers
