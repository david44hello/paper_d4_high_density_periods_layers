-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers.Integer

/-!
# Section 6. Finite comparison of ordered boxes

All coordinates and angles are scaled by `M`. The arithmetic uses unbounded
signed integers, including in the paired gain and the bounds for a corner.
An arithmetic precondition failure propagates as `none`. In particular it
cannot serve as evidence of an impossible angle.

The recursion uses remaining split depth. It computes a summary of the
visits without materializing the tree. The coverage argument below only
requires success, independently of the diagnostic counts.
-/

/-- The trial numerator is the least odd integer meeting both lower bounds. -/
def numerator (n l : ℤ) : ℤ :=
  let m := max (n / 4 + 1) (ceilRatio (n * l) (Pi + 1))
  if m % 2 = 0 then m + 1 else m

abbrev Fits (l r n : ℤ) : Prop :=
  let m := numerator n l
  2 * m < n ∧ m * Pi ≤ n * r

def searchDenom (l r : ℤ) : ℕ → ℤ → ℤ
  | 0, n => n
  | fuel + 1, n =>
    if Fits l r n then n else searchDenom l r fuel (n + 2)

/-- Try 8 through 1022 in steps of two, then use 1024. -/
def denom (l r : ℤ) : ℤ := searchDenom l r ((1024 - 8) / 2) 8

def shift (l r : ℤ) : ℤ :=
  min (min (ceilRatio (Pi + 1) (denom l r)) (Pi + 1 - 2 * l))
    (min (4 * r - Pi) (max (Pi + 1 - 3 * l) (3 * r - Pi)))

inductive Leakage where
  | impossible
  | penalty (amount : ℤ)
  deriving Repr

/-- One opposite angle. `lowerRoot` and `upperRoot` include their rounding. -/
def corner (lowerRoot upperRoot a b : ℤ) : Option Leakage := do
  if a ≤ 0 then return .impossible
  let t ← angle a lowerRoot
  let l := max (Pi / 4) (Pi / 2 - t)
  let r ← if b = 0 then pure (Pi / 2 + 1) else do
    let u ← angle upperRoot b
    pure (min (Pi / 2 + 1) u)
  if r < l then return .impossible
  let d := shift l r
  guard (0 ≤ d)
  return .penalty (ceilRatio (sq d) (2 * M))

/-- The inner division is a floor. The extra unit precedes the outer ceiling. -/
def cost (m penalty : ℤ) : ℤ :=
  ceilRatio ((Pi + 1) * sq m * penalty / S + 1) M

structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving Repr

structure Box where
  lo : Triple
  hi : Triple
  deriving Repr

def initial : Box :=
  ⟨⟨M / 2, M / 2, M / 2⟩, ⟨666666667, 800000000, 1500000000⟩⟩

def det (p : Triple) : ℤ := 4 * p.x * p.y - sq (max 0 (p.x + p.y - p.z))

def Box.tighten (b : Box) : Box :=
  let ly := max b.lo.y b.lo.x
  let ry := min b.hi.y b.hi.z
  ⟨⟨b.lo.x, ly, max b.lo.z ly⟩, ⟨min b.hi.x ry, ry, b.hi.z⟩⟩

def Box.H (b : Box) : ℤ := M - b.hi.x
def Box.K (b : Box) : ℤ := M - b.hi.y
def Box.E (b : Box) : ℤ := rt (M * max 0 (M - b.hi.z))

def Box.leakage (b : Box) : Option Leakage := do
  let l := b.lo
  let r := b.hi
  guard (0 < det l ∧ 0 ≤ det r)
  let lo := rt (det l)
  let hi := rt (det r) + 1
  let .penalty px ← corner lo hi (r.y + r.z - l.x) (max 0 (l.y + l.z - r.x))
    | return .impossible
  let .penalty py ← corner lo hi (r.z + r.x - l.y) (max 0 (l.z + l.x - r.y))
    | return .impossible
  let .penalty pz ← corner lo hi (r.x + r.y - l.z) (max 0 (l.x + l.y - r.z))
    | return .impossible
  return .penalty (px + py + pz)

def Box.secondGain (b : Box) (p : ℤ) : Option ℤ := do
  let m := b.E / 2
  let g ← gain b.H m
  let g' ← gain b.K m
  return g + max 0 (g' - cost m p)

def Box.thirdGain (b : Box) (penalty : ℤ) : Option ℤ := do
  guard (0 ≤ b.H ∧ 0 ≤ b.K)
  let p := rt (M * b.H)
  let q := rt (M * b.K)
  let g ← pairGain p q b.E
  return g - cost (max 0 (q - M / 2)) penalty

abbrev Box.Empty (b : Box) : Prop :=
  b.hi.x < b.lo.x ∨ b.hi.y < b.lo.y ∨ b.hi.z < b.lo.z

abbrev Box.BadDet (b : Box) : Prop := det b.hi < S ∨ 3 * det b.lo > 4 * S

abbrev Box.Triangular (b : Box) : Prop :=
  3 * b.lo.x ≥ 2 * M - 3000000 ∧ 3 * b.hi.z ≤ 2 * M + 3000000

abbrev Box.Square (b : Box) : Prop := b.hi.y ≤ 520000000 ∧ b.lo.z ≥ 937500000

abbrev Box.Excludes (b : Box) (extra : ℤ) : Prop :=
  let u := Pi / 4 + extra
  u > M ∨ sq u * det b.lo > sq S

/-- The seven possible reasons for stopping on a nonempty box. -/
inductive Reason where
  | determinant | triangular | square | single | impossible | second | third
  deriving Repr

inductive Decision where
  | reject | split | empty | stop (reason : Reason)
  deriving Repr

def Box.classify (b : Box) : Decision :=
  if b.Empty then .empty
  else if b.BadDet then .stop .determinant
  else if b.Triangular then .stop .triangular
  else if b.Square then .stop .square
  else match gain b.H (M / 2) with
    | none => .reject
    | some g =>
      if b.Excludes g then .stop .single
      else match b.leakage with
        | none => .reject
        | some .impossible => .stop .impossible
        | some (.penalty p) =>
          match b.secondGain p with
          | none => .reject
          | some g₂ =>
            if b.Excludes g₂ then .stop .second
            else match b.thirdGain p with
              | none => .reject
              | some g₃ =>
                if 0 ≤ g₃ ∧ b.Excludes g₃ then .stop .third else .split

inductive Axis where
  | x | y | z
  deriving Repr

def Box.width (b : Box) : Axis → ℤ
  | .x => b.hi.x - b.lo.x
  | .y => b.hi.y - b.lo.y
  | .z => b.hi.z - b.lo.z

/-- A later axis displaces an earlier one only for a strict improvement. -/
def Box.longest (b : Box) : Axis :=
  let a := if b.width .x < b.width .y then Axis.y else Axis.x
  if b.width a < b.width .z then .z else a

def Box.bisect (b : Box) : Axis → Box × Box
  | .x =>
    let m := (b.lo.x + b.hi.x) / 2
    (⟨b.lo, {b.hi with x := m}⟩, ⟨{b.lo with x := m}, b.hi⟩)
  | .y =>
    let m := (b.lo.y + b.hi.y) / 2
    (⟨b.lo, {b.hi with y := m}⟩, ⟨{b.lo with y := m}, b.hi⟩)
  | .z =>
    let m := (b.lo.z + b.hi.z) / 2
    (⟨b.lo, {b.hi with z := m}⟩, ⟨{b.lo with z := m}, b.hi⟩)

/-- Depth is measured from this node, so a leaf has depth zero. -/
structure Report where
  visits : ℕ := 1
  depth : ℕ := 0
  empty : ℕ := 0
  determinant : ℕ := 0
  triangular : ℕ := 0
  square : ℕ := 0
  single : ℕ := 0
  impossible : ℕ := 0
  second : ℕ := 0
  third : ℕ := 0
  deriving Repr

def Report.leaf : Reason → Report
  | .determinant => { determinant := 1 }
  | .triangular => { triangular := 1 }
  | .square => { square := 1 }
  | .single => { single := 1 }
  | .impossible => { impossible := 1 }
  | .second => { second := 1 }
  | .third => { third := 1 }

def Report.join (l r : Report) : Report where
  visits := 1 + l.visits + r.visits
  depth := 1 + max l.depth r.depth
  empty := l.empty + r.empty
  determinant := l.determinant + r.determinant
  triangular := l.triangular + r.triangular
  square := l.square + r.square
  single := l.single + r.single
  impossible := l.impossible + r.impossible
  second := l.second + r.second
  third := l.third + r.third

/-- Only unresolved nodes consume fuel. In particular, a test can succeed
at the depth limit. Either rejected child rejects the whole subdivision. -/
def visit (fuel : ℕ) (raw : Box) : Option Report :=
  let b := raw.tighten
  match b.classify with
  | .reject => none
  | .empty => some { empty := 1 }
  | .stop reason => some (Report.leaf reason)
  | .split =>
    match fuel with
    | 0 => none
    | n + 1 => do
      guard (1 < b.width b.longest)
      let children := b.bisect b.longest
      let l ← visit n children.1
      let r ← visit n children.2
      return Report.join l r

/-- The single finite check used in the reduction. -/
def check : Bool := (visit 29 initial).isSome

/-! ## Rounding and the even denominator search -/

theorem rt_spec {a : ℤ} (ha : 0 ≤ a) :
    0 ≤ rt a ∧ sq (rt a) ≤ a ∧ a < sq (rt a + 1) := by
  have hl : sq (rt a) ≤ (a.toNat : ℤ) := by
    unfold sq rt
    exact_mod_cast Nat.sqrt_le a.toNat
  have hr : (a.toNat : ℤ) < sq (rt a + 1) := by
    unfold sq rt
    exact_mod_cast Nat.lt_succ_sqrt a.toNat
  rw [Int.toNat_of_nonneg ha] at hl hr
  exact ⟨Int.natCast_nonneg _, hl, hr⟩

theorem ceilRatio_le_iff {a d k : ℤ} (hd : 0 < d) :
    ceilRatio a d ≤ k ↔ a ≤ k * d := by
  calc
    _ ↔ (a + d - 1) / d < k + 1 := by unfold ceilRatio; omega
    _ ↔ a + d - 1 < (k + 1) * d := Int.ediv_lt_iff_lt_mul hd
    _ ↔ _ := by rw [add_mul, one_mul]; omega

theorem numerator_spec (n l : ℤ) :
    numerator n l % 2 = 1 ∧ n / 4 < numerator n l ∧ n * l ≤ numerator n l * (Pi + 1) ∧
    ∀ m : ℤ, m % 2 = 1 → n / 4 < m → n * l ≤ m * (Pi + 1) → numerator n l ≤ m := by
  simp only [numerator, ← ceilRatio_le_iff (show 0 < Pi + 1 by unfold Pi; omega)]
  split <;> refine ⟨by omega, by omega, by omega, ?_⟩ <;> intros <;> omega

/-- Trying the single numerator loses no feasible odd numerator at this denominator. -/
theorem fits_iff (l r n : ℤ) :
    Fits l r n ↔ ∃ m : ℤ, m % 2 = 1 ∧ n / 4 < m ∧ n * l ≤ m * (Pi + 1) ∧
      2 * m < n ∧ m * Pi ≤ n * r := by
  obtain ⟨ho, hl, hu, hmin⟩ := numerator_spec n l
  constructor
  · intro h
    exact ⟨numerator n l, ho, hl, hu, h⟩
  · rintro ⟨m, hm, h₁, h₂, h₃, h₄⟩
    have h := hmin m hm h₁ h₂
    exact ⟨by omega, (mul_le_mul_of_nonneg_right h (show 0 ≤ Pi by unfold Pi; omega)).trans h₄⟩

theorem searchDenom_spec (l r : ℤ) (k : ℕ) (n : ℤ) :
    let d := searchDenom l r k n
    (n ≤ d ∧ d ≤ n + 2 * k ∧ d % 2 = n % 2) ∧
    (d = n + 2 * k ∨ Fits l r d) ∧
    (∀ a : ℤ, n ≤ a → a % 2 = n % 2 → Fits l r a → d ≤ a) := by
  induction k generalizing n with
  | zero =>
    exact ⟨⟨le_rfl, by simp [searchDenom], rfl⟩, .inl (by simp [searchDenom]),
      fun _ h _ _ => h⟩
  | succ k ih =>
    simp only [searchDenom]
    split
    · exact ⟨⟨le_rfl, by omega, rfl⟩, .inr (by assumption), fun _ h _ _ => h⟩
    · rename_i hn
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄, hmin⟩ := ih (n + 2)
      refine ⟨⟨by omega, by omega, by omega⟩, h₄.imp_left (by omega), ?_⟩
      intro a ha hp hfit
      have hne : a ≠ n := by rintro rfl; exact hn hfit
      exact hmin a (by omega) (by omega) hfit

/-- The result is the first feasible even denominator starting at 8,
with 1024 as the fallback if the scan finds none. -/
theorem denom_spec (l r : ℤ) :
    let d := denom l r
    (8 ≤ d ∧ d ≤ 1024 ∧ d % 2 = 0) ∧
    (d = 1024 ∨ Fits l r d) ∧
    (∀ a : ℤ, 8 ≤ a → a % 2 = 0 → Fits l r a → d ≤ a) :=
  searchDenom_spec l r 508 8

/-- The strict interval and parity already rule out even denominators below 8. -/
theorem denom_le {l r n m : ℤ} (hn : n % 2 = 0) (hm : m % 2 = 1)
    (hlo : n < 4 * m) (hhi : 2 * m < n)
    (hl : n * l ≤ m * (Pi + 1)) (hr : m * Pi ≤ n * r) : denom l r ≤ n := by
  apply (denom_spec l r).2.2 n (by omega) hn
  exact (fits_iff l r n).mpr ⟨m, hm, by omega, hl, hhi, hr⟩

/-! ## Reading an accepted test -/

/-- Witnesses for the individual arithmetic tests. Only the last gain test
uses a sign guard on the adjusted gain. -/
def Box.Passes (b : Box) : Reason → Prop
  | .determinant => b.BadDet
  | .triangular => b.Triangular
  | .square => b.Square
  | .single => ∃ g, gain b.H (M / 2) = some g ∧ b.Excludes g
  | .impossible => b.leakage = some .impossible
  | .second => ∃ p g, b.leakage = some (.penalty p) ∧
      b.secondGain p = some g ∧ b.Excludes g
  | .third => ∃ p g, b.leakage = some (.penalty p) ∧
      b.thirdGain p = some g ∧ 0 ≤ g ∧ b.Excludes g

theorem Box.classify_spec (b : Box) :
    match b.classify with
    | .empty => b.Empty
    | .stop r => b.Passes r
    | _ => True := by
  unfold classify
  split_ifs with he hd ht hs
  · exact he
  · exact hd
  · exact ht
  · exact hs
  cases h₁ : gain b.H (M / 2) with
  | none => trivial
  | some g =>
    by_cases h : b.Excludes g
    · simp only [ite_eq_left h]
      exact ⟨g, h₁, h⟩
    simp only [ite_eq_right h]
    cases hp : b.leakage with
    | none => trivial
    | some leak =>
      cases leak with
      | impossible => exact hp
      | penalty p =>
        dsimp only
        cases h₂ : b.secondGain p with
        | none => trivial
        | some g₂ =>
          by_cases h' : b.Excludes g₂
          · simp only [ite_eq_left h']
            exact ⟨p, g₂, hp, h₂, h'⟩
          simp only [ite_eq_right h']
          cases h₃ : b.thirdGain p with
          | none => trivial
          | some g₃ =>
            by_cases h'' : 0 ≤ g₃ ∧ b.Excludes g₃
            · simp only [ite_eq_left h'']
              exact ⟨p, g₃, hp, h₃, h''⟩
            · simp only [ite_eq_right h'']

/-! ## Boxes and ordered real points -/

/-- Closed containment in scaled coordinates. -/
structure Box.Contains (b : Box) (x y z : ℝ) : Prop where
  lx : (b.lo.x : ℝ) ≤ x
  ly : (b.lo.y : ℝ) ≤ y
  lz : (b.lo.z : ℝ) ≤ z
  rx : x ≤ (b.hi.x : ℝ)
  ry : y ≤ (b.hi.y : ℝ)
  rz : z ≤ (b.hi.z : ℝ)

structure Box.Inside (b outer : Box) : Prop where
  lx : outer.lo.x ≤ b.lo.x
  ly : outer.lo.y ≤ b.lo.y
  lz : outer.lo.z ≤ b.lo.z
  rx : b.hi.x ≤ outer.hi.x
  ry : b.hi.y ≤ outer.hi.y
  rz : b.hi.z ≤ outer.hi.z

structure Box.Ordered (b : Box) : Prop where
  lxy : b.lo.x ≤ b.lo.y
  lyz : b.lo.y ≤ b.lo.z
  rxy : b.hi.x ≤ b.hi.y
  ryz : b.hi.y ≤ b.hi.z

variable {b c d : Box} {x y z : ℝ}

theorem Box.Inside.trans (h : b.Inside c) (k : c.Inside d) : b.Inside d :=
  ⟨k.lx.trans h.lx, k.ly.trans h.ly, k.lz.trans h.lz,
    h.rx.trans k.rx, h.ry.trans k.ry, h.rz.trans k.rz⟩

theorem Box.Contains.not_empty (h : b.Contains x y z) : ¬b.Empty := by
  have hx : b.lo.x ≤ b.hi.x := by exact_mod_cast h.lx.trans h.rx
  have hy : b.lo.y ≤ b.hi.y := by exact_mod_cast h.ly.trans h.ry
  have hz : b.lo.z ≤ b.hi.z := by exact_mod_cast h.lz.trans h.rz
  rintro (hx' | hy' | hz')
  · exact hx.not_gt hx'
  · exact hy.not_gt hy'
  · exact hz.not_gt hz'

theorem Box.tighten_inside (b : Box) : b.tighten.Inside b :=
  ⟨le_rfl, le_max_left _ _, le_max_left _ _, min_le_left _ _, min_le_left _ _, le_rfl⟩

theorem Box.tighten_ordered (b : Box) : b.tighten.Ordered :=
  ⟨le_max_right _ _, le_max_right _ _, min_le_right _ _, min_le_right _ _⟩

theorem Box.Contains.tighten (h : b.Contains x y z) (hxy : x ≤ y) (hyz : y ≤ z) :
    b.tighten.Contains x y z := by
  have hl : (max b.lo.y b.lo.x : ℤ) ≤ (y : ℝ) := by
    rw [Int.cast_max]
    exact max_le h.ly (h.lx.trans hxy)
  have hr : (y : ℝ) ≤ (min b.hi.y b.hi.z : ℤ) := by
    rw [Int.cast_min]
    exact le_min h.ry (hyz.trans h.rz)
  refine ⟨h.lx, hl, ?_, ?_, hr, h.rz⟩
  · simp only [Box.tighten, Int.cast_max] at hl ⊢
    exact max_le h.lz (hl.trans hyz)
  · simp only [Box.tighten, Int.cast_min] at hr ⊢
    exact le_min h.rx (hxy.trans hr)

/-- Each point of the parent lies in at least one closed child, and in
both when its split coordinate equals the rounded-down midpoint. -/
theorem Box.Contains.bisect (h : b.Contains x y z) (a : Axis) :
    (b.bisect a).1.Contains x y z ∨ (b.bisect a).2.Contains x y z := by
  cases a with
  | x =>
    rcases le_total x (((b.lo.x + b.hi.x) / 2 : ℤ) : ℝ) with hx | hx
    · exact .inl ⟨h.lx, h.ly, h.lz, hx, h.ry, h.rz⟩
    · exact .inr ⟨hx, h.ly, h.lz, h.rx, h.ry, h.rz⟩
  | y =>
    rcases le_total y (((b.lo.y + b.hi.y) / 2 : ℤ) : ℝ) with hy | hy
    · exact .inl ⟨h.lx, h.ly, h.lz, h.rx, hy, h.rz⟩
    · exact .inr ⟨h.lx, hy, h.lz, h.rx, h.ry, h.rz⟩
  | z =>
    rcases le_total z (((b.lo.z + b.hi.z) / 2 : ℤ) : ℝ) with hz | hz
    · exact .inl ⟨h.lx, h.ly, h.lz, h.rx, h.ry, hz⟩
    · exact .inr ⟨h.lx, h.ly, hz, h.rx, h.ry, h.rz⟩

theorem Box.bisect_inside {a : Axis} (h : 1 < b.width a) :
    (b.bisect a).1.Inside b ∧ (b.bisect a).2.Inside b := by
  cases a <;> simp only [width] at h <;> constructor <;> constructor <;>
    first | exact le_rfl | (simp only [bisect]; omega)

/-! ## From acceptance to a covering leaf -/

/-- A path follows the actual first-longest splits after tightening. Empty
boxes cannot be the endpoint of a path witnessing coverage of a point. -/
inductive Reaches : ℕ → Box → Box → Reason → Prop where
  | stop {fuel : ℕ} {raw : Box} {r : Reason}
      (test : raw.tighten.classify = .stop r) :
      Reaches fuel raw raw.tighten r
  | split {n : ℕ} {raw child leaf : Box} {r : Reason}
      (test : raw.tighten.classify = .split)
      (wide : 1 < raw.tighten.width raw.tighten.longest)
      (side : child = (raw.tighten.bisect raw.tighten.longest).1 ∨
              child = (raw.tighten.bisect raw.tighten.longest).2)
      (tail : Reaches n child leaf r) :
      Reaches (n + 1) raw leaf r

variable {fuel : ℕ} {leaf : Box} {r : Reason}

theorem Reaches.spec (path : Reaches fuel b leaf r) :
    leaf.Inside b ∧ leaf.Ordered ∧ leaf.classify = .stop r ∧ leaf.Passes r := by
  induction path with
  | @stop fuel raw r test =>
    have hs := raw.tighten.classify_spec
    rw [test] at hs
    exact ⟨raw.tighten_inside, raw.tighten_ordered, test, hs⟩
  | @split n raw child leaf r _ wide side _ ih =>
    have kids := Box.bisect_inside wide
    have hc : child.Inside raw.tighten := by
      rcases side with h | h
      · exact h.symm ▸ kids.1
      · exact h.symm ▸ kids.2
    exact ⟨ih.1.trans (hc.trans raw.tighten_inside), ih.2⟩

/-- Inversion of the split branch. Both recursive calls must have succeeded. -/
theorem visit_split {n : ℕ} (hs : b.tighten.classify = .split)
    (ok : (visit (n + 1) b).isSome = true) :
    1 < b.tighten.width b.tighten.longest ∧
    (visit n (b.tighten.bisect b.tighten.longest).1).isSome = true ∧
    (visit n (b.tighten.bisect b.tighten.longest).2).isSome = true := by
  rw [visit] at ok
  by_cases hw : 1 < b.tighten.width b.tighten.longest
  · refine ⟨hw, ?_⟩
    cases hl : visit n (b.tighten.bisect b.tighten.longest).1 <;>
      cases hr : visit n (b.tighten.bisect b.tighten.longest).2 <;>
      simp [hs, guard, hw, hl, hr] at ok ⊢
  · simp [hs, guard, hw] at ok

theorem visit_reaches (ok : (visit fuel b).isSome = true)
    (hxy : x ≤ y) (hyz : y ≤ z) (h : b.Contains x y z) :
    ∃ t r, Reaches fuel b t r ∧ t.Contains x y z := by
  induction fuel using Nat.strong_induction_on generalizing b with
  | ind fuel ih =>
    have ht := h.tighten hxy hyz
    cases hs : b.tighten.classify with
    | reject =>
      rw [visit.eq_def] at ok
      simp [hs] at ok
    | empty =>
      have he := b.tighten.classify_spec
      rw [hs] at he
      exact (ht.not_empty he).elim
    | stop r => exact ⟨_, r, .stop hs, ht⟩
    | split =>
      cases fuel with
      | zero => simp [visit, hs] at ok
      | succ n =>
        obtain ⟨wide, hl, hr⟩ := visit_split hs ok
        rcases ht.bisect b.tighten.longest with hleft | hright
        · obtain ⟨t, r, path, hp⟩ := ih n (Nat.lt_succ_self n) hl hleft
          exact ⟨t, r, .split hs wide (.inl rfl) path, hp⟩
        · obtain ⟨t, r, path, hp⟩ := ih n (Nat.lt_succ_self n) hr hright
          exact ⟨t, r, .split hs wide (.inr rfl) path, hp⟩

/-- Generic reduction for any initial box and depth budget. -/
theorem visit_covers (ok : (visit fuel b).isSome = true)
    (hxy : x ≤ y) (hyz : y ≤ z) (h : b.Contains x y z) :
    ∃ t r, Reaches fuel b t r ∧ t.Contains x y z ∧
      t.Inside b ∧ t.Ordered ∧ t.classify = .stop r ∧ t.Passes r := by
  obtain ⟨t, r, path, hp⟩ := visit_reaches ok hxy hyz h
  exact ⟨t, r, path, hp, path.spec⟩

/-- Section 6 for an ordered triple already scaled by `M`. -/
theorem check_covers (ok : check = true) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : initial.Contains x y z) :
    ∃ t r, Reaches 29 initial t r ∧ t.Contains x y z ∧
      t.Inside initial ∧ t.Ordered ∧ t.classify = .stop r ∧ t.Passes r :=
  visit_covers (fuel := 29) ok hxy hyz h

/-! ## Entry from unscaled coordinates -/

/-- If `1/2 ≤ x ≤ y ≤ z ≤ x + y` and `4xy - (x + y - z)² ≤ 4/3`,
the triple scaled by `M` lies in the initial box. -/
theorem initial_contains (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ x + y) (hD : 4 * x * y - (x + y - z) ^ 2 ≤ 4 / 3) :
    initial.Contains (M * x) (M * y) (M * z) := by
  have hd : 4 * x * y - x ^ 2 ≤ 4 / 3 := by
    have h := mul_self_le_mul_self (sub_nonneg.mpr hz) (show x + y - z ≤ x by linarith)
    nlinarith
  have hu : x ≤ 2 / 3 := by
    by_contra! h
    have h₁ := mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hxy)
    have h₂ := mul_pos (sub_pos.mpr h) (show 0 < x + 2 / 3 by linarith)
    nlinarith
  have hv : y ≤ 19 / 24 := by
    have h := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 4 * y - x - 1 / 2 by linarith)
    nlinarith
  constructor <;> norm_num [initial, M] <;> linarith

/-- The finite computation enters only through `ok`. The output records
the tested box, the path leading to it and the arithmetic test it passes. -/
theorem section6 (ok : check = true)
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (hD : 4 * x * y - (x + y - z) ^ 2 ≤ 4 / 3) :
    ∃ t r, Reaches 29 initial t r ∧ t.Contains (M * x) (M * y) (M * z) ∧
      t.Inside initial ∧ t.Ordered ∧ t.classify = .stop r ∧ t.Passes r := by
  have hm : (0 : ℝ) ≤ M := by norm_num [M]
  exact check_covers ok (mul_le_mul_of_nonneg_left hxy hm)
    (mul_le_mul_of_nonneg_left hyz hm) (initial_contains hx hxy hyz hz hD)

/-! ## Reading the determinant and retained boxes in real coordinates -/

/-- The extended determinant on ordered coordinates, also outside the
triangle inequality. The two integer corners can lie outside that inequality. -/
def J (x y z : ℝ) : ℝ := 4 * x * y - (max 0 (x + y - z)) ^ 2

theorem det_cast (p : Triple) : (det p : ℝ) = J p.x p.y p.z := by
  simp [det, sq, J, pow_two, Int.cast_max]

/-- Compare two ordered triples directly. The change in the squared
positive part is bounded using the sum of its two endpoint values. -/
theorem J_mono {X Y Z : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z) (hXY : X ≤ Y) (hYZ : Y ≤ Z)
    (hxX : x ≤ X) (hyY : y ≤ Y) (hzZ : z ≤ Z) : J x y z ≤ J X Y Z := by
  let s := max 0 (x + y - z)
  let t := max 0 (X + Y - Z)
  have hs : 0 ≤ s := le_max_left _ _
  have ht : 0 ≤ t := le_max_left _ _
  have hsx : s ≤ x := max_le hx (by linarith)
  have htX : t ≤ X := max_le (hx.trans hxX) (by linarith)
  have hd : t - s ≤ (X - x) + (Y - y) := by
    have h : x + y - z ≤ s := le_max_right _ _
    apply sub_le_iff_le_add.mpr
    exact max_le (by linarith) (by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hd (add_nonneg ht hs)
  have h₂ := mul_le_mul_of_nonneg_left (show t + s ≤ 2 * (Y + y) by linarith)
    (sub_nonneg.mpr hxX)
  have h₃ := mul_le_mul_of_nonneg_left (show t + s ≤ 2 * (X + x) by linarith)
    (sub_nonneg.mpr hyY)
  change 4 * x * y - s ^ 2 ≤ 4 * X * Y - t ^ 2
  nlinarith only [h₁, h₂, h₃]

theorem Box.Contains.det_bounds (h : b.Contains x y z) (ho : b.Ordered)
    (h₀ : 0 ≤ b.lo.x) (hxy : x ≤ y) (hyz : y ≤ z) :
    (det b.lo : ℝ) ≤ J x y z ∧ J x y z ≤ (det b.hi : ℝ) := by
  have hn : (0 : ℝ) ≤ b.lo.x := by exact_mod_cast h₀
  rw [det_cast, det_cast]
  exact ⟨J_mono hn (by exact_mod_cast ho.lxy) (by exact_mod_cast ho.lyz)
    hxy hyz h.lx h.ly h.lz,
    J_mono (hn.trans h.lx) hxy hyz (by exact_mod_cast ho.rxy)
      (by exact_mod_cast ho.ryz) h.rx h.ry h.rz⟩

theorem Box.Contains.scaled_det_bounds (h : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (ho : b.Ordered)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y) :
    (det b.lo : ℝ) ≤ S * (4 * x * y - (x + y - z) ^ 2) ∧
    S * (4 * x * y - (x + y - z) ^ 2) ≤ (det b.hi : ℝ) := by
  have h₀ : 0 ≤ b.lo.x := le_trans (by norm_num [initial, M]) hi.lx
  have hm : (0 : ℝ) ≤ M := by norm_num [M]
  have hJ : J (M * x) (M * y) (M * z) = S * (4 * x * y - (x + y - z) ^ 2) := by
    have hpos : 0 ≤ (M : ℝ) * x + M * y - M * z := by
      rw [← mul_add, ← mul_sub]
      exact mul_nonneg hm (sub_nonneg.mpr hz)
    unfold J
    rw [max_eq_right hpos, S, Int.cast_mul]
    ring
  rw [← hJ]
  exact h.det_bounds ho h₀ (mul_le_mul_of_nonneg_left hxy hm)
    (mul_le_mul_of_nonneg_left hyz hm)

theorem Box.Contains.not_badDet (h : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (ho : b.Ordered)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (hmin : 1 ≤ 4 * x * y - (x + y - z) ^ 2)
    (hmax : 4 * x * y - (x + y - z) ^ 2 ≤ 4 / 3) : ¬b.BadDet := by
  have hs : (0 : ℝ) ≤ S := by norm_num [S, M]
  obtain ⟨hl, hr⟩ := h.scaled_det_bounds hi ho hxy hyz hz
  have h₁ : (S : ℝ) ≤ det b.hi := by
    linarith only [hr, mul_le_mul_of_nonneg_left hmin hs]
  have h₂ : (3 : ℝ) * det b.lo ≤ 4 * S := by
    linarith only [hl, mul_le_mul_of_nonneg_left hmax hs]
  exact not_or.mpr ⟨not_lt.mpr (by exact_mod_cast h₁), not_lt.mpr (by exact_mod_cast h₂)⟩

theorem Box.Contains.triangular_bounds (h : b.Contains (M * x) (M * y) (M * z))
    (ht : b.Triangular) : 2 / 3 - 1 / 1000 ≤ x ∧ z ≤ 2 / 3 + 1 / 1000 := by
  have hl : (2 : ℝ) * M - 3000000 ≤ 3 * b.lo.x := by exact_mod_cast ht.1
  have hr : (3 : ℝ) * b.hi.z ≤ 2 * M + 3000000 := by exact_mod_cast ht.2
  have lx := h.lx
  have rz := h.rz
  norm_num [M] at hl hr lx rz
  constructor <;> linarith

theorem Box.Contains.square_bounds (h : b.Contains (M * x) (M * y) (M * z))
    (hs : b.Square) : y ≤ 52 / 100 ∧ 15 / 16 ≤ z := by
  have hr : (b.hi.y : ℝ) ≤ 520000000 := by exact_mod_cast hs.1
  have hl : (937500000 : ℝ) ≤ b.lo.z := by exact_mod_cast hs.2
  have ry := h.ry
  have lz := h.lz
  norm_num [M] at ry lz
  constructor <;> linarith

/-- Common arithmetic step for the three gain tests. The input `hgain`
is the lower estimate supplied by the particular analytic comparison. -/
theorem Box.Contains.not_excludes (h : b.Contains (M * x) (M * y) (M * z))
    (hi : b.Inside initial) (ho : b.Ordered)
    (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    {u : ℝ} (hu : u ≤ 1) (hD : u ^ 2 * (4 * x * y - (x + y - z) ^ 2) = 1)
    {g : ℤ} (hg : 0 ≤ g) (hgain : ((Pi / 4 + g : ℤ) : ℝ) ≤ M * u) :
    ¬b.Excludes g := by
  let U := Pi / 4 + g
  let D := 4 * x * y - (x + y - z) ^ 2
  have hm : (0 : ℝ) ≤ M := by norm_num [M]
  have hs : (0 : ℝ) ≤ S := by norm_num [S, M]
  have h₀ : (0 : ℝ) ≤ U := by
    have hU : 0 ≤ U := by unfold U Pi; omega
    exact_mod_cast hU
  have h₁ : (U : ℝ) ≤ M := hgain.trans (mul_le_of_le_one_right hm hu)
  have hd : 0 ≤ D := by
    by_contra! hd
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hd.le
    change u ^ 2 * D = 1 at hD
    linarith only [hn, hD]
  have hlow : (det b.lo : ℝ) ≤ S * D :=
    (h.scaled_det_bounds hi ho hxy hyz hz).1
  have hpow : (U : ℝ) ^ 2 ≤ (M * u) ^ 2 := by
    rw [pow_two, pow_two]
    exact mul_self_le_mul_self h₀ hgain
  have h₂ : (U : ℝ) ^ 2 * det b.lo ≤ (S : ℝ) ^ 2 := calc
    _ ≤ (U : ℝ) ^ 2 * (S * D) := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
    _ ≤ (M * u) ^ 2 * (S * D) := mul_le_mul_of_nonneg_right hpow (mul_nonneg hs hd)
    _ = (S : ℝ) ^ 2 * (u ^ 2 * D) := by rw [S, Int.cast_mul]; ring
    _ = (S : ℝ) ^ 2 := by rw [show u ^ 2 * D = 1 from hD, mul_one]
  rw [pow_two, pow_two] at h₂
  change ¬(U > M ∨ U * U * det b.lo > S * S)
  exact not_or.mpr ⟨not_lt.mpr (by exact_mod_cast h₁), not_lt.mpr (by exact_mod_cast h₂)⟩

end Layers.Integer
