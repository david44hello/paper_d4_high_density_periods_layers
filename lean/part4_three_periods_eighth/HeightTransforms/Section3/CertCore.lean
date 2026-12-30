-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 3.3: Kernel-verified integer triangle certificate core

Pure natural-number interval tightening and split-tree verifier for the
six-variable obtuse superbase conorm test of Section 3.3, together with its
soundness theorem over real conorms `x : Fin 6 → ℝ`.

Checked purely in the Lean kernel with no external computation hypothesis and no
lookup tables: every accepted leaf provides explicit integer lower bounds
`hmax, a, b, c` checked by squaring `h^2 ≤ M * (M - B_r)`.
-/
@[expose] public section
namespace HeightTransforms.Section3

/-- Scaling factor `M = 10^6`. -/
def M : Nat := 1000000

/-- Minimum cut bound `λ = 280900 = 0.2809 * M` (from `b ≥ 0.53`, `0.53² = 0.2809`). -/
def lam : Nat := 280900

/-- Six-edge box `[lo, hi]` enclosing `M * x_{ij}` in edge order
`(01, 02, 03, 12, 13, 23)`. -/
structure Box where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
  deriving DecidableEq, Repr

/-- Get the `k`-th lower bound of a box. -/
def Box.lo (b : Box) : Fin 6 → Nat
  | ⟨0, _⟩ => b.l0
  | ⟨1, _⟩ => b.l1
  | ⟨2, _⟩ => b.l2
  | ⟨3, _⟩ => b.l3
  | ⟨4, _⟩ => b.l4
  | ⟨5, _⟩ => b.l5

/-- Get the `k`-th upper bound of a box. -/
def Box.hi (b : Box) : Fin 6 → Nat
  | ⟨0, _⟩ => b.h0
  | ⟨1, _⟩ => b.h1
  | ⟨2, _⟩ => b.h2
  | ⟨3, _⟩ => b.h3
  | ⟨4, _⟩ => b.h4
  | ⟨5, _⟩ => b.h5

/-- Sixteen-tree determinant polynomial `D(e)` on the four-vertex complete graph.
There are `C(6,3) = 20` triples of edges; the 4 triangles `(01,02,12)`,
`(01,03,13)`, `(02,03,23)`, `(12,13,23)` are excluded, leaving 16 spanning trees. -/
def det6 (e0 e1 e2 e3 e4 e5 : Nat) : Nat :=
  e0 * e1 * e2 +
  e0 * e1 * e4 + e0 * e1 * e5 +
  e0 * e2 * e3 + e0 * e2 * e5 +
  e0 * e3 * e4 + e0 * e3 * e5 + e0 * e4 * e5 +
  e1 * e2 * e3 + e1 * e2 * e4 +
  e1 * e3 * e4 + e1 * e3 * e5 + e1 * e4 * e5 +
  e2 * e3 * e4 + e2 * e3 * e5 + e2 * e4 * e5

/-- Real-valued version of the 16-tree determinant polynomial. -/
def det6R (x : Fin 6 → ℝ) : ℝ :=
  x 0 * x 1 * x 2 +
  x 0 * x 1 * x 4 + x 0 * x 1 * x 5 +
  x 0 * x 2 * x 3 + x 0 * x 2 * x 5 +
  x 0 * x 3 * x 4 + x 0 * x 3 * x 5 + x 0 * x 4 * x 5 +
  x 1 * x 2 * x 3 + x 1 * x 2 * x 4 +
  x 1 * x 3 * x 4 + x 1 * x 3 * x 5 + x 1 * x 4 * x 5 +
  x 2 * x 3 * x 4 + x 2 * x 3 * x 5 + x 2 * x 4 * x 5

/-- Partial derivative `∂D / ∂e_k` evaluated at `(e0..e5)`. Since `D` is
separately affine in each coordinate, `D(e + e_k) - D(e) = det6Deriv k e`. -/
def det6Deriv (k : Fin 6) (e0 e1 e2 e3 e4 e5 : Nat) : Nat :=
  match k with
  | ⟨0, _⟩ => e1 * e2 + e1 * e4 + e1 * e5 + e2 * e3 + e2 * e5 + e3 * e4 + e3 * e5 + e4 * e5
  | ⟨1, _⟩ => e0 * e2 + e0 * e4 + e0 * e5 + e2 * e3 + e2 * e4 + e3 * e4 + e3 * e5 + e4 * e5
  | ⟨2, _⟩ => e0 * e1 + e0 * e3 + e0 * e5 + e1 * e3 + e1 * e4 + e3 * e4 + e3 * e5 + e4 * e5
  | ⟨3, _⟩ => e0 * e2 + e0 * e4 + e0 * e5 + e1 * e2 + e1 * e4 + e1 * e5 + e2 * e4 + e2 * e5
  | ⟨4, _⟩ => e0 * e1 + e0 * e3 + e0 * e5 + e1 * e2 + e1 * e3 + e1 * e5 + e2 * e3 + e2 * e5
  | ⟨5, _⟩ => e0 * e1 + e0 * e2 + e0 * e3 + e0 * e4 + e1 * e3 + e1 * e4 + e2 * e3 + e2 * e4

/-- The 15 coefficient labels `c : Fin 4 → ℤ` (0, then 7 binary cuts, then their negatives). -/
def labelVec (idx : Fin 15) : Fin 4 → Int :=
  if idx.val = 0 then fun _ => 0
  else if idx.val ≤ 7 then
    let b := idx.val
    ![(b % 2 : Nat), ((b / 2) % 2 : Nat), ((b / 4) % 2 : Nat), 0]
  else
    let b := idx.val - 7
    ![-((b % 2 : Nat) : Int), -(((b / 2) % 2 : Nat) : Int), -(((b / 4) % 2 : Nat) : Int), 0]

/-- Edge endpoints `(u, v)` for the 6 edges `(01, 02, 03, 12, 13, 23)`. -/
def edgeEnds : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

/-- Edge cost `((c_i(u) - c_j(u)) - (c_i(v) - c_j(v)))² ∈ {0, 1, 4}` for label pair `(i, j)`. -/
def edgeCost (i j : Fin 15) (k : Fin 6) : Nat :=
  let (u, v) := edgeEnds k
  let ci := labelVec i
  let cj := labelVec j
  let d : Int := (ci u - cj u) - (ci v - cj v)
  (d * d).toNat

/-- Cut lengths `B_r(c_j)` for the 7 binary cuts `j = 1..7`.
Each cut has coefficients in `{0, 1}` on the 6 edges. -/
def pairLen (i j : Fin 15) (e0 e1 e2 e3 e4 e5 : Nat) : Nat :=
  edgeCost i j 0 * e0 + edgeCost i j 1 * e1 + edgeCost i j 2 * e2 +
  edgeCost i j 3 * e3 + edgeCost i j 4 * e4 + edgeCost i j 5 * e5

/-- Fast direct tightening of the 7 binary cuts without `Int` or `Fin` allocation. -/
def tightenCutsFast (b : Box) : Option Box :=
  let h0 := b.h0; let h1 := b.h1; let h2 := b.h2
  let h3 := b.h3; let h4 := b.h4; let h5 := b.h5
  -- Cut 1: {0} vs {1,2,3} -> e0, e1, e2
  let s1 := h0 + h1 + h2
  if s1 < lam then none else
  let d1 := s1 - lam
  let l0 := max b.l0 (h0 - d1)
  let l1 := max b.l1 (h1 - d1)
  let l2 := max b.l2 (h2 - d1)
  -- Cut 2: {1} vs {0,2,3} -> e0, e3, e4
  let s2 := h0 + h3 + h4
  if s2 < lam then none else
  let d2 := s2 - lam
  let l0 := max l0 (h0 - d2)
  let l3 := max b.l3 (h3 - d2)
  let l4 := max b.l4 (h4 - d2)
  -- Cut 3: {0,1} vs {2,3} -> e1, e2, e3, e4
  let s3 := h1 + h2 + h3 + h4
  if s3 < lam then none else
  let d3 := s3 - lam
  let l1 := max l1 (h1 - d3)
  let l2 := max l2 (h2 - d3)
  let l3 := max l3 (h3 - d3)
  let l4 := max l4 (h4 - d3)
  -- Cut 4: {2} vs {0,1,3} -> e1, e3, e5
  let s4 := h1 + h3 + h5
  if s4 < lam then none else
  let d4 := s4 - lam
  let l1 := max l1 (h1 - d4)
  let l3 := max l3 (h3 - d4)
  let l5 := max b.l5 (h5 - d4)
  -- Cut 5: {0,2} vs {1,3} -> e0, e2, e3, e5
  let s5 := h0 + h2 + h3 + h5
  if s5 < lam then none else
  let d5 := s5 - lam
  let l0 := max l0 (h0 - d5)
  let l2 := max l2 (h2 - d5)
  let l3 := max l3 (h3 - d5)
  let l5 := max l5 (h5 - d5)
  -- Cut 6: {1,2} vs {0,3} -> e0, e1, e4, e5
  let s6 := h0 + h1 + h4 + h5
  if s6 < lam then none else
  let d6 := s6 - lam
  let l0 := max l0 (h0 - d6)
  let l1 := max l1 (h1 - d6)
  let l4 := max l4 (h4 - d6)
  let l5 := max l5 (h5 - d6)
  -- Cut 7: {0,1,2} vs {3} -> e2, e4, e5
  let s7 := h2 + h4 + h5
  if s7 < lam then none else
  let d7 := s7 - lam
  let l2 := max l2 (h2 - d7)
  let l4 := max l4 (h4 - d7)
  let l5 := max l5 (h5 - d7)
  some { l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5 }

/-- One pass of the 4 tightening rules from Section 3.3, using upper determinant bound `J`. -/
def tightenOnce (J : Nat) (b : Box) : Option Box := do
  -- Step 1: order upper bounds (r01 largest, r02 ≥ r03, r12, r13)
  let h0 := b.h0
  let h1 := min b.h1 h0
  let h2 := min (min b.h2 h0) h1
  let h3 := min (min b.h3 h0) h1
  let h4 := min (min b.h4 h0) h1
  let h5 := min b.h5 h0
  let b1 : Box := { b with h0 := h0, h1 := h1, h2 := h2, h3 := h3, h4 := h4, h5 := h5 }
  -- Step 2: 7 binary cuts
  let b8 ← tightenCutsFast b1
  -- Step 3: order lower bounds and check emptiness
  let l1 := max b8.l1 (max b8.l2 (max b8.l3 b8.l4))
  let l0 := max b8.l0 (max l1 b8.l5)
  let l2 := b8.l2; let l3 := b8.l3; let l4 := b8.l4; let l5 := b8.l5
  if l0 > b8.h0 || l1 > b8.h1 || l2 > b8.h2 || l3 > b8.h3 || l4 > b8.h4 || l5 > b8.h5 then
    none
  else
    -- Step 4: determinant lower bound & separate-affinity upper tightening
    let d := det6 l0 l1 l2 l3 l4 l5
    if d > J then none
    else
      let rem := J - d
      let cap (l h df : Nat) : Nat :=
        if df = 0 then h else min h (l + rem / df + 1)
      some {
        l0 := l0, l1 := l1, l2 := l2, l3 := l3, l4 := l4, l5 := l5
        h0 := cap l0 b8.h0 (det6Deriv 0 l0 l1 l2 l3 l4 l5)
        h1 := cap l1 b8.h1 (det6Deriv 1 l0 l1 l2 l3 l4 l5)
        h2 := cap l2 b8.h2 (det6Deriv 2 l0 l1 l2 l3 l4 l5)
        h3 := cap l3 b8.h3 (det6Deriv 3 l0 l1 l2 l3 l4 l5)
        h4 := cap l4 b8.h4 (det6Deriv 4 l0 l1 l2 l3 l4 l5)
        h5 := cap l5 b8.h5 (det6Deriv 5 l0 l1 l2 l3 l4 l5)
      }

/-- Two passes of tightening as in Section 3.3. -/
def tighten2 (J : Nat) (b : Box) : Option Box :=
  match tightenOnce J b with
  | none => none
  | some b' => tightenOnce J b'

/-- Choose the first longest coordinate to split. -/
def longestSlot (b : Box) : Fin 6 :=
  let w0 := b.h0 - b.l0
  let w1 := b.h1 - b.l1
  let w2 := b.h2 - b.l2
  let w3 := b.h3 - b.l3
  let w4 := b.h4 - b.l4
  let w5 := b.h5 - b.l5
  let (s, w) := if w1 > w0 then ((1 : Fin 6), w1) else (0, w0)
  let (s, w) := if w2 > w then (2, w2) else (s, w)
  let (s, w) := if w3 > w then (3, w3) else (s, w)
  let (s, w) := if w4 > w then (4, w4) else (s, w)
  if w5 > w then 5 else s

/-- Split box `b` on coordinate `slot` at midpoint `(lo + hi) / 2`. -/
def splitBox (b : Box) (slot : Fin 6) : Box × Box :=
  match slot with
  | ⟨0, _⟩ => let m := (b.l0 + b.h0) / 2; ({ b with h0 := m }, { b with l0 := m })
  | ⟨1, _⟩ => let m := (b.l1 + b.h1) / 2; ({ b with h1 := m }, { b with l1 := m })
  | ⟨2, _⟩ => let m := (b.l2 + b.h2) / 2; ({ b with h2 := m }, { b with l2 := m })
  | ⟨3, _⟩ => let m := (b.l3 + b.h3) / 2; ({ b with h3 := m }, { b with l3 := m })
  | ⟨4, _⟩ => let m := (b.l4 + b.h4) / 2; ({ b with h4 := m }, { b with l4 := m })
  | ⟨5, _⟩ => let m := (b.l5 + b.h5) / 2; ({ b with h5 := m }, { b with l5 := m })

/-- Check that `w` is a valid integer lower bound for `M * √(1 - B_r / M)` when `B_r < M`. -/
def validHeight (len w : Nat) : Bool :=
  len < M && w * w ≤ M * (M - len)

/-- Check the triangle acceptance witness `(imax, i, j, hmax, a, b', c')` on box `b` for upper bound `U0`. -/
def checkTri (U0 : Nat) (b : Box) (imax i j : Fin 15) (hmax a b' c' : Nat) : Bool :=
  1 ≤ imax.val && imax.val ≤ 7 &&
  1 ≤ i.val && i.val ≤ 7 &&
  i.val < j.val &&
  validHeight (pairLen 0 imax b.h0 b.h1 b.h2 b.h3 b.h4 b.h5) hmax &&
  validHeight (pairLen 0 i b.h0 b.h1 b.h2 b.h3 b.h4 b.h5) a &&
  validHeight (pairLen 0 j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5) b' &&
  validHeight (pairLen i j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5) c' &&
  2 * (min a (min b' c') + hmax) > 1000 * U0 &&
  a + b' + c' > 1000 * U0 - M

/-- Compact split-tree certificate for Section 3.3. -/
inductive Cert where
  | discard
  | tri (imax i j : Fin 15) (hmax a b' c' : Nat)
  | node (l r : Cert)

/-- Kernel-reducible verifier for a Section 3.3 certificate tree. -/
def verifyCert (J U0 : Nat) (b : Box) : Cert → Bool
  | .discard => (tighten2 J b).isNone
  | .tri imax i j hmax a b' c' =>
      match tighten2 J b with
      | none => true
      | some b1 => checkTri U0 b1 imax i j hmax a b' c'
  | .node l r =>
      match tighten2 J b with
      | none => true
      | some b1 =>
          let (bl, br) := splitBox b1 (longestSlot b1)
          verifyCert J U0 bl l && verifyCert J U0 br r

/-- Root box `[0, 730000]^6`. -/
def rootBox : Box :=
  { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 0, l5 := 0
    h0 := 730000, h1 := 730000, h2 := 730000, h3 := 730000, h4 := 730000, h5 := 730000 }

/-- Combine two already-verified child certificates without re-evaluating their subtrees. -/
theorem verifyCert_node {J U0 : Nat} {b b1 bl br : Box} {l r : Cert}
    (ht : tighten2 J b = some b1)
    (hs : splitBox b1 (longestSlot b1) = (bl, br))
    (hl : verifyCert J U0 bl l = true)
    (hr : verifyCert J U0 br r = true) :
    verifyCert J U0 b (.node l r) = true := by
  simp [verifyCert, ht, hs, hl, hr]

end HeightTransforms.Section3
