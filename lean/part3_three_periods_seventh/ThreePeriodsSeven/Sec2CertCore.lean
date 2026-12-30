-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

/-!
# Section 2.2: Pure-Nat certificate checker and soundness proof for Eq. (1)
Version 1.00. Zero-division, zero-Int, zero-permutation certificate verifier
for the 6-variable obtuse-superbase exclusion in Section 2.2.
-/
@[expose] public section
namespace ThreePeriodsSeven.CertCore

/-- Fixed integer scale `M = 10^6`. -/
def M : Nat := 1000000

/-- Knapsack multiplier scale `K_mu = M^2 = 10^12`. -/
def Kmu : Nat := 1000000000000

@[inline] def nmin (a b : Nat) : Nat := if Nat.ble a b then a else b
@[inline] def nmax (a b : Nat) : Nat := if Nat.ble a b then b else a
@[inline] def nlt (a b : Nat) : Bool := Nat.ble (Nat.succ a) b
@[inline] def ndiffSq (a b : Nat) : Nat :=
  let d := if Nat.ble a b then Nat.sub b a else Nat.sub a b
  Nat.mul d d

/-- Integer box enclosing `M * x_e` for `e = 0..5`. -/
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

def Box.getLo (b : Box) : Nat → Nat
  | 0 => b.l0 | 1 => b.l1 | 2 => b.l2 | 3 => b.l3 | 4 => b.l4 | _ => b.l5

def Box.getHi (b : Box) : Nat → Nat
  | 0 => b.h0 | 1 => b.h1 | 2 => b.h2 | 3 => b.h3 | 4 => b.h4 | _ => b.h5

def Box.setLo (b : Box) (e v : Nat) : Box :=
  match e with
  | 0 => ⟨v,b.l1,b.l2,b.l3,b.l4,b.l5,b.h0,b.h1,b.h2,b.h3,b.h4,b.h5⟩
  | 1 => ⟨b.l0,v,b.l2,b.l3,b.l4,b.l5,b.h0,b.h1,b.h2,b.h3,b.h4,b.h5⟩
  | 2 => ⟨b.l0,b.l1,v,b.l3,b.l4,b.l5,b.h0,b.h1,b.h2,b.h3,b.h4,b.h5⟩
  | 3 => ⟨b.l0,b.l1,b.l2,v,b.l4,b.l5,b.h0,b.h1,b.h2,b.h3,b.h4,b.h5⟩
  | 4 => ⟨b.l0,b.l1,b.l2,b.l3,v,b.l5,b.h0,b.h1,b.h2,b.h3,b.h4,b.h5⟩
  | _ => ⟨b.l0,b.l1,b.l2,b.l3,b.l4,v,b.h0,b.h1,b.h2,b.h3,b.h4,b.h5⟩

def Box.setHi (b : Box) (e v : Nat) : Box :=
  match e with
  | 0 => ⟨b.l0,b.l1,b.l2,b.l3,b.l4,b.l5,v,b.h1,b.h2,b.h3,b.h4,b.h5⟩
  | 1 => ⟨b.l0,b.l1,b.l2,b.l3,b.l4,b.l5,b.h0,v,b.h2,b.h3,b.h4,b.h5⟩
  | 2 => ⟨b.l0,b.l1,b.l2,b.l3,b.l4,b.l5,b.h0,b.h1,v,b.h3,b.h4,b.h5⟩
  | 3 => ⟨b.l0,b.l1,b.l2,b.l3,b.l4,b.l5,b.h0,b.h1,b.h2,v,b.h4,b.h5⟩
  | 4 => ⟨b.l0,b.l1,b.l2,b.l3,b.l4,b.l5,b.h0,b.h1,b.h2,b.h3,v,b.h5⟩
  | _ => ⟨b.l0,b.l1,b.l2,b.l3,b.l4,b.l5,b.h0,b.h1,b.h2,b.h3,b.h4,v⟩

/-- Exact 16-tree determinant polynomial in `Nat`. -/
def detExact (x0 x1 x2 x3 x4 x5 : Nat) : Nat :=
  x0*(x1*(x2+x4+x5) + x2*(x3+x5) + x3*(x4+x5) + x4*x5) +
  x1*(x2*(x3+x4) + x3*(x4+x5) + x4*x5) +
  x2*(x3*(x4+x5) + x4*x5)

def det0 (x1 x2 x3 x4 x5 : Nat) : Nat := x1*(x2+x4+x5) + x2*(x3+x5) + x3*(x4+x5) + x4*x5
def det1 (x0 x2 x3 x4 x5 : Nat) : Nat := x0*(x2+x4+x5) + x2*(x3+x4) + x3*(x4+x5) + x4*x5
def det2 (x0 x1 x3 x4 x5 : Nat) : Nat := x0*(x1+x3+x5) + x1*(x3+x4) + x3*(x4+x5) + x4*x5
def det3 (x0 x1 x2 x4 x5 : Nat) : Nat := x0*(x2+x4+x5) + x1*(x2+x4+x5) + x2*(x4+x5)
def det4 (x0 x1 x2 x3 x5 : Nat) : Nat := x0*(x1+x3+x5) + x1*(x2+x3+x5) + x2*(x3+x5)
def det5 (x0 x1 x2 x3 x4 : Nat) : Nat := x0*(x1+x2+x3+x4) + x1*(x3+x4) + x2*(x3+x4)

/-- Cut sum for binary label `j ∈ {1..7}` (matching `001..111`). -/
def cutVal (j x0 x1 x2 x3 x4 x5 : Nat) : Nat :=
  match j with
  | 1 => x0 + x1 + x2
  | 2 => x0 + x3 + x4
  | 3 => x1 + x2 + x3 + x4
  | 4 => x1 + x3 + x5
  | 5 => x0 + x2 + x3 + x5
  | 6 => x0 + x1 + x4 + x5
  | _ => x2 + x4 + x5

def cutHasEdge (j e : Nat) : Bool :=
  match j, e with
  | 1, 0 | 1, 1 | 1, 2 => true
  | 2, 0 | 2, 3 | 2, 4 => true
  | 3, 1 | 3, 2 | 3, 3 | 3, 4 => true
  | 4, 1 | 4, 3 | 4, 5 => true
  | 5, 0 | 5, 2 | 5, 3 | 5, 5 => true
  | 6, 0 | 6, 1 | 6, 4 | 6, 5 => true
  | 7, 2 | 7, 4 | 7, 5 => true
  | _, _ => false

/-- Shifted label coordinates in `{0, 1, 2}` (actual integer coordinate = `val - 1`). -/
def labCoord : Nat → Nat × Nat × Nat
  | 0 => (1, 1, 1)
  | 1 => (2, 1, 1)
  | 2 => (1, 2, 1)
  | 3 => (2, 2, 1)
  | 4 => (1, 1, 2)
  | 5 => (2, 1, 2)
  | 6 => (1, 2, 2)
  | 7 => (2, 2, 2)
  | 8 => (0, 1, 1)
  | 9 => (1, 0, 1)
  | 10 => (0, 0, 1)
  | 11 => (1, 1, 0)
  | 12 => (0, 1, 0)
  | 13 => (1, 0, 0)
  | _ => (0, 0, 0)

def pairCost (a b e : Nat) : Nat :=
  let (a0, a1, a2) := labCoord a
  let (b0, b1, b2) := labCoord b
  match e with
  | 0 => ndiffSq (a0 + b1) (b0 + a1)
  | 1 => ndiffSq (a0 + b2) (b0 + a2)
  | 2 => ndiffSq a0 b0
  | 3 => ndiffSq (a1 + b2) (b1 + a2)
  | 4 => ndiffSq a1 b1
  | _ => ndiffSq a2 b2

def pairDist (a b x0 x1 x2 x3 x4 x5 : Nat) : Nat :=
  pairCost a b 0 * x0 + pairCost a b 1 * x1 + pairCost a b 2 * x2 +
  pairCost a b 3 * x3 + pairCost a b 4 * x4 + pairCost a b 5 * x5

/-- One affine-width item: `(label, p_i, q0, q1, q2, q3, q4, q5)`. -/
structure AffItem where
  lab : Nat
  p : Nat
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat

/-- Certificate tree for excluding a box. -/
inductive Cert where
  | cut (j : Nat) : Cert
  | ord (e : Nat) : Cert
  | detHi : Cert
  | detLo : Cert
  | tightenOrd (sub : Cert) : Cert
  | cutLo (j e newLo : Nat) (sub : Cert) : Cert
  | detBoundHi (e newHi : Nat) (sub : Cert) : Cert
  | detBoundLo (e newLo : Nat) (sub : Cert) : Cert
  | split (e mid : Nat) (l r : Cert) : Cert
  | sampConst (ps : List (Nat × Nat)) : Cert
  | sampAff (items : List AffItem) (secs : List (Nat × Nat)) (mu : Nat) : Cert

def checkConstOne (b : Box) (la wa : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (lb, wb) :: rest =>
    if Nat.beq la lb then false else
    let k := pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5
    if nlt k M && Nat.ble ((wa + wb) * (wa + wb)) (4 * M * (M - k)) then
      checkConstOne b la wa rest
    else false

def checkConstPairs (b : Box) : List (Nat × Nat) → Bool
  | [] => true
  | (la, wa) :: rest =>
    if nlt la 15 && nlt 0 wa && Nat.ble wa M && checkConstOne b la wa rest then
      checkConstPairs b rest
    else false

def sumConstW : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + sumConstW rest

def checkAffOne (b : Box) (it : AffItem) :
    List AffItem → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], secs => some secs
  | it2 :: rest, (a_ij, b_ij) :: secs' =>
    if Nat.beq it.lab it2.lab then none else
    let s_lo := pairDist it.lab it2.lab b.l0 b.l1 b.l2 b.l3 b.l4 b.l5
    let s_hi := pairDist it.lab it2.lab b.h0 b.h1 b.h2 b.h3 b.h4 b.h5
    if nlt s_hi M &&
       Nat.ble (b_ij * s_hi) (M * a_ij) &&
       let v_lo := M * a_ij - b_ij * s_lo
       let v_hi := M * a_ij - b_ij * s_hi
       Nat.ble (v_lo * v_lo) (M * M * M * (M - s_lo)) &&
       Nat.ble (v_hi * v_hi) (M * M * M * (M - s_hi)) &&
       Nat.ble ((it.p + it2.p) * M + 2 * b_ij * s_lo) (2 * M * a_ij) &&
       Nat.ble (2 * b_ij * pairCost it.lab it2.lab 0) (it.q0 + it2.q0) &&
       Nat.ble (2 * b_ij * pairCost it.lab it2.lab 1) (it.q1 + it2.q1) &&
       Nat.ble (2 * b_ij * pairCost it.lab it2.lab 2) (it.q2 + it2.q2) &&
       Nat.ble (2 * b_ij * pairCost it.lab it2.lab 3) (it.q3 + it2.q3) &&
       Nat.ble (2 * b_ij * pairCost it.lab it2.lab 4) (it.q4 + it2.q4) &&
       Nat.ble (2 * b_ij * pairCost it.lab it2.lab 5) (it.q5 + it2.q5)
    then checkAffOne b it rest secs'
    else none
  | _ :: _, [] => none

def checkAffPairs (b : Box) (w0 w1 w2 w3 w4 w5 : Nat) :
    List AffItem → List (Nat × Nat) → Bool
  | [], [] => true
  | it :: rest, secs =>
    if nlt it.lab 15 && nlt 0 it.p && Nat.ble it.p M &&
       nlt (it.q0 * w0 + it.q1 * w1 + it.q2 * w2 + it.q3 * w3 + it.q4 * w4 + it.q5 * w5) (M * it.p)
    then
      match checkAffOne b it rest secs with
      | none => false
      | some secs' => checkAffPairs b w0 w1 w2 w3 w4 w5 rest secs'
    else false
  | _, _ => false

def sumAffP : List AffItem → Nat
  | [] => 0 | it :: r => it.p + sumAffP r

def sumAffQ (e : Nat) : List AffItem → Nat
  | [] => 0
  | it :: r =>
    (match e with | 0 => it.q0 | 1 => it.q1 | 2 => it.q2 | 3 => it.q3 | 4 => it.q4 | _ => it.q5) +
    sumAffQ e r

def checkAffLeaf (U0 Jmax : Nat) (b : Box) (items : List AffItem)
    (secs : List (Nat × Nat)) (mu : Nat) : Bool :=
  if nlt b.h0 b.l0 || nlt b.h1 b.l1 || nlt b.h2 b.l2 ||
     nlt b.h3 b.l3 || nlt b.h4 b.l4 || nlt b.h5 b.l5 then true
  else
  let w0 := b.h0 - b.l0; let w1 := b.h1 - b.l1; let w2 := b.h2 - b.l2
  let w3 := b.h3 - b.l3; let w4 := b.h4 - b.l4; let w5 := b.h5 - b.l5
  let Ptot := sumAffP items
  if !nlt U0 Ptot then false else
  if !checkAffPairs b w0 w1 w2 w3 w4 w5 items secs then false else
  let dl := detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5
  if nlt Jmax dl then true else
  let d0 := det0 b.l1 b.l2 b.l3 b.l4 b.l5
  let d1 := det1 b.l0 b.l2 b.l3 b.l4 b.l5
  let d2 := det2 b.l0 b.l1 b.l3 b.l4 b.l5
  let d3 := det3 b.l0 b.l1 b.l2 b.l4 b.l5
  let d4 := det4 b.l0 b.l1 b.l2 b.l3 b.l5
  let d5 := det5 b.l0 b.l1 b.l2 b.l3 b.l4
  let Q0 := sumAffQ 0 items; let Q1 := sumAffQ 1 items; let Q2 := sumAffQ 2 items
  let Q3 := sumAffQ 3 items; let Q4 := sumAffQ 4 items; let Q5 := sumAffQ 5 items
  let lhs := mu * (Jmax - dl) +
    (Kmu * Q0 - mu * d0) * w0 + (Kmu * Q1 - mu * d1) * w1 +
    (Kmu * Q2 - mu * d2) * w2 + (Kmu * Q3 - mu * d3) * w3 +
    (Kmu * Q4 - mu * d4) * w4 + (Kmu * Q5 - mu * d5) * w5
  nlt lhs (Kmu * M * (Ptot - U0))

/-- Main pure-`Nat` certificate checker (structural recursion on `Cert`). -/
def checkCert (U0 lam Jmax Jmin : Nat) (b : Box) : Cert → Bool
  | .cut j => nlt 0 j && Nat.ble j 7 && nlt (cutVal j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5) lam
  | .ord e => nlt (b.getHi e) (b.getLo e)
  | .detHi => nlt Jmax (detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5)
  | .detLo => nlt (detExact b.h0 b.h1 b.h2 b.h3 b.h4 b.h5) Jmin
  | .tightenOrd sub =>
    let h0 := b.h0
    let h1 := nmin b.h1 h0
    let h2 := nmin (nmin b.h2 h0) h1
    let h3 := nmin (nmin b.h3 h0) h1
    let h4 := nmin (nmin b.h4 h0) h1
    let h5 := nmin b.h5 h0
    let l1 := nmax b.l1 (nmax b.l2 (nmax b.l3 b.l4))
    let l0 := nmax b.l0 (nmax l1 b.l5)
    checkCert U0 lam Jmax Jmin ⟨l0,l1,b.l2,b.l3,b.l4,b.l5,h0,h1,h2,h3,h4,h5⟩ sub
  | .cutLo j e newLo sub =>
    if nlt 0 j && Nat.ble j 7 && cutHasEdge j e &&
       Nat.ble (cutVal j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 + newLo) (b.getHi e + lam)
    then checkCert U0 lam Jmax Jmin (b.setLo e (nmax (b.getLo e) newLo)) sub
    else false
  | .detBoundHi e newHi sub =>
    let btest := b.setLo e newHi
    if nlt Jmax (detExact btest.l0 btest.l1 btest.l2 btest.l3 btest.l4 btest.l5)
    then checkCert U0 lam Jmax Jmin (b.setHi e (nmin (b.getHi e) newHi)) sub
    else false
  | .detBoundLo e newLo sub =>
    let btest := b.setHi e newLo
    if nlt (detExact btest.h0 btest.h1 btest.h2 btest.h3 btest.h4 btest.h5) Jmin
    then checkCert U0 lam Jmax Jmin (b.setLo e (nmax (b.getLo e) newLo)) sub
    else false
  | .split e mid l r =>
    if checkCert U0 lam Jmax Jmin (b.setHi e mid) l
    then checkCert U0 lam Jmax Jmin (b.setLo e mid) r
    else false
  | .sampConst ps =>
    nlt U0 (sumConstW ps) && checkConstPairs b ps
  | .sampAff items secs mu =>
    checkAffLeaf U0 Jmax b items secs mu

theorem checkCert_split {U0 lam Jmax Jmin : Nat} {b b1 b2 : Box} {e mid : Nat} {l r : Cert}
    (hb1 : b.setHi e mid = b1) (hb2 : b.setLo e mid = b2)
    (hl : checkCert U0 lam Jmax Jmin b1 l = true)
    (hr : checkCert U0 lam Jmax Jmin b2 r = true) :
    checkCert U0 lam Jmax Jmin b (.split e mid l r) = true := by
  simp only [checkCert, hb1, hl, ↓reduceIte, hb2, hr]

theorem checkCert_tightenOrd {U0 lam Jmax Jmin : Nat} {b b' : Box} {sub : Cert}
    (hb : (let h0 := b.h0
      let h1 := nmin b.h1 h0
      let h2 := nmin (nmin b.h2 h0) h1
      let h3 := nmin (nmin b.h3 h0) h1
      let h4 := nmin (nmin b.h4 h0) h1
      let h5 := nmin b.h5 h0
      let l1 := nmax b.l1 (nmax b.l2 (nmax b.l3 b.l4))
      let l0 := nmax b.l0 (nmax l1 b.l5)
      Box.mk l0 l1 b.l2 b.l3 b.l4 b.l5 h0 h1 h2 h3 h4 h5) = b')
    (hsub : checkCert U0 lam Jmax Jmin b' sub = true) :
    checkCert U0 lam Jmax Jmin b (.tightenOrd sub) = true := by
  simpa only [checkCert, hb] using hsub

theorem checkCert_cutLo {U0 lam Jmax Jmin : Nat} {b b' : Box} {j e newLo : Nat} {sub : Cert}
    (hcond : (nlt 0 j && Nat.ble j 7 && cutHasEdge j e &&
       Nat.ble (cutVal j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 + newLo) (b.getHi e + lam)) = true)
    (hb : b.setLo e (nmax (b.getLo e) newLo) = b')
    (hsub : checkCert U0 lam Jmax Jmin b' sub = true) :
    checkCert U0 lam Jmax Jmin b (.cutLo j e newLo sub) = true := by
  simp only [checkCert, hcond, ↓reduceIte, hb, hsub]

theorem checkCert_detBoundHi {U0 lam Jmax Jmin : Nat} {b b' : Box} {e newHi : Nat} {sub : Cert}
    (hcond : nlt Jmax (detExact (b.setLo e newHi).l0 (b.setLo e newHi).l1 (b.setLo e newHi).l2
      (b.setLo e newHi).l3 (b.setLo e newHi).l4 (b.setLo e newHi).l5) = true)
    (hb : b.setHi e (nmin (b.getHi e) newHi) = b')
    (hsub : checkCert U0 lam Jmax Jmin b' sub = true) :
    checkCert U0 lam Jmax Jmin b (.detBoundHi e newHi sub) = true := by
  simp only [checkCert, hcond, ↓reduceIte, hb, hsub]

theorem checkCert_detBoundLo {U0 lam Jmax Jmin : Nat} {b b' : Box} {e newLo : Nat} {sub : Cert}
    (hcond : nlt (detExact (b.setHi e newLo).h0 (b.setHi e newLo).h1 (b.setHi e newLo).h2
      (b.setHi e newLo).h3 (b.setHi e newLo).h4 (b.setHi e newLo).h5) Jmin = true)
    (hb : b.setLo e (nmax (b.getLo e) newLo) = b')
    (hsub : checkCert U0 lam Jmax Jmin b' sub = true) :
    checkCert U0 lam Jmax Jmin b (.detBoundLo e newLo sub) = true := by
  simp only [checkCert, hcond, ↓reduceIte, hb, hsub]

end ThreePeriodsSeven.CertCore
