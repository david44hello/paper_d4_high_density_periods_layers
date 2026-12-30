-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2CertCore
public import ThreePeriodsSeven.Sec2Superbase

/-!
# Section 2.2: Soundness of the pure-Nat certificate checker
Version 1.00. Proves that if `checkCert U0 lam Jmax Jmin b c = true`, then no real
vector `x : Fin 6 → ℝ` satisfying the ordering, cut, determinant, and variable-width
sampling inequalities can lie inside the box `b`.
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven.CertCore

open ThreePeriodsSeven Real

/-- Real coordinate `e` of `x : Fin 6 → ℝ` indexed by `Nat` (defaulting to `5`). -/
def xAt (x : Fin 6 → ℝ) : Nat → ℝ
  | 0 => x 0 | 1 => x 1 | 2 => x 2 | 3 => x 3 | 4 => x 4 | _ => x 5

/-- Real cut value for `j ∈ {1..7}`. -/
def cutReal (j : Nat) (x : Fin 6 → ℝ) : ℝ :=
  match j with
  | 1 => x 0 + x 1 + x 2
  | 2 => x 0 + x 3 + x 4
  | 3 => x 1 + x 2 + x 3 + x 4
  | 4 => x 1 + x 3 + x 5
  | 5 => x 0 + x 2 + x 3 + x 5
  | 6 => x 0 + x 1 + x 4 + x 5
  | _ => x 2 + x 4 + x 5

/-- Real pairwise squared distance `B_x(c_a - c_b)` for labels `a, b ∈ {0..14}`. -/
def pairDistReal (a b : Nat) (x : Fin 6 → ℝ) : ℝ :=
  (pairCost a b 0 : ℝ) * x 0 + (pairCost a b 1 : ℝ) * x 1 +
  (pairCost a b 2 : ℝ) * x 2 + (pairCost a b 3 : ℝ) * x 3 +
  (pairCost a b 4 : ℝ) * x 4 + (pairCost a b 5 : ℝ) * x 5

/-- Box enclosure: `(b.getLo e : ℝ) ≤ M * x_e ≤ (b.getHi e : ℝ)` for all `e = 0..5`. -/
def Box.Holds (b : Box) (x : Fin 6 → ℝ) : Prop :=
  ((b.l0 : ℝ) ≤ (M : ℝ) * x 0 ∧ (M : ℝ) * x 0 ≤ (b.h0 : ℝ)) ∧
  ((b.l1 : ℝ) ≤ (M : ℝ) * x 1 ∧ (M : ℝ) * x 1 ≤ (b.h1 : ℝ)) ∧
  ((b.l2 : ℝ) ≤ (M : ℝ) * x 2 ∧ (M : ℝ) * x 2 ≤ (b.h2 : ℝ)) ∧
  ((b.l3 : ℝ) ≤ (M : ℝ) * x 3 ∧ (M : ℝ) * x 3 ≤ (b.h3 : ℝ)) ∧
  ((b.l4 : ℝ) ≤ (M : ℝ) * x 4 ∧ (M : ℝ) * x 4 ≤ (b.h4 : ℝ)) ∧
  ((b.l5 : ℝ) ≤ (M : ℝ) * x 5 ∧ (M : ℝ) * x 5 ≤ (b.h5 : ℝ))

/-- Sampling property (2) for a point `x : Fin 6 → ℝ` and upper bound `U0 / M`:
for any list of distinct labels in `{0..14}` with positive widths `w_i ∈ (0, 1]`
satisfying `(w_i + w_j)² ≤ 4(1 - B_x(c_i - c_j))` and `B_x(c_i - c_j) < 1` for all
distinct pairs, `∑ w_i ≤ U0 / M`. -/
def SamplingBound (U0 : Nat) (x : Fin 6 → ℝ) : Prop :=
  ∀ (ps : List (Nat × ℝ)),
    (∀ p ∈ ps, p.1 < 15 ∧ 0 < p.2 ∧ p.2 ≤ 1) →
    (ps.map Prod.fst).Nodup →
    ps.Pairwise (fun p q => pairDistReal p.1 q.1 x < 1 ∧
      (p.2 + q.2) ^ 2 ≤ 4 * (1 - pairDistReal p.1 q.1 x)) →
    (ps.map Prod.snd).sum ≤ (U0 : ℝ) / (M : ℝ)

/-- Hypotheses satisfied by a counterexample `x` on range `[L0/M, U0/M]`. -/
structure ValidPoint (U0 lam Jmax Jmin : Nat) (x : Fin 6 → ℝ) : Prop where
  nonneg : ∀ e : Fin 6, 0 ≤ x e
  ord1 : x 1 ≤ x 0
  ord2 : x 2 ≤ x 1
  ord3 : x 3 ≤ x 1
  ord4 : x 4 ≤ x 1
  ord5 : x 5 ≤ x 0
  cuts : ∀ j : Nat, 1 ≤ j → j ≤ 7 → (lam : ℝ) ≤ (M : ℝ) * cutReal j x
  detHi : (M : ℝ) ^ 3 * detReal x ≤ (Jmax : ℝ)
  detLo : (Jmin : ℝ) ≤ (M : ℝ) ^ 3 * detReal x
  samp : SamplingBound U0 x

private lemma M_pos_real : (0 : ℝ) < (M : ℝ) := by norm_num [M]
private lemma Kmu_pos_real : (0 : ℝ) < (Kmu : ℝ) := by norm_num [Kmu]

private lemma ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private lemma nlt_true_lt {a b : Nat} (h : nlt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private lemma nmin_le_left (a b : Nat) : nmin a b ≤ a := by
  unfold nmin; split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge fun hle => by simp [Nat.ble_eq_true_of_le hle] at h

private lemma nmin_le_right (a b : Nat) : nmin a b ≤ b := by
  unfold nmin; split_ifs with h
  · exact Nat.le_of_ble_eq_true h
  · exact le_rfl

private lemma nmin_eq_min (a b : Nat) : nmin a b = min a b := by
  unfold nmin; split_ifs with h
  · exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm
  · have hgt : b < a := Nat.lt_of_not_ge fun hle => by simp [Nat.ble_eq_true_of_le hle] at h
    exact (min_eq_right hgt.le).symm

private lemma nmax_eq_max (a b : Nat) : nmax a b = max a b := by
  unfold nmax; split_ifs with h
  · exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm
  · have hgt : b < a := Nat.lt_of_not_ge fun hle => by simp [Nat.ble_eq_true_of_le hle] at h
    exact (max_eq_left hgt.le).symm

private lemma detExact_cast (a0 a1 a2 a3 a4 a5 : Nat) :
    (detExact a0 a1 a2 a3 a4 a5 : ℝ) =
      detReal (fun e => match e with
        | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5) := by
  simp only [detExact, detReal]; push_cast; ring

private lemma detReal_mono {x y : Fin 6 → ℝ} (hx : ∀ e, 0 ≤ x e) (hxy : ∀ e, x e ≤ y e) :
    detReal x ≤ detReal y := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
  have d0 : 0 ≤ y 0 - x 0 := sub_nonneg.mpr (hxy 0)
  have d1 : 0 ≤ y 1 - x 1 := sub_nonneg.mpr (hxy 1)
  have d2 : 0 ≤ y 2 - x 2 := sub_nonneg.mpr (hxy 2)
  have d3 : 0 ≤ y 3 - x 3 := sub_nonneg.mpr (hxy 3)
  have d4 : 0 ≤ y 4 - x 4 := sub_nonneg.mpr (hxy 4)
  have d5 : 0 ≤ y 5 - x 5 := sub_nonneg.mpr (hxy 5)
  have hy0 : y 0 = x 0 + (y 0 - x 0) := by ring
  have hy1 : y 1 = x 1 + (y 1 - x 1) := by ring
  have hy2 : y 2 = x 2 + (y 2 - x 2) := by ring
  have hy3 : y 3 = x 3 + (y 3 - x 3) := by ring
  have hy4 : y 4 = x 4 + (y 4 - x 4) := by ring
  have hy5 : y 5 = x 5 + (y 5 - x 5) := by ring
  have hterm : ∀ a b c a' b' c' : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ≤ a' → b ≤ b' → c ≤ c' →
      a * b * c ≤ a' * b' * c' := fun a b c a' b' c' ha hb hc ha' hb' hc' =>
    mul_le_mul (mul_le_mul ha' hb' hb (ha.trans ha')) hc' hc (mul_nonneg (ha.trans ha') (hb.trans hb'))
  have h0' := hxy 0; have h1' := hxy 1; have h2' := hxy 2
  have h3' := hxy 3; have h4' := hxy 4; have h5' := hxy 5
  have expand : ∀ z : Fin 6 → ℝ, detReal z =
      z 0 * z 1 * z 2 + z 0 * z 1 * z 4 + z 0 * z 1 * z 5 +
      z 0 * z 2 * z 3 + z 0 * z 2 * z 5 +
      z 0 * z 3 * z 4 + z 0 * z 3 * z 5 + z 0 * z 4 * z 5 +
      z 1 * z 2 * z 3 + z 1 * z 2 * z 4 +
      z 1 * z 3 * z 4 + z 1 * z 3 * z 5 + z 1 * z 4 * z 5 +
      z 2 * z 3 * z 4 + z 2 * z 3 * z 5 + z 2 * z 4 * z 5 := fun z => by unfold detReal; ring
  rw [expand x, expand y]
  linarith [
    hterm _ _ _ _ _ _ h0 h1 h2 h0' h1' h2',
    hterm _ _ _ _ _ _ h0 h1 h4 h0' h1' h4',
    hterm _ _ _ _ _ _ h0 h1 h5 h0' h1' h5',
    hterm _ _ _ _ _ _ h0 h2 h3 h0' h2' h3',
    hterm _ _ _ _ _ _ h0 h2 h5 h0' h2' h5',
    hterm _ _ _ _ _ _ h0 h3 h4 h0' h3' h4',
    hterm _ _ _ _ _ _ h0 h3 h5 h0' h3' h5',
    hterm _ _ _ _ _ _ h0 h4 h5 h0' h4' h5',
    hterm _ _ _ _ _ _ h1 h2 h3 h1' h2' h3',
    hterm _ _ _ _ _ _ h1 h2 h4 h1' h2' h4',
    hterm _ _ _ _ _ _ h1 h3 h4 h1' h3' h4',
    hterm _ _ _ _ _ _ h1 h3 h5 h1' h3' h5',
    hterm _ _ _ _ _ _ h1 h4 h5 h1' h4' h5',
    hterm _ _ _ _ _ _ h2 h3 h4 h2' h3' h4',
    hterm _ _ _ _ _ _ h2 h3 h5 h2' h3' h5',
    hterm _ _ _ _ _ _ h2 h4 h5 h2' h4' h5'
  ]

private lemma detReal_scale (c : ℝ) (x : Fin 6 → ℝ) :
    detReal (fun e => c * x e) = c ^ 3 * detReal x := by
  unfold detReal; ring

/-- First-order Taylor lower bound for `detReal`: for `l ≥ 0` and `y ≥ 0`,
`detReal (l + y) ≥ detReal l + ∑_e (∂_e det)(l) * y_e`. -/
private lemma detReal_taylor_ge (l0 l1 l2 l3 l4 l5 y0 y1 y2 y3 y4 y5 : ℝ)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5)
    (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3) (hy4 : 0 ≤ y4) (hy5 : 0 ≤ y5) :
    detReal (fun e => match e with | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4 | 5 => l5) +
    (l1*(l2+l4+l5) + l2*(l3+l5) + l3*(l4+l5) + l4*l5) * y0 +
    (l0*(l2+l4+l5) + l2*(l3+l4) + l3*(l4+l5) + l4*l5) * y1 +
    (l0*(l1+l3+l5) + l1*(l3+l4) + l3*(l4+l5) + l4*l5) * y2 +
    (l0*(l2+l4+l5) + l1*(l2+l4+l5) + l2*(l4+l5)) * y3 +
    (l0*(l1+l3+l5) + l1*(l2+l3+l5) + l2*(l3+l5)) * y4 +
    (l0*(l1+l2+l3+l4) + l1*(l3+l4) + l2*(l3+l4)) * y5 ≤
    detReal (fun e => match e with
      | 0 => l0 + y0 | 1 => l1 + y1 | 2 => l2 + y2 | 3 => l3 + y3 | 4 => l4 + y4 | 5 => l5 + y5) := by
  have h1 : ∀ a b c da db dc : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ da → 0 ≤ db → 0 ≤ dc →
      a * b * c + b * c * da + a * c * db + a * b * dc ≤ (a + da) * (b + db) * (c + dc) := by
    intro a b c da db dc ha hb hc hda hdb hdc
    have hrem : 0 ≤ a * db * dc + b * da * dc + c * da * db + da * db * dc := by positivity
    linarith
  have expand' : ∀ z0 z1 z2 z3 z4 z5 : ℝ,
      detReal (fun e => match e with | 0 => z0 | 1 => z1 | 2 => z2 | 3 => z3 | 4 => z4 | 5 => z5) =
      z0 * z1 * z2 + z0 * z1 * z4 + z0 * z1 * z5 +
      z0 * z2 * z3 + z0 * z2 * z5 +
      z0 * z3 * z4 + z0 * z3 * z5 + z0 * z4 * z5 +
      z1 * z2 * z3 + z1 * z2 * z4 +
      z1 * z3 * z4 + z1 * z3 * z5 + z1 * z4 * z5 +
      z2 * z3 * z4 + z2 * z3 * z5 + z2 * z4 * z5 := fun _ _ _ _ _ _ => by unfold detReal; ring
  rw [expand' l0 l1 l2 l3 l4 l5, expand' (l0+y0) (l1+y1) (l2+y2) (l3+y3) (l4+y4) (l5+y5)]
  linarith [
    h1 l0 l1 l2 y0 y1 y2 hl0 hl1 hl2 hy0 hy1 hy2,
    h1 l0 l1 l4 y0 y1 y4 hl0 hl1 hl4 hy0 hy1 hy4,
    h1 l0 l1 l5 y0 y1 y5 hl0 hl1 hl5 hy0 hy1 hy5,
    h1 l0 l2 l3 y0 y2 y3 hl0 hl2 hl3 hy0 hy2 hy3,
    h1 l0 l2 l5 y0 y2 y5 hl0 hl2 hl5 hy0 hy2 hy5,
    h1 l0 l3 l4 y0 y3 y4 hl0 hl3 hl4 hy0 hy3 hy4,
    h1 l0 l3 l5 y0 y3 y5 hl0 hl3 hl5 hy0 hy3 hy5,
    h1 l0 l4 l5 y0 y4 y5 hl0 hl4 hl5 hy0 hy4 hy5,
    h1 l1 l2 l3 y1 y2 y3 hl1 hl2 hl3 hy1 hy2 hy3,
    h1 l1 l2 l4 y1 y2 y4 hl1 hl2 hl4 hy1 hy2 hy4,
    h1 l1 l3 l4 y1 y3 y4 hl1 hl3 hl4 hy1 hy3 hy4,
    h1 l1 l3 l5 y1 y3 y5 hl1 hl3 hl5 hy1 hy3 hy5,
    h1 l1 l4 l5 y1 y4 y5 hl1 hl4 hl5 hy1 hy4 hy5,
    h1 l2 l3 l4 y2 y3 y4 hl2 hl3 hl4 hy2 hy3 hy4,
    h1 l2 l3 l5 y2 y3 y5 hl2 hl3 hl5 hy2 hy3 hy5,
    h1 l2 l4 l5 y2 y4 y5 hl2 hl4 hl5 hy2 hy4 hy5
  ]

/-- Convexity of the quadratic secant defect `(M*a - b*s)² - M³*(M - s)` on `[s_lo, s_hi]`. -/
private lemma secant_quad_le {m a b slo shi s : ℝ}
    (hlo : slo ≤ s) (hhi : s ≤ shi)
    (h1 : (m * a - b * slo) ^ 2 ≤ m ^ 3 * (m - slo))
    (h2 : (m * a - b * shi) ^ 2 ≤ m ^ 3 * (m - shi)) :
    (m * a - b * s) ^ 2 ≤ m ^ 3 * (m - s) := by
  rcases hlo.eq_or_lt with rfl | hlt
  · exact h1
  have hD : 0 < shi - slo := by linarith
  have ht1 : 0 ≤ shi - s := sub_nonneg.mpr hhi
  have ht2 : 0 ≤ s - slo := sub_nonneg.mpr hlo
  have hcomb : (shi - s) * ((m * a - b * slo) ^ 2 - m ^ 3 * (m - slo)) +
      (s - slo) * ((m * a - b * shi) ^ 2 - m ^ 3 * (m - shi)) ≤ 0 := by
    nlinarith
  have hid : (shi - slo) * ((m * a - b * s) ^ 2 - m ^ 3 * (m - s)) =
      (shi - s) * ((m * a - b * slo) ^ 2 - m ^ 3 * (m - slo)) +
      (s - slo) * ((m * a - b * shi) ^ 2 - m ^ 3 * (m - shi)) -
      b ^ 2 * (shi - slo) * (shi - s) * (s - slo) := by ring
  have hrem : 0 ≤ b ^ 2 * (shi - slo) * (shi - s) * (s - slo) := by positivity
  have hmul : (shi - slo) * ((m * a - b * s) ^ 2 - m ^ 3 * (m - s)) ≤ 0 := by linarith
  have hle0 : (m * a - b * s) ^ 2 - m ^ 3 * (m - s) ≤ 0 :=
    nonpos_of_mul_nonpos_right hmul hD
  linarith

private lemma pairDist_bounds {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x) (la lb : Nat) :
    (pairDist la lb b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 : ℝ) ≤ (M : ℝ) * pairDistReal la lb x ∧
    (M : ℝ) * pairDistReal la lb x ≤ (pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) := by
  obtain ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hl5,hh5⟩⟩ := hb
  simp only [pairDist, pairDistReal]
  push_cast
  have hc0 : (0 : ℝ) ≤ (pairCost la lb 0 : ℝ) := Nat.cast_nonneg _
  have hc1 : (0 : ℝ) ≤ (pairCost la lb 1 : ℝ) := Nat.cast_nonneg _
  have hc2 : (0 : ℝ) ≤ (pairCost la lb 2 : ℝ) := Nat.cast_nonneg _
  have hc3 : (0 : ℝ) ≤ (pairCost la lb 3 : ℝ) := Nat.cast_nonneg _
  have hc4 : (0 : ℝ) ≤ (pairCost la lb 4 : ℝ) := Nat.cast_nonneg _
  have hc5 : (0 : ℝ) ≤ (pairCost la lb 5 : ℝ) := Nat.cast_nonneg _
  constructor <;> nlinarith

private lemma cutVal_ge {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x) (j : Nat) :
    (M : ℝ) * cutReal j x ≤ (cutVal j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) := by
  obtain ⟨⟨_,hh0⟩,⟨_,hh1⟩,⟨_,hh2⟩,⟨_,hh3⟩,⟨_,hh4⟩,⟨_,hh5⟩⟩ := hb
  match j with
  | 1 | 2 | 3 | 4 | 5 | 6 => simp only [cutReal, cutVal]; push_cast; linarith
  | 0 | _ + 7 => simp only [cutReal, cutVal]; push_cast; linarith

private lemma cutLo_valid {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x)
    {j e newLo lam : Nat} (hj1 : 1 ≤ j) (hj7 : j ≤ 7)
    (he : cutHasEdge j e = true)
    (hcut : (lam : ℝ) ≤ (M : ℝ) * cutReal j x)
    (hcheck : cutVal j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 + newLo ≤ b.getHi e + lam) :
    (newLo : ℝ) ≤ (M : ℝ) * xAt x e := by
  obtain ⟨⟨_,hh0⟩,⟨_,hh1⟩,⟨_,hh2⟩,⟨_,hh3⟩,⟨_,hh4⟩,⟨_,hh5⟩⟩ := hb
  have hcast : (cutVal j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) + (newLo : ℝ) ≤
      (b.getHi e : ℝ) + (lam : ℝ) := by exact_mod_cast hcheck
  match j, e with
  | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 3 | 2, 4 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 1 | 4, 3 | 4, 5 | 5, 0 | 5, 2 | 5, 3 | 5, 5 | 6, 0 | 6, 1 | 6, 4 | 6, 5
  | 7, 2 | 7, 4 | 7, 5 =>
    simp only [cutVal, cutReal, Box.getHi, xAt] at hcast hcut ⊢
    push_cast at hcast
    linarith

private lemma holds_setLo {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x) {e v : Nat}
    (hv : (v : ℝ) ≤ (M : ℝ) * xAt x e) : (b.setLo e v).Holds x := by
  obtain ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hl5,hh5⟩⟩ := hb
  match e with
  | 0 | 1 | 2 | 3 | 4 => simp only [Box.setLo, Box.Holds, xAt] at hv ⊢; exact ⟨⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩⟩
  | _ + 5 => simp only [Box.setLo, Box.Holds, xAt] at hv ⊢; exact ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hv,hh5⟩⟩

private lemma holds_setHi {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x) {e v : Nat}
    (hv : (M : ℝ) * xAt x e ≤ (v : ℝ)) : (b.setHi e v).Holds x := by
  obtain ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hl5,hh5⟩⟩ := hb
  match e with
  | 0 | 1 | 2 | 3 | 4 => simp only [Box.setHi, Box.Holds, xAt] at hv ⊢; exact ⟨⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩, ⟨by assumption, by assumption⟩⟩
  | _ + 5 => simp only [Box.setHi, Box.Holds, xAt] at hv ⊢; exact ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hl5,hv⟩⟩

private lemma det_lo_le {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x) :
    (detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 : ℝ) ≤ (M : ℝ) ^ 3 * detReal x := by
  rw [detExact_cast, ← detReal_scale]
  obtain ⟨⟨hl0,_⟩,⟨hl1,_⟩,⟨hl2,_⟩,⟨hl3,_⟩,⟨hl4,_⟩,⟨hl5,_⟩⟩ := hb
  apply detReal_mono (fun e => by fin_cases e <;> exact Nat.cast_nonneg _)
  intro e; fin_cases e <;> simpa

private lemma det_hi_ge {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x) (hnn : ∀ e, 0 ≤ x e) :
    (M : ℝ) ^ 3 * detReal x ≤ (detExact b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) := by
  rw [detExact_cast, ← detReal_scale]
  obtain ⟨⟨_,hh0⟩,⟨_,hh1⟩,⟨_,hh2⟩,⟨_,hh3⟩,⟨_,hh4⟩,⟨_,hh5⟩⟩ := hb
  apply detReal_mono (fun e => mul_nonneg M_pos_real.le (hnn e))
  intro e; fin_cases e <;> simpa

private lemma checkConstOne_sound {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x)
    {la wa : Nat} {rest : List (Nat × Nat)}
    (h : checkConstOne b la wa rest = true) :
    (∀ q ∈ rest, la ≠ q.1 ∧
      pairDistReal la q.1 x < 1 ∧
      ((wa : ℝ) / (M : ℝ) + (q.2 : ℝ) / (M : ℝ)) ^ 2 ≤ 4 * (1 - pairDistReal la q.1 x)) := by
  induction rest with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨lb, wb⟩
    simp only [checkConstOne] at h
    split_ifs at h with heq hcond
    simp only [Bool.and_eq_true] at hcond
    have hne : la ≠ lb := fun h' => by simp [h'] at heq
    have hk : pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 < M := nlt_true_lt hcond.1
    have hsq : (wa + wb) * (wa + wb) ≤ 4 * M * (M - pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5) :=
      ble_true_le hcond.2
    have hdist := (pairDist_bounds hb la lb).2
    have hkR : (pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) < (M : ℝ) := by exact_mod_cast hk
    have hsub : ((M - pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : Nat) : ℝ) =
        (M : ℝ) - (pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) :=
      Nat.cast_sub hk.le
    have hsqR : ((wa : ℝ) + (wb : ℝ)) ^ 2 ≤
        4 * (M : ℝ) * ((M : ℝ) - (pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ)) := by
      have : ((wa + wb) * (wa + wb) : ℝ) ≤
          (4 * M * (M - pairDist la lb b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : Nat) : ℝ) := by
        exact_mod_cast hsq
      rw [hsub] at this; linarith
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · refine ⟨hne, ?_, ?_⟩
      · have hM := M_pos_real; nlinarith
      · have hM := M_pos_real
        have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM
        rw [← add_div, div_pow, div_le_iff₀ hM2]
        nlinarith
    · exact ih h q hmem

private lemma checkConstPairs_sound {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x)
    {ps : List (Nat × Nat)} (h : checkConstPairs b ps = true) :
    let rps := ps.map (fun p => (p.1, (p.2 : ℝ) / (M : ℝ)))
    (∀ p ∈ rps, p.1 < 15 ∧ 0 < p.2 ∧ p.2 ≤ 1) ∧
    (rps.map Prod.fst).Nodup ∧
    rps.Pairwise (fun p q => pairDistReal p.1 q.1 x < 1 ∧
      (p.2 + q.2) ^ 2 ≤ 4 * (1 - pairDistReal p.1 q.1 x)) := by
  induction ps with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨la, wa⟩
    simp only [checkConstPairs] at h
    split_ifs at h with hcond
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨⟨hla, hwa0⟩, hwaM⟩, hone⟩ := hcond
    have hla' : la < 15 := nlt_true_lt hla
    have hwa0' : 0 < wa := nlt_true_lt hwa0
    have hwaM' : wa ≤ M := ble_true_le hwaM
    have hone' := checkConstOne_sound hb hone
    obtain ⟨ih1, ih2, ih3⟩ := ih h
    have hM := M_pos_real
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · refine ⟨hla', div_pos (by exact_mod_cast hwa0') hM, (div_le_one hM).mpr (by exact_mod_cast hwaM')⟩
      · exact ih1 p hmem
    · simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih2⟩
      rintro ⟨⟨lb, wr⟩, hmem, heq⟩
      obtain ⟨⟨lb', wb⟩, hmem', hpeq⟩ := hmem
      injection hpeq with h1 _
      subst h1
      exact (hone' (lb', wb) hmem').1 heq.symm
    · simp only [List.map_cons, List.pairwise_cons, List.mem_map]
      refine ⟨?_, ih3⟩
      rintro _ ⟨⟨lb, wb⟩, hmem, rfl⟩
      exact ⟨(hone' (lb, wb) hmem).2.1, (hone' (lb, wb) hmem).2.2⟩

private lemma sumConstW_eq (ps : List (Nat × Nat)) :
    ((sumConstW ps : Nat) : ℝ) / (M : ℝ) =
      ((ps.map (fun p => (p.1, (p.2 : ℝ) / (M : ℝ)))).map Prod.snd).sum := by
  induction ps with
  | nil => simp [sumConstW]
  | cons hd tl ih =>
    simp only [sumConstW, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    rw [ih]

/-- Evaluate affine width `ℓ_i(x) = (M * p_i - ∑ q_{ie} * y_e) / M²` where `y_e = M*x_e - l_e`. -/
private def evalAffW (b : Box) (x : Fin 6 → ℝ) (it : AffItem) : ℝ :=
  ((M : ℝ) * (it.p : ℝ) -
    ((it.q0 : ℝ) * ((M : ℝ) * x 0 - (b.l0 : ℝ)) +
     (it.q1 : ℝ) * ((M : ℝ) * x 1 - (b.l1 : ℝ)) +
     (it.q2 : ℝ) * ((M : ℝ) * x 2 - (b.l2 : ℝ)) +
     (it.q3 : ℝ) * ((M : ℝ) * x 3 - (b.l3 : ℝ)) +
     (it.q4 : ℝ) * ((M : ℝ) * x 4 - (b.l4 : ℝ)) +
     (it.q5 : ℝ) * ((M : ℝ) * x 5 - (b.l5 : ℝ)))) / (M : ℝ) ^ 2

private lemma checkAffOne_sound {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x)
    {it : AffItem} {rest : List AffItem} {secs secs' : List (Nat × Nat)}
    (h : checkAffOne b it rest secs = some secs') :
    ∀ it2 ∈ rest, it.lab ≠ it2.lab ∧
      pairDistReal it.lab it2.lab x < 1 ∧
      ∃ r : ℝ, 0 ≤ r ∧ evalAffW b x it + evalAffW b x it2 ≤ r ∧
        r ^ 2 ≤ 4 * (1 - pairDistReal it.lab it2.lab x) := by
  induction rest generalizing secs with
  | nil => simp
  | cons hd tl ih =>
    cases secs with
    | nil => simp [checkAffOne] at h
    | cons sc scs =>
      rcases sc with ⟨a_ij, b_ij⟩
      simp only [checkAffOne] at h
      split_ifs at h with heq hcond
      have hne : it.lab ≠ hd.lab := fun h' => by simp [h'] at heq
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨hshi, hnn_s⟩, ⟨⟨⟨⟨⟨⟨⟨⟨hvlo, hvhi⟩, hp0⟩, hq0⟩, hq1⟩, hq2⟩, hq3⟩, hq4⟩, hq5⟩⟩
      have hih := ih h
      intro it2 hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · refine ⟨hne, ?_, ?_⟩
        · have hdist := (pairDist_bounds hb it.lab it2.lab).2
          have hk : (pairDist it.lab it2.lab b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) < (M : ℝ) := by
            exact_mod_cast nlt_true_lt hshi
          have hM := M_pos_real; nlinarith only [hdist, hk, hM]
        · set slo := pairDist it.lab it2.lab b.l0 b.l1 b.l2 b.l3 b.l4 b.l5
          set shi := pairDist it.lab it2.lab b.h0 b.h1 b.h2 b.h3 b.h4 b.h5
          set s := (M : ℝ) * pairDistReal it.lab it2.lab x
          obtain ⟨hs_lo, hs_hi⟩ := pairDist_bounds hb it.lab it2.lab
          have hshi_lt : shi < M := nlt_true_lt hshi
          have hslo_le_shi : slo ≤ shi := by
            have : (slo : ℝ) ≤ (shi : ℝ) := hs_lo.trans hs_hi
            exact_mod_cast this
          have hslo_lt : slo < M := lt_of_le_of_lt hslo_le_shi hshi_lt
          have hnn_hi : b_ij * shi ≤ M * a_ij := ble_true_le hnn_s
          have hnn_lo : b_ij * slo ≤ M * a_ij := (Nat.mul_le_mul_left b_ij hslo_le_shi).trans hnn_hi
          have hquad_lo : ((M : ℝ) * a_ij - (b_ij : ℝ) * slo) ^ 2 ≤ (M : ℝ) ^ 3 * ((M : ℝ) - slo) := by
            have h1 : ((M * a_ij - b_ij * slo : Nat) : ℝ) ^ 2 ≤
                ((M * M * M * (M - slo) : Nat) : ℝ) := by
              have := ble_true_le hvlo
              have hR : (((M * a_ij - b_ij * slo) * (M * a_ij - b_ij * slo) : Nat) : ℝ) ≤
                  ((M * M * M * (M - slo) : Nat) : ℝ) := by exact_mod_cast this
              push_cast at hR ⊢; linarith only [hR]
            rw [Nat.cast_sub hnn_lo, Nat.cast_mul, Nat.cast_mul] at h1
            simp only [Nat.cast_mul, Nat.cast_sub hslo_lt.le] at h1
            linarith only [h1]
          have hquad_hi : ((M : ℝ) * a_ij - (b_ij : ℝ) * shi) ^ 2 ≤ (M : ℝ) ^ 3 * ((M : ℝ) - shi) := by
            have h1 : ((M * a_ij - b_ij * shi : Nat) : ℝ) ^ 2 ≤
                ((M * M * M * (M - shi) : Nat) : ℝ) := by
              have := ble_true_le hvhi
              have hR : (((M * a_ij - b_ij * shi) * (M * a_ij - b_ij * shi) : Nat) : ℝ) ≤
                  ((M * M * M * (M - shi) : Nat) : ℝ) := by exact_mod_cast this
              push_cast at hR ⊢; linarith only [hR]
            rw [Nat.cast_sub hnn_hi, Nat.cast_mul, Nat.cast_mul] at h1
            simp only [Nat.cast_mul, Nat.cast_sub hshi_lt.le] at h1
            linarith only [h1]
          have hsec := secant_quad_le hs_lo hs_hi hquad_lo hquad_hi
          obtain ⟨⟨hl0,_⟩,⟨hl1,_⟩,⟨hl2,_⟩,⟨hl3,_⟩,⟨hl4,_⟩,⟨hl5,_⟩⟩ := hb
          have hy0 : 0 ≤ (M : ℝ) * x 0 - (b.l0 : ℝ) := sub_nonneg.mpr hl0
          have hy1 : 0 ≤ (M : ℝ) * x 1 - (b.l1 : ℝ) := sub_nonneg.mpr hl1
          have hy2 : 0 ≤ (M : ℝ) * x 2 - (b.l2 : ℝ) := sub_nonneg.mpr hl2
          have hy3 : 0 ≤ (M : ℝ) * x 3 - (b.l3 : ℝ) := sub_nonneg.mpr hl3
          have hy4 : 0 ≤ (M : ℝ) * x 4 - (b.l4 : ℝ) := sub_nonneg.mpr hl4
          have hy5 : 0 ≤ (M : ℝ) * x 5 - (b.l5 : ℝ) := sub_nonneg.mpr hl5
          have hp0R : ((it.p : ℝ) + (it2.p : ℝ)) * (M : ℝ) + 2 * (b_ij : ℝ) * (slo : ℝ) ≤
              2 * (M : ℝ) * (a_ij : ℝ) := by
            have := ble_true_le hp0; exact_mod_cast this
          have hq0R : 2 * (b_ij : ℝ) * (pairCost it.lab it2.lab 0 : ℝ) ≤ (it.q0 : ℝ) + (it2.q0 : ℝ) := by
            have := ble_true_le hq0; exact_mod_cast this
          have hq1R : 2 * (b_ij : ℝ) * (pairCost it.lab it2.lab 1 : ℝ) ≤ (it.q1 : ℝ) + (it2.q1 : ℝ) := by
            have := ble_true_le hq1; exact_mod_cast this
          have hq2R : 2 * (b_ij : ℝ) * (pairCost it.lab it2.lab 2 : ℝ) ≤ (it.q2 : ℝ) + (it2.q2 : ℝ) := by
            have := ble_true_le hq2; exact_mod_cast this
          have hq3R : 2 * (b_ij : ℝ) * (pairCost it.lab it2.lab 3 : ℝ) ≤ (it.q3 : ℝ) + (it2.q3 : ℝ) := by
            have := ble_true_le hq3; exact_mod_cast this
          have hq4R : 2 * (b_ij : ℝ) * (pairCost it.lab it2.lab 4 : ℝ) ≤ (it.q4 : ℝ) + (it2.q4 : ℝ) := by
            have := ble_true_le hq4; exact_mod_cast this
          have hq5R : 2 * (b_ij : ℝ) * (pairCost it.lab it2.lab 5 : ℝ) ≤ (it.q5 : ℝ) + (it2.q5 : ℝ) := by
            have := ble_true_le hq5; exact_mod_cast this
          have hs_eq : s - (slo : ℝ) =
              (pairCost it.lab it2.lab 0 : ℝ) * ((M : ℝ) * x 0 - (b.l0 : ℝ)) +
              (pairCost it.lab it2.lab 1 : ℝ) * ((M : ℝ) * x 1 - (b.l1 : ℝ)) +
              (pairCost it.lab it2.lab 2 : ℝ) * ((M : ℝ) * x 2 - (b.l2 : ℝ)) +
              (pairCost it.lab it2.lab 3 : ℝ) * ((M : ℝ) * x 3 - (b.l3 : ℝ)) +
              (pairCost it.lab it2.lab 4 : ℝ) * ((M : ℝ) * x 4 - (b.l4 : ℝ)) +
              (pairCost it.lab it2.lab 5 : ℝ) * ((M : ℝ) * x 5 - (b.l5 : ℝ)) := by
            simp only [s, slo, pairDistReal, pairDist]; push_cast; ring
          have hM := M_pos_real
          have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM
          have hlin : (M : ℝ) ^ 2 * (evalAffW b x it + evalAffW b x it2) ≤
              2 * ((M : ℝ) * (a_ij : ℝ) - (b_ij : ℝ) * s) := by
            have hev : (M : ℝ) ^ 2 * (evalAffW b x it + evalAffW b x it2) =
                ((it.p : ℝ) + (it2.p : ℝ)) * (M : ℝ) -
                (((it.q0 : ℝ) + (it2.q0 : ℝ)) * ((M : ℝ) * x 0 - (b.l0 : ℝ)) +
                 ((it.q1 : ℝ) + (it2.q1 : ℝ)) * ((M : ℝ) * x 1 - (b.l1 : ℝ)) +
                 ((it.q2 : ℝ) + (it2.q2 : ℝ)) * ((M : ℝ) * x 2 - (b.l2 : ℝ)) +
                 ((it.q3 : ℝ) + (it2.q3 : ℝ)) * ((M : ℝ) * x 3 - (b.l3 : ℝ)) +
                 ((it.q4 : ℝ) + (it2.q4 : ℝ)) * ((M : ℝ) * x 4 - (b.l4 : ℝ)) +
                 ((it.q5 : ℝ) + (it2.q5 : ℝ)) * ((M : ℝ) * x 5 - (b.l5 : ℝ))) := by
              unfold evalAffW; field_simp; ring
            rw [hev]
            have hm0 := mul_le_mul_of_nonneg_right hq0R hy0
            have hm1 := mul_le_mul_of_nonneg_right hq1R hy1
            have hm2 := mul_le_mul_of_nonneg_right hq2R hy2
            have hm3 := mul_le_mul_of_nonneg_right hq3R hy3
            have hm4 := mul_le_mul_of_nonneg_right hq4R hy4
            have hm5 := mul_le_mul_of_nonneg_right hq5R hy5
            have hsub2 : 2 * (b_ij : ℝ) * (s - (slo : ℝ)) ≤
                ((it.q0 : ℝ) + (it2.q0 : ℝ)) * ((M : ℝ) * x 0 - (b.l0 : ℝ)) +
                ((it.q1 : ℝ) + (it2.q1 : ℝ)) * ((M : ℝ) * x 1 - (b.l1 : ℝ)) +
                ((it.q2 : ℝ) + (it2.q2 : ℝ)) * ((M : ℝ) * x 2 - (b.l2 : ℝ)) +
                ((it.q3 : ℝ) + (it2.q3 : ℝ)) * ((M : ℝ) * x 3 - (b.l3 : ℝ)) +
                ((it.q4 : ℝ) + (it2.q4 : ℝ)) * ((M : ℝ) * x 4 - (b.l4 : ℝ)) +
                ((it.q5 : ℝ) + (it2.q5 : ℝ)) * ((M : ℝ) * x 5 - (b.l5 : ℝ)) := by
              rw [hs_eq]; linarith only [hm0, hm1, hm2, hm3, hm4, hm5]
            linarith only [hp0R, hsub2]
          have hsec_nn : 0 ≤ (M : ℝ) * (a_ij : ℝ) - (b_ij : ℝ) * s := by
            have h1 : (b_ij : ℝ) * (shi : ℝ) ≤ (M : ℝ) * (a_ij : ℝ) := by exact_mod_cast hnn_hi
            have hbnn : (0 : ℝ) ≤ (b_ij : ℝ) := Nat.cast_nonneg _
            have h2 := mul_le_mul_of_nonneg_left hs_hi hbnn
            linarith only [h1, h2]
          refine ⟨2 * ((M : ℝ) * (a_ij : ℝ) - (b_ij : ℝ) * s) / (M : ℝ) ^ 2, by positivity, ?_, ?_⟩
          · exact (le_div_iff₀ hM2).mpr (by linarith only [hlin])
          · have hM4 : (0 : ℝ) < ((M : ℝ) ^ 2) ^ 2 := by positivity
            rw [div_pow, div_le_iff₀ hM4]
            have h4 : 4 * (1 - pairDistReal it.lab it2.lab x) * ((M : ℝ) ^ 2) ^ 2 =
                4 * ((M : ℝ) ^ 3 * ((M : ℝ) - s)) := by
              simp only [s]; ring
            have h5 : (2 * ((M : ℝ) * (a_ij : ℝ) - (b_ij : ℝ) * s)) ^ 2 =
                4 * ((M : ℝ) * (a_ij : ℝ) - (b_ij : ℝ) * s) ^ 2 := by ring
            linarith only [hsec, h4, h5]
      · exact hih it2 htl

private lemma checkAffPairs_sound {b : Box} {x : Fin 6 → ℝ} (hb : b.Holds x)
    {items : List AffItem} {secs : List (Nat × Nat)}
    (hlh0 : b.l0 ≤ b.h0) (hlh1 : b.l1 ≤ b.h1) (hlh2 : b.l2 ≤ b.h2)
    (hlh3 : b.l3 ≤ b.h3) (hlh4 : b.l4 ≤ b.h4) (hlh5 : b.l5 ≤ b.h5)
    (h : checkAffPairs b (b.h0 - b.l0) (b.h1 - b.l1) (b.h2 - b.l2)
           (b.h3 - b.l3) (b.h4 - b.l4) (b.h5 - b.l5) items secs = true) :
    let rps := items.map (fun it => (it.lab, evalAffW b x it))
    (∀ p ∈ rps, p.1 < 15 ∧ 0 < p.2 ∧ p.2 ≤ 1) ∧
    (rps.map Prod.fst).Nodup ∧
    rps.Pairwise (fun p q => pairDistReal p.1 q.1 x < 1 ∧
      (p.2 + q.2) ^ 2 ≤ 4 * (1 - pairDistReal p.1 q.1 x)) := by
  induction items generalizing secs with
  | nil =>
    cases secs with
    | nil => simp
    | cons _ _ => simp [checkAffPairs] at h
  | cons hd tl ih =>
    simp only [checkAffPairs] at h
    split_ifs at h with hcond
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨⟨hlab, hp0⟩, hpM⟩, hdrop⟩ := hcond
    cases hone_eq : checkAffOne b hd tl secs with
    | none => rw [hone_eq] at h; simp at h
    | some secs' =>
      rw [hone_eq] at h
      obtain ⟨ih1, ih2, ih3⟩ := ih h
      have hone := checkAffOne_sound hb hone_eq
      obtain ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hl5,hh5⟩⟩ := hb
      have hM := M_pos_real
      have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM
      have hpos_hd : 0 < evalAffW b x hd := by
        unfold evalAffW
        apply div_pos _ hM2
        have hdropR : ((hd.q0 : ℝ) * ((b.h0 - b.l0 : Nat) : ℝ) +
            (hd.q1 : ℝ) * ((b.h1 - b.l1 : Nat) : ℝ) +
            (hd.q2 : ℝ) * ((b.h2 - b.l2 : Nat) : ℝ) +
            (hd.q3 : ℝ) * ((b.h3 - b.l3 : Nat) : ℝ) +
            (hd.q4 : ℝ) * ((b.h4 - b.l4 : Nat) : ℝ) +
            (hd.q5 : ℝ) * ((b.h5 - b.l5 : Nat) : ℝ)) < (M : ℝ) * (hd.p : ℝ) := by
          have := nlt_true_lt hdrop
          exact_mod_cast this
        rw [Nat.cast_sub hlh0, Nat.cast_sub hlh1, Nat.cast_sub hlh2,
            Nat.cast_sub hlh3, Nat.cast_sub hlh4, Nat.cast_sub hlh5] at hdropR
        have hq0 : (0 : ℝ) ≤ (hd.q0 : ℝ) := Nat.cast_nonneg _
        have hq1 : (0 : ℝ) ≤ (hd.q1 : ℝ) := Nat.cast_nonneg _
        have hq2 : (0 : ℝ) ≤ (hd.q2 : ℝ) := Nat.cast_nonneg _
        have hq3 : (0 : ℝ) ≤ (hd.q3 : ℝ) := Nat.cast_nonneg _
        have hq4 : (0 : ℝ) ≤ (hd.q4 : ℝ) := Nat.cast_nonneg _
        have hq5 : (0 : ℝ) ≤ (hd.q5 : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hle1_hd : evalAffW b x hd ≤ 1 := by
        unfold evalAffW
        rw [div_le_one hM2]
        have hpMR : (hd.p : ℝ) ≤ (M : ℝ) := by exact_mod_cast ble_true_le hpM
        have hy0 : 0 ≤ (M : ℝ) * x 0 - (b.l0 : ℝ) := sub_nonneg.mpr hl0
        have hy1 : 0 ≤ (M : ℝ) * x 1 - (b.l1 : ℝ) := sub_nonneg.mpr hl1
        have hy2 : 0 ≤ (M : ℝ) * x 2 - (b.l2 : ℝ) := sub_nonneg.mpr hl2
        have hy3 : 0 ≤ (M : ℝ) * x 3 - (b.l3 : ℝ) := sub_nonneg.mpr hl3
        have hy4 : 0 ≤ (M : ℝ) * x 4 - (b.l4 : ℝ) := sub_nonneg.mpr hl4
        have hy5 : 0 ≤ (M : ℝ) * x 5 - (b.l5 : ℝ) := sub_nonneg.mpr hl5
        have hq0 : (0 : ℝ) ≤ (hd.q0 : ℝ) := Nat.cast_nonneg _
        have hq1 : (0 : ℝ) ≤ (hd.q1 : ℝ) := Nat.cast_nonneg _
        have hq2 : (0 : ℝ) ≤ (hd.q2 : ℝ) := Nat.cast_nonneg _
        have hq3 : (0 : ℝ) ≤ (hd.q3 : ℝ) := Nat.cast_nonneg _
        have hq4 : (0 : ℝ) ≤ (hd.q4 : ℝ) := Nat.cast_nonneg _
        have hq5 : (0 : ℝ) ≤ (hd.q5 : ℝ) := Nat.cast_nonneg _
        nlinarith
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨nlt_true_lt hlab, hpos_hd, hle1_hd⟩
        · exact ih1 p hmem
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, ih2⟩
        rintro ⟨⟨lb, wr⟩, hmem, heq⟩
        obtain ⟨it2, hmem', hpeq⟩ := hmem
        injection hpeq with h1 _
        subst h1
        exact (hone it2 hmem').1 heq.symm
      · simp only [List.map_cons, List.pairwise_cons, List.mem_map]
        refine ⟨?_, ih3⟩
        rintro _ ⟨it2, hmem, rfl⟩
        obtain ⟨_, hlt, r, hr0, hle_r, hr_sq⟩ := hone it2 hmem
        have hpos_it2 : 0 < evalAffW b x it2 :=
          (ih1 (it2.lab, evalAffW b x it2) (List.mem_map.mpr ⟨it2, hmem, rfl⟩)).2.1
        have hsum_nn : 0 ≤ evalAffW b x hd + evalAffW b x it2 := by linarith
        have hsq_le : (evalAffW b x hd + evalAffW b x it2) ^ 2 ≤ r ^ 2 := by nlinarith
        exact ⟨hlt, hsq_le.trans hr_sq⟩

private lemma evalAffW_sum_eq (b : Box) (x : Fin 6 → ℝ) (items : List AffItem) :
    ((items.map (fun it => (it.lab, evalAffW b x it))).map Prod.snd).sum =
      ((M : ℝ) * (sumAffP items : ℝ) -
        ((sumAffQ 0 items : ℝ) * ((M : ℝ) * x 0 - (b.l0 : ℝ)) +
         (sumAffQ 1 items : ℝ) * ((M : ℝ) * x 1 - (b.l1 : ℝ)) +
         (sumAffQ 2 items : ℝ) * ((M : ℝ) * x 2 - (b.l2 : ℝ)) +
         (sumAffQ 3 items : ℝ) * ((M : ℝ) * x 3 - (b.l3 : ℝ)) +
         (sumAffQ 4 items : ℝ) * ((M : ℝ) * x 4 - (b.l4 : ℝ)) +
         (sumAffQ 5 items : ℝ) * ((M : ℝ) * x 5 - (b.l5 : ℝ)))) / (M : ℝ) ^ 2 := by
  induction items with
  | nil => simp [sumAffP, sumAffQ]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, sumAffP, sumAffQ, Nat.cast_add]
    rw [ih]
    unfold evalAffW
    ring

private lemma nat_sub_mul_ge (A B y w : ℝ) (hy : 0 ≤ y) (hyw : y ≤ w) :
    A * y ≤ B * y + (max 0 (A - B)) * w := by
  by_cases h : A ≤ B
  · have hm : max 0 (A - B) = 0 := max_eq_left (by linarith)
    rw [hm, zero_mul, add_zero]; nlinarith
  · push Not at h
    have hm : max 0 (A - B) = A - B := max_eq_right (by linarith)
    rw [hm]; nlinarith

private lemma nat_cast_sub_eq_max (a b : Nat) :
    ((a - b : Nat) : ℝ) = max (0 : ℝ) ((a : ℝ) - (b : ℝ)) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · push Not at h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero,
      max_eq_left (sub_nonpos.mpr (by exact_mod_cast h.le))]

/-- Soundness of `checkAffLeaf`. -/
private lemma checkAffLeaf_sound {U0 lam Jmax Jmin : Nat} {b : Box} {x : Fin 6 → ℝ}
    (hv : ValidPoint U0 lam Jmax Jmin x) (hb : b.Holds x)
    {items : List AffItem} {secs : List (Nat × Nat)} {mu : Nat}
    (h : checkAffLeaf U0 Jmax b items secs mu = true) : False := by
  have ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hl5,hh5⟩⟩ := hb
  have hlh0 : b.l0 ≤ b.h0 := by exact_mod_cast hl0.trans hh0
  have hlh1 : b.l1 ≤ b.h1 := by exact_mod_cast hl1.trans hh1
  have hlh2 : b.l2 ≤ b.h2 := by exact_mod_cast hl2.trans hh2
  have hlh3 : b.l3 ≤ b.h3 := by exact_mod_cast hl3.trans hh3
  have hlh4 : b.l4 ≤ b.h4 := by exact_mod_cast hl4.trans hh4
  have hlh5 : b.l5 ≤ b.h5 := by exact_mod_cast hl5.trans hh5
  have hnot_empty : (nlt b.h0 b.l0 || nlt b.h1 b.l1 || nlt b.h2 b.l2 ||
      nlt b.h3 b.l3 || nlt b.h4 b.l4 || nlt b.h5 b.l5) = false := by
    have f : ∀ a c : Nat, a ≤ c → nlt c a = false := fun a c hac => by
      cases h' : nlt c a
      · rfl
      · exact absurd (nlt_true_lt h') (not_lt.mpr hac)
    simp [f _ _ hlh0, f _ _ hlh1, f _ _ hlh2, f _ _ hlh3, f _ _ hlh4, f _ _ hlh5]
  simp only [checkAffLeaf, hnot_empty, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h with hP hPairs hdet
  · have hdl := det_lo_le hb
    have hgt : (Jmax : ℝ) < (detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 : ℝ) := by
      exact_mod_cast nlt_true_lt hdet
    linarith [hv.detHi]
  · simp only [Bool.not_eq_true'] at hP hPairs
    have hUP : U0 < sumAffP items := nlt_true_lt (by cases h' : nlt U0 (sumAffP items) <;> simp_all)
    have hPairsT : checkAffPairs b (b.h0 - b.l0) (b.h1 - b.l1) (b.h2 - b.l2)
        (b.h3 - b.l3) (b.h4 - b.l4) (b.h5 - b.l5) items secs = true := by
      cases h' : checkAffPairs b (b.h0 - b.l0) (b.h1 - b.l1) (b.h2 - b.l2)
        (b.h3 - b.l3) (b.h4 - b.l4) (b.h5 - b.l5) items secs <;> simp_all
    have hdl_le : detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 ≤ Jmax := by
      by_contra! hgt
      have : nlt Jmax (detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5) = true := Nat.ble_eq_true_of_le hgt
      exact hdet this
    obtain ⟨hp1, hp2, hp3⟩ := checkAffPairs_sound hb hlh0 hlh1 hlh2 hlh3 hlh4 hlh5 hPairsT
    have hsamp := hv.samp _ hp1 hp2 hp3
    rw [evalAffW_sum_eq] at hsamp
    -- Combine `hsamp` with Taylor lower bound on `detReal` and knapsack inequality `h`!
    set y0 := (M : ℝ) * x 0 - (b.l0 : ℝ)
    set y1 := (M : ℝ) * x 1 - (b.l1 : ℝ)
    set y2 := (M : ℝ) * x 2 - (b.l2 : ℝ)
    set y3 := (M : ℝ) * x 3 - (b.l3 : ℝ)
    set y4 := (M : ℝ) * x 4 - (b.l4 : ℝ)
    set y5 := (M : ℝ) * x 5 - (b.l5 : ℝ)
    have hy0 : 0 ≤ y0 := sub_nonneg.mpr hl0
    have hy1 : 0 ≤ y1 := sub_nonneg.mpr hl1
    have hy2 : 0 ≤ y2 := sub_nonneg.mpr hl2
    have hy3 : 0 ≤ y3 := sub_nonneg.mpr hl3
    have hy4 : 0 ≤ y4 := sub_nonneg.mpr hl4
    have hy5 : 0 ≤ y5 := sub_nonneg.mpr hl5
    have hyw0 : y0 ≤ ((b.h0 - b.l0 : Nat) : ℝ) := by rw [Nat.cast_sub hlh0]; linarith
    have hyw1 : y1 ≤ ((b.h1 - b.l1 : Nat) : ℝ) := by rw [Nat.cast_sub hlh1]; linarith
    have hyw2 : y2 ≤ ((b.h2 - b.l2 : Nat) : ℝ) := by rw [Nat.cast_sub hlh2]; linarith
    have hyw3 : y3 ≤ ((b.h3 - b.l3 : Nat) : ℝ) := by rw [Nat.cast_sub hlh3]; linarith
    have hyw4 : y4 ≤ ((b.h4 - b.l4 : Nat) : ℝ) := by rw [Nat.cast_sub hlh4]; linarith
    have hyw5 : y5 ≤ ((b.h5 - b.l5 : Nat) : ℝ) := by rw [Nat.cast_sub hlh5]; linarith
    -- Linearized determinant inequality: `∑ d_e * y_e ≤ Jmax - detExact l`
    have htay := detReal_taylor_ge b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 y0 y1 y2 y3 y4 y5
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hy0 hy1 hy2 hy3 hy4 hy5
    have hdet_eq : detReal (fun e => match e with
        | 0 => (b.l0 : ℝ) + y0 | 1 => (b.l1 : ℝ) + y1 | 2 => (b.l2 : ℝ) + y2
        | 3 => (b.l3 : ℝ) + y3 | 4 => (b.l4 : ℝ) + y4 | 5 => (b.l5 : ℝ) + y5) =
        (M : ℝ) ^ 3 * detReal x := by
      rw [← detReal_scale]
      congr 1; funext e; fin_cases e <;> simp [y0, y1, y2, y3, y4, y5]
    rw [hdet_eq, ← detExact_cast] at htay
    have hlin_det :
        (det0 b.l1 b.l2 b.l3 b.l4 b.l5 : ℝ) * y0 +
        (det1 b.l0 b.l2 b.l3 b.l4 b.l5 : ℝ) * y1 +
        (det2 b.l0 b.l1 b.l3 b.l4 b.l5 : ℝ) * y2 +
        (det3 b.l0 b.l1 b.l2 b.l4 b.l5 : ℝ) * y3 +
        (det4 b.l0 b.l1 b.l2 b.l3 b.l5 : ℝ) * y4 +
        (det5 b.l0 b.l1 b.l2 b.l3 b.l4 : ℝ) * y5 ≤
        ((Jmax - detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 : Nat) : ℝ) := by
      rw [Nat.cast_sub hdl_le]
      simp only [det0, det1, det2, det3, det4, det5]
      push_cast
      linarith [hv.detHi]
    -- Knapsack bound from `h`!
    have hlt_R :
        ((mu : ℝ) * ((Jmax - detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 : Nat) : ℝ) +
          ((Kmu * sumAffQ 0 items - mu * det0 b.l1 b.l2 b.l3 b.l4 b.l5 : Nat) : ℝ) * ((b.h0 - b.l0 : Nat) : ℝ) +
          ((Kmu * sumAffQ 1 items - mu * det1 b.l0 b.l2 b.l3 b.l4 b.l5 : Nat) : ℝ) * ((b.h1 - b.l1 : Nat) : ℝ) +
          ((Kmu * sumAffQ 2 items - mu * det2 b.l0 b.l1 b.l3 b.l4 b.l5 : Nat) : ℝ) * ((b.h2 - b.l2 : Nat) : ℝ) +
          ((Kmu * sumAffQ 3 items - mu * det3 b.l0 b.l1 b.l2 b.l4 b.l5 : Nat) : ℝ) * ((b.h3 - b.l3 : Nat) : ℝ) +
          ((Kmu * sumAffQ 4 items - mu * det4 b.l0 b.l1 b.l2 b.l3 b.l5 : Nat) : ℝ) * ((b.h4 - b.l4 : Nat) : ℝ) +
          ((Kmu * sumAffQ 5 items - mu * det5 b.l0 b.l1 b.l2 b.l3 b.l4 : Nat) : ℝ) * ((b.h5 - b.l5 : Nat) : ℝ)) <
        (Kmu : ℝ) * (M : ℝ) * ((sumAffP items - U0 : Nat) : ℝ) := by
      have := nlt_true_lt h
      exact_mod_cast this
    rw [Nat.cast_sub hUP.le] at hlt_R
    have hk0 := nat_sub_mul_ge ((Kmu : ℝ) * sumAffQ 0 items) ((mu : ℝ) * det0 b.l1 b.l2 b.l3 b.l4 b.l5) y0 _ hy0 hyw0
    have hk1 := nat_sub_mul_ge ((Kmu : ℝ) * sumAffQ 1 items) ((mu : ℝ) * det1 b.l0 b.l2 b.l3 b.l4 b.l5) y1 _ hy1 hyw1
    have hk2 := nat_sub_mul_ge ((Kmu : ℝ) * sumAffQ 2 items) ((mu : ℝ) * det2 b.l0 b.l1 b.l3 b.l4 b.l5) y2 _ hy2 hyw2
    have hk3 := nat_sub_mul_ge ((Kmu : ℝ) * sumAffQ 3 items) ((mu : ℝ) * det3 b.l0 b.l1 b.l2 b.l4 b.l5) y3 _ hy3 hyw3
    have hk4 := nat_sub_mul_ge ((Kmu : ℝ) * sumAffQ 4 items) ((mu : ℝ) * det4 b.l0 b.l1 b.l2 b.l3 b.l5) y4 _ hy4 hyw4
    have hk5 := nat_sub_mul_ge ((Kmu : ℝ) * sumAffQ 5 items) ((mu : ℝ) * det5 b.l0 b.l1 b.l2 b.l3 b.l4) y5 _ hy5 hyw5
    have hsub0 : ((Kmu * sumAffQ 0 items - mu * det0 b.l1 b.l2 b.l3 b.l4 b.l5 : Nat) : ℝ) =
        max 0 ((Kmu : ℝ) * sumAffQ 0 items - (mu : ℝ) * det0 b.l1 b.l2 b.l3 b.l4 b.l5) := by
      rw [nat_cast_sub_eq_max, Nat.cast_mul, Nat.cast_mul]
    have hsub1 : ((Kmu * sumAffQ 1 items - mu * det1 b.l0 b.l2 b.l3 b.l4 b.l5 : Nat) : ℝ) =
        max 0 ((Kmu : ℝ) * sumAffQ 1 items - (mu : ℝ) * det1 b.l0 b.l2 b.l3 b.l4 b.l5) := by
      rw [nat_cast_sub_eq_max, Nat.cast_mul, Nat.cast_mul]
    have hsub2 : ((Kmu * sumAffQ 2 items - mu * det2 b.l0 b.l1 b.l3 b.l4 b.l5 : Nat) : ℝ) =
        max 0 ((Kmu : ℝ) * sumAffQ 2 items - (mu : ℝ) * det2 b.l0 b.l1 b.l3 b.l4 b.l5) := by
      rw [nat_cast_sub_eq_max, Nat.cast_mul, Nat.cast_mul]
    have hsub3 : ((Kmu * sumAffQ 3 items - mu * det3 b.l0 b.l1 b.l2 b.l4 b.l5 : Nat) : ℝ) =
        max 0 ((Kmu : ℝ) * sumAffQ 3 items - (mu : ℝ) * det3 b.l0 b.l1 b.l2 b.l4 b.l5) := by
      rw [nat_cast_sub_eq_max, Nat.cast_mul, Nat.cast_mul]
    have hsub4 : ((Kmu * sumAffQ 4 items - mu * det4 b.l0 b.l1 b.l2 b.l3 b.l5 : Nat) : ℝ) =
        max 0 ((Kmu : ℝ) * sumAffQ 4 items - (mu : ℝ) * det4 b.l0 b.l1 b.l2 b.l3 b.l5) := by
      rw [nat_cast_sub_eq_max, Nat.cast_mul, Nat.cast_mul]
    have hsub5 : ((Kmu * sumAffQ 5 items - mu * det5 b.l0 b.l1 b.l2 b.l3 b.l4 : Nat) : ℝ) =
        max 0 ((Kmu : ℝ) * sumAffQ 5 items - (mu : ℝ) * det5 b.l0 b.l1 b.l2 b.l3 b.l4) := by
      rw [nat_cast_sub_eq_max, Nat.cast_mul, Nat.cast_mul]
    rw [hsub0, hsub1, hsub2, hsub3, hsub4, hsub5] at hlt_R
    have hmu_nn : (0 : ℝ) ≤ (mu : ℝ) := Nat.cast_nonneg _
    have hmu_det : (mu : ℝ) * ((det0 b.l1 b.l2 b.l3 b.l4 b.l5 : ℝ) * y0 +
        (det1 b.l0 b.l2 b.l3 b.l4 b.l5 : ℝ) * y1 +
        (det2 b.l0 b.l1 b.l3 b.l4 b.l5 : ℝ) * y2 +
        (det3 b.l0 b.l1 b.l2 b.l4 b.l5 : ℝ) * y3 +
        (det4 b.l0 b.l1 b.l2 b.l3 b.l5 : ℝ) * y4 +
        (det5 b.l0 b.l1 b.l2 b.l3 b.l4 : ℝ) * y5) ≤
        (mu : ℝ) * ((Jmax - detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_left hlin_det hmu_nn
    have hK_strict : (Kmu : ℝ) * ((sumAffQ 0 items : ℝ) * y0 + (sumAffQ 1 items : ℝ) * y1 +
        (sumAffQ 2 items : ℝ) * y2 + (sumAffQ 3 items : ℝ) * y3 +
        (sumAffQ 4 items : ℝ) * y4 + (sumAffQ 5 items : ℝ) * y5) <
        (Kmu : ℝ) * ((M : ℝ) * ((sumAffP items : ℝ) - (U0 : ℝ))) := by
      linarith only [hk0, hk1, hk2, hk3, hk4, hk5, hmu_det, hlt_R]
    have hM := M_pos_real
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM
    have hK := Kmu_pos_real
    have hQ_lt : (sumAffQ 0 items : ℝ) * y0 + (sumAffQ 1 items : ℝ) * y1 +
        (sumAffQ 2 items : ℝ) * y2 + (sumAffQ 3 items : ℝ) * y3 +
        (sumAffQ 4 items : ℝ) * y4 + (sumAffQ 5 items : ℝ) * y5 <
        (M : ℝ) * ((sumAffP items : ℝ) - (U0 : ℝ)) :=
      lt_of_mul_lt_mul_left hK_strict hK.le
    have hsamp' : (M : ℝ) * (sumAffP items : ℝ) -
        ((sumAffQ 0 items : ℝ) * y0 + (sumAffQ 1 items : ℝ) * y1 +
         (sumAffQ 2 items : ℝ) * y2 + (sumAffQ 3 items : ℝ) * y3 +
         (sumAffQ 4 items : ℝ) * y4 + (sumAffQ 5 items : ℝ) * y5) ≤
        (M : ℝ) * (U0 : ℝ) := by
      have h1 := (div_le_iff₀ hM2).mp hsamp
      have h2 : (U0 : ℝ) / (M : ℝ) * (M : ℝ) ^ 2 = (M : ℝ) * (U0 : ℝ) := by field_simp
      linarith only [h1, h2]
    linarith only [hQ_lt, hsamp']

/-- Master soundness theorem: if `checkCert U0 lam Jmax Jmin b c = true`, then no
`ValidPoint U0 lam Jmax Jmin x` can lie in box `b`. -/
theorem checkCert_sound {U0 lam Jmax Jmin : Nat} {x : Fin 6 → ℝ}
    (hv : ValidPoint U0 lam Jmax Jmin x) :
    ∀ (c : Cert) (b : Box), b.Holds x → checkCert U0 lam Jmax Jmin b c = true → False := by
  intro c
  induction c with
  | cut j =>
    intro b hb h
    simp only [checkCert, Bool.and_eq_true] at h
    obtain ⟨⟨hj0, hj7⟩, hlt⟩ := h
    have h1 := hv.cuts j (nlt_true_lt hj0) (ble_true_le hj7)
    have h2 := cutVal_ge hb j
    have h3 : (cutVal j b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) < (lam : ℝ) := by
      exact_mod_cast nlt_true_lt hlt
    linarith
  | ord e =>
    intro b hb h
    simp only [checkCert] at h
    have hlt : (b.getHi e : ℝ) < (b.getLo e : ℝ) := by exact_mod_cast nlt_true_lt h
    obtain ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hl5,hh5⟩⟩ := hb
    match e with
    | 0 | 1 | 2 | 3 | 4 => simp only [Box.getHi, Box.getLo] at hlt; linarith
    | _ + 5 => simp only [Box.getHi, Box.getLo] at hlt; linarith
  | detHi =>
    intro b hb h
    simp only [checkCert] at h
    have h1 := det_lo_le hb
    have h2 : (Jmax : ℝ) < (detExact b.l0 b.l1 b.l2 b.l3 b.l4 b.l5 : ℝ) := by
      exact_mod_cast nlt_true_lt h
    linarith [hv.detHi]
  | detLo =>
    intro b hb h
    simp only [checkCert] at h
    have h1 := det_hi_ge hb hv.nonneg
    have h2 : (detExact b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) < (Jmin : ℝ) := by
      exact_mod_cast nlt_true_lt h
    linarith [hv.detLo]
  | tightenOrd sub ih =>
    intro b hb h
    simp only [checkCert] at h
    apply ih _ _ h
    obtain ⟨⟨hl0,hh0⟩,⟨hl1,hh1⟩,⟨hl2,hh2⟩,⟨hl3,hh3⟩,⟨hl4,hh4⟩,⟨hl5,hh5⟩⟩ := hb
    have hM := M_pos_real.le
    have ho1 : (M : ℝ) * x 1 ≤ (M : ℝ) * x 0 := mul_le_mul_of_nonneg_left hv.ord1 hM
    have ho2 : (M : ℝ) * x 2 ≤ (M : ℝ) * x 1 := mul_le_mul_of_nonneg_left hv.ord2 hM
    have ho3 : (M : ℝ) * x 3 ≤ (M : ℝ) * x 1 := mul_le_mul_of_nonneg_left hv.ord3 hM
    have ho4 : (M : ℝ) * x 4 ≤ (M : ℝ) * x 1 := mul_le_mul_of_nonneg_left hv.ord4 hM
    have ho5 : (M : ℝ) * x 5 ≤ (M : ℝ) * x 0 := mul_le_mul_of_nonneg_left hv.ord5 hM
    simp only [Box.Holds, nmin_eq_min, nmax_eq_max, Nat.cast_min, Nat.cast_max]
    refine ⟨⟨?_, hh0⟩, ⟨?_, ?_⟩, ⟨hl2, ?_⟩, ⟨hl3, ?_⟩, ⟨hl4, ?_⟩, ⟨hl5, ?_⟩⟩
    · simp only [max_le_iff]; exact ⟨hl0, ⟨hl1.trans ho1, hl2.trans (ho2.trans ho1), hl3.trans (ho3.trans ho1), hl4.trans (ho4.trans ho1)⟩, hl5.trans ho5⟩
    · simp only [max_le_iff]; exact ⟨hl1, hl2.trans ho2, hl3.trans ho3, hl4.trans ho4⟩
    · simp only [le_min_iff]; exact ⟨hh1, ho1.trans hh0⟩
    · simp only [le_min_iff]; exact ⟨⟨hh2, (ho2.trans ho1).trans hh0⟩, ho2.trans hh1, (ho2.trans ho1).trans hh0⟩
    · simp only [le_min_iff]; exact ⟨⟨hh3, (ho3.trans ho1).trans hh0⟩, ho3.trans hh1, (ho3.trans ho1).trans hh0⟩
    · simp only [le_min_iff]; exact ⟨⟨hh4, (ho4.trans ho1).trans hh0⟩, ho4.trans hh1, (ho4.trans ho1).trans hh0⟩
    · simp only [le_min_iff]; exact ⟨hh5, ho5.trans hh0⟩
  | cutLo j e newLo sub ih =>
    intro b hb h
    simp only [checkCert] at h
    split_ifs at h with hcond
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨⟨hj0, hj7⟩, hedge⟩, hcheck⟩ := hcond
    have hcut := hv.cuts j (nlt_true_lt hj0) (ble_true_le hj7)
    have hnew := cutLo_valid hb (nlt_true_lt hj0) (ble_true_le hj7) hedge hcut (ble_true_le hcheck)
    have hold : (b.getLo e : ℝ) ≤ (M : ℝ) * xAt x e := by
      obtain ⟨⟨hl0,_⟩,⟨hl1,_⟩,⟨hl2,_⟩,⟨hl3,_⟩,⟨hl4,_⟩,⟨hl5,_⟩⟩ := hb
      match e with
      | 0 | 1 | 2 | 3 | 4 => simp [Box.getLo, xAt]; assumption
      | _ + 5 => simp [Box.getLo, xAt]; exact hl5
    apply ih _ (holds_setLo hb ?_) h
    rw [nmax_eq_max, Nat.cast_max]; exact max_le hold hnew
  | detBoundHi e newHi sub ih =>
    intro b hb h
    simp only [checkCert] at h
    split_ifs at h with hcond
    have hgt : (Jmax : ℝ) < (detExact (b.setLo e newHi).l0 (b.setLo e newHi).l1
        (b.setLo e newHi).l2 (b.setLo e newHi).l3 (b.setLo e newHi).l4 (b.setLo e newHi).l5 : ℝ) := by
      exact_mod_cast nlt_true_lt hcond
    have hle_new : (M : ℝ) * xAt x e ≤ (newHi : ℝ) := by
      by_contra! hbig
      have hholds' := holds_setLo hb hbig.le
      have hdet' := det_lo_le hholds'
      linarith [hv.detHi]
    have hold : (M : ℝ) * xAt x e ≤ (b.getHi e : ℝ) := by
      obtain ⟨⟨_,hh0⟩,⟨_,hh1⟩,⟨_,hh2⟩,⟨_,hh3⟩,⟨_,hh4⟩,⟨_,hh5⟩⟩ := hb
      match e with
      | 0 | 1 | 2 | 3 | 4 => simp [Box.getHi, xAt]; assumption
      | _ + 5 => simp [Box.getHi, xAt]; exact hh5
    apply ih _ (holds_setHi hb ?_) h
    rw [nmin_eq_min, Nat.cast_min]; exact le_min hold hle_new
  | detBoundLo e newLo sub ih =>
    intro b hb h
    simp only [checkCert] at h
    split_ifs at h with hcond
    have hlt : (detExact (b.setHi e newLo).h0 (b.setHi e newLo).h1
        (b.setHi e newLo).h2 (b.setHi e newLo).h3 (b.setHi e newLo).h4 (b.setHi e newLo).h5 : ℝ) < (Jmin : ℝ) := by
      exact_mod_cast nlt_true_lt hcond
    have hge_new : (newLo : ℝ) ≤ (M : ℝ) * xAt x e := by
      by_contra! hsmall
      have hholds' := holds_setHi hb hsmall.le
      have hdet' := det_hi_ge hholds' hv.nonneg
      linarith [hv.detLo]
    have hold : (b.getLo e : ℝ) ≤ (M : ℝ) * xAt x e := by
      obtain ⟨⟨hl0,_⟩,⟨hl1,_⟩,⟨hl2,_⟩,⟨hl3,_⟩,⟨hl4,_⟩,⟨hl5,_⟩⟩ := hb
      match e with
      | 0 | 1 | 2 | 3 | 4 => simp [Box.getLo, xAt]; assumption
      | _ + 5 => simp [Box.getLo, xAt]; exact hl5
    apply ih _ (holds_setLo hb ?_) h
    rw [nmax_eq_max, Nat.cast_max]; exact max_le hold hge_new
  | split e mid l r ihl ihr =>
    intro b hb h
    simp only [checkCert] at h
    split_ifs at h with hl
    rcases le_total ((M : ℝ) * xAt x e) (mid : ℝ) with h1 | h2
    · exact ihl _ (holds_setHi hb h1) hl
    · exact ihr _ (holds_setLo hb h2) h
  | sampConst ps =>
    intro b hb h
    simp only [checkCert, Bool.and_eq_true] at h
    obtain ⟨hsum, hpairs⟩ := h
    obtain ⟨hp1, hp2, hp3⟩ := checkConstPairs_sound hb hpairs
    have hsamp := hv.samp _ hp1 hp2 hp3
    rw [← sumConstW_eq] at hsamp
    have hgt : (U0 : ℝ) < (sumConstW ps : ℝ) := by exact_mod_cast nlt_true_lt hsum
    have hM := M_pos_real
    have : (U0 : ℝ) / (M : ℝ) < (sumConstW ps : ℝ) / (M : ℝ) := div_lt_div_of_pos_right hgt hM
    linarith
  | sampAff items secs mu =>
    intro b hb h
    simp only [checkCert] at h
    exact checkAffLeaf_sound hv hb h

end ThreePeriodsSeven.CertCore

