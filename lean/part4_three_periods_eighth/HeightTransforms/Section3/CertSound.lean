-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.CertCore

/-!
# Section 3.3: Soundness of the integer split-tree certificate

Proves that if `verifyCert J U0 rootBox cert = true` for `L0 / 1000 ≤ u ≤ U0 / 1000`
and `J = ⌊10^6 M^3 / (4 L0^2)⌋`, then every real conorm tuple `x : Fin 6 → ℝ`
satisfying the Section 3.2 hypotheses (`0 ≤ x_k ≤ 0.73`, order `x_0 ≥ x_k`,
`x_1 ≥ x_2, x_3, x_4`, all 7 binary cuts `≥ 0.2809`, and `det6R x = 1 / (4 u^2)`)
satisfies the triangle criterion `(1)` for some pair among the 15 labels.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section3

set_option autoImplicit false

open Real

/-- Real quadratic form `B_x(c_i - c_j)` for two of the 15 coefficient labels. -/
def pairLenR (i j : Fin 15) (x : Fin 6 → ℝ) : ℝ :=
  (edgeCost i j 0 : ℝ) * x 0 + (edgeCost i j 1 : ℝ) * x 1 +
  (edgeCost i j 2 : ℝ) * x 2 + (edgeCost i j 3 : ℝ) * x 3 +
  (edgeCost i j 4 : ℝ) * x 4 + (edgeCost i j 5 : ℝ) * x 5

/-- Real conorms `x` satisfy the Section 3.2 hypotheses at parameter `u`. -/
structure ValidConorm (u : ℝ) (x : Fin 6 → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ x k
  upper73 : ∀ k, x k ≤ 73 / 100
  ord0 : ∀ k, x k ≤ x 0
  ord12 : x 2 ≤ x 1
  ord13 : x 3 ≤ x 1
  ord14 : x 4 ≤ x 1
  cut1 : (2809 : ℝ) / 10000 ≤ x 0 + x 1 + x 2
  cut2 : (2809 : ℝ) / 10000 ≤ x 0 + x 3 + x 4
  cut3 : (2809 : ℝ) / 10000 ≤ x 1 + x 2 + x 3 + x 4
  cut4 : (2809 : ℝ) / 10000 ≤ x 1 + x 3 + x 5
  cut5 : (2809 : ℝ) / 10000 ≤ x 0 + x 2 + x 3 + x 5
  cut6 : (2809 : ℝ) / 10000 ≤ x 0 + x 1 + x 4 + x 5
  cut7 : (2809 : ℝ) / 10000 ≤ x 2 + x 4 + x 5
  det_eq : det6R x = 1 / (4 * u ^ 2)

/-- `M * x` lies in the closed integer box `b`. -/
def InBox (b : Box) (x : Fin 6 → ℝ) : Prop :=
  ∀ k : Fin 6, (b.lo k : ℝ) ≤ (M : ℝ) * x k ∧ (M : ℝ) * x k ≤ (b.hi k : ℝ)

/-- Triangle acceptance conclusion on the 15 labels in terms of `pairLenR`. -/
def ConormTriangle (u : ℝ) (x : Fin 6 → ℝ) : Prop :=
  ∃ imax i j : Fin 15,
    1 ≤ imax.val ∧ imax.val ≤ 7 ∧
    1 ≤ i.val ∧ i.val ≤ 7 ∧ i.val < j.val ∧
    pairLenR 0 imax x < 1 ∧
    pairLenR 0 i x < 1 ∧ pairLenR 0 j x < 1 ∧ pairLenR i j x < 1 ∧
    u / 2 < min (Real.sqrt (1 - pairLenR 0 i x))
              (min (Real.sqrt (1 - pairLenR 0 j x)) (Real.sqrt (1 - pairLenR i j x)))
            + Real.sqrt (1 - pairLenR 0 imax x) ∧
    u - 1 < Real.sqrt (1 - pairLenR 0 i x) +
            Real.sqrt (1 - pairLenR 0 j x) +
            Real.sqrt (1 - pairLenR i j x)

private theorem M_cast : (M : ℝ) = 1000000 := by
  unfold M
  norm_num

private theorem lam_cast : (lam : ℝ) = 280900 := by
  unfold lam
  norm_num

private theorem inBox_iff (b : Box) (x : Fin 6 → ℝ) :
    InBox b x ↔
      ((b.l0 : ℝ) ≤ (M : ℝ) * x 0 ∧ (M : ℝ) * x 0 ≤ (b.h0 : ℝ)) ∧
      ((b.l1 : ℝ) ≤ (M : ℝ) * x 1 ∧ (M : ℝ) * x 1 ≤ (b.h1 : ℝ)) ∧
      ((b.l2 : ℝ) ≤ (M : ℝ) * x 2 ∧ (M : ℝ) * x 2 ≤ (b.h2 : ℝ)) ∧
      ((b.l3 : ℝ) ≤ (M : ℝ) * x 3 ∧ (M : ℝ) * x 3 ≤ (b.h3 : ℝ)) ∧
      ((b.l4 : ℝ) ≤ (M : ℝ) * x 4 ∧ (M : ℝ) * x 4 ≤ (b.h4 : ℝ)) ∧
      ((b.l5 : ℝ) ≤ (M : ℝ) * x 5 ∧ (M : ℝ) * x 5 ≤ (b.h5 : ℝ)) := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · omega

private theorem max_lo_le {a b : Nat} {y : ℝ} (ha : (a : ℝ) ≤ y) (hb : (b : ℝ) ≤ y) :
    ((max a b : Nat) : ℝ) ≤ y := by
  rw [Nat.cast_max]
  exact max_le ha hb

private theorem le_min_hi {a b : Nat} {y : ℝ} (ha : y ≤ (a : ℝ)) (hb : y ≤ (b : ℝ)) :
    y ≤ ((min a b : Nat) : ℝ) := by
  rw [Nat.cast_min]
  exact le_min ha hb

private theorem cut_bound {y z : ℝ} {h r s : Nat}
    (hy0 : 0 ≤ y) (hz : z ≤ (r : ℝ)) (hcut : (lam : ℝ) ≤ y + z)
    (hs_eq : s = h + r) (hs_lam : lam ≤ s) :
    ((h - (s - lam) : Nat) : ℝ) ≤ y := by
  by_cases hd : s - lam ≤ h
  · have hsR : (s : ℝ) = (h : ℝ) + (r : ℝ) := by
      rw [hs_eq, Nat.cast_add]
    rw [Nat.cast_sub hd, Nat.cast_sub hs_lam]
    linarith
  · have hzero : h - (s - lam) = 0 := by omega
    rw [hzero, Nat.cast_zero]
    exact hy0

/-- Soundness of `tightenCutsFast`: if `x` is a valid conorm in `b`, then
`tightenCutsFast b = some b'` with `x` in `b'`. -/
theorem tightenCutsFast_sound {u : ℝ} {x : Fin 6 → ℝ} {b : Box}
    (hx : ValidConorm u x) (hb : InBox b x) :
    ∃ b', tightenCutsFast b = some b' ∧ InBox b' x := by
  obtain ⟨⟨hl0_0, hh0⟩, ⟨hl1_0, hh1⟩, ⟨hl2_0, hh2⟩, ⟨hl3_0, hh3⟩, ⟨hl4_0, hh4⟩, ⟨hl5_0, hh5⟩⟩ :=
    (inBox_iff b x).mp hb
  have hy0 : 0 ≤ (M : ℝ) * x 0 := mul_nonneg (Nat.cast_nonneg M) (hx.nonneg 0)
  have hy1 : 0 ≤ (M : ℝ) * x 1 := mul_nonneg (Nat.cast_nonneg M) (hx.nonneg 1)
  have hy2 : 0 ≤ (M : ℝ) * x 2 := mul_nonneg (Nat.cast_nonneg M) (hx.nonneg 2)
  have hy3 : 0 ≤ (M : ℝ) * x 3 := mul_nonneg (Nat.cast_nonneg M) (hx.nonneg 3)
  have hy4 : 0 ≤ (M : ℝ) * x 4 := mul_nonneg (Nat.cast_nonneg M) (hx.nonneg 4)
  have hy5 : 0 ≤ (M : ℝ) * x 5 := mul_nonneg (Nat.cast_nonneg M) (hx.nonneg 5)
  have hcut1 : (lam : ℝ) ≤ (M : ℝ) * x 0 + (M : ℝ) * x 1 + (M : ℝ) * x 2 := by
    have := hx.cut1; rw [lam_cast, M_cast]; linarith
  have hcut2 : (lam : ℝ) ≤ (M : ℝ) * x 0 + (M : ℝ) * x 3 + (M : ℝ) * x 4 := by
    have := hx.cut2; rw [lam_cast, M_cast]; linarith
  have hcut3 : (lam : ℝ) ≤ (M : ℝ) * x 1 + (M : ℝ) * x 2 + (M : ℝ) * x 3 + (M : ℝ) * x 4 := by
    have := hx.cut3; rw [lam_cast, M_cast]; linarith
  have hcut4 : (lam : ℝ) ≤ (M : ℝ) * x 1 + (M : ℝ) * x 3 + (M : ℝ) * x 5 := by
    have := hx.cut4; rw [lam_cast, M_cast]; linarith
  have hcut5 : (lam : ℝ) ≤ (M : ℝ) * x 0 + (M : ℝ) * x 2 + (M : ℝ) * x 3 + (M : ℝ) * x 5 := by
    have := hx.cut5; rw [lam_cast, M_cast]; linarith
  have hcut6 : (lam : ℝ) ≤ (M : ℝ) * x 0 + (M : ℝ) * x 1 + (M : ℝ) * x 4 + (M : ℝ) * x 5 := by
    have := hx.cut6; rw [lam_cast, M_cast]; linarith
  have hcut7 : (lam : ℝ) ≤ (M : ℝ) * x 2 + (M : ℝ) * x 4 + (M : ℝ) * x 5 := by
    have := hx.cut7; rw [lam_cast, M_cast]; linarith
  have hs1 : lam ≤ b.h0 + b.h1 + b.h2 :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hs2 : lam ≤ b.h0 + b.h3 + b.h4 :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hs3 : lam ≤ b.h1 + b.h2 + b.h3 + b.h4 :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hs4 : lam ≤ b.h1 + b.h3 + b.h5 :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hs5 : lam ≤ b.h0 + b.h2 + b.h3 + b.h5 :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hs6 : lam ≤ b.h0 + b.h1 + b.h4 + b.h5 :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hs7 : lam ≤ b.h2 + b.h4 + b.h5 :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  unfold tightenCutsFast
  dsimp only
  rw [if_neg (not_lt.mpr hs1)]
  rw [if_neg (not_lt.mpr hs2)]
  rw [if_neg (not_lt.mpr hs3)]
  rw [if_neg (not_lt.mpr hs4)]
  rw [if_neg (not_lt.mpr hs5)]
  rw [if_neg (not_lt.mpr hs6)]
  rw [if_neg (not_lt.mpr hs7)]
  refine ⟨_, rfl, (inBox_iff _ x).mpr
    ⟨⟨?_, hh0⟩, ⟨?_, hh1⟩, ⟨?_, hh2⟩, ⟨?_, hh3⟩, ⟨?_, hh4⟩, ⟨?_, hh5⟩⟩⟩
  · refine max_lo_le (max_lo_le (max_lo_le (max_lo_le hl0_0 ?_) ?_) ?_) ?_
    · exact cut_bound (z := (M : ℝ) * x 1 + (M : ℝ) * x 2) (r := b.h1 + b.h2)
        hy0 (by push_cast; linarith) (by linarith) (by omega) hs1
    · exact cut_bound (z := (M : ℝ) * x 3 + (M : ℝ) * x 4) (r := b.h3 + b.h4)
        hy0 (by push_cast; linarith) (by linarith) (by omega) hs2
    · exact cut_bound (z := (M : ℝ) * x 2 + (M : ℝ) * x 3 + (M : ℝ) * x 5)
        (r := b.h2 + b.h3 + b.h5) hy0 (by push_cast; linarith) (by linarith) (by omega) hs5
    · exact cut_bound (z := (M : ℝ) * x 1 + (M : ℝ) * x 4 + (M : ℝ) * x 5)
        (r := b.h1 + b.h4 + b.h5) hy0 (by push_cast; linarith) (by linarith) (by omega) hs6
  · refine max_lo_le (max_lo_le (max_lo_le (max_lo_le hl1_0 ?_) ?_) ?_) ?_
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 2) (r := b.h0 + b.h2)
        hy1 (by push_cast; linarith) (by linarith) (by omega) hs1
    · exact cut_bound (z := (M : ℝ) * x 2 + (M : ℝ) * x 3 + (M : ℝ) * x 4)
        (r := b.h2 + b.h3 + b.h4) hy1 (by push_cast; linarith) (by linarith) (by omega) hs3
    · exact cut_bound (z := (M : ℝ) * x 3 + (M : ℝ) * x 5) (r := b.h3 + b.h5)
        hy1 (by push_cast; linarith) (by linarith) (by omega) hs4
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 4 + (M : ℝ) * x 5)
        (r := b.h0 + b.h4 + b.h5) hy1 (by push_cast; linarith) (by linarith) (by omega) hs6
  · refine max_lo_le (max_lo_le (max_lo_le (max_lo_le hl2_0 ?_) ?_) ?_) ?_
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 1) (r := b.h0 + b.h1)
        hy2 (by push_cast; linarith) (by linarith) (by omega) hs1
    · exact cut_bound (z := (M : ℝ) * x 1 + (M : ℝ) * x 3 + (M : ℝ) * x 4)
        (r := b.h1 + b.h3 + b.h4) hy2 (by push_cast; linarith) (by linarith) (by omega) hs3
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 3 + (M : ℝ) * x 5)
        (r := b.h0 + b.h3 + b.h5) hy2 (by push_cast; linarith) (by linarith) (by omega) hs5
    · exact cut_bound (z := (M : ℝ) * x 4 + (M : ℝ) * x 5) (r := b.h4 + b.h5)
        hy2 (by push_cast; linarith) (by linarith) (by omega) hs7
  · refine max_lo_le (max_lo_le (max_lo_le (max_lo_le hl3_0 ?_) ?_) ?_) ?_
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 4) (r := b.h0 + b.h4)
        hy3 (by push_cast; linarith) (by linarith) (by omega) hs2
    · exact cut_bound (z := (M : ℝ) * x 1 + (M : ℝ) * x 2 + (M : ℝ) * x 4)
        (r := b.h1 + b.h2 + b.h4) hy3 (by push_cast; linarith) (by linarith) (by omega) hs3
    · exact cut_bound (z := (M : ℝ) * x 1 + (M : ℝ) * x 5) (r := b.h1 + b.h5)
        hy3 (by push_cast; linarith) (by linarith) (by omega) hs4
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 2 + (M : ℝ) * x 5)
        (r := b.h0 + b.h2 + b.h5) hy3 (by push_cast; linarith) (by linarith) (by omega) hs5
  · refine max_lo_le (max_lo_le (max_lo_le (max_lo_le hl4_0 ?_) ?_) ?_) ?_
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 3) (r := b.h0 + b.h3)
        hy4 (by push_cast; linarith) (by linarith) (by omega) hs2
    · exact cut_bound (z := (M : ℝ) * x 1 + (M : ℝ) * x 2 + (M : ℝ) * x 3)
        (r := b.h1 + b.h2 + b.h3) hy4 (by push_cast; linarith) (by linarith) (by omega) hs3
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 1 + (M : ℝ) * x 5)
        (r := b.h0 + b.h1 + b.h5) hy4 (by push_cast; linarith) (by linarith) (by omega) hs6
    · exact cut_bound (z := (M : ℝ) * x 2 + (M : ℝ) * x 5) (r := b.h2 + b.h5)
        hy4 (by push_cast; linarith) (by linarith) (by omega) hs7
  · refine max_lo_le (max_lo_le (max_lo_le (max_lo_le hl5_0 ?_) ?_) ?_) ?_
    · exact cut_bound (z := (M : ℝ) * x 1 + (M : ℝ) * x 3) (r := b.h1 + b.h3)
        hy5 (by push_cast; linarith) (by linarith) (by omega) hs4
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 2 + (M : ℝ) * x 3)
        (r := b.h0 + b.h2 + b.h3) hy5 (by push_cast; linarith) (by linarith) (by omega) hs5
    · exact cut_bound (z := (M : ℝ) * x 0 + (M : ℝ) * x 1 + (M : ℝ) * x 4)
        (r := b.h0 + b.h1 + b.h4) hy5 (by push_cast; linarith) (by linarith) (by omega) hs6
    · exact cut_bound (z := (M : ℝ) * x 2 + (M : ℝ) * x 4) (r := b.h2 + b.h4)
        hy5 (by push_cast; linarith) (by linarith) (by omega) hs7

private theorem det6R_scale (c : ℝ) (x : Fin 6 → ℝ) :
    det6R (fun k => c * x k) = c ^ 3 * det6R x := by
  simp only [det6R]
  ring

private theorem mul3_mono {a b c a' b' c' : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul ha hb hb0 (le_trans ha0 ha)) hc hc0
    (mul_nonneg (le_trans ha0 ha) (le_trans hb0 hb))

private theorem det6R_le_of_le {a0 a1 a2 a3 a4 a5 : ℝ} {y : Fin 6 → ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5)
    (h0 : a0 ≤ y 0) (h1 : a1 ≤ y 1) (h2 : a2 ≤ y 2)
    (h3 : a3 ≤ y 3) (h4 : a4 ≤ y 4) (h5 : a5 ≤ y 5) :
    a0 * a1 * a2 +
    a0 * a1 * a4 + a0 * a1 * a5 +
    a0 * a2 * a3 + a0 * a2 * a5 +
    a0 * a3 * a4 + a0 * a3 * a5 + a0 * a4 * a5 +
    a1 * a2 * a3 + a1 * a2 * a4 +
    a1 * a3 * a4 + a1 * a3 * a5 + a1 * a4 * a5 +
    a2 * a3 * a4 + a2 * a3 * a5 + a2 * a4 * a5 ≤ det6R y := by
  unfold det6R
  have m1 := mul3_mono ha0 ha1 ha2 h0 h1 h2
  have m2 := mul3_mono ha0 ha1 ha4 h0 h1 h4
  have m3 := mul3_mono ha0 ha1 ha5 h0 h1 h5
  have m4 := mul3_mono ha0 ha2 ha3 h0 h2 h3
  have m5 := mul3_mono ha0 ha2 ha5 h0 h2 h5
  have m6 := mul3_mono ha0 ha3 ha4 h0 h3 h4
  have m7 := mul3_mono ha0 ha3 ha5 h0 h3 h5
  have m8 := mul3_mono ha0 ha4 ha5 h0 h4 h5
  have m9 := mul3_mono ha1 ha2 ha3 h1 h2 h3
  have m10 := mul3_mono ha1 ha2 ha4 h1 h2 h4
  have m11 := mul3_mono ha1 ha3 ha4 h1 h3 h4
  have m12 := mul3_mono ha1 ha3 ha5 h1 h3 h5
  have m13 := mul3_mono ha1 ha4 ha5 h1 h4 h5
  have m14 := mul3_mono ha2 ha3 ha4 h2 h3 h4
  have m15 := mul3_mono ha2 ha3 ha5 h2 h3 h5
  have m16 := mul3_mono ha2 ha4 ha5 h2 h4 h5
  linarith

private theorem det6_le_det6R {l0 l1 l2 l3 l4 l5 : Nat} {y : Fin 6 → ℝ}
    (h0 : (l0 : ℝ) ≤ y 0) (h1 : (l1 : ℝ) ≤ y 1) (h2 : (l2 : ℝ) ≤ y 2)
    (h3 : (l3 : ℝ) ≤ y 3) (h4 : (l4 : ℝ) ≤ y 4) (h5 : (l5 : ℝ) ≤ y 5) :
    (det6 l0 l1 l2 l3 l4 l5 : ℝ) ≤ det6R y := by
  refine le_trans (le_of_eq ?_)
    (det6R_le_of_le (y := y) (Nat.cast_nonneg l0) (Nat.cast_nonneg l1)
      (Nat.cast_nonneg l2) (Nat.cast_nonneg l3) (Nat.cast_nonneg l4) (Nat.cast_nonneg l5)
      h0 h1 h2 h3 h4 h5)
  unfold det6
  push_cast
  ring

private theorem det6_affine_0 {l0 l1 l2 l3 l4 l5 : Nat} {y : Fin 6 → ℝ}
    (h0 : (l0 : ℝ) ≤ y 0) (h1 : (l1 : ℝ) ≤ y 1) (h2 : (l2 : ℝ) ≤ y 2)
    (h3 : (l3 : ℝ) ≤ y 3) (h4 : (l4 : ℝ) ≤ y 4) (h5 : (l5 : ℝ) ≤ y 5) :
    (det6 l0 l1 l2 l3 l4 l5 : ℝ) +
      (y 0 - (l0 : ℝ)) * (det6Deriv 0 l0 l1 l2 l3 l4 l5 : ℝ) ≤ det6R y := by
  refine le_trans (le_of_eq ?_)
    (det6R_le_of_le (y := y) (le_trans (Nat.cast_nonneg l0) h0) (Nat.cast_nonneg l1)
      (Nat.cast_nonneg l2) (Nat.cast_nonneg l3) (Nat.cast_nonneg l4) (Nat.cast_nonneg l5)
      le_rfl h1 h2 h3 h4 h5)
  have hderiv : det6Deriv 0 l0 l1 l2 l3 l4 l5 =
      l1 * l2 + l1 * l4 + l1 * l5 + l2 * l3 + l2 * l5 + l3 * l4 + l3 * l5 + l4 * l5 := rfl
  rw [hderiv]
  unfold det6
  push_cast
  ring

private theorem det6_affine_1 {l0 l1 l2 l3 l4 l5 : Nat} {y : Fin 6 → ℝ}
    (h0 : (l0 : ℝ) ≤ y 0) (h1 : (l1 : ℝ) ≤ y 1) (h2 : (l2 : ℝ) ≤ y 2)
    (h3 : (l3 : ℝ) ≤ y 3) (h4 : (l4 : ℝ) ≤ y 4) (h5 : (l5 : ℝ) ≤ y 5) :
    (det6 l0 l1 l2 l3 l4 l5 : ℝ) +
      (y 1 - (l1 : ℝ)) * (det6Deriv 1 l0 l1 l2 l3 l4 l5 : ℝ) ≤ det6R y := by
  refine le_trans (le_of_eq ?_)
    (det6R_le_of_le (y := y) (Nat.cast_nonneg l0) (le_trans (Nat.cast_nonneg l1) h1)
      (Nat.cast_nonneg l2) (Nat.cast_nonneg l3) (Nat.cast_nonneg l4) (Nat.cast_nonneg l5)
      h0 le_rfl h2 h3 h4 h5)
  have hderiv : det6Deriv 1 l0 l1 l2 l3 l4 l5 =
      l0 * l2 + l0 * l4 + l0 * l5 + l2 * l3 + l2 * l4 + l3 * l4 + l3 * l5 + l4 * l5 := rfl
  rw [hderiv]
  unfold det6
  push_cast
  ring

private theorem det6_affine_2 {l0 l1 l2 l3 l4 l5 : Nat} {y : Fin 6 → ℝ}
    (h0 : (l0 : ℝ) ≤ y 0) (h1 : (l1 : ℝ) ≤ y 1) (h2 : (l2 : ℝ) ≤ y 2)
    (h3 : (l3 : ℝ) ≤ y 3) (h4 : (l4 : ℝ) ≤ y 4) (h5 : (l5 : ℝ) ≤ y 5) :
    (det6 l0 l1 l2 l3 l4 l5 : ℝ) +
      (y 2 - (l2 : ℝ)) * (det6Deriv 2 l0 l1 l2 l3 l4 l5 : ℝ) ≤ det6R y := by
  refine le_trans (le_of_eq ?_)
    (det6R_le_of_le (y := y) (Nat.cast_nonneg l0) (Nat.cast_nonneg l1)
      (le_trans (Nat.cast_nonneg l2) h2) (Nat.cast_nonneg l3) (Nat.cast_nonneg l4)
      (Nat.cast_nonneg l5) h0 h1 le_rfl h3 h4 h5)
  have hderiv : det6Deriv 2 l0 l1 l2 l3 l4 l5 =
      l0 * l1 + l0 * l3 + l0 * l5 + l1 * l3 + l1 * l4 + l3 * l4 + l3 * l5 + l4 * l5 := rfl
  rw [hderiv]
  unfold det6
  push_cast
  ring

private theorem det6_affine_3 {l0 l1 l2 l3 l4 l5 : Nat} {y : Fin 6 → ℝ}
    (h0 : (l0 : ℝ) ≤ y 0) (h1 : (l1 : ℝ) ≤ y 1) (h2 : (l2 : ℝ) ≤ y 2)
    (h3 : (l3 : ℝ) ≤ y 3) (h4 : (l4 : ℝ) ≤ y 4) (h5 : (l5 : ℝ) ≤ y 5) :
    (det6 l0 l1 l2 l3 l4 l5 : ℝ) +
      (y 3 - (l3 : ℝ)) * (det6Deriv 3 l0 l1 l2 l3 l4 l5 : ℝ) ≤ det6R y := by
  refine le_trans (le_of_eq ?_)
    (det6R_le_of_le (y := y) (Nat.cast_nonneg l0) (Nat.cast_nonneg l1)
      (Nat.cast_nonneg l2) (le_trans (Nat.cast_nonneg l3) h3) (Nat.cast_nonneg l4)
      (Nat.cast_nonneg l5) h0 h1 h2 le_rfl h4 h5)
  have hderiv : det6Deriv 3 l0 l1 l2 l3 l4 l5 =
      l0 * l2 + l0 * l4 + l0 * l5 + l1 * l2 + l1 * l4 + l1 * l5 + l2 * l4 + l2 * l5 := rfl
  rw [hderiv]
  unfold det6
  push_cast
  ring

private theorem det6_affine_4 {l0 l1 l2 l3 l4 l5 : Nat} {y : Fin 6 → ℝ}
    (h0 : (l0 : ℝ) ≤ y 0) (h1 : (l1 : ℝ) ≤ y 1) (h2 : (l2 : ℝ) ≤ y 2)
    (h3 : (l3 : ℝ) ≤ y 3) (h4 : (l4 : ℝ) ≤ y 4) (h5 : (l5 : ℝ) ≤ y 5) :
    (det6 l0 l1 l2 l3 l4 l5 : ℝ) +
      (y 4 - (l4 : ℝ)) * (det6Deriv 4 l0 l1 l2 l3 l4 l5 : ℝ) ≤ det6R y := by
  refine le_trans (le_of_eq ?_)
    (det6R_le_of_le (y := y) (Nat.cast_nonneg l0) (Nat.cast_nonneg l1)
      (Nat.cast_nonneg l2) (Nat.cast_nonneg l3) (le_trans (Nat.cast_nonneg l4) h4)
      (Nat.cast_nonneg l5) h0 h1 h2 h3 le_rfl h5)
  have hderiv : det6Deriv 4 l0 l1 l2 l3 l4 l5 =
      l0 * l1 + l0 * l3 + l0 * l5 + l1 * l2 + l1 * l3 + l1 * l5 + l2 * l3 + l2 * l5 := rfl
  rw [hderiv]
  unfold det6
  push_cast
  ring

private theorem det6_affine_5 {l0 l1 l2 l3 l4 l5 : Nat} {y : Fin 6 → ℝ}
    (h0 : (l0 : ℝ) ≤ y 0) (h1 : (l1 : ℝ) ≤ y 1) (h2 : (l2 : ℝ) ≤ y 2)
    (h3 : (l3 : ℝ) ≤ y 3) (h4 : (l4 : ℝ) ≤ y 4) (h5 : (l5 : ℝ) ≤ y 5) :
    (det6 l0 l1 l2 l3 l4 l5 : ℝ) +
      (y 5 - (l5 : ℝ)) * (det6Deriv 5 l0 l1 l2 l3 l4 l5 : ℝ) ≤ det6R y := by
  refine le_trans (le_of_eq ?_)
    (det6R_le_of_le (y := y) (Nat.cast_nonneg l0) (Nat.cast_nonneg l1)
      (Nat.cast_nonneg l2) (Nat.cast_nonneg l3) (Nat.cast_nonneg l4)
      (le_trans (Nat.cast_nonneg l5) h5) h0 h1 h2 h3 h4 le_rfl)
  have hderiv : det6Deriv 5 l0 l1 l2 l3 l4 l5 =
      l0 * l1 + l0 * l2 + l0 * l3 + l0 * l4 + l1 * l3 + l1 * l4 + l2 * l3 + l2 * l4 := rfl
  rw [hderiv]
  unfold det6
  push_cast
  ring

private theorem cap_bound {d J l h df : Nat} {yk : ℝ}
    (hdJ : d ≤ J)
    (hyh : yk ≤ (h : ℝ))
    (haff : (d : ℝ) + (yk - (l : ℝ)) * (df : ℝ) < (J : ℝ) + 1) :
    yk ≤ ((if df = 0 then h else min h (l + (J - d) / df + 1) : Nat) : ℝ) := by
  by_cases hdf : df = 0
  · rw [if_pos hdf]
    exact hyh
  · rw [if_neg hdf]
    refine le_min_hi hyh ?_
    have hrem_le : (J - d) + 1 ≤ ((J - d) / df + 1) * df := by
      have h1 : ((J - d) / df) * df + (J - d) % df = J - d := Nat.div_add_mod' (J - d) df
      have h2 : (J - d) % df < df := Nat.mod_lt (J - d) (Nat.pos_of_ne_zero hdf)
      have h3 : ((J - d) / df + 1) * df = ((J - d) / df) * df + df := by ring
      omega
    have hJ_le : J + 1 ≤ d + ((J - d) / df + 1) * df := by omega
    have hJ_leR : ((J + 1 : Nat) : ℝ) ≤ ((d + ((J - d) / df + 1) * df : Nat) : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr hJ_le
    have hmul_lt : (yk - (l : ℝ)) * (df : ℝ) < (((J - d) / df + 1 : Nat) : ℝ) * (df : ℝ) := by
      push_cast at hJ_leR ⊢
      linarith
    have hsub_lt : yk - (l : ℝ) < (((J - d) / df + 1 : Nat) : ℝ) :=
      lt_of_mul_lt_mul_right hmul_lt (Nat.cast_nonneg df)
    push_cast at hsub_lt ⊢
    linarith

/-- Soundness of `tightenOnce`: if `x` is a valid conorm in `b` with
`det6R (M * x) ≤ J` (i.e. `M^3 / (4 u^2) ≤ (J : ℝ) + 1`), wait — more precisely,
when `(J : ℝ) = ⌊10^6 M^3 / (4 L0^2)⌋` and `L0 / 1000 ≤ u`, we have
`det6R (fun k => (M : ℝ) * x k) ≤ (J : ℝ) + 1`? Note: `D(l) > J` implies
`D(l) ≥ J + 1 > 10^6 M^3 / (4 L0^2) ≥ M^3 / (4 u^2) = D(M * x)`, impossible!
And `l_k + ⌊(J - D(l)) / d_k⌋ + 1` is `≥ l_k + (J + 1 - D(l)) / d_k > M * x_k`!
We formulate this cleanly using `(M : ℝ)^3 / (4 * u^2) < (J : ℝ) + 1`. -/
theorem tightenOnce_sound {u : ℝ} {J : Nat} {x : Fin 6 → ℝ} {b : Box}
    (hx : ValidConorm u x) (hJ : (M : ℝ) ^ 3 / (4 * u ^ 2) < (J : ℝ) + 1)
    (hb : InBox b x) :
    ∃ b', tightenOnce J b = some b' ∧ InBox b' x := by
  obtain ⟨⟨hl0_0, hh0⟩, ⟨hl1_0, hh1⟩, ⟨hl2_0, hh2⟩, ⟨hl3_0, hh3⟩, ⟨hl4_0, hh4⟩, ⟨hl5_0, hh5⟩⟩ :=
    (inBox_iff b x).mp hb
  have hord0 (k : Fin 6) : (M : ℝ) * x k ≤ (M : ℝ) * x 0 :=
    mul_le_mul_of_nonneg_left (hx.ord0 k) (Nat.cast_nonneg M)
  have hord12 : (M : ℝ) * x 2 ≤ (M : ℝ) * x 1 :=
    mul_le_mul_of_nonneg_left hx.ord12 (Nat.cast_nonneg M)
  have hord13 : (M : ℝ) * x 3 ≤ (M : ℝ) * x 1 :=
    mul_le_mul_of_nonneg_left hx.ord13 (Nat.cast_nonneg M)
  have hord14 : (M : ℝ) * x 4 ≤ (M : ℝ) * x 1 :=
    mul_le_mul_of_nonneg_left hx.ord14 (Nat.cast_nonneg M)
  let h0 := b.h0
  let h1 := min b.h1 h0
  let h2 := min (min b.h2 h0) h1
  let h3 := min (min b.h3 h0) h1
  let h4 := min (min b.h4 h0) h1
  let h5 := min b.h5 h0
  let b1 : Box := { b with h0 := h0, h1 := h1, h2 := h2, h3 := h3, h4 := h4, h5 := h5 }
  have hh1_1 : (M : ℝ) * x 1 ≤ (h1 : ℝ) :=
    le_min_hi hh1 (le_trans (hord0 1) hh0)
  have hh2_1 : (M : ℝ) * x 2 ≤ (h2 : ℝ) :=
    le_min_hi (le_min_hi hh2 (le_trans (hord0 2) hh0)) (le_trans hord12 hh1_1)
  have hh3_1 : (M : ℝ) * x 3 ≤ (h3 : ℝ) :=
    le_min_hi (le_min_hi hh3 (le_trans (hord0 3) hh0)) (le_trans hord13 hh1_1)
  have hh4_1 : (M : ℝ) * x 4 ≤ (h4 : ℝ) :=
    le_min_hi (le_min_hi hh4 (le_trans (hord0 4) hh0)) (le_trans hord14 hh1_1)
  have hh5_1 : (M : ℝ) * x 5 ≤ (h5 : ℝ) :=
    le_min_hi hh5 (le_trans (hord0 5) hh0)
  have hb1 : InBox b1 x :=
    (inBox_iff b1 x).mpr
      ⟨⟨hl0_0, hh0⟩, ⟨hl1_0, hh1_1⟩, ⟨hl2_0, hh2_1⟩, ⟨hl3_0, hh3_1⟩, ⟨hl4_0, hh4_1⟩, ⟨hl5_0, hh5_1⟩⟩
  obtain ⟨b8, hb8, hb8_in⟩ := tightenCutsFast_sound hx hb1
  obtain ⟨⟨hl0_8, hh0_8⟩, ⟨hl1_8, hh1_8⟩, ⟨hl2_8, hh2_8⟩, ⟨hl3_8, hh3_8⟩, ⟨hl4_8, hh4_8⟩, ⟨hl5_8, hh5_8⟩⟩ :=
    (inBox_iff b8 x).mp hb8_in
  let l1 := max b8.l1 (max b8.l2 (max b8.l3 b8.l4))
  let l0 := max b8.l0 (max l1 b8.l5)
  let l2 := b8.l2
  let l3 := b8.l3
  let l4 := b8.l4
  let l5 := b8.l5
  have hl1 : (l1 : ℝ) ≤ (M : ℝ) * x 1 :=
    max_lo_le hl1_8 (max_lo_le (le_trans hl2_8 hord12)
      (max_lo_le (le_trans hl3_8 hord13) (le_trans hl4_8 hord14)))
  have hl0 : (l0 : ℝ) ≤ (M : ℝ) * x 0 :=
    max_lo_le hl0_8 (max_lo_le (le_trans hl1 (hord0 1)) (le_trans hl5_8 (hord0 5)))
  have hl2 : (l2 : ℝ) ≤ (M : ℝ) * x 2 := hl2_8
  have hl3 : (l3 : ℝ) ≤ (M : ℝ) * x 3 := hl3_8
  have hl4 : (l4 : ℝ) ≤ (M : ℝ) * x 4 := hl4_8
  have hl5 : (l5 : ℝ) ≤ (M : ℝ) * x 5 := hl5_8
  have hl0_le : l0 ≤ b8.h0 := (Nat.cast_le (α := ℝ)).mp (le_trans hl0 hh0_8)
  have hl1_le : l1 ≤ b8.h1 := (Nat.cast_le (α := ℝ)).mp (le_trans hl1 hh1_8)
  have hl2_le : l2 ≤ b8.h2 := (Nat.cast_le (α := ℝ)).mp (le_trans hl2 hh2_8)
  have hl3_le : l3 ≤ b8.h3 := (Nat.cast_le (α := ℝ)).mp (le_trans hl3 hh3_8)
  have hl4_le : l4 ≤ b8.h4 := (Nat.cast_le (α := ℝ)).mp (le_trans hl4 hh4_8)
  have hl5_le : l5 ≤ b8.h5 := (Nat.cast_le (α := ℝ)).mp (le_trans hl5 hh5_8)
  have hdet_lt : det6R (fun k => (M : ℝ) * x k) < (J : ℝ) + 1 := by
    rw [det6R_scale, hx.det_eq, mul_one_div]
    exact hJ
  let d := det6 l0 l1 l2 l3 l4 l5
  have hd_le_det : (d : ℝ) ≤ det6R (fun k => (M : ℝ) * x k) :=
    det6_le_det6R (y := fun k => (M : ℝ) * x k) hl0 hl1 hl2 hl3 hl4 hl5
  have hd_lt_J1 : d < J + 1 :=
    (Nat.cast_lt (α := ℝ)).mp (by
      rw [Nat.cast_add, Nat.cast_one]
      exact lt_of_le_of_lt hd_le_det hdet_lt)
  have hd_le_J : d ≤ J := by omega
  have hnot_empty :
      ¬ (l0 > b8.h0 || l1 > b8.h1 || l2 > b8.h2 || l3 > b8.h3 || l4 > b8.h4 || l5 > b8.h5) := by
    simp only [Bool.or_eq_true_iff, decide_eq_true_eq, gt_iff_lt]
    omega
  have hnot_d : ¬ (d > J) := by omega
  unfold tightenOnce
  dsimp only at hb8 hnot_empty hnot_d hd_le_J ⊢
  rw [hb8]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [if_neg hnot_empty]
  rw [if_neg hnot_d]
  refine ⟨_, rfl, (inBox_iff _ x).mpr
    ⟨⟨hl0, cap_bound hd_le_J hh0_8
        (lt_of_le_of_lt (det6_affine_0 (y := fun k => (M : ℝ) * x k) hl0 hl1 hl2 hl3 hl4 hl5) hdet_lt)⟩,
     ⟨hl1, cap_bound hd_le_J hh1_8
        (lt_of_le_of_lt (det6_affine_1 (y := fun k => (M : ℝ) * x k) hl0 hl1 hl2 hl3 hl4 hl5) hdet_lt)⟩,
     ⟨hl2, cap_bound hd_le_J hh2_8
        (lt_of_le_of_lt (det6_affine_2 (y := fun k => (M : ℝ) * x k) hl0 hl1 hl2 hl3 hl4 hl5) hdet_lt)⟩,
     ⟨hl3, cap_bound hd_le_J hh3_8
        (lt_of_le_of_lt (det6_affine_3 (y := fun k => (M : ℝ) * x k) hl0 hl1 hl2 hl3 hl4 hl5) hdet_lt)⟩,
     ⟨hl4, cap_bound hd_le_J hh4_8
        (lt_of_le_of_lt (det6_affine_4 (y := fun k => (M : ℝ) * x k) hl0 hl1 hl2 hl3 hl4 hl5) hdet_lt)⟩,
     ⟨hl5, cap_bound hd_le_J hh5_8
        (lt_of_le_of_lt (det6_affine_5 (y := fun k => (M : ℝ) * x k) hl0 hl1 hl2 hl3 hl4 hl5) hdet_lt)⟩⟩⟩

private theorem tighten2_sound {u : ℝ} {J : Nat} {x : Fin 6 → ℝ} {b : Box}
    (hx : ValidConorm u x) (hJ : (M : ℝ) ^ 3 / (4 * u ^ 2) < (J : ℝ) + 1)
    (hb : InBox b x) :
    ∃ b1, tighten2 J b = some b1 ∧ InBox b1 x := by
  obtain ⟨b', hb', hb'_in⟩ := tightenOnce_sound hx hJ hb
  obtain ⟨b1, hb1, hb1_in⟩ := tightenOnce_sound hx hJ hb'_in
  refine ⟨b1, ?_, hb1_in⟩
  unfold tighten2
  rw [hb']
  dsimp only
  exact hb1

private theorem splitBox_sound {b : Box} {x : Fin 6 → ℝ} (hb : InBox b x) (slot : Fin 6) :
    InBox (splitBox b slot).1 x ∨ InBox (splitBox b slot).2 x := by
  obtain ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩ :=
    (inBox_iff b x).mp hb
  rcases slot with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
  · dsimp only [splitBox]
    rcases le_total ((M : ℝ) * x 0) (((b.l0 + b.h0) / 2 : Nat) : ℝ) with hm | hm
    · exact Or.inl ((inBox_iff _ x).mpr ⟨⟨hl0, hm⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩)
    · exact Or.inr ((inBox_iff _ x).mpr ⟨⟨hm, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩)
  · dsimp only [splitBox]
    rcases le_total ((M : ℝ) * x 1) (((b.l1 + b.h1) / 2 : Nat) : ℝ) with hm | hm
    · exact Or.inl ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hm⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩)
    · exact Or.inr ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hm, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩)
  · dsimp only [splitBox]
    rcases le_total ((M : ℝ) * x 2) (((b.l2 + b.h2) / 2 : Nat) : ℝ) with hm | hm
    · exact Or.inl ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hm⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩)
    · exact Or.inr ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hm, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩)
  · dsimp only [splitBox]
    rcases le_total ((M : ℝ) * x 3) (((b.l3 + b.h3) / 2 : Nat) : ℝ) with hm | hm
    · exact Or.inl ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hm⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩)
    · exact Or.inr ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hm, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hh5⟩⟩)
  · dsimp only [splitBox]
    rcases le_total ((M : ℝ) * x 4) (((b.l4 + b.h4) / 2 : Nat) : ℝ) with hm | hm
    · exact Or.inl ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hm⟩, ⟨hl5, hh5⟩⟩)
    · exact Or.inr ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hm, hh4⟩, ⟨hl5, hh5⟩⟩)
  · dsimp only [splitBox]
    rcases le_total ((M : ℝ) * x 5) (((b.l5 + b.h5) / 2 : Nat) : ℝ) with hm | hm
    · exact Or.inl ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hl5, hm⟩⟩)
    · exact Or.inr ((inBox_iff _ x).mpr ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩, ⟨hl3, hh3⟩, ⟨hl4, hh4⟩, ⟨hm, hh5⟩⟩)
  · omega

private theorem mul_pairLenR_le {b : Box} {x : Fin 6 → ℝ} (hb : InBox b x) (p q : Fin 15) :
    (M : ℝ) * pairLenR p q x ≤ (pairLen p q b.h0 b.h1 b.h2 b.h3 b.h4 b.h5 : ℝ) := by
  obtain ⟨⟨_, hh0⟩, ⟨_, hh1⟩, ⟨_, hh2⟩, ⟨_, hh3⟩, ⟨_, hh4⟩, ⟨_, hh5⟩⟩ := (inBox_iff b x).mp hb
  have t (k : Fin 6) {hk : Nat} (hh : (M : ℝ) * x k ≤ (hk : ℝ)) :
      (edgeCost p q k : ℝ) * ((M : ℝ) * x k) ≤ (edgeCost p q k : ℝ) * (hk : ℝ) :=
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (edgeCost p q k))
  have t0 := t 0 hh0
  have t1 := t 1 hh1
  have t2 := t 2 hh2
  have t3 := t 3 hh3
  have t4 := t 4 hh4
  have t5 := t 5 hh5
  unfold pairLenR pairLen
  push_cast
  have hdistrib : (M : ℝ) *
      ((edgeCost p q 0 : ℝ) * x 0 + (edgeCost p q 1 : ℝ) * x 1 +
       (edgeCost p q 2 : ℝ) * x 2 + (edgeCost p q 3 : ℝ) * x 3 +
       (edgeCost p q 4 : ℝ) * x 4 + (edgeCost p q 5 : ℝ) * x 5) =
      (edgeCost p q 0 : ℝ) * ((M : ℝ) * x 0) + (edgeCost p q 1 : ℝ) * ((M : ℝ) * x 1) +
      (edgeCost p q 2 : ℝ) * ((M : ℝ) * x 2) + (edgeCost p q 3 : ℝ) * ((M : ℝ) * x 3) +
      (edgeCost p q 4 : ℝ) * ((M : ℝ) * x 4) + (edgeCost p q 5 : ℝ) * ((M : ℝ) * x 5) := by
    ring
  rw [hdistrib]
  linarith

private theorem validHeight_sound {len w : Nat} {r : ℝ}
    (hr : (M : ℝ) * r ≤ (len : ℝ))
    (hvh : validHeight len w = true) :
    r < 1 ∧ (w : ℝ) / (M : ℝ) ≤ Real.sqrt (1 - r) := by
  have hvh' : len < M ∧ w * w ≤ M * (M - len) := by
    simpa only [validHeight, Bool.and_eq_true_iff, decide_eq_true_eq] using hvh
  obtain ⟨hlen_lt, hw_sq⟩ := hvh'
  have hlenR : (len : ℝ) < (M : ℝ) := (Nat.cast_lt (α := ℝ)).mpr hlen_lt
  have hr_lt : r < 1 := by
    rw [M_cast] at hr hlenR
    linarith
  refine ⟨hr_lt, Real.le_sqrt_of_sq_le ?_⟩
  have hwR : ((w * w : Nat) : ℝ) ≤ ((M * (M - len) : Nat) : ℝ) :=
    (Nat.cast_le (α := ℝ)).mpr hw_sq
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hlen_lt)] at hwR
  rw [M_cast] at hwR hr ⊢
  have hsq : ((w : ℝ) / 1000000) ^ 2 = ((w : ℝ) * (w : ℝ)) / 1000000000000 := by ring
  rw [hsq]
  linarith

private theorem sub_le_cast_sub (m n : Nat) :
    (m : ℝ) - (n : ℝ) ≤ ((m - n : Nat) : ℝ) := by
  by_cases h : n ≤ m
  · rw [Nat.cast_sub h]
  · have hlt : (m : ℝ) < (n : ℝ) := (Nat.cast_lt (α := ℝ)).mpr (by omega)
    have h0 : (0 : ℝ) ≤ ((m - n : Nat) : ℝ) := Nat.cast_nonneg (m - n)
    linarith

private theorem half_lt_div_add_div {u : ℝ} {U0 m hmax : Nat}
    (huU : u ≤ (U0 : ℝ) / 1000)
    (hgt : 1000 * U0 < 2 * (m + hmax)) :
    u / 2 < (m : ℝ) / (M : ℝ) + (hmax : ℝ) / (M : ℝ) := by
  have hgtR : ((1000 * U0 : Nat) : ℝ) < ((2 * (m + hmax) : Nat) : ℝ) :=
    (Nat.cast_lt (α := ℝ)).mpr hgt
  push_cast at hgtR
  rw [M_cast]
  linarith

private theorem sub_one_lt_sum_div {u : ℝ} {U0 a b' c' : Nat}
    (huU : u ≤ (U0 : ℝ) / 1000)
    (hgt : 1000 * U0 - M < a + b' + c') :
    u - 1 < (a : ℝ) / (M : ℝ) + (b' : ℝ) / (M : ℝ) + (c' : ℝ) / (M : ℝ) := by
  have hlt : ((1000 * U0 : Nat) : ℝ) - (M : ℝ) < ((a + b' + c' : Nat) : ℝ) :=
    lt_of_le_of_lt (sub_le_cast_sub (1000 * U0) M) ((Nat.cast_lt (α := ℝ)).mpr hgt)
  push_cast at hlt
  rw [M_cast] at hlt ⊢
  linarith

private theorem checkTri_sound {u : ℝ} {U0 : Nat} {x : Fin 6 → ℝ} {b1 : Box}
    {imax i j : Fin 15} {hmax a b' c' : Nat}
    (huU : u ≤ (U0 : ℝ) / 1000)
    (hb1 : InBox b1 x)
    (htri : checkTri U0 b1 imax i j hmax a b' c' = true) :
    ConormTriangle u x := by
  simp only [checkTri, Bool.and_eq_true_iff, decide_eq_true_eq, gt_iff_lt, and_assoc] at htri
  obtain ⟨himax1, himax7, hi1, hi7, hij, hvh_max, hvh_a, hvh_b, hvh_c, hmin_gt, hsum_gt⟩ := htri
  obtain ⟨hrmax_lt, hhmax⟩ := validHeight_sound (mul_pairLenR_le hb1 0 imax) hvh_max
  obtain ⟨hra_lt, ha⟩ := validHeight_sound (mul_pairLenR_le hb1 0 i) hvh_a
  obtain ⟨hrb_lt, hb'⟩ := validHeight_sound (mul_pairLenR_le hb1 0 j) hvh_b
  obtain ⟨hrc_lt, hc'⟩ := validHeight_sound (mul_pairLenR_le hb1 i j) hvh_c
  have hm_le_min :
      ((min a (min b' c') : Nat) : ℝ) / (M : ℝ) ≤
        min (Real.sqrt (1 - pairLenR 0 i x))
          (min (Real.sqrt (1 - pairLenR 0 j x)) (Real.sqrt (1 - pairLenR i j x))) := by
    refine le_min ?_ (le_min ?_ ?_)
    · refine le_trans ?_ ha
      have hle : ((min a (min b' c') : Nat) : ℝ) ≤ (a : ℝ) :=
        (Nat.cast_le (α := ℝ)).mpr (min_le_left _ _)
      rw [M_cast]
      linarith
    · refine le_trans ?_ hb'
      have hle : ((min a (min b' c') : Nat) : ℝ) ≤ (b' : ℝ) :=
        (Nat.cast_le (α := ℝ)).mpr (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [M_cast]
      linarith
    · refine le_trans ?_ hc'
      have hle : ((min a (min b' c') : Nat) : ℝ) ≤ (c' : ℝ) :=
        (Nat.cast_le (α := ℝ)).mpr (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [M_cast]
      linarith
  exact ⟨imax, i, j, himax1, himax7, hi1, hi7, hij,
    hrmax_lt, hra_lt, hrb_lt, hrc_lt,
    lt_of_lt_of_le (half_lt_div_add_div huU hmin_gt) (add_le_add hm_le_min hhmax),
    lt_of_lt_of_le (sub_one_lt_sum_div huU hsum_gt) (add_le_add (add_le_add ha hb') hc')⟩

private theorem verifyCert_sound_aux {u : ℝ} {J U0 : Nat} {x : Fin 6 → ℝ}
    (huU : u ≤ (U0 : ℝ) / 1000)
    (hJ : (M : ℝ) ^ 3 / (4 * u ^ 2) < (J : ℝ) + 1)
    (hx : ValidConorm u x) :
    ∀ (cert : Cert) (b : Box), InBox b x → verifyCert J U0 b cert = true →
      ConormTriangle u x
  | .discard, b, hb, hcert => by
      obtain ⟨b1, ht2, _⟩ := tighten2_sound hx hJ hb
      simp [verifyCert, ht2] at hcert
  | .tri imax i j hmax a b' c', b, hb, hcert => by
      obtain ⟨b1, ht2, hb1⟩ := tighten2_sound hx hJ hb
      unfold verifyCert at hcert
      rw [ht2] at hcert
      dsimp only at hcert
      exact checkTri_sound huU hb1 hcert
  | .node l r, b, hb, hcert => by
      obtain ⟨b1, ht2, hb1⟩ := tighten2_sound hx hJ hb
      have hsplit := splitBox_sound hb1 (longestSlot b1)
      unfold verifyCert at hcert
      rw [ht2] at hcert
      dsimp only at hcert
      rcases hs : splitBox b1 (longestSlot b1) with ⟨bl, br⟩
      rw [hs] at hcert hsplit
      dsimp only at hcert hsplit
      rw [Bool.and_eq_true_iff] at hcert
      rcases hsplit with hbl | hbr
      · exact verifyCert_sound_aux huU hJ hx l bl hbl hcert.1
      · exact verifyCert_sound_aux huU hJ hx r br hbr hcert.2

/-- Soundness of `verifyCert`: if `verifyCert J U0 b cert = true` and `x` is a
valid conorm in `b` with `u ≤ U0 / 1000` and `(M : ℝ)^3 / (4 u^2) < J + 1`,
then `ConormTriangle u x` holds. -/
theorem verifyCert_sound {u : ℝ} {J U0 : Nat} {x : Fin 6 → ℝ} {b : Box} {cert : Cert}
    (huU : u ≤ (U0 : ℝ) / 1000)
    (hJ : (M : ℝ) ^ 3 / (4 * u ^ 2) < (J : ℝ) + 1)
    (hx : ValidConorm u x) (hb : InBox b x)
    (hcert : verifyCert J U0 b cert = true) :
    ConormTriangle u x :=
  verifyCert_sound_aux huU hJ hx cert b hb hcert

end HeightTransforms.Section3
