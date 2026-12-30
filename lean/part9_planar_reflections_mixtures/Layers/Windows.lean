-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Common
public import Layers.ShortPair
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section

namespace Layers

open Filter
open scoped Topology Classical

namespace ShortPair

variable {P : Type}

/-- Cover the centered disk of integer radius R by (2R)² unit squares.
Each square lies in the open unit disk about its center. The bound counts
occurrences, including distinct occurrences at the same position. -/
private theorem disks_with_bound (pos : P → E2) (hloc : LocalCounts pos) :
    ∃ N : ℕ, ∀ R : ℕ, ∃ S : Finset P,
      (∀ p, p ∈ S ↔ ‖pos p‖ < (R : ℝ)) ∧ S.card ≤ N * (2 * R) ^ 2 := by
  obtain ⟨N, hN⟩ := hloc
  refine ⟨N, ?_⟩
  intro R
  let I : Finset ℤ := Finset.Ico (-(R : ℤ)) (R : ℤ)
  let G : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => I
  let g (p : P) (i : Fin 2) : ℤ := Int.floor (pos p i)
  have hI : I.card = 2 * R := by
    unfold I
    rw [Int.card_Ico]
    omega
  have hG : G.card = (2 * R) ^ 2 := by
    unfold G
    rw [Fintype.card_piFinset_const, hI]
  have hgrid (p : P) (hp : ‖pos p‖ < (R : ℝ)) : g p ∈ G := by
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr ?_
    have hi : |pos p i| < (R : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact lt_of_le_of_lt (PiLp.norm_apply_le (pos p) i) hp
    change -(R : ℤ) ≤ Int.floor (pos p i) ∧ Int.floor (pos p i) < (R : ℤ)
    rw [Int.le_floor, Int.floor_lt, Int.cast_neg, Int.cast_natCast]
    exact ⟨(abs_lt.mp hi).1.le, (abs_lt.mp hi).2⟩
  have hcard (S : Finset P) (hS : ∀ p ∈ S, ‖pos p‖ < (R : ℝ)) :
      S.card ≤ N * (2 * R) ^ 2 := by
    rw [← hG]
    refine Finset.card_le_mul_card_image_of_maps_to (f := g) (s := S) (t := G)
      (fun p hp => hgrid p (hS p hp)) N ?_
    intro z _
    let c : E2 := WithLp.toLp 2 (fun i => (z i : ℝ) + 1 / 2)
    apply hN c
    intro p hp
    have he : g p = z := (Finset.mem_filter.mp hp).2
    have hcoord (i : Fin 2) : ((pos p - c) i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      change (pos p i - ((z i : ℝ) + 1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
      rw [← he]
      dsimp only [g]
      apply sq_le_sq' <;>
        linarith only [Int.floor_le (pos p i), Int.lt_floor_add_one (pos p i)]
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linarith only [hcoord 0, hcoord 1]
  have hf : {p : P | ‖pos p‖ < (R : ℝ)}.Finite := by
    by_contra hinf
    change {p : P | ‖pos p‖ < (R : ℝ)}.Infinite at hinf
    obtain ⟨S, hS, he⟩ :=
      hinf.exists_subset_card_eq (N * (2 * R) ^ 2 + 1)
    have hb := hcard S (fun _ hp => hS hp)
    omega
  refine ⟨hf.toFinset, fun _ => hf.mem_toFinset, hcard _ ?_⟩
  exact fun _ hp => hf.mem_toFinset.mp hp

/-- A sequence starting at one or more and bounded above quadratically
cannot grow by a fixed factor greater than one at every positive index. -/
private theorem exists_slow_step (u : ℕ → ℝ) {C q : ℝ}
    (h₁ : 1 ≤ u 1) (hpoly : ∀ k : ℕ, u k ≤ C * (k : ℝ) ^ 2)
    (hq : 1 < q) :
    ∃ k : ℕ, 1 ≤ k ∧ u (k + 1) ≤ q * u k := by
  by_contra! h
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hexp (k : ℕ) (hk : 1 ≤ k) : q ^ k ≤ q * u k := by
    induction k, hk using Nat.le_induction with
    | base =>
      simpa only [pow_one, mul_one] using mul_le_mul_of_nonneg_left h₁ hq₀.le
    | succ k hk ih =>
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (ih.trans (h k hk).le) hq₀.le
  have ht : Tendsto (fun k : ℕ => (q * C) * ((k : ℝ) ^ 2 / q ^ k))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt 2 hq).const_mul (q * C)
  have hbad : (1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos hq₀ k), one_mul, mul_assoc]
    exact (hexp k hk).trans (mul_le_mul_of_nonneg_left (hpoly k) hq₀.le)
  norm_num at hbad

/-- The inner disk is disjoint from the rim of the outer disk whenever
the difference of the radii is at least the prescribed width. -/
private theorem rim_ratio (pos : P → E2) {S T : Finset P} {r R w ε : ℝ}
    (hS : ∀ p, p ∈ S ↔ ‖pos p‖ < r)
    (hT : ∀ p, p ∈ T ↔ ‖pos p‖ < R)
    (hne : T.Nonempty) (hε : 0 ≤ ε)
    (hratio : (T.card : ℝ) ≤ (1 + ε) * (S.card : ℝ))
    (hw : 0 < w) (hsep : r + w ≤ R) :
    ((rim pos T R w).card : ℝ) / (T.card : ℝ) ≤ ε := by
  have hsub : S ⊆ T := by
    intro p hp
    apply (hT p).mpr
    linarith only [(hS p).mp hp, hsep, hw]
  have hrem : rim pos T R w ⊆ T \ S := by
    intro p hp
    obtain ⟨ht, hi⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨ht, ?_⟩
    intro hs
    linarith only [hi, (hS p).mp hs, hsep]
  have hadd : ((rim pos T R w).card : ℝ) + (S.card : ℝ) ≤ (T.card : ℝ) := by
    have h₁ := Finset.card_le_card hrem
    have h₂ := Finset.card_sdiff_add_card_eq_card hsub
    have h : (rim pos T R w).card + S.card ≤ T.card := by omega
    exact_mod_cast h
  have ht : (0 : ℝ) < T.card := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hle : (S.card : ℝ) ≤ (T.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [div_le_iff₀ ht]
  linarith only [hadd, hratio, mul_le_mul_of_nonneg_left hle hε]

/-- Z II.1. Relative boundary disks for every nonempty selection with
uniform local counts. At stage n use a radial step of at least n and
a growth factor of 1 + 1/(n+1). -/
theorem z_disks : ZDisks := by
  intro P pos hP hloc
  obtain ⟨p⟩ := hP
  obtain ⟨b, hb⟩ := exists_nat_gt ‖pos p‖
  obtain ⟨N, hN⟩ := disks_with_bound pos hloc
  choose D hD hbound using hN
  have hne (m : ℕ) (hm : b ≤ m) : (D m).Nonempty := by
    refine ⟨p, (hD m p).mpr ?_⟩
    exact hb.trans_le (Nat.cast_le.mpr hm)
  let a (n : ℕ) := b + n
  have hstep (n : ℕ) :
      ∃ r : ℕ, ((D (r + a n)).card : ℝ) ≤ (1 + tol n) * ((D r).card : ℝ) := by
    let u (k : ℕ) : ℝ := (D (a n * k)).card
    have h₁ : 1 ≤ u 1 := by
      dsimp only [u]
      rw [mul_one]
      have ha : b ≤ a n := by unfold a; omega
      have hc : 1 ≤ (D (a n)).card := Finset.card_pos.mpr (hne (a n) ha)
      exact_mod_cast hc
    have hpoly (k : ℕ) :
        u k ≤ ((N : ℝ) * (2 * (a n : ℝ)) ^ 2) * (k : ℝ) ^ 2 := by
      calc
        u k ≤ (N : ℝ) * (2 * ((a n : ℝ) * (k : ℝ))) ^ 2 := by
          dsimp only [u]
          exact_mod_cast hbound (a n * k)
        _ = _ := by ring
    obtain ⟨k, _, hk⟩ := exists_slow_step u h₁ hpoly
      (show 1 < 1 + tol n from lt_add_of_pos_right 1 (tol_pos n))
    refine ⟨a n * k, ?_⟩
    simpa only [u, mul_add, mul_one] using hk
  choose r hr using hstep
  let m (n : ℕ) := r n + a n
  have hge (n : ℕ) : b ≤ m n ∧ n ≤ m n := by
    dsimp only [m, a]
    omega
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  refine ⟨⟨fun n => (m n : ℝ), fun n => D (m n),
    fun n => hD (m n), ?_, fun n => hne (m n) (hge n).1, ?_⟩⟩
  · exact tendsto_atTop_mono (fun n => Nat.cast_le.mpr (hge n).2) hnat
  · intro w hw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tol_zero ?_ ?_
    · exact Eventually.of_forall fun _ =>
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [hnat.eventually (eventually_ge_atTop w)] with n hn
      refine rim_ratio pos (hD (r n)) (hD (m n)) (hne (m n) (hge n).1)
        (tol_pos n).le (hr n) hw ?_
      change w ≤ (n : ℝ) at hn
      simp only [m, a, Nat.cast_add]
      linarith only [hn, (Nat.cast_nonneg b : (0 : ℝ) ≤ (b : ℝ))]

end ShortPair

end Layers
