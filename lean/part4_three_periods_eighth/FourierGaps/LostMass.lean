-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.SampleError
public import FourierGaps.UniformDecay

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

def lostMass (X : Config) (θ : ℝ) (i : X.Site) : ℝ :=
  ∑' n : ℕ, if X.Reliable θ ((n : ℝ) + 2) i then 0 else (((n : ℝ) + 2) ^ 12)⁻¹

theorem lostMass_nonneg (X : Config) (θ : ℝ) (i : X.Site) :
    0 ≤ lostMass X θ i := by
  unfold lostMass
  apply tsum_nonneg
  intro n
  split <;> positivity

private theorem lostMass_inv_sq_summable :
    Summable (fun n : ℕ => (((n : ℝ) + 2) ^ 2)⁻¹) := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((2 : ℕ) : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
    simpa only [Real.rpow_natCast, one_div] using hp
  simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).mpr hs

private theorem lostMass_summable (X : Config) (θ : ℝ) (i : X.Site) :
    Summable (fun n : ℕ =>
      if X.Reliable θ ((n : ℝ) + 2) i then (0 : ℝ) else (((n : ℝ) + 2) ^ 12)⁻¹) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) lostMass_inv_sq_summable
  · split <;> positivity
  · split
    · positivity
    · have hr : 1 ≤ (n : ℝ) + 2 := by
        linarith only [show 0 ≤ (n : ℝ) by positivity]
      simpa only [one_div] using
        one_div_le_one_div_of_le (by positivity : 0 < ((n : ℝ) + 2) ^ 2)
          (pow_le_pow_right₀ hr (by norm_num : 2 ≤ 12))

theorem lostMass_mean :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Config} {θ : ℝ} (P : Presentation X), X.HalfDensity →
      0 < θ → θ ≤ 1 / 1000000000 →
      P.siteMean (lostMass X θ) ≤ K * (θ * P.strain θ + P.badMass θ) := by
  let w (n : ℕ) : ℝ := (((n : ℝ) + 2) ^ 2)⁻¹
  have hw : Summable w := lostMass_inv_sq_summable
  have hwpos (n : ℕ) : 0 < w n := by
    unfold w
    positivity
  have hsum : 0 < ∑' n, w n :=
    (hwpos 0).trans_le (hw.le_tsum 0 (fun n _ => (hwpos n).le))
  refine ⟨(∑' n, w n) * 10 ^ 60, mul_pos hsum (by positivity), ?_⟩
  intro X θ P hd hθ hs
  let d := θ * P.strain θ + P.badMass θ
  let F (i : X.Site) (n : ℕ) : ℝ :=
    if X.Reliable θ ((n : ℝ) + 2) i then 0 else (((n : ℝ) + 2) ^ 12)⁻¹
  let f (j : Fin P.size) := F (P.label (j, 0))
  have hf (j : Fin P.size) : Summable (f j) :=
    lostMass_summable X θ (P.label (j, 0))
  let g (n : ℕ) : ℝ := P.siteMean (fun i => F i n)
  have hg : Summable g :=
    (summable_sum (s := Finset.univ) (f := f) (fun j _ => hf j)).mul_left (P.size : ℝ)⁻¹
  have hexchange : P.siteMean (lostMass X θ) = ∑' n, g n := by
    change (P.size : ℝ)⁻¹ * (∑ j, ∑' n, f j n) =
      ∑' n, (P.size : ℝ)⁻¹ * ∑ j, f j n
    rw [tsum_mul_left,
      Summable.tsum_finsetSum (s := Finset.univ) (f := f) (fun j _ => hf j)]
  have hbound (n : ℕ) : g n ≤ w n * 10 ^ 60 * d := by
    let R := (n : ℝ) + 2
    have hr : 1 ≤ R := by
      unfold R
      linarith only [show 0 ≤ (n : ℝ) by positivity]
    have hR : 0 < R := zero_lt_one.trans_le hr
    let b (i : X.Site) : ℝ := if X.Reliable θ R i then 0 else 1
    have hb : P.siteMean b ≤ 10 ^ 60 * R ^ 10 * d :=
      P.failure_cost hd hθ (hs.trans (by norm_num)) hr
    have hF (i : X.Site) : F i n = (R ^ 12)⁻¹ * b i := by
      change (if X.Reliable θ R i then (0 : ℝ) else (R ^ 12)⁻¹) =
        (R ^ 12)⁻¹ * (if X.Reliable θ R i then 0 else 1)
      by_cases hi : X.Reliable θ R i <;> simp [hi]
    calc
      g n = (R ^ 12)⁻¹ * P.siteMean b := by
        unfold g Presentation.siteMean
        simp_rw [hF, ← Finset.mul_sum]
        rw [mul_left_comm]
      _ ≤ (R ^ 12)⁻¹ * (10 ^ 60 * R ^ 10 * d) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (R ^ 2)⁻¹ * 10 ^ 60 * d := by
        field_simp
  calc
    P.siteMean (lostMass X θ) = ∑' n, g n := hexchange
    _ ≤ ∑' n, w n * 10 ^ 60 * d :=
      hg.tsum_le_tsum hbound ((hw.mul_right (10 ^ 60)).mul_right d)
    _ = (∑' n, w n) * 10 ^ 60 * d := by
      rw [tsum_mul_right, tsum_mul_right]

theorem lostMass_cost :
    ∃ K : ℝ, 0 < K ∧ ∀ T ≥ T₀, ∀ {X : Config} {θ : ℝ} (i : X.Site) (x : E4),
      (∀ R : ℝ, 2 ≤ R → ‖x‖ ≤ R - 1 → ¬ X.Reliable θ R i) →
      |fStar T x| ≤ K * lostMass X θ i * decayWeight x := by
  obtain ⟨C, hC, hdecay⟩ := uniform_derivatives 12 0
  refine ⟨C * 3 ^ 12, by positivity, ?_⟩
  intro T ht X θ i x hfail
  let n : ℕ := ⌈‖x‖⌉₊
  let R := (n : ℝ) + 2
  have hn : ‖x‖ ≤ (n : ℝ) := Nat.le_ceil ‖x‖
  have hr : 2 ≤ R := by
    unfold R
    exact le_add_of_nonneg_left (by positivity)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) hr
  have hfailR : ¬ X.Reliable θ R i := by
    apply hfail R hr
    unfold R
    linarith only [hn]
  have hmass : (R ^ 12)⁻¹ ≤ lostMass X θ i := by
    calc
      (R ^ 12)⁻¹ = (if X.Reliable θ R i then (0 : ℝ) else (R ^ 12)⁻¹) :=
        (ite_eq_right hfailR).symm
      _ ≤ lostMass X θ i :=
        (lostMass_summable X θ i).le_tsum n (fun m _ => by split <;> positivity)
  have hupper : R ≤ 3 * (1 + ‖x‖) := by
    have hc : (n : ℝ) < ‖x‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg x)
    unfold R
    linarith only [hc, norm_nonneg x]
  have hx := hdecay T ht x x (by linarith only [norm_nonneg x]) 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hx
  calc
    |fStar T x| ≤ C * 3 ^ 12 * (R ^ 12)⁻¹ * decayWeight x := by
      rw [mul_right_comm (C * 3 ^ 12) ((R ^ 12)⁻¹) (decayWeight x),
        ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        |fStar T x| * R ^ 12 ≤ |fStar T x| * (3 * (1 + ‖x‖)) ^ 12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hupper 12) (abs_nonneg _)
        _ = |fStar T x| * (1 + ‖x‖) ^ 12 * 3 ^ 12 := by
          rw [mul_pow, mul_comm ((3 : ℝ) ^ 12), ← mul_assoc]
        _ ≤ C * decayWeight x * 3 ^ 12 :=
          mul_le_mul_of_nonneg_right hx (by positivity)
        _ = C * 3 ^ 12 * decayWeight x := mul_right_comm _ _ _
    _ ≤ C * 3 ^ 12 * lostMass X θ i * decayWeight x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmass (by positivity)) (decay_pos x).le

end FourierGaps
