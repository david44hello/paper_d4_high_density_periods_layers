-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.PairMajorant
public import FourierGaps.SiteTransport
public import FourierGaps.UniformDecay
public import FourierGaps.VisibleCount

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality
open scoped Classical

set_option autoImplicit false

private theorem decay_ball_majorant :
    ∃ W : ℕ → ℝ, (∀ n, 0 < W n) ∧
      Summable (fun n => W n * (8 * (n : ℝ) + 1) ^ 4) ∧
      ∀ x : E4, decayWeight x ≤
        ∑' n : ℕ, if ‖x‖ ≤ (n : ℝ) then W n else 0 := by
  let W : ℕ → ℝ := fun n => 2 ^ 8 / ((n : ℝ) + 1) ^ 8
  have hW (n : ℕ) : 0 < W n := by
    unfold W
    positivity
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) := by
    have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((4 : ℕ) : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, Real.rpow_natCast] using
      (summable_nat_add_iff 1).mpr hp
  have hweighted : Summable (fun n => W n * (8 * (n : ℝ) + 1) ^ 4) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hW n).le (by positivity))
      (fun n => ?_) (hs.mul_left (2 ^ 8 * 8 ^ 4))
    have hn : 8 * (n : ℝ) + 1 ≤ 8 * ((n : ℝ) + 1) := by linarith
    calc
      W n * (8 * (n : ℝ) + 1) ^ 4
          ≤ W n * (8 * ((n : ℝ) + 1)) ^ 4 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hn 4) (hW n).le
      _ = 2 ^ 8 * 8 ^ 4 * (1 / ((n : ℝ) + 1) ^ 4) := by
        unfold W
        have hd : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
  refine ⟨W, hW, hweighted, ?_⟩
  intro x
  let g : ℕ → ℝ := fun n => if ‖x‖ ≤ (n : ℝ) then W n else 0
  have hg (n : ℕ) : 0 ≤ g n ∧ g n ≤ W n := by
    unfold g
    split
    · exact ⟨(hW n).le, le_rfl⟩
    · exact ⟨le_rfl, (hW n).le⟩
  have hgs : Summable g := by
    refine Summable.of_nonneg_of_le (fun n => (hg n).1) (fun n => ?_) hweighted
    have hn : (1 : ℝ) ≤ 8 * (n : ℝ) + 1 :=
      le_add_of_nonneg_left (by positivity)
    exact (hg n).2.trans (le_mul_of_one_le_right (hW n).le (one_le_pow₀ hn))
  let m : ℕ := ⌈‖x‖⌉₊
  have hm : ‖x‖ ≤ (m : ℝ) := Nat.le_ceil ‖x‖
  have hm' : (m : ℝ) + 1 ≤ 2 * (1 + ‖x‖) := by
    have hc : (m : ℝ) < ‖x‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg x)
    linarith [norm_nonneg x]
  refine le_trans ?_ (hgs.le_tsum m (fun n _ => (hg n).1))
  change decayWeight x ≤ if ‖x‖ ≤ (m : ℝ) then W m else 0
  rw [ite_eq_left hm]
  unfold decayWeight W
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hm' 8

theorem visible_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Config} {θ : ℝ}, 0 < θ → θ ≤ 1 / 10000000 →
      ∀ i : X.Site, Summable (fun j => if X.Visible θ j then decayWeight (X.pos j - X.pos i) else 0) ∧
        (∑' j, if X.Visible θ j then decayWeight (X.pos j - X.pos i) else 0) ≤ C := by
  obtain ⟨W, hW, hweighted, hball⟩ := decay_ball_majorant
  let C : ℝ := ∑' n : ℕ, W n * (8 * (n : ℝ) + 1) ^ 4
  have hC : 0 < C := by
    refine lt_of_lt_of_le ?_ (hweighted.le_tsum 0
      (fun n _ => mul_nonneg (hW n).le (by positivity)))
    exact mul_pos (hW 0) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro X θ hθ hs i
  let F : X.Site → ℝ := fun j =>
    if X.Visible θ j then decayWeight (X.pos j - X.pos i) else 0
  let B : ℕ → X.Site → ℝ := fun n j =>
    if j ∈ X.nearSites θ (n : ℝ) i then 1 else 0
  have hF (j : X.Site) : |F j| = F j := by
    apply abs_of_nonneg
    unfold F
    split
    · exact (decay_pos (X.pos j - X.pos i)).le
    · exact le_rfl
  have hb (n : ℕ) (j : X.Site) : 0 ≤ B n j := by
    unfold B
    split
    · exact zero_le_one
    · exact le_rfl
  have hzero (n : ℕ) (j : X.Site) (hj : j ∉ X.nearSites θ (n : ℝ) i) :
      B n j = 0 := ite_eq_right hj
  have ht (n : ℕ) : Summable (B n) := by
    apply summable_of_ne_finset_zero (s := X.nearSites θ (n : ℝ) i)
    exact hzero n
  have hcount (n : ℕ) :
      (∑ _k : Fin 1, ∑' j, B n j) ≤ (8 * (n : ℝ) + 1) ^ 4 * 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, mul_one,
      tsum_eq_sum (s := X.nearSites θ (n : ℝ) i) (hzero n)]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      (∑ j ∈ X.nearSites θ (n : ℝ) i, B n j)
          = ∑ _j ∈ X.nearSites θ (n : ℝ) i, (1 : ℝ) :=
            Finset.sum_congr rfl (fun _ hj => ite_eq_left hj)
      _ = ((X.nearSites θ (n : ℝ) i).card : ℝ) := by simp
      _ ≤ (2 * (n : ℝ) + 1) ^ 4 :=
        visible_count (X := X) hθ hs (X.pos i) (n : ℝ) hn
          (X.nearSites θ (n : ℝ) i) (fun _ hj => Config.mem_nearSites.mp hj)
      _ ≤ (8 * (n : ℝ) + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hn]) 4
  have hmajor (j : X.Site) : |F j| ≤ ∑' n : ℕ, W n * B n j := by
    rw [hF j]
    by_cases hj : X.Visible θ j
    · simp only [F, B, Config.mem_nearSites, hj, ite_true, true_and,
        mul_ite, mul_one, mul_zero]
      rw [dist_comm, dist_eq_norm]
      exact hball (X.pos j - X.pos i)
    · simp [F, B, Config.mem_nearSites, hj]
  obtain ⟨hsum, hbound⟩ := pair_majorant (X := X.Site) (m := 1)
    (fun _ => F) (fun n _ => B n) W 1
    (fun n => (hW n).le) hweighted
    (fun n _ j => hb n j) (fun n _ => ht n) hcount (fun _ j => hmajor j)
  change Summable F ∧ (∑' j, F j) ≤ C
  refine ⟨hsum 0, ?_⟩
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    one_smul, hF, mul_one] using hbound

end FourierGaps
