-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality

set_option autoImplicit false

theorem window_growth {K : ℝ} (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Config,
      (∀ p : E4, (((X.translate (-p)).window 3).card : ℝ) ^ 2 ≤
        K * (1 + (2 + ‖p‖) ^ 8)) →
      ∀ j : ℕ, ((X.window j).card : ℝ) ≤ C * (1 + (j : ℝ)) ^ (12 : ℕ) := by
  classical
  refine ⟨16 * 257 * K, by positivity, ?_⟩
  intro X hX j
  let bins : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(j : ℤ)) (j : ℤ)
  let W : (Fin 4 → ℤ) → Finset X.Site :=
    fun z => (X.translate (-(intVec z))).window 3
  have hbins : bins.card = (2 * j + 1) ^ 4 := by
    unfold bins
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hnorm_sq (v : E4) : ‖v‖ ^ 2 = ∑ i : Fin 4, |v i| ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
  have hnorm (v : E4) (r : ℝ) (hr : 0 ≤ r)
      (hv : ∀ i : Fin 4, |v i| ≤ r) : ‖v‖ ≤ 2 * r := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hnorm_sq v]
    calc
      (∑ i : Fin 4, |v i| ^ 2) ≤ ∑ _i : Fin 4, r ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg (v i)) (hv i) 2
      _ = (2 * r) ^ 2 := by
        rw [Fin.sum_univ_four]
        ring
  have hcenter : ∀ z ∈ bins, ‖intVec z‖ ≤ 2 * (j : ℝ) := by
    intro z hz
    simp only [bins, Fintype.mem_piFinset, Finset.mem_Icc] at hz
    refine hnorm (intVec z) (j : ℝ) (by positivity) ?_
    intro i
    change |(z i : ℝ)| ≤ (j : ℝ)
    apply abs_le.mpr
    constructor
    · exact_mod_cast (hz i).1
    · exact_mod_cast (hz i).2
  have hcover : X.window j ⊆ bins.biUnion W := by
    intro a ha
    have ha' : ‖X.pos a‖ < (j : ℝ) := Config.mem_window.mp ha
    let z : Fin 4 → ℤ := fun i => ⌊X.pos a i⌋
    have hz : z ∈ bins := by
      simp only [bins, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hcoord : |X.pos a i| ≤ ‖X.pos a‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg (X.pos a))
        rw [hnorm_sq (X.pos a)]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (|X.pos a k|))
          (Finset.mem_univ i)
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (hcoord.trans_lt ha')
      change -(j : ℤ) ≤ ⌊X.pos a i⌋ ∧ ⌊X.pos a i⌋ ≤ (j : ℤ)
      constructor
      · apply Int.le_floor.mpr
        push_cast
        exact hlo.le
      · apply le_of_lt
        apply Int.floor_lt.mpr
        push_cast
        exact hhi
    have hdist : ‖X.pos a - intVec z‖ ≤ 2 * (1 : ℝ) := by
      refine hnorm (X.pos a - intVec z) 1 (by norm_num) ?_
      intro i
      rw [PiLp.sub_apply]
      change |X.pos a i - (⌊X.pos a i⌋ : ℝ)| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (X.pos a i)))]
      linarith only [Int.lt_floor_add_one (X.pos a i)]
    refine Finset.mem_biUnion.mpr ⟨z, hz, ?_⟩
    refine (Config.mem_window (X := X.translate (-(intVec z)))
      (r := 3) (i := a)).mpr ?_
    change ‖X.pos a + -(intVec z)‖ < 3
    rw [← sub_eq_add_neg]
    exact lt_of_le_of_lt hdist (by norm_num)
  have hcount : (X.window j).card ≤ ∑ z ∈ bins, (W z).card := by
    refine (Finset.card_le_card hcover).trans ?_
    apply Finset.card_biUnion_le
  have hsquare (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn : n ≤ n ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [sq]
        simpa only [mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n from hn)
    exact_mod_cast hn
  have hpoly : 1 + (2 + 2 * (j : ℝ)) ^ 8 ≤ 257 * (1 + (j : ℝ)) ^ 8 := by
    have hbase : (1 : ℝ) ≤ 1 + (j : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg j)
    have hone : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 8 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num) hbase 8
    calc
      1 + (2 + 2 * (j : ℝ)) ^ 8
          ≤ (1 + (j : ℝ)) ^ 8 + (2 + 2 * (j : ℝ)) ^ 8 :=
        add_le_add hone le_rfl
      _ = 257 * (1 + (j : ℝ)) ^ 8 := by ring
  have hlocal : ∀ z ∈ bins,
      ((W z).card : ℝ) ≤ K * (257 * (1 + (j : ℝ)) ^ 8) := by
    intro z hz
    have hbase : 2 + ‖intVec z‖ ≤ 2 + 2 * (j : ℝ) :=
      add_le_add le_rfl (hcenter z hz)
    calc
      ((W z).card : ℝ) ≤ ((W z).card : ℝ) ^ 2 := hsquare (W z).card
      _ ≤ K * (1 + (2 + ‖intVec z‖) ^ 8) := hX (intVec z)
      _ ≤ K * (1 + (2 + 2 * (j : ℝ)) ^ 8) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) hbase 8)) hk.le
      _ ≤ K * (257 * (1 + (j : ℝ)) ^ 8) :=
        mul_le_mul_of_nonneg_left hpoly hk.le
  have hbins_le : (bins.card : ℝ) ≤ (2 * (1 + (j : ℝ))) ^ 4 := by
    rw [hbins]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc
    ((X.window j).card : ℝ)
        ≤ ∑ z ∈ bins, ((W z).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hcount
    _ ≤ ∑ _z ∈ bins, K * (257 * (1 + (j : ℝ)) ^ 8) :=
      Finset.sum_le_sum hlocal
    _ = (bins.card : ℝ) * (K * (257 * (1 + (j : ℝ)) ^ 8)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (1 + (j : ℝ))) ^ 4 * (K * (257 * (1 + (j : ℝ)) ^ 8)) :=
      mul_le_mul_of_nonneg_right hbins_le (by positivity)
    _ = 16 * 257 * K * (1 + (j : ℝ)) ^ 12 := by ring

end FourierGaps
