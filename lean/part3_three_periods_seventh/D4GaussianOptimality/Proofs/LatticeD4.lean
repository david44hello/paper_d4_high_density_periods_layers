-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Defs
public import D4GaussianOptimality.Witnesses
public import Mathlib.Tactic

/-!
# Foundations of the `D₄` Lattice

Combinatorial, metric, symmetry, and summability foundations for `D₄`:
- Exact shell characterizations and counts `r₁ = 24, r₂ = 24, r₃ = 96, r₄ = 24`, plus `r_m ≤ 120 m²` for `m ≥ 5`.
- Summability of `exp(-a |v|²)` and polynomial-weighted Gaussians over `D₄`.
- Root reflection step for Section 4 (`v = w + h r` with `w ⊥ r` and `w - h r` a signed permutation of `v`).
- Orthogonal self-duality matrix `Q0Mat` (`√2 Q0Mat L* = D₄`) and 4×4 Hadamard symmetry `H4Mat`
  giving degree-4 shell isotropy (`M₄ = 3 M₂₂`).
- Covolume `volume d4FundDomain = 2`.
-/

@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix

/-- Orthogonal block-Hadamard matrix `O = diag(H₂, H₂) / √2` satisfying `√2 O L* = D₄`. -/
def Q0Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / Real.sqrt 2 : ℝ) • !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]

/-- Normalized `4 × 4` Hadamard matrix `(1/2) H₄ ∈ O(4)` preserving `D₄`. -/
def H4Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

theorem toEuclideanLin_apply_coord (M : Matrix (Fin 4) (Fin 4) ℝ) (v : E4) (i : Fin 4) :
    (M.toEuclideanLin v) i = ∑ j : Fin 4, M i j * v j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct]

theorem Q0Mat_symm : Q0Matᵀ = Q0Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q0Mat]

/-- `Q0Mat` is orthogonal and symmetric (`Q0Matᵀ = Q0Mat`, `Q0Mat * Q0Mat = 1`). -/
theorem Q0Mat_orth : Q0Mat ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Q0Mat_symm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q0Mat, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    norm_num

private theorem H4Mat_symm : H4Matᵀ = H4Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H4Mat]

private theorem H4Mat_mul_self : H4Mat * H4Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H4Mat, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

/-- `H4Mat` is orthogonal, symmetric, and preserves `D₄`. -/
theorem H4Mat_orth : H4Mat ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, H4Mat_symm, H4Mat_mul_self]

private theorem H4Mat_mem_D4_of_mem {v : E4} (hv : v ∈ D4) : H4Mat.toEuclideanLin v ∈ D4 := by
  rcases hv with ⟨z, hz, ⟨k, hk⟩⟩
  rw [Fin.sum_univ_four] at hk
  have hk' : (z 0 : ℝ) + z 1 + z 2 + z 3 = (k : ℝ) + (k : ℝ) := by exact_mod_cast hk
  refine ⟨![k, k - z 2 - z 3, k - z 1 - z 3, k - z 1 - z 2], ?_,
    ⟨2 * k - z 1 - z 2 - z 3, ?_⟩⟩
  · intro i
    fin_cases i <;>
      simp [Matrix.toEuclideanLin, H4Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hz] <;>
      linarith
  · simp [Fin.sum_univ_four]
    ring

theorem H4Mat_preserves_D4 (v : E4) : H4Mat.toEuclideanLin v ∈ D4 ↔ v ∈ D4 := by
  constructor
  · intro h
    have hinv : H4Mat.toEuclideanLin (H4Mat.toEuclideanLin v) = v := by
      ext i
      fin_cases i <;>
        simp [toEuclideanLin_apply_coord, H4Mat, Fin.sum_univ_four] <;>
        ring
    rw [← hinv]
    exact H4Mat_mem_D4_of_mem h
  · exact H4Mat_mem_D4_of_mem

/-- Every vector of `D₄` has even integer squared norm `2m`. -/
theorem d4_norm_sq_even (v : E4) (hv : v ∈ D4) : ∃ m : ℕ, ‖v‖ ^ 2 = 2 * (m : ℝ) := by
  rcases hv with ⟨z, hz, ⟨k, hk⟩⟩
  have hpar : ∀ a : ℤ, Even (a ^ 2 - a) := fun a => by
    rcases Int.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨2 * q ^ 2 - q, by ring⟩
    · exact ⟨2 * q ^ 2 + q, by ring⟩
  have hdiff : Even (∑ i : Fin 4, (z i ^ 2 - z i)) :=
    Finset.even_sum _ fun i _ => hpar (z i)
  rw [Finset.sum_sub_distrib] at hdiff
  have hev : Even (∑ i : Fin 4, z i ^ 2) := by
    have : (∑ i : Fin 4, z i ^ 2) = (∑ i : Fin 4, z i ^ 2 - ∑ i : Fin 4, z i) + ∑ i : Fin 4, z i := by ring
    rw [this]
    exact hdiff.add ⟨k, hk⟩
  rcases hev with ⟨m, hm⟩
  have hnn : 0 ≤ ∑ i : Fin 4, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm0 : 0 ≤ m := by omega
  refine ⟨m.toNat, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hcast : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = 2 * (m.toNat : ℝ) := by
    have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    have : ∑ i : Fin 4, z i ^ 2 = 2 * (m.toNat : ℤ) := by omega
    exact_mod_cast this
  simpa [hz, Real.norm_eq_abs, sq_abs] using hcast

private theorem int_abs_le_of_sq_le_two_mul {z : ℤ} {m : ℕ} (h : z ^ 2 ≤ (2 * m : ℤ)) :
    -(m : ℤ) ≤ z ∧ z ≤ (m : ℤ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, mul_zero] at h
    have hz0 : z = 0 := by nlinarith
    omega
  · constructor
    · by_contra hlt
      have h1 : z ≤ -(m : ℤ) - 1 := by omega
      have h2 : (m : ℤ) + 1 ≤ -z := by omega
      have h3 : ((m : ℤ) + 1) ^ 2 ≤ z ^ 2 := by nlinarith
      nlinarith
    · by_contra hlt
      have h1 : (m : ℤ) + 1 ≤ z := by omega
      have h3 : ((m : ℤ) + 1) ^ 2 ≤ z ^ 2 := by nlinarith
      nlinarith

/-- `d4Shell m` is precisely `{v ∈ D₄ : ‖v‖² = 2m}`. -/
theorem coe_d4Shell_eq (m : ℕ) : (d4Shell m : Set E4) = {v : E4 | v ∈ D4 ∧ ‖v‖ ^ 2 = 2 * (m : ℝ)} := by
  ext v
  simp only [Finset.mem_coe, d4Shell, Finset.mem_image, Finset.mem_filter, d4IntBox,
    Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨⟨_, hev⟩, hsq⟩, rfl⟩
    refine ⟨⟨z, fun _ => rfl, Int.even_iff.mpr hev⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have hcast : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = 2 * (m : ℝ) := by
      exact_mod_cast hsq
    simpa [intVec, Real.norm_eq_abs, sq_abs] using hcast
  · rintro ⟨⟨z, hz, hev⟩, hnorm⟩
    have hv : v = intVec z := by ext i; exact hz i
    have hsq_r : ∑ j : Fin 4, (z j : ℝ) ^ 2 = 2 * (m : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq] at hnorm
      simpa [hz, Real.norm_eq_abs, sq_abs] using hnorm
    have hsq_z : ∑ j : Fin 4, z j ^ 2 = (2 * m : ℤ) := by exact_mod_cast hsq_r
    refine ⟨z, ⟨⟨fun i => ?_, Int.even_iff.mp hev⟩, hsq_z⟩, hv.symm⟩
    have hi_le : z i ^ 2 ≤ (2 * m : ℤ) := by
      have h1 : z i ^ 2 ≤ ∑ j : Fin 4, z j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      omega
    exact int_abs_le_of_sq_le_two_mul hi_le

private theorem d4Shell_int_eq_box (m B : ℕ) (hB : 2 * m < (B + 1) ^ 2) :
    ((d4IntBox m).filter fun z => ∑ i : Fin 4, z i ^ 2 = (2 * m : ℤ)) =
      ((d4IntBox B).filter fun z => ∑ i : Fin 4, z i ^ 2 = (2 * m : ℤ)) := by
  ext z
  simp only [Finset.mem_filter, d4IntBox, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hev⟩, hsq⟩
    refine ⟨⟨fun i => ?_, hev⟩, hsq⟩
    have hi_le : z i ^ 2 ≤ (2 * m : ℤ) := by
      have h1 : z i ^ 2 ≤ ∑ j : Fin 4, z j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      omega
    have hB' : (2 * m : ℤ) < ((B : ℤ) + 1) ^ 2 := by exact_mod_cast hB
    constructor
    · by_contra hlt; have : (B : ℤ) + 1 ≤ -z i := by omega
      nlinarith
    · by_contra hlt; have : (B : ℤ) + 1 ≤ z i := by omega
      nlinarith
  · rintro ⟨⟨_, hev⟩, hsq⟩
    refine ⟨⟨fun i => ?_, hev⟩, hsq⟩
    have hi_le : z i ^ 2 ≤ (2 * m : ℤ) := by
      have h1 : z i ^ 2 ≤ ∑ j : Fin 4, z j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
      omega
    exact int_abs_le_of_sq_le_two_mul hi_le

/-- `r₃ = 96` and `r₄ = 24`. -/
theorem card_d4Shell_three : (d4Shell 3).card = 96 := by
  rw [d4Shell, Finset.card_image_of_injective _ intVec_injective, d4Shell_int_eq_box 3 2 (by norm_num)]
  decide

theorem card_d4Shell_four : (d4Shell 4).card = 24 := by
  rw [d4Shell, Finset.card_image_of_injective _ intVec_injective, d4Shell_int_eq_box 4 2 (by norm_num)]
  decide

/-- Elementary lattice-point box bound `r_m ≤ 120 m²` for all `m ≥ 5` (and `(2√(2m)+1)⁴`). -/
theorem card_d4Shell_le (m : ℕ) (hm : 5 ≤ m) : ((d4Shell m).card : ℝ) ≤ 120 * (m : ℝ) ^ 2 := by
  let B : ℕ := Nat.sqrt (2 * m)
  have hB : 2 * m < (B + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (2 * m)
    simpa [B, sq] using this
  have hcard_le : (d4Shell m).card ≤ (2 * B + 1) ^ 4 := by
    rw [d4Shell, Finset.card_image_of_injective _ intVec_injective, d4Shell_int_eq_box m B hB]
    calc (((d4IntBox B).filter _).card)
        ≤ (d4IntBox B).card := Finset.card_filter_le _ _
      _ ≤ (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(B : ℤ)) (B : ℤ)).card :=
          Finset.card_filter_le _ _
      _ = (2 * B + 1) ^ 4 := by
          rw [Fintype.card_piFinset]
          simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          omega
  have hB_le : (B : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := by
    have hsq : B * B ≤ 2 * m := Nat.sqrt_le (2 * m)
    have hsq' : (B : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
      have : ((B * B : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hsq
      simpa [sq] using this
    exact Real.le_sqrt_of_sq_le hsq'
  have hmr : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hs2_lt : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlin : (2 * (B : ℝ) + 1) ≤ (33 / 10 : ℝ) * Real.sqrt (m : ℝ) := by
    have hmul : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul (by norm_num) (m : ℝ)
    have hsm_ge : (223 / 100 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      norm_num
      linarith
    nlinarith
  have hpow : (2 * (B : ℝ) + 1) ^ 4 ≤ ((33 / 10 : ℝ) * Real.sqrt (m : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hlin 4
  have hcast_le : ((d4Shell m).card : ℝ) ≤ (2 * (B : ℝ) + 1) ^ 4 := by
    exact_mod_cast hcard_le
  have hsq_sq : (Real.sqrt (m : ℝ)) ^ 4 = (m : ℝ) ^ 2 := by
    have h0 : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
    calc (Real.sqrt (m : ℝ)) ^ 4 = ((Real.sqrt (m : ℝ)) ^ 2) ^ 2 := by ring
      _ = (m : ℝ) ^ 2 := by rw [h0]
  calc ((d4Shell m).card : ℝ)
      ≤ (2 * (B : ℝ) + 1) ^ 4 := hcast_le
    _ ≤ ((33 / 10 : ℝ) * Real.sqrt (m : ℝ)) ^ 4 := hpow
    _ = (33 / 10 : ℝ) ^ 4 * (m : ℝ) ^ 2 := by rw [mul_pow, hsq_sq]
    _ ≤ 120 * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]

private theorem card_d4Shell_poly_le (m : ℕ) : ((d4Shell m).card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 4 := by
  have hcard : (d4Shell m).card ≤ (2 * m + 1) ^ 4 := by
    rw [d4Shell, Finset.card_image_of_injective _ intVec_injective]
    calc (((d4IntBox m).filter _).card)
        ≤ (d4IntBox m).card := Finset.card_filter_le _ _
      _ ≤ (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) (m : ℤ)).card :=
          Finset.card_filter_le _ _
      _ = (2 * m + 1) ^ 4 := by
          rw [Fintype.card_piFinset]
          simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          omega
  exact_mod_cast hcard

theorem summable_nat_pow_mul_exp {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable fun m : ℕ => ((m : ℝ) + 1) ^ p * Real.exp (-c * (m : ℝ)) := by
  let q : ℕ := p + 2
  have hdom : Summable fun m : ℕ =>
      (Real.exp c * ((Nat.factorial q : ℝ) / c ^ q)) * ((m : ℝ) + 1)⁻¹ ^ 2 := by
    refine Summable.mul_left _ ?_
    refine summable_of_sum_le (fun m => by positivity) (c := (2 : ℝ)) fun s => ?_
    let N : ℕ := s.sup id + 1
    have hs_sub : s ⊆ Finset.range N := fun m hm =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have hbound : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((m : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
      intro M
      cases M with
      | zero => simp
      | succ n =>
        cases n with
        | zero => simp
        | succ k =>
          have hstep : ∀ m : ℕ, 1 ≤ m → ((m : ℝ) + 1)⁻¹ ^ 2 ≤ (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ := by
            intro m hm
            have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
            have hpos1 : (0 : ℝ) < m := by linarith
            have hpos2 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
            rw [inv_pow, ← one_div, ← one_div, ← one_div,
              div_sub_div _ _ hpos1.ne' hpos2.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hsum : ∑ m ∈ Finset.range (k + 2), ((m : ℝ) + 1)⁻¹ ^ 2 =
              1 + ∑ m ∈ Finset.Ico 1 (k + 2), ((m : ℝ) + 1)⁻¹ ^ 2 := by
            rw [show Finset.range (k + 2) = insert 0 (Finset.Ico 1 (k + 2)) by
              ext x; simp [Finset.mem_Ico]; omega,
              Finset.sum_insert (by simp)]
            norm_num
          rw [hsum]
          have htele : ∀ t : ℕ, ∑ m ∈ Finset.Ico 1 (t + 2), ((m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹) =
              1 - ((t + 2 : ℕ) : ℝ)⁻¹ := by
            intro t
            induction t with
            | zero => simp; norm_num
            | succ j ihj =>
              rw [Finset.sum_Ico_succ_top (by omega), ihj]
              push_cast
              ring
          have hle : ∑ m ∈ Finset.Ico 1 (k + 2), ((m : ℝ) + 1)⁻¹ ^ 2 ≤
              ∑ m ∈ Finset.Ico 1 (k + 2), ((m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹) :=
            Finset.sum_le_sum fun m hm => hstep m (Finset.mem_Ico.mp hm).1
          have hnn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
          linarith [htele k]
    calc ∑ m ∈ s, ((m : ℝ) + 1)⁻¹ ^ 2
        ≤ ∑ m ∈ Finset.range N, ((m : ℝ) + 1)⁻¹ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ => by positivity)
      _ ≤ 2 := hbound N
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  have harg : 0 ≤ c * ((m : ℝ) + 1) := by positivity
  have hfact : (c * ((m : ℝ) + 1)) ^ q / (Nat.factorial q : ℝ) ≤ Real.exp (c * ((m : ℝ) + 1)) :=
    Real.pow_div_factorial_le_exp _ harg q
  have hpos_m : 0 < (m : ℝ) + 1 := by positivity
  have hpos_exp : 0 < Real.exp (c * ((m : ℝ) + 1)) := Real.exp_pos _
  have hpos_fac : (0 : ℝ) < Nat.factorial q := by positivity
  have hpos_cq : (0 : ℝ) < c ^ q := by positivity
  have hinv_exp : Real.exp (-c * (m : ℝ)) = Real.exp c / Real.exp (c * ((m : ℝ) + 1)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hinv_exp]
  have h1 : ((m : ℝ) + 1) ^ q / Real.exp (c * ((m : ℝ) + 1)) ≤ (Nat.factorial q : ℝ) / c ^ q := by
    rw [div_le_div_iff₀ hpos_exp hpos_cq]
    have h2 : c ^ q * ((m : ℝ) + 1) ^ q ≤ (Nat.factorial q : ℝ) * Real.exp (c * ((m : ℝ) + 1)) := by
      rw [← mul_pow, mul_comm (Nat.factorial q : ℝ)]
      exact (div_le_iff₀ hpos_fac).mp hfact
    linarith
  have hsplit : ((m : ℝ) + 1) ^ p = ((m : ℝ) + 1) ^ q * ((m : ℝ) + 1)⁻¹ ^ 2 := by
    have : q = p + 2 := rfl
    rw [this, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos_m.ne', one_pow, mul_one]
  calc ((m : ℝ) + 1) ^ p * (Real.exp c / Real.exp (c * ((m : ℝ) + 1)))
      = Real.exp c * (((m : ℝ) + 1) ^ q / Real.exp (c * ((m : ℝ) + 1))) * ((m : ℝ) + 1)⁻¹ ^ 2 := by
        rw [hsplit]; ring
    _ ≤ Real.exp c * ((Nat.factorial q : ℝ) / c ^ q) * ((m : ℝ) + 1)⁻¹ ^ 2 := by
        gcongr

private def d4ShellIndex (v : D4) : ℕ :=
  (d4_norm_sq_even v.1 v.2).choose

private theorem d4ShellIndex_spec (v : D4) : ‖(v : E4)‖ ^ 2 = 2 * (d4ShellIndex v : ℝ) :=
  (d4_norm_sq_even v.1 v.2).choose_spec

private theorem mem_d4Shell_index (v : D4) : (v : E4) ∈ d4Shell (d4ShellIndex v) := by
  rw [← Finset.mem_coe, coe_d4Shell_eq]
  exact ⟨v.2, d4ShellIndex_spec v⟩

/-- Gaussian summability on `D₄` (with arbitrary shift `w` and polynomial weight `‖v + w‖^k`). -/
theorem summable_D4_poly_exp (a : ℝ) (ha : 0 < a) (w : E4) (k : ℕ) :
    Summable fun v : D4 => ‖(v : E4) + w‖ ^ k * Real.exp (-a * ‖(v : E4) + w‖ ^ 2) := by
  let C : ℝ := Real.exp (a * ‖w‖ ^ 2) * (2 ^ k * (1 + ‖w‖) ^ k)
  have hC : 0 ≤ C := by positivity
  -- Bound each term by a function of `d4ShellIndex v` alone
  have hpt : ∀ v : D4,
      ‖(v : E4) + w‖ ^ k * Real.exp (-a * ‖(v : E4) + w‖ ^ 2) ≤
        C * ((d4ShellIndex v : ℝ) + 1) ^ k * Real.exp (-a * (d4ShellIndex v : ℝ)) := by
    intro v
    have htri : ‖(v : E4)‖ ≤ ‖(v : E4) + w‖ + ‖w‖ := by
      simpa using norm_sub_le ((v : E4) + w) w
    have hsq : (1 / 2 : ℝ) * ‖(v : E4)‖ ^ 2 - ‖w‖ ^ 2 ≤ ‖(v : E4) + w‖ ^ 2 := by
      have h2 : ‖(v : E4)‖ ^ 2 ≤ (‖(v : E4) + w‖ + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖(v : E4) + w‖ - ‖w‖)]
    have hexp : Real.exp (-a * ‖(v : E4) + w‖ ^ 2) ≤
        Real.exp (a * ‖w‖ ^ 2) * Real.exp (-a * (d4ShellIndex v : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hidx := d4ShellIndex_spec v
      nlinarith
    have hnorm : ‖(v : E4) + w‖ ≤ 2 * (1 + ‖w‖) * ((d4ShellIndex v : ℝ) + 1) := by
      have h1 : ‖(v : E4) + w‖ ≤ ‖(v : E4)‖ + ‖w‖ := norm_add_le _ _
      have h2 : ‖(v : E4)‖ ≤ (d4ShellIndex v : ℝ) + 1 := by
        have hidx := d4ShellIndex_spec v
        nlinarith [norm_nonneg (v : E4), sq_nonneg ((d4ShellIndex v : ℝ) - 1)]
      nlinarith [norm_nonneg w]
    have hpow : ‖(v : E4) + w‖ ^ k ≤ (2 ^ k * (1 + ‖w‖) ^ k) * ((d4ShellIndex v : ℝ) + 1) ^ k := by
      calc ‖(v : E4) + w‖ ^ k
          ≤ (2 * (1 + ‖w‖) * ((d4ShellIndex v : ℝ) + 1)) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm k
        _ = (2 ^ k * (1 + ‖w‖) ^ k) * ((d4ShellIndex v : ℝ) + 1) ^ k := by
            rw [mul_pow, mul_pow]
    calc ‖(v : E4) + w‖ ^ k * Real.exp (-a * ‖(v : E4) + w‖ ^ 2)
        ≤ ((2 ^ k * (1 + ‖w‖) ^ k) * ((d4ShellIndex v : ℝ) + 1) ^ k) *
            (Real.exp (a * ‖w‖ ^ 2) * Real.exp (-a * (d4ShellIndex v : ℝ))) :=
          mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity)
      _ = C * ((d4ShellIndex v : ℝ) + 1) ^ k * Real.exp (-a * (d4ShellIndex v : ℝ)) := by
          simp only [C]; ring
  -- Summability of the fiberwise majorant via the sigma decomposition `v ↦ ⟨d4ShellIndex v, v⟩`
  let g : ℕ → ℝ := fun m => C * ((m : ℝ) + 1) ^ k * Real.exp (-a * (m : ℝ))
  have hg_nn : ∀ m, 0 ≤ g m := fun m => by dsimp [g]; positivity
  have hg_sum : Summable fun m : ℕ => ((d4Shell m).card : ℝ) * g m := by
    have hmaj : Summable fun m : ℕ =>
        (C * 2 ^ 4) * (((m : ℝ) + 1) ^ (k + 4) * Real.exp (-a * (m : ℝ))) :=
      (summable_nat_pow_mul_exp ha (k + 4)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hmaj
    have hc := card_d4Shell_poly_le m
    have h2m : (2 * (m : ℝ) + 1) ^ 4 ≤ 2 ^ 4 * ((m : ℝ) + 1) ^ 4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    have hcard' : ((d4Shell m).card : ℝ) ≤ 2 ^ 4 * ((m : ℝ) + 1) ^ 4 := le_trans hc h2m
    dsimp [g]
    have hexp_nn : 0 ≤ Real.exp (-a * (m : ℝ)) := Real.exp_nonneg _
    have hpow_eq : ((m : ℝ) + 1) ^ (k + 4) = ((m : ℝ) + 1) ^ 4 * ((m : ℝ) + 1) ^ k := by
      rw [pow_add, mul_comm]
    rw [hpow_eq]
    calc ((d4Shell m).card : ℝ) * (C * ((m : ℝ) + 1) ^ k * Real.exp (-a * (m : ℝ)))
        ≤ (2 ^ 4 * ((m : ℝ) + 1) ^ 4) * (C * ((m : ℝ) + 1) ^ k * Real.exp (-a * (m : ℝ))) := by
          gcongr
      _ = C * 2 ^ 4 * (((m : ℝ) + 1) ^ 4 * ((m : ℝ) + 1) ^ k * Real.exp (-a * (m : ℝ))) := by
          ring
  -- Summability of `v ↦ g (d4ShellIndex v)` over `D4`
  have hsum_maj : Summable fun v : D4 => g (d4ShellIndex v) := by
    refine summable_of_sum_le (fun v => hg_nn _) (c := ∑' m : ℕ, ((d4Shell m).card : ℝ) * g m) ?_
    intro s
    let M : Finset ℕ := s.image d4ShellIndex
    have hdecomp : ∑ v ∈ s, g (d4ShellIndex v) =
        ∑ m ∈ M, ∑ v ∈ s.filter (fun v => d4ShellIndex v = m), g (d4ShellIndex v) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := d4ShellIndex) (fun v hv => Finset.mem_image_of_mem _ hv)]
    rw [hdecomp]
    calc ∑ m ∈ M, ∑ v ∈ s.filter (fun v => d4ShellIndex v = m), g (d4ShellIndex v)
        ≤ ∑ m ∈ M, ((d4Shell m).card : ℝ) * g m := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hconst : ∑ v ∈ s.filter (fun v => d4ShellIndex v = m), g (d4ShellIndex v) =
              ((s.filter (fun v => d4ShellIndex v = m)).card : ℝ) * g m := by
            rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])]
            simp [nsmul_eq_mul]
          rw [hconst]
          gcongr
          have hcard : (s.filter (fun v => d4ShellIndex v = m)).card ≤ (d4Shell m).card := by
            have hinj : Function.Injective (fun v : D4 => (v : E4)) := Subtype.val_injective
            rw [← Finset.card_image_of_injective _ hinj]
            refine Finset.card_le_card fun x hx => ?_
            rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
            have hidx := (Finset.mem_filter.mp hv).2
            rw [← hidx]
            exact mem_d4Shell_index v
          exact_mod_cast hcard
      _ ≤ ∑' m : ℕ, ((d4Shell m).card : ℝ) * g m :=
          hg_sum.sum_le_tsum M (fun m _ => by positivity)
  exact Summable.of_nonneg_of_le (fun v => by positivity) hpt hsum_maj

theorem summable_D4Nonzero_exp (a : ℝ) (ha : 0 < a) :
    Summable fun v : D4Nonzero => Real.exp (-a * ‖(v : E4)‖ ^ 2) := by
  have hD4 := summable_D4_poly_exp a ha 0 0
  let emb : D4Nonzero → D4 := fun v => ⟨v.1, v.2.1⟩
  have hinj : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg (fun a : D4 => a.1) h)
  have hcomp := hD4.comp_injective hinj
  refine hcomp.congr fun v => ?_
  simp [emb]

theorem mem_d4Shell_iff {m : ℕ} {v : E4} :
    v ∈ d4Shell m ↔ v ∈ D4 ∧ ‖v‖ ^ 2 = 2 * (m : ℝ) := by
  rw [← Finset.mem_coe, coe_d4Shell_eq]
  rfl

/-- Shell decomposition of `energyD4 a`. -/
theorem energyD4_eq_tsum_shells (a : ℝ) (ha : 0 < a) :
    energyD4 a = ∑' m : ℕ, ((d4Shell (m + 1)).card : ℝ) * Real.exp (-2 * a * ((m + 1 : ℕ) : ℝ)) := by
  have hsum_D4 := summable_D4Nonzero_exp a ha
  let f : D4Nonzero → ℝ := fun v => Real.exp (-a * ‖(v : E4)‖ ^ 2)
  let g : ℕ → ℝ := fun m => ((d4Shell (m + 1)).card : ℝ) * Real.exp (-2 * a * ((m + 1 : ℕ) : ℝ))
  let embShell : ∀ m : ℕ, {x : E4 // x ∈ d4Shell (m + 1)} ↪ D4Nonzero := fun m =>
    ⟨fun x => ⟨x.1, by
      have hp := mem_d4Shell_iff.mp x.2
      refine ⟨hp.1, fun h0 => ?_⟩
      have hnorm := hp.2
      rw [h0, norm_zero, zero_pow (by norm_num)] at hnorm
      have : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
      linarith⟩,
    fun x y h => Subtype.ext (congrArg (fun a : D4Nonzero => a.1) h)⟩
  let shellSet : ℕ → Finset D4Nonzero := fun m => (d4Shell (m + 1)).attach.map (embShell m)
  have hshell_eq : ∀ m : ℕ, g m = ∑ v ∈ shellSet m, f v := by
    intro m
    dsimp [shellSet]
    rw [Finset.sum_map]
    have hcongr : ∀ x ∈ (d4Shell (m + 1)).attach,
        f (embShell m x) = Real.exp (-2 * a * ((m + 1 : ℕ) : ℝ)) := by
      intro x _
      have hp := mem_d4Shell_iff.mp x.2
      change Real.exp (-a * ‖x.1‖ ^ 2) = Real.exp (-2 * a * ((m + 1 : ℕ) : ℝ))
      rw [hp.2]; congr 1; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hdisj : Pairwise fun m₁ m₂ => Disjoint (shellSet m₁) (shellSet m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨x₁, _, hx1⟩
    rcases Finset.mem_map.mp hv2 with ⟨x₂, _, hx2⟩
    have hval : x₁.1 = x₂.1 :=
      (congrArg (fun a : D4Nonzero => a.1) hx1).trans
        (congrArg (fun a : D4Nonzero => a.1) hx2).symm
    have h1 := (mem_d4Shell_iff.mp x₁.2).2
    have h2 := (mem_d4Shell_iff.mp x₂.2).2
    rw [hval] at h1
    have hcast : ((m₁ + 1 : ℕ) : ℝ) = ((m₂ + 1 : ℕ) : ℝ) := by linarith
    have : m₁ + 1 = m₂ + 1 := by exact_mod_cast hcast
    exact hne (by omega)
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, g m =
      ∑ v ∈ (Finset.range N).biUnion shellSet, f v := by
    intro N
    rw [Finset.sum_biUnion (fun m₁ _ m₂ _ hne => hdisj hne)]
    exact Finset.sum_congr rfl fun m _ => hshell_eq m
  have hcover : ∀ v : D4Nonzero, ∃ m : ℕ, v ∈ shellSet m := by
    intro v
    have hpos : 1 ≤ d4ShellIndex ⟨v.1, v.2.1⟩ := by
      by_contra h0
      have hz : d4ShellIndex ⟨v.1, v.2.1⟩ = 0 := by omega
      have hnorm := d4ShellIndex_spec ⟨v.1, v.2.1⟩
      rw [hz] at hnorm
      simp only [Nat.cast_zero, mul_zero] at hnorm
      exact v.2.2 (norm_eq_zero.mp (by nlinarith [norm_nonneg (v : E4)]))
    refine ⟨d4ShellIndex ⟨v.1, v.2.1⟩ - 1, Finset.mem_map.mpr ?_⟩
    have hmem : v.1 ∈ d4Shell (d4ShellIndex ⟨v.1, v.2.1⟩ - 1 + 1) := by
      rw [Nat.sub_add_cancel hpos]; exact mem_d4Shell_index ⟨v.1, v.2.1⟩
    exact ⟨⟨v.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hhs : HasSum g (energyD4 a) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by dsimp [g]; positivity)]
    have htf : Tendsto (fun s : Finset D4Nonzero => ∑ v ∈ s, f v) atTop (nhds (energyD4 a)) :=
      hsum_D4.hasSum
    have hcomp : Tendsto (fun N : ℕ => (Finset.range N).biUnion shellSet) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro s
      choose idx hidx using hcover
      refine ⟨s.sup idx + 1, fun N hN v hv => ?_⟩
      exact Finset.mem_biUnion.mpr ⟨idx v, Finset.mem_range.mpr
        (lt_of_le_of_lt (Finset.le_sup hv) (Nat.lt_of_succ_le hN)), hidx v⟩
    exact (htf.comp hcomp).congr (fun N => (hpart N).symm)
  exact hhs.tsum_eq.symm

/-- Shell grouping for any summable function `f : D4Nonzero → ℝ`. -/
theorem tsum_D4Nonzero_eq_tsum_shells {f : D4Nonzero → ℝ} (hf : Summable f) :
    Summable (fun m : ℕ => ∑ v ∈ (d4Shell (m + 1)).attach,
        f ⟨v.1, by
          have hp := mem_d4Shell_iff.mp v.2
          refine ⟨hp.1, fun h0 => ?_⟩
          have hnorm := hp.2
          rw [h0, norm_zero, zero_pow (by norm_num)] at hnorm
          have : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
          linarith⟩) ∧
    (∑' v : D4Nonzero, f v) =
      ∑' m : ℕ, ∑ v ∈ (d4Shell (m + 1)).attach,
        f ⟨v.1, by
          have hp := mem_d4Shell_iff.mp v.2
          refine ⟨hp.1, fun h0 => ?_⟩
          have hnorm := hp.2
          rw [h0, norm_zero, zero_pow (by norm_num)] at hnorm
          have : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
          linarith⟩ := by
  let embShell : ∀ m : ℕ, {x : E4 // x ∈ d4Shell (m + 1)} ↪ D4Nonzero := fun m =>
    ⟨fun x => ⟨x.1, by
      have hp := mem_d4Shell_iff.mp x.2
      refine ⟨hp.1, fun h0 => ?_⟩
      have hnorm := hp.2
      rw [h0, norm_zero, zero_pow (by norm_num)] at hnorm
      have : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
      linarith⟩,
    fun _ _ h => Subtype.ext (congrArg (fun a : D4Nonzero => a.1) h)⟩
  let shellSet : ℕ → Finset D4Nonzero := fun m => (d4Shell (m + 1)).attach.map (embShell m)
  let g : ℕ → ℝ := fun m => ∑ v ∈ (d4Shell (m + 1)).attach, f (embShell m v)
  have hdisj : Pairwise fun m₁ m₂ => Disjoint (shellSet m₁) (shellSet m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.mp hv1 with ⟨x₁, _, hx1⟩
    rcases Finset.mem_map.mp hv2 with ⟨x₂, _, hx2⟩
    have hval : x₁.1 = x₂.1 :=
      (congrArg (fun a : D4Nonzero => a.1) hx1).trans
        (congrArg (fun a : D4Nonzero => a.1) hx2).symm
    have h1 := (mem_d4Shell_iff.mp x₁.2).2
    have h2 := (mem_d4Shell_iff.mp x₂.2).2
    rw [hval] at h1
    have hcast : ((m₁ + 1 : ℕ) : ℝ) = ((m₂ + 1 : ℕ) : ℝ) := by linarith
    have : m₁ + 1 = m₂ + 1 := by exact_mod_cast hcast
    exact hne (by omega)
  have hcover : ∀ v : D4Nonzero, ∃ m : ℕ, v ∈ shellSet m := by
    intro v
    have hpos : 1 ≤ d4ShellIndex ⟨v.1, v.2.1⟩ := by
      by_contra h0
      have hz : d4ShellIndex ⟨v.1, v.2.1⟩ = 0 := by omega
      have hnorm := d4ShellIndex_spec ⟨v.1, v.2.1⟩
      rw [hz] at hnorm
      simp only [Nat.cast_zero, mul_zero] at hnorm
      exact v.2.2 (norm_eq_zero.mp (by nlinarith [norm_nonneg (v : E4)]))
    refine ⟨d4ShellIndex ⟨v.1, v.2.1⟩ - 1, Finset.mem_map.mpr ?_⟩
    have hmem : v.1 ∈ d4Shell (d4ShellIndex ⟨v.1, v.2.1⟩ - 1 + 1) := by
      rw [Nat.sub_add_cancel hpos]; exact mem_d4Shell_index ⟨v.1, v.2.1⟩
    exact ⟨⟨v.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  -- Prove `Summable g` via absolute summability `hf.norm`
  have hg_abs : Summable fun m : ℕ => ‖g m‖ := by
    refine summable_of_sum_le (fun _ => norm_nonneg _) (c := ∑' v : D4Nonzero, ‖f v‖) fun s => ?_
    calc ∑ m ∈ s, ‖g m‖
        ≤ ∑ m ∈ s, ∑ v ∈ shellSet m, ‖f v‖ := by
          refine Finset.sum_le_sum fun m _ => ?_
          dsimp [g, shellSet]
          rw [Finset.sum_map]
          exact norm_sum_le (s := (d4Shell (m + 1)).attach) (f := fun v => f (embShell m v))
      _ = ∑ v ∈ s.biUnion shellSet, ‖f v‖ :=
          (Finset.sum_biUnion (fun m₁ _ m₂ _ hne => hdisj hne)).symm
      _ ≤ ∑' v : D4Nonzero, ‖f v‖ := hf.norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have hg_sum : Summable g := Summable.of_norm hg_abs
  -- Partial sums of `g` match `f` on `(range N).biUnion shellSet`, hence converge to `∑' v, f v`
  have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, g m =
      ∑ v ∈ (Finset.range N).biUnion shellSet, f v := by
    intro N
    rw [Finset.sum_biUnion (fun m₁ _ m₂ _ hne => hdisj hne)]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [g, shellSet]
    rw [Finset.sum_map]
  have hcomp : Tendsto (fun N : ℕ => (Finset.range N).biUnion shellSet) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    choose idx hidx using hcover
    refine ⟨s.sup idx + 1, fun N hN v hv => ?_⟩
    exact Finset.mem_biUnion.mpr ⟨idx v, Finset.mem_range.mpr
      (lt_of_le_of_lt (Finset.le_sup hv) (Nat.lt_of_succ_le hN)), hidx v⟩
  have ht1 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, g m) atTop (nhds (∑' m : ℕ, g m)) :=
    hg_sum.hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, g m) atTop (nhds (∑' v : D4Nonzero, f v)) :=
    (hf.hasSum.comp hcomp).congr (fun N => (hpart N).symm)
  exact ⟨hg_sum, (tendsto_nhds_unique ht1 ht2).symm⟩

private def d4Shell1Int : Finset (Fin 4 → ℤ) :=
  (d4IntBox 1).filter fun z => ∑ i : Fin 4, z i ^ 2 = 2

private theorem d4Shell_one_eq_image : d4Shell 1 = d4Shell1Int.image intVec := by
  rfl

private theorem sum_d4Shell1Int_mul (i j : Fin 4) :
    ∑ z ∈ d4Shell1Int, z i * z j = if i = j then 12 else 0 := by
  revert i j
  decide

private theorem sum_d4Shell1Int_mul4 (i j k l : Fin 4) :
    ∑ z ∈ d4Shell1Int, z i * z j * z k * z l =
      (if i = j ∧ k = l then 4 else 0) +
      (if i = k ∧ j = l then 4 else 0) +
      (if i = l ∧ j = k then 4 else 0) := by
  revert i j k l
  decide

/-- Root-shell second and fourth moment identities used in Appendix P.3 and Section 6.1. -/
theorem sum_d4Shell1_outerSq :
    ∑ r ∈ d4Shell 1, outerSq r = (12 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  rw [d4Shell_one_eq_image, Matrix.sum_apply, Finset.sum_image (fun _ _ _ _ h => intVec_injective h)]
  have hcast : ∑ z ∈ d4Shell1Int, (z i : ℝ) * (z j : ℝ) =
      ((∑ z ∈ d4Shell1Int, z i * z j : ℤ) : ℝ) := by push_cast; rfl
  simp only [outerSq, Matrix.of_apply, intVec, WithLp.ofLp_toLp, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [hcast, sum_d4Shell1Int_mul i j]
  split_ifs <;> norm_num

theorem sum_d4Shell1_inner_sq_outerSq (w : E4) :
    ∑ r ∈ d4Shell 1, (⟪r, w⟫_ℝ ^ 2) • outerSq r =
      (4 * ‖w‖ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + (8 : ℝ) • outerSq w := by
  ext i j
  rw [d4Shell_one_eq_image, Matrix.sum_apply, Finset.sum_image (fun _ _ _ _ h => intVec_injective h)]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, outerSq, Matrix.of_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, intVec,
    WithLp.ofLp_toLp]
  have hstep : ∑ z ∈ d4Shell1Int, (∑ k : Fin 4, w k * (z k : ℝ)) ^ 2 * ((z i : ℝ) * (z j : ℝ)) =
      ∑ k : Fin 4, ∑ l : Fin 4,
        (((∑ z ∈ d4Shell1Int, z i * z j * z k * z l : ℤ) : ℝ)) * (w k * w l) := by
    have h1 : ∀ z : Fin 4 → ℤ,
        (∑ k : Fin 4, w k * (z k : ℝ)) ^ 2 * ((z i : ℝ) * (z j : ℝ)) =
          ∑ k : Fin 4, ∑ l : Fin 4, ((z i : ℝ) * (z j : ℝ) * (z k : ℝ) * (z l : ℝ)) * (w k * w l) := by
      intro z
      rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    push_cast
    rfl
  rw [hstep]
  simp_rw [sum_d4Shell1Int_mul4]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> ring

/-- `D₄` is invariant under signed coordinate permutations. -/
theorem signedPerm_mem_D4 (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (v : E4) (hv : v ∈ D4) :
    WithLp.toLp 2 (fun i => s i * v (σ i)) ∈ D4 := by
  rcases hv with ⟨z, hz, ⟨k, hk⟩⟩
  let t : Fin 4 → ℤ := fun i => if s i = 1 then 1 else -1
  have ht_real : ∀ i, (t i : ℝ) = s i := fun i => by
    rcases hs i with h | h
    · simp [t, h]
    · simp [t, h]; norm_num
  have ht_odd : ∀ i, Even (t i - 1) := fun i => by
    dsimp [t]; split_ifs
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
  refine ⟨fun i => t i * z (σ i), fun i => by simp [hz, ht_real], ?_⟩
  have hdiff : Even (∑ i : Fin 4, (t i * z (σ i) - z (σ i))) := by
    refine Finset.even_sum _ fun i _ => ?_
    have : t i * z (σ i) - z (σ i) = (t i - 1) * z (σ i) := by ring
    rw [this]
    exact (ht_odd i).mul_right _
  rw [Finset.sum_sub_distrib] at hdiff
  have hperm : ∑ i : Fin 4, z (σ i) = ∑ i : Fin 4, z i :=
    Equiv.sum_comp σ z
  have : ∑ i : Fin 4, t i * z (σ i) =
      (∑ i : Fin 4, t i * z (σ i) - ∑ i : Fin 4, z (σ i)) + ∑ i : Fin 4, z i := by
    rw [hperm]; ring
  rw [this]
  exact hdiff.add ⟨k, hk⟩

private def signedPermMap (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ) : E4 → E4 :=
  fun v => WithLp.toLp 2 (fun i => s i * v (σ i))

private theorem signedPermMap_mem_d4Shell (m : ℕ) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) {v : E4} (hv : v ∈ d4Shell m) :
    signedPermMap σ s v ∈ d4Shell m := by
  rw [mem_d4Shell_iff] at hv ⊢
  refine ⟨signedPerm_mem_D4 σ s hs v hv.1, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hsq : ∀ i, ‖signedPermMap σ s v i‖ ^ 2 = ‖v (σ i)‖ ^ 2 := fun i => by
    simp only [signedPermMap, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, mul_pow]
    rcases hs i with h | h <;> simp [h]
  simp_rw [hsq]
  rw [Equiv.sum_comp σ (fun i => ‖v i‖ ^ 2), ← EuclideanSpace.norm_sq_eq]
  exact hv.2

private theorem sum_d4Shell_signedPerm (m : ℕ) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (f : E4 → ℝ) :
    ∑ v ∈ d4Shell m, f (signedPermMap σ s v) = ∑ v ∈ d4Shell m, f v := by
  let s' : Fin 4 → ℝ := fun i => s (σ.symm i)
  have hs' : ∀ i, s' i = 1 ∨ s' i = -1 := fun i => hs (σ.symm i)
  refine Finset.sum_bij (fun v _ => signedPermMap σ s v)
    (fun v hv => signedPermMap_mem_d4Shell m σ s hs hv)
    (fun u _ v _ huv => ?_)
    (fun v hv => ⟨signedPermMap σ.symm s' v, signedPermMap_mem_d4Shell m σ.symm s' hs' hv, ?_⟩)
    (fun _ _ => rfl)
  · ext i
    have h := congrFun (congrArg WithLp.ofLp huv) (σ.symm i)
    simp only [signedPermMap, WithLp.ofLp_toLp, Equiv.apply_symm_apply] at h
    rcases hs (σ.symm i) with h1 | h1 <;> rw [h1] at h <;> linarith
  · ext i
    simp only [signedPermMap, WithLp.ofLp_toLp, s', Equiv.symm_apply_apply]
    rcases hs i with h1 | h1 <;> simp [h1]

private theorem sum_d4Shell_H4 (m : ℕ) (f : E4 → ℝ) :
    ∑ v ∈ d4Shell m, f (H4Mat.toEuclideanLin v) = ∑ v ∈ d4Shell m, f v := by
  have hmem : ∀ {v : E4}, v ∈ d4Shell m → H4Mat.toEuclideanLin v ∈ d4Shell m := by
    intro v hv
    rw [← Finset.mem_coe, coe_d4Shell_eq] at hv ⊢
    refine ⟨(H4Mat_preserves_D4 v).mpr hv.1, ?_⟩
    have hnorm : ‖H4Mat.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Matrix.toEuclideanLin, H4Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [hnorm, hv.2]
  have hinv : ∀ v : E4, H4Mat.toEuclideanLin (H4Mat.toEuclideanLin v) = v := fun v => by
    ext i
    fin_cases i <;>
      simp [toEuclideanLin_apply_coord, H4Mat, Fin.sum_univ_four] <;>
      ring
  refine Finset.sum_bij (fun v _ => H4Mat.toEuclideanLin v)
    (fun _ hv => hmem hv)
    (fun u _ v _ huv => by rw [← hinv u, ← hinv v, huv])
    (fun v hv => ⟨H4Mat.toEuclideanLin v, hmem hv, hinv v⟩)
    (fun _ _ => rfl)

private theorem sum_d4Shell_mul_ne (m : ℕ) {i j : Fin 4} (hij : i ≠ j) :
    ∑ v ∈ d4Shell m, v i * v j = 0 := by
  let s : Fin 4 → ℝ := fun k => if k = i then -1 else 1
  have hs : ∀ k, s k = 1 ∨ s k = -1 := fun k => by dsimp [s]; split_ifs <;> simp
  have h := sum_d4Shell_signedPerm m (Equiv.refl _) s hs (fun v => v i * v j)
  have hneg : ∑ v ∈ d4Shell m, signedPermMap (Equiv.refl _) s v i *
      signedPermMap (Equiv.refl _) s v j = -(∑ v ∈ d4Shell m, v i * v j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [signedPermMap, s, hij.symm]
  linarith

private theorem sum_d4Shell_sq_eq (m : ℕ) (i : Fin 4) :
    ∑ v ∈ d4Shell m, v i ^ 2 = ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4 := by
  have hsame : ∀ j : Fin 4, ∑ v ∈ d4Shell m, v j ^ 2 = ∑ v ∈ d4Shell m, v i ^ 2 := by
    intro j
    have h := sum_d4Shell_signedPerm m (Equiv.swap i j) (fun _ => 1) (fun _ => Or.inl rfl)
      (fun v => v i ^ 2)
    simpa [signedPermMap, Equiv.swap_apply_left] using h
  have htot : ∑ j : Fin 4, ∑ v ∈ d4Shell m, v j ^ 2 = ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) := by
    rw [Finset.sum_comm]
    have hcongr : ∀ v ∈ d4Shell m, ∑ j : Fin 4, v j ^ 2 = 2 * (m : ℝ) := by
      intro v hv
      have hp := mem_d4Shell_iff.mp hv
      rw [EuclideanSpace.norm_sq_eq] at hp
      simpa [Real.norm_eq_abs, sq_abs] using hp.2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have h4 : ∑ j : Fin 4, ∑ v ∈ d4Shell m, v j ^ 2 = 4 * ∑ v ∈ d4Shell m, v i ^ 2 := by
    simp_rw [hsame]; simp
  linarith

/-- Shell-level degree-4 isotropy (`M₄ = 3 M₂₂`): for every shell `d4Shell m` and symmetric
trace-free `4 × 4` matrix `K`, the quadratic and quartic shell sums match the sphere averages. -/
theorem d4Shell_isotropy_quad (m : ℕ) (K : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ v ∈ d4Shell m, ‖K.toEuclideanLin v‖ ^ 2 =
      (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4) * frobNorm K ^ 2 := by
  have hfrob : frobNorm K ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, K i j ^ 2 := by
    unfold frobNorm
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hfrob]
  have hexp : ∀ v : E4, ‖K.toEuclideanLin v‖ ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, K i j * K i l * (v j * v l) := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [toEuclideanLin_apply_coord, Real.norm_eq_abs, sq_abs]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  trans ∑ i : Fin 4, ∑ j : Fin 4,
      (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4) * K i j ^ 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    have hdiag : ∀ l : Fin 4,
        ∑ v ∈ d4Shell m, K i j * K i l * (v j * v l) =
          if j = l then (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) / 4) * K i j ^ 2 else 0 := by
      intro l
      rw [← Finset.mul_sum]
      by_cases hjl : j = l
      · subst hjl
        simp only [ite_true]
        have hsq : ∑ v ∈ d4Shell m, v j * v j = ∑ v ∈ d4Shell m, v j ^ 2 := by
          simp_rw [sq]
        rw [hsq, sum_d4Shell_sq_eq]; ring
      · simp [hjl, sum_d4Shell_mul_ne m hjl]
    simp_rw [hdiag]
    simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]

private theorem sum_d4Shell_quad_odd (m : ℕ) (i j k l : Fin 4)
    (hodd : ∃ a : Fin 4,
      ((if i = a then 1 else 0) + (if j = a then 1 else 0) +
       (if k = a then 1 else 0) + (if l = a then 1 else 0)) % 2 = 1) :
    ∑ v ∈ d4Shell m, v i * v j * v k * v l = 0 := by
  rcases hodd with ⟨a, ha⟩
  let s : Fin 4 → ℝ := fun r => if r = a then -1 else 1
  have hs : ∀ r, s r = 1 ∨ s r = -1 := fun r => by dsimp [s]; split_ifs <;> simp
  have h := sum_d4Shell_signedPerm m (Equiv.refl _) s hs (fun v => v i * v j * v k * v l)
  have hprod : s i * s j * s k * s l = -1 := by
    dsimp [s] at *
    by_cases hi : i = a <;> by_cases hj : j = a <;> by_cases hk : k = a <;> by_cases hl : l = a <;>
      simp [hi, hj, hk, hl] at ha ⊢
  have hneg : ∑ v ∈ d4Shell m, signedPermMap (Equiv.refl _) s v i *
      signedPermMap (Equiv.refl _) s v j * signedPermMap (Equiv.refl _) s v k *
      signedPermMap (Equiv.refl _) s v l = -(∑ v ∈ d4Shell m, v i * v j * v k * v l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [signedPermMap, WithLp.ofLp_toLp, Equiv.refl_apply]
    calc s i * v i * (s j * v j) * (s k * v k) * (s l * v l)
        = (s i * s j * s k * s l) * (v i * v j * v k * v l) := by ring
      _ = -(v i * v j * v k * v l) := by rw [hprod]; ring
  linarith

private theorem sum_d4Shell_quartic_moments (m : ℕ) :
    (∀ i : Fin 4, ∑ v ∈ d4Shell m, v i ^ 4 = ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 / 8) ∧
    (∀ i j : Fin 4, i ≠ j →
      ∑ v ∈ d4Shell m, v i ^ 2 * v j ^ 2 = ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 / 24) := by
  let M4 : ℝ := ∑ v ∈ d4Shell m, v 0 ^ 4
  let M22 : ℝ := ∑ v ∈ d4Shell m, v 0 ^ 2 * v 1 ^ 2
  have hM4 : ∀ i : Fin 4, ∑ v ∈ d4Shell m, v i ^ 4 = M4 := by
    intro i
    have h := sum_d4Shell_signedPerm m (Equiv.swap 0 i) (fun _ => 1) (fun _ => Or.inl rfl)
      (fun v => v 0 ^ 4)
    simpa [signedPermMap, Equiv.swap_apply_left, M4] using h
  have hM22 : ∀ i j : Fin 4, i ≠ j → ∑ v ∈ d4Shell m, v i ^ 2 * v j ^ 2 = M22 := by
    intro i j hij
    -- Find a permutation sending 0 ↦ i and 1 ↦ j
    have hex : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
      fin_cases i <;> fin_cases j <;> try contradiction
      · exact ⟨Equiv.refl _, rfl, rfl⟩
      · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
      · exact ⟨Equiv.swap 1 3, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
      · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), by decide, by decide⟩
      · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 3), by decide, by decide⟩
      · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by decide, by decide⟩
      · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
      · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), by decide, by decide⟩
      · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 3), by decide, by decide⟩
      · exact ⟨Equiv.swap 0 3, by decide, by decide⟩
      · exact ⟨(Equiv.swap 0 3).trans (Equiv.swap 1 2), by decide, by decide⟩
    rcases hex with ⟨σ, hσ0, hσ1⟩
    have h := sum_d4Shell_signedPerm m σ (fun _ => 1) (fun _ => Or.inl rfl)
      (fun v => v 0 ^ 2 * v 1 ^ 2)
    simpa [signedPermMap, hσ0, hσ1, M22] using h
  -- Total fourth power of norm: 4 M4 + 12 M22 = |S| (2m)^2
  have htot : 4 * M4 + 12 * M22 = ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 := by
    have hsum : ∑ v ∈ d4Shell m, (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 =
        ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 := by
      have hcongr : ∀ v ∈ d4Shell m, (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 = (2 * (m : ℝ)) ^ 2 := by
        intro v hv
        have hp := mem_d4Shell_iff.mp hv
        rw [EuclideanSpace.norm_sq_eq] at hp
        have h1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 2 * (m : ℝ) := by
          simpa [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] using hp.2
        rw [h1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [← hsum]
    have hexp : ∀ v : E4, (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ^ 2 =
        v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 + v 3 ^ 4 +
        2 * (v 0 ^ 2 * v 1 ^ 2) + 2 * (v 0 ^ 2 * v 2 ^ 2) + 2 * (v 0 ^ 2 * v 3 ^ 2) +
        2 * (v 1 ^ 2 * v 2 ^ 2) + 2 * (v 1 ^ 2 * v 3 ^ 2) + 2 * (v 2 ^ 2 * v 3 ^ 2) := fun v => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hM4 0, hM4 1, hM4 2, hM4 3,
      hM22 0 1 (by decide), hM22 0 2 (by decide), hM22 0 3 (by decide),
      hM22 1 2 (by decide), hM22 1 3 (by decide), hM22 2 3 (by decide)]
    ring
  -- Hadamard relation: 16 M4 = 4 M4 + 36 M22
  have hhad : 16 * M4 = 4 * M4 + 36 * M22 := by
    have hH := sum_d4Shell_H4 m (fun v => v 0 ^ 4)
    have hcoord : ∀ v : E4, (H4Mat.toEuclideanLin v 0) ^ 4 =
        (1 / 16 : ℝ) * (v 0 + v 1 + v 2 + v 3) ^ 4 := fun v => by
      simp [Matrix.toEuclideanLin, H4Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    simp_rw [hcoord, ← Finset.mul_sum] at hH
    have hexp : ∀ v : E4, (v 0 + v 1 + v 2 + v 3) ^ 4 =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, v i * v j * v k * v l := fun v => by
      simp [Fin.sum_univ_four]; ring
    simp_rw [hexp] at hH
    have h4sum : ∑ v ∈ d4Shell m,
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, v i * v j * v k * v l =
        4 * M4 + 36 * M22 := by
      rw [Finset.sum_comm]
      have hterm : ∀ i j k l : Fin 4,
          ∑ v ∈ d4Shell m, v i * v j * v k * v l =
            if i = j ∧ j = k ∧ k = l then M4
            else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then M22
            else 0 := by
        intro i j k l
        by_cases hall : i = j ∧ j = k ∧ k = l
        · rcases hall with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ite_true]
          have : ∑ v ∈ d4Shell m, v i * v i * v i * v i = ∑ v ∈ d4Shell m, v i ^ 4 :=
            Finset.sum_congr rfl fun v _ => by ring
          rw [this, hM4 i]
        · simp only [hall, ite_false]
          by_cases hpair : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
          · simp only [hpair, ite_true]
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hne : i ≠ k := fun h => hall ⟨rfl, h, rfl⟩
              have : ∑ v ∈ d4Shell m, v i * v i * v k * v k = ∑ v ∈ d4Shell m, v i ^ 2 * v k ^ 2 :=
                Finset.sum_congr rfl fun v _ => by ring
              rw [this, hM22 i k hne]
            · have hne : i ≠ j := fun h => hall ⟨h, h.symm, h⟩
              have : ∑ v ∈ d4Shell m, v i * v j * v i * v j = ∑ v ∈ d4Shell m, v i ^ 2 * v j ^ 2 :=
                Finset.sum_congr rfl fun v _ => by ring
              rw [this, hM22 i j hne]
            · have hne : i ≠ j := fun h => hall ⟨h, rfl, h.symm⟩
              have : ∑ v ∈ d4Shell m, v i * v j * v j * v i = ∑ v ∈ d4Shell m, v i ^ 2 * v j ^ 2 :=
                Finset.sum_congr rfl fun v _ => by ring
              rw [this, hM22 i j hne]
          · simp only [hpair, ite_false]
            apply sum_d4Shell_quad_odd m i j k l
            fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
              simp at hpair <;> decide
      -- Swap all four sums inward
      calc ∑ i : Fin 4, ∑ v ∈ d4Shell m, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, v i * v j * v k * v l
          = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
              ∑ v ∈ d4Shell m, v i * v j * v k * v l := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
              (if i = j ∧ j = k ∧ k = l then M4
               else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then M22
               else 0) := by
            simp_rw [hterm]
        _ = 4 * M4 + 36 * M22 := by
            simp [Fin.sum_univ_four]; ring
    rw [h4sum] at hH
    linarith
  have hM22_val : M22 = ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 / 24 := by linarith
  have hM4_val : M4 = ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 / 8 := by linarith
  exact ⟨fun i => (hM4 i).trans hM4_val, fun i j hij => (hM22 i j hij).trans hM22_val⟩

theorem d4Shell_isotropy_quartic (m : ℕ) (K : Matrix (Fin 4) (Fin 4) ℝ)
    (hKsym : K.IsSymm) (hKtr : K.trace = 0) :
    ∑ v ∈ d4Shell m, (⟪v, K.toEuclideanLin v⟫_ℝ) ^ 2 =
      (((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 / 12) * frobNorm K ^ 2 := by
  have hm := sum_d4Shell_quartic_moments m
  set M4 : ℝ := ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 / 8
  set M22 : ℝ := ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 / 24
  have hterm : ∀ i j k l : Fin 4,
      ∑ v ∈ d4Shell m, v i * v j * v k * v l =
        if i = j ∧ j = k ∧ k = l then M4
        else if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then M22
        else 0 := by
    intro i j k l
    by_cases hall : i = j ∧ j = k ∧ k = l
    · rcases hall with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ite_true]
      have : ∑ v ∈ d4Shell m, v i * v i * v i * v i = ∑ v ∈ d4Shell m, v i ^ 4 :=
        Finset.sum_congr rfl fun v _ => by ring
      rw [this, hm.1 i]
    · simp only [hall, ite_false]
      by_cases hpair : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
      · simp only [hpair, ite_true]
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hne : i ≠ k := fun h => hall ⟨rfl, h, rfl⟩
          have : ∑ v ∈ d4Shell m, v i * v i * v k * v k = ∑ v ∈ d4Shell m, v i ^ 2 * v k ^ 2 :=
            Finset.sum_congr rfl fun v _ => by ring
          rw [this, hm.2 i k hne]
        · have hne : i ≠ j := fun h => hall ⟨h, h.symm, h⟩
          have : ∑ v ∈ d4Shell m, v i * v j * v i * v j = ∑ v ∈ d4Shell m, v i ^ 2 * v j ^ 2 :=
            Finset.sum_congr rfl fun v _ => by ring
          rw [this, hm.2 i j hne]
        · have hne : i ≠ j := fun h => hall ⟨h, rfl, h.symm⟩
          have : ∑ v ∈ d4Shell m, v i * v j * v j * v i = ∑ v ∈ d4Shell m, v i ^ 2 * v j ^ 2 :=
            Finset.sum_congr rfl fun v _ => by ring
          rw [this, hm.2 i j hne]
      · simp only [hpair, ite_false]
        apply sum_d4Shell_quad_odd m i j k l
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          simp at hpair <;> decide
  have hexp : ∀ v : E4, (⟪v, K.toEuclideanLin v⟫_ℝ) ^ 2 =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (K i j * K k l) * (v i * v j * v k * v l) := by
    intro v
    have hinner : ⟪v, K.toEuclideanLin v⟫_ℝ = ∑ i : Fin 4, ∑ j : Fin 4, K i j * (v i * v j) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        toEuclideanLin_apply_coord]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hinner, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hexp]
  have hswap : ∑ v ∈ d4Shell m, ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (K i j * K k l) * (v i * v j * v k * v l) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (K i j * K k l) * ∑ v ∈ d4Shell m, v i * v j * v k * v l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  simp_rw [hterm]
  have hfrob : frobNorm K ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, K i j ^ 2 := by
    unfold frobNorm
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hfrob]
  have htr : K 0 0 + K 1 1 + K 2 2 + K 3 3 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using hKtr
  have hsym : ∀ i j : Fin 4, K j i = K i j := fun i j => by
    have := congrFun (congrFun hKsym i) j
    simpa [Matrix.transpose_apply] using this
  have h01 := hsym 0 1; have h02 := hsym 0 2; have h03 := hsym 0 3
  have h12 := hsym 1 2; have h13 := hsym 1 3; have h23 := hsym 2 3
  have hM4_eq : M4 = 3 * M22 := by dsimp [M4, M22]; ring
  have h12_eq : ((d4Shell m).card : ℝ) * (2 * (m : ℝ)) ^ 2 / 12 = 2 * M22 := by dsimp [M22]; ring
  rw [hM4_eq, h12_eq]
  simp only [Fin.sum_univ_four, Fin.isValue]
  simp only [Fin.reduceEq, and_self, and_false, false_and, or_false, false_or, or_self,
    ite_true, ite_false, mul_zero, add_zero, zero_add]
  rw [h01, h02, h03, h12, h13, h23]
  linear_combination M22 * (K 0 0 + K 1 1 + K 2 2 + K 3 3) * htr

/-- Root reflection decomposition for Section 4: every nonzero `v ∈ D₄` admits a root `r ∈ R`
and nonzero integer `h` with `v · r = 2 h`, `w = v - h r ∈ D₄`, `w ⊥ r`, and `w - h r` a signed
coordinate permutation of `v`. -/
theorem d4_root_reflection_step (v : E4) (hv : v ∈ D4) (hv0 : v ≠ 0) :
    ∃ r ∈ d4Shell 1, ∃ h : ℤ, h ≠ 0 ∧
      ⟪v, r⟫_ℝ = 2 * (h : ℝ) ∧
      v - (h : ℝ) • r ∈ D4 ∧
      ⟪v - (h : ℝ) • r, r⟫_ℝ = 0 ∧
      ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ),
        (∀ i, s i = 1 ∨ s i = -1) ∧
        ∀ i, (v - (2 * h : ℝ) • r) i = s i * v (σ i) := by
  rcases hv with ⟨z, hz, hev⟩
  -- Find two distinct indices `i ≠ j` with `z i ≠ 0` and `Even (z i + z j)`.
  have hex_pair : ∃ i j : Fin 4, i ≠ j ∧ z i ≠ 0 ∧ Even (z i + z j) := by
    by_cases hodd : ∃ i : Fin 4, Odd (z i)
    · rcases hodd with ⟨i, hi⟩
      have hzi : z i ≠ 0 := by
        rintro h0; rw [h0] at hi; rcases hi with ⟨k, hk⟩; omega
      have hexj : ∃ j : Fin 4, j ≠ i ∧ Odd (z j) := by
        by_contra hall
        push Not at hall
        have hev_other : Even (∑ j ∈ Finset.univ.erase i, z j) :=
          Finset.even_sum _ fun j hj => hall j (Finset.ne_of_mem_erase hj)
        have hsum_eq : ∑ j : Fin 4, z j = z i + ∑ j ∈ Finset.univ.erase i, z j :=
          (Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)).symm
        rw [hsum_eq] at hev
        rcases hev with ⟨a, ha⟩
        rcases hev_other with ⟨b, hb⟩
        rcases hi with ⟨c, hc⟩
        omega
      rcases hexj with ⟨j, hji, hj⟩
      exact ⟨i, j, hji.symm, hzi, hi.add_odd hj⟩
    · push Not at hodd
      have hex_nz : ∃ i : Fin 4, z i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv0
        ext i; simp [hz i, hall i]
      rcases hex_nz with ⟨i, hzi⟩
      have hex_ne : ∃ j : Fin 4, i ≠ j := by
        fin_cases i
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
      rcases hex_ne with ⟨j, hij⟩
      exact ⟨i, j, hij, hzi, (hodd i).add (hodd j)⟩
  rcases hex_pair with ⟨i, j, hij, hzi, hpair_ev⟩
  let si : ℤ := if 0 ≤ z i then 1 else -1
  let sj : ℤ := if 0 ≤ z j then 1 else -1
  have hsi_sq : si * si = 1 := by dsimp [si]; split_ifs <;> norm_num
  have hsj_sq : sj * sj = 1 := by dsimp [sj]; split_ifs <;> norm_num
  have hsi_pos : 0 < si * z i := by dsimp [si]; split_ifs <;> omega
  have hsj_nn : 0 ≤ sj * z j := by dsimp [sj]; split_ifs <;> omega
  -- `si * z i + sj * z j` is even and positive
  have hsum_ev : Even (si * z i + sj * z j) := by
    have hd1 : Even (si * z i - z i) := by
      dsimp [si]; split_ifs
      · exact ⟨0, by ring⟩
      · exact ⟨-z i, by ring⟩
    have hd2 : Even (sj * z j - z j) := by
      dsimp [sj]; split_ifs
      · exact ⟨0, by ring⟩
      · exact ⟨-z j, by ring⟩
    have : si * z i + sj * z j = (si * z i - z i) + (sj * z j - z j) + (z i + z j) := by ring
    rw [this]
    exact (hd1.add hd2).add hpair_ev
  rcases hsum_ev with ⟨h, hh⟩
  have hh_pos : 0 < h := by omega
  have hh_ne : h ≠ 0 := by omega
  let rz : Fin 4 → ℤ := fun k => if k = i then si else if k = j then sj else 0
  let r : E4 := intVec rz
  have hr_mem : r ∈ d4Shell 1 := by
    rw [← Finset.mem_coe, coe_d4Shell_eq]
    refine ⟨⟨rz, fun _ => rfl, ?_⟩, ?_⟩
    · have hsum_rz : ∑ k : Fin 4, rz k = si + sj := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, rz k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk1 : k ≠ j := Finset.ne_of_mem_erase hk
            have hk2 : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [rz, hk1, hk2]
        simp [rz, hij.symm, hrest]
      rw [hsum_rz]
      dsimp [si, sj]; split_ifs
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    · rw [EuclideanSpace.norm_sq_eq]
      have hsq_rz : ∑ k : Fin 4, (rz k : ℝ) ^ 2 = 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (rz k : ℝ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have hk1 : k ≠ j := Finset.ne_of_mem_erase hk
            have hk2 : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [rz, hk1, hk2]
        have hsi_r : (si : ℝ) ^ 2 = 1 := by exact_mod_cast (show si ^ 2 = 1 by rw [sq, hsi_sq])
        have hsj_r : (sj : ℝ) ^ 2 = 1 := by exact_mod_cast (show sj ^ 2 = 1 by rw [sq, hsj_sq])
        rw [hrest]
        simp [rz, hij.symm, hsi_r, hsj_r]
        norm_num
      simpa [r, intVec, Real.norm_eq_abs, sq_abs] using hsq_rz
  have hinner : ⟪v, r⟫_ℝ = 2 * (h : ℝ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, r, intVec, hz]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (rz k : ℝ) * (z k : ℝ) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hk1 : k ≠ j := Finset.ne_of_mem_erase hk
        have hk2 : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [rz, hk1, hk2]
    simp only [rz, ite_true, hij.symm, ite_false, hrest, add_zero]
    have hh_r : (si : ℝ) * (z i : ℝ) + (sj : ℝ) * (z j : ℝ) = (h : ℝ) + (h : ℝ) := by
      exact_mod_cast hh
    linarith
  have hw_mem : v - (h : ℝ) • r ∈ D4 := by
    have hr_d4 : r ∈ D4 := (mem_d4Shell_iff.mp hr_mem).1
    rcases hr_d4 with ⟨rz', hrz', hrev⟩
    refine ⟨fun k => z k - h * rz' k, fun k => by simp [hz k, hrz' k], ?_⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact hev.sub (hrev.mul_left h)
  have horth : ⟪v - (h : ℝ) • r, r⟫_ℝ = 0 := by
    have hr_norm : ‖r‖ ^ 2 = 2 := by
      have := (mem_d4Shell_iff.mp hr_mem).2
      simpa using this
    rw [inner_sub_left, inner_smul_left, hinner, real_inner_self_eq_norm_sq, hr_norm]
    simp; ring
  refine ⟨r, hr_mem, h, hh_ne, hinner, hw_mem, horth, Equiv.swap i j,
    fun k => if k = i ∨ k = j then -((si * sj : ℤ) : ℝ) else 1, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    · dsimp [si, sj]; split_ifs <;> norm_num
    · exact Or.inl rfl
  · intro k
    have hh_r : (si : ℝ) * (z i : ℝ) + (sj : ℝ) * (z j : ℝ) = 2 * (h : ℝ) := by
      have : si * z i + sj * z j = 2 * h := by omega
      exact_mod_cast this
    have hsi_r : (si : ℝ) * (si : ℝ) = 1 := by exact_mod_cast hsi_sq
    have hsj_r : (sj : ℝ) * (sj : ℝ) = 1 := by exact_mod_cast hsj_sq
    by_cases hki : k = i
    · subst hki
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, r, intVec,
        rz, ite_true, true_or, Equiv.swap_apply_left, hz]
      push_cast
      linear_combination (z k : ℝ) * hsi_r.symm - (si : ℝ) * hh_r.symm
    · by_cases hkj : k = j
      · subst hkj
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, r, intVec,
          rz, hki, ite_false, ite_true, or_true, Equiv.swap_apply_right, hz]
        push_cast
        linear_combination (z k : ℝ) * hsj_r.symm - (sj : ℝ) * hh_r.symm
      · simp [r, intVec, rz, hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Volume of the reference fundamental parallelepiped of `D₄` equals `2`. -/
theorem volume_d4FundDomain : volume d4FundDomain = 2 := by
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 1, 0, 0;
       1, -1, 1, 0;
       0, 0, 1, 1;
       0, 0, 0, 1]
  have hBdet : B.det = -2 := by
    rw [Matrix.det_succ_row_zero]
    simp [B, Fin.sum_univ_four, Matrix.submatrix, Matrix.det_fin_three, Fin.succAbove]
    norm_num
  let cube : Set E4 := {t : E4 | ∀ i : Fin 4, 0 ≤ t i ∧ t i < 1}
  have himg : d4FundDomain = B.toEuclideanLin '' cube := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨WithLp.toLp 2 t, fun i => by simpa using ht i, ?_⟩
      ext i
      rw [toEuclideanLin_apply_coord]
      fin_cases i <;>
        simp [B, d4BasisVec, Fin.sum_univ_four]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun i => t i, fun i => ht i, ?_⟩
      ext i
      rw [toEuclideanLin_apply_coord]
      fin_cases i <;>
        simp [B, d4BasisVec, Fin.sum_univ_four]
  have hcube_vol : volume cube = 1 := by
    have heq : cube = (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹'
        Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
      ext t
      simp [cube, Set.mem_pi, Set.mem_Ico]
    have hmp := PiLp.volume_preserving_ofLp (Fin 4)
    have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hvol_pi : volume (Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) = 1 := by
      rw [Real.volume_pi_Ico]
      simp
    rw [heq, hmp.measure_preimage hmeas.nullMeasurableSet, hvol_pi]
  have hlin_det : LinearMap.det B.toEuclideanLin = -2 := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
    have hconj : B.toEuclideanLin = e.toLinearMap.comp (B.mulVecLin.comp e.symm.toLinearMap) := by
      ext v i
      simp [e, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
    rw [hconj, LinearMap.det_conj, Matrix.det_mulVecLin, hBdet]
  rw [himg, Measure.addHaar_image_linearMap volume B.toEuclideanLin cube, hlin_det, hcube_vol]
  norm_num

end D4GaussianOptimality
