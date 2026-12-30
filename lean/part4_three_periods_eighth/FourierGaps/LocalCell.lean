-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Proofs.AppendixQ_Kernel
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic

/-!
# A fitted frame from edge errors on one cross-polytope
Version 1.00. The near-unit diagonals ensure independence. No orientation
assumption on the deformed cell is needed.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Real
open scoped InnerProductSpace Matrix

private theorem frobNorm_sq_eq_trace (M : Matrix (Fin 4) (Fin 4) ℝ) :
    frobNorm M ^ 2 = (Mᵀ * M).trace := by
  rw [frobNorm_sq_q3]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private theorem frobNorm_conj_orth {Q A : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Qᵀ * Q = 1) :
    frobNorm (Q * A * Qᵀ) ^ 2 = frobNorm A ^ 2 := by
  rw [frobNorm_sq_eq_trace, frobNorm_sq_eq_trace]
  have h1 : (Q * A * Qᵀ)ᵀ * (Q * A * Qᵀ) = Q * (Aᵀ * A) * Qᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Q * (Aᵀ * Qᵀ) * (Q * A * Qᵀ)
        = Q * Aᵀ * (Qᵀ * Q) * A * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Aᵀ * 1 * A * Qᵀ := by rw [hQ]
      _ = Q * (Aᵀ * A) * Qᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hQ, Matrix.one_mul]

set_option maxHeartbeats 5000000 in
theorem polar_fit (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hnear : frobNorm (Mᵀ * M - 1) ≤ 0.003) :
    ∃ U H : Matrix (Fin 4) (Fin 4) ℝ,
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ H.IsSymm ∧ M = U * (1 + H) ∧
      frobNorm H ≤ frobNorm (Mᵀ * M - 1) := by
  let G : Matrix (Fin 4) (Fin 4) ℝ := Mᵀ * M
  have hG : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp [G]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := (hG.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℝ)
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hG.eigenvectorUnitary
  let lam : Fin 4 → ℝ := hG.eigenvalues
  have hspec : G = Q * Matrix.diagonal lam * Qᵀ := by
    have h := hG.spectral_theorem
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  have hfrobG : frobNorm (G - 1) ^ 2 = ∑ i : Fin 4, (lam i - 1) ^ 2 := by
    have hG1 : G - 1 = Q * Matrix.diagonal (fun i => lam i - 1) * Qᵀ := by
      rw [hspec]
      have hdiag : Matrix.diagonal (fun i => lam i - 1) = Matrix.diagonal lam - 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt]
    rw [hG1, frobNorm_conj_orth hQtQ, frobNorm_sq_q3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hlam_near : ∀ i : Fin 4, |lam i - 1| ≤ 0.003 := by
    intro i
    have hle : (lam i - 1) ^ 2 ≤ frobNorm (G - 1) ^ 2 := by
      rw [hfrobG]
      exact Finset.single_le_sum (f := fun j => (lam j - 1) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq : |lam i - 1| ^ 2 ≤ 0.003 ^ 2 := by
      rw [sq_abs]
      exact le_trans hle (pow_le_pow_left₀ (frobNorm_nonneg_q3 _) hnear 2)
    nlinarith [abs_nonneg (lam i - 1)]
  have hlam_pos : ∀ i : Fin 4, 0 < lam i := fun i => by
    have := (abs_le.mp (hlam_near i)).1; linarith
  let μ : Fin 4 → ℝ := fun i => Real.sqrt (lam i) - 1
  have hμ_le : ∀ i : Fin 4, |μ i| ≤ |lam i - 1| := by
    intro i
    have hsq : Real.sqrt (lam i) ^ 2 = lam i := Real.sq_sqrt (hlam_pos i).le
    have hfac : (Real.sqrt (lam i) - 1) * (Real.sqrt (lam i) + 1) = lam i - 1 := by nlinarith
    have hge1 : 1 ≤ Real.sqrt (lam i) + 1 := by linarith [Real.sqrt_nonneg (lam i)]
    have habs : |μ i| * (Real.sqrt (lam i) + 1) = |lam i - 1| := by
      dsimp [μ]
      rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (lam i) + 1), ← abs_mul, hfac]
    nlinarith [abs_nonneg (μ i)]
  let P : Matrix (Fin 4) (Fin 4) ℝ := Q * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Qᵀ
  let Pinv : Matrix (Fin 4) (Fin 4) ℝ := Q * Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Qᵀ
  let H : Matrix (Fin 4) (Fin 4) ℝ := P - 1
  let U : Matrix (Fin 4) (Fin 4) ℝ := M * Pinv
  have hH_eq : H = Q * Matrix.diagonal μ * Qᵀ := by
    dsimp [H, P, μ]
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (lam i) - 1) =
        Matrix.diagonal (fun i => Real.sqrt (lam i)) - 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt]
  have hP_symm : P.IsSymm := by
    change Pᵀ = P; dsimp [P]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hPinv_symm : Pinv.IsSymm := by
    change Pinvᵀ = Pinv; dsimp [Pinv]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hH_symm : H.IsSymm := by
    change (P - 1)ᵀ = P - 1; rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm]
  have hPP : P * P = Mᵀ * M := by
    dsimp [P]
    calc (Q * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Qᵀ) *
            (Q * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
        = Q * Matrix.diagonal (fun i => Real.sqrt (lam i)) * (Qᵀ * Q) *
            Matrix.diagonal (fun i => Real.sqrt (lam i)) * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i => Real.sqrt (lam i)) *
            Matrix.diagonal (fun i => Real.sqrt (lam i))) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal lam * Qᵀ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Real.mul_self_sqrt (hlam_pos i).le]
            · simp [hij]
      _ = Mᵀ * M := hspec.symm
  have hPPinv : P * Pinv = 1 := by
    dsimp [P, Pinv]
    calc (Q * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Qᵀ) *
            (Q * Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Qᵀ)
        = Q * Matrix.diagonal (fun i => Real.sqrt (lam i)) * (Qᵀ * Q) *
            Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i => Real.sqrt (lam i)) *
            Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹)) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Q * 1 * Qᵀ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              have hne : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
              simp [mul_inv_cancel₀ hne]
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hQQt]
  have hPinvP : Pinv * P = 1 := by
    dsimp [P, Pinv]
    calc (Q * Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * Qᵀ) *
            (Q * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Qᵀ)
        = Q * Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) * (Qᵀ * Q) *
            Matrix.diagonal (fun i => Real.sqrt (lam i)) * Qᵀ := by simp [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i => (Real.sqrt (lam i))⁻¹) *
            Matrix.diagonal (fun i => Real.sqrt (lam i))) * Qᵀ := by
            rw [hQtQ, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Q * 1 * Qᵀ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              have hne : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hlam_pos i))
              simp [inv_mul_cancel₀ hne]
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hQQt]
  have hUtU : Uᵀ * U = 1 := by
    dsimp [U]
    rw [Matrix.transpose_mul, hPinv_symm]
    calc Pinv * Mᵀ * (M * Pinv)
        = Pinv * (Mᵀ * M) * Pinv := by simp [Matrix.mul_assoc]
      _ = Pinv * (P * P) * Pinv := by rw [← hPP]
      _ = (Pinv * P) * (P * Pinv) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hPinvP, hPPinv, Matrix.one_mul]
  have hU_unit : IsUnit U.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have h1 := congrArg Matrix.det hUtU
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    norm_num at h1
  have hUUt : U * Uᵀ = 1 := by
    have hinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hUtU
    rw [← hinv]
    exact Matrix.mul_nonsing_inv U hU_unit
  have hM_eq : M = U * (1 + H) := by
    have h1H : 1 + H = P := by dsimp [H]; abel
    rw [h1H]
    dsimp [U]
    rw [Matrix.mul_assoc, hPinvP, Matrix.mul_one]
  have hfrobH_sq : frobNorm H ^ 2 = ∑ i : Fin 4, μ i ^ 2 := by
    rw [hH_eq, frobNorm_conj_orth hQtQ, frobNorm_sq_q3]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hfrobH_le : frobNorm H ≤ frobNorm (G - 1) := by
    have hsq : frobNorm H ^ 2 ≤ frobNorm (G - 1) ^ 2 := by
      rw [hfrobH_sq, hfrobG]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hμ_le i
      rw [← sq_abs (μ i), ← sq_abs (lam i - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [frobNorm_nonneg_q3 H, frobNorm_nonneg_q3 (G - 1)]
  exact ⟨U, H, hUtU, hUUt, hH_symm, hM_eq, hfrobH_le⟩

def diagonalMatrix (v : Fin 4 → Bool → E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c => ((1 / 2 : ℝ) • (v c true - v c false)) r

def cellMiddle (v : Fin 4 → Bool → E4) (i : Fin 4) :=
  (1 / 2 : ℝ) • (v i true + v i false)

set_option maxHeartbeats 7000000 in
theorem local_cell_estimate {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 50000)
    (v : Fin 4 → Bool → E4)
    (hdiag : ∀ i : Fin 4, (9 / 10 : ℝ) ≤ ‖(1 / 2 : ℝ) • (v i true - v i false)‖ ∧
      ‖(1 / 2 : ℝ) • (v i true - v i false)‖ ≤ 11 / 10)
    (hedge : ∀ i j : Fin 4, i ≠ j → ∀ σ τ : Bool,
      Real.sqrt 2 - ε ≤ ‖v i σ - v j τ‖ ∧ ‖v i σ - v j τ‖ ≤ Real.sqrt 2 + ε) :
    (∀ i j, ‖cellMiddle v i - cellMiddle v j‖ ≤ 7 * ε) ∧
    (∀ i, |‖(1 / 2 : ℝ) • (v i true - v i false)‖ ^ 2 - 1| ≤ 6 * ε) ∧
    frobNorm ((diagonalMatrix v)ᵀ * diagonalMatrix v - 1) ≤ 14 * ε := by
  let m : Fin 4 → E4 := fun i => (1 / 2 : ℝ) • (v i true + v i false)
  let h : Fin 4 → E4 := fun i => (1 / 2 : ℝ) • (v i true - v i false)
  have hv_eq : ∀ i : Fin 4, ∀ σ : Bool, v i σ = m i + (if σ then (1 : ℝ) else -1) • h i := by
    intro i σ
    cases σ <;> (ext r; simp [m, h]; ring)
  have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hedge_sq : ∀ i j : Fin 4, i ≠ j → ∀ σ τ : Bool, |‖v i σ - v j τ‖ ^ 2 - 2| ≤ 3 * ε := by
    intro i j hij σ τ
    obtain ⟨hlo, hhi⟩ := hedge i j hij σ τ
    have hlo_nn : 0 ≤ Real.sqrt 2 - ε := by linarith
    have h1 : (Real.sqrt 2 - ε) ^ 2 ≤ ‖v i σ - v j τ‖ ^ 2 := pow_le_pow_left₀ hlo_nn hlo 2
    have h2 : ‖v i σ - v j τ‖ ^ 2 ≤ (Real.sqrt 2 + ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhi 2
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith
  have hE_expand : ∀ i j : Fin 4, ∀ σ τ : Bool,
      let s : ℝ := if σ then 1 else -1
      let t : ℝ := if τ then 1 else -1
      ‖v i σ - v j τ‖ ^ 2 =
        ‖m i - m j‖ ^ 2 + ‖h i‖ ^ 2 + ‖h j‖ ^ 2 +
          2 * s * ⟪m i - m j, h i⟫_ℝ - 2 * t * ⟪m i - m j, h j⟫_ℝ - 2 * s * t * ⟪h i, h j⟫_ℝ := by
    intro i j σ τ s t
    have hdiff : v i σ - v j τ = (m i - m j) + (s • h i - t • h j) := by
      rw [hv_eq i σ, hv_eq j τ]; abel
    have hgen : ∀ (a b c : E4),
        ‖a + (s • b - t • c)‖ ^ 2 =
          ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * s * ⟪a, b⟫_ℝ - 2 * t * ⟪a, c⟫_ℝ - 2 * s * t * ⟪b, c⟫_ℝ := by
      intro a b c
      rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_left, inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hs2 : |s| ^ 2 = 1 := by cases σ <;> simp [s]
      have ht2 : |t| ^ 2 = 1 := by cases τ <;> simp [t]
      simp only [mul_pow, hs2, ht2, one_mul, starRingEnd_apply, star_trivial]
      ring
    rw [hdiff]
    exact hgen (m i - m j) (h i) (h j)
  have hhh : ∀ i j : Fin 4, i ≠ j → |⟪h i, h j⟫_ℝ| ≤ (3 / 2 : ℝ) * ε := by
    intro i j hij
    have e1 := abs_le.mp (hedge_sq i j hij true true)
    have e2 := abs_le.mp (hedge_sq i j hij true false)
    have e3 := abs_le.mp (hedge_sq i j hij false true)
    have e4 := abs_le.mp (hedge_sq i j hij false false)
    have h1 := hE_expand i j true true; have h2 := hE_expand i j true false
    have h3 := hE_expand i j false true; have h4 := hE_expand i j false false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4
    rw [abs_le]; constructor <;> linarith
  have hmh_self : ∀ i j : Fin 4, i ≠ j → |⟪m i - m j, h i⟫_ℝ| ≤ (3 / 2 : ℝ) * ε := by
    intro i j hij
    have e1 := abs_le.mp (hedge_sq i j hij true true)
    have e2 := abs_le.mp (hedge_sq i j hij true false)
    have e3 := abs_le.mp (hedge_sq i j hij false true)
    have e4 := abs_le.mp (hedge_sq i j hij false false)
    have h1 := hE_expand i j true true; have h2 := hE_expand i j true false
    have h3 := hE_expand i j false true; have h4 := hE_expand i j false false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4
    rw [abs_le]; constructor <;> linarith
  have hmh_all : ∀ i j l : Fin 4, |⟪m i - m j, h l⟫_ℝ| ≤ 3 * ε := by
    intro i j l
    have hsplit : m i - m j = (m i - m l) - (m j - m l) := by abel
    rw [hsplit, inner_sub_left]
    have hi : |⟪m i - m l, h l⟫_ℝ| ≤ (3 / 2 : ℝ) * ε := by
      by_cases hil : i = l
      · subst hil; simp; linarith
      · have := hmh_self l i (Ne.symm hil)
        rw [show m l - m i = -(m i - m l) by abel, inner_neg_left, abs_neg] at this
        exact this
    have hj : |⟪m j - m l, h l⟫_ℝ| ≤ (3 / 2 : ℝ) * ε := by
      by_cases hjl : j = l
      · subst hjl; simp; linarith
      · have := hmh_self l j (Ne.symm hjl)
        rw [show m l - m j = -(m j - m l) by abel, inner_neg_left, abs_neg] at this
        exact this
    calc |⟪m i - m l, h l⟫_ℝ - ⟪m j - m l, h l⟫_ℝ|
        ≤ |⟪m i - m l, h l⟫_ℝ| + |⟪m j - m l, h l⟫_ℝ| := abs_sub _ _
      _ ≤ (3 / 2 : ℝ) * ε + (3 / 2 : ℝ) * ε := add_le_add hi hj
      _ = 3 * ε := by ring
  have hsum_norm_sq : ∀ i j : Fin 4, i ≠ j →
      |‖m i - m j‖ ^ 2 + ‖h i‖ ^ 2 + ‖h j‖ ^ 2 - 2| ≤ 3 * ε := by
    intro i j hij
    have e1 := abs_le.mp (hedge_sq i j hij true true)
    have e2 := abs_le.mp (hedge_sq i j hij true false)
    have e3 := abs_le.mp (hedge_sq i j hij false true)
    have e4 := abs_le.mp (hedge_sq i j hij false false)
    have h1 := hE_expand i j true true; have h2 := hE_expand i j true false
    have h3 := hE_expand i j false true; have h4 := hE_expand i j false false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4
    rw [abs_le]; constructor <;> linarith
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => h c r
  have hM_apply : ∀ x : E4, M.toEuclideanLin x = ∑ c : Fin 4, x c • h c := by
    intro x
    ext r
    rw [toEuclideanLin_apply_coord]
    have hsum_r : (∑ c : Fin 4, x c • h c) r = ∑ c : Fin 4, x c * h c r := by
      simp [Fin.sum_univ_four]
    rw [hsum_r]
    refine Finset.sum_congr rfl fun c _ => by simp [M, mul_comm]
  have hM_lower : ∀ x : E4, (4 / 5 : ℝ) * ‖x‖ ^ 2 ≤ ‖M.toEuclideanLin x‖ ^ 2 := by
    intro x
    have hnorm_rhs : ‖M.toEuclideanLin x‖ ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, x i * (x j * ⟪h i, h j⟫_ℝ) := by
      rw [hM_apply x, ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [hnorm_rhs]
    have hsplit : (∑ i : Fin 4, ∑ j : Fin 4, x i * (x j * ⟪h i, h j⟫_ℝ)) =
        (∑ i : Fin 4, x i ^ 2 * ‖h i‖ ^ 2) +
        (∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else x i * x j * ⟪h i, h j⟫_ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag_i : x i * (x i * ⟪h i, h i⟫_ℝ) = x i ^ 2 * ‖h i‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq]; ring
      rw [hdiag_i]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [hji, mul_assoc]
    rw [hsplit]
    have h1 : (81 / 100 : ℝ) * ‖x‖ ^ 2 ≤ ∑ i : Fin 4, x i ^ 2 * ‖h i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hhi := (hdiag i).1
      have hsq : (81 / 100 : ℝ) ≤ ‖h i‖ ^ 2 := by nlinarith
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x i)]
    have h2 : -((9 / 2 : ℝ) * ε * ‖x‖ ^ 2) ≤
        ∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else x i * x j * ⟪h i, h j⟫_ℝ := by
      have hpair : ∀ i j : Fin 4,
          -(if i = j then (0 : ℝ) else (3 / 4 : ℝ) * ε * (x i ^ 2 + x j ^ 2)) ≤
            if i = j then 0 else x i * x j * ⟪h i, h j⟫_ℝ := by
        intro i j
        split_ifs with hij
        · simp
        · have habs : |x i * x j * ⟪h i, h j⟫_ℝ| ≤ (3 / 4 : ℝ) * ε * (x i ^ 2 + x j ^ 2) := by
            rw [abs_mul, abs_mul]
            have hxy : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
              nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
            have hhh' := hhh i j hij
            have hmul := mul_le_mul hxy hhh' (abs_nonneg _) (by positivity)
            linarith
          exact neg_le_of_abs_le habs
      have hsum_le :
          (∑ i : Fin 4, ∑ j : Fin 4,
            -(if i = j then (0 : ℝ) else (3 / 4 : ℝ) * ε * (x i ^ 2 + x j ^ 2))) ≤
          ∑ i : Fin 4, ∑ j : Fin 4, if i = j then 0 else x i * x j * ⟪h i, h j⟫_ℝ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      have hsum_rhs : (∑ i : Fin 4, ∑ j : Fin 4,
            -(if i = j then (0 : ℝ) else (3 / 4 : ℝ) * ε * (x i ^ 2 + x j ^ 2))) =
          -((9 / 2 : ℝ) * ε * ‖x‖ ^ 2) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
        norm_num
        ring
      linarith
    nlinarith [sq_nonneg ‖x‖]
  have hM_adj : ∀ u x : E4, ⟪u, M.toEuclideanLin x⟫_ℝ = ∑ c : Fin 4, x c * ⟪u, h c⟫_ℝ := by
    intro u x
    rw [hM_apply x, inner_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [inner_smul_right]
  have hm_diff_le : ∀ i j : Fin 4, ‖m i - m j‖ ≤ 7 * ε := by
    intro i j
    let u : E4 := m i - m j
    have hinj : Function.Injective M.toEuclideanLin := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      have hy' := hM_lower y
      rw [hy, norm_zero] at hy'
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg y])
    obtain ⟨x, hMx⟩ := (LinearMap.injective_iff_surjective.mp hinj) u
    have hu_sq : ‖u‖ ^ 2 = ∑ c : Fin 4, x c * ⟪u, h c⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← hMx, hM_adj]
    have hcs : (∑ c : Fin 4, x c * ⟪u, h c⟫_ℝ) ^ 2 ≤
        (∑ c : Fin 4, x c ^ 2) * (∑ c : Fin 4, ⟪u, h c⟫_ℝ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => x c) (fun c => ⟪u, h c⟫_ℝ)
    have hx_norm : ∑ c : Fin 4, x c ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hlow : (4 / 5 : ℝ) * ‖x‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      simpa [hMx] using hM_lower x
    have huh : ∑ c : Fin 4, ⟪u, h c⟫_ℝ ^ 2 ≤ 36 * ε ^ 2 := by
      have hle : ∀ c : Fin 4, ⟪u, h c⟫_ℝ ^ 2 ≤ 9 * ε ^ 2 := fun c => by
        have := hmh_all i j c
        rw [← sq_abs]
        nlinarith [abs_nonneg ⟪u, h c⟫_ℝ]
      calc ∑ c : Fin 4, ⟪u, h c⟫_ℝ ^ 2 ≤ ∑ _c : Fin 4, (9 * ε ^ 2) :=
            Finset.sum_le_sum fun c _ => hle c
        _ = 36 * ε ^ 2 := by simp; ring
    have h4 : (4 / 5 : ℝ) * ‖u‖ ^ 4 ≤ ‖u‖ ^ 2 * (36 * ε ^ 2) := by
      rw [hx_norm] at hcs
      have h1 : ‖u‖ ^ 4 ≤ ‖x‖ ^ 2 * (36 * ε ^ 2) := by
        calc ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
          _ = (∑ c : Fin 4, x c * ⟪u, h c⟫_ℝ) ^ 2 := by rw [hu_sq]
          _ ≤ ‖x‖ ^ 2 * (∑ c : Fin 4, ⟪u, h c⟫_ℝ ^ 2) := hcs
          _ ≤ ‖x‖ ^ 2 * (36 * ε ^ 2) := mul_le_mul_of_nonneg_left huh (sq_nonneg _)
      nlinarith [sq_nonneg ‖u‖]
    have hu_sq_le : ‖u‖ ^ 2 ≤ 49 * ε ^ 2 := by
      by_cases hu0 : ‖u‖ = 0
      · rw [hu0]; nlinarith [sq_nonneg ε]
      · have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hu0
        nlinarith
    nlinarith [norm_nonneg u]
  have hhi_pair : ∀ i j : Fin 4, i ≠ j → |‖h i‖ ^ 2 + ‖h j‖ ^ 2 - 2| ≤ 4 * ε := by
    intro i j hij
    have hs := abs_le.mp (hsum_norm_sq i j hij)
    have hm2 : ‖m i - m j‖ ^ 2 ≤ 49 * ε ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hm_diff_le i j) 2
      nlinarith
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ‖m i - m j‖]
  have hhi_one : ∀ i : Fin 4, |‖h i‖ ^ 2 - 1| ≤ 6 * ε := by
    intro i
    have hex : ∃ j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
      fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    rcases hex with ⟨j, l, hij, hil, hjl⟩
    have h1 := abs_le.mp (hhi_pair i j hij)
    have h2 := abs_le.mp (hhi_pair i l hil)
    have h3 := abs_le.mp (hhi_pair j l hjl)
    rw [abs_le]; constructor <;> linarith
  have hGram_entry : ∀ i j : Fin 4, (Mᵀ * M) i j = ⟪h i, h j⟫_ℝ := by
    intro i j
    rw [Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun r _ => by simp [M, mul_comm]
  have hfrobG_le : frobNorm (Mᵀ * M - 1) ≤ 14 * ε := by
    have hsq : frobNorm (Mᵀ * M - 1) ^ 2 ≤ (14 * ε) ^ 2 := by
      rw [frobNorm_sq_q3]
      have hentry : ∀ i j : Fin 4, ((Mᵀ * M - 1) i j) ^ 2 ≤
          if i = j then 36 * ε ^ 2 else (9 / 4 : ℝ) * ε ^ 2 := by
        intro i j
        simp only [Matrix.sub_apply, Matrix.one_apply, hGram_entry]
        split_ifs with hij
        · subst hij
          rw [real_inner_self_eq_norm_sq, ← sq_abs]
          have := hhi_one i
          nlinarith [abs_nonneg (‖h i‖ ^ 2 - 1)]
        · rw [sub_zero, ← sq_abs]
          have := hhh i j hij
          nlinarith [abs_nonneg ⟪h i, h j⟫_ℝ]
      calc ∑ i : Fin 4, ∑ j : Fin 4, ((Mᵀ * M - 1) i j) ^ 2
          ≤ ∑ i : Fin 4, ∑ j : Fin 4, (if i = j then 36 * ε ^ 2 else (9 / 4 : ℝ) * ε ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
        _ = 171 * ε ^ 2 := by simp [Fin.sum_univ_four]; ring
        _ ≤ (14 * ε) ^ 2 := by nlinarith
    nlinarith [frobNorm_nonneg_q3 (Mᵀ * M - 1)]
  exact ⟨hm_diff_le, hhi_one, hfrobG_le⟩

end FourierGaps
