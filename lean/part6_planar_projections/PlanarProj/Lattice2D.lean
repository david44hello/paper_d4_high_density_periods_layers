-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.Common
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.NumberTheory.Real.Irrational

/-!
# 2D Lattices, Poisson Summation, Reduction, and Section 7.1 Geometry

Pure 2D lattice theory used across Sections 2, 3, 4, 5, 7.1, 7.2, and 7.3:
- Dual bases, covolumes, and triangular lattices (`IsTriangularLattice2`).
- 2D Poisson summation (`poisson_summation_2d`).
- Gram determinant ≥ 3 triangular lattice containment (`gram_det_three_triangular`).
- Lagrange–Gauss reduced bases (`exists_reduced_basis2`), elementary covolume lower bound `α`.
- Section 7.1 covering-radius inequality `(5)`, equality classification, cubic exclusion, and
  irrationality of `1 / (2 * (1 + cStar))`.
- 2D lattice compactness (`lattice2_compactness`).
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology Classical

/-- Signed determinant of a 2D basis `b : Fin 2 → E2`. -/
def det2 (b : Fin 2 → E2) : ℝ :=
  b 0 0 * b 1 1 - b 0 1 * b 1 0

theorem covol2_eq_abs_det2 (b : Fin 2 → E2) : covol2 b = |det2 b| := rfl

/-- Explicit dual basis `b^*` satisfying `⟪b i, dualBasis2 b j⟫_ℝ = δ_{ij}`. -/
def dualBasis2 (b : Fin 2 → E2) : Fin 2 → E2 :=
  ![(det2 b)⁻¹ • WithLp.toLp 2 ![b 1 1, -b 1 0],
    (det2 b)⁻¹ • WithLp.toLp 2 ![-b 0 1, b 0 0]]

theorem det2_ne_zero_of_linIndep {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    det2 b ≠ 0 := by
  intro hdet
  rw [Fintype.linearIndependent_iff] at hb
  by_cases h1 : b 1 0 = 0 ∧ b 1 1 = 0
  · have hzero : ∑ i : Fin 2, (![(0 : ℝ), 1] i) • b i = 0 := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_two, h1.1, h1.2]
    have := hb ![(0 : ℝ), 1] hzero 1
    norm_num at this
  · push Not at h1
    by_cases h10 : b 1 0 ≠ 0
    · have hzero : ∑ i : Fin 2, (![b 1 0, -b 0 0] i) • b i = 0 := by
        ext j; fin_cases j
        · simp [Fin.sum_univ_two]; ring
        · simp [Fin.sum_univ_two]; unfold det2 at hdet; linarith
      have := hb ![b 1 0, -b 0 0] hzero 0
      exact h10 this
    · push Not at h10
      have h11 : b 1 1 ≠ 0 := h1 h10
      have hzero : ∑ i : Fin 2, (![b 1 1, -b 0 1] i) • b i = 0 := by
        ext j; fin_cases j
        · simp [Fin.sum_univ_two]; unfold det2 at hdet; linarith
        · simp [Fin.sum_univ_two]; ring
      have := hb ![b 1 1, -b 0 1] hzero 0
      exact h11 this

theorem linIndep_of_det2_ne_zero {b : Fin 2 → E2} (hdet : det2 b ≠ 0) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : E2 => v 0) hg
  have h1 := congrArg (fun v : E2 => v 1) hg
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at h0 h1
  have hg0 : g 0 * det2 b = 0 := by unfold det2; linear_combination b 1 1 * h0 - b 1 0 * h1
  have hg1 : g 1 * det2 b = 0 := by unfold det2; linear_combination -b 0 1 * h0 + b 0 0 * h1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

theorem covol2_pos_of_linIndep {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    0 < covol2 b := by
  rw [covol2_eq_abs_det2]
  exact abs_pos.mpr (det2_ne_zero_of_linIndep hb)

theorem inner_e2 (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

theorem norm_sq_e2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem det2_sq_eq (b : Fin 2 → E2) :
    det2 b ^ 2 = ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫_ℝ ^ 2 := by
  rw [det2, norm_sq_e2, norm_sq_e2, inner_e2]; ring

theorem dualBasis2_inner {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) (i j : Fin 2) :
    ⟪b i, dualBasis2 b j⟫_ℝ = if i = j then 1 else 0 := by
  have hd : det2 b ≠ 0 := det2_ne_zero_of_linIndep hb
  fin_cases i <;> fin_cases j <;>
    (simp only [dualBasis2, inner_e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
     field_simp [hd]
     unfold det2; ring)

theorem det2_dualBasis2 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    det2 (dualBasis2 b) = (det2 b)⁻¹ := by
  have hd : det2 b ≠ 0 := det2_ne_zero_of_linIndep hb
  unfold det2 dualBasis2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
  change ((det2 b)⁻¹ * b 1 1) * ((det2 b)⁻¹ * b 0 0) -
      ((det2 b)⁻¹ * -b 1 0) * ((det2 b)⁻¹ * -b 0 1) = (det2 b)⁻¹
  field_simp [hd]
  unfold det2; ring

theorem dualBasis2_linIndep {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (dualBasis2 b) := by
  apply linIndep_of_det2_ne_zero
  rw [det2_dualBasis2 hb]
  exact inv_ne_zero (det2_ne_zero_of_linIndep hb)

theorem covol2_dualBasis2 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    covol2 (dualBasis2 b) = (covol2 b)⁻¹ := by
  rw [covol2_eq_abs_det2, covol2_eq_abs_det2, det2_dualBasis2 hb, abs_inv]

theorem dualBasis2_dualBasis2 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    dualBasis2 (dualBasis2 b) = b := by
  have hd : det2 b ≠ 0 := det2_ne_zero_of_linIndep hb
  have hd2 : det2 (dualBasis2 b) = (det2 b)⁻¹ := det2_dualBasis2 hb
  funext i
  ext j
  conv_lhs => rw [dualBasis2, hd2, inv_inv]
  fin_cases i <;> fin_cases j <;>
    (simp only [dualBasis2, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue]
     field_simp [hd])

theorem shift2_inner_dual {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) (n m : Fin 2 → ℤ) :
    ⟪shift2 b n, shift2 (dualBasis2 b) m⟫_ℝ = ((n 0 * m 0 + n 1 * m 1 : ℤ) : ℝ) := by
  unfold shift2
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real, dualBasis2_inner hb]
  norm_num

/-- A 120° basis of a planar triangular lattice of minimum vector length `m > 0`.
Here `b 0`, `b 1`, and `b 0 + b 1` all have length `m`. -/
def IsTriangularLattice2 (b : Fin 2 → E2) (m : ℝ) : Prop :=
  0 < m ∧ ‖b 0‖ = m ∧ ‖b 1‖ = m ∧ ⟪b 0, b 1⟫_ℝ = -(m ^ 2 / 2)

theorem IsTriangularLattice2.linIndep {b : Fin 2 → E2} {m : ℝ}
    (h : IsTriangularLattice2 b m) : LinearIndependent ℝ b := by
  apply linIndep_of_det2_ne_zero
  intro h0
  have hsq := det2_sq_eq b
  rw [h0, h.2.1, h.2.2.1, h.2.2.2] at hsq
  have hm : 0 < m ^ 4 := pow_pos h.1 4
  nlinarith

theorem IsTriangularLattice2.covol {b : Fin 2 → E2} {m : ℝ}
    (h : IsTriangularLattice2 b m) : covol2 b = (Real.sqrt 3 / 2) * m ^ 2 := by
  have hsq : covol2 b ^ 2 = ((Real.sqrt 3 / 2) * m ^ 2) ^ 2 := by
    rw [covol2_eq_abs_det2, sq_abs, det2_sq_eq, h.2.1, h.2.2.1, h.2.2.2]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [h3]; ring
  have hpos1 : 0 ≤ covol2 b := abs_nonneg _
  have hpos2 : 0 ≤ (Real.sqrt 3 / 2) * m ^ 2 := by positivity
  nlinarith

theorem IsTriangularLattice2.min_norm {b : Fin 2 → E2} {m : ℝ}
    (h : IsTriangularLattice2 b m) {n : Fin 2 → ℤ} (hn : n ≠ 0) :
    m ≤ ‖shift2 b n‖ := by
  have hsq : ‖shift2 b n‖ ^ 2 = m ^ 2 * ((n 0 : ℝ) ^ 2 - (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2) := by
    unfold shift2
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs, h.2.1, h.2.2.1, h.2.2.2]
    ring
  have hint : (1 : ℤ) ≤ n 0 ^ 2 - n 0 * n 1 + n 1 ^ 2 := by
    by_cases h0 : n 0 = 0
    · have h1 : n 1 ≠ 0 := fun h1 => hn (by funext i; fin_cases i <;> assumption)
      rw [h0]; nlinarith [sq_pos_of_ne_zero h1]
    · by_cases h1 : n 1 = 0
      · rw [h1]; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_nonneg (2 * n 0 - n 1), sq_pos_of_ne_zero h1]
  have hreal : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 - (n 0 : ℝ) * (n 1 : ℝ) + (n 1 : ℝ) ^ 2 := by
    exact_mod_cast hint
  have hge : m ^ 2 ≤ ‖shift2 b n‖ ^ 2 := by
    rw [hsq]; nlinarith [sq_pos_of_pos h.1]
  nlinarith [h.1, norm_nonneg (shift2 b n)]

/-- The dual of a triangular lattice of minimum `m` is triangular of minimum `2 / (√3 * m)`. -/
theorem IsTriangularLattice2.dual {b : Fin 2 → E2} {m : ℝ}
    (h : IsTriangularLattice2 b m) :
    ∃ b' : Fin 2 → E2,
      IsTriangularLattice2 b' (2 / (Real.sqrt 3 * m)) ∧
      Set.range (shift2 b') = Set.range (shift2 (dualBasis2 b)) := by
  let d := dualBasis2 b
  let b' : Fin 2 → E2 := ![d 0, -(d 1)]
  have hdet_sq : det2 b ^ 2 = (3 / 4 : ℝ) * m ^ 4 := by
    rw [det2_sq_eq, h.2.1, h.2.2.1, h.2.2.2]; ring
  have hdet_ne : det2 b ≠ 0 := det2_ne_zero_of_linIndep h.linIndep
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm_ne : m ≠ 0 := h.1.ne'
  have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hd0_sq : ‖d 0‖ ^ 2 = (2 / (Real.sqrt 3 * m)) ^ 2 := by
    have h1 : ‖d 0‖ ^ 2 = (det2 b)⁻¹ ^ 2 * ‖b 1‖ ^ 2 := by
      simp [d, dualBasis2, norm_sq_e2]; ring
    rw [h1, h.2.2.1, inv_pow, hdet_sq]
    field_simp [hm_ne, h3_ne]; rw [h3]; ring
  have hd1_sq : ‖d 1‖ ^ 2 = (2 / (Real.sqrt 3 * m)) ^ 2 := by
    have h1 : ‖d 1‖ ^ 2 = (det2 b)⁻¹ ^ 2 * ‖b 0‖ ^ 2 := by
      simp [d, dualBasis2, norm_sq_e2]; ring
    rw [h1, h.2.1, inv_pow, hdet_sq]
    field_simp [hm_ne, h3_ne]; rw [h3]; ring
  have hd_inner : ⟪d 0, d 1⟫_ℝ = (2 / (Real.sqrt 3 * m)) ^ 2 / 2 := by
    have h1 : ⟪d 0, d 1⟫_ℝ = -((det2 b)⁻¹ ^ 2 * ⟪b 0, b 1⟫_ℝ) := by
      simp [d, dualBasis2, inner_e2]; ring
    rw [h1, h.2.2.2, inv_pow, hdet_sq]
    field_simp [hm_ne, h3_ne]; rw [h3]; ring
  have hm_pos : 0 < m := h.1
  have hval_pos : 0 < 2 / (Real.sqrt 3 * m) := by positivity
  refine ⟨b', ⟨hval_pos, ?_, ?_, ?_⟩, ?_⟩
  · change ‖d 0‖ = 2 / (Real.sqrt 3 * m)
    nlinarith [norm_nonneg (d 0), hval_pos]
  · change ‖-(d 1)‖ = 2 / (Real.sqrt 3 * m)
    rw [norm_neg]
    nlinarith [norm_nonneg (d 1), hval_pos]
  · change ⟪d 0, -(d 1)⟫_ℝ = -((2 / (Real.sqrt 3 * m)) ^ 2 / 2)
    rw [inner_neg_right, hd_inner]
  · ext x
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨![n 0, -n 1], ?_⟩
      simp [shift2, b', d]
    · rintro ⟨n, rfl⟩
      refine ⟨![n 0, -n 1], ?_⟩
      simp [shift2, b', d]

/-! ### 2D Linear Change of Variables and Poisson Summation -/

/-- Measure-preserving identification `ℝ × ℝ ≃ᵐ E2`. -/
private def e2ProdEquiv : ℝ × ℝ ≃ᵐ E2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem e2ProdEquiv_apply (p : ℝ × ℝ) :
    e2ProdEquiv p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i; fin_cases i <;> rfl

private theorem measurePreserving_e2ProdEquiv :
    MeasurePreserving e2ProdEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- Invertible linear map `E2 ≃L[ℝ] E2` mapping the standard basis to `b 0, b 1`. -/
private def basisEquiv2 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => v 0 • b 0 + v 1 • b 1
      invFun := fun x => WithLp.toLp 2 ![⟪x, dualBasis2 b 0⟫_ℝ, ⟪x, dualBasis2 b 1⟫_ℝ]
      map_add' := fun u v => by
        simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c u => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
      left_inv := fun v => by
        ext i; fin_cases i <;>
          simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
            dualBasis2_inner hb] <;>
          norm_num
      right_inv := fun x => by
        have hlin_d := dualBasis2_linIndep hb
        have hd_det : det2 (dualBasis2 b) ≠ 0 := det2_ne_zero_of_linIndep hlin_d
        let w := (⟪x, dualBasis2 b 0⟫_ℝ • b 0 + ⟪x, dualBasis2 b 1⟫_ℝ • b 1) - x
        have hinner0 : ⟪w, dualBasis2 b 0⟫_ℝ = 0 := by
          simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            dualBasis2_inner hb]; norm_num
        have hinner1 : ⟪w, dualBasis2 b 1⟫_ℝ = 0 := by
          simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            dualBasis2_inner hb]; norm_num
        have hw0 : w 0 * dualBasis2 b 0 0 + w 1 * dualBasis2 b 0 1 = 0 := by
          simpa [inner_e2] using hinner0
        have hw1 : w 0 * dualBasis2 b 1 0 + w 1 * dualBasis2 b 1 1 = 0 := by
          simpa [inner_e2] using hinner1
        have h0 : w 0 * det2 (dualBasis2 b) = 0 := by
          unfold det2; linear_combination dualBasis2 b 1 1 * hw0 - dualBasis2 b 0 1 * hw1
        have h1 : w 1 * det2 (dualBasis2 b) = 0 := by
          unfold det2; linear_combination -dualBasis2 b 1 0 * hw0 + dualBasis2 b 0 0 * hw1
        have hw : w = 0 := by
          ext i; fin_cases i
          · exact (mul_eq_zero.mp h0).resolve_right hd_det
          · exact (mul_eq_zero.mp h1).resolve_right hd_det
        exact sub_eq_zero.mp hw }

private theorem det_basisEquiv2 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    LinearMap.det ((basisEquiv2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) = det2 b := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e]
  rw [Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix e e ((basisEquiv2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 0 0 = b 0 0 := by
    simp [LinearMap.toMatrix_apply, basisEquiv2, e]
  have h01 : LinearMap.toMatrix e e ((basisEquiv2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 0 1 = b 1 0 := by
    simp [LinearMap.toMatrix_apply, basisEquiv2, e]
  have h10 : LinearMap.toMatrix e e ((basisEquiv2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 1 0 = b 0 1 := by
    simp [LinearMap.toMatrix_apply, basisEquiv2, e]
  have h11 : LinearMap.toMatrix e e ((basisEquiv2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 1 1 = b 1 1 := by
    simp [LinearMap.toMatrix_apply, basisEquiv2, e]
  rw [h00, h01, h10, h11]; unfold det2; ring

private theorem schwartz_2d_decay (g : 𝓢(E2, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      ‖g (WithLp.toLp 2 ![x, y])‖ ≤ C / ((1 + x ^ 2) * (1 + y ^ 2)) := by
  obtain ⟨C0, hC0⟩ := g.decay' 0 0
  obtain ⟨C4, hC4⟩ := g.decay' 4 0
  refine ⟨max 0 (4 * (C0 + C4)), le_max_left _ _, fun x y => ?_⟩
  let v : E2 := WithLp.toLp 2 ![x, y]
  have hv0 : ‖g v‖ ≤ C0 := by
    have := hC0 v; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
  have hv4 : ‖v‖ ^ 4 * ‖g v‖ ≤ C4 := by
    have := hC4 v; rw [norm_iteratedFDeriv_zero] at this; exact this
  have hnv : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 := by simp [v, norm_sq_e2]
  have h1 : (1 + x ^ 2) * (1 + y ^ 2) ≤ 4 * (1 + ‖v‖ ^ 4) := by
    have : ‖v‖ ^ 4 = (x ^ 2 + y ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnv]
    rw [this]
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1), sq_nonneg (x ^ 2 - y ^ 2)]
  have hpos : 0 < (1 + x ^ 2) * (1 + y ^ 2) := by positivity
  rw [le_div_iff₀ hpos]
  have hbound : (1 + ‖v‖ ^ 4) * ‖g v‖ ≤ C0 + C4 := by linarith
  have hmul : (1 + x ^ 2) * (1 + y ^ 2) * ‖g v‖ ≤ 4 * (1 + ‖v‖ ^ 4) * ‖g v‖ :=
    mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hmax : 4 * (C0 + C4) ≤ max 0 (4 * (C0 + C4)) := le_max_right _ _
  linarith

private theorem summable_inv_one_add_sq_int :
    Summable (fun n : ℤ => ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) := by
  have h1 : Summable (fun n : ℤ => |((n : ℝ))| ^ (-2 : ℝ)) :=
    Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)
  have h2 : Summable (fun n : ℤ => (if n = 0 then (1 : ℝ) else |((n : ℝ))| ^ (-2 : ℝ))) := by
    refine Summable.congr_cofinite h1 ?_
    change ∀ᶠ n : ℤ in cofinite, _
    rw [Filter.eventually_cofinite]
    exact (Set.finite_singleton (0 : ℤ)).subset fun n hn => by
      by_contra hne; exact hn (ite_eq_right hne).symm
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
  by_cases hn : n = 0
  · simp [hn]
  · simp only [ite_eq_right hn]
    rw [Real.rpow_neg (abs_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
    exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)) (by linarith)

/-- Horizontal slice `x ↦ g (toLp 2 ![x, y])` of a 2D Schwartz function, as a 1D Schwartz function. -/
private def schwartzSlice1 (g : 𝓢(E2, ℂ)) (y : ℝ) : 𝓢(ℝ, ℂ) :=
  let e0 : E2 := WithLp.toLp 2 ![1, 0]
  let slice1 : ℝ → E2 := fun x => WithLp.toLp 2 ![x, y]
  have hslice_tg : slice1.HasTemperateGrowth := by
    let L : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0
    have heq : slice1 = fun x => L x + WithLp.toLp 2 ![0, y] := by
      funext x; ext i; fin_cases i <;> simp [slice1, L, e0]
    rw [heq]
    exact L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)
  have hslice_anti : AntilipschitzWith 1 slice1 := by
    refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, slice1]
    have hsq : ‖WithLp.toLp 2 ![x₁, y] - WithLp.toLp 2 ![x₂, y]‖ ^ 2 = |x₁ - x₂| ^ 2 := by
      rw [norm_sq_e2]; simp [sq_abs]
    rw [Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![x₁, y] - WithLp.toLp 2 ![x₂, y]), abs_nonneg (x₁ - x₂)]
  SchwartzMap.compCLMOfAntilipschitz (𝕜 := ℝ) hslice_tg hslice_anti g

private theorem schwartzSlice1_apply (g : 𝓢(E2, ℂ)) (y x : ℝ) :
    schwartzSlice1 g y x = g (WithLp.toLp 2 ![x, y]) := rfl

private theorem lineDerivOp_schwartzSlice1 (g : 𝓢(E2, ℂ)) (y : ℝ) :
    LineDeriv.lineDerivOp (1 : ℝ) (schwartzSlice1 g y) =
      schwartzSlice1 (LineDeriv.lineDerivOp (WithLp.toLp 2 ![(1 : ℝ), 0]) g) y := by
  let e0 : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let L : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e0
  ext x
  have hhas : HasFDerivAt (fun t : ℝ => WithLp.toLp 2 ![t, y]) L x := by
    have heq : (fun t : ℝ => WithLp.toLp 2 ![t, y]) = fun t => L t + WithLp.toLp 2 ![0, y] := by
      funext t; ext i; fin_cases i <;> simp [L, e0]
    rw [heq]
    have h1 : HasFDerivAt (fun t : ℝ => L t + WithLp.toLp 2 ![0, y]) (L + 0) x :=
      L.hasFDerivAt.add (hasFDerivAt_const (WithLp.toLp 2 ![0, y]) x)
    simpa only [add_zero] using h1
  have hfderiv := (g.differentiableAt (x := WithLp.toLp 2 ![x, y])).hasFDerivAt.comp x hhas
  have hL1 : (LineDeriv.lineDerivOp (1 : ℝ) (schwartzSlice1 g y)) x =
      fderiv ℝ (g ∘ fun t : ℝ => WithLp.toLp 2 ![t, y]) x 1 := rfl
  have hR1 : (schwartzSlice1 (LineDeriv.lineDerivOp e0 g) y) x =
      fderiv ℝ g (WithLp.toLp 2 ![x, y]) e0 := rfl
  rw [hL1, hR1, hfderiv.fderiv]
  simp [ContinuousLinearMap.comp_apply, L]

private theorem partialFourier_decay (g : 𝓢(E2, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ y : ℝ,
      ‖(𝓕 (schwartzSlice1 g y)) ξ‖ ≤ C / ((1 + ξ ^ 2) * (1 + y ^ 2)) := by
  let e0 : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let g2 : 𝓢(E2, ℂ) := LineDeriv.lineDerivOp e0 (LineDeriv.lineDerivOp e0 g)
  obtain ⟨C0, hC0_nn, hC0⟩ := schwartz_2d_decay g
  obtain ⟨C2, hC2_nn, hC2⟩ := schwartz_2d_decay g2
  have hint1 : Integrable (fun x : ℝ => ((1 : ℝ) + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  let I1 : ℝ := ∫ x : ℝ, ((1 : ℝ) + x ^ 2)⁻¹
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun x => by positivity
  have hbound_gen (f : 𝓢(E2, ℂ)) (Cf : ℝ) (hCf : ∀ x y : ℝ, ‖f (WithLp.toLp 2 ![x, y])‖ ≤ Cf / ((1 + x ^ 2) * (1 + y ^ 2)))
      (ξ y : ℝ) : ‖(𝓕 (schwartzSlice1 f y)) ξ‖ ≤ Cf * I1 / (1 + y ^ 2) := by
    have h1 : ‖(𝓕 (schwartzSlice1 f y)) ξ‖ ≤ ∫ x : ℝ, ‖f (WithLp.toLp 2 ![x, y])‖ := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; funext x
      rw [schwartzSlice1_apply, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    have h2 : ∫ x : ℝ, ‖f (WithLp.toLp 2 ![x, y])‖ ≤
        ∫ x : ℝ, (Cf / (1 + y ^ 2)) * ((1 : ℝ) + x ^ 2)⁻¹ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
        (hint1.const_mul _) (Eventually.of_forall fun x => ?_)
      calc ‖f (WithLp.toLp 2 ![x, y])‖ ≤ Cf / ((1 + x ^ 2) * (1 + y ^ 2)) := hCf x y
        _ = (Cf / (1 + y ^ 2)) * ((1 : ℝ) + x ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    have h3 : ∫ x : ℝ, (Cf / (1 + y ^ 2)) * ((1 : ℝ) + x ^ 2)⁻¹ = Cf * I1 / (1 + y ^ 2) := by
      rw [integral_const_mul]; dsimp only [I1]; ring
    linarith
  have hbound2 (ξ y : ℝ) : (2 * Real.pi * ξ) ^ 2 * ‖(𝓕 (schwartzSlice1 g y)) ξ‖ ≤ C2 * I1 / (1 + y ^ 2) := by
    have hft2 := SchwartzMap.fourier_lineDerivOp_eq (LineDeriv.lineDerivOp (1 : ℝ) (schwartzSlice1 g y)) (1 : ℝ)
    have hft1 := SchwartzMap.fourier_lineDerivOp_eq (schwartzSlice1 g y) (1 : ℝ)
    have heval : (𝓕 (LineDeriv.lineDerivOp (1 : ℝ) (LineDeriv.lineDerivOp (1 : ℝ) (schwartzSlice1 g y)))) ξ =
        (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ 2 * (𝓕 (schwartzSlice1 g y)) ξ := by
      have h1 := congrArg (fun F : 𝓢(ℝ, ℂ) => F ξ) hft2
      have h2 := congrArg (fun F : 𝓢(ℝ, ℂ) => F ξ) hft1
      have htg : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
      rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg] at h1 h2
      simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul,
        Complex.real_smul] at h1 h2
      rw [h1, h2]; ring
    have hnorm_eq : ‖(𝓕 (LineDeriv.lineDerivOp (1 : ℝ) (LineDeriv.lineDerivOp (1 : ℝ) (schwartzSlice1 g y)))) ξ‖ =
        (2 * Real.pi * ξ) ^ 2 * ‖(𝓕 (schwartzSlice1 g y)) ξ‖ := by
      rw [heval, norm_mul, norm_pow]
      have hnorm_c : ‖(2 * Real.pi * Complex.I * (ξ : ℂ))‖ = |2 * Real.pi * ξ| := by
        have : (2 * Real.pi * Complex.I * (ξ : ℂ)) = Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_c, sq_abs]
    rw [← hnorm_eq, lineDerivOp_schwartzSlice1, lineDerivOp_schwartzSlice1]
    exact hbound_gen g2 C2 hC2 ξ y
  let inv2pi2 : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  refine ⟨(C0 + inv2pi2 * C2) * I1, by positivity, fun ξ y => ?_⟩
  have hpos : 0 < (1 + ξ ^ 2) * (1 + y ^ 2) := by positivity
  rw [le_div_iff₀ hpos]
  have hb0 := (le_div_iff₀ (show (0 : ℝ) < 1 + y ^ 2 by positivity)).mp (hbound_gen g C0 hC0 ξ y)
  have hb2 := (le_div_iff₀ (show (0 : ℝ) < 1 + y ^ 2 by positivity)).mp (hbound2 ξ y)
  have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hxi2 : ξ ^ 2 * ‖(𝓕 (schwartzSlice1 g y)) ξ‖ * (1 + y ^ 2) ≤ inv2pi2 * C2 * I1 := by
    have hmul := mul_le_mul_of_nonneg_left hb2 (inv_nonneg.mpr h2pi_pos.le)
    have hlhs_eq : inv2pi2 * ((2 * Real.pi * ξ) ^ 2 * ‖(𝓕 (schwartzSlice1 g y)) ξ‖ * (1 + y ^ 2)) =
        ξ ^ 2 * ‖(𝓕 (schwartzSlice1 g y)) ξ‖ * (1 + y ^ 2) := by
      dsimp only [inv2pi2]; field_simp [Real.pi_pos.ne']
    linarith
  nlinarith

/-- Iterated 1D Fourier transform of a 2D Schwartz function equals its 2D Fourier transform. -/
private theorem partialFourier_fourier_eq (g : 𝓢(E2, ℂ)) (ξ η : ℝ) :
    𝓕 (fun y : ℝ => ((𝓕 (schwartzSlice1 g y)) ξ : ℂ)) η = (𝓕 g) (WithLp.toLp 2 ![ξ, η]) := by
  have h_int : Integrable (fun p : ℝ × ℝ =>
      Real.fourierChar (-⟪WithLp.toLp 2 ![p.1, p.2], WithLp.toLp 2 ![ξ, η]⟫_ℝ) •
        g (WithLp.toLp 2 ![p.1, p.2])) (volume.prod volume) := by
    have hint_g : Integrable (fun v : E2 =>
        Real.fourierChar (-⟪v, WithLp.toLp 2 ![ξ, η]⟫_ℝ) • g v) volume := by
      refine (g.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun v => ?_)
      · have hc : Continuous (fun v : E2 =>
            Real.fourierChar (-⟪v, WithLp.toLp 2 ![ξ, η]⟫_ℝ) • g v) := by
          have h1 : Continuous (fun v : E2 => Real.fourierChar (-⟪v, WithLp.toLp 2 ![ξ, η]⟫_ℝ)) :=
            Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))
          exact h1.smul g.continuous
        exact hc.aestronglyMeasurable
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    have hcomp := (measurePreserving_e2ProdEquiv.integrable_comp_emb
      e2ProdEquiv.measurableEmbedding).mpr hint_g
    convert hcomp using 1
    funext p; simp [e2ProdEquiv_apply]
  have h_fub := MeasureTheory.integral_prod_symm _ h_int
  have h_lhs : (𝓕 g) (WithLp.toLp 2 ![ξ, η]) =
      ∫ y : ℝ, ∫ x : ℝ,
        Real.fourierChar (-⟪WithLp.toLp 2 ![x, y], WithLp.toLp 2 ![ξ, η]⟫_ℝ) •
          g (WithLp.toLp 2 ![x, y]) := by
    rw [← h_fub, SchwartzMap.fourier_coe, Real.fourier_eq]
    rw [← measurePreserving_e2ProdEquiv.integral_comp' (g := fun v : E2 =>
      Real.fourierChar (-⟪v, WithLp.toLp 2 ![ξ, η]⟫_ℝ) • g v)]
    simp only [e2ProdEquiv_apply, Measure.volume_eq_prod]
  rw [h_lhs, Real.fourier_eq]
  congr 1; funext y
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
    ← MeasureTheory.integral_const_mul]
  congr 1; funext x
  rw [schwartzSlice1_apply, Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul]
  have hinner : ⟪WithLp.toLp 2 ![x, y], WithLp.toLp 2 ![ξ, η]⟫_ℝ = ⟪x, ξ⟫_ℝ + ⟪y, η⟫_ℝ := by
    simp [inner_e2, mul_comm]
  rw [hinner, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- Second-variable 1D Poisson summation on the partial Fourier transform of `g`. -/
private theorem partialFourier_poisson_y (g : 𝓢(E2, ℂ)) (m₀ : ℤ) :
    (∑' n₁ : ℤ, (𝓕 (schwartzSlice1 g (n₁ : ℝ))) (m₀ : ℝ)) =
      ∑' m₁ : ℤ, (𝓕 g) (WithLp.toLp 2 ![(m₀ : ℝ), (m₁ : ℝ)]) := by
  let h : ℝ → ℂ := fun y => (𝓕 (schwartzSlice1 g y)) (m₀ : ℝ)
  obtain ⟨Ch, hCh_nn, hCh⟩ := partialFourier_decay g
  have hcont : Continuous h := by
    obtain ⟨C0, hC0_nn, hC0⟩ := schwartz_2d_decay g
    have hrewrite : h =
        fun y : ℝ => ∫ x : ℝ, Real.fourierChar (-⟪x, (m₀ : ℝ)⟫_ℝ) • g (WithLp.toLp 2 ![x, y]) := by
      funext y; dsimp only [h]; rw [SchwartzMap.fourier_coe, Real.fourier_eq]; rfl
    rw [hrewrite]
    refine MeasureTheory.continuous_of_dominated
      (bound := fun x : ℝ => C0 / (1 + x ^ 2)) ?_ ?_ ?_ ?_
    · intro y
      have hc : Continuous (fun x : ℝ =>
          Real.fourierChar (-⟪x, (m₀ : ℝ)⟫_ℝ) • g (WithLp.toLp 2 ![x, y])) :=
        (Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul
          (schwartzSlice1 g y).continuous
      exact hc.aestronglyMeasurable
    · intro y
      refine Eventually.of_forall fun x => ?_
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
      have h1 := hC0 x y
      have h2 : C0 / ((1 + x ^ 2) * (1 + y ^ 2)) ≤ C0 / (1 + x ^ 2) := by
        have : 1 + x ^ 2 ≤ (1 + x ^ 2) * (1 + y ^ 2) := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact div_le_div_of_nonneg_left hC0_nn (by positivity) this
      exact h1.trans h2
    · have : (fun x : ℝ => C0 / (1 + x ^ 2)) = fun x => C0 * (1 + x ^ 2)⁻¹ := by
        funext x; ring
      rw [this]; exact integrable_inv_one_add_sq.const_mul C0
    · refine Eventually.of_forall fun x => ?_
      have hmap : Continuous (fun y : ℝ => WithLp.toLp 2 ![x, y]) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
      exact continuous_const.smul (g.continuous.comp hmap)
  have hdec1 : h =O[cocompact ℝ] (fun y : ℝ => |y| ^ (-2 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound Ch ?_
    rw [Filter.Eventually, Filter.mem_cocompact]
    refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun y hy => ?_⟩
    change ‖h y‖ ≤ Ch * ‖|y| ^ (-2 : ℝ)‖
    have hy1 : 1 < |y| := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hy
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, abs_zero] at hy1; linarith
    have hrpow : ‖|y| ^ (-2 : ℝ)‖ = (y ^ 2)⁻¹ := by
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg y),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hrpow]
    have h1 := hCh (m₀ : ℝ) y
    have h2 : (y ^ 2) ≤ (1 + (m₀ : ℝ) ^ 2) * (1 + y ^ 2) := by nlinarith [sq_nonneg (m₀ : ℝ), sq_nonneg y]
    have h3 : Ch / ((1 + (m₀ : ℝ) ^ 2) * (1 + y ^ 2)) ≤ Ch * (y ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_ne_zero hy0) h2) hCh_nn
    exact h1.trans h3
  have hdec2 : (𝓕 h) =O[cocompact ℝ] (fun η : ℝ => |η| ^ (-2 : ℝ)) := by
    have heq_F : 𝓕 h = fun η => (𝓕 g) (WithLp.toLp 2 ![(m₀ : ℝ), η]) := by
      funext η; exact partialFourier_fourier_eq g (m₀ : ℝ) η
    rw [heq_F]
    obtain ⟨CF, hCF_nn, hCF⟩ := schwartz_2d_decay (𝓕 g)
    refine Asymptotics.IsBigO.of_bound CF ?_
    rw [Filter.Eventually, Filter.mem_cocompact]
    refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun η hη => ?_⟩
    change ‖(𝓕 g) (WithLp.toLp 2 ![(m₀ : ℝ), η])‖ ≤ CF * ‖|η| ^ (-2 : ℝ)‖
    have hη1 : 1 < |η| := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hη
    have hη0 : η ≠ 0 := fun h0 => by rw [h0, abs_zero] at hη1; linarith
    have hrpow : ‖|η| ^ (-2 : ℝ)‖ = (η ^ 2)⁻¹ := by
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (abs_nonneg η),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [hrpow]
    have h1 := hCF (m₀ : ℝ) η
    have h2 : η ^ 2 ≤ (1 + (m₀ : ℝ) ^ 2) * (1 + η ^ 2) := by nlinarith [sq_nonneg (m₀ : ℝ), sq_nonneg η]
    have h3 : CF / ((1 + (m₀ : ℝ) ^ 2) * (1 + η ^ 2)) ≤ CF * (η ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_ne_zero hη0) h2) hCF_nn
    exact h1.trans h3
  have hps := Real.tsum_eq_tsum_fourier_of_rpow_decay hcont one_lt_two hdec1 hdec2 0
  have hps' : (∑' n₁ : ℤ, h (n₁ : ℝ)) = ∑' m₁ : ℤ, (𝓕 h) (m₁ : ℝ) := by simpa using hps
  rw [hps']
  congr 1; funext m₁; exact partialFourier_fourier_eq g (m₀ : ℝ) (m₁ : ℝ)

private theorem tsum_Z2_chain {fG fH fF : ℤ → ℤ → ℂ}
    (hg : Summable (Function.uncurry fG))
    (hh : Summable (Function.uncurry fH))
    (hf : Summable (Function.uncurry fF))
    (h1 : ∀ n₁ : ℤ, (∑' n₀ : ℤ, fG n₀ n₁) = ∑' m₀ : ℤ, fH m₀ n₁)
    (h2 : ∀ m₀ : ℤ, (∑' n₁ : ℤ, fH m₀ n₁) = ∑' m₁ : ℤ, fF m₀ m₁) :
    (∑' p : ℤ × ℤ, Function.uncurry fG p) = ∑' p : ℤ × ℤ, Function.uncurry fF p := by
  have hg1 : (∑' p : ℤ × ℤ, Function.uncurry fG p) = ∑' n₀ : ℤ, ∑' n₁ : ℤ, fG n₀ n₁ :=
    Summable.tsum_prod' hg (fun n₀ => hg.comp_injective (Prod.mk_right_injective n₀))
  have hg2 : (∑' n₀ : ℤ, ∑' n₁ : ℤ, fG n₀ n₁) = ∑' n₁ : ℤ, ∑' n₀ : ℤ, fG n₀ n₁ :=
    (Summable.tsum_comm' hg
      (fun n₀ => hg.comp_injective (Prod.mk_right_injective n₀))
      (fun n₁ => hg.comp_injective (Prod.mk_left_injective n₁))).symm
  have hh1 : (∑' n₁ : ℤ, ∑' m₀ : ℤ, fH m₀ n₁) = ∑' m₀ : ℤ, ∑' n₁ : ℤ, fH m₀ n₁ :=
    Summable.tsum_comm' hh
      (fun m₀ => hh.comp_injective (Prod.mk_right_injective m₀))
      (fun n₁ => hh.comp_injective (Prod.mk_left_injective n₁))
  have hf1 : (∑' m₀ : ℤ, ∑' m₁ : ℤ, fF m₀ m₁) = ∑' p : ℤ × ℤ, Function.uncurry fF p :=
    (Summable.tsum_prod' hf
      (fun m₀ => hf.comp_injective (Prod.mk_right_injective m₀))).symm
  calc
    (∑' p : ℤ × ℤ, Function.uncurry fG p)
        = ∑' n₀ : ℤ, ∑' n₁ : ℤ, fG n₀ n₁ := hg1
    _ = ∑' n₁ : ℤ, ∑' n₀ : ℤ, fG n₀ n₁ := hg2
    _ = ∑' n₁ : ℤ, ∑' m₀ : ℤ, fH m₀ n₁ := tsum_congr h1
    _ = ∑' m₀ : ℤ, ∑' n₁ : ℤ, fH m₀ n₁ := hh1
    _ = ∑' m₀ : ℤ, ∑' m₁ : ℤ, fF m₀ m₁ := tsum_congr h2
    _ = ∑' p : ℤ × ℤ, Function.uncurry fF p := hf1

/-- Coordinate-level 2D Poisson summation on `ℤ²` for any Schwartz function `g : 𝓢(E2, ℂ)`. -/
private theorem poisson_summation_Z2 (g : 𝓢(E2, ℂ)) :
    (∑' n : Fin 2 → ℤ, g (WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)])) =
      ∑' m : Fin 2 → ℤ, (𝓕 g) (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]) := by
  have hsum_prod : Summable (fun p : ℤ × ℤ =>
      ((1 : ℝ) + (p.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.2 : ℝ) ^ 2)⁻¹) :=
    summable_inv_one_add_sq_int.mul_of_nonneg summable_inv_one_add_sq_int
      (fun _ => by positivity) (fun _ => by positivity)
  have hsum_of_decay {F : ℤ × ℤ → ℂ} {C : ℝ}
      (hF : ∀ p : ℤ × ℤ, ‖F p‖ ≤ C / ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2))) :
      Summable F := by
    refine Summable.of_norm_bounded (g := fun p : ℤ × ℤ =>
      C * (((1 : ℝ) + (p.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.2 : ℝ) ^ 2)⁻¹))
      (hsum_prod.mul_left C) fun p => ?_
    calc ‖F p‖ ≤ C / ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2)) := hF p
      _ = C * (((1 : ℝ) + (p.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.2 : ℝ) ^ 2)⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]
  have hsum_g : Summable (Function.uncurry fun a b : ℤ => g (WithLp.toLp 2 ![(a : ℝ), (b : ℝ)])) := by
    obtain ⟨C, _, hd⟩ := schwartz_2d_decay g
    exact hsum_of_decay fun p => hd p.1 p.2
  have hsum_h : Summable (Function.uncurry fun a b : ℤ => (𝓕 (schwartzSlice1 g (b : ℝ))) (a : ℝ)) := by
    obtain ⟨C, _, hh⟩ := partialFourier_decay g
    exact hsum_of_decay fun p => hh p.1 p.2
  let Fg : 𝓢(E2, ℂ) := 𝓕 g
  have hsum_Fg : Summable (Function.uncurry fun a b : ℤ => Fg (WithLp.toLp 2 ![(a : ℝ), (b : ℝ)])) := by
    obtain ⟨C, _, hd⟩ := schwartz_2d_decay Fg
    exact hsum_of_decay fun p => hd p.1 p.2
  have hstep1 (n₁ : ℤ) :
      (∑' n₀ : ℤ, g (WithLp.toLp 2 ![(n₀ : ℝ), (n₁ : ℝ)])) =
        ∑' m₀ : ℤ, (𝓕 (schwartzSlice1 g (n₁ : ℝ))) (m₀ : ℝ) := by
    have hps := SchwartzMap.tsum_eq_tsum_fourier (schwartzSlice1 g (n₁ : ℝ)) 0
    simpa [schwartzSlice1_apply] using hps
  let eZ : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun n => (n 0, n 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun n => by funext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }
  have hlhs : (∑' n : Fin 2 → ℤ, g (WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)])) =
      ∑' p : ℤ × ℤ, Function.uncurry (fun a b : ℤ => g (WithLp.toLp 2 ![(a : ℝ), (b : ℝ)])) p :=
    (tsum_congr fun _ => rfl).trans (Equiv.tsum_eq eZ (Function.uncurry fun a b : ℤ => g (WithLp.toLp 2 ![(a : ℝ), (b : ℝ)])))
  have hrhs : (∑' m : Fin 2 → ℤ, Fg (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)])) =
      ∑' p : ℤ × ℤ, Function.uncurry (fun a b : ℤ => Fg (WithLp.toLp 2 ![(a : ℝ), (b : ℝ)])) p :=
    (tsum_congr fun _ => rfl).trans (Equiv.tsum_eq eZ (Function.uncurry fun a b : ℤ => Fg (WithLp.toLp 2 ![(a : ℝ), (b : ℝ)])))
  change (∑' n : Fin 2 → ℤ, g (WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)])) =
    ∑' m : Fin 2 → ℤ, Fg (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)])
  rw [hlhs, hrhs]
  exact tsum_Z2_chain hsum_g hsum_h hsum_Fg hstep1 (partialFourier_poisson_y g)

/-- **2D Poisson summation** for a full-rank lattice `shift2 b` and translate `t : E2`. -/
theorem poisson_summation_2d {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    (t : E2) (f : 𝓢(E2, ℂ)) :
    HasSum (fun n : Fin 2 → ℤ => (𝓕 f) (t + shift2 b n))
      (((covol2 b)⁻¹ : ℂ) * ∑' m : Fin 2 → ℤ,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, shift2 (dualBasis2 b) m⟫_ℝ : ℂ)) *
          f (shift2 (dualBasis2 b) m)) := by
  let T : E2 ≃L[ℝ] E2 := basisEquiv2 hb
  let aff : E2 → E2 := fun u => t + T u
  have haff_tg : aff.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const t).add T.toContinuousLinearMap.hasTemperateGrowth
  have haff_anti : AntilipschitzWith ‖(T.symm : E2 →L[ℝ] E2)‖₊ aff := by
    refine AntilipschitzWith.of_le_mul_dist fun u v => ?_
    simpa [aff, dist_eq_norm] using T.antilipschitzWith.le_mul_dist u v
  let g : 𝓢(E2, ℂ) := SchwartzMap.compCLMOfAntilipschitz (𝕜 := ℝ) haff_tg haff_anti (𝓕 f)
  have hg_eval (n : Fin 2 → ℤ) :
      g (WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)]) = (𝓕 f) (t + shift2 b n) := by
    simp [g, aff, T, basisEquiv2, shift2]
  have hFg_eval (m : Fin 2 → ℤ) :
      (𝓕 g) (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]) =
        ((covol2 b)⁻¹ : ℂ) *
          (Complex.exp (2 * Real.pi * Complex.I * (⟪t, shift2 (dualBasis2 b) m⟫_ℝ : ℂ)) *
            f (-shift2 (dualBasis2 b) m)) := by
    let w : E2 := WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]
    let z : E2 := shift2 (dualBasis2 b) m
    have hinner_T (y : E2) : ⟪T.symm (y - t), w⟫_ℝ = ⟪y - t, z⟫_ℝ := by
      have h1 : ⟪T.symm (y - t), w⟫_ℝ =
          ⟪y - t, dualBasis2 b 0⟫_ℝ * (m 0 : ℝ) + ⟪y - t, dualBasis2 b 1⟫_ℝ * (m 1 : ℝ) := by
        simp [T, basisEquiv2, w, inner_e2]
      have h2 : ⟪y - t, z⟫_ℝ =
          (m 0 : ℝ) * ⟪y - t, dualBasis2 b 0⟫_ℝ + (m 1 : ℝ) * ⟪y - t, dualBasis2 b 1⟫_ℝ := by
        simp [z, shift2, inner_add_right, inner_smul_right]
      linarith
    have hdetT : |LinearMap.det ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2)| = covol2 b := by
      rw [det_basisEquiv2 hb, covol2_eq_abs_det2]
    have hcov_pos : 0 < covol2 b := covol2_pos_of_linIndep hb
    have hdet_ne : LinearMap.det ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) ≠ 0 := by
      rw [det_basisEquiv2 hb]; exact det2_ne_zero_of_linIndep hb
    have hmap : Measure.map aff volume = ENNReal.ofReal ((covol2 b)⁻¹) • volume := by
      have hcomp : aff = (fun y => t + y) ∘ (T : E2 → E2) := rfl
      rw [hcomp, ← Measure.map_map (measurable_const_add t) T.continuous.measurable]
      have hmapT : Measure.map (T : E2 → E2) volume =
          ENNReal.ofReal (|LinearMap.det ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2)|⁻¹) • volume := by
        have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E2))
          (f := ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2)) hdet_ne
        simpa [abs_inv] using h
      rw [hmapT, hdetT, Measure.map_smul, (measurePreserving_add_left volume t).map_eq]
      exact (measurable_const_add t).aemeasurable
    have hchg : (𝓕 g) w =
        ∫ y : E2, Real.fourierChar (-⟪T.symm (y - t), w⟫_ℝ) • (𝓕 f) y ∂(Measure.map aff volume) := by
      rw [MeasureTheory.integral_map (by fun_prop) (by
        have h1 : Continuous (fun y : E2 => Real.fourierChar (-⟪T.symm (y - t), w⟫_ℝ)) :=
          Real.continuous_fourierChar.comp (continuous_neg.comp
            ((T.symm.continuous.comp (continuous_id.sub continuous_const)).inner continuous_const))
        exact (h1.smul (𝓕 f).continuous).aestronglyMeasurable)]
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      congr 1; funext u
      have hTu : T.symm (aff u - t) = u := by simp [aff]
      rw [hTu]; rfl
    rw [hchg, hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
    have hrew : (∫ y : E2, Real.fourierChar (-⟪T.symm (y - t), w⟫_ℝ) • (𝓕 f) y) =
        Complex.exp (2 * Real.pi * Complex.I * (⟪t, z⟫_ℝ : ℂ)) * (𝓕 (𝓕 f)) z := by
      conv_rhs => rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext y
      rw [hinner_T y, inner_sub_left, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul,
        Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul]
      have hch : (Real.fourierChar ⟪t, z⟫_ℝ : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (⟪t, z⟫_ℝ : ℂ)) := by
        rw [Real.fourierChar_apply]; congr 1; push_cast; ring
      rw [hch]; ring
    rw [hrew]
    have hinv : (𝓕 (𝓕 f)) z = f (-z) := by
      have h1 : (𝓕 (𝓕 f)) z = (𝓕⁻ (𝓕 f)) (-z) := by
        have h' := Real.fourierInv_eq_fourier_neg ((𝓕 f : 𝓢(E2, ℂ)) : E2 → ℂ) (-z)
        rw [neg_neg] at h'
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe]
        exact h'.symm
      rw [h1, FourierTransform.fourierInv_fourier_eq]
    rw [hinv, Complex.real_smul, Complex.ofReal_inv]
  have hsum_g : Summable (fun n : Fin 2 → ℤ => (𝓕 f) (t + shift2 b n)) := by
    obtain ⟨C, _, hd⟩ := schwartz_2d_decay g
    have hsum_prod : Summable (fun p : ℤ × ℤ =>
        ((1 : ℝ) + (p.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.2 : ℝ) ^ 2)⁻¹) :=
      summable_inv_one_add_sq_int.mul_of_nonneg summable_inv_one_add_sq_int
        (fun _ => by positivity) (fun _ => by positivity)
    let eZ : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
      { toFun := fun n => (n 0, n 1), invFun := fun p => ![p.1, p.2]
        left_inv := fun n => by funext i; fin_cases i <;> rfl, right_inv := fun _ => rfl }
    have hsum_p : Summable (fun p : ℤ × ℤ => (𝓕 f) (t + shift2 b ![p.1, p.2])) := by
      refine Summable.of_norm_bounded (g := fun p : ℤ × ℤ =>
        C * (((1 : ℝ) + (p.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.2 : ℝ) ^ 2)⁻¹))
        (hsum_prod.mul_left C) fun p => ?_
      have hev : (𝓕 f) (t + shift2 b ![p.1, p.2]) = g (WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]) :=
        (hg_eval ![p.1, p.2]).symm
      rw [hev]
      calc ‖g (WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])‖
          ≤ C / ((1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2)) := hd (p.1 : ℝ) (p.2 : ℝ)
        _ = C * (((1 : ℝ) + (p.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.2 : ℝ) ^ 2)⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]
    have hcomp := hsum_p.comp_injective eZ.injective
    refine hcomp.congr fun n => ?_
    change (𝓕 f) (t + shift2 b ![n 0, n 1]) = (𝓕 f) (t + shift2 b n)
    have hnn : ![n 0, n 1] = n := by funext i; fin_cases i <;> rfl
    rw [hnn]
  have heq_tsum : (∑' n : Fin 2 → ℤ, (𝓕 f) (t + shift2 b n)) =
      ((covol2 b)⁻¹ : ℂ) * ∑' m : Fin 2 → ℤ,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t, shift2 (dualBasis2 b) m⟫_ℝ : ℂ)) *
          f (shift2 (dualBasis2 b) m) := by
    calc
      (∑' n : Fin 2 → ℤ, (𝓕 f) (t + shift2 b n))
          = ∑' n : Fin 2 → ℤ, g (WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)]) := by
            exact tsum_congr fun n => (hg_eval n).symm
      _ = ∑' m : Fin 2 → ℤ, (𝓕 g) (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]) :=
            poisson_summation_Z2 g
      _ = ∑' m : Fin 2 → ℤ, ((covol2 b)⁻¹ : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (⟪t, shift2 (dualBasis2 b) m⟫_ℝ : ℂ)) *
              f (-shift2 (dualBasis2 b) m)) := by
            exact tsum_congr fun m => hFg_eval m
      _ = ((covol2 b)⁻¹ : ℂ) * ∑' m : Fin 2 → ℤ,
            Complex.exp (2 * Real.pi * Complex.I * (⟪t, shift2 (dualBasis2 b) m⟫_ℝ : ℂ)) *
              f (-shift2 (dualBasis2 b) m) := tsum_mul_left
      _ = ((covol2 b)⁻¹ : ℂ) * ∑' m : Fin 2 → ℤ,
            Complex.exp (-2 * Real.pi * Complex.I * (⟪t, shift2 (dualBasis2 b) m⟫_ℝ : ℂ)) *
              f (shift2 (dualBasis2 b) m) := by
            congr 1
            rw [← Equiv.tsum_eq (Equiv.neg (Fin 2 → ℤ))]
            refine tsum_congr fun m => ?_
            have hneg : shift2 (dualBasis2 b) (-m) = -shift2 (dualBasis2 b) m := by
              simp [shift2]; abel
            rw [Equiv.neg_apply, hneg, neg_neg, inner_neg_right]
            push_cast; ring_nf
  rw [← heq_tsum]
  exact hsum_g.hasSum

/-! ### Lagrange–Gauss Reduced Basis in 2D -/

/-- A full-rank 2D lattice is discrete: only finitely many integer coordinates lie in any ball. -/
theorem shift2_finite_ball {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) (R : ℝ) :
    {n : Fin 2 → ℤ | ‖shift2 b n‖ ≤ R}.Finite := by
  let d := dualBasis2 b
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 R * max ‖d 0‖ ‖d 1‖ + 1)
  let B : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine B.finite_toSet.subset fun n hn => ?_
  change ‖shift2 b n‖ ≤ R at hn
  change n ∈ B
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hinner : |(n i : ℝ)| ≤ ‖shift2 b n‖ * ‖d i‖ := by
    have h1 : ⟪shift2 b n, d i⟫_ℝ = (n i : ℝ) := by
      unfold shift2
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, d, dualBasis2_inner hb]
      fin_cases i <;> simp
    rw [← h1]
    exact abs_real_inner_le_norm _ _
  have hle : |(n i : ℝ)| ≤ (N : ℝ) := by
    have hd_le : ‖d i‖ ≤ max ‖d 0‖ ‖d 1‖ := by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hR : ‖shift2 b n‖ ≤ max 0 R := hn.trans (le_max_right 0 R)
    have hmul : ‖shift2 b n‖ * ‖d i‖ ≤ max 0 R * max ‖d 0‖ ‖d 1‖ :=
      mul_le_mul hR hd_le (norm_nonneg _) (le_max_left 0 R)
    linarith
  exact ⟨(Int.cast_le (R := ℝ)).mp (by rw [Int.cast_neg, Int.cast_natCast]; exact (abs_le.mp hle).1),
    (Int.cast_le (R := ℝ)).mp (by rw [Int.cast_natCast]; exact (abs_le.mp hle).2)⟩

/-- **Lagrange–Gauss 2D reduced basis**: every full-rank planar lattice has a basis `(a, b)`
with `a` shortest, `‖a‖ ≤ ‖b‖`, and `0 ≤ ⟪a, b⟫ ≤ ‖a‖² / 2`. -/
theorem exists_reduced_basis2 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    ∃ b' : Fin 2 → E2,
      LinearIndependent ℝ b' ∧
      Set.range (shift2 b') = Set.range (shift2 b) ∧
      covol2 b' = covol2 b ∧
      ‖b' 0‖ ≤ ‖b' 1‖ ∧
      0 ≤ ⟪b' 0, b' 1⟫_ℝ ∧
      ⟪b' 0, b' 1⟫_ℝ ≤ ‖b' 0‖ ^ 2 / 2 ∧
      ∀ n : Fin 2 → ℤ, n ≠ 0 → ‖b' 0‖ ≤ ‖shift2 b' n‖ := by
  -- Step 1: pick a shortest nonzero lattice vector `v₀ = shift2 b n₀`.
  let R : ℝ := ‖b 0‖ + 1
  let S : Finset (Fin 2 → ℤ) := ((shift2_finite_ball hb R).toFinset).filter (· ≠ 0)
  have hS_ne : S.Nonempty := by
    refine ⟨![1, 0], Finset.mem_filter.mpr ⟨(shift2_finite_ball hb R).mem_toFinset.mpr ?_, ?_⟩⟩
    · change ‖shift2 b ![1, 0]‖ ≤ R
      have : shift2 b ![1, 0] = b 0 := by simp [shift2]
      rw [this]; linarith
    · intro h; have := congrFun h 0; norm_num at this
  obtain ⟨n0, hn0_mem, hn0_min⟩ := S.exists_min_image (fun n => ‖shift2 b n‖) hS_ne
  have hn0_ne : n0 ≠ 0 := (Finset.mem_filter.mp hn0_mem).2
  have hn0_le_R : ‖shift2 b n0‖ ≤ R := (shift2_finite_ball hb R).mem_toFinset.mp (Finset.mem_filter.mp hn0_mem).1
  have hmin_all : ∀ n : Fin 2 → ℤ, n ≠ 0 → ‖shift2 b n0‖ ≤ ‖shift2 b n‖ := by
    intro n hn
    by_cases hle : ‖shift2 b n‖ ≤ R
    · exact hn0_min n (Finset.mem_filter.mpr ⟨(shift2_finite_ball hb R).mem_toFinset.mpr hle, hn⟩)
    · push Not at hle; linarith
  -- Step 2: `n0` is primitive: `gcd (n0 0) (n0 1) = 1`.
  let g : ℕ := Int.gcd (n0 0) (n0 1)
  have hg_pos : 0 < g := by
    by_contra hg0
    have h0 : g = 0 := Nat.eq_zero_of_not_pos hg0
    have h1 := Int.gcd_eq_zero_iff.mp h0
    exact hn0_ne (by funext i; fin_cases i <;> [exact h1.1; exact h1.2])
  have hg_eq1 : g = 1 := by
    by_contra hgne
    have hgt1 : 1 < g := by omega
    obtain ⟨k0, hk0⟩ := Int.gcd_dvd_left (a := n0 0) (b := n0 1)
    obtain ⟨k1, hk1⟩ := Int.gcd_dvd_right (a := n0 0) (b := n0 1)
    let k : Fin 2 → ℤ := ![k0, k1]
    have hk_ne : k ≠ 0 := by
      intro h0
      have h00 : k0 = 0 := congrFun h0 0
      have h01 : k1 = 0 := congrFun h0 1
      rw [h00, mul_zero] at hk0; rw [h01, mul_zero] at hk1
      exact hn0_ne (by funext i; fin_cases i <;> [exact hk0; exact hk1])
    have hscale : shift2 b n0 = (g : ℝ) • shift2 b k := by
      have hk0' : n0 0 = (g : ℤ) * k0 := hk0
      have hk1' : n0 1 = (g : ℤ) * k1 := hk1
      unfold shift2
      change (n0 0 : ℝ) • b 0 + (n0 1 : ℝ) • b 1 = (g : ℝ) • ((k0 : ℝ) • b 0 + (k1 : ℝ) • b 1)
      rw [hk0', hk1']; push_cast; module
    have hnorm_lt : ‖shift2 b k‖ < ‖shift2 b n0‖ := by
      rw [hscale, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hk_pos : 0 < ‖shift2 b k‖ := by
        refine norm_pos_iff.mpr fun h0 => hk_ne ?_
        have hlin := Fintype.linearIndependent_iff.mp hb (fun i => (k i : ℝ))
          (by simpa [shift2, Fin.sum_univ_two] using h0)
        funext i; exact_mod_cast hlin i
      have hg_gt : (1 : ℝ) < (g : ℝ) := by exact_mod_cast hgt1
      nlinarith
    linarith [hmin_all k hk_ne]
  -- Step 3: Bézout completion to a unimodular integer basis `(v0, v1)`.
  let u0 : ℤ := Int.gcdA (n0 0) (n0 1)
  let u1 : ℤ := Int.gcdB (n0 0) (n0 1)
  have hbez : n0 0 * u0 + n0 1 * u1 = 1 := by
    have h := Int.gcd_eq_gcd_ab (n0 0) (n0 1)
    change (g : ℤ) = n0 0 * u0 + n0 1 * u1 at h
    rw [hg_eq1] at h; exact h.symm
  -- Matrix `[[n0 0, n0 1], [-u1, u0]]` has determinant `n0 0 * u0 + n0 1 * u1 = 1`!
  let v0 : E2 := shift2 b n0
  let v1_raw : E2 := shift2 b ![-u1, u0]
  have hv0_pos : 0 < ‖v0‖ := by
    refine norm_pos_iff.mpr fun h0 => hn0_ne ?_
    have hlin := Fintype.linearIndependent_iff.mp hb (fun i => (n0 i : ℝ))
      (by simpa [v0, shift2, Fin.sum_univ_two] using h0)
    funext i; exact_mod_cast hlin i
  -- Step 4: size-reduce `v1` modulo `v0` and fix sign of inner product.
  let q : ℤ := round (⟪v0, v1_raw⟫_ℝ / ‖v0‖ ^ 2)
  let v1_red : E2 := v1_raw - (q : ℝ) • v0
  let sgn : ℤ := if 0 ≤ ⟪v0, v1_red⟫_ℝ then 1 else -1
  let b' : Fin 2 → E2 := ![v0, (sgn : ℝ) • v1_red]
  have hrange : Set.range (shift2 b') = Set.range (shift2 b) := by
    have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split <;> norm_num
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      let c0 : ℤ := m 0 * n0 0 + m 1 * sgn * (-u1 - q * n0 0)
      let c1 : ℤ := m 0 * n0 1 + m 1 * sgn * (u0 - q * n0 1)
      refine ⟨![c0, c1], ?_⟩
      simp only [shift2, b', v0, v1_red, v1_raw, c0, c1, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; module
    · rintro ⟨m, rfl⟩
      -- Inverse of `[[n0 0, -u1], [n0 1, u0]]` is `[[u0, u1], [-n0 1, n0 0]]`
      let a0 : ℤ := u0 * m 0 + u1 * m 1
      let a1 : ℤ := -n0 1 * m 0 + n0 0 * m 1
      refine ⟨![a0 + q * a1, sgn * a1], ?_⟩
      simp only [shift2, b', v0, v1_red, v1_raw, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hre0 : ((a0 + q * a1 : ℤ) : ℝ) * (n0 0 : ℝ) + ((sgn * a1 : ℤ) : ℝ) * (sgn : ℝ) *
          ((-u1 : ℤ) - (q : ℝ) * (n0 0 : ℝ)) = (m 0 : ℝ) := by
        have hbezR : (n0 0 : ℝ) * (u0 : ℝ) + (n0 1 : ℝ) * (u1 : ℝ) = 1 := by exact_mod_cast hbez
        have hsR : (sgn : ℝ) * (sgn : ℝ) = 1 := by exact_mod_cast hsgn_sq
        dsimp only [a0, a1]; push_cast
        linear_combination (m 0 : ℝ) * hbezR +
          (-(n0 1 : ℝ) * (m 0 : ℝ) + (n0 0 : ℝ) * (m 1 : ℝ)) * (-(u1 : ℝ) - (q : ℝ) * (n0 0 : ℝ)) * hsR
      have hre1 : ((a0 + q * a1 : ℤ) : ℝ) * (n0 1 : ℝ) + ((sgn * a1 : ℤ) : ℝ) * (sgn : ℝ) *
          ((u0 : ℤ) - (q : ℝ) * (n0 1 : ℝ)) = (m 1 : ℝ) := by
        have hbezR : (n0 0 : ℝ) * (u0 : ℝ) + (n0 1 : ℝ) * (u1 : ℝ) = 1 := by exact_mod_cast hbez
        have hsR : (sgn : ℝ) * (sgn : ℝ) = 1 := by exact_mod_cast hsgn_sq
        dsimp only [a0, a1]; push_cast
        linear_combination (m 1 : ℝ) * hbezR +
          (-(n0 1 : ℝ) * (m 0 : ℝ) + (n0 0 : ℝ) * (m 1 : ℝ)) * ((u0 : ℝ) - (q : ℝ) * (n0 1 : ℝ)) * hsR
      calc ((a0 + q * a1 : ℤ) : ℝ) • ((n0 0 : ℝ) • b 0 + (n0 1 : ℝ) • b 1) +
            ((sgn * a1 : ℤ) : ℝ) • ((sgn : ℝ) • (((-u1 : ℤ) : ℝ) • b 0 + (u0 : ℝ) • b 1 -
              (q : ℝ) • ((n0 0 : ℝ) • b 0 + (n0 1 : ℝ) • b 1)))
          = (((a0 + q * a1 : ℤ) : ℝ) * (n0 0 : ℝ) + ((sgn * a1 : ℤ) : ℝ) * (sgn : ℝ) *
              ((-u1 : ℤ) - (q : ℝ) * (n0 0 : ℝ))) • b 0 +
            (((a0 + q * a1 : ℤ) : ℝ) * (n0 1 : ℝ) + ((sgn * a1 : ℤ) : ℝ) * (sgn : ℝ) *
              ((u0 : ℤ) - (q : ℝ) * (n0 1 : ℝ))) • b 1 := by module
        _ = (m 0 : ℝ) • b 0 + (m 1 : ℝ) • b 1 := by rw [hre0, hre1]
  have hdet_eq : det2 b' = (sgn : ℝ) * det2 b := by
    have hbezR : (n0 0 : ℝ) * (u0 : ℝ) + (n0 1 : ℝ) * (u1 : ℝ) = 1 := by exact_mod_cast hbez
    unfold det2; simp only [b', v0, v1_red, v1_raw, shift2, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; linear_combination (sgn : ℝ) * (b 0 0 * b 1 1 - b 0 1 * b 1 0) * hbezR
  have hcov : covol2 b' = covol2 b := by
    rw [covol2_eq_abs_det2, covol2_eq_abs_det2, hdet_eq, abs_mul]
    have habs : |(sgn : ℝ)| = 1 := by dsimp [sgn]; split <;> norm_num
    rw [habs, one_mul]
  have hlin : LinearIndependent ℝ b' := by
    apply linIndep_of_det2_ne_zero
    rw [hdet_eq]
    have hsne : (sgn : ℝ) ≠ 0 := by dsimp [sgn]; split <;> norm_num
    exact mul_ne_zero hsne (det2_ne_zero_of_linIndep hb)
  have hinner_abs : |⟪v0, v1_red⟫_ℝ| ≤ ‖v0‖ ^ 2 / 2 := by
    have hq : |⟪v0, v1_raw⟫_ℝ / ‖v0‖ ^ 2 - (q : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have heq : ⟪v0, v1_red⟫_ℝ = ‖v0‖ ^ 2 * (⟪v0, v1_raw⟫_ℝ / ‖v0‖ ^ 2 - (q : ℝ)) := by
      simp only [v1_red, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hv0_pos.ne']
    rw [heq, abs_mul, abs_of_pos (sq_pos_of_pos hv0_pos)]
    nlinarith [sq_pos_of_pos hv0_pos]
  have hinner_nonneg : 0 ≤ ⟪b' 0, b' 1⟫_ℝ := by
    change 0 ≤ ⟪v0, (sgn : ℝ) • v1_red⟫_ℝ
    rw [inner_smul_right]
    dsimp only [sgn]; split
    · rename_i hp; simpa using hp
    · rename_i hn; push Not at hn; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; linarith
  have hinner_le : ⟪b' 0, b' 1⟫_ℝ ≤ ‖b' 0‖ ^ 2 / 2 := by
    change ⟪v0, (sgn : ℝ) • v1_red⟫_ℝ ≤ ‖v0‖ ^ 2 / 2
    rw [inner_smul_right]
    have habs : |(sgn : ℝ) * ⟪v0, v1_red⟫_ℝ| = |⟪v0, v1_red⟫_ℝ| := by
      rw [abs_mul]; have : |(sgn : ℝ)| = 1 := by dsimp [sgn]; split <;> norm_num
      rw [this, one_mul]
    linarith [le_abs_self ((sgn : ℝ) * ⟪v0, v1_red⟫_ℝ), habs]
  have hmin' : ∀ n : Fin 2 → ℤ, n ≠ 0 → ‖b' 0‖ ≤ ‖shift2 b' n‖ := by
    intro n hn
    have hmem : shift2 b' n ∈ Set.range (shift2 b) := by rw [← hrange]; exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0] at hm
      have h0 : shift2 b' n = 0 := by simpa [shift2] using hm.symm
      have hlin' := Fintype.linearIndependent_iff.mp hlin (fun i => (n i : ℝ))
        (by simpa [shift2, Fin.sum_univ_two] using h0)
      exact hn (by funext i; exact_mod_cast hlin' i)
    rw [← hm]
    exact hmin_all m hm_ne
  refine ⟨b', hlin, hrange, hcov, ?_, hinner_nonneg, hinner_le, hmin'⟩
  have h1 : shift2 b' ![0, 1] = b' 1 := by simp [shift2]
  rw [← h1]
  exact hmin' ![0, 1] (fun h => by have := congrFun h 1; norm_num at this)

/-! ### Elementary Covolume Bound `α` and Triangular Equality -/

theorem lattice2_covol_ge_alpha {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    (hmin : ∀ n : Fin 2 → ℤ, n ≠ 0 → 1 ≤ ‖shift2 b n‖) :
    alpha ≤ covol2 b := by
  obtain ⟨b', hb', hrange, hcov, hle, h0, hhalf, hmin'⟩ := exists_reduced_basis2 hb
  have hge1 : 1 ≤ ‖b' 0‖ := by
    have hmem : b' 0 ∈ Set.range (shift2 b) := by
      rw [← hrange]; exact ⟨![1, 0], by simp [shift2]⟩
    obtain ⟨n, hn⟩ := hmem
    have hn_ne : n ≠ 0 := by
      intro h; rw [h] at hn; simp [shift2] at hn
      have hlin := Fintype.linearIndependent_iff.mp hb' ![1, 0] (by simp [Fin.sum_univ_two, hn.symm])
      have := hlin 0; norm_num at this
    rw [← hn]; exact hmin n hn_ne
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ covol2 b ^ 2 := by
    rw [← hcov, covol2_eq_abs_det2, sq_abs, det2_sq_eq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h1 : ‖b' 0‖ ^ 2 ≤ ‖b' 1‖ ^ 2 := by nlinarith [norm_nonneg (b' 0), norm_nonneg (b' 1)]
    have h2 : ⟪b' 0, b' 1⟫_ℝ ^ 2 ≤ ‖b' 0‖ ^ 4 / 4 := by nlinarith
    have h4 : (1 : ℝ) ≤ ‖b' 0‖ ^ 4 := by
      have hsq1 : (1 : ℝ) ≤ ‖b' 0‖ ^ 2 := by nlinarith
      nlinarith
    nlinarith
  unfold alpha
  nlinarith [covol2_pos_of_linIndep hb, show (0 : ℝ) < Real.sqrt 3 / 2 by positivity]

theorem lattice2_covol_eq_alpha_triangular {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    (hmin : ∀ n : Fin 2 → ℤ, n ≠ 0 → 1 ≤ ‖shift2 b n‖)
    (heq : covol2 b = alpha) :
    ∃ b' : Fin 2 → E2,
      IsTriangularLattice2 b' 1 ∧ Set.range (shift2 b') = Set.range (shift2 b) := by
  obtain ⟨r, hr, hrange, hcov, hle, h0, hhalf, _⟩ := exists_reduced_basis2 hb
  have hge1 : 1 ≤ ‖r 0‖ := by
    have hmem : r 0 ∈ Set.range (shift2 b) := by
      rw [← hrange]; exact ⟨![1, 0], by simp [shift2]⟩
    obtain ⟨n, hn⟩ := hmem
    have hn_ne : n ≠ 0 := by
      intro h; rw [h] at hn; simp [shift2] at hn
      have hlin := Fintype.linearIndependent_iff.mp hr ![1, 0] (by simp [Fin.sum_univ_two, hn.symm])
      have := hlin 0; norm_num at this
    rw [← hn]; exact hmin n hn_ne
  have hdet_sq : ‖r 0‖ ^ 2 * ‖r 1‖ ^ 2 - ⟪r 0, r 1⟫_ℝ ^ 2 = 3 / 4 := by
    rw [← det2_sq_eq, ← sq_abs, ← covol2_eq_abs_det2, hcov, heq]
    unfold alpha; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr0 : ‖r 0‖ = 1 := by
    have h1 : ‖r 0‖ ^ 2 ≤ ‖r 1‖ ^ 2 := by nlinarith [norm_nonneg (r 0), norm_nonneg (r 1)]
    have h2 : ⟪r 0, r 1⟫_ℝ ^ 2 ≤ ‖r 0‖ ^ 4 / 4 := by nlinarith
    have h4 : ‖r 0‖ ^ 4 ≤ 1 := by nlinarith
    have hsq1 : 1 ≤ ‖r 0‖ ^ 2 := by nlinarith
    have hsq_eq : ‖r 0‖ ^ 2 = 1 := by nlinarith
    nlinarith [norm_nonneg (r 0)]
  have hr1 : ‖r 1‖ = 1 := by
    rw [hr0] at hdet_sq hhalf
    have h2 : ⟪r 0, r 1⟫_ℝ ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [norm_nonneg (r 1)]
  have hrin : ⟪r 0, r 1⟫_ℝ = 1 / 2 := by
    rw [hr0, hr1] at hdet_sq
    rw [hr0] at hhalf
    nlinarith
  refine ⟨![r 0, -(r 1)], ⟨by norm_num, hr0, by simp [hr1], by simp [inner_neg_right, hrin]⟩, ?_⟩
  rw [← hrange]
  ext x; constructor
  · rintro ⟨n, rfl⟩; exact ⟨![n 0, -n 1], by simp [shift2]⟩
  · rintro ⟨n, rfl⟩; exact ⟨![n 0, -n 1], by simp [shift2]⟩

/-! ### Section 7.1: Covering Radius Bound, Equality, Cubic Exclusion, Irrationality -/

/-- Exact circumcenter identity for a triangle `(0, a, b)` in `ℝ²`:
for `x = s • a + t • b`, `(1 - s - t) ‖x‖² + s ‖x - a‖² + t ‖x - b‖² = ‖z‖² - ‖x - z‖²`,
where `z` is the circumcenter solving `2 ⟪z, a⟫ = ‖a‖²`, `2 ⟪z, b⟫ = ‖b‖²`. -/
private theorem triangle_circumcenter_identity (a b z : E2) (s t : ℝ)
    (hza : 2 * ⟪z, a⟫_ℝ = ‖a‖ ^ 2) (hzb : 2 * ⟪z, b⟫_ℝ = ‖b‖ ^ 2) :
    let x := s • a + t • b
    (1 - s - t) * ‖x‖ ^ 2 + s * ‖x - a‖ ^ 2 + t * ‖x - b‖ ^ 2 = ‖z‖ ^ 2 - ‖x - z‖ ^ 2 := by
  intro x
  have h1 : ‖x - a‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, a⟫_ℝ + ‖a‖ ^ 2 := norm_sub_sq_real x a
  have h2 : ‖x - b‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real x b
  have h3 : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real x z
  have hxz : 2 * ⟪x, z⟫_ℝ = s * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
    simp only [x, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm z a, real_inner_comm z b]
    linear_combination s * hza + t * hzb
  have hxx : ‖x‖ ^ 2 = s * ⟪x, a⟫_ℝ + t * ⟪x, b⟫_ℝ := by
    conv_lhs => rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; change s • a + t • b
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  linear_combination 2 * hxx + s * h1 + t * h2 + h3 - hxz

/-- Explicit circumcenter of `(0, a, b)` for linearly independent `a, b` with squared circumradius
`(q + p² u)(q + (1 - p)² u) / (4 q)` where `u = ‖a‖²`, `p = ⟪a, b⟫ / u`, `q = covol² / u`. -/
private theorem exists_circumcenter2 {a b : E2} (hdet : det2 ![a, b] ≠ 0) :
    ∃ z : E2, 2 * ⟪z, a⟫_ℝ = ‖a‖ ^ 2 ∧ 2 * ⟪z, b⟫_ℝ = ‖b‖ ^ 2 ∧
      ‖z‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖b - a‖ ^ 2 / (4 * det2 ![a, b] ^ 2) := by
  let D : ℝ := det2 ![a, b]
  let A : ℝ := ‖a‖ ^ 2
  let B : ℝ := ‖b‖ ^ 2
  let d := dualBasis2 ![a, b]
  have hlin : LinearIndependent ℝ ![a, b] := linIndep_of_det2_ne_zero hdet
  let z : E2 := (A / 2) • d 0 + (B / 2) • d 1
  have hza : 2 * ⟪z, a⟫_ℝ = A := by
    simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm a (d 0), real_inner_comm a (d 1)]
    have h0 : ⟪a, d 0⟫_ℝ = 1 := by simpa [d] using dualBasis2_inner hlin 0 0
    have h1 : ⟪a, d 1⟫_ℝ = 0 := by simpa [d] using dualBasis2_inner hlin 0 1
    rw [h0, h1]; ring
  have hzb : 2 * ⟪z, b⟫_ℝ = B := by
    simp only [z, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm b (d 0), real_inner_comm b (d 1)]
    have h0 : ⟪b, d 0⟫_ℝ = 0 := by simpa [d] using dualBasis2_inner hlin 1 0
    have h1 : ⟪b, d 1⟫_ℝ = 1 := by simpa [d] using dualBasis2_inner hlin 1 1
    rw [h0, h1]; ring
  have hz_sq : ‖z‖ ^ 2 = A * B * ‖b - a‖ ^ 2 / (4 * D ^ 2) := by
    have hba : ‖b - a‖ ^ 2 = B - 2 * ⟪a, b⟫_ℝ + A := by
      rw [norm_sub_sq_real, real_inner_comm a b]
    rw [hba]
    have hD2 : D ^ 2 = A * B - ⟪a, b⟫_ℝ ^ 2 := by
      simpa [D, A, B] using det2_sq_eq ![a, b]
    have hd0 : ‖d 0‖ ^ 2 = B / D ^ 2 := by
      simp [d, dualBasis2, D, B, norm_sq_e2]; field_simp [hdet]; ring
    have hd1 : ‖d 1‖ ^ 2 = A / D ^ 2 := by
      simp [d, dualBasis2, D, A, norm_sq_e2]; field_simp [hdet]; ring
    have hd01 : ⟪d 0, d 1⟫_ℝ = -⟪a, b⟫_ℝ / D ^ 2 := by
      simp [d, dualBasis2, D, inner_e2]; field_simp [hdet]
    have hz_exp : ‖z‖ ^ 2 = (A / 2) ^ 2 * ‖d 0‖ ^ 2 + 2 * (A / 2) * (B / 2) * ⟪d 0, d 1⟫_ℝ +
        (B / 2) ^ 2 * ‖d 1‖ ^ 2 := by
      simp only [z, norm_add_sq_real, norm_smul, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hz_exp, hd0, hd1, hd01]
    field_simp [hdet]; ring
  exact ⟨z, hza, hzb, hz_sq⟩

/-- Core algebraic inequality of Section 7.1: for a reduced basis `(a, b)` with `‖a‖ ≥ 1`,
`covol = δ ≤ δ_*`, `c = √(1 - δ²)`, the squared circumradius is `≤ 1 / (2(1 + c))`,
with equality iff `‖a‖ = 1`, `‖b‖ = 1`, `⟪a, b⟫ = c`. -/
private theorem circumradius_sq_le_7_1 {u p δ : ℝ}
    (hu1 : 1 ≤ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hbu : u ≤ δ ^ 2 / u + p ^ 2 * u) :
    let q := δ ^ 2 / u
    let c := Real.sqrt (1 - δ ^ 2)
    (q + p ^ 2 * u) * (q + (1 - p) ^ 2 * u) / (4 * q) ≤ 1 / (2 * (1 + c)) ∧
    ((q + p ^ 2 * u) * (q + (1 - p) ^ 2 * u) / (4 * q) = 1 / (2 * (1 + c)) →
      u = 1 ∧ p = c) := by
  intro q c
  have hu_pos : 0 < u := by linarith
  have hq_pos : 0 < q := div_pos (sq_pos_of_pos hδ0) hu_pos
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hc_sq : c ^ 2 = 1 - δ ^ 2 := Real.sq_sqrt (by nlinarith)
  -- First show `q ≤ u * (1 - p ^ 2)`? No, `hbu` says `u - q ≤ p ^ 2 * u`, so `p₀ := √(1 - δ²/u²) ≤ p`.
  -- Check `δ² / u² ≤ 1` since `δ < 1 ≤ u`!
  have hδu : δ ^ 2 < u ^ 2 := by nlinarith
  let p0 : ℝ := Real.sqrt (1 - δ ^ 2 / u ^ 2)
  have hp0_pos : 0 < p0 := Real.sqrt_pos.mpr (by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hu_pos)]; exact hδu)
  have hp0_sq : p0 ^ 2 = 1 - δ ^ 2 / u ^ 2 := Real.sq_sqrt (by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hu_pos)]; exact hδu.le)
  have hp0_le_p : p0 ≤ p := by
    have hsq : p0 ^ 2 ≤ p ^ 2 := by
      rw [hp0_sq]
      have h1 : u ^ 2 ≤ δ ^ 2 + p ^ 2 * u ^ 2 := by
        have := mul_le_mul_of_nonneg_right hbu hu_pos.le
        field_simp [hu_pos.ne'] at this; linarith
      have h2 : 1 ≤ δ ^ 2 / u ^ 2 + p ^ 2 := by
        have := div_le_div_of_nonneg_right h1 (sq_nonneg u)
        rw [div_self (sq_pos_of_pos hu_pos).ne', add_div,
          mul_div_cancel_right₀ _ (sq_pos_of_pos hu_pos).ne'] at this
        exact this
      linarith only [h2]
    nlinarith only [hsq, hp0_pos, hp0]
  have hp0_le_half : p0 ≤ 1 / 2 := hp0_le_p.trans hp1
  let t : ℝ := p * (1 - p)
  let t0 : ℝ := p0 * (1 - p0)
  have ht_id : (q + p ^ 2 * u) * (q + (1 - p) ^ 2 * u) = (q - u * t) ^ 2 + q * u := by
    dsimp only [t]; ring
  have ht0_id : (q + p0 ^ 2 * u) * (q + (1 - p0) ^ 2 * u) = (q - u * t0) ^ 2 + q * u := by
    dsimp only [t0]; ring
  have hq_ge34 : (3 / 4 : ℝ) ≤ δ ^ 2 / u ^ 2 := by
    have hp0_sq_le : p0 ^ 2 ≤ 1 / 4 := by nlinarith only [hp0_pos, hp0_le_half]
    linarith only [hp0_sq, hp0_sq_le]
  have hq_ge : (3 / 4 : ℝ) * u ≤ q := by
    have h1 : (3 / 4 : ℝ) * u ^ 2 ≤ δ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hu_pos)).mp hq_ge34
    dsimp only [q]; rw [le_div_iff₀ hu_pos]; nlinarith only [h1]
  have ht_le_quarter : t ≤ 1 / 4 := by dsimp only [t]; nlinarith only [sq_nonneg (p - 1 / 2)]
  have ht0_le_t : t0 ≤ t := by
    dsimp only [t, t0]
    have hdiff : p * (1 - p) - p0 * (1 - p0) = (p - p0) * (1 - p - p0) := by ring
    nlinarith only [hdiff, hp0_le_p, hp1, hp0_le_half]
  have hqt_pos : 0 < q - u * t := by nlinarith only [hq_ge, ht_le_quarter, hu_pos]
  have hqt0_pos : 0 < q - u * t0 := by nlinarith only [hq_ge, ht_le_quarter, ht0_le_t, hu_pos]
  have hstep1 : (q + p ^ 2 * u) * (q + (1 - p) ^ 2 * u) / (4 * q) ≤
      (q + p0 ^ 2 * u) * (q + (1 - p0) ^ 2 * u) / (4 * q) := by
    rw [ht_id, ht0_id]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hle_diff : q - u * t ≤ q - u * t0 := by nlinarith only [ht0_le_t, hu_pos]
    nlinarith only [hle_diff, hqt_pos, hqt0_pos]
  have hstep2_eq : (q + p0 ^ 2 * u) * (q + (1 - p0) ^ 2 * u) / (4 * q) = u / (2 * (1 + p0)) := by
    have h1 : q + p0 ^ 2 * u = u := by
      dsimp only [q]; rw [hp0_sq]; field_simp [hu_pos.ne']; ring
    have h2 : q + (1 - p0) ^ 2 * u = 2 * u * (1 - p0) := by
      have : q + (1 - p0) ^ 2 * u = (q + p0 ^ 2 * u) + u - 2 * p0 * u := by ring
      rw [this, h1]; ring
    have h3 : (1 - p0) * (1 + p0) = δ ^ 2 / u ^ 2 := by
      have : (1 - p0) * (1 + p0) = 1 - p0 ^ 2 := by ring
      rw [this, hp0_sq]; ring
    rw [h1, h2]
    dsimp only [q]
    have h1p0 : 1 + p0 ≠ 0 := by linarith only [hp0_pos]
    field_simp [hu_pos.ne', hδ0.ne', h1p0]
    have h3u : (1 - p0) * (1 + p0) * u ^ 2 = δ ^ 2 := by
      have := congrArg (· * u ^ 2) h3; field_simp [hu_pos.ne'] at this; linarith only [this]
    linear_combination 4 * h3u
  have h3u2 : 3 * u ^ 2 ≤ 4 * (1 - c ^ 2) := by
    have h2 : (3 / 4 : ℝ) * u ^ 2 ≤ δ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hu_pos)).mp hq_ge34
    linarith only [h2, hc_sq]
  have hc_le_half : c ≤ 1 / 2 := by
    have hsq1 : (1 : ℝ) ≤ u ^ 2 := by nlinarith only [hu1]
    have hcsq : c ^ 2 ≤ 1 / 4 := by nlinarith only [h3u2, hsq1]
    nlinarith only [hcsq, hc_pos]
  let s : ℝ := u * p0
  have hs_pos : 0 < s := mul_pos hu_pos hp0_pos
  have hs_sq : s ^ 2 = u ^ 2 - (1 - c ^ 2) := by
    dsimp only [s]; rw [mul_pow, hp0_sq]; field_simp [hu_pos.ne']; linarith only [hc_sq]
  have hbrack : 0 ≤ (1 - c) * (1 + u + u ^ 2) - (1 + c) * u ^ 3 := by
    have h1 : 3 * (1 + c) * u ^ 3 ≤ 4 * (1 - c) * (1 + c) ^ 2 * u := by
      have hmul := mul_le_mul_of_nonneg_left h3u2 (show 0 ≤ (1 + c) * u by positivity)
      linarith only [hmul]
    have h2 : 4 * (1 + c) ^ 2 ≤ 9 := by nlinarith only [hc_pos, hc_le_half]
    have h3 : 4 * (1 - c) * (1 + c) ^ 2 * u ≤ 9 * (1 - c) * u := by
      have hnon : 0 ≤ (1 - c) * u := by nlinarith only [hc_le_half, hu_pos]
      nlinarith only [h2, hnon]
    have h4 : 0 ≤ 3 * (1 - c) * (u - 1) ^ 2 := by
      have h1c : 0 ≤ 1 - c := by linarith only [hc_le_half]
      exact mul_nonneg (by linarith only [h1c]) (sq_nonneg (u - 1))
    linarith only [h1, h3, h4]
  have hs_ge_rhs : u ^ 2 - u + u ^ 2 * c ≤ s := by
    have hdiff_sq : s ^ 2 - (u ^ 2 - u + u ^ 2 * c) ^ 2 =
        (u - 1) * (1 + c) * ((1 - c) * (1 + u + u ^ 2) - (1 + c) * u ^ 3) := by
      rw [hs_sq]; ring
    have hnon : 0 ≤ s ^ 2 - (u ^ 2 - u + u ^ 2 * c) ^ 2 := by
      rw [hdiff_sq]
      exact mul_nonneg (mul_nonneg (by linarith only [hu1]) (by linarith only [hc_pos])) hbrack
    have hrhs_nonneg : 0 ≤ u ^ 2 - u + u ^ 2 * c := by nlinarith only [hu1, hc_pos]
    nlinarith only [hnon, hs_pos, hrhs_nonneg]
  have hstep2 : u / (2 * (1 + p0)) ≤ 1 / (2 * (1 + c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 2 * u * (u * (1 + c) - (1 + p0)) ≤ 0 := by
      have : u * (u * (1 + c) - (1 + p0)) = (u ^ 2 - u + u ^ 2 * c) - s := by dsimp only [s]; ring
      linarith only [this, hs_ge_rhs]
    nlinarith only [hmul, hu_pos]
  refine ⟨hstep1.trans (hstep2_eq.le.trans hstep2), fun heq => ?_⟩
  have h1_eq : (q + p ^ 2 * u) * (q + (1 - p) ^ 2 * u) / (4 * q) =
      (q + p0 ^ 2 * u) * (q + (1 - p0) ^ 2 * u) / (4 * q) :=
    le_antisymm hstep1 (by rw [heq, hstep2_eq]; exact hstep2)
  have h2_eq : u / (2 * (1 + p0)) = 1 / (2 * (1 + c)) := by
    rw [← hstep2_eq, ← h1_eq, heq]
  have hs_eq : s = u ^ 2 - u + u ^ 2 * c := by
    have hmul := (div_eq_div_iff (by positivity : 2 * (1 + p0) ≠ 0)
      (by positivity : 2 * (1 + c) ≠ 0)).mp h2_eq
    have : u * (2 * (1 + c)) = 2 * (1 + p0) := by linarith only [hmul]
    have hmul2 := congrArg (· * u) this
    dsimp only [s]; linarith only [hmul2]
  have hu_eq1 : u = 1 := by
    by_contra hune
    have hu_gt1 : 1 < u := lt_of_le_of_ne hu1 (Ne.symm hune)
    have hdiff_sq : s ^ 2 - (u ^ 2 - u + u ^ 2 * c) ^ 2 =
        (u - 1) * (1 + c) * ((1 - c) * (1 + u + u ^ 2) - (1 + c) * u ^ 3) := by
      rw [hs_sq]; ring
    have hbrack_pos : 0 < (1 - c) * (1 + u + u ^ 2) - (1 + c) * u ^ 3 := by
      have h1 : 3 * (1 + c) * u ^ 3 ≤ 4 * (1 - c) * (1 + c) ^ 2 * u := by
        have hmul := mul_le_mul_of_nonneg_left h3u2 (show 0 ≤ (1 + c) * u by positivity)
        linarith only [hmul]
      have h2 : 4 * (1 + c) ^ 2 ≤ 9 := by nlinarith only [hc_pos, hc_le_half]
      have h3 : 4 * (1 - c) * (1 + c) ^ 2 * u ≤ 9 * (1 - c) * u := by
        have hnon : 0 ≤ (1 - c) * u := by nlinarith only [hc_le_half, hu_pos]
        nlinarith only [h2, hnon]
      have h4 : 0 < 3 * (1 - c) * (u - 1) ^ 2 := by
        have h1c : 0 < 1 - c := by linarith only [hc_le_half]
        have hu1p : 0 < (u - 1) ^ 2 := sq_pos_of_pos (by linarith only [hu_gt1])
        positivity
      linarith only [h1, h3, h4]
    have hpos_prod : 0 < s ^ 2 - (u ^ 2 - u + u ^ 2 * c) ^ 2 := by
      rw [hdiff_sq]
      exact mul_pos (mul_pos (by linarith only [hu_gt1]) (by linarith only [hc_pos])) hbrack_pos
    rw [hs_eq] at hpos_prod
    linarith only [hpos_prod]
  have ht_eq : t = t0 := by
    rw [ht_id, ht0_id] at h1_eq
    have hsq_eq : (q - u * t) ^ 2 = (q - u * t0) ^ 2 := by
      have := (div_left_inj₀ (by positivity : (4 * q) ≠ 0)).mp h1_eq
      linarith only [this]
    have hlin_eq : q - u * t = q - u * t0 := by nlinarith only [hsq_eq, hqt_pos, hqt0_pos]
    nlinarith only [hlin_eq, hu_pos]
  have hp_eq_p0 : p = p0 := by
    have hdiff : (p - p0) * (1 - p - p0) = 0 := by
      have : t - t0 = (p - p0) * (1 - p - p0) := by dsimp only [t, t0]; ring
      linarith only [this, ht_eq]
    rcases mul_eq_zero.mp hdiff with h0 | h1
    · linarith only [h0]
    · linarith only [h1, hp1, hp0_le_half]
  have hp0_eq_c : p0 = c := by
    have : p0 ^ 2 = c ^ 2 := by rw [hp0_sq, hu_eq1, one_pow, div_one, hc_sq]
    nlinarith only [this, hp0_pos, hc_pos]
  exact ⟨hu_eq1, hp_eq_p0.trans hp0_eq_c⟩

/-- **Section 7.1 inequality (5):** covering radius squared bound `d² ≤ 1 / (2 (1 + c))`. -/
theorem covering_radius_bound_7_1 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    (hmin : ∀ n : Fin 2 → ℤ, n ≠ 0 → 1 ≤ ‖shift2 b n‖)
    (hδ : covol2 b ≤ deltaStar) :
    let c := Real.sqrt (1 - covol2 b ^ 2)
    ∀ x : E2, ∃ n : Fin 2 → ℤ, ‖x - shift2 b n‖ ^ 2 ≤ 1 / (2 * (1 + c)) := by
  intro c x
  obtain ⟨r, hr, hrange, hcov, hle, h0, hhalf, _⟩ := exists_reduced_basis2 hb
  have hge1 : 1 ≤ ‖r 0‖ := by
    have hmem : r 0 ∈ Set.range (shift2 b) := by rw [← hrange]; exact ⟨![1, 0], by simp [shift2]⟩
    obtain ⟨n, hn⟩ := hmem
    have hn_ne : n ≠ 0 := by
      intro h; rw [h] at hn; simp [shift2] at hn
      have hlin := Fintype.linearIndependent_iff.mp hr ![1, 0] (by simp [Fin.sum_univ_two, hn.symm])
      have := hlin 0; norm_num at this
    rw [← hn]; exact hmin n hn_ne
  have hδ_pos : 0 < covol2 b := covol2_pos_of_linIndep hb
  have hδ_lt1 : covol2 b < 1 := by
    refine hδ.trans_lt ?_
    unfold deltaStar
    rw [Real.sqrt_lt' (by norm_num)]
    have h33 : Real.sqrt 33 < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  let u : ℝ := ‖r 0‖ ^ 2
  let p : ℝ := ⟪r 0, r 1⟫_ℝ / u
  have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith
  have hu_pos : 0 < u := by linarith
  have hp0 : 0 ≤ p := div_nonneg h0 hu_pos.le
  have hp1 : p ≤ 1 / 2 := (div_le_iff₀ hu_pos).mpr (by linarith)
  have hbu_eq : ‖r 1‖ ^ 2 = covol2 b ^ 2 / u + p ^ 2 * u := by
    have hdet := det2_sq_eq r
    rw [← sq_abs, ← covol2_eq_abs_det2, hcov] at hdet
    dsimp only [u, p]; field_simp [hu_pos.ne']; linarith
  have hbu : u ≤ covol2 b ^ 2 / u + p ^ 2 * u := by
    rw [← hbu_eq]; dsimp only [u]; nlinarith [norm_nonneg (r 0), norm_nonneg (r 1)]
  have hcirc_le := (circumradius_sq_le_7_1 hu1 hp0 hp1 hδ_pos hδ_lt1 hbu).1
  have hdet_r : det2 ![r 0, r 1] ≠ 0 := by
    have : ![r 0, r 1] = r := by funext i; fin_cases i <;> rfl
    rw [this]; exact det2_ne_zero_of_linIndep hr
  obtain ⟨z, hza, hzb, hz_sq⟩ := exists_circumcenter2 hdet_r
  have hz_le : ‖z‖ ^ 2 ≤ 1 / (2 * (1 + c)) := by
    have h1 : ![r 0, r 1] = r := by funext i; fin_cases i <;> rfl
    rw [h1] at hz_sq
    have hba : ‖r 1 - r 0‖ ^ 2 = covol2 b ^ 2 / u + (1 - p) ^ 2 * u := by
      rw [norm_sub_sq_real, hbu_eq, real_inner_comm (r 0) (r 1)]
      have hin : ⟪r 0, r 1⟫_ℝ = p * u := (div_eq_iff hu_pos.ne').mp rfl
      rw [hin]; dsimp only [u]; ring
    have hdet2_sq : det2 r ^ 2 = covol2 b ^ 2 := by rw [← sq_abs, ← covol2_eq_abs_det2, hcov]
    have hrewrite : ‖z‖ ^ 2 = (covol2 b ^ 2 / u + p ^ 2 * u) *
        (covol2 b ^ 2 / u + (1 - p) ^ 2 * u) / (4 * (covol2 b ^ 2 / u)) := by
      rw [hz_sq, hbu_eq, hba, hdet2_sq]
      change u * _ * _ / _ = _
      field_simp [hu_pos.ne', hδ_pos.ne']
    rw [hrewrite]; exact hcirc_le
  -- Decompose `x` in the reduced basis `r`: `x = α₀ • r 0 + α₁ • r 1`.
  let d := dualBasis2 r
  let α0 : ℝ := ⟪x, d 0⟫_ℝ
  let α1 : ℝ := ⟪x, d 1⟫_ℝ
  let k0 : ℤ := ⌊α0⌋
  let k1 : ℤ := ⌊α1⌋
  let s : ℝ := α0 - (k0 : ℝ)
  let t : ℝ := α1 - (k1 : ℝ)
  have hs0 : 0 ≤ s := Int.fract_nonneg α0
  have hs1 : s < 1 := Int.fract_lt_one α0
  have ht0 : 0 ≤ t := Int.fract_nonneg α1
  have ht1 : t < 1 := Int.fract_lt_one α1
  have hx_decomp : x = α0 • r 0 + α1 • r 1 := by
    have hlin_d := dualBasis2_linIndep hr
    have hinner0 : ⟪x - (α0 • r 0 + α1 • r 1), d 0⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, d, dualBasis2_inner hr]; norm_num; linarith
    have hinner1 : ⟪x - (α0 • r 0 + α1 • r 1), d 1⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, d, dualBasis2_inner hr]; norm_num; linarith
    have hd_det : det2 d ≠ 0 := det2_ne_zero_of_linIndep hlin_d
    let w := x - (α0 • r 0 + α1 • r 1)
    have hw0 : w 0 * d 0 0 + w 1 * d 0 1 = 0 := by simpa [w, inner_e2] using hinner0
    have hw1 : w 0 * d 1 0 + w 1 * d 1 1 = 0 := by simpa [w, inner_e2] using hinner1
    have h0 : w 0 * det2 d = 0 := by unfold det2; linear_combination d 1 1 * hw0 - d 0 1 * hw1
    have h1 : w 1 * det2 d = 0 := by unfold det2; linear_combination -d 1 0 * hw0 + d 0 0 * hw1
    have hw : w = 0 := by
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right hd_det
      · exact (mul_eq_zero.mp h1).resolve_right hd_det
    exact sub_eq_zero.mp hw
  let x' : E2 := s • r 0 + t • r 1
  have hx_shift : x - shift2 r ![k0, k1] = x' := by
    conv_lhs => rw [hx_decomp]
    simp only [shift2, x', s, t, Matrix.cons_val_zero, Matrix.cons_val_one]; module
  -- Case split on lower triangle `s + t ≤ 1` vs upper triangle `s + t > 1`.
  have hex_r : ∃ m : Fin 2 → ℤ, ‖x - shift2 r m‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    by_cases hst : s + t ≤ 1
    · have hid := triangle_circumcenter_identity (r 0) (r 1) z s t hza hzb
      have havg : (1 - s - t) * ‖x'‖ ^ 2 + s * ‖x' - r 0‖ ^ 2 + t * ‖x' - r 1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        dsimp only at hid; linarith [sq_nonneg ‖x' - z‖]
      by_cases hA : ‖x'‖ ^ 2 ≤ ‖z‖ ^ 2
      · exact ⟨![k0, k1], by rw [hx_shift]; exact hA⟩
      · by_cases hB : ‖x' - r 0‖ ^ 2 ≤ ‖z‖ ^ 2
        · refine ⟨![k0 + 1, k1], ?_⟩
          have : x - shift2 r ![k0 + 1, k1] = x' - r 0 := by
            rw [← hx_shift]; simp [shift2]; module
          rw [this]; exact hB
        · refine ⟨![k0, k1 + 1], ?_⟩
          have : x - shift2 r ![k0, k1 + 1] = x' - r 1 := by
            rw [← hx_shift]; simp [shift2]; module
          rw [this]
          push Not at hA hB
          by_contra hC; push Not at hC
          let mval := min (‖x'‖ ^ 2) (min (‖x' - r 0‖ ^ 2) (‖x' - r 1‖ ^ 2))
          have hm : ‖z‖ ^ 2 < mval := lt_min hA (lt_min hB hC)
          have hge : mval ≤ (1 - s - t) * ‖x'‖ ^ 2 + s * ‖x' - r 0‖ ^ 2 + t * ‖x' - r 1‖ ^ 2 := by
            have hm1 : mval ≤ ‖x'‖ ^ 2 := min_le_left _ _
            have hm2 : mval ≤ ‖x' - r 0‖ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
            have hm3 : mval ≤ ‖x' - r 1‖ ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
            nlinarith only [hm1, hm2, hm3, hs0, ht0, hst]
          linarith only [havg, hm, hge]
    · push Not at hst
      let s' := 1 - s
      let t' := 1 - t
      let y' := s' • r 0 + t' • r 1
      have hid := triangle_circumcenter_identity (r 0) (r 1) z s' t' hza hzb
      have havg : (1 - s' - t') * ‖y'‖ ^ 2 + s' * ‖y' - r 0‖ ^ 2 + t' * ‖y' - r 1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        dsimp only at hid; linarith only [hid, sq_nonneg ‖y' - z‖]
      have hy0 : x - shift2 r ![k0 + 1, k1 + 1] = -y' := by
        have : x - shift2 r ![k0 + 1, k1 + 1] = x' - r 0 - r 1 := by
          rw [← hx_shift]; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      have hy1 : x - shift2 r ![k0, k1 + 1] = -(y' - r 0) := by
        have : x - shift2 r ![k0, k1 + 1] = x' - r 1 := by
          rw [← hx_shift]; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      have hy2 : x - shift2 r ![k0 + 1, k1] = -(y' - r 1) := by
        have : x - shift2 r ![k0 + 1, k1] = x' - r 0 := by
          rw [← hx_shift]; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      by_cases hA : ‖y'‖ ^ 2 ≤ ‖z‖ ^ 2
      · exact ⟨![k0 + 1, k1 + 1], by rw [hy0, norm_neg]; exact hA⟩
      · by_cases hB : ‖y' - r 0‖ ^ 2 ≤ ‖z‖ ^ 2
        · exact ⟨![k0, k1 + 1], by rw [hy1, norm_neg]; exact hB⟩
        · refine ⟨![k0 + 1, k1], ?_⟩
          rw [hy2, norm_neg]
          push Not at hA hB
          by_contra hC; push Not at hC
          have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith only [hs1]
          have ht'0 : 0 ≤ t' := by dsimp only [t']; linarith only [ht1]
          have hst' : 0 ≤ 1 - s' - t' := by dsimp only [s', t']; linarith only [hst]
          let mval := min (‖y'‖ ^ 2) (min (‖y' - r 0‖ ^ 2) (‖y' - r 1‖ ^ 2))
          have hm : ‖z‖ ^ 2 < mval := lt_min hA (lt_min hB hC)
          have hge : mval ≤ (1 - s' - t') * ‖y'‖ ^ 2 + s' * ‖y' - r 0‖ ^ 2 + t' * ‖y' - r 1‖ ^ 2 := by
            have hm1 : mval ≤ ‖y'‖ ^ 2 := min_le_left _ _
            have hm2 : mval ≤ ‖y' - r 0‖ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
            have hm3 : mval ≤ ‖y' - r 1‖ ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
            nlinarith only [hm1, hm2, hm3, hs'0, ht'0, hst']
          linarith only [havg, hm, hge]
  obtain ⟨m, hm⟩ := hex_r
  have hmem : shift2 r m ∈ Set.range (shift2 b) := by rw [← hrange]; exact ⟨m, rfl⟩
  obtain ⟨n, hn⟩ := hmem
  exact ⟨n, by rw [hn]; exact hm.trans hz_le⟩

/-- **Section 7.1 equality case:** at `covol2 b = deltaStar` (`c = cStar`), if some point has
squared distance `≥ 1 / (2 (1 + cStar))` to all lattice points, then a reduced basis `(a, b)`
has `‖a‖ = ‖b‖ = 1`, `⟪a, b⟫ = cStar`, and the ONLY points at distance `≥ d_*` from the lattice
are `± ζ mod Λ` where `ζ = (a + b) / (2 (1 + cStar))`. -/
theorem covering_radius_equality_7_1 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    (hmin : ∀ n : Fin 2 → ℤ, n ≠ 0 → 1 ≤ ‖shift2 b n‖)
    (hδ : covol2 b = deltaStar)
    (hex : ∃ x : E2, ∀ n : Fin 2 → ℤ, 1 / (2 * (1 + cStar)) ≤ ‖x - shift2 b n‖ ^ 2) :
    ∃ b' : Fin 2 → E2,
      LinearIndependent ℝ b' ∧
      Set.range (shift2 b') = Set.range (shift2 b) ∧
      ‖b' 0‖ = 1 ∧ ‖b' 1‖ = 1 ∧ ⟪b' 0, b' 1⟫_ℝ = cStar ∧
      let ζ : E2 := (1 / (2 * (1 + cStar))) • (b' 0 + b' 1)
      (∀ x : E2, (∀ n : Fin 2 → ℤ, 1 / (2 * (1 + cStar)) ≤ ‖x - shift2 b' n‖ ^ 2) →
        ∃ n : Fin 2 → ℤ, x = ζ + shift2 b' n ∨ x = -ζ + shift2 b' n) := by
  obtain ⟨r, hr, hrange, hcov, hle, h0, hhalf, _⟩ := exists_reduced_basis2 hb
  have hge1 : 1 ≤ ‖r 0‖ := by
    have hmem : r 0 ∈ Set.range (shift2 b) := by rw [← hrange]; exact ⟨![1, 0], by simp [shift2]⟩
    obtain ⟨n, hn⟩ := hmem
    have hn_ne : n ≠ 0 := by
      intro h; rw [h] at hn; simp [shift2] at hn
      have hlin := Fintype.linearIndependent_iff.mp hr ![1, 0] (by simp [Fin.sum_univ_two, hn.symm])
      have := hlin 0; norm_num at this
    rw [← hn]; exact hmin n hn_ne
  have hcStar_pos : 0 < cStar := by
    unfold cStar
    have : (3 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hcStar_sq : 1 - deltaStar ^ 2 = cStar ^ 2 := by
    unfold deltaStar cStar
    have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  have hsqrt_cStar : Real.sqrt (1 - covol2 b ^ 2) = cStar := by
    rw [hδ, hcStar_sq, Real.sqrt_sq hcStar_pos.le]
  have hδ_pos : 0 < covol2 b := covol2_pos_of_linIndep hb
  have hδ_lt1 : covol2 b < 1 := by
    rw [hδ]; unfold deltaStar
    rw [Real.sqrt_lt' (by norm_num)]
    have h33 : Real.sqrt 33 < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  let u : ℝ := ‖r 0‖ ^ 2
  let p : ℝ := ⟪r 0, r 1⟫_ℝ / u
  have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith
  have hu_pos : 0 < u := by linarith
  have hp0 : 0 ≤ p := div_nonneg h0 hu_pos.le
  have hp1 : p ≤ 1 / 2 := (div_le_iff₀ hu_pos).mpr (by linarith)
  have hbu_eq : ‖r 1‖ ^ 2 = covol2 b ^ 2 / u + p ^ 2 * u := by
    have hdet := det2_sq_eq r
    rw [← sq_abs, ← covol2_eq_abs_det2, hcov] at hdet
    dsimp only [u, p]; field_simp [hu_pos.ne']; linarith
  have hbu : u ≤ covol2 b ^ 2 / u + p ^ 2 * u := by
    rw [← hbu_eq]; dsimp only [u]; nlinarith [norm_nonneg (r 0), norm_nonneg (r 1)]
  have hcirc := circumradius_sq_le_7_1 hu1 hp0 hp1 hδ_pos hδ_lt1 hbu
  rw [hsqrt_cStar] at hcirc
  have hdet_r : det2 ![r 0, r 1] ≠ 0 := by
    have : ![r 0, r 1] = r := by funext i; fin_cases i <;> rfl
    rw [this]; exact det2_ne_zero_of_linIndep hr
  obtain ⟨z, hza, hzb, hz_sq⟩ := exists_circumcenter2 hdet_r
  have h1r : ![r 0, r 1] = r := by funext i; fin_cases i <;> rfl
  rw [h1r] at hz_sq
  have hz_rewrite : ‖z‖ ^ 2 = (covol2 b ^ 2 / u + p ^ 2 * u) *
      (covol2 b ^ 2 / u + (1 - p) ^ 2 * u) / (4 * (covol2 b ^ 2 / u)) := by
    have hba : ‖r 1 - r 0‖ ^ 2 = covol2 b ^ 2 / u + (1 - p) ^ 2 * u := by
      rw [norm_sub_sq_real, hbu_eq, real_inner_comm (r 0) (r 1)]
      have hin : ⟪r 0, r 1⟫_ℝ = p * u := (div_eq_iff hu_pos.ne').mp rfl
      rw [hin]; dsimp only [u]; ring
    have hdet2_sq : det2 r ^ 2 = covol2 b ^ 2 := by rw [← sq_abs, ← covol2_eq_abs_det2, hcov]
    rw [hz_sq, hbu_eq, hba, hdet2_sq]
    change u * _ * _ / _ = _
    field_simp [hu_pos.ne', hδ_pos.ne']
  -- Helper: any `x` with `∀ m, 1 / (2(1 + cStar)) ≤ ‖x - shift2 r m‖²` forces `‖z‖² = 1/(2(1+cStar))`
  -- AND `x = z + shift2 r k` or `x = (r 0 + r 1 - z) + shift2 r k`!
  have hfar (x : E2) (hx : ∀ m : Fin 2 → ℤ, 1 / (2 * (1 + cStar)) ≤ ‖x - shift2 r m‖ ^ 2) :
      ‖z‖ ^ 2 = 1 / (2 * (1 + cStar)) ∧
      ∃ k : Fin 2 → ℤ, x = z + shift2 r k ∨ x = (r 0 + r 1 - z) + shift2 r k := by
    let d := dualBasis2 r
    let α0 : ℝ := ⟪x, d 0⟫_ℝ
    let α1 : ℝ := ⟪x, d 1⟫_ℝ
    let k0 : ℤ := ⌊α0⌋
    let k1 : ℤ := ⌊α1⌋
    let s : ℝ := α0 - (k0 : ℝ)
    let t : ℝ := α1 - (k1 : ℝ)
    have hs0 : 0 ≤ s := Int.fract_nonneg α0
    have hs1 : s < 1 := Int.fract_lt_one α0
    have ht0 : 0 ≤ t := Int.fract_nonneg α1
    have ht1 : t < 1 := Int.fract_lt_one α1
    have hx_decomp : x = α0 • r 0 + α1 • r 1 := by
      have hlin_d := dualBasis2_linIndep hr
      have hinner0 : ⟪x - (α0 • r 0 + α1 • r 1), d 0⟫_ℝ = 0 := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real, d, dualBasis2_inner hr]; norm_num; linarith
      have hinner1 : ⟪x - (α0 • r 0 + α1 • r 1), d 1⟫_ℝ = 0 := by
        rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real, d, dualBasis2_inner hr]; norm_num; linarith
      have hd_det : det2 d ≠ 0 := det2_ne_zero_of_linIndep hlin_d
      let w := x - (α0 • r 0 + α1 • r 1)
      have hw0 : w 0 * d 0 0 + w 1 * d 0 1 = 0 := by simpa [w, inner_e2] using hinner0
      have hw1 : w 0 * d 1 0 + w 1 * d 1 1 = 0 := by simpa [w, inner_e2] using hinner1
      have h0' : w 0 * det2 d = 0 := by unfold det2; linear_combination d 1 1 * hw0 - d 0 1 * hw1
      have h1' : w 1 * det2 d = 0 := by unfold det2; linear_combination -d 1 0 * hw0 + d 0 0 * hw1
      have hw : w = 0 := by
        ext i; fin_cases i
        · exact (mul_eq_zero.mp h0').resolve_right hd_det
        · exact (mul_eq_zero.mp h1').resolve_right hd_det
      exact sub_eq_zero.mp hw
    let x' : E2 := s • r 0 + t • r 1
    have hx_shift : x - shift2 r ![k0, k1] = x' := by
      conv_lhs => rw [hx_decomp]
      simp only [shift2, x', s, t, Matrix.cons_val_zero, Matrix.cons_val_one]; module
    have hz_le : ‖z‖ ^ 2 ≤ 1 / (2 * (1 + cStar)) := by rw [hz_rewrite]; exact hcirc.1
    by_cases hst : s + t ≤ 1
    · have hid := triangle_circumcenter_identity (r 0) (r 1) z s t hza hzb
      have hA : 1 / (2 * (1 + cStar)) ≤ ‖x'‖ ^ 2 := by rw [← hx_shift]; exact hx ![k0, k1]
      have hB : 1 / (2 * (1 + cStar)) ≤ ‖x' - r 0‖ ^ 2 := by
        have : x - shift2 r ![k0 + 1, k1] = x' - r 0 := by
          rw [← hx_shift]; simp [shift2]; module
        rw [← this]; exact hx ![k0 + 1, k1]
      have hC : 1 / (2 * (1 + cStar)) ≤ ‖x' - r 1‖ ^ 2 := by
        have : x - shift2 r ![k0, k1 + 1] = x' - r 1 := by
          rw [← hx_shift]; simp [shift2]; module
        rw [← this]; exact hx ![k0, k1 + 1]
      have hcomb : 1 / (2 * (1 + cStar)) ≤ ‖z‖ ^ 2 - ‖x' - z‖ ^ 2 := by
        dsimp only at hid; nlinarith only [hid, hA, hB, hC, hs0, ht0, hst]
      have hz_eq : ‖z‖ ^ 2 = 1 / (2 * (1 + cStar)) := by nlinarith only [hcomb, hz_le, sq_nonneg ‖x' - z‖]
      have hxz0 : ‖x' - z‖ = 0 := by nlinarith only [hcomb, hz_eq, norm_nonneg (x' - z)]
      have hx'z : x' = z := sub_eq_zero.mp (norm_eq_zero.mp hxz0)
      exact ⟨hz_eq, ![k0, k1], Or.inl (by rw [← hx'z, ← hx_shift]; abel)⟩
    · push Not at hst
      let s' := 1 - s
      let t' := 1 - t
      let y' := s' • r 0 + t' • r 1
      have hid := triangle_circumcenter_identity (r 0) (r 1) z s' t' hza hzb
      have hy0 : x - shift2 r ![k0 + 1, k1 + 1] = -y' := by
        have : x - shift2 r ![k0 + 1, k1 + 1] = x' - r 0 - r 1 := by
          rw [← hx_shift]; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      have hy1 : x - shift2 r ![k0, k1 + 1] = -(y' - r 0) := by
        have : x - shift2 r ![k0, k1 + 1] = x' - r 1 := by
          rw [← hx_shift]; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      have hy2 : x - shift2 r ![k0 + 1, k1] = -(y' - r 1) := by
        have : x - shift2 r ![k0 + 1, k1] = x' - r 0 := by
          rw [← hx_shift]; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      have hA : 1 / (2 * (1 + cStar)) ≤ ‖y'‖ ^ 2 := by
        have := hx ![k0 + 1, k1 + 1]; rwa [hy0, norm_neg] at this
      have hB : 1 / (2 * (1 + cStar)) ≤ ‖y' - r 0‖ ^ 2 := by
        have := hx ![k0, k1 + 1]; rwa [hy1, norm_neg] at this
      have hC : 1 / (2 * (1 + cStar)) ≤ ‖y' - r 1‖ ^ 2 := by
        have := hx ![k0 + 1, k1]; rwa [hy2, norm_neg] at this
      have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith only [hs1]
      have ht'0 : 0 ≤ t' := by dsimp only [t']; linarith only [ht1]
      have hst' : 0 ≤ 1 - s' - t' := by dsimp only [s', t']; linarith only [hst]
      have hcomb : 1 / (2 * (1 + cStar)) ≤ ‖z‖ ^ 2 - ‖y' - z‖ ^ 2 := by
        dsimp only at hid; nlinarith only [hid, hA, hB, hC, hs'0, ht'0, hst']
      have hz_eq : ‖z‖ ^ 2 = 1 / (2 * (1 + cStar)) := by nlinarith only [hcomb, hz_le, sq_nonneg ‖y' - z‖]
      have hyz0 : ‖y' - z‖ = 0 := by nlinarith only [hcomb, hz_eq, norm_nonneg (y' - z)]
      have hy'z : y' = z := sub_eq_zero.mp (norm_eq_zero.mp hyz0)
      refine ⟨hz_eq, ![k0, k1], Or.inr ?_⟩
      have hx'y : x' = r 0 + r 1 - y' := by simp only [x', y', s', t']; module
      rw [← hy'z, ← hx'y, ← hx_shift]; abel
  -- Apply `hfar` to the existential witness `hex` to extract `u = 1` and `p = cStar`!
  obtain ⟨x0, hx0⟩ := hex
  have hx0_r : ∀ m : Fin 2 → ℤ, 1 / (2 * (1 + cStar)) ≤ ‖x0 - shift2 r m‖ ^ 2 := by
    intro m
    have hmem : shift2 r m ∈ Set.range (shift2 b) := by rw [← hrange]; exact ⟨m, rfl⟩
    obtain ⟨n, hn⟩ := hmem
    rw [← hn]; exact hx0 n
  have hz_eq : ‖z‖ ^ 2 = 1 / (2 * (1 + cStar)) := (hfar x0 hx0_r).1
  rw [hz_rewrite] at hz_eq
  obtain ⟨hu_eq1, hp_eq⟩ := hcirc.2 hz_eq
  have hr0_eq : ‖r 0‖ = 1 := by dsimp only [u] at hu_eq1; nlinarith [norm_nonneg (r 0)]
  have hr1_eq : ‖r 1‖ = 1 := by
    have : ‖r 1‖ ^ 2 = 1 := by
      rw [hbu_eq, hu_eq1, hp_eq, hδ]; nlinarith [hcStar_sq]
    nlinarith [norm_nonneg (r 1)]
  have hrin_eq : ⟪r 0, r 1⟫_ℝ = cStar := by
    have : ⟪r 0, r 1⟫_ℝ / 1 = cStar := by simpa [p, u, hu_eq1] using hp_eq
    linarith
  -- Show `z = (1 / (2 * (1 + cStar))) • (r 0 + r 1)`!
  let ζ : E2 := (1 / (2 * (1 + cStar))) • (r 0 + r 1)
  have hz_eq_ζ : z = ζ := by
    have hζa : 2 * ⟪ζ, r 0⟫_ℝ = ‖r 0‖ ^ 2 := by
      simp only [ζ, inner_smul_left, inner_add_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hr0_eq]
      rw [real_inner_comm (r 0) (r 1), hrin_eq]
      field_simp [show (1 + cStar) ≠ 0 by linarith only [hcStar_pos]]
    have hζb : 2 * ⟪ζ, r 1⟫_ℝ = ‖r 1‖ ^ 2 := by
      simp only [ζ, inner_smul_left, inner_add_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hr1_eq, hrin_eq]
      field_simp [show (1 + cStar) ≠ 0 by linarith only [hcStar_pos]]; ring
    have hdiff0 : ⟪z - ζ, r 0⟫_ℝ = 0 := by rw [inner_sub_left]; linarith only [hza, hζa]
    have hdiff1 : ⟪z - ζ, r 1⟫_ℝ = 0 := by rw [inner_sub_left]; linarith only [hzb, hζb]
    have hdr : det2 r ≠ 0 := det2_ne_zero_of_linIndep hr
    have hw0 : (z - ζ) 0 * r 0 0 + (z - ζ) 1 * r 0 1 = 0 := by simpa [inner_e2] using hdiff0
    have hw1 : (z - ζ) 0 * r 1 0 + (z - ζ) 1 * r 1 1 = 0 := by simpa [inner_e2] using hdiff1
    have h0' : (z - ζ) 0 * det2 r = 0 := by
      unfold det2; linear_combination r 1 1 * hw0 - r 0 1 * hw1
    have h1' : (z - ζ) 1 * det2 r = 0 := by
      unfold det2; linear_combination -r 1 0 * hw0 + r 0 0 * hw1
    have hw : z - ζ = 0 := by
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0').resolve_right hdr
      · exact (mul_eq_zero.mp h1').resolve_right hdr
    exact sub_eq_zero.mp hw
  refine ⟨r, hr, hrange, hr0_eq, hr1_eq, hrin_eq, fun x hx => ?_⟩
  obtain ⟨_, k, hk⟩ := hfar x hx
  rcases hk with h1 | h2
  · rw [hz_eq_ζ] at h1
    exact ⟨k, Or.inl h1⟩
  · rw [hz_eq_ζ] at h2
    refine ⟨![k 0 + 1, k 1 + 1], Or.inr ?_⟩
    rw [h2]
    simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; module

/-- **Section 7.1 cubic exclusion:** `(1 - 2c)(6c² + 3c - 1) ≤ 0` on `[cStar, 1/2]` forces
`c = 1/2` or `c = cStar`. -/
theorem cubic_exclusion_7_1 {c : ℝ} (hc1 : cStar ≤ c) (hc2 : c ≤ 1 / 2)
    (hineq : Real.sqrt (1 - c ^ 2) * (1 - 1 / (2 * (1 + c))) ≤ 1 / Real.sqrt 3) :
    c = 1 / 2 ∨ c = cStar := by
  have hcStar_pos : 0 < cStar := by
    unfold cStar
    have : (3 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hc_pos : 0 < c := lt_of_lt_of_le hcStar_pos hc1
  have h1c_pos : 0 < 1 + c := by linarith
  have hlhs_nonneg : 0 ≤ Real.sqrt (1 - c ^ 2) * (1 - 1 / (2 * (1 + c))) := by
    have : 0 ≤ 1 - 1 / (2 * (1 + c)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    exact mul_nonneg (Real.sqrt_nonneg _) this
  have hsq : (Real.sqrt (1 - c ^ 2) * (1 - 1 / (2 * (1 + c)))) ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 :=
    pow_le_pow_left₀ hlhs_nonneg hineq 2
  rw [mul_pow, Real.sq_sqrt (by nlinarith), div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  have halg : (1 - 2 * c) * (6 * c ^ 2 + 3 * c - 1) ≤ 0 := by
    have hfrac : (1 - 1 / (2 * (1 + c))) = (1 + 2 * c) / (2 * (1 + c)) := by
      field_simp [h1c_pos.ne']; ring
    rw [hfrac, div_pow] at hsq
    have hmul : (1 - c ^ 2) * (1 + 2 * c) ^ 2 * 3 ≤ (2 * (1 + c)) ^ 2 := by
      have hden : 0 < (2 * (1 + c)) ^ 2 := by positivity
      have hsq' : (1 - c ^ 2) * (1 + 2 * c) ^ 2 / (2 * (1 + c)) ^ 2 ≤ 1 / 3 := by
        simpa only [mul_div_assoc] using hsq
      have := (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)).mp hsq'
      linarith only [this]
    have hfac : (1 - c ^ 2) * (1 + 2 * c) ^ 2 * 3 - (2 * (1 + c)) ^ 2 =
        (1 + c) * ((1 - 2 * c) * (6 * c ^ 2 + 3 * c - 1)) := by ring
    nlinarith only [hmul, hfac, h1c_pos]
  have hroot : 6 * cStar ^ 2 + 3 * cStar - 1 = 0 := by
    unfold cStar
    have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hquad_nonneg : 0 ≤ 6 * c ^ 2 + 3 * c - 1 := by
    have hdiff : 6 * c ^ 2 + 3 * c - 1 = (c - cStar) * (6 * c + 6 * cStar + 3) := by linarith only [hroot]
    rw [hdiff]; nlinarith only [hc1, hc_pos, hcStar_pos]
  by_cases hhalf : c = 1 / 2
  · exact Or.inl hhalf
  · right
    have hpos1 : 0 < 1 - 2 * c := lt_of_le_of_ne (by linarith only [hc2])
      (fun h => hhalf (by linarith only [h]))
    have hq0 : 6 * c ^ 2 + 3 * c - 1 = 0 := by nlinarith only [halg, hquad_nonneg, hpos1]
    have hdiff : (c - cStar) * (6 * c + 6 * cStar + 3) = 0 := by linarith only [hq0, hroot]
    rcases mul_eq_zero.mp hdiff with h0 | h1
    · linarith only [h0]
    · linarith only [h1, hc_pos, hcStar_pos]

/-- **Section 7.2 irrationality:** `1 / (2 * (1 + cStar)) = (9 - √33) / 8` is irrational. -/
theorem irrational_cStar_phase : Irrational (1 / (2 * (1 + cStar))) := by
  have heq : 1 / (2 * (1 + cStar)) = (9 - Real.sqrt 33) / 8 := by
    unfold cStar
    have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    have hne : (0 : ℝ) < 2 * (1 + (Real.sqrt 33 - 3) / 12) := by
      have : (5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    rw [div_eq_div_iff hne.ne' (by norm_num : (8 : ℝ) ≠ 0)]
    nlinarith
  rw [heq]
  have h33_irr : Irrational (Real.sqrt 33) := by
    have hnot : ¬ ∃ k : ℕ, 33 = k * k := by
      rintro ⟨k, hk⟩
      have hle : k ≤ 6 := by nlinarith
      interval_cases k <;> omega
    exact irrational_sqrt_natCast_iff.mpr (by simpa [IsSquare] using hnot)
  have h1 : Irrational (-Real.sqrt 33) := h33_irr.neg
  have h2 : Irrational ((9 : ℚ) + (-Real.sqrt 33)) := h1.ratCast_add 9
  have h3 : Irrational (((9 : ℚ) + (-Real.sqrt 33)) / (8 : ℚ)) := h2.div_ratCast (by norm_num)
  simpa [sub_eq_add_neg] using h3

/-! ### Section 2 Gram Determinant Lemma & Section 7.3 Lattice Compactness -/

/-- **Section 2 Gram-determinant lemma:**
A locally finite nonempty set `S ⊆ ℝ²` whose distinct pairwise squared distances lie in
`(4/3) ℤ_{>0}` and whose upper centered disk density is at least `α` is contained in a single
translate of a triangular lattice of minimum `2/√3`. -/
theorem gram_det_three_triangular {N : Config2}
    (hsimple : Function.Injective N.pos)
    (hdens : ∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧
      (alpha - ε) * Real.pi * R ^ 2 ≤ ((N.window R).card : ℝ))
    (hdist : ∀ i j : N.Site, i ≠ j →
      ∃ k : ℕ, 0 < k ∧ ‖N.pos i - N.pos j‖ ^ 2 = (4 / 3 : ℝ) * (k : ℝ)) :
    ∃ (y₀ : E2) (b : Fin 2 → E2),
      IsTriangularLattice2 b (2 / Real.sqrt 3) ∧
      ∀ i : N.Site, ∃ n : Fin 2 → ℤ, N.pos i = y₀ + shift2 b n := by
  have hα_pos : 0 < alpha := by unfold alpha; positivity
  -- Step 1: `N.Site` is nonempty; pick base point `y₀ = N.pos i₀`.
  have hne : Nonempty N.Site := by
    obtain ⟨R, hR1, hcard⟩ := hdens (alpha / 2) (by linarith) 1
    have hpos : (0 : ℝ) < ((N.window R).card : ℝ) := by
      have : (0 : ℝ) < (alpha - alpha / 2) * Real.pi * R ^ 2 := by
        have hR0 : 0 < R := by linarith
        have hhalf : 0 < alpha - alpha / 2 := by linarith
        positivity
      linarith
    have hcard_pos : 0 < (N.window R).card := by exact_mod_cast hpos
    obtain ⟨i, _⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨i⟩
  obtain ⟨i₀⟩ := hne
  let y₀ : E2 := N.pos i₀
  let v : N.Site → E2 := fun i => N.pos i - y₀
  -- Step 2: Every vector in `L = AddSubgroup.closure (Set.range v)` has `‖w‖² ∈ (4/3) ℤ`
  -- and every pair `w₁, w₂ ∈ L` has `⟪w₁, w₂⟫ ∈ (2/3) ℤ`.
  have hv_sq (i : N.Site) : ∃ k : ℤ, ‖v i‖ ^ 2 = (4 / 3 : ℝ) * (k : ℝ) := by
    by_cases hi : i = i₀
    · exact ⟨0, by simp [v, y₀, hi]⟩
    · obtain ⟨k, _, hk⟩ := hdist i i₀ hi
      exact ⟨(k : ℤ), by simpa [v, y₀] using hk⟩
  have hv_in (i j : N.Site) : ∃ k : ℤ, ⟪v i, v j⟫_ℝ = (2 / 3 : ℝ) * (k : ℝ) := by
    obtain ⟨ki, hki⟩ := hv_sq i
    obtain ⟨kj, hkj⟩ := hv_sq j
    have hdiff : ∃ kd : ℤ, ‖v i - v j‖ ^ 2 = (4 / 3 : ℝ) * (kd : ℝ) := by
      by_cases hij : i = j
      · exact ⟨0, by simp [hij]⟩
      · obtain ⟨k, _, hk⟩ := hdist i j hij
        have heq : v i - v j = N.pos i - N.pos j := by simp [v]
        exact ⟨(k : ℤ), by rw [heq]; simpa using hk⟩
    obtain ⟨kd, hkd⟩ := hdiff
    refine ⟨ki + kj - kd, ?_⟩
    have hpar : ‖v i - v j‖ ^ 2 = ‖v i‖ ^ 2 - 2 * ⟪v i, v j⟫_ℝ + ‖v j‖ ^ 2 := norm_sub_sq_real _ _
    push_cast; linarith
  let L : AddSubgroup E2 := AddSubgroup.closure (Set.range v)
  have hL_in : ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∃ k : ℤ, ⟪w₁, w₂⟫_ℝ = (2 / 3 : ℝ) * (k : ℝ) := by
    intro w₁ hw₁
    refine AddSubgroup.closure_induction
      (p := fun x _ => ∀ w₂ ∈ L, ∃ k : ℤ, ⟪x, w₂⟫_ℝ = (2 / 3 : ℝ) * (k : ℝ))
      ?_ ?_ ?_ ?_ hw₁
    · rintro _ ⟨i, rfl⟩ w₂ hw₂
      refine AddSubgroup.closure_induction
        (p := fun y _ => ∃ k : ℤ, ⟪v i, y⟫_ℝ = (2 / 3 : ℝ) * (k : ℝ))
        ?_ ?_ ?_ ?_ hw₂
      · rintro _ ⟨j, rfl⟩; exact hv_in i j
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨kx, hkx⟩ ⟨ky, hky⟩
        exact ⟨kx + ky, by rw [inner_add_right, hkx, hky]; push_cast; ring⟩
      · rintro x _ ⟨kx, hkx⟩
        exact ⟨-kx, by rw [inner_neg_right, hkx]; push_cast; ring⟩
    · intro w₂ _; exact ⟨0, by simp⟩
    · intro x y _ _ hx hy w₂ hw₂
      obtain ⟨kx, hkx⟩ := hx w₂ hw₂
      obtain ⟨ky, hky⟩ := hy w₂ hw₂
      exact ⟨kx + ky, by rw [inner_add_left, hkx, hky]; push_cast; ring⟩
    · intro x _ hx w₂ hw₂
      obtain ⟨kx, hkx⟩ := hx w₂ hw₂
      exact ⟨-kx, by rw [inner_neg_left, hkx]; push_cast; ring⟩
  have hL_sq : ∀ w ∈ L, ∃ k : ℤ, ‖w‖ ^ 2 = (4 / 3 : ℝ) * (k : ℝ) := by
    intro w hw
    refine AddSubgroup.closure_induction
      (p := fun x _ => ∃ k : ℤ, ‖x‖ ^ 2 = (4 / 3 : ℝ) * (k : ℝ))
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩; exact hv_sq i
    · exact ⟨0, by simp⟩
    · rintro x y hx hy ⟨kx, hkx⟩ ⟨ky, hky⟩
      obtain ⟨kxy, hkxy⟩ := hL_in x hx y hy
      refine ⟨kx + ky + kxy, ?_⟩
      rw [norm_add_sq_real, hkx, hky, hkxy]; push_cast; ring
    · rintro x _ ⟨kx, hkx⟩
      exact ⟨kx, by rw [norm_neg, hkx]⟩
  -- Step 3: Every linearly independent pair `w₀, w₁ ∈ L` has integer `D = (9/4) det2² ≥ 3`.
  have hL_det_ge3 {w₀ w₁ : E2} (hw₀ : w₀ ∈ L) (hw₁ : w₁ ∈ L)
      (hlin : LinearIndependent ℝ ![w₀, w₁]) :
      ∃ D : ℕ, 3 ≤ D ∧ (9 / 4 : ℝ) * det2 ![w₀, w₁] ^ 2 = (D : ℝ) := by
    obtain ⟨a, ha⟩ := hL_sq w₀ hw₀
    obtain ⟨b, hb⟩ := hL_sq w₁ hw₁
    obtain ⟨c, hc⟩ := hL_in w₀ hw₀ w₁ hw₁
    have hdet_sq : (9 / 4 : ℝ) * det2 ![w₀, w₁] ^ 2 = ((4 * a * b - c ^ 2 : ℤ) : ℝ) := by
      rw [det2_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ha, hb, hc]
      push_cast; ring
    have hdet_pos : 0 < (9 / 4 : ℝ) * det2 ![w₀, w₁] ^ 2 := by
      have := det2_ne_zero_of_linIndep hlin; positivity
    have hint_pos : 0 < 4 * a * b - c ^ 2 := by
      have : (0 : ℝ) < ((4 * a * b - c ^ 2 : ℤ) : ℝ) := by linarith
      exact_mod_cast this
    have hint_ge3 : 3 ≤ 4 * a * b - c ^ 2 := by
      let q : ℤ := c / 2
      have hmod : (c % 2 = 0 ∨ c % 2 = 1) := Int.emod_two_eq_zero_or_one c
      have hdiv : 2 * q + c % 2 = c := Int.mul_ediv_add_emod c 2
      rcases hmod with h0 | h1
      · have hmul : c = 2 * q := by omega
        have h4 : 4 * (a * b - q ^ 2) = 4 * a * b - c ^ 2 := by rw [hmul]; ring
        omega
      · have hmul : c = 2 * q + 1 := by omega
        have h4 : 4 * (a * b - q ^ 2 - q) - 1 = 4 * a * b - c ^ 2 := by rw [hmul]; ring
        omega
    refine ⟨(4 * a * b - c ^ 2).toNat, by omega, ?_⟩
    rw [hdet_sq]; congr 1; omega
  -- Step 4: `{v i}` is not collinear (else window cardinality is `O(R)`, contradicting `hdens`).
  have hex_lin : ∃ w₀ ∈ L, ∃ w₁ ∈ L, LinearIndependent ℝ ![w₀, w₁] := by
    by_contra hcol
    push Not at hcol
    have hdet0 : ∀ i j : N.Site, det2 ![v i, v j] = 0 := by
      intro i j
      by_contra hne0
      exact hcol (v i) (AddSubgroup.subset_closure ⟨i, rfl⟩)
        (v j) (AddSubgroup.subset_closure ⟨j, rfl⟩) (linIndep_of_det2_ne_zero hne0)
    -- If all `v i` are 0, then `N.window R` has at most 1 element.
    -- Otherwise pick `i₁` with `v i₁ ≠ 0` and unit vector `u = ‖v i₁‖⁻¹ • v i₁`.
    have hcard_le (R : ℝ) (hR : 1 ≤ R) :
        ((N.window R).card : ℝ) ≤ 2 * (R + ‖y₀‖) + 3 := by
      by_cases hall0 : ∀ i : N.Site, v i = 0
      · have hle1 : (N.window R).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a _ b _ => hsimple ?_
          have ha : N.pos a - y₀ = 0 := hall0 a
          have hb : N.pos b - y₀ = 0 := hall0 b
          rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb]
        have : ((N.window R).card : ℝ) ≤ 1 := by exact_mod_cast hle1
        nlinarith [norm_nonneg y₀]
      · push Not at hall0
        obtain ⟨i₁, hi₁⟩ := hall0
        let u : E2 := ‖v i₁‖⁻¹ • v i₁
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hi₁),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi₁)]
        have hv_col (i : N.Site) : v i = ⟪v i, u⟫_ℝ • u := by
          have hd : det2 ![v i, u] = 0 := by
            have := hdet0 i i₁
            simp only [det2, u, Matrix.cons_val_zero, Matrix.cons_val_one,
              PiLp.smul_apply, smul_eq_mul] at this ⊢
            linear_combination ‖v i₁‖⁻¹ * this
          have hsq := det2_sq_eq ![v i, u]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
          rw [hd, zero_pow (by norm_num), hu_norm, one_pow, mul_one] at hsq
          have hnorm_diff : ‖v i - ⟪v i, u⟫_ℝ • u‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs,
              inner_smul_right]
            linarith
          exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v i - ⟪v i, u⟫_ℝ • u)]))
        -- Map `i ∈ N.window R` to `⌊⟪v i, u⟫_ℝ⌋ : ℤ`; pairwise gap `≥ 2/√3 > 1` makes this injective!
        let f : N.Site → ℤ := fun i => ⌊⟪v i, u⟫_ℝ⌋
        have hf_inj : Set.InjOn f (N.window R : Set N.Site) := by
          intro a _ b _ hfab
          by_contra hab
          obtain ⟨k, hk_pos, hk⟩ := hdist a b hab
          have hge : (4 / 3 : ℝ) ≤ ‖v a - v b‖ ^ 2 := by
            have : v a - v b = N.pos a - N.pos b := by simp [v]
            rw [this, hk]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
            linarith
          have hdiff : v a - v b = (⟪v a, u⟫_ℝ - ⟪v b, u⟫_ℝ) • u := by
            conv_lhs => rw [hv_col a, hv_col b]
            rw [sub_smul]
          have hnsq : ‖v a - v b‖ ^ 2 = (⟪v a, u⟫_ℝ - ⟪v b, u⟫_ℝ) ^ 2 := by
            rw [hdiff, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs]
          have hfl1 : (f a : ℝ) ≤ ⟪v a, u⟫_ℝ ∧ ⟪v a, u⟫_ℝ < (f a : ℝ) + 1 :=
            ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
          have hfl2 : (f b : ℝ) ≤ ⟪v b, u⟫_ℝ ∧ ⟪v b, u⟫_ℝ < (f b : ℝ) + 1 :=
            ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
          have hlt1 : |⟪v a, u⟫_ℝ - ⟪v b, u⟫_ℝ| < 1 := by
            rw [hfab] at hfl1
            rw [abs_lt]; constructor <;> linarith
          have hsq_lt1 : (⟪v a, u⟫_ℝ - ⟪v b, u⟫_ℝ) ^ 2 < 1 := by
            rcases abs_lt.mp hlt1 with ⟨hL, hR⟩; nlinarith
          linarith
        let M : ℤ := ⌈R + ‖y₀‖⌉
        have hsub : (N.window R).image f ⊆ Finset.Icc (-M) M := by
          intro m hm
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          have hni : ‖N.pos i‖ < R := Config2.mem_window.mp hi
          have hvi : ‖v i‖ ≤ R + ‖y₀‖ := by
            have : ‖N.pos i - y₀‖ ≤ ‖N.pos i‖ + ‖y₀‖ := norm_sub_le _ _
            linarith
          have hin : |⟪v i, u⟫_ℝ| ≤ R + ‖y₀‖ := by
            calc |⟪v i, u⟫_ℝ| ≤ ‖v i‖ * ‖u‖ := abs_real_inner_le_norm _ _
              _ = ‖v i‖ := by rw [hu_norm, mul_one]
              _ ≤ R + ‖y₀‖ := hvi
          have hM : R + ‖y₀‖ ≤ (M : ℝ) := Int.le_ceil _
          rw [Finset.mem_Icc]
          constructor
          · exact Int.le_floor.mpr (by rw [Int.cast_neg]; linarith [(abs_le.mp hin).1])
          · exact Int.floor_le_iff.mpr (by linarith [(abs_le.mp hin).2])
        have hcard1 : (N.window R).card ≤ (Finset.Icc (-M) M).card := by
          rw [← Finset.card_image_of_injOn hf_inj]
          exact Finset.card_le_card hsub
        have hM_nn : 0 ≤ M := by
          have : (0 : ℝ) ≤ R + ‖y₀‖ := by linarith [norm_nonneg y₀]
          exact Int.ceil_nonneg this
        have hcard2 : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
          rw [Int.card_Icc]; have : M + 1 - -M = 2 * M + 1 := by ring
          rw [this]; have : 0 ≤ 2 * M + 1 := by omega
          exact_mod_cast Int.toNat_of_nonneg this
        have hM_lt : (M : ℝ) < R + ‖y₀‖ + 1 := Int.ceil_lt_add_one _
        have hcard1r : ((N.window R).card : ℝ) ≤ ((Finset.Icc (-M) M).card : ℝ) := by
          exact_mod_cast hcard1
        linarith
    -- Contradicts `hdens` for large `R`!
    let R₀ : ℝ := max 1 ((2 * ‖y₀‖ + 5) / (alpha / 2 * Real.pi) + 2 / (alpha / 2 * Real.pi) + 1)
    obtain ⟨R, hR, hge⟩ := hdens (alpha / 2) (by linarith) R₀
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR2 : (2 * ‖y₀‖ + 5) / (alpha / 2 * Real.pi) + 2 / (alpha / 2 * Real.pi) + 1 ≤ R :=
      (le_max_right _ _).trans hR
    have hle := hcard_le R hR1
    have hc : 0 < alpha / 2 * Real.pi := by positivity
    have hbig : 2 * (R + ‖y₀‖) + 3 < (alpha / 2 * Real.pi) * R ^ 2 := by
      have h1 : 2 + (2 * ‖y₀‖ + 5) < (alpha / 2 * Real.pi) * R := by
        have hsum_div : ((2 * ‖y₀‖ + 5) + 2) / (alpha / 2 * Real.pi) < R := by
          rw [add_div]; linarith
        have := (div_lt_iff₀ hc).mp hsum_div
        linarith
      nlinarith [norm_nonneg y₀]
    linarith
  -- Step 5: Pick a pair `(w₀, w₁)` in `L` minimizing `D ∈ ℕ` (`D ≥ 3`).
  let S : Set ℕ := {D : ℕ | ∃ w₀ ∈ L, ∃ w₁ ∈ L, LinearIndependent ℝ ![w₀, w₁] ∧
    (9 / 4 : ℝ) * det2 ![w₀, w₁] ^ 2 = (D : ℝ)}
  have hS_ne : S.Nonempty := by
    obtain ⟨w₀, hw₀, w₁, hw₁, hlin⟩ := hex_lin
    obtain ⟨D, _, hD⟩ := hL_det_ge3 hw₀ hw₁ hlin
    exact ⟨D, w₀, hw₀, w₁, hw₁, hlin, hD⟩
  let D₀ : ℕ := Nat.find hS_ne
  obtain ⟨w₀, hw₀, w₁, hw₁, hlin_w, hD₀⟩ := Nat.find_spec hS_ne
  have hD₀_ge3 : 3 ≤ D₀ := by
    obtain ⟨D', hD'3, hD'⟩ := hL_det_ge3 hw₀ hw₁ hlin_w
    have : (D₀ : ℝ) = (D' : ℝ) := by linarith
    have : D₀ = D' := by exact_mod_cast this
    omega
  let w : Fin 2 → E2 := ![w₀, w₁]
  -- Step 6: Minimality of `D₀` implies `L = range (shift2 w)`!
  have hL_sub : ∀ x ∈ L, ∃ n : Fin 2 → ℤ, x = shift2 w n := by
    intro x hx
    let d := dualBasis2 w
    let α₀ : ℝ := ⟪x, d 0⟫_ℝ
    let α₁ : ℝ := ⟪x, d 1⟫_ℝ
    have hx_dec : x = α₀ • w 0 + α₁ • w 1 := by
      have := ((basisEquiv2 hlin_w).apply_symm_apply x).symm
      simpa [basisEquiv2, α₀, α₁, d, w] using this
    let k₀ : ℤ := ⌊α₀⌋
    let k₁ : ℤ := ⌊α₁⌋
    let r₀ : ℝ := α₀ - (k₀ : ℝ)
    let r₁ : ℝ := α₁ - (k₁ : ℝ)
    have hr₀_0 : 0 ≤ r₀ := Int.fract_nonneg α₀
    have hr₀_1 : r₀ < 1 := Int.fract_lt_one α₀
    have hr₁_0 : 0 ≤ r₁ := Int.fract_nonneg α₁
    have hr₁_1 : r₁ < 1 := Int.fract_lt_one α₁
    let x' : E2 := x - shift2 w ![k₀, k₁]
    have hx'_mem : x' ∈ L := by
      have hsh : shift2 w ![k₀, k₁] ∈ L := by
        simp only [shift2, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_smul_eq_zsmul]
        exact L.add_mem (L.zsmul_mem hw₀ k₀) (L.zsmul_mem hw₁ k₁)
      exact L.sub_mem hx hsh
    have hx'_eq : x' = r₀ • w₀ + r₁ • w₁ := by
      dsimp only [x']; rw [hx_dec]
      simp only [shift2, w, Matrix.cons_val_zero, Matrix.cons_val_one, r₀, r₁]; module
    have hr₀_eq : r₀ = 0 := by
      by_contra hne0
      have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_0 (Ne.symm hne0)
      have hdet' : det2 ![x', w₁] = r₀ * det2 ![w₀, w₁] := by
        rw [hx'_eq]; simp [det2]; ring
      have hlin' : LinearIndependent ℝ ![x', w₁] :=
        linIndep_of_det2_ne_zero (by rw [hdet']; exact mul_ne_zero hr₀_pos.ne' (det2_ne_zero_of_linIndep hlin_w))
      obtain ⟨D', _, hD'⟩ := hL_det_ge3 hx'_mem hw₁ hlin'
      have hlt : (D' : ℝ) < (D₀ : ℝ) := by
        rw [← hD', ← hD₀, hdet', mul_pow]
        have hpos : 0 < (9 / 4 : ℝ) * det2 ![w₀, w₁] ^ 2 := by
          have := det2_ne_zero_of_linIndep hlin_w; positivity
        have hr_lt : r₀ ^ 2 < 1 := by nlinarith
        nlinarith
      have hD'_lt : D' < D₀ := by exact_mod_cast hlt
      exact Nat.find_min hS_ne hD'_lt ⟨x', hx'_mem, w₁, hw₁, hlin', hD'⟩
    have hr₁_eq : r₁ = 0 := by
      by_contra hne0
      have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_0 (Ne.symm hne0)
      have hdet' : det2 ![w₀, x'] = r₁ * det2 ![w₀, w₁] := by
        rw [hx'_eq]; simp [det2]; ring
      have hlin' : LinearIndependent ℝ ![w₀, x'] :=
        linIndep_of_det2_ne_zero (by rw [hdet']; exact mul_ne_zero hr₁_pos.ne' (det2_ne_zero_of_linIndep hlin_w))
      obtain ⟨D', _, hD'⟩ := hL_det_ge3 hw₀ hx'_mem hlin'
      have hlt : (D' : ℝ) < (D₀ : ℝ) := by
        rw [← hD', ← hD₀, hdet', mul_pow]
        have hpos : 0 < (9 / 4 : ℝ) * det2 ![w₀, w₁] ^ 2 := by
          have := det2_ne_zero_of_linIndep hlin_w; positivity
        have hr_lt : r₁ ^ 2 < 1 := by nlinarith
        nlinarith
      have hD'_lt : D' < D₀ := by exact_mod_cast hlt
      exact Nat.find_min hS_ne hD'_lt ⟨w₀, hw₀, x', hx'_mem, hlin', hD'⟩
    refine ⟨![k₀, k₁], ?_⟩
    have hx'0 : x' = 0 := by rw [hx'_eq, hr₀_eq, hr₁_eq]; simp
    exact sub_eq_zero.mp hx'0
  -- Step 7: Fundamental parallelogram volume bound gives `covol2 w ≤ 2 / √3`, forcing `D₀ = 3`!
  have hcov_le : covol2 w ≤ 2 / Real.sqrt 3 := by
    let T : E2 ≃L[ℝ] E2 := basisEquiv2 hlin_w
    let Q0 : Set E2 := e2ProdEquiv '' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)
    let P0 : Set E2 := T '' Q0
    have hQ0_meas : MeasurableSet Q0 :=
      e2ProdEquiv.measurableEmbedding.measurableSet_image.mpr
        (measurableSet_Ico.prod measurableSet_Ico)
    have hP0_meas : MeasurableSet P0 :=
      T.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hQ0_meas
    have hQ0_vol : volume Q0 = 1 := by
      have : Q0 = e2ProdEquiv.symm ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :=
        e2ProdEquiv.toEquiv.image_eq_preimage_symm _
      rw [this, measurePreserving_e2ProdEquiv.symm.measure_preimage
        (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
      have hvol_prod : (volume : Measure (ℝ × ℝ)) (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = 1 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]
      exact hvol_prod
    have hP0_vol : volume P0 = ENNReal.ofReal (covol2 w) := by
      rw [Measure.addHaar_image_continuousLinearEquiv, det_basisEquiv2 hlin_w,
        ← covol2_eq_abs_det2, hQ0_vol, mul_one]
    have hP0_sub (z : E2) (hz : z ∈ P0) : ‖z‖ ≤ ‖w 0‖ + ‖w 1‖ := by
      rcases hz with ⟨u, ⟨⟨a, b⟩, ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, rfl⟩, rfl⟩
      have hu0 : (e2ProdEquiv (a, b)) 0 = a := by simp [e2ProdEquiv_apply]
      have hu1 : (e2ProdEquiv (a, b)) 1 = b := by simp [e2ProdEquiv_apply]
      change ‖(e2ProdEquiv (a, b)) 0 • w 0 + (e2ProdEquiv (a, b)) 1 • w 1‖ ≤ _
      rw [hu0, hu1]
      calc ‖a • w 0 + b • w 1‖ ≤ ‖a • w 0‖ + ‖b • w 1‖ := norm_add_le _ _
        _ = |a| * ‖w 0‖ + |b| * ‖w 1‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 1 * ‖w 0‖ + 1 * ‖w 1‖ := by
            rw [abs_of_nonneg ha0, abs_of_nonneg hb0]
            nlinarith [norm_nonneg (w 0), norm_nonneg (w 1)]
        _ = ‖w 0‖ + ‖w 1‖ := by ring
    let diam : ℝ := ‖w 0‖ + ‖w 1‖ + 1
    have hcard_vol (R : ℝ) (hR : 0 < R) :
        ((N.window R).card : ℝ) * covol2 w ≤ Real.pi * (R + diam) ^ 2 := by
      -- Translate `P0` by each `N.pos i` for `i ∈ N.window R`: pairwise disjoint, inside `ball 0 (R + diam)`!
      let piece : N.Site → Set E2 := fun i => (fun z => N.pos i + z) '' P0
      have hdisj : Set.PairwiseDisjoint (N.window R : Set N.Site) piece := by
        intro i _ j _ hij
        rw [Function.onFun, Set.disjoint_left]
        rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hx2⟩
        rcases hz₁ with ⟨u₁, ⟨⟨a₁, b₁⟩, ⟨⟨ha₁0, ha₁1⟩, ⟨hb₁0, hb₁1⟩⟩, rfl⟩, rfl⟩
        rcases hz₂ with ⟨u₂, ⟨⟨a₂, b₂⟩, ⟨⟨ha₂0, ha₂1⟩, ⟨hb₂0, hb₂1⟩⟩, rfl⟩, rfl⟩
        obtain ⟨n₁, hn₁⟩ := hL_sub (v i) (AddSubgroup.subset_closure ⟨i, rfl⟩)
        obtain ⟨n₂, hn₂⟩ := hL_sub (v j) (AddSubgroup.subset_closure ⟨j, rfl⟩)
        have hpos_i : N.pos i = y₀ + shift2 w n₁ := by dsimp only [v] at hn₁; rw [← hn₁]; abel
        have hpos_j : N.pos j = y₀ + shift2 w n₂ := by dsimp only [v] at hn₂; rw [← hn₂]; abel
        have heq_w : shift2 w n₁ + T (e2ProdEquiv (a₁, b₁)) = shift2 w n₂ + T (e2ProdEquiv (a₂, b₂)) := by
          rw [hpos_i, hpos_j] at hx2
          exact add_left_cancel (a := y₀) (by rw [← add_assoc, ← add_assoc]; exact hx2.symm)
        have h0 := congrArg (fun z : E2 => ⟪z, dualBasis2 w 0⟫_ℝ) heq_w
        have h1 := congrArg (fun z : E2 => ⟪z, dualBasis2 w 1⟫_ℝ) heq_w
        have hlin_w' : LinearIndependent ℝ w := hlin_w
        have hT0 (a b : ℝ) : ⟪T (e2ProdEquiv (a, b)), dualBasis2 w 0⟫_ℝ = a := by
          change ⟪(e2ProdEquiv (a, b)) 0 • w 0 + (e2ProdEquiv (a, b)) 1 • w 1, dualBasis2 w 0⟫_ℝ = a
          rw [inner_add_left, inner_smul_left, inner_smul_left]
          simp only [e2ProdEquiv_apply, RCLike.conj_to_real, dualBasis2_inner hlin_w',
            Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]; norm_num
        have hT1 (a b : ℝ) : ⟪T (e2ProdEquiv (a, b)), dualBasis2 w 1⟫_ℝ = b := by
          change ⟪(e2ProdEquiv (a, b)) 0 • w 0 + (e2ProdEquiv (a, b)) 1 • w 1, dualBasis2 w 1⟫_ℝ = b
          rw [inner_add_left, inner_smul_left, inner_smul_left]
          simp only [e2ProdEquiv_apply, RCLike.conj_to_real, dualBasis2_inner hlin_w',
            Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]; norm_num
        have hS0 (n : Fin 2 → ℤ) : ⟪shift2 w n, dualBasis2 w 0⟫_ℝ = (n 0 : ℝ) := by
          unfold shift2; rw [inner_add_left, inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real, dualBasis2_inner hlin_w']; norm_num
        have hS1 (n : Fin 2 → ℤ) : ⟪shift2 w n, dualBasis2 w 1⟫_ℝ = (n 1 : ℝ) := by
          unfold shift2; rw [inner_add_left, inner_smul_left, inner_smul_left]
          simp only [RCLike.conj_to_real, dualBasis2_inner hlin_w']; norm_num
        simp only [inner_add_left, hS0, hS1, hT0, hT1] at h0 h1
        have hn0 : n₁ 0 = n₂ 0 := by
          have hlt : |((n₁ 0 - n₂ 0 : ℤ) : ℝ)| < 1 := by push_cast; rw [abs_lt]; constructor <;> linarith
          have hlt' : |(n₁ 0 - n₂ 0 : ℤ)| < 1 := by exact_mod_cast hlt
          have h0' : n₁ 0 - n₂ 0 = 0 := abs_lt.mp hlt' |> fun ⟨hA, hB⟩ => by omega
          omega
        have hn1 : n₁ 1 = n₂ 1 := by
          have hlt : |((n₁ 1 - n₂ 1 : ℤ) : ℝ)| < 1 := by push_cast; rw [abs_lt]; constructor <;> linarith
          have hlt' : |(n₁ 1 - n₂ 1 : ℤ)| < 1 := by exact_mod_cast hlt
          have h0' : n₁ 1 - n₂ 1 = 0 := abs_lt.mp hlt' |> fun ⟨hA, hB⟩ => by omega
          omega
        have hneq : n₁ = n₂ := by funext k; fin_cases k <;> assumption
        exact hij (hsimple (by rw [hpos_i, hpos_j, hneq]))
      have hsub_ball : (⋃ i ∈ N.window R, piece i) ⊆ Metric.ball (0 : E2) (R + diam) := by
        rintro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, z, hz, rfl⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hni : ‖N.pos i‖ < R := Config2.mem_window.mp hi
        have hzi : ‖z‖ ≤ ‖w 0‖ + ‖w 1‖ := hP0_sub z hz
        calc ‖N.pos i + z‖ ≤ ‖N.pos i‖ + ‖z‖ := norm_add_le _ _
          _ < R + diam := by dsimp only [diam]; linarith
      have hvol_le : (∑ i ∈ N.window R, volume (piece i)) ≤ volume (Metric.ball (0 : E2) (R + diam)) := by
        rw [← measure_biUnion_finset hdisj (fun i _ =>
          (measurableEmbedding_addLeft (N.pos i)).measurableSet_image.mpr hP0_meas)]
        exact measure_mono hsub_ball
      have hpiece_vol (i : N.Site) : volume (piece i) = ENNReal.ofReal (covol2 w) := by
        have hpre : piece i = (fun z => -N.pos i + z) ⁻¹' P0 := by
          ext x; simp only [piece, Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa using hz
          · intro hx; exact ⟨-N.pos i + x, hx, by abel⟩
        rw [hpre, (measurePreserving_add_left volume (-N.pos i)).measure_preimage hP0_meas.nullMeasurableSet,
          hP0_vol]
      have hball_vol : volume (Metric.ball (0 : E2) (R + diam)) =
          ENNReal.ofReal (Real.pi * (R + diam) ^ 2) := by
        rw [EuclideanSpace.volume_ball]
        simp only [Fintype.card_fin]
        have hpos_r : 0 ≤ R + diam := by dsimp only [diam]; linarith [norm_nonneg (w 0), norm_nonneg (w 1)]
        have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
          have : (((2 : ℕ) : ℝ) / 2 + 1) = (1 : ℝ) + 1 := by norm_num
          rw [this, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, one_mul]
        rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le,
          ← ENNReal.ofReal_pow hpos_r, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hpiece_vol] at hvol_le
      rw [Finset.sum_const, nsmul_eq_mul, hball_vol,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
    -- Divide by `π * R²` and send `R → ∞` using `hdens`.
    by_contra hgt
    push Not at hgt
    have hα_cov : 1 < alpha * covol2 w := by
      have : 2 / Real.sqrt 3 = alpha⁻¹ := by unfold alpha; field_simp
      rw [this] at hgt
      have := mul_lt_mul_of_pos_left hgt hα_pos
      rwa [mul_inv_cancel₀ hα_pos.ne'] at this
    let ε : ℝ := (alpha * covol2 w - 1) / (4 * covol2 w)
    have hcov_pos : 0 < covol2 w := covol2_pos_of_linIndep hlin_w
    have hε_pos : 0 < ε := by positivity
    have hstep_gap : 0 < (alpha - ε) * covol2 w - 1 := by
      dsimp only [ε]; field_simp [hcov_pos.ne']; linarith
    let δgap : ℝ := (alpha - ε) * covol2 w - 1
    let R₀ : ℝ := max 1 ((2 * diam + diam ^ 2) / δgap + 1)
    obtain ⟨R, hR, hge⟩ := hdens ε hε_pos R₀
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR2 : (2 * diam + diam ^ 2) / δgap < R := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hR)
    have h1 := hcard_vol R (by linarith)
    have h2 : (alpha - ε) * Real.pi * R ^ 2 * covol2 w ≤ Real.pi * (R + diam) ^ 2 :=
      (mul_le_mul_of_nonneg_right hge hcov_pos.le).trans h1
    have h3 : (alpha - ε) * covol2 w * R ^ 2 ≤ (R + diam) ^ 2 := by
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      nlinarith
    have h4 : δgap * R ^ 2 ≤ 2 * diam * R + diam ^ 2 := by dsimp only [δgap]; nlinarith
    have h5 : 2 * diam * R + diam ^ 2 ≤ (2 * diam + diam ^ 2) * R := by
      have hd_nn : 0 ≤ diam := by dsimp only [diam]; linarith [norm_nonneg (w 0), norm_nonneg (w 1)]
      nlinarith
    have h6 : δgap * R ≤ 2 * diam + diam ^ 2 := by nlinarith
    have h7 : R ≤ (2 * diam + diam ^ 2) / δgap := (le_div_iff₀ hstep_gap).mpr (by linarith)
    linarith
  -- Step 8: `covol2 w ≤ 2/√3` forces `D₀ = 3` and `covol2 w = 2/√3`.
  have hD₀_eq3 : D₀ = 3 := by
    have hsq : (D₀ : ℝ) ≤ 3 := by
      rw [← hD₀, ← sq_abs, ← covol2_eq_abs_det2]
      have hcov_nn : 0 ≤ covol2 w := abs_nonneg _
      have hsq_le : covol2 w ^ 2 ≤ (2 / Real.sqrt 3) ^ 2 :=
        pow_le_pow_left₀ hcov_nn hcov_le 2
      rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq_le
      linarith
    have : D₀ ≤ 3 := by exact_mod_cast hsq
    omega
  have hcov_eq : covol2 w = 2 / Real.sqrt 3 := by
    have hsq : covol2 w ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
      rw [covol2_eq_abs_det2, sq_abs]
      have hD3 : (9 / 4 : ℝ) * det2 w ^ 2 = 3 := by
        change (9 / 4 : ℝ) * det2 ![w₀, w₁] ^ 2 = 3
        rw [hD₀]; exact_mod_cast hD₀_eq3
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    have hcov_nn : 0 ≤ covol2 w := abs_nonneg _
    nlinarith [show (0 : ℝ) < 2 / Real.sqrt 3 by positivity]
  -- Step 9: Rescale `w` by `√3 / 2` and apply `lattice2_covol_eq_alpha_triangular`!
  let s : ℝ := Real.sqrt 3 / 2
  have hs_pos : 0 < s := by positivity
  let w1 : Fin 2 → E2 := fun i => s • w i
  have hw1_lin : LinearIndependent ℝ w1 := by
    apply linIndep_of_det2_ne_zero
    have hdet : det2 w1 = s ^ 2 * det2 w := by simp [det2, w1]; ring
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero 2 hs_pos.ne') (det2_ne_zero_of_linIndep hlin_w)
  have hw1_min : ∀ n : Fin 2 → ℤ, n ≠ 0 → 1 ≤ ‖shift2 w1 n‖ := by
    intro n hn
    have hsh : shift2 w1 n = s • shift2 w n := by
      unfold shift2; dsimp only [w1]; rw [smul_add, smul_comm (n 0 : ℝ) s, smul_comm (n 1 : ℝ) s]
    have hmem : shift2 w n ∈ L := by
      simp only [shift2, w, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_smul_eq_zsmul]
      exact L.add_mem (L.zsmul_mem hw₀ (n 0)) (L.zsmul_mem hw₁ (n 1))
    obtain ⟨k, hk⟩ := hL_sq (shift2 w n) hmem
    have hne0 : shift2 w n ≠ 0 := by
      intro h0
      have hsum0 : ∑ i : Fin 2, (n i : ℝ) • w i = 0 := by
        rw [Fin.sum_univ_two]; exact h0
      have hlin := Fintype.linearIndependent_iff.mp hlin_w (fun i => (n i : ℝ)) hsum0
      apply hn; funext i; exact Int.cast_eq_zero.mp (hlin i)
    have hk_pos : 0 < k := by
      have : 0 < ‖shift2 w n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne0)
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hsq1 : 1 ≤ ‖shift2 w1 n‖ ^ 2 := by
      rw [hsh, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, hk]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      dsimp only [s]; rw [div_pow, h3]; nlinarith
    nlinarith [norm_nonneg (shift2 w1 n)]
  have hw1_cov : covol2 w1 = alpha := by
    have hdet : det2 w1 = s ^ 2 * det2 w := by simp [det2, w1]; ring
    rw [covol2_eq_abs_det2, hdet, abs_mul, abs_of_nonneg (sq_nonneg s),
      ← covol2_eq_abs_det2, hcov_eq]
    dsimp only [s]; unfold alpha
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  obtain ⟨b1, hb1_tri, hb1_range⟩ := lattice2_covol_eq_alpha_triangular hw1_lin hw1_min hw1_cov
  let b : Fin 2 → E2 := fun i => s⁻¹ • b1 i
  have hs_inv : s⁻¹ = 2 / Real.sqrt 3 := by dsimp only [s]; field_simp
  refine ⟨y₀, b, ?_, ?_⟩
  · refine ⟨by positivity, ?_, ?_, ?_⟩
    · dsimp only [b]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hb1_tri.2.1, mul_one, hs_inv]
    · dsimp only [b]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hb1_tri.2.2.1, mul_one, hs_inv]
    · simp only [b, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hb1_tri.2.2.2, hs_inv]
      ring
  · intro i
    obtain ⟨n, hn⟩ := hL_sub (v i) (AddSubgroup.subset_closure ⟨i, rfl⟩)
    have hmem : shift2 w1 n ∈ Set.range (shift2 b1) := by
      rw [hb1_range]; exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    refine ⟨m, ?_⟩
    have hsm : shift2 w n = shift2 b m := by
      have h1 : shift2 w1 n = s • shift2 w n := by
        unfold shift2; dsimp only [w1]; rw [smul_add, smul_comm (n 0 : ℝ) s, smul_comm (n 1 : ℝ) s]
      have h2 : shift2 b m = s⁻¹ • shift2 b1 m := by
        unfold shift2; dsimp only [b]; rw [smul_add, smul_comm (m 0 : ℝ) s⁻¹, smul_comm (m 1 : ℝ) s⁻¹]
      rw [h2, hm, h1, inv_smul_smul₀ hs_pos.ne']
    rw [← hsm, ← hn]; simp [v, y₀]

/-- **2D lattice compactness:** bases with uniform covolume upper bound and positive shortest
vector lower bound have a subsequence whose reduced bases converge to a full-rank basis. -/
theorem lattice2_compactness {b : ℕ → Fin 2 → E2} {C c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hb : ∀ k, LinearIndependent ℝ (b k))
    (hcov : ∀ k, covol2 (b k) ≤ C)
    (hmin : ∀ k (n : Fin 2 → ℤ), n ≠ 0 → c₀ ≤ ‖shift2 (b k) n‖) :
    ∃ (s : ℕ → ℕ) (b' : ℕ → Fin 2 → E2) (b_lim : Fin 2 → E2),
      StrictMono s ∧
      LinearIndependent ℝ b_lim ∧
      covol2 b_lim ≤ C ∧
      (∀ k, Set.range (shift2 (b' k)) = Set.range (shift2 (b (s k)))) ∧
      (∀ i : Fin 2, Tendsto (fun k => b' k i) atTop (𝓝 (b_lim i))) := by
  have hred (k : ℕ) := exists_reduced_basis2 (hb k)
  choose r hr_lin hr_range hr_cov hr_le hr_in0 hr_inhalf hr_min using hred
  -- Both `‖r k 0‖` and `‖r k 1‖` are uniformly bounded above!
  have hr_ge (k : ℕ) : c₀ ≤ ‖r k 0‖ := by
    have hmem : r k 0 ∈ Set.range (shift2 (b k)) := by
      rw [← hr_range k]; exact ⟨![1, 0], by simp [shift2]⟩
    obtain ⟨n, hn⟩ := hmem
    have hn_ne : n ≠ 0 := by
      intro h; rw [h] at hn; simp [shift2] at hn
      have hlin := Fintype.linearIndependent_iff.mp (hr_lin k) ![1, 0]
        (by simp [Fin.sum_univ_two, hn.symm])
      have := hlin 0; norm_num at this
    rw [← hn]; exact hmin k n hn_ne
  have hC_pos : 0 < C := lt_of_lt_of_le (covol2_pos_of_linIndep (hb 0)) (hcov 0)
  let M : ℝ := 2 * C / c₀
  have hr1_le (k : ℕ) : ‖r k 1‖ ≤ M := by
    have hdet := det2_sq_eq (r k)
    rw [← sq_abs, ← covol2_eq_abs_det2, hr_cov k] at hdet
    have h1 : ⟪r k 0, r k 1⟫_ℝ ^ 2 ≤ ‖r k 0‖ ^ 2 * ‖r k 1‖ ^ 2 / 4 := by
      have : ⟪r k 0, r k 1⟫_ℝ ≤ ‖r k 0‖ * ‖r k 1‖ / 2 := by
        have := hr_inhalf k
        nlinarith [hr_le k, norm_nonneg (r k 0), norm_nonneg (r k 1)]
      nlinarith [hr_in0 k]
    have h2 : (3 / 4 : ℝ) * ‖r k 0‖ ^ 2 * ‖r k 1‖ ^ 2 ≤ C ^ 2 := by
      have hc := hcov k; nlinarith [covol2_pos_of_linIndep (hb k)]
    have h3 : (1 / 4 : ℝ) * c₀ ^ 2 * ‖r k 1‖ ^ 2 ≤ C ^ 2 := by
      have h0sq : c₀ ^ 2 ≤ ‖r k 0‖ ^ 2 := by nlinarith [hr_ge k]
      nlinarith [sq_nonneg ‖r k 1‖]
    have h4 : c₀ * ‖r k 1‖ ≤ 2 * C := by nlinarith [norm_nonneg (r k 1)]
    exact (le_div_iff₀ hc₀).mpr (by linarith)
  have hr0_le (k : ℕ) : ‖r k 0‖ ≤ M := (hr_le k).trans (hr1_le k)
  let K : Set (Fin 2 → E2) := Set.univ.pi fun _ => Metric.closedBall (0 : E2) M
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hr_mem (k : ℕ) : r k ∈ K := by
    intro i _
    rw [Metric.mem_closedBall, dist_zero_right]
    fin_cases i
    · exact hr0_le k
    · exact hr1_le k
  obtain ⟨b_lim, _, s, hs, ht⟩ := hK.tendsto_subseq hr_mem
  have ht_i (i : Fin 2) : Tendsto (fun k => r (s k) i) atTop (𝓝 (b_lim i)) :=
    tendsto_pi_nhds.mp ht i
  have hcov_lim : Tendsto (fun k => covol2 (r (s k))) atTop (𝓝 (covol2 b_lim)) := by
    have hcoord (i j : Fin 2) : Tendsto (fun k => (r (s k) i) j) atTop (𝓝 ((b_lim i) j)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).tendsto _).comp (ht_i i)
    unfold covol2
    exact (((hcoord 0 0).mul (hcoord 1 1)).sub ((hcoord 0 1).mul (hcoord 1 0))).abs
  have hcov_le : covol2 b_lim ≤ C :=
    le_of_tendsto hcov_lim (Eventually.of_forall fun k => by rw [hr_cov]; exact hcov (s k))
  have hcov_ge : (Real.sqrt 3 / 2) * c₀ ^ 2 ≤ covol2 b_lim := by
    refine ge_of_tendsto hcov_lim (Eventually.of_forall fun k => ?_)
    have hdet := det2_sq_eq (r (s k))
    rw [← sq_abs, ← covol2_eq_abs_det2] at hdet
    have h1 : ⟪r (s k) 0, r (s k) 1⟫_ℝ ^ 2 ≤ ‖r (s k) 0‖ ^ 4 / 4 := by
      have := hr_inhalf (s k); have := hr_in0 (s k); nlinarith
    have h2 : ‖r (s k) 0‖ ^ 2 ≤ ‖r (s k) 1‖ ^ 2 := by
      have := hr_le (s k); nlinarith [norm_nonneg (r (s k) 0), norm_nonneg (r (s k) 1)]
    have h3 : (3 / 4 : ℝ) * c₀ ^ 4 ≤ covol2 (r (s k)) ^ 2 := by
      have hc0sq : c₀ ^ 2 ≤ ‖r (s k) 0‖ ^ 2 := by nlinarith [hr_ge (s k)]
      nlinarith
    have h4 : ((Real.sqrt 3 / 2) * c₀ ^ 2) ^ 2 = (3 / 4 : ℝ) * c₀ ^ 4 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    have hcov_nonneg : 0 ≤ covol2 (r (s k)) := abs_nonneg _
    nlinarith only [h3, h4, hcov_nonneg, show (0 : ℝ) < (Real.sqrt 3 / 2) * c₀ ^ 2 by positivity]
  have hlin_lim : LinearIndependent ℝ b_lim := by
    apply linIndep_of_det2_ne_zero
    intro h0
    have : covol2 b_lim = 0 := by rw [covol2_eq_abs_det2, h0, abs_zero]
    linarith [show (0 : ℝ) < (Real.sqrt 3 / 2) * c₀ ^ 2 by positivity]
  exact ⟨s, fun k => r (s k), b_lim, hs, hlin_lim, hcov_le, fun k => hr_range (s k), ht_i⟩

end PlanarProj
