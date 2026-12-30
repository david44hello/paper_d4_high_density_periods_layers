-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Frequency

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap

/-- The matrix whose columns are the period vectors. -/
def latticeMatrix (b : Fin 4 → E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => b j i

theorem latticeMatrix_apply (b : Fin 4 → E4) (y : E4) :
    (latticeMatrix b).toEuclideanLin y = ∑ i : Fin 4, y i • b i := by
  ext j
  rw [toEuclideanLin_apply_coord]
  simp [latticeMatrix, Fin.sum_univ_four, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Independence of the periods gives an inverse matrix through basis coordinates. -/
theorem latticeMatrix_det_ne_zero (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    (latticeMatrix b).det ≠ 0 := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by
    simp [finrank_euclideanSpace]
  let B : Module.Basis (Fin 4) ℝ E4 :=
    basisOfLinearIndependentOfCardEqFinrank hb hcard
  have hBi : ∀ i : Fin 4, B i = b i := fun i => by simp [B]
  let u : Fin 4 → E4 := fun j =>
    WithLp.toLp 2 (fun i : Fin 4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => B.repr (u j) i
  have hact (y : E4) :
      (latticeMatrix b).toEuclideanLin
        (WithLp.toLp 2 (fun i : Fin 4 => B.repr y i)) = y := by
    rw [latticeMatrix_apply]
    simpa only [WithLp.ofLp_toLp, hBi] using B.sum_repr y
  have hright : latticeMatrix b * C = 1 := by
    ext i j
    have h := congrArg (fun z : E4 => z i) (hact (u j))
    simpa only [Matrix.mul_apply, C, Matrix.of_apply, u,
      toEuclideanLin_apply_coord, WithLp.ofLp_toLp] using h
  have hprod : (latticeMatrix b).det * C.det = 1 := by
    rw [← Matrix.det_mul, hright, Matrix.det_one]
  intro hz
  rw [hz, zero_mul] at hprod
  exact zero_ne_one hprod

/-- An invertible real matrix acting on Euclidean four-space. -/
def latticeMatrixEquiv (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsUnit A.det) :
    E4 ≃L[ℝ] E4 := by
  have hmul : ∀ M N : Matrix (Fin 4) (Fin 4) ℝ, ∀ y : E4,
      (M * N).toEuclideanLin y = M.toEuclideanLin (N.toEuclideanLin y) := by
    intro M N y
    ext i
    simp only [toEuclideanLin_apply_coord, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  exact LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := A.toEuclideanLin
      invFun := A⁻¹.toEuclideanLin
      left_inv := fun y => by
        change A⁻¹.toEuclideanLin (A.toEuclideanLin y) = y
        rw [← hmul, Matrix.nonsing_inv_mul A hA]
        simp
      right_inv := fun y => by
        change A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y
        rw [← hmul, Matrix.mul_nonsing_inv A hA]
        simp }

/-- The linear change of variables from standard coordinates to period coordinates. -/
def latticeLinearEquiv (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    E4 ≃L[ℝ] E4 :=
  latticeMatrixEquiv (latticeMatrix b) (latticeMatrix_det_ne_zero b hb).isUnit

theorem latticeLinearEquiv_apply (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (y : E4) :
    latticeLinearEquiv b hb y = ∑ i : Fin 4, y i • b i :=
  latticeMatrix_apply b y

theorem latticeLinearEquiv_intVec (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (n : Fin 4 → ℤ) :
    latticeLinearEquiv b hb (intVec n) = latticeShift b n :=
  latticeMatrix_apply b (intVec n)

/-- The transpose records the four inner products with the period vectors. -/
def latticeTransposeEquiv (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    E4 ≃L[ℝ] E4 :=
  latticeMatrixEquiv ((latticeMatrix b)ᵀ) (by
    rw [Matrix.det_transpose]
    exact (latticeMatrix_det_ne_zero b hb).isUnit)

theorem latticeTransposeEquiv_apply (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (ξ : E4) (i : Fin 4) :
    (latticeTransposeEquiv b hb ξ) i = ⟪ξ, b i⟫_ℝ := by
  change (((latticeMatrix b)ᵀ).toEuclideanLin ξ) i = _
  rw [toEuclideanLin_apply_coord, EuclideanSpace.inner_eq_star_dotProduct]
  simp [latticeMatrix, dotProduct, mul_comm]

theorem latticeLinearEquiv_inner (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (y ξ : E4) :
    ⟪latticeLinearEquiv b hb y, ξ⟫_ℝ =
      ⟪y, latticeTransposeEquiv b hb ξ⟫_ℝ := by
  change ⟪(latticeMatrix b).toEuclideanLin y, ξ⟫_ℝ =
    ⟪y, ((latticeMatrix b)ᵀ).toEuclideanLin ξ⟫_ℝ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    toEuclideanLin_apply_coord, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The dual lattice, including its zero frequency. -/
abbrev LatticeDual (b : Fin 4 → E4) :=
  {ξ : E4 // ∀ i : Fin 4, ∃ m : ℤ, ⟪ξ, b i⟫_ℝ = m}

/-- Integer coordinates parametrize the dual lattice by the inverse transpose. -/
def latticeDualEquiv (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    (Fin 4 → ℤ) ≃ LatticeDual b := by
  let T : E4 ≃L[ℝ] E4 := latticeTransposeEquiv b hb
  have hcoord (m : Fin 4 → ℤ) (i : Fin 4) :
      ⟪T.symm (intVec m), b i⟫_ℝ = (m i : ℝ) := by
    rw [← latticeTransposeEquiv_apply b hb]
    exact congrArg (fun y : E4 => y i) (T.apply_symm_apply (intVec m))
  let site : (Fin 4 → ℤ) → LatticeDual b := fun m =>
    ⟨T.symm (intVec m), fun i => ⟨m i, hcoord m i⟩⟩
  refine Equiv.ofBijective site ⟨?_, ?_⟩
  · intro m n h
    have hv : T.symm (intVec m) = T.symm (intVec n) :=
      congrArg (fun ξ : LatticeDual b => ξ.val) h
    exact intVec_injective (T.symm.injective hv)
  · intro ξ
    let m : Fin 4 → ℤ := fun i => (ξ.property i).choose
    refine ⟨m, Subtype.ext ?_⟩
    change T.symm (intVec m) = ξ.val
    apply T.injective
    rw [T.apply_symm_apply]
    ext i
    change (m i : ℝ) = (latticeTransposeEquiv b hb ξ.val) i
    rw [latticeTransposeEquiv_apply]
    exact (ξ.property i).choose_spec.symm

theorem latticeDualEquiv_val (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (m : Fin 4 → ℤ) :
    (latticeDualEquiv b hb m).val =
      (latticeTransposeEquiv b hb).symm (intVec m) := rfl

theorem latticeTransposeEquiv_dual (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (m : Fin 4 → ℤ) :
    latticeTransposeEquiv b hb (latticeDualEquiv b hb m).val = intVec m := by
  rw [latticeDualEquiv_val, (latticeTransposeEquiv b hb).apply_symm_apply]

theorem latticeDualEquiv_inner (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (m : Fin 4 → ℤ) (i : Fin 4) :
    ⟪(latticeDualEquiv b hb m).val, b i⟫_ℝ = (m i : ℝ) := by
  rw [← latticeTransposeEquiv_apply b hb]
  exact congrArg (fun y : E4 => y i) (latticeTransposeEquiv_dual b hb m)

private theorem lattice_det_toEuclideanLin (A : Matrix (Fin 4) (Fin 4) ℝ) :
    LinearMap.det A.toEuclideanLin = A.det := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  have hconj : A.toEuclideanLin =
      e.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap) := by
    ext v i
    simp [e, toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct]
  rw [hconj, LinearMap.det_conj, Matrix.det_mulVecLin]

/-- The volume of the half-open period cell is the absolute determinant. -/
theorem volume_real_latticeFundDomain (b : Fin 4 → E4) :
    volume.real (latticeFundDomain b) = |(latticeMatrix b).det| := by
  let cube : Set E4 := {y : E4 | ∀ i : Fin 4, 0 ≤ y i ∧ y i < 1}
  have himg : latticeFundDomain b = (latticeMatrix b).toEuclideanLin '' cube := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨WithLp.toLp 2 t, fun i => ht i, ?_⟩
      exact latticeMatrix_apply b (WithLp.toLp 2 t)
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun i => y i, fun i => hy i, latticeMatrix_apply b y⟩
  have hcube : volume cube = 1 := by
    have heq : cube = (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹'
        Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1) := by
      ext y
      simp [cube, Set.mem_pi, Set.mem_Ico]
    have hmp := PiLp.volume_preserving_ofLp (Fin 4)
    have hmeas : MeasurableSet
        (Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hvol : volume (Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)) = 1 := by
      rw [Real.volume_pi_Ico]
      simp
    rw [heq, hmp.measure_preimage hmeas.nullMeasurableSet, hvol]
  rw [Measure.real_def, himg,
    Measure.addHaar_image_linearMap volume (latticeMatrix b).toEuclideanLin cube,
    lattice_det_toEuclideanLin, hcube, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem volume_real_latticeFundDomain_pos (b : Fin 4 → E4)
    (hb : LinearIndependent ℝ b) :
    0 < volume.real (latticeFundDomain b) := by
  rw [volume_real_latticeFundDomain]
  exact abs_pos.mpr (latticeMatrix_det_ne_zero b hb)

/-- Pushforward of Lebesgue measure by the period matrix. -/
theorem latticeLinearEquiv_map_volume (b : Fin 4 → E4) (hb : LinearIndependent ℝ b) :
    Measure.map (latticeLinearEquiv b hb) volume =
      ENNReal.ofReal ((volume.real (latticeFundDomain b))⁻¹) • (volume : Measure E4) := by
  ext s hs
  rw [Measure.map_apply (latticeLinearEquiv b hb).continuous.measurable hs,
    smul_apply, smul_eq_mul]
  have hpre : (latticeLinearEquiv b hb : E4 → E4) ⁻¹' s =
      ((latticeMatrix b)⁻¹).toEuclideanLin '' s := by
    ext y
    constructor
    · intro hy
      exact ⟨latticeLinearEquiv b hb y, hy,
        (latticeLinearEquiv b hb).symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩
      change latticeLinearEquiv b hb ((latticeLinearEquiv b hb).symm z) ∈ s
      rw [(latticeLinearEquiv b hb).apply_symm_apply]
      exact hz
  rw [hpre, Measure.addHaar_image_linearMap volume ((latticeMatrix b)⁻¹).toEuclideanLin s,
    lattice_det_toEuclideanLin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    abs_inv, volume_real_latticeFundDomain]

/-- Fourier transformation under the linear change of period coordinates. -/
theorem fourier_latticeLinearEquiv (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (f : 𝓢(E4, ℂ)) (ξ : E4) :
    (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (latticeLinearEquiv b hb) f))
        (latticeTransposeEquiv b hb ξ) =
      ((volume.real (latticeFundDomain b))⁻¹ : ℝ) • (𝓕 f) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq']
  let H : E4 → ℂ := fun y =>
    Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f y
  have hH : Continuous H := by
    dsimp only [H]
    exact (Continuous.cexp (by fun_prop)).smul f.continuous
  have h := integral_map (latticeLinearEquiv b hb).continuous.measurable.aemeasurable
    (f := H) (μ := (volume : Measure E4)) hH.aestronglyMeasurable
  have hpos : 0 < (volume.real (latticeFundDomain b))⁻¹ :=
    inv_pos.mpr (volume_real_latticeFundDomain_pos b hb)
  rw [latticeLinearEquiv_map_volume b hb, integral_smul_measure,
    ENNReal.toReal_ofReal hpos.le] at h
  refine Eq.trans ?_ h.symm
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [H]
  rw [latticeLinearEquiv_inner b hb]
  rfl

/-- Translation by `x` in the argument gives the positive Fourier phase. -/
theorem fourier_lattice_translate (f : 𝓢(E4, ℂ)) (x ξ : E4) :
    (𝓕 (SchwartzMap.compSubConstCLM ℂ (-x) f)) ξ =
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) * (𝓕 f) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq']
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure E4))
    (fun y : E4 =>
      Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f y) (-x)
  rw [← hshift, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add,
    inner_add_left, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The Schwartz function in standard integer coordinates for a translated lattice. -/
def latticePullback (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (f : 𝓢(E4, ℂ)) (x : E4) : 𝓢(E4, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (latticeLinearEquiv b hb)
    (SchwartzMap.compSubConstCLM ℂ (-x) f)

theorem latticePullback_intVec (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (f : 𝓢(E4, ℂ)) (x : E4) (n : Fin 4 → ℤ) :
    latticePullback b hb f x (intVec n) = f (x + latticeShift b n) := by
  change (SchwartzMap.compSubConstCLM ℂ (-x) f)
    (latticeLinearEquiv b hb (intVec n)) = _
  rw [SchwartzMap.compSubConstCLM_apply, latticeLinearEquiv_intVec b hb n,
    sub_neg_eq_add, add_comm]

theorem fourier_latticePullback_intVec (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (f : 𝓢(E4, ℂ)) (x : E4) (m : Fin 4 → ℤ) :
    (𝓕 (latticePullback b hb f x)) (intVec m) =
      ((volume.real (latticeFundDomain b))⁻¹ : ℝ) •
        (Complex.exp (2 * Real.pi * Complex.I *
          (⟪x, (latticeDualEquiv b hb m).val⟫_ℝ : ℂ)) *
          (𝓕 f) (latticeDualEquiv b hb m).val) := by
  have h := fourier_latticeLinearEquiv b hb
    (SchwartzMap.compSubConstCLM ℂ (-x) f) (latticeDualEquiv b hb m).val
  rw [latticeTransposeEquiv_dual b hb m, fourier_lattice_translate] at h
  exact h

/-- Absolute summability on every translate of the period lattice. -/
theorem summable_lattice_norm_schwartz (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (f : 𝓢(E4, ℂ)) (x : E4) :
    Summable fun n : Fin 4 → ℤ => ‖f (x + latticeShift b n)‖ := by
  have h := summable_int4_norm_schwartz (latticePullback b hb f x) 0
  simpa only [add_zero, latticePullback_intVec] using h

theorem summable_lattice_schwartz (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (f : 𝓢(E4, ℂ)) (x : E4) :
    Summable fun n : Fin 4 → ℤ => f (x + latticeShift b n) :=
  Summable.of_norm (summable_lattice_norm_schwartz b hb f x)

/-- Absolute summability of a Schwartz function on the dual lattice. -/
theorem summable_latticeDual_norm_schwartz (b : Fin 4 → E4)
    (hb : LinearIndependent ℝ b) (f : 𝓢(E4, ℂ)) :
    Summable fun ξ : LatticeDual b => ‖f ξ.val‖ := by
  rw [← (latticeDualEquiv b hb).summable_iff]
  let g : 𝓢(E4, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (latticeTransposeEquiv b hb).symm f
  have h : Summable fun m : Fin 4 → ℤ => ‖g (intVec m)‖ := by
    simpa only [add_zero] using summable_int4_norm_schwartz g 0
  refine h.congr fun m => ?_
  change ‖g (intVec m)‖ = ‖f (latticeDualEquiv b hb m).val‖
  rw [latticeDualEquiv_val]
  rfl

theorem summable_latticeDual_schwartz (b : Fin 4 → E4)
    (hb : LinearIndependent ℝ b) (f : 𝓢(E4, ℂ)) :
    Summable fun ξ : LatticeDual b => f ξ.val :=
  Summable.of_norm (summable_latticeDual_norm_schwartz b hb f)

/-- Absolute summability of the phased Fourier series on the dual lattice. -/
theorem summable_dual_lattice_norm_schwartz (b : Fin 4 → E4)
    (hb : LinearIndependent ℝ b) (f : 𝓢(E4, ℂ)) (x : E4) :
    Summable fun ξ : {ξ : E4 // ∀ i, ∃ m : ℤ, ⟪ξ, b i⟫_ℝ = m} =>
      ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ.val⟫_ℝ : ℂ)) *
        (𝓕 f) ξ.val‖ := by
  have h := summable_latticeDual_norm_schwartz b hb
    (𝓕 (SchwartzMap.compSubConstCLM ℂ (-x) f))
  simpa only [fourier_lattice_translate] using h

theorem summable_dual_lattice_schwartz (b : Fin 4 → E4)
    (hb : LinearIndependent ℝ b) (f : 𝓢(E4, ℂ)) (x : E4) :
    Summable fun ξ : {ξ : E4 // ∀ i, ∃ m : ℤ, ⟪ξ, b i⟫_ℝ = m} =>
      Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ.val⟫_ℝ : ℂ)) *
        (𝓕 f) ξ.val :=
  Summable.of_norm (summable_dual_lattice_norm_schwartz b hb f x)

/-- Poisson summation for an arbitrary full-rank period lattice in four dimensions. -/
theorem poisson_lattice_schwartz (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (f : 𝓢(E4, ℂ)) (x : E4) :
    (∑' n : Fin 4 → ℤ, f (x + latticeShift b n)) =
      ((volume.real (latticeFundDomain b))⁻¹ : ℝ) •
        ∑' ξ : {ξ : E4 // ∀ i, ∃ m : ℤ, ⟪ξ, b i⟫_ℝ = m},
          Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ.val⟫_ℝ : ℂ)) *
            (𝓕 f) ξ.val := by
  have hp := poisson_Z4_schwartz (latticePullback b hb f x)
  simp_rw [latticePullback_intVec b hb f x] at hp
  rw [hp, Complex.real_smul, ← (latticeDualEquiv b hb).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have h := fourier_latticePullback_intVec b hb f x m
  rw [Complex.real_smul] at h
  exact h

/-- Poisson summation with convergence of the spatial series recorded as a `HasSum`. -/
theorem hasSum_lattice_schwartz (b : Fin 4 → E4) (hb : LinearIndependent ℝ b)
    (f : 𝓢(E4, ℂ)) (x : E4) :
    HasSum (fun n : Fin 4 → ℤ => f (x + latticeShift b n))
      (((volume.real (latticeFundDomain b))⁻¹ : ℝ) •
        ∑' ξ : {ξ : E4 // ∀ i, ∃ m : ℤ, ⟪ξ, b i⟫_ℝ = m},
          Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ.val⟫_ℝ : ℂ)) *
            (𝓕 f) ξ.val) := by
  rw [← poisson_lattice_schwartz b hb f x]
  exact (summable_lattice_schwartz b hb f x).hasSum

end FourierGaps
