-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PeriodicCounting
public import FourierGaps.Reference
public import FourierGaps.LatticePoisson
public import FourierGaps.Statistics

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory Filter
open scoped Topology ENNReal Matrix Classical

/-- The unit grid with one occurrence for each integer vector. -/
def gridConfig : Config where
  Site := Fin 4 → ℤ
  pos := intVec
  finite r := by
    obtain ⟨N, hN⟩ := exists_nat_gt r
    let B : Finset (Fin 4 → ℤ) :=
      Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine B.finite_toSet.subset ?_
    intro z hz
    change ‖intVec z‖ < r at hz
    change z ∈ B
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : |(z i : ℝ)| ≤ (N : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (intVec z) i).trans (hz.trans hN).le
    constructor
    · exact_mod_cast (abs_le.mp hi).1
    · exact_mod_cast (abs_le.mp hi).2

/-- Integer vectors in the open ball of radius `r`. -/
def grid (r : ℝ) : Finset (Fin 4 → ℤ) :=
  gridConfig.window r

@[simp] theorem mem_grid {r : ℝ} {z : Fin 4 → ℤ} :
    z ∈ grid r ↔ ‖intVec z‖ < r :=
  Config.mem_window (X := gridConfig) (r := r) (i := z)

/-- The columns of the identity matrix in Euclidean four-space. -/
def gridBasis (j : Fin 4) : E4 :=
  WithLp.toLp 2 (fun i : Fin 4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)

theorem gridBasis_matrix : latticeMatrix gridBasis = 1 := by
  ext i j
  rfl

theorem gridBasis_sum (x : E4) :
    (∑ i : Fin 4, x i • gridBasis i) = x := by
  rw [← latticeMatrix_apply gridBasis x, gridBasis_matrix]
  simp

/-- The unit grid has a single motif point at the origin. -/
def gridPresentation : Presentation gridConfig where
  basis := gridBasis
  size := 1
  motif := fun _ => 0
  label :=
    { toFun := fun p => p.2
      invFun := fun z => (0, z)
      left_inv := by
        rintro ⟨i, z⟩
        exact Prod.ext (Subsingleton.elim (0 : Fin 1) i) rfl
      right_inv := fun _ => rfl }
  independent := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have hz : WithLp.toLp 2 a = (0 : E4) :=
      (gridBasis_sum (WithLp.toLp 2 a)).symm.trans ha
    exact congrArg (fun x : E4 => x i) hz
  sites := by
    intro i z
    change intVec z = (0 : E4) + latticeShift gridBasis z
    rw [zero_add]
    exact (gridBasis_sum (intVec z)).symm

theorem grid_cell_volume :
    volume.real (latticeFundDomain gridPresentation.basis) = 1 := by
  change volume.real (latticeFundDomain gridBasis) = 1
  rw [volume_real_latticeFundDomain, gridBasis_matrix, Matrix.det_one, abs_one]

theorem grid_ball_pos (r : ℝ) (hr : 0 < r) :
    0 < volume.real (Metric.ball (0 : E4) r) :=
  ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
    measure_ball_lt_top.ne

theorem grid_ball_volume (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : E4) r) =
      r ^ 4 * volume.real (Metric.ball (0 : E4) 1) := by
  simp only [measureReal_def]
  rw [InnerProductSpace.volume_ball (0 : E4) r,
    InnerProductSpace.volume_ball (0 : E4) 1]
  have hdim : Module.finrank ℝ E4 = 4 := by
    simp [finrank_euclideanSpace]
  rw [hdim]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

/-- A fixed shift of the counting radius preserves unit density. -/
private theorem grid_shifted_density (s : ℝ) :
    Tendsto (fun r : ℝ => ((grid (r + s)).card : ℝ) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 1) := by
  have hd := gridPresentation.density_tendsto
  have hsize : gridPresentation.size = 1 := rfl
  rw [hsize, Nat.cast_one, grid_cell_volume, div_one] at hd
  have hshift : Tendsto (fun r : ℝ => r + s) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b - s)] with r hr
    exact sub_le_iff_le_add.mp hr
  have h := (hd.comp hshift).mul (ball_volume_ratio s)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hshift.eventually (eventually_gt_atTop (0 : ℝ))] with r hr
  exact div_mul_div_cancel₀ (grid_ball_pos (r + s) hr).ne'

/-- The leading coefficient of the shifted grid count is the unit ball volume. -/
theorem grid_count (s : ℝ) :
    Tendsto (fun n : ℕ => ((grid (n + s)).card : ℝ) / (n : ℝ) ^ 4)
      atTop (𝓝 (volume.real (Metric.ball (0 : E4) 1))) := by
  have hvol : Tendsto (fun r : ℝ =>
      volume.real (Metric.ball (0 : E4) r) / r ^ 4)
      atTop (𝓝 (volume.real (Metric.ball (0 : E4) 1))) := by
    refine (tendsto_const_nhds
      (x := volume.real (Metric.ball (0 : E4) 1))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    apply (eq_div_iff (pow_ne_zero 4 hr.ne')).mpr
    exact (mul_comm _ _).trans (grid_ball_volume r hr.le).symm
  have h := (grid_shifted_density s).mul hvol
  rw [one_mul] at h
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  refine (h.comp hn).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop (0 : ℝ))] with n hn0
  exact div_mul_div_cancel₀ (grid_ball_pos (n : ℝ) hn0).ne'

/-- The index of the half-open unit cube containing `x`. -/
def indexOf (x : E4) : Fin 4 → ℤ :=
  fun i => ⌊x i⌋

theorem grid_remainder (x : E4) :
    x - intVec (indexOf x) ∈ originCube := by
  intro i
  exact ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩

theorem index_in_grid (x : E4) (r : ℝ) (h : ‖x‖ < r) :
    indexOf x ∈ grid (r + 2) := by
  apply mem_grid.mpr
  have he : x - (x - intVec (indexOf x)) = intVec (indexOf x) := by
    abel
  have hb := norm_sub_le x (x - intVec (indexOf x))
  rw [he] at hb
  exact hb.trans_lt
    (add_lt_add_of_lt_of_le h (originCube_norm (grid_remainder x)))

end FourierGaps
