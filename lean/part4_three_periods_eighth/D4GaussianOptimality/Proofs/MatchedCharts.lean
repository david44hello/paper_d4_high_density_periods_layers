-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Defs
public import D4GaussianOptimality.Proofs.LatticeD4
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic

/-!
# Section 2: Lattice Charts and Delaunay Cross-Polytope Cells

Version 1.10. Isolate frame transport along a single matched edge from global regularity.
- Uniform `O(4)`-aligned 24-neighbor star labelings on every everywhere-`ε`-regular locally finite set `P`.
- Compatible reversible frame transport across edges, triangle consistency, and Delaunay cross-polytope
  cells (3 translation orbits per site, 24 cells per vertex, 6 cells per edge).
- Path-homotopy chart `Y : D₄ → P` and its piecewise-affine extension `Y : ℝ⁴ → ℝ⁴` on coned cells,
  yielding a globally bi-Lipschitz homeomorphism with `‖dist(∇Y, O(4))‖_∞ ≤ η(ε) → 0` and `Y(D₄) = P`.
- Rigidity: if every root edge of `Y` has length `√2`, then `Y` is a global isometry of `D₄` onto `P`.
-/

@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Classical

/-- The 24 canonical cross-polytope cell centers adjacent to `0 ∈ D₄`:
8 odd-sum integer centers `±e_i` (each having 8 vertices `c ± e_j`) and
16 half-integer centers `(±1/2, ±1/2, ±1/2, ±1/2)` (each having 8 even-parity vertices `c + (±1/2,...)`). -/
def cellCenter0 (k : Fin 24) : E4 :=
  if h : k.val < 8 then
    let i : Fin 4 := ⟨k.val / 2, by omega⟩
    let s : ℝ := if k.val % 2 = 0 then 1 else -1
    WithLp.toLp 2 fun j => if j = i then s else 0
  else
    let m : ℕ := k.val - 8
    WithLp.toLp 2 fun j => if (m / (2 ^ j.val)) % 2 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)

/-- Positively oriented orthonormal half-diagonal basis `u_i` of the `k`-th cross-polytope cell
incident to `0 ∈ D₄`, so the 8 vertices are `cellCenter0 k ± cellAxis0 k i ∈ D₄` and
`det (cellAxis0 k) = +1`. -/
def cellAxis0 (k : Fin 24) (i : Fin 4) : E4 :=
  if k.val < 8 then
    WithLp.toLp 2 fun j => if j = i then (1 : ℝ) else 0
  else
    let c := cellCenter0 k
    let p : ℝ := (2 * c 0) * (2 * c 1) * (2 * c 2) * (2 * c 3)
    let flip : ℝ := if i = 0 ∧ p = 1 then -1 else 1
    WithLp.toLp 2 fun j => flip * (2 * H4Mat i j) * c j

/-- The 8 vertices of the `k`-th cross-polytope cell incident to `0 ∈ D₄`, indexed by
`(axis i : Fin 4, sign σ : Bool)` as 4 antipodal pairs `c ± u_i` around `cellCenter0 k`. -/
def cellVertex0 (k : Fin 24) (i : Fin 4) (σ : Bool) : E4 :=
  let s : ℝ := if σ then 1 else -1
  cellCenter0 k + s • cellAxis0 k i

/-- Oriented volume of a deformed 8-vertex cross-polytope with vertices `v (i, σ) ∈ ℝ⁴`
(`i : Fin 4`, `σ : Bool`): `(1/24) det(v(0, true) - v(0, false), ..., v(3, true) - v(3, false))`
equals `(2/3) det(H_half)` where the columns of `H_half` are the half-diagonals
`(v(i, true) - v(i, false)) / 2`. -/
def deformedCellVol (v : Fin 4 → Bool → E4) : ℝ :=
  (2 / 3 : ℝ) *
    (Matrix.of fun r (c : Fin 4) => ((1 / 2 : ℝ) • (v c true - v c false)) r).det

/-- The 24 edge lengths of a deformed 8-vertex cross-polytope: for `i < j` and `σ, τ ∈ Bool`,
the distance `‖v(i, σ) - v(j, τ)‖`. -/
def cellEdgeSum (g : ℝ → ℝ) (v : Fin 4 → Bool → E4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then
    ∑ σ : Bool, ∑ τ : Bool, g ‖v i σ - v j τ‖
  else 0

/-- Indices in `Fin 24` for the 3 translation orbits of Delaunay cross-polytope cells of `D₄`:
`0` (`c₀ = (1,0,0,0)`), `8` (`c₁ = (1/2,1/2,1/2,1/2)`), `9` (`c₂ = (-1/2,1/2,1/2,1/2)`). -/
def orbitCellIdx (t : Fin 3) : Fin 24 :=
  match t with
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨8, by omega⟩
  | ⟨2, _⟩ => ⟨9, by omega⟩

/-- Reference center of the `t`-th cell translation orbit. -/
def orbitCenter (t : Fin 3) : E4 := cellCenter0 (orbitCellIdx t)

/-- Orthonormal positively oriented half-diagonal basis of the `t`-th cell translation orbit. -/
def orbitAxis (t : Fin 3) (i : Fin 4) : E4 := cellAxis0 (orbitCellIdx t) i

/-- The 8 vertices of the `t`-th reference cell (`orbitCenter t ± orbitAxis t i ∈ D₄`). -/
def orbitVertex (t : Fin 3) (i : Fin 4) (σ : Bool) : E4 := cellVertex0 (orbitCellIdx t) i σ

/-- The coned 4-simplex `Δ(v, t, σ)` inside the translated cell `v + C_t` corresponding to
sign choice `σ : Fin 4 → Bool`. -/
def cellSimplex (v : E4) (t : Fin 3) (σ : Fin 4 → Bool) : Set E4 :=
  {x | ∃ lam : Fin 4 → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i : Fin 4, lam i ≤ 1) ∧
    x = v + orbitCenter t +
      ∑ i : Fin 4, lam i • ((if σ i then (1 : ℝ) else -1) • orbitAxis t i)}

/-- Mean of the 8 vertex images of the cell `v + C_t` under `f`. -/
def cellMean (f : E4 → E4) (v : E4) (t : Fin 3) : E4 :=
  (1 / 8 : ℝ) • ∑ i : Fin 4, (f (v + orbitVertex t i true) + f (v + orbitVertex t i false))

/-- Constant Jacobian matrix of the coned-cell piecewise-affine interpolant of `f` on the
simplex `Δ(v, t, σ)`. -/
def cellSimplexGrad (f : E4 → E4) (v : E4) (t : Fin 3) (σ : Fin 4 → Bool) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c =>
    ∑ i : Fin 4,
      (f (v + orbitVertex t i (σ i)) - cellMean f v t) r *
        ((if σ i then (1 : ℝ) else -1) * orbitAxis t i c)

/-- A concrete piecewise-affine lattice chart of a locally finite set `P ⊆ ℝ⁴`. -/
structure ConcreteChart (ε η : ℝ) (P : Set E4) where
  map : E4 → E4
  grad : E4 → Matrix (Fin 4) (Fin 4) ℝ
  lip : LipschitzWith (11 / 10 : NNReal) map
  inv_lip : ∀ x y : E4, (9 / 10 : ℝ) * ‖x - y‖ ≤ ‖map x - map y‖
  image_D4 : map '' D4 = P
  root_edge_bound : ∀ v ∈ D4, ∀ r ∈ d4Shell 1,
    Real.sqrt 2 - ε ≤ ‖map (v + r) - map v‖ ∧ ‖map (v + r) - map v‖ ≤ Real.sqrt 2 + ε
  grad_measurable : ∀ i j : Fin 4, Measurable (fun x => grad x i j)
  grad_ae_fderiv : ∀ᵐ x ∂(volume : Measure E4),
    HasFDerivAt map (Matrix.toEuclideanLin (grad x)).toContinuousLinearMap x
  grad_near_SO4 : ∀ x : E4, distToSO4 (grad x) ≤ η
  grad_det_pos : ∀ x : E4, 0 < (grad x).det
  cell_vol_pos : ∀ v ∈ D4, ∀ k : Fin 24,
    0 < deformedCellVol (fun i σ => map (v + cellVertex0 k i σ))
  grad_simplex_ae : ∀ v ∈ D4, ∀ (t : Fin 3) (σ : Fin 4 → Bool),
    ∀ᵐ x ∂(volume.restrict (cellSimplex v t σ)), grad x = cellSimplexGrad map v t σ

/-! ### Delaunay cross-polytope cell tiling and `interpD4` -/

/-- The closed cross-polytope cell `C(v, t)` centered at `v + orbitCenter t`. -/
def delaunayCell (v : E4) (t : Fin 3) : Set E4 :=
  {x | ∑ i : Fin 4, |⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ| ≤ 1}

/-- Continuous coned piecewise-affine interpolant of `f` on the cell `C(v, t)`. -/
def cellInterp (f : E4 → E4) (v : E4) (t : Fin 3) (x : E4) : E4 :=
  let m := cellMean f v t
  m + ∑ i : Fin 4,
    (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 • (f (v + orbitVertex t i true) - m) +
     max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 • (f (v + orbitVertex t i false) - m))

/-- Axis matrix `U_t` whose `c`-th column is `orbitAxis t c`. -/
def orbitAxisMat (t : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c => orbitAxis t c r

private theorem det_fin_four_eq (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
        A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.lt_def]
  norm_num
  ring

private theorem orbitAxisMat_orth (t : Fin 3) :
    (orbitAxisMat t)ᵀ * orbitAxisMat t = 1 ∧ orbitAxisMat t * (orbitAxisMat t)ᵀ = 1 ∧
      (orbitAxisMat t).det = 1 := by
  fin_cases t
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [orbitAxisMat, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat,
          Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [orbitAxisMat, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat,
          Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    · rw [det_fin_four_eq]
      simp [orbitAxisMat, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat]
      first | done | norm_num

private theorem orbitAxis_orthonormal (t : Fin 3) :
    (∀ i : Fin 4, ‖orbitAxis t i‖ = 1) ∧
    (∀ i j : Fin 4, i ≠ j → ⟪orbitAxis t i, orbitAxis t j⟫_ℝ = 0) := by
  have horth := (orbitAxisMat_orth t).1
  constructor
  · intro i
    have h := congrFun (congrFun horth i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, orbitAxisMat,
      Matrix.of_apply] at h
    have hsq : ‖orbitAxis t i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs, sq] using h
    nlinarith [norm_nonneg (orbitAxis t i)]
  · intro i j hij
    have h := congrFun (congrFun horth j) i
    rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hij)] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simpa [Matrix.transpose_apply, orbitAxisMat, Matrix.of_apply] using h

private theorem orbitVertex_eq_int (t : Fin 3) (i : Fin 4) (σ : Bool) :
    orbitVertex t i σ = intVec (match t, i, σ with
      | 0, 0, true => ![2, 0, 0, 0]   | 0, 0, false => ![0, 0, 0, 0]
      | 0, 1, true => ![1, 1, 0, 0]   | 0, 1, false => ![1, -1, 0, 0]
      | 0, 2, true => ![1, 0, 1, 0]   | 0, 2, false => ![1, 0, -1, 0]
      | 0, 3, true => ![1, 0, 0, 1]   | 0, 3, false => ![1, 0, 0, -1]
      | 1, 0, true => ![0, 0, 0, 0]   | 1, 0, false => ![1, 1, 1, 1]
      | 1, 1, true => ![1, 1, 0, 0]   | 1, 1, false => ![0, 0, 1, 1]
      | 1, 2, true => ![1, 0, 1, 0]   | 1, 2, false => ![0, 1, 0, 1]
      | 1, 3, true => ![1, 0, 0, 1]   | 1, 3, false => ![0, 1, 1, 0]
      | 2, 0, true => ![-1, 1, 1, 1]  | 2, 0, false => ![0, 0, 0, 0]
      | 2, 1, true => ![-1, 1, 0, 0]  | 2, 1, false => ![0, 0, 1, 1]
      | 2, 2, true => ![-1, 0, 1, 0]  | 2, 2, false => ![0, 1, 0, 1]
      | 2, 3, true => ![-1, 0, 0, 1]  | 2, 3, false => ![0, 1, 1, 0]) := by
  fin_cases t <;> fin_cases i <;> cases σ <;>
    (ext r; fin_cases r <;>
      simp [orbitVertex, orbitCellIdx, cellVertex0, cellCenter0, cellAxis0, H4Mat, intVec] <;> norm_num)

private theorem orbitVertex_mem_D4 (t : Fin 3) (i : Fin 4) (σ : Bool) :
    orbitVertex t i σ ∈ D4 := by
  rw [orbitVertex_eq_int t i σ]
  refine ⟨match t, i, σ with
      | 0, 0, true => ![2, 0, 0, 0]   | 0, 0, false => ![0, 0, 0, 0]
      | 0, 1, true => ![1, 1, 0, 0]   | 0, 1, false => ![1, -1, 0, 0]
      | 0, 2, true => ![1, 0, 1, 0]   | 0, 2, false => ![1, 0, -1, 0]
      | 0, 3, true => ![1, 0, 0, 1]   | 0, 3, false => ![1, 0, 0, -1]
      | 1, 0, true => ![0, 0, 0, 0]   | 1, 0, false => ![1, 1, 1, 1]
      | 1, 1, true => ![1, 1, 0, 0]   | 1, 1, false => ![0, 0, 1, 1]
      | 1, 2, true => ![1, 0, 1, 0]   | 1, 2, false => ![0, 1, 0, 1]
      | 1, 3, true => ![1, 0, 0, 1]   | 1, 3, false => ![0, 1, 1, 0]
      | 2, 0, true => ![-1, 1, 1, 1]  | 2, 0, false => ![0, 0, 0, 0]
      | 2, 1, true => ![-1, 1, 0, 0]  | 2, 1, false => ![0, 0, 1, 1]
      | 2, 2, true => ![-1, 0, 1, 0]  | 2, 2, false => ![0, 1, 0, 1]
      | 2, 3, true => ![-1, 0, 0, 1]  | 2, 3, false => ![0, 1, 1, 0],
    fun r => by simp [intVec], ?_⟩
  fin_cases t <;> fin_cases i <;> cases σ <;> decide

private theorem orbitVertex_diff_mem_root (t : Fin 3) {i j : Fin 4} (hij : i ≠ j)
    (σ τ : Bool) : orbitVertex t i σ - orbitVertex t j τ ∈ d4Shell 1 := by
  rw [mem_d4Shell_iff]
  refine ⟨?_, ?_⟩
  · rcases orbitVertex_mem_D4 t i σ with ⟨zi, hzi, hei⟩
    rcases orbitVertex_mem_D4 t j τ with ⟨zj, hzj, hej⟩
    refine ⟨fun l => zi l - zj l, fun l => by simp [hzi l, hzj l], ?_⟩
    rw [Finset.sum_sub_distrib]
    exact hei.sub hej
  · have horth := orbitAxis_orthonormal t
    have hsub : orbitVertex t i σ - orbitVertex t j τ =
        (if σ then (1 : ℝ) else -1) • orbitAxis t i -
        (if τ then (1 : ℝ) else -1) • orbitAxis t j := by
      simp [orbitVertex, cellVertex0, orbitAxis]
    rw [hsub, norm_sub_sq_real, inner_smul_left, inner_smul_right, horth.2 i j hij]
    simp only [mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, horth.1 i, horth.1 j, mul_one]
    cases σ <;> cases τ <;> norm_num

private theorem d4_add_mem_s2 {u v : E4} (hu : u ∈ D4) (hv : v ∈ D4) : u + v ∈ D4 := by
  rcases hu with ⟨zu, hzu, heu⟩
  rcases hv with ⟨zv, hzv, hev⟩
  exact ⟨fun i => zu i + zv i, fun i => by simp [hzu i, hzv i],
    by simpa [Finset.sum_add_distrib] using heu.add hev⟩

private theorem d4_sub_mem_s2 {u v : E4} (hu : u ∈ D4) (hv : v ∈ D4) : u - v ∈ D4 := by
  rcases hu with ⟨zu, hzu, heu⟩
  rcases hv with ⟨zv, hzv, hev⟩
  exact ⟨fun i => zu i - zv i, fun i => by simp [hzu i, hzv i],
    by simpa [Finset.sum_sub_distrib] using heu.sub hev⟩

/-! ### Delaunay empty-sphere property, covering, overlap agreement, and `interpD4` -/

private theorem orbitCenter_eq_vec (t : Fin 3) :
    orbitCenter t = match t with
      | 0 => WithLp.toLp 2 ![1, 0, 0, 0]
      | 1 => WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
      | 2 => WithLp.toLp 2 ![-1 / 2, 1 / 2, 1 / 2, 1 / 2] := by
  fin_cases t <;> (ext r; fin_cases r <;> simp [orbitCenter, orbitCellIdx, cellCenter0])

private theorem orbitCell_eq_of_center_eq {v₁ v₂ : E4} (hv₁ : v₁ ∈ D4) (hv₂ : v₂ ∈ D4)
    {t₁ t₂ : Fin 3} (hceq : v₁ + orbitCenter t₁ = v₂ + orbitCenter t₂) :
    v₁ = v₂ ∧ t₁ = t₂ := by
  have ht_eq : t₁ = t₂ := by
    have hc_diff : orbitCenter t₁ - orbitCenter t₂ = v₂ - v₁ := by
      have := congrArg (fun z => z - v₁ - orbitCenter t₂) hceq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hmem : orbitCenter t₁ - orbitCenter t₂ ∈ D4 := hc_diff ▸ d4_sub_mem_s2 hv₂ hv₁
    match t₁, t₂ with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      rcases hmem with ⟨z, hz, _⟩
      have h0 := hz 0; change (orbitCenter 0 - orbitCenter 1) 0 = (z 0 : ℝ) at h0
      rw [orbitCenter_eq_vec 0, orbitCenter_eq_vec 1] at h0; simp at h0
      have : (2 * z 0 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * (z 0 : ℝ)) = 1)
      omega
    | ⟨0, _⟩, ⟨2, _⟩ =>
      rcases hmem with ⟨z, hz, _⟩
      have h0 := hz 0; change (orbitCenter 0 - orbitCenter 2) 0 = (z 0 : ℝ) at h0
      rw [orbitCenter_eq_vec 0, orbitCenter_eq_vec 2] at h0; simp at h0
      have : (2 * z 0 : ℤ) = 3 := by exact_mod_cast (by linarith : (2 * (z 0 : ℝ)) = 3)
      omega
    | ⟨1, _⟩, ⟨0, _⟩ =>
      rcases hmem with ⟨z, hz, _⟩
      have h0 := hz 0; change (orbitCenter 1 - orbitCenter 0) 0 = (z 0 : ℝ) at h0
      rw [orbitCenter_eq_vec 1, orbitCenter_eq_vec 0] at h0; simp at h0
      have : (2 * z 0 : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * (z 0 : ℝ)) = -1)
      omega
    | ⟨2, _⟩, ⟨0, _⟩ =>
      rcases hmem with ⟨z, hz, _⟩
      have h0 := hz 0; change (orbitCenter 2 - orbitCenter 0) 0 = (z 0 : ℝ) at h0
      rw [orbitCenter_eq_vec 2, orbitCenter_eq_vec 0] at h0; simp at h0
      have : (2 * z 0 : ℤ) = -3 := by exact_mod_cast (by linarith : (2 * (z 0 : ℝ)) = -3)
      omega
    | ⟨1, _⟩, ⟨2, _⟩ =>
      rcases hmem with ⟨z, hz, hev⟩
      have hz0 : z 0 = 1 := by
        have := hz 0; change (orbitCenter 1 - orbitCenter 2) 0 = (z 0 : ℝ) at this
        rw [orbitCenter_eq_vec 1, orbitCenter_eq_vec 2] at this; simp at this
        exact_mod_cast (by linarith : (z 0 : ℝ) = 1)
      have hz1 : z 1 = 0 := by
        have := hz 1; change (orbitCenter 1 - orbitCenter 2) 1 = (z 1 : ℝ) at this
        rw [orbitCenter_eq_vec 1, orbitCenter_eq_vec 2] at this; simp at this
        exact_mod_cast (by linarith : (z 1 : ℝ) = 0)
      have hz2 : z 2 = 0 := by
        have := hz 2; change (orbitCenter 1 - orbitCenter 2) 2 = (z 2 : ℝ) at this
        rw [orbitCenter_eq_vec 1, orbitCenter_eq_vec 2] at this; simp at this
        exact_mod_cast (by linarith : (z 2 : ℝ) = 0)
      have hz3 : z 3 = 0 := by
        have := hz 3; change (orbitCenter 1 - orbitCenter 2) 3 = (z 3 : ℝ) at this
        rw [orbitCenter_eq_vec 1, orbitCenter_eq_vec 2] at this; simp at this
        exact_mod_cast (by linarith : (z 3 : ℝ) = 0)
      rcases hev with ⟨m, hm⟩; rw [Fin.sum_univ_four, hz0, hz1, hz2, hz3] at hm; omega
    | ⟨2, _⟩, ⟨1, _⟩ =>
      rcases hmem with ⟨z, hz, hev⟩
      have hz0 : z 0 = -1 := by
        have := hz 0; change (orbitCenter 2 - orbitCenter 1) 0 = (z 0 : ℝ) at this
        rw [orbitCenter_eq_vec 2, orbitCenter_eq_vec 1] at this; simp at this
        exact_mod_cast (by linarith : (z 0 : ℝ) = -1)
      have hz1 : z 1 = 0 := by
        have := hz 1; change (orbitCenter 2 - orbitCenter 1) 1 = (z 1 : ℝ) at this
        rw [orbitCenter_eq_vec 2, orbitCenter_eq_vec 1] at this; simp at this
        exact_mod_cast (by linarith : (z 1 : ℝ) = 0)
      have hz2 : z 2 = 0 := by
        have := hz 2; change (orbitCenter 2 - orbitCenter 1) 2 = (z 2 : ℝ) at this
        rw [orbitCenter_eq_vec 2, orbitCenter_eq_vec 1] at this; simp at this
        exact_mod_cast (by linarith : (z 2 : ℝ) = 0)
      have hz3 : z 3 = 0 := by
        have := hz 3; change (orbitCenter 2 - orbitCenter 1) 3 = (z 3 : ℝ) at this
        rw [orbitCenter_eq_vec 2, orbitCenter_eq_vec 1] at this; simp at this
        exact_mod_cast (by linarith : (z 3 : ℝ) = 0)
      rcases hev with ⟨m, hm⟩; rw [Fin.sum_univ_four, hz0, hz1, hz2, hz3] at hm; omega
  subst ht_eq
  exact ⟨add_right_cancel hceq, rfl⟩

private theorem orbitVertex_sub_center (t : Fin 3) (i : Fin 4) (σ : Bool) :
    orbitVertex t i σ - orbitCenter t = (if σ then (1 : ℝ) else -1) • orbitAxis t i := by
  simp [orbitVertex, orbitCenter, orbitAxis, cellVertex0]

private theorem delaunayCell_empty_sphere {v : E4} (hv : v ∈ D4) (t : Fin 3) {q : E4} (hq : q ∈ D4) :
    1 ≤ ‖q - (v + orbitCenter t)‖ ^ 2 ∧
    (‖q - (v + orbitCenter t)‖ ^ 2 = 1 ↔ ∃ (i : Fin 4) (σ : Bool), q = v + orbitVertex t i σ) := by
  have hqv : q - v ∈ D4 := d4_sub_mem_s2 hq hv
  have hsub : q - (v + orbitCenter t) = (q - v) - orbitCenter t := by abel
  rw [hsub]
  suffices h0 : 1 ≤ ‖(q - v) - orbitCenter t‖ ^ 2 ∧
      (‖(q - v) - orbitCenter t‖ ^ 2 = 1 ↔ ∃ (i : Fin 4) (σ : Bool), q - v = orbitVertex t i σ) by
    refine ⟨h0.1, h0.2.trans ⟨fun ⟨i, σ, h⟩ => ⟨i, σ, by rw [← h]; abel⟩,
      fun ⟨i, σ, h⟩ => ⟨i, σ, by rw [h]; abel⟩⟩⟩
  rcases hqv with ⟨z, hz, hev⟩
  set w : E4 := q - v
  have hnorm_vert : ∀ (i : Fin 4) (σ : Bool), ‖orbitVertex t i σ - orbitCenter t‖ ^ 2 = 1 := by
    intro i σ
    rw [orbitVertex_sub_center, norm_smul, Real.norm_eq_abs, (orbitAxis_orthonormal t).1 i, mul_one]
    cases σ <;> norm_num
  match t with
  | ⟨0, _⟩ =>
    -- t = 0: center (1, 0, 0, 0), w ∈ D4 has even sum, so d = w - c ∈ ℤ⁴ has odd sum
    change 1 ≤ ‖w - orbitCenter 0‖ ^ 2 ∧
      (‖w - orbitCenter 0‖ ^ 2 = 1 ↔ ∃ (i : Fin 4) (σ : Bool), w = orbitVertex 0 i σ)
    let d : Fin 4 → ℤ := fun j => z j - if j = 0 then 1 else 0
    have hd_coord : ∀ j : Fin 4, (w - orbitCenter 0) j = (d j : ℝ) := by
      intro j; rw [orbitCenter_eq_vec 0]; fin_cases j <;> simp [d, hz]
    have hnorm : ‖w - orbitCenter 0‖ ^ 2 = ∑ j : Fin 4, (d j : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd_coord j, Real.norm_eq_abs, sq_abs]
    have hd_odd : ¬ Even (∑ j : Fin 4, d j) := by
      have hsum : ∑ j : Fin 4, d j = (∑ j : Fin 4, z j) - 1 := by
        simp [d, Fin.sum_univ_four]
      rw [hsum]
      rcases hev with ⟨m, hm⟩
      rw [hm]
      rintro ⟨k, hk⟩; omega
    have hd_nz : ∃ j : Fin 4, d j ≠ 0 := by
      by_contra hall; push Not at hall
      apply hd_odd; simp [hall]
    have hge1 : 1 ≤ ‖w - orbitCenter 0‖ ^ 2 := by
      rw [hnorm]
      rcases hd_nz with ⟨j₀, hj₀⟩
      have hj1 : (1 : ℝ) ≤ (d j₀ : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ d j₀ ^ 2 := by
          have : d j₀ ≤ -1 ∨ 1 ≤ d j₀ := by omega
          rcases this with h | h <;> nlinarith
        exact_mod_cast this
      calc (1 : ℝ) ≤ (d j₀ : ℝ) ^ 2 := hj1
        _ ≤ ∑ j : Fin 4, (d j : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin 4 => (d j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
    refine ⟨hge1, ⟨fun h1 => ?_, fun ⟨i, σ, h⟩ => by rw [h]; exact hnorm_vert i σ⟩⟩
    rw [hnorm] at h1
    have hsum_int : ∑ j : Fin 4, d j ^ 2 = 1 := by
      have : ((∑ j : Fin 4, d j ^ 2 : ℤ) : ℝ) = 1 := by push_cast; exact h1
      exact_mod_cast this
    have hbound : ∀ j : Fin 4, d j = -1 ∨ d j = 0 ∨ d j = 1 := by
      intro j
      have hj : d j ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (f := fun k => d k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        omega
      have : -1 ≤ d j ∧ d j ≤ 1 := by constructor <;> nlinarith
      omega
    have hex_one : ∃ i : Fin 4, (d i = 1 ∨ d i = -1) ∧ ∀ j : Fin 4, j ≠ i → d j = 0 := by
      rcases hd_nz with ⟨i, hi⟩
      refine ⟨i, ?_, fun j hji => ?_⟩
      · rcases hbound i with h | h | h
        · exact Or.inr h
        · exact absurd h hi
        · exact Or.inl h
      · have hi2 : d i ^ 2 = 1 := by
          rcases hbound i with h | h | h
          · simp [h]
          · exact absurd h hi
          · simp [h]
        have hle : d i ^ 2 + d j ^ 2 ≤ ∑ k : Fin 4, d k ^ 2 := by
          have hpair : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => sq_nonneg (d k))
          rwa [Finset.sum_pair hji.symm] at hsum2
        have hj2 : d j ^ 2 = 0 := by nlinarith [sq_nonneg (d j)]
        exact sq_eq_zero_iff.mp hj2
    rcases hex_one with ⟨i, hi_pm, hrest⟩
    refine ⟨i, decide (d i = 1), ?_⟩
    ext r
    have hwc : w r = (orbitCenter 0) r + (d r : ℝ) := by
      have := hd_coord r; simp only [PiLp.sub_apply] at this; linarith
    rw [hwc]
    have hax : orbitAxis 0 i r = if r = i then 1 else 0 := by
      simp [orbitAxis, orbitCellIdx, cellAxis0]
    have hv_eq : (orbitVertex 0 i (decide (d i = 1))) r =
        (orbitCenter 0) r + (if decide (d i = 1) then (1 : ℝ) else -1) * orbitAxis 0 i r := by
      have := congrFun (congrArg WithLp.ofLp (orbitVertex_sub_center 0 i (decide (d i = 1)))) r
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    rw [hv_eq, hax]
    by_cases hri : r = i
    · subst hri
      rcases hi_pm with h1' | hm1
      · simp [h1']
      · simp [hm1]
    · simp [hri, hrest r hri]
  | ⟨1, _⟩ =>
    -- t = 1: center (1/2, 1/2, 1/2, 1/2)
    change 1 ≤ ‖w - orbitCenter 1‖ ^ 2 ∧
      (‖w - orbitCenter 1‖ ^ 2 = 1 ↔ ∃ (i : Fin 4) (σ : Bool), w = orbitVertex 1 i σ)
    have hge_coord : ∀ j : Fin 4, (1 / 4 : ℝ) ≤ ((w - orbitCenter 1) j) ^ 2 ∧
        (((w - orbitCenter 1) j) ^ 2 = 1 / 4 ↔ z j = 0 ∨ z j = 1) := by
      intro j
      have hval : (w - orbitCenter 1) j = (z j : ℝ) - 1 / 2 := by
        rw [orbitCenter_eq_vec 1]; fin_cases j <;> simp [hz]
      rw [hval]
      have hsq : ((z j : ℝ) - 1 / 2) ^ 2 - 1 / 4 = ((z j * (z j - 1) : ℤ) : ℝ) := by push_cast; ring
      have hprod_nn : 0 ≤ z j * (z j - 1) := by
        rcases le_or_gt (z j) 0 with h | h
        · nlinarith
        · nlinarith
      constructor
      · have : (0 : ℝ) ≤ ((z j * (z j - 1) : ℤ) : ℝ) := by exact_mod_cast hprod_nn
        linarith
      · constructor
        · intro heq
          have h0 : ((z j * (z j - 1) : ℤ) : ℝ) = 0 := by linarith
          have h0z : z j * (z j - 1) = 0 := by exact_mod_cast h0
          rcases mul_eq_zero.mp h0z with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        · rintro (h | h) <;> simp [h] <;> norm_num
    have hnorm : ‖w - orbitCenter 1‖ ^ 2 = ∑ j : Fin 4, ((w - orbitCenter 1) j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    have hge1 : 1 ≤ ‖w - orbitCenter 1‖ ^ 2 := by
      rw [hnorm]
      have h0 := (hge_coord 0).1; have h1 := (hge_coord 1).1
      have h2 := (hge_coord 2).1; have h3 := (hge_coord 3).1
      rw [Fin.sum_univ_four]; linarith
    refine ⟨hge1, ⟨fun h1 => ?_, fun ⟨i, σ, h⟩ => by rw [h]; exact hnorm_vert i σ⟩⟩
    rw [hnorm, Fin.sum_univ_four] at h1
    have h0 := (hge_coord 0).1; have h1' := (hge_coord 1).1
    have h2 := (hge_coord 2).1; have h3 := (hge_coord 3).1
    have hz0 : z 0 = 0 ∨ z 0 = 1 := (hge_coord 0).2.mp (by linarith)
    have hz1 : z 1 = 0 ∨ z 1 = 1 := (hge_coord 1).2.mp (by linarith)
    have hz2 : z 2 = 0 ∨ z 2 = 1 := (hge_coord 2).2.mp (by linarith)
    have hz3 : z 3 = 0 ∨ z 3 = 1 := (hge_coord 3).2.mp (by linarith)
    rcases hev with ⟨m, hm⟩
    rw [Fin.sum_univ_four] at hm
    have hw_int : w = intVec z := by ext j; exact hz j
    rw [hw_int]
    rcases hz0 with h0z | h0z <;> rcases hz1 with h1z | h1z <;>
      rcases hz2 with h2z | h2z <;> rcases hz3 with h3z | h3z
    all_goals first
      | omega
      | (refine ⟨0, true, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨0, false, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨1, true, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨1, false, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨2, true, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨2, false, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨3, true, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨3, false, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
  | ⟨2, _⟩ =>
    -- t = 2: center (-1/2, 1/2, 1/2, 1/2)
    change 1 ≤ ‖w - orbitCenter 2‖ ^ 2 ∧
      (‖w - orbitCenter 2‖ ^ 2 = 1 ↔ ∃ (i : Fin 4) (σ : Bool), w = orbitVertex 2 i σ)
    have hge_coord0 : (1 / 4 : ℝ) ≤ ((w - orbitCenter 2) 0) ^ 2 ∧
        (((w - orbitCenter 2) 0) ^ 2 = 1 / 4 ↔ z 0 = -1 ∨ z 0 = 0) := by
      have hval : (w - orbitCenter 2) 0 = (z 0 : ℝ) + 1 / 2 := by
        rw [orbitCenter_eq_vec 2]; simp [hz]; ring
      rw [hval]
      have hsq : ((z 0 : ℝ) + 1 / 2) ^ 2 - 1 / 4 = ((z 0 * (z 0 + 1) : ℤ) : ℝ) := by push_cast; ring
      have hprod_nn : 0 ≤ z 0 * (z 0 + 1) := by
        rcases le_or_gt (z 0) (-1) with h | h
        · nlinarith
        · nlinarith
      constructor
      · have : (0 : ℝ) ≤ ((z 0 * (z 0 + 1) : ℤ) : ℝ) := by exact_mod_cast hprod_nn
        linarith
      · constructor
        · intro heq
          have h0 : ((z 0 * (z 0 + 1) : ℤ) : ℝ) = 0 := by linarith
          have h0z : z 0 * (z 0 + 1) = 0 := by exact_mod_cast h0
          rcases mul_eq_zero.mp h0z with h | h
          · exact Or.inr h
          · exact Or.inl (by omega)
        · rintro (h | h) <;> simp [h] <;> norm_num
    have hge_coord_pos : ∀ j : Fin 4, j ≠ 0 →
        (1 / 4 : ℝ) ≤ ((w - orbitCenter 2) j) ^ 2 ∧
        (((w - orbitCenter 2) j) ^ 2 = 1 / 4 ↔ z j = 0 ∨ z j = 1) := by
      intro j hj
      have hval : (w - orbitCenter 2) j = (z j : ℝ) - 1 / 2 := by
        rw [orbitCenter_eq_vec 2]; fin_cases j <;> simp_all [hz]
      rw [hval]
      have hsq : ((z j : ℝ) - 1 / 2) ^ 2 - 1 / 4 = ((z j * (z j - 1) : ℤ) : ℝ) := by push_cast; ring
      have hprod_nn : 0 ≤ z j * (z j - 1) := by
        rcases le_or_gt (z j) 0 with h | h
        · nlinarith
        · nlinarith
      constructor
      · have : (0 : ℝ) ≤ ((z j * (z j - 1) : ℤ) : ℝ) := by exact_mod_cast hprod_nn
        linarith
      · constructor
        · intro heq
          have h0 : ((z j * (z j - 1) : ℤ) : ℝ) = 0 := by linarith
          have h0z : z j * (z j - 1) = 0 := by exact_mod_cast h0
          rcases mul_eq_zero.mp h0z with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        · rintro (h | h) <;> simp [h] <;> norm_num
    have hnorm : ‖w - orbitCenter 2‖ ^ 2 = ∑ j : Fin 4, ((w - orbitCenter 2) j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
    have hge1 : 1 ≤ ‖w - orbitCenter 2‖ ^ 2 := by
      rw [hnorm, Fin.sum_univ_four]
      linarith [hge_coord0.1, (hge_coord_pos 1 (by decide)).1,
        (hge_coord_pos 2 (by decide)).1, (hge_coord_pos 3 (by decide)).1]
    refine ⟨hge1, ⟨fun h1 => ?_, fun ⟨i, σ, h⟩ => by rw [h]; exact hnorm_vert i σ⟩⟩
    rw [hnorm, Fin.sum_univ_four] at h1
    have h0 := hge_coord0.1
    have h1' := (hge_coord_pos 1 (by decide)).1
    have h2 := (hge_coord_pos 2 (by decide)).1
    have h3 := (hge_coord_pos 3 (by decide)).1
    have hz0 : z 0 = -1 ∨ z 0 = 0 := hge_coord0.2.mp (by linarith)
    have hz1 : z 1 = 0 ∨ z 1 = 1 := (hge_coord_pos 1 (by decide)).2.mp (by linarith)
    have hz2 : z 2 = 0 ∨ z 2 = 1 := (hge_coord_pos 2 (by decide)).2.mp (by linarith)
    have hz3 : z 3 = 0 ∨ z 3 = 1 := (hge_coord_pos 3 (by decide)).2.mp (by linarith)
    rcases hev with ⟨m, hm⟩
    rw [Fin.sum_univ_four] at hm
    have hw_int : w = intVec z := by ext j; exact hz j
    rw [hw_int]
    rcases hz0 with h0z | h0z <;> rcases hz1 with h1z | h1z <;>
      rcases hz2 with h2z | h2z <;> rcases hz3 with h3z | h3z
    all_goals first
      | omega
      | (refine ⟨0, true, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨0, false, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨1, true, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨1, false, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨2, true, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨2, false, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨3, true, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)
      | (refine ⟨3, false, ?_⟩; rw [orbitVertex_eq_int]; congr 1; ext j; fin_cases j <;> simp [h0z, h1z, h2z, h3z]; done)

private theorem hadamard_l1_le_one_of_corners {y : Fin 4 → ℝ}
    (hy : ∀ i, -1 / 2 ≤ y i ∧ y i ≤ 1 / 2)
    (hodd : ∀ s : Fin 4 → Bool, (Finset.univ.filter fun i => s i = false).card % 2 = 1 →
      ∑ i : Fin 4, (if s i then (1 / 2 : ℝ) else -1 / 2) * y i ≤ 1 / 2) :
    |(y 0 + y 1 + y 2 + y 3) / 2| + |(y 0 + y 1 - y 2 - y 3) / 2| +
    |(y 0 - y 1 + y 2 - y 3) / 2| + |(y 0 - y 1 - y 2 + y 3) / 2| ≤ 1 := by
  have hbound : ∀ (a b c d : ℝ),
      (∀ (e0 e1 e2 e3 : ℝ), (e0 = 1 ∨ e0 = -1) → (e1 = 1 ∨ e1 = -1) →
        (e2 = 1 ∨ e2 = -1) → (e3 = 1 ∨ e3 = -1) →
        e0 * a + e1 * b + e2 * c + e3 * d ≤ 1) →
      |a| + |b| + |c| + |d| ≤ 1 := by
    intro a b c d h
    have h0 := h (if 0 ≤ a then 1 else -1) (if 0 ≤ b then 1 else -1)
      (if 0 ≤ c then 1 else -1) (if 0 ≤ d then 1 else -1)
      (by split_ifs <;> simp) (by split_ifs <;> simp)
      (by split_ifs <;> simp) (by split_ifs <;> simp)
    have hmul : ∀ r : ℝ, (if 0 ≤ r then (1 : ℝ) else -1) * r = |r| := fun r => by
      split_ifs with hr
      · rw [one_mul, abs_of_nonneg hr]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hr)]
    simpa only [hmul] using h0
  apply hbound
  intro e0 e1 e2 e3 h0 h1 h2 h3
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3
  have hs_1000 := hodd ![false, true, true, true] (by decide)
  have hs_0100 := hodd ![true, false, true, true] (by decide)
  have hs_0010 := hodd ![true, true, false, true] (by decide)
  have hs_0001 := hodd ![true, true, true, false] (by decide)
  have hs_0111 := hodd ![true, false, false, false] (by decide)
  have hs_1011 := hodd ![false, true, false, false] (by decide)
  have hs_1101 := hodd ![false, false, true, false] (by decide)
  have hs_1110 := hodd ![false, false, false, true] (by decide)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ite_true, Bool.false_eq_true, ite_false] at hs_1000 hs_0100 hs_0010 hs_0001 hs_0111 hs_1011 hs_1101 hs_1110
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> linarith

/-- Every point of `ℝ⁴` lies in at least one closed Delaunay cross-polytope cell `C(v, t)`. -/
theorem delaunayCell_cover (x : E4) :
    ∃ v ∈ D4, ∃ t : Fin 3, x ∈ delaunayCell v t := by
  let m : Fin 4 → ℤ := fun i => ⌊x i⌋
  let f : Fin 4 → ℝ := fun i => x i - (m i : ℝ)
  have hf_bounds : ∀ i : Fin 4, 0 ≤ f i ∧ f i ≤ 1 := fun i =>
    ⟨sub_nonneg.mpr (Int.floor_le (x i)), by linarith [Int.lt_floor_add_one (x i)]⟩
  -- Check if any odd-sum corner `q_i = m_i + b_i` (`b_i ∈ {0, 1}`) has `‖x - q‖₁ ≤ 1`
  by_cases hex : ∃ b : Fin 4 → Bool,
      ¬ Even (∑ i : Fin 4, (m i + if b i then (1 : ℤ) else 0)) ∧
      ∑ i : Fin 4, |x i - ((m i + if b i then (1 : ℤ) else 0) : ℝ)| ≤ 1
  · rcases hex with ⟨b, hodd, hl1⟩
    let q : Fin 4 → ℤ := fun i => m i + if b i then 1 else 0
    let v : E4 := intVec (fun i => q i - if i = 0 then 1 else 0)
    have hv : v ∈ D4 := by
      refine ⟨fun i => q i - if i = 0 then 1 else 0, fun _ => rfl, ?_⟩
      have hsum : ∑ i : Fin 4, (q i - if i = 0 then (1 : ℤ) else 0) = (∑ i : Fin 4, q i) - 1 := by
        simp [Fin.sum_univ_four]
      rw [hsum]
      rcases Int.even_or_odd (∑ i : Fin 4, q i) with h | ⟨k, hk⟩
      · exact absurd h hodd
      · exact ⟨k, by omega⟩
    refine ⟨v, hv, 0, ?_⟩
    show ∑ i : Fin 4, |⟪x - (v + orbitCenter 0), orbitAxis 0 i⟫_ℝ| ≤ 1
    have hvc : ∀ j : Fin 4, (v + orbitCenter 0) j = (q j : ℝ) := by
      intro j; rw [orbitCenter_eq_vec 0]; fin_cases j <;> simp [v, intVec]
    have hinner : ∀ i : Fin 4, ⟪x - (v + orbitCenter 0), orbitAxis 0 i⟫_ℝ = x i - (q i : ℝ) := by
      intro i
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hax : ∀ j : Fin 4, orbitAxis 0 i j = if j = i then 1 else 0 := fun j => by
        simp [orbitAxis, orbitCellIdx, cellAxis0]
      simp only [Pi.star_apply, star_trivial, hax, PiLp.sub_apply, hvc, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hl1_eq : ∑ i : Fin 4, |⟪x - (v + orbitCenter 0), orbitAxis 0 i⟫_ℝ| =
        ∑ i : Fin 4, |x i - ((m i + if b i then (1 : ℤ) else 0) : ℝ)| :=
      Finset.sum_congr rfl fun i _ => by rw [hinner i]; simp [q]
    rw [hl1_eq]; exact hl1
  · push Not at hex
    -- No odd-sum corner is within L¹ distance 1: x lies in the half-integer cell at `m + (1/2,...,1/2)`!
    let y : Fin 4 → ℝ := fun i => f i - 1 / 2
    have hy : ∀ i : Fin 4, -1 / 2 ≤ y i ∧ y i ≤ 1 / 2 := fun i => by
      have := hf_bounds i; constructor <;> dsimp [y] <;> linarith
    have hcorner_id : ∀ b : Fin 4 → Bool,
        ∑ i : Fin 4, |x i - ((m i + if b i then (1 : ℤ) else 0) : ℝ)| =
          2 - 2 * ∑ i : Fin 4, (if b i then (1 / 2 : ℝ) else -1 / 2) * y i := by
      intro b
      have hterm : ∀ i : Fin 4,
          |x i - ((m i + if b i then (1 : ℤ) else 0) : ℝ)| =
            1 / 2 - 2 * ((if b i then (1 / 2 : ℝ) else -1 / 2) * y i) := by
        intro i
        have hfb := hf_bounds i
        cases hb : b i
        · simp only [Bool.false_eq_true, ite_false, Int.cast_add, Int.cast_zero, add_zero]
          change |f i| = 1 / 2 - 2 * ((-1 / 2) * (f i - 1 / 2))
          rw [abs_of_nonneg hfb.1]; ring
        · simp only [ite_true, Int.cast_add, Int.cast_one]
          have hsub : x i - ((m i : ℝ) + 1) = f i - 1 := by dsimp [f]; ring
          rw [hsub, abs_of_nonpos (by linarith [hfb.2])]
          dsimp [y]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rcases Int.even_or_odd (∑ i : Fin 4, m i) with hev_m | hodd_m
    · -- Even sum of m: `v = intVec m ∈ D4`, `t = 1`
      let v : E4 := intVec m
      have hv : v ∈ D4 := ⟨m, fun _ => rfl, hev_m⟩
      refine ⟨v, hv, 1, ?_⟩
      show ∑ i : Fin 4, |⟪x - (v + orbitCenter 1), orbitAxis 1 i⟫_ℝ| ≤ 1
      have hxvc : ∀ j : Fin 4, (x - (v + orbitCenter 1)) j = y j := by
        intro j; rw [orbitCenter_eq_vec 1]
        fin_cases j <;> (simp [v, intVec, y, f]; ring)
      have hinner_eq :
          ∑ i : Fin 4, |⟪x - (v + orbitCenter 1), orbitAxis 1 i⟫_ℝ| =
            |(y 0 + y 1 + y 2 + y 3) / 2| + |(y 0 + y 1 - y 2 - y 3) / 2| +
            |(y 0 - y 1 + y 2 - y 3) / 2| + |(y 0 - y 1 - y 2 + y 3) / 2| := by
        rw [Fin.sum_univ_four]
        have h0 : |⟪x - (v + orbitCenter 1), orbitAxis 1 0⟫_ℝ| = |(y 0 + y 1 + y 2 + y 3) / 2| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          simp only [star_trivial, hxvc, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat]
          norm_num; rw [← abs_neg]; congr 1; ring
        have h1 : |⟪x - (v + orbitCenter 1), orbitAxis 1 1⟫_ℝ| = |(y 0 + y 1 - y 2 - y 3) / 2| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          simp only [star_trivial, hxvc, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat]
          norm_num; congr 1; ring
        have h2 : |⟪x - (v + orbitCenter 1), orbitAxis 1 2⟫_ℝ| = |(y 0 - y 1 + y 2 - y 3) / 2| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          simp only [star_trivial, hxvc, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat]
          norm_num; congr 1; ring
        have h3 : |⟪x - (v + orbitCenter 1), orbitAxis 1 3⟫_ℝ| = |(y 0 - y 1 - y 2 + y 3) / 2| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          simp only [star_trivial, hxvc, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat]
          norm_num; congr 1; ring
        rw [h0, h1, h2, h3]
      rw [hinner_eq]
      apply hadamard_l1_le_one_of_corners hy
      intro s hs_odd
      have hodd_sum : Odd (∑ i : Fin 4, (m i + if s i then (1 : ℤ) else 0)) := by
        rw [← Int.not_even_iff_odd, Finset.sum_add_distrib]
        have hcard_eq : (∑ i : Fin 4, if s i then (1 : ℤ) else 0) =
            (4 : ℤ) - ((Finset.univ.filter fun i : Fin 4 => s i = false).card : ℤ) := by
          have h1 : (∑ i : Fin 4, if s i then (1 : ℤ) else 0) +
              (∑ i : Fin 4, if s i = false then (1 : ℤ) else 0) = 4 := by
            rw [← Finset.sum_add_distrib]
            have : ∀ i : Fin 4, (if s i then (1 : ℤ) else 0) + (if s i = false then 1 else 0) = 1 :=
              fun i => by cases s i <;> simp
            simp [this]
          have h2 : (∑ i : Fin 4, if s i = false then (1 : ℤ) else 0) =
              ((Finset.univ.filter fun i : Fin 4 => s i = false).card : ℤ) := by
            rw [Finset.sum_boole]
          omega
        rcases hev_m with ⟨km, hkm⟩
        rintro ⟨k, hk⟩; omega
      have hgt1 := hex s hodd_sum
      rw [hcorner_id s] at hgt1
      linarith
    · -- Odd sum of m: `v = intVec (m + e₀) ∈ D4`, `t = 2`, center `v + (-1/2, 1/2, 1/2, 1/2) = m + (1/2, 1/2, 1/2, 1/2)`!
      let v : E4 := intVec (fun i => m i + if i = 0 then 1 else 0)
      have hv : v ∈ D4 := by
        refine ⟨fun i => m i + if i = 0 then 1 else 0, fun _ => rfl, ?_⟩
        have hsum : ∑ i : Fin 4, (m i + if i = 0 then (1 : ℤ) else 0) = (∑ i : Fin 4, m i) + 1 := by
          simp [Fin.sum_univ_four]; ring
        rw [hsum]
        rcases hodd_m with ⟨km, hkm⟩
        exact ⟨km + 1, by omega⟩
      refine ⟨v, hv, 2, ?_⟩
      show ∑ i : Fin 4, |⟪x - (v + orbitCenter 2), orbitAxis 2 i⟫_ℝ| ≤ 1
      have hxvc : ∀ j : Fin 4, (x - (v + orbitCenter 2)) j = y j := by
        intro j; rw [orbitCenter_eq_vec 2]
        fin_cases j <;> (simp [v, intVec, y, f]; ring)
      let y' : Fin 4 → ℝ := fun j => if j = 0 then -y 0 else y j
      have hy' : ∀ i : Fin 4, -1 / 2 ≤ y' i ∧ y' i ≤ 1 / 2 := fun i => by
        fin_cases i
        · dsimp [y']; constructor <;> linarith [(hy 0).1, (hy 0).2]
        · exact hy 1
        · exact hy 2
        · exact hy 3
      have hinner_eq :
          ∑ i : Fin 4, |⟪x - (v + orbitCenter 2), orbitAxis 2 i⟫_ℝ| =
            |(y' 0 + y' 1 + y' 2 + y' 3) / 2| + |(y' 0 + y' 1 - y' 2 - y' 3) / 2| +
            |(y' 0 - y' 1 + y' 2 - y' 3) / 2| + |(y' 0 - y' 1 - y' 2 + y' 3) / 2| := by
        rw [Fin.sum_univ_four]
        have h0 : |⟪x - (v + orbitCenter 2), orbitAxis 2 0⟫_ℝ| = |(y' 0 + y' 1 + y' 2 + y' 3) / 2| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          simp only [star_trivial, hxvc, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat, y']
          norm_num; congr 1; ring
        have h1 : |⟪x - (v + orbitCenter 2), orbitAxis 2 1⟫_ℝ| = |(y' 0 + y' 1 - y' 2 - y' 3) / 2| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          simp only [star_trivial, hxvc, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat, y']
          norm_num; congr 1; ring
        have h2 : |⟪x - (v + orbitCenter 2), orbitAxis 2 2⟫_ℝ| = |(y' 0 - y' 1 + y' 2 - y' 3) / 2| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          simp only [star_trivial, hxvc, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat, y']
          norm_num; congr 1; ring
        have h3 : |⟪x - (v + orbitCenter 2), orbitAxis 2 3⟫_ℝ| = |(y' 0 - y' 1 - y' 2 + y' 3) / 2| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
          simp only [star_trivial, hxvc, orbitAxis, orbitCellIdx, cellAxis0, cellCenter0, H4Mat, y']
          norm_num; congr 1; ring
        rw [h0, h1, h2, h3]
      rw [hinner_eq]
      apply hadamard_l1_le_one_of_corners hy'
      intro s hs_odd
      let b : Fin 4 → Bool := fun i => if i = 0 then !s 0 else s i
      have hodd_sum : Odd (∑ i : Fin 4, (m i + if b i then (1 : ℤ) else 0)) := by
        rw [← Int.not_even_iff_odd, Finset.sum_add_distrib]
        have hcard_b : (∑ i : Fin 4, if b i then (1 : ℤ) else 0) =
            (4 : ℤ) - ((Finset.univ.filter fun i : Fin 4 => b i = false).card : ℤ) := by
          have h1 : (∑ i : Fin 4, if b i then (1 : ℤ) else 0) +
              (∑ i : Fin 4, if b i = false then (1 : ℤ) else 0) = 4 := by
            rw [← Finset.sum_add_distrib]
            have : ∀ i : Fin 4, (if b i then (1 : ℤ) else 0) + (if b i = false then 1 else 0) = 1 :=
              fun i => by cases b i <;> simp
            simp [this]
          have h2 : (∑ i : Fin 4, if b i = false then (1 : ℤ) else 0) =
              ((Finset.univ.filter fun i : Fin 4 => b i = false).card : ℤ) := by
            rw [Finset.sum_boole]
          omega
        have hpar_bs :
            ((Finset.univ.filter fun i : Fin 4 => b i = false).card +
             (Finset.univ.filter fun i : Fin 4 => s i = false).card) % 2 = 1 := by
          have hsum_b : (Finset.univ.filter fun i : Fin 4 => b i = false).card =
              ∑ i : Fin 4, if b i = false then 1 else 0 := by rw [Finset.sum_boole]; simp
          have hsum_s : (Finset.univ.filter fun i : Fin 4 => s i = false).card =
              ∑ i : Fin 4, if s i = false then 1 else 0 := by rw [Finset.sum_boole]; simp
          rw [hsum_b, hsum_s, Fin.sum_univ_four, Fin.sum_univ_four]
          dsimp [b]
          have haux : ∀ (a0 a1 a2 a3 : Bool),
              ((if (!a0) = false then 1 else 0) + (if a1 = false then 1 else 0) +
                (if a2 = false then 1 else 0) + (if a3 = false then 1 else 0) +
              ((if a0 = false then 1 else 0) + (if a1 = false then 1 else 0) +
                (if a2 = false then 1 else 0) + (if a3 = false then 1 else 0))) % 2 = 1 := by
            decide
          exact haux (s 0) (s 1) (s 2) (s 3)
        rcases hodd_m with ⟨km, hkm⟩
        rintro ⟨k, hk⟩; omega
      have hgt1 := hex b hodd_sum
      rw [hcorner_id b] at hgt1
      have hsum_eq : ∑ i : Fin 4, (if s i then (1 / 2 : ℝ) else -1 / 2) * y' i =
          ∑ i : Fin 4, (if b i then (1 / 2 : ℝ) else -1 / 2) * y i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        fin_cases i
        · dsimp [b, y']
          have haux : ∀ a : Bool, (if a = true then (1 / 2 : ℝ) else -1 / 2) * -y 0 =
              (if (!a) = true then (1 / 2 : ℝ) else -1 / 2) * y 0 := fun a => by
            cases a <;> simp <;> ring
          exact haux (s 0)
        · rfl
        · rfl
        · rfl
      linarith

/-- Barycentric vertex weight of `(i, σ)` for `x` inside `delaunayCell v t`. -/
private def cellWeight (v : E4) (t : Fin 3) (x : E4) (i : Fin 4) (σ : Bool) : ℝ :=
  (if σ then max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0
   else max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0) +
  (1 - ∑ j : Fin 4, |⟪x - (v + orbitCenter t), orbitAxis t j⟫_ℝ|) / 8

private theorem cellWeight_nonneg {v : E4} {t : Fin 3} {x : E4} (hx : x ∈ delaunayCell v t)
    (i : Fin 4) (σ : Bool) : 0 ≤ cellWeight v t x i σ := by
  have hl1 : ∑ j : Fin 4, |⟪x - (v + orbitCenter t), orbitAxis t j⟫_ℝ| ≤ 1 := hx
  dsimp [cellWeight]
  have h1 : 0 ≤ (if σ then max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0
      else max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0) := by
    cases σ <;> simp [le_max_right]
  linarith

private theorem sum_cellWeight_eq_one (v : E4) (t : Fin 3) (x : E4) :
    ∑ i : Fin 4, (cellWeight v t x i true + cellWeight v t x i false) = 1 := by
  have hmax : ∀ r : ℝ, max r 0 + max (-r) 0 = |r| := fun r => by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
  simp only [cellWeight, ite_true, Bool.false_eq_true, ite_false]
  have : ∀ i : Fin 4,
      (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 +
        (1 - ∑ j : Fin 4, |⟪x - (v + orbitCenter t), orbitAxis t j⟫_ℝ|) / 8) +
      (max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 +
        (1 - ∑ j : Fin 4, |⟪x - (v + orbitCenter t), orbitAxis t j⟫_ℝ|) / 8) =
      |⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ| +
        (1 - ∑ j : Fin 4, |⟪x - (v + orbitCenter t), orbitAxis t j⟫_ℝ|) / 4 := by
    intro i
    have hm := hmax ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ
    linarith
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num; ring

private theorem cellInterp_eq_sum_cellWeight (f : E4 → E4) (v : E4) (t : Fin 3) (x : E4) :
    cellInterp f v t x =
      ∑ i : Fin 4, (cellWeight v t x i true • f (v + orbitVertex t i true) +
        cellWeight v t x i false • f (v + orbitVertex t i false)) := by
  have hmax : ∀ r : ℝ, max r 0 + max (-r) 0 = |r| := fun r => by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_add, abs_of_nonpos h]
  let c := 1 - ∑ j : Fin 4, |⟪x - (v + orbitCenter t), orbitAxis t j⟫_ℝ|
  ext r
  simp only [cellInterp, cellWeight, cellMean, PiLp.add_apply, PiLp.smul_apply,
    Finset.sum_apply, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false]
  have hS : ∑ i : Fin 4, (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 +
      max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0) = 1 - c := by
    simp_rw [hmax]; dsimp [c]; ring
  set M := (1 / 8 : ℝ) * ∑ i : Fin 4, (f (v + orbitVertex t i true) r + f (v + orbitVertex t i false) r)
  have hsplit : ∀ i : Fin 4,
      max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 * (f (v + orbitVertex t i true) r - M) +
      max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 * (f (v + orbitVertex t i false) r - M) =
      (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 * f (v + orbitVertex t i true) r +
       max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 * f (v + orbitVertex t i false) r) -
      (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 +
       max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0) * M := fun i => by ring
  have hL : ∑ i : Fin 4,
      (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 * (f (v + orbitVertex t i true) r - M) +
       max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 * (f (v + orbitVertex t i false) r - M)) =
      (∑ i : Fin 4,
        (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 * f (v + orbitVertex t i true) r +
         max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 * f (v + orbitVertex t i false) r)) -
      (1 - c) * M := by
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hS]
  have hR : ∑ i : Fin 4,
      ((max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 + c / 8) * f (v + orbitVertex t i true) r +
       (max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 + c / 8) * f (v + orbitVertex t i false) r) =
      (∑ i : Fin 4,
        (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 * f (v + orbitVertex t i true) r +
         max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 * f (v + orbitVertex t i false) r)) +
      c * M := by
    have : ∀ i : Fin 4,
        (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 + c / 8) * f (v + orbitVertex t i true) r +
        (max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 + c / 8) * f (v + orbitVertex t i false) r =
        (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 * f (v + orbitVertex t i true) r +
         max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 * f (v + orbitVertex t i false) r) +
        (c / 8) * (f (v + orbitVertex t i true) r + f (v + orbitVertex t i false) r) := fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp [M]; ring
  change M + (∑ i : Fin 4,
      (max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 * (f (v + orbitVertex t i true) r - M) +
       max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 * (f (v + orbitVertex t i false) r - M))) = _
  rw [hL]
  change M + _ = ∑ i : Fin 4,
      ((max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 + c / 8) * f (v + orbitVertex t i true) r +
       (max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 + c / 8) * f (v + orbitVertex t i false) r)
  rw [hR]; ring

private theorem cellInterp_id (v : E4) (t : Fin 3) (x : E4) :
    cellInterp id v t x = x := by
  have hmean : cellMean id v t = v + orbitCenter t := by
    ext r
    simp only [cellMean, id, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hpair : ∀ i : Fin 4,
        (v + orbitVertex t i true) r + (v + orbitVertex t i false) r =
          2 * (v + orbitCenter t) r := by
      intro i
      have ht := congrFun (congrArg WithLp.ofLp (orbitVertex_sub_center t i true)) r
      have hf := congrFun (congrArg WithLp.ofLp (orbitVertex_sub_center t i false)) r
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ite_true, Bool.false_eq_true, ite_false] at ht hf
      simp only [PiLp.add_apply]; linarith
    have hsum : (∑ i : Fin 4, (v + orbitVertex t i true + (v + orbitVertex t i false))).ofLp r =
        ∑ i : Fin 4, ((v + orbitVertex t i true) r + (v + orbitVertex t i false) r) := by
      simp [Fin.sum_univ_four]
    rw [hsum]
    simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    change (1 / 8 : ℝ) * ((4 : ℕ) • (2 * (v + orbitCenter t) r)) = (v + orbitCenter t) r
    rw [nsmul_eq_mul]; norm_num; ring
  have hsub_max : ∀ r : ℝ, max r 0 - max (-r) 0 = r := fun r => by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hdecomp : x - (v + orbitCenter t) =
      ∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i := by
    let U := orbitAxisMat t
    have hUUt := (orbitAxisMat_orth t).2.1
    ext r
    have hmul : (U *ᵥ (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp)) r = (x - (v + orbitCenter t)) r := by
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    rw [← hmul, Matrix.mulVec, dotProduct]
    have hsum : (∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i).ofLp r =
        ∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ * orbitAxis t i r := by
      simp [Fin.sum_univ_four]
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [U, orbitAxisMat, Matrix.of_apply, Matrix.transpose_apply, Pi.star_apply, star_trivial]
    rw [mul_comm]
  dsimp [cellInterp]
  rw [hmean]
  have hterm : ∀ i : Fin 4,
      max ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 • (v + orbitVertex t i true - (v + orbitCenter t)) +
      max (-⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 • (v + orbitVertex t i false - (v + orbitCenter t)) =
      ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i := by
    intro i
    have ht : v + orbitVertex t i true - (v + orbitCenter t) = orbitAxis t i := by
      rw [show v + orbitVertex t i true - (v + orbitCenter t) = orbitVertex t i true - orbitCenter t by abel,
        orbitVertex_sub_center]; simp
    have hf : v + orbitVertex t i false - (v + orbitCenter t) = -orbitAxis t i := by
      rw [show v + orbitVertex t i false - (v + orbitCenter t) = orbitVertex t i false - orbitCenter t by abel,
        orbitVertex_sub_center]; simp
    rw [ht, hf, smul_neg, ← sub_eq_add_neg, ← sub_smul, hsub_max]
  simp_rw [hterm, ← hdecomp]
  abel

private theorem variance_cellWeight (v : E4) (t : Fin 3) (x c : E4) :
    ∑ i : Fin 4,
      (cellWeight v t x i true * ‖(v + orbitVertex t i true) - c‖ ^ 2 +
       cellWeight v t x i false * ‖(v + orbitVertex t i false) - c‖ ^ 2) =
    ‖x - c‖ ^ 2 +
      ∑ i : Fin 4,
        (cellWeight v t x i true * ‖(v + orbitVertex t i true) - x‖ ^ 2 +
         cellWeight v t x i false * ‖(v + orbitVertex t i false) - x‖ ^ 2) := by
  have hx_eq : x = ∑ i : Fin 4, (cellWeight v t x i true • (v + orbitVertex t i true) +
      cellWeight v t x i false • (v + orbitVertex t i false)) := by
    exact ((cellInterp_eq_sum_cellWeight id v t x).symm.trans (cellInterp_id v t x)).symm
  have hsum1 := sum_cellWeight_eq_one v t x
  have hzero : ∑ i : Fin 4, (cellWeight v t x i true • ((v + orbitVertex t i true) - x) +
      cellWeight v t x i false • ((v + orbitVertex t i false) - x)) = 0 := by
    have h1 : ∀ i : Fin 4,
        cellWeight v t x i true • ((v + orbitVertex t i true) - x) +
        cellWeight v t x i false • ((v + orbitVertex t i false) - x) =
        (cellWeight v t x i true • (v + orbitVertex t i true) +
         cellWeight v t x i false • (v + orbitVertex t i false)) -
        (cellWeight v t x i true + cellWeight v t x i false) • x := fun i => by
      rw [smul_sub, smul_sub, add_smul]; abel
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul, ← hx_eq, sub_self]
  have hexp : ∀ p : E4, ‖p - c‖ ^ 2 = ‖x - c‖ ^ 2 + ‖p - x‖ ^ 2 + 2 * ⟪x - c, p - x⟫_ℝ := by
    intro p
    rw [show p - c = (x - c) + (p - x) by abel, norm_add_sq_real]; ring
  have hlhs_exp : ∑ i : Fin 4,
      (cellWeight v t x i true * ‖(v + orbitVertex t i true) - c‖ ^ 2 +
       cellWeight v t x i false * ‖(v + orbitVertex t i false) - c‖ ^ 2) =
      ∑ i : Fin 4,
      (cellWeight v t x i true * (‖x - c‖ ^ 2 + ‖(v + orbitVertex t i true) - x‖ ^ 2 + 2 * ⟪x - c, (v + orbitVertex t i true) - x⟫_ℝ) +
       cellWeight v t x i false * (‖x - c‖ ^ 2 + ‖(v + orbitVertex t i false) - x‖ ^ 2 + 2 * ⟪x - c, (v + orbitVertex t i false) - x⟫_ℝ)) :=
    Finset.sum_congr rfl fun i _ => by rw [hexp (v + orbitVertex t i true), hexp (v + orbitVertex t i false)]
  rw [hlhs_exp]
  have hcross : ∑ i : Fin 4,
      (cellWeight v t x i true * (2 * ⟪x - c, (v + orbitVertex t i true) - x⟫_ℝ) +
       cellWeight v t x i false * (2 * ⟪x - c, (v + orbitVertex t i false) - x⟫_ℝ)) = 0 := by
    have h1 : ∀ i : Fin 4,
        cellWeight v t x i true * (2 * ⟪x - c, (v + orbitVertex t i true) - x⟫_ℝ) +
        cellWeight v t x i false * (2 * ⟪x - c, (v + orbitVertex t i false) - x⟫_ℝ) =
        2 * ⟪x - c, cellWeight v t x i true • ((v + orbitVertex t i true) - x) +
          cellWeight v t x i false • ((v + orbitVertex t i false) - x)⟫_ℝ := fun i => by
      rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
    simp_rw [h1, ← Finset.mul_sum, ← inner_sum, hzero, inner_zero_right, mul_zero]
  have hsplit : ∑ i : Fin 4,
      (cellWeight v t x i true * (‖x - c‖ ^ 2 + ‖v + orbitVertex t i true - x‖ ^ 2 +
          2 * ⟪x - c, v + orbitVertex t i true - x⟫_ℝ) +
       cellWeight v t x i false * (‖x - c‖ ^ 2 + ‖v + orbitVertex t i false - x‖ ^ 2 +
          2 * ⟪x - c, v + orbitVertex t i false - x⟫_ℝ)) =
      (∑ i : Fin 4, (cellWeight v t x i true + cellWeight v t x i false)) * ‖x - c‖ ^ 2 +
      (∑ i : Fin 4, (cellWeight v t x i true * ‖v + orbitVertex t i true - x‖ ^ 2 +
          cellWeight v t x i false * ‖v + orbitVertex t i false - x‖ ^ 2)) +
      (∑ i : Fin 4, (cellWeight v t x i true * (2 * ⟪x - c, v + orbitVertex t i true - x⟫_ℝ) +
          cellWeight v t x i false * (2 * ⟪x - c, v + orbitVertex t i false - x⟫_ℝ))) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, hsum1, one_mul, hcross, add_zero]

/-- Two Delaunay cells agree on their overlap under `cellInterp`. -/
theorem cellInterp_agree_on_overlap (f : E4 → E4) {v₁ v₂ : E4} (hv₁ : v₁ ∈ D4) (hv₂ : v₂ ∈ D4)
    (t₁ t₂ : Fin 3) {x : E4} (hx₁ : x ∈ delaunayCell v₁ t₁) (hx₂ : x ∈ delaunayCell v₂ t₂) :
    cellInterp f v₁ t₁ x = cellInterp f v₂ t₂ x := by
  let c₁ := v₁ + orbitCenter t₁
  let c₂ := v₂ + orbitCenter t₂
  by_cases hceq : c₁ = c₂
  · rcases orbitCell_eq_of_center_eq hv₁ hv₂ hceq with ⟨rfl, rfl⟩
    rfl
  · -- Distinct cell centers `c₁ ≠ c₂`: apply empty-sphere variance identity!
    have hdist1 : ∀ (i : Fin 4) (σ : Bool), ‖(v₁ + orbitVertex t₁ i σ) - c₁‖ ^ 2 = 1 := fun i σ => by
      exact (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i σ))).2.mpr ⟨i, σ, rfl⟩
    have hdist2 : ∀ (i : Fin 4) (σ : Bool), ‖(v₂ + orbitVertex t₂ i σ) - c₂‖ ^ 2 = 1 := fun i σ => by
      exact (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ i σ))).2.mpr ⟨i, σ, rfl⟩
    have h1_c1 := variance_cellWeight v₁ t₁ x c₁
    have h1_c2 := variance_cellWeight v₁ t₁ x c₂
    have h2_c1 := variance_cellWeight v₂ t₂ x c₁
    have h2_c2 := variance_cellWeight v₂ t₂ x c₂
    have hlhs11 : ∑ i : Fin 4, (cellWeight v₁ t₁ x i true * ‖(v₁ + orbitVertex t₁ i true) - c₁‖ ^ 2 +
        cellWeight v₁ t₁ x i false * ‖(v₁ + orbitVertex t₁ i false) - c₁‖ ^ 2) = 1 := by
      simp_rw [hdist1, mul_one]; exact sum_cellWeight_eq_one v₁ t₁ x
    have hlhs22 : ∑ i : Fin 4, (cellWeight v₂ t₂ x i true * ‖(v₂ + orbitVertex t₂ i true) - c₂‖ ^ 2 +
        cellWeight v₂ t₂ x i false * ‖(v₂ + orbitVertex t₂ i false) - c₂‖ ^ 2) = 1 := by
      simp_rw [hdist2, mul_one]; exact sum_cellWeight_eq_one v₂ t₂ x
    have hlhs12_ge : 1 ≤ ∑ i : Fin 4, (cellWeight v₁ t₁ x i true * ‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 +
        cellWeight v₁ t₁ x i false * ‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2) := by
      calc (1 : ℝ) = ∑ i : Fin 4, (cellWeight v₁ t₁ x i true * 1 + cellWeight v₁ t₁ x i false * 1) := by
            simp_rw [mul_one]; exact (sum_cellWeight_eq_one v₁ t₁ x).symm
        _ ≤ _ := Finset.sum_le_sum fun i _ => add_le_add
            (mul_le_mul_of_nonneg_left
              (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i true))).1
              (cellWeight_nonneg hx₁ i true))
            (mul_le_mul_of_nonneg_left
              (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i false))).1
              (cellWeight_nonneg hx₁ i false))
    have hlhs21_ge : 1 ≤ ∑ i : Fin 4, (cellWeight v₂ t₂ x i true * ‖(v₂ + orbitVertex t₂ i true) - c₁‖ ^ 2 +
        cellWeight v₂ t₂ x i false * ‖(v₂ + orbitVertex t₂ i false) - c₁‖ ^ 2) := by
      calc (1 : ℝ) = ∑ i : Fin 4, (cellWeight v₂ t₂ x i true * 1 + cellWeight v₂ t₂ x i false * 1) := by
            simp_rw [mul_one]; exact (sum_cellWeight_eq_one v₂ t₂ x).symm
        _ ≤ _ := Finset.sum_le_sum fun i _ => add_le_add
            (mul_le_mul_of_nonneg_left
              (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ i true))).1
              (cellWeight_nonneg hx₂ i true))
            (mul_le_mul_of_nonneg_left
              (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ i false))).1
              (cellWeight_nonneg hx₂ i false))
    have hxc_eq : ‖x - c₁‖ ^ 2 = ‖x - c₂‖ ^ 2 := by linarith
    have hlhs12_eq : ∑ i : Fin 4, (cellWeight v₁ t₁ x i true * (‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 - 1) +
        cellWeight v₁ t₁ x i false * (‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2 - 1)) = 0 := by
      have : ∀ i : Fin 4,
          cellWeight v₁ t₁ x i true * (‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 - 1) +
          cellWeight v₁ t₁ x i false * (‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2 - 1) =
          (cellWeight v₁ t₁ x i true * ‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 +
           cellWeight v₁ t₁ x i false * ‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2) -
          (cellWeight v₁ t₁ x i true + cellWeight v₁ t₁ x i false) := fun i => by ring
      simp_rw [this, Finset.sum_sub_distrib, sum_cellWeight_eq_one]
      linarith
    have hlhs21_eq : ∑ i : Fin 4, (cellWeight v₂ t₂ x i true * (‖(v₂ + orbitVertex t₂ i true) - c₁‖ ^ 2 - 1) +
        cellWeight v₂ t₂ x i false * (‖(v₂ + orbitVertex t₂ i false) - c₁‖ ^ 2 - 1)) = 0 := by
      have : ∀ i : Fin 4,
          cellWeight v₂ t₂ x i true * (‖(v₂ + orbitVertex t₂ i true) - c₁‖ ^ 2 - 1) +
          cellWeight v₂ t₂ x i false * (‖(v₂ + orbitVertex t₂ i false) - c₁‖ ^ 2 - 1) =
          (cellWeight v₂ t₂ x i true * ‖(v₂ + orbitVertex t₂ i true) - c₁‖ ^ 2 +
           cellWeight v₂ t₂ x i false * ‖(v₂ + orbitVertex t₂ i false) - c₁‖ ^ 2) -
          (cellWeight v₂ t₂ x i true + cellWeight v₂ t₂ x i false) := fun i => by ring
      simp_rw [this, Finset.sum_sub_distrib, sum_cellWeight_eq_one]
      linarith
    -- Every active vertex of cell 1 is a vertex of cell 2, and vice versa
    have hact1 : ∀ (i : Fin 4) (σ : Bool), 0 < cellWeight v₁ t₁ x i σ →
        ∃ (j : Fin 4) (τ : Bool), v₁ + orbitVertex t₁ i σ = v₂ + orbitVertex t₂ j τ := by
      intro i σ hwpos
      have hterm_nn : ∀ k : Fin 4, 0 ≤ cellWeight v₁ t₁ x k true * (‖(v₁ + orbitVertex t₁ k true) - c₂‖ ^ 2 - 1) +
          cellWeight v₁ t₁ x k false * (‖(v₁ + orbitVertex t₁ k false) - c₂‖ ^ 2 - 1) := fun k =>
        add_nonneg
          (mul_nonneg (cellWeight_nonneg hx₁ k true)
            (sub_nonneg.mpr (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ k true))).1))
          (mul_nonneg (cellWeight_nonneg hx₁ k false)
            (sub_nonneg.mpr (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ k false))).1))
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nn k)).mp hlhs12_eq i (Finset.mem_univ i)
      have hσ0 : cellWeight v₁ t₁ x i σ * (‖(v₁ + orbitVertex t₁ i σ) - c₂‖ ^ 2 - 1) = 0 := by
        have ht_nn := mul_nonneg (cellWeight_nonneg hx₁ i true)
          (sub_nonneg.mpr (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i true))).1)
        have hf_nn := mul_nonneg (cellWeight_nonneg hx₁ i false)
          (sub_nonneg.mpr (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i false))).1)
        cases σ <;> linarith
      have hd1 : ‖(v₁ + orbitVertex t₁ i σ) - c₂‖ ^ 2 = 1 := by
        rcases mul_eq_zero.mp hσ0 with h | h
        · linarith
        · linarith
      exact (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i σ))).2.mp hd1
    have hact2 : ∀ (j : Fin 4) (τ : Bool), 0 < cellWeight v₂ t₂ x j τ →
        ∃ (i : Fin 4) (σ : Bool), v₂ + orbitVertex t₂ j τ = v₁ + orbitVertex t₁ i σ := by
      intro j τ hwpos
      have hterm_nn : ∀ k : Fin 4, 0 ≤ cellWeight v₂ t₂ x k true * (‖(v₂ + orbitVertex t₂ k true) - c₁‖ ^ 2 - 1) +
          cellWeight v₂ t₂ x k false * (‖(v₂ + orbitVertex t₂ k false) - c₁‖ ^ 2 - 1) := fun k =>
        add_nonneg
          (mul_nonneg (cellWeight_nonneg hx₂ k true)
            (sub_nonneg.mpr (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ k true))).1))
          (mul_nonneg (cellWeight_nonneg hx₂ k false)
            (sub_nonneg.mpr (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ k false))).1))
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nn k)).mp hlhs21_eq j (Finset.mem_univ j)
      have hτ0 : cellWeight v₂ t₂ x j τ * (‖(v₂ + orbitVertex t₂ j τ) - c₁‖ ^ 2 - 1) = 0 := by
        have ht_nn := mul_nonneg (cellWeight_nonneg hx₂ j true)
          (sub_nonneg.mpr (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ j true))).1)
        have hf_nn := mul_nonneg (cellWeight_nonneg hx₂ j false)
          (sub_nonneg.mpr (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ j false))).1)
        cases τ <;> linarith
      have hd1 : ‖(v₂ + orbitVertex t₂ j τ) - c₁‖ ^ 2 = 1 := by
        rcases mul_eq_zero.mp hτ0 with h | h
        · linarith
        · linarith
      exact (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ j τ))).2.mp hd1
    -- Two distinct cells cannot share an antipodal pair of cell 1!
    have hno_anti : ∀ i : Fin 4,
        ¬ ((∃ j₁ τ₁, v₁ + orbitVertex t₁ i true = v₂ + orbitVertex t₂ j₁ τ₁) ∧
           (∃ j₂ τ₂, v₁ + orbitVertex t₁ i false = v₂ + orbitVertex t₂ j₂ τ₂)) := by
      rintro i ⟨⟨j₁, τ₁, h1⟩, ⟨j₂, τ₂, h2⟩⟩
      have hd_t : ‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 = 1 := by rw [h1]; exact hdist2 j₁ τ₁
      have hd_f : ‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2 = 1 := by rw [h2]; exact hdist2 j₂ τ₂
      have hvt : v₁ + orbitVertex t₁ i true - c₂ = (c₁ - c₂) + orbitAxis t₁ i := by
        dsimp [c₁]
        rw [show v₁ + orbitVertex t₁ i true - c₂ = (v₁ + orbitCenter t₁ - c₂) + (orbitVertex t₁ i true - orbitCenter t₁) by abel,
          orbitVertex_sub_center]; simp
      have hvf : v₁ + orbitVertex t₁ i false - c₂ = (c₁ - c₂) - orbitAxis t₁ i := by
        dsimp [c₁]
        rw [show v₁ + orbitVertex t₁ i false - c₂ = (v₁ + orbitCenter t₁ - c₂) + (orbitVertex t₁ i false - orbitCenter t₁) by abel,
          orbitVertex_sub_center]; simp [sub_eq_add_neg]
      rw [hvt, norm_add_sq_real] at hd_t
      rw [hvf, norm_sub_sq_real] at hd_f
      have hax1 : ‖orbitAxis t₁ i‖ ^ 2 = 1 := by rw [(orbitAxis_orthonormal t₁).1 i]; norm_num
      have hdiff0 : ‖c₁ - c₂‖ ^ 2 = 0 := by linarith
      exact hceq (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (c₁ - c₂)])))
    -- Vertices of cell 1 are pairwise distinct
    have hvert1_inj : ∀ (i₁ i₂ : Fin 4) (σ₁ σ₂ : Bool),
        v₁ + orbitVertex t₁ i₁ σ₁ = v₁ + orbitVertex t₁ i₂ σ₂ → i₁ = i₂ ∧ σ₁ = σ₂ := by
      intro i₁ i₂ σ₁ σ₂ heq
      have hsub : (if σ₁ then (1 : ℝ) else -1) • orbitAxis t₁ i₁ =
          (if σ₂ then (1 : ℝ) else -1) • orbitAxis t₁ i₂ := by
        rw [← orbitVertex_sub_center, ← orbitVertex_sub_center]
        have := add_left_cancel heq; rw [this]
      by_cases hi : i₁ = i₂
      · subst hi
        refine ⟨rfl, ?_⟩
        have hdot := congrArg (fun z => ⟪z, orbitAxis t₁ i₁⟫_ℝ) hsub
        simp only [inner_smul_left, real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t₁).1 i₁,
          one_pow, mul_one, starRingEnd_apply, star_trivial] at hdot
        cases σ₁ <;> cases σ₂ <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hdot <;> first | rfl | norm_num at hdot
      · exfalso
        have hdot := congrArg (fun z => ⟪z, orbitAxis t₁ i₁⟫_ℝ) hsub
        simp only [inner_smul_left, real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t₁).1 i₁,
          (orbitAxis_orthonormal t₁).2 i₂ i₁ (Ne.symm hi), one_pow, mul_one, mul_zero,
          starRingEnd_apply, star_trivial] at hdot
        cases σ₁ <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hdot <;> norm_num at hdot
    -- For every `(i, σ)`, define the matched weight `w₂_at i σ` (sum of `cellWeight v₂ t₂` over matching `(j, τ)`)
    let w₂_at : Fin 4 → Bool → ℝ := fun i σ =>
      ∑ j : Fin 4,
        ((if v₂ + orbitVertex t₂ j true = v₁ + orbitVertex t₁ i σ then cellWeight v₂ t₂ x j true else 0) +
         (if v₂ + orbitVertex t₂ j false = v₁ + orbitVertex t₁ i σ then cellWeight v₂ t₂ x j false else 0))
    have hcell2_reidx : ∀ g : E4 → E4,
        (∑ j : Fin 4, (cellWeight v₂ t₂ x j true • g (v₂ + orbitVertex t₂ j true) +
            cellWeight v₂ t₂ x j false • g (v₂ + orbitVertex t₂ j false))) =
        (∑ i : Fin 4, (w₂_at i true • g (v₁ + orbitVertex t₁ i true) +
            w₂_at i false • g (v₁ + orbitVertex t₁ i false))) := by
      intro g
      -- Rewrite as sum over `Fin 4 × Bool`
      have hsum_prod : ∀ (A : Fin 4 → Bool → E4),
          (∑ k : Fin 4, (A k true + A k false)) = ∑ p : Fin 4 × Bool, A p.1 p.2 := fun A => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => by simp [add_comm]
      have hw₂_prod : ∀ i σ, w₂_at i σ = ∑ q : Fin 4 × Bool,
          if v₂ + orbitVertex t₂ q.1 q.2 = v₁ + orbitVertex t₁ i σ then cellWeight v₂ t₂ x q.1 q.2 else 0 := by
        intro i σ; dsimp [w₂_at]; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => by simp [add_comm]
      rw [hsum_prod (fun j τ => cellWeight v₂ t₂ x j τ • g (v₂ + orbitVertex t₂ j τ)),
        hsum_prod (fun i σ => w₂_at i σ • g (v₁ + orbitVertex t₁ i σ))]
      simp_rw [hw₂_prod, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hpos : 0 < cellWeight v₂ t₂ x q.1 q.2
      · rcases hact2 q.1 q.2 hpos with ⟨i₀, σ₀, hmatch⟩
        rw [Finset.sum_eq_single (i₀, σ₀)]
        · simp [hmatch]
        · intro p _ hpne
          split_ifs with heq
          · exfalso; apply hpne
            have := hvert1_inj i₀ p.1 σ₀ p.2 (hmatch.symm.trans heq)
            exact Prod.ext this.1.symm this.2.symm
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hw0 : cellWeight v₂ t₂ x q.1 q.2 = 0 := le_antisymm (le_of_not_gt hpos) (cellWeight_nonneg hx₂ q.1 q.2)
        simp [hw0]
    -- Now prove `cellWeight v₁ t₁ x i σ = w₂_at i σ` by taking inner product with `orbitAxis t₁ i`!
    have hx_diff1 : x - c₁ = ∑ i : Fin 4,
        (cellWeight v₁ t₁ x i true - cellWeight v₁ t₁ x i false) • orbitAxis t₁ i := by
      have hid : ∑ i : Fin 4, (cellWeight v₁ t₁ x i true • (v₁ + orbitVertex t₁ i true) +
          cellWeight v₁ t₁ x i false • (v₁ + orbitVertex t₁ i false)) = x :=
        (cellInterp_eq_sum_cellWeight id v₁ t₁ x).symm.trans (cellInterp_id v₁ t₁ x)
      have h1 := sum_cellWeight_eq_one v₁ t₁ x
      have hsub : x - c₁ = ∑ i : Fin 4,
          (cellWeight v₁ t₁ x i true • ((v₁ + orbitVertex t₁ i true) - c₁) +
           cellWeight v₁ t₁ x i false • ((v₁ + orbitVertex t₁ i false) - c₁)) := by
        have hstep : ∀ i : Fin 4,
            cellWeight v₁ t₁ x i true • ((v₁ + orbitVertex t₁ i true) - c₁) +
            cellWeight v₁ t₁ x i false • ((v₁ + orbitVertex t₁ i false) - c₁) =
            (cellWeight v₁ t₁ x i true • (v₁ + orbitVertex t₁ i true) +
             cellWeight v₁ t₁ x i false • (v₁ + orbitVertex t₁ i false)) -
            (cellWeight v₁ t₁ x i true + cellWeight v₁ t₁ x i false) • c₁ := fun i => by
          rw [smul_sub, smul_sub, add_smul]; abel
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul, hid]
      rw [hsub]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ht : v₁ + orbitVertex t₁ i true - c₁ = orbitAxis t₁ i := by
        dsimp [c₁]
        rw [show v₁ + orbitVertex t₁ i true - (v₁ + orbitCenter t₁) = orbitVertex t₁ i true - orbitCenter t₁ by abel,
          orbitVertex_sub_center]; simp
      have hf : v₁ + orbitVertex t₁ i false - c₁ = -orbitAxis t₁ i := by
        dsimp [c₁]
        rw [show v₁ + orbitVertex t₁ i false - (v₁ + orbitCenter t₁) = orbitVertex t₁ i false - orbitCenter t₁ by abel,
          orbitVertex_sub_center]; simp
      rw [ht, hf, smul_neg, ← sub_eq_add_neg, ← sub_smul]
    have hx_diff2 : x - c₁ = ∑ i : Fin 4, (w₂_at i true - w₂_at i false) • orbitAxis t₁ i := by
      have hid : ∑ j : Fin 4, (cellWeight v₂ t₂ x j true • (v₂ + orbitVertex t₂ j true) +
          cellWeight v₂ t₂ x j false • (v₂ + orbitVertex t₂ j false)) = x :=
        (cellInterp_eq_sum_cellWeight id v₂ t₂ x).symm.trans (cellInterp_id v₂ t₂ x)
      have h2 := sum_cellWeight_eq_one v₂ t₂ x
      have hsub : x - c₁ = ∑ j : Fin 4,
          (cellWeight v₂ t₂ x j true • ((v₂ + orbitVertex t₂ j true) - c₁) +
           cellWeight v₂ t₂ x j false • ((v₂ + orbitVertex t₂ j false) - c₁)) := by
        have hstep : ∀ j : Fin 4,
            cellWeight v₂ t₂ x j true • ((v₂ + orbitVertex t₂ j true) - c₁) +
            cellWeight v₂ t₂ x j false • ((v₂ + orbitVertex t₂ j false) - c₁) =
            (cellWeight v₂ t₂ x j true • (v₂ + orbitVertex t₂ j true) +
             cellWeight v₂ t₂ x j false • (v₂ + orbitVertex t₂ j false)) -
            (cellWeight v₂ t₂ x j true + cellWeight v₂ t₂ x j false) • c₁ := fun j => by
          rw [smul_sub, smul_sub, add_smul]; abel
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h2, one_smul, hid]
      rw [hsub, hcell2_reidx (fun p => p - c₁)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have ht : v₁ + orbitVertex t₁ i true - c₁ = orbitAxis t₁ i := by
        dsimp [c₁]
        rw [show v₁ + orbitVertex t₁ i true - (v₁ + orbitCenter t₁) = orbitVertex t₁ i true - orbitCenter t₁ by abel,
          orbitVertex_sub_center]; simp
      have hf : v₁ + orbitVertex t₁ i false - c₁ = -orbitAxis t₁ i := by
        dsimp [c₁]
        rw [show v₁ + orbitVertex t₁ i false - (v₁ + orbitCenter t₁) = orbitVertex t₁ i false - orbitCenter t₁ by abel,
          orbitVertex_sub_center]; simp
      rw [ht, hf, smul_neg, ← sub_eq_add_neg, ← sub_smul]
    have hw_eq : ∀ (i : Fin 4) (σ : Bool), cellWeight v₁ t₁ x i σ = w₂_at i σ := by
      intro i σ
      have hdiff_eq : cellWeight v₁ t₁ x i true - cellWeight v₁ t₁ x i false =
          w₂_at i true - w₂_at i false := by
        have hdot := congrArg (fun z => ⟪z, orbitAxis t₁ i⟫_ℝ) (hx_diff1.symm.trans hx_diff2)
        simp only [sum_inner, inner_smul_left] at hdot
        have hsimp : ∀ (a : Fin 4 → ℝ),
            ∑ k : Fin 4, a k * ⟪orbitAxis t₁ k, orbitAxis t₁ i⟫_ℝ = a i := fun a => by
          rw [Finset.sum_eq_single i]
          · rw [real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t₁).1 i]; norm_num
          · intro k _ hki; rw [(orbitAxis_orthonormal t₁).2 k i hki, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        simpa only [starRingEnd_apply, star_trivial, hsimp] using hdot
      have hw₂_nn : ∀ τ : Bool, 0 ≤ w₂_at i τ := fun τ =>
        Finset.sum_nonneg fun j _ => add_nonneg
          (by split_ifs; exact cellWeight_nonneg hx₂ j true; exact le_refl 0)
          (by split_ifs; exact cellWeight_nonneg hx₂ j false; exact le_refl 0)
      -- At least one of `(i, true)` or `(i, false)` is NOT a vertex of cell 2, so BOTH weights vanish on it!
      have hnot_both : ¬ (∃ j τ, v₁ + orbitVertex t₁ i true = v₂ + orbitVertex t₂ j τ) ∨
          ¬ (∃ j τ, v₁ + orbitVertex t₁ i false = v₂ + orbitVertex t₂ j τ) := by
        by_contra h; push_neg at h; exact hno_anti i h
      rcases hnot_both with hnt | hnf
      · have hw1_t : cellWeight v₁ t₁ x i true = 0 := by
          by_contra hne
          exact hnt (hact1 i true (lt_of_le_of_ne (cellWeight_nonneg hx₁ i true) (Ne.symm hne)))
        have hw2_t : w₂_at i true = 0 := by
          dsimp [w₂_at]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h1 : v₂ + orbitVertex t₂ j true ≠ v₁ + orbitVertex t₁ i true := fun h => hnt ⟨j, true, h.symm⟩
          have h2 : v₂ + orbitVertex t₂ j false ≠ v₁ + orbitVertex t₁ i true := fun h => hnt ⟨j, false, h.symm⟩
          simp [h1, h2]
        cases σ <;> linarith
      · have hw1_f : cellWeight v₁ t₁ x i false = 0 := by
          by_contra hne
          exact hnf (hact1 i false (lt_of_le_of_ne (cellWeight_nonneg hx₁ i false) (Ne.symm hne)))
        have hw2_f : w₂_at i false = 0 := by
          dsimp [w₂_at]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h1 : v₂ + orbitVertex t₂ j true ≠ v₁ + orbitVertex t₁ i false := fun h => hnf ⟨j, true, h.symm⟩
          have h2 : v₂ + orbitVertex t₂ j false ≠ v₁ + orbitVertex t₁ i false := fun h => hnf ⟨j, false, h.symm⟩
          simp [h1, h2]
        cases σ <;> linarith
    rw [cellInterp_eq_sum_cellWeight, cellInterp_eq_sum_cellWeight, hcell2_reidx f]
    refine Finset.sum_congr rfl fun i _ => by rw [hw_eq i true, hw_eq i false]

/-- Global continuous coned-cell piecewise-affine interpolant of `f : E4 → E4` on `D₄`. -/
def interpD4 (f : E4 → E4) (x : E4) : E4 :=
  let h := delaunayCell_cover x
  cellInterp f (Classical.choose h) (Classical.choose (Classical.choose_spec h).2) x

theorem interpD4_eq_cellInterp (f : E4 → E4) {v : E4} (hv : v ∈ D4) (t : Fin 3) {x : E4}
    (hx : x ∈ delaunayCell v t) : interpD4 f x = cellInterp f v t x := by
  unfold interpD4
  set h := delaunayCell_cover x
  set v₀ := Classical.choose h
  have hv₀ : v₀ ∈ D4 := (Classical.choose_spec h).1
  set t₀ := Classical.choose (Classical.choose_spec h).2
  have hx₀ : x ∈ delaunayCell v₀ t₀ := Classical.choose_spec (Classical.choose_spec h).2
  exact cellInterp_agree_on_overlap f hv₀ hv t₀ t hx₀ hx

theorem interpD4_D4 (f : E4 → E4) {v : E4} (hv : v ∈ D4) : interpD4 f v = f v := by
  have hv_mem : v ∈ delaunayCell v 0 := by
    show ∑ i : Fin 4, |⟪v - (v + orbitCenter 0), orbitAxis 0 i⟫_ℝ| ≤ 1
    have hsub : v - (v + orbitCenter 0) = -orbitCenter 0 := by abel
    rw [hsub, orbitCenter_eq_vec 0, Fin.sum_univ_four]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, orbitAxis, orbitCellIdx,
      cellAxis0, Fin.sum_univ_four]
  rw [interpD4_eq_cellInterp f hv 0 hv_mem, cellInterp_eq_sum_cellWeight]
  have hv_vert : v + orbitVertex 0 0 false = v := by
    rw [orbitVertex_eq_int]; ext r; fin_cases r <;> simp [intVec]
  have hcoord : ∀ i : Fin 4, ⟪v - (v + orbitCenter 0), orbitAxis 0 i⟫_ℝ = if i = 0 then -1 else 0 := by
    intro i
    have hsub : v - (v + orbitCenter 0) = -orbitCenter 0 := by abel
    rw [hsub, orbitCenter_eq_vec 0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    fin_cases i <;> simp [orbitAxis, orbitCellIdx, cellAxis0]
  have hsum_abs : ∑ j : Fin 4, |⟪v - (v + orbitCenter 0), orbitAxis 0 j⟫_ℝ| = 1 := by
    simp_rw [hcoord]; simp [Fin.sum_univ_four]
  have hw : ∀ (i : Fin 4) (σ : Bool), cellWeight v 0 v i σ = if i = 0 ∧ σ = false then 1 else 0 := by
    intro i σ
    unfold cellWeight
    rw [hsum_abs, hcoord i]
    fin_cases i <;> cases σ <;> simp
  simp_rw [hw]
  simp [Fin.sum_univ_four, hv_vert]

theorem interpD4_shift (f : E4 → E4) {v : E4} (hv : v ∈ D4) (a x : E4) :
    interpD4 (fun w => f (v + w) - a) x = interpD4 f (v + x) - a := by
  rcases delaunayCell_cover x with ⟨u, hu, t, hxu⟩
  have hvu : v + u ∈ D4 := d4_add_mem_s2 hv hu
  have hxv : v + x ∈ delaunayCell (v + u) t := by
    change ∑ i : Fin 4, |⟪v + x - (v + u + orbitCenter t), orbitAxis t i⟫_ℝ| ≤ 1
    rw [show v + x - (v + u + orbitCenter t) = x - (u + orbitCenter t) by abel]
    exact hxu
  rw [interpD4_eq_cellInterp _ hu t hxu, interpD4_eq_cellInterp _ hvu t hxv]
  rw [cellInterp_eq_sum_cellWeight, cellInterp_eq_sum_cellWeight]
  have hw_eq : ∀ i σ, cellWeight (v + u) t (v + x) i σ = cellWeight u t x i σ := fun i σ => by
    simp only [cellWeight, show v + x - (v + u + orbitCenter t) = x - (u + orbitCenter t) by abel]
  simp_rw [hw_eq, smul_sub, sub_add_sub_comm, Finset.sum_sub_distrib, ← add_smul, ← Finset.sum_smul,
    sum_cellWeight_eq_one, one_smul, add_assoc]

private theorem cellInterp_continuous (f : E4 → E4) (v : E4) (t : Fin 3) :
    Continuous (cellInterp f v t) := by
  unfold cellInterp
  refine continuous_const.add (by fun_prop)

private theorem delaunayCell_isClosed (v : E4) (t : Fin 3) : IsClosed (delaunayCell v t) :=
  isClosed_le (by fun_prop) continuous_const

private theorem delaunayCell_subset_closedBall (v : E4) (t : Fin 3) :
    delaunayCell v t ⊆ Metric.closedBall (v + orbitCenter t) 1 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have h1 : ‖x - (v + orbitCenter t)‖ ^ 2 ≤ 1 := by
    have hvar := variance_cellWeight v t x (v + orbitCenter t)
    have hd : ∀ (i : Fin 4) (σ : Bool), ‖v + orbitVertex t i σ - (v + orbitCenter t)‖ ^ 2 = 1 := by
      intro i σ
      rw [show v + orbitVertex t i σ - (v + orbitCenter t) = orbitVertex t i σ - orbitCenter t by abel,
        orbitVertex_sub_center, norm_smul, Real.norm_eq_abs, (orbitAxis_orthonormal t).1 i, mul_one]
      cases σ <;> norm_num
    simp_rw [hd, mul_one] at hvar
    rw [sum_cellWeight_eq_one] at hvar
    have hnn : 0 ≤ ∑ i : Fin 4,
        (cellWeight v t x i true * ‖v + orbitVertex t i true - x‖ ^ 2 +
         cellWeight v t x i false * ‖v + orbitVertex t i false - x‖ ^ 2) :=
      Finset.sum_nonneg fun i _ => add_nonneg
        (mul_nonneg (cellWeight_nonneg hx i true) (sq_nonneg _))
        (mul_nonneg (cellWeight_nonneg hx i false) (sq_nonneg _))
    linarith
  nlinarith [norm_nonneg (x - (v + orbitCenter t))]

theorem interpD4_continuous (f : E4 → E4) : Continuous (interpD4 f) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  -- Only finitely many `(v, t)` can intersect `closedBall x₀ 1`
  let B : ℕ := Nat.ceil (‖x₀‖ + 5)
  let V : Finset E4 := (d4IntBox B).image intVec
  have hcover_ball : ∀ x ∈ Metric.closedBall x₀ 1, ∃ v ∈ V, ∃ t : Fin 3, x ∈ delaunayCell v t := by
    intro x hx
    rcases delaunayCell_cover x with ⟨v, hv, t, hxt⟩
    refine ⟨v, ?_, t, hxt⟩
    have hdist_xc : ‖x - (v + orbitCenter t)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using delaunayCell_subset_closedBall v t hxt
    have hc_le : ‖orbitCenter t‖ ≤ 1 := by
      have hsq : ‖orbitCenter t‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        match t with
        | ⟨0, _⟩ => change ∑ i : Fin 4, ‖(orbitCenter 0) i‖ ^ 2 = 1; rw [orbitCenter_eq_vec 0]; simp [Fin.sum_univ_four]
        | ⟨1, _⟩ => change ∑ i : Fin 4, ‖(orbitCenter 1) i‖ ^ 2 = 1; rw [orbitCenter_eq_vec 1]; simp [Fin.sum_univ_four]; norm_num
        | ⟨2, _⟩ => change ∑ i : Fin 4, ‖(orbitCenter 2) i‖ ^ 2 = 1; rw [orbitCenter_eq_vec 2]; simp [Fin.sum_univ_four]; norm_num
      nlinarith [norm_nonneg (orbitCenter t)]
    have hxx0 : ‖x - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hv_norm : ‖v‖ ≤ ‖x₀‖ + 3 := by
      have h1 : v = x₀ + (x - x₀) - (x - (v + orbitCenter t)) - orbitCenter t := by abel
      calc ‖v‖ = ‖x₀ + (x - x₀) - (x - (v + orbitCenter t)) - orbitCenter t‖ := by conv_lhs => rw [h1]
        _ ≤ ‖x₀ + (x - x₀) - (x - (v + orbitCenter t))‖ + ‖orbitCenter t‖ := norm_sub_le _ _
        _ ≤ ‖x₀ + (x - x₀)‖ + ‖x - (v + orbitCenter t)‖ + ‖orbitCenter t‖ := by linarith [norm_sub_le (x₀ + (x - x₀)) (x - (v + orbitCenter t))]
        _ ≤ ‖x₀‖ + ‖x - x₀‖ + ‖x - (v + orbitCenter t)‖ + ‖orbitCenter t‖ := by linarith [norm_add_le x₀ (x - x₀)]
        _ ≤ ‖x₀‖ + 3 := by linarith
    rcases hv with ⟨z, hz, hev⟩
    rw [Finset.mem_image]
    refine ⟨z, ?_, by ext i; exact (hz i).symm⟩
    simp only [d4IntBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ?_, Int.even_iff.mp hev⟩
    have hzi : |(z i : ℝ)| ≤ ‖v‖ := by
      rw [← hz i]; exact PiLp.norm_apply_le v i
    have hB : ‖x₀‖ + 5 ≤ (B : ℝ) := Nat.le_ceil _
    have hleB : |(z i : ℝ)| ≤ (B : ℝ) := by linarith
    rw [abs_le] at hleB
    exact ⟨by exact_mod_cast hleB.1, by exact_mod_cast hleB.2⟩
  -- Continuity at `x₀`: let `F` be the finite set of pairs `(v, t)` in `V × Fin 3` with `x₀ ∉ delaunayCell v t`.
  -- Their union is closed and misses `x₀`, so a neighborhood of `x₀` only meets cells containing `x₀`!
  let badPairs : Finset (E4 × Fin 3) := (V ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p => x₀ ∉ delaunayCell p.1 p.2
  let U : Set E4 := Metric.ball x₀ 1 \ ⋃ p ∈ badPairs, delaunayCell p.1 p.2
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.sdiff (badPairs.finite_toSet.isClosed_biUnion fun p _ => delaunayCell_isClosed p.1 p.2)
  have hx0_U : x₀ ∈ U := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro p hp; exact (Finset.mem_filter.mp hp).2
  rw [Metric.continuousAt_iff]
  intro ε hε
  -- For each good pair `(v, t)` containing `x₀`, get `δ_{v,t} > 0` from continuity of `cellInterp f v t`
  let goodPairs : Finset (E4 × Fin 3) := (V ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p =>
    p.1 ∈ D4 ∧ x₀ ∈ delaunayCell p.1 p.2
  have hgood_cont : ∀ p ∈ goodPairs, ∃ δ > 0, ∀ x, dist x x₀ < δ →
      dist (cellInterp f p.1 p.2 x) (cellInterp f p.1 p.2 x₀) < ε := fun p _ =>
    Metric.continuousAt_iff.mp (cellInterp_continuous f p.1 p.2).continuousAt ε hε
  rcases Metric.isOpen_iff.mp hU_open x₀ hx0_U with ⟨δ₀, hδ₀, hball_U⟩
  choose δ_fn hδ_pos hδ_spec using hgood_cont
  let δ : ℝ := min δ₀ (goodPairs.attach.inf' (by
    rcases hcover_ball x₀ (Metric.mem_closedBall_self zero_le_one) with ⟨v, hv, t, hxt⟩
    have hvD4 : v ∈ D4 := by
      rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
      exact ⟨z, fun _ => rfl, Int.even_iff.mpr (Finset.mem_filter.mp hz).2⟩
    exact ⟨⟨(v, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ t⟩, hvD4, hxt⟩⟩,
      Finset.mem_attach _ _⟩)
    fun p => δ_fn p.1 p.2)
  have hδ : 0 < δ := lt_min hδ₀ (by
    rw [Finset.lt_inf'_iff]; intro p _; exact hδ_pos p.1 p.2)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hxU : x ∈ U := hball_U (lt_of_lt_of_le hx (min_le_left _ _))
  have hxball : x ∈ Metric.closedBall x₀ 1 := Metric.ball_subset_closedBall hxU.1
  rcases hcover_ball x hxball with ⟨v, hv, t, hxt⟩
  have hvD4 : v ∈ D4 := by
    rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
    exact ⟨z, fun _ => rfl, Int.even_iff.mpr (Finset.mem_filter.mp hz).2⟩
  have hx0_cell : x₀ ∈ delaunayCell v t := by
    by_contra hnot
    have hbad : (v, t) ∈ badPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ t⟩, hnot⟩
    exact hxU.2 (Set.mem_biUnion hbad hxt)
  have hgood : (v, t) ∈ goodPairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ t⟩, hvD4, hx0_cell⟩
  rw [interpD4_eq_cellInterp f hvD4 t hxt, interpD4_eq_cellInterp f hvD4 t hx0_cell]
  have hlt : dist x x₀ < δ_fn (v, t) hgood :=
    lt_of_lt_of_le hx (le_trans (min_le_right _ _)
      (Finset.inf'_le (f := fun p : {p // p ∈ goodPairs} => δ_fn p.1 p.2)
        (Finset.mem_attach _ ⟨(v, t), hgood⟩)))
  exact hδ_spec (v, t) hgood x hlt

/-- Open interior of the coned 4-simplex `cellSimplex v t σ`. -/
def cellSimplexInt (v : E4) (t : Fin 3) (σ : Fin 4 → Bool) : Set E4 :=
  {x | (∀ i : Fin 4, 0 < (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ) ∧
       ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ < 1}

theorem cellSimplexInt_isOpen (v : E4) (t : Fin 3) (σ : Fin 4 → Bool) :
    IsOpen (cellSimplexInt v t σ) := by
  have heq : cellSimplexInt v t σ =
      (⋂ i : Fin 4, {x : E4 | 0 < (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ}) ∩
      {x : E4 | ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ < 1} := by
    ext x; simp [cellSimplexInt]
  rw [heq]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) ?_
  · exact isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_lt (by fun_prop) continuous_const

theorem cellSimplexInt_subset_cellSimplex (v : E4) (t : Fin 3) (σ : Fin 4 → Bool) :
    cellSimplexInt v t σ ⊆ cellSimplex v t σ := by
  intro x ⟨hpos, hsum⟩
  let lam : Fin 4 → ℝ := fun i => (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ
  refine ⟨lam, fun i => le_of_lt (hpos i), le_of_lt hsum, ?_⟩
  have hdecomp : x - (v + orbitCenter t) =
      ∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i := by
    let U := orbitAxisMat t
    have hUUt := (orbitAxisMat_orth t).2.1
    ext r
    have hmul : (U *ᵥ (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp)) r = (x - (v + orbitCenter t)) r := by
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    rw [← hmul, Matrix.mulVec, dotProduct]
    have hsum' : (∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i).ofLp r =
        ∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ * orbitAxis t i r := by
      simp [Fin.sum_univ_four]
    rw [hsum']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [U, orbitAxisMat, Matrix.of_apply, Matrix.transpose_apply, Pi.star_apply, star_trivial]
    rw [mul_comm]
  have hsmul : ∀ i : Fin 4,
      lam i • ((if σ i then (1 : ℝ) else -1) • orbitAxis t i) =
      ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i := fun i => by
    rw [smul_smul]; dsimp [lam]; cases σ i <;> simp
  simp_rw [hsmul, ← hdecomp]; abel

theorem cellSimplex_subset_delaunayCell (v : E4) (t : Fin 3) (σ : Fin 4 → Bool) :
    cellSimplex v t σ ⊆ delaunayCell v t := by
  rintro x ⟨lam, hlam_nn, hlam_sum, rfl⟩
  show ∑ i : Fin 4, |⟪v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
      (v + orbitCenter t), orbitAxis t i⟫_ℝ| ≤ 1
  simp only [add_sub_cancel_left, sum_inner, inner_smul_left]
  have hterm : ∀ i : Fin 4,
      |∑ j : Fin 4, lam j * ((if σ j then (1 : ℝ) else -1) * ⟪orbitAxis t j, orbitAxis t i⟫_ℝ)| = lam i := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t).1 i, one_pow, mul_one,
        abs_mul, abs_of_nonneg (hlam_nn i)]
      cases σ i <;> simp
    · intro j _ hji; rw [(orbitAxis_orthonormal t).2 j i hji, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  simpa only [starRingEnd_apply, star_trivial, hterm] using hlam_sum

private theorem cellInterp_eq_affine_on_simplex (f : E4 → E4) (v : E4) (t : Fin 3) (σ : Fin 4 → Bool)
    {x : E4} (hx : x ∈ cellSimplex v t σ) :
    cellInterp f v t x =
      cellMean f v t + (cellSimplexGrad f v t σ).toEuclideanLin (x - (v + orbitCenter t)) := by
  rcases hx with ⟨lam, hlam_nn, _, rfl⟩
  have hinner : ∀ i : Fin 4,
      ⟪v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
        (v + orbitCenter t), orbitAxis t i⟫_ℝ =
      (if σ i then (1 : ℝ) else -1) * lam i := by
    intro i
    simp only [add_sub_cancel_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t).1 i]; ring
    · intro j _ hji; rw [(orbitAxis_orthonormal t).2 j i hji, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  ext r
  simp only [cellInterp, PiLp.add_apply,
    toEuclideanLin_apply_coord, cellSimplexGrad, Matrix.of_apply]
  congr 1
  have hsum_L : (∑ i : Fin 4,
      (max ⟪v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
          (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 • (f (v + orbitVertex t i true) - cellMean f v t) +
       max (-⟪v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
          (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 • (f (v + orbitVertex t i false) - cellMean f v t))).ofLp r =
      ∑ i : Fin 4,
      (max ⟪v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
          (v + orbitCenter t), orbitAxis t i⟫_ℝ 0 * (f (v + orbitVertex t i true) - cellMean f v t) r +
       max (-⟪v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
          (v + orbitCenter t), orbitAxis t i⟫_ℝ) 0 * (f (v + orbitVertex t i false) - cellMean f v t) r) := by
    simp [Fin.sum_univ_four]
  rw [hsum_L]
  have hrhs : ∑ c : Fin 4, (∑ i : Fin 4, (f (v + orbitVertex t i (σ i)) - cellMean f v t) r *
      ((if σ i then (1 : ℝ) else -1) * orbitAxis t i c)) *
      (v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
        (v + orbitCenter t)) c =
      ∑ i : Fin 4, (f (v + orbitVertex t i (σ i)) - cellMean f v t) r *
        ((if σ i then (1 : ℝ) else -1) *
          ⟪v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
            (v + orbitCenter t), orbitAxis t i⟫_ℝ) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by simp only [star_trivial]; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hinner i]
  cases hσ : σ i
  · simp only [Bool.false_eq_true, ite_false, neg_one_mul, neg_neg,
      max_eq_right (neg_nonpos.mpr (hlam_nn i)), max_eq_left (hlam_nn i), zero_mul, zero_add]
    ring
  · simp only [ite_true, one_mul,
      max_eq_left (hlam_nn i), max_eq_right (neg_nonpos.mpr (hlam_nn i)), zero_mul, add_zero]
    ring

private theorem interpD4_hasFDerivAt_simplexInt (f : E4 → E4) {v : E4} (hv : v ∈ D4)
    (t : Fin 3) (σ : Fin 4 → Bool) {x : E4} (hx : x ∈ cellSimplexInt v t σ) :
    HasFDerivAt (interpD4 f) (Matrix.toEuclideanLin (cellSimplexGrad f v t σ)).toContinuousLinearMap x := by
  have heq : interpD4 f =ᶠ[nhds x]
      fun y => cellMean f v t + (cellSimplexGrad f v t σ).toEuclideanLin (y - (v + orbitCenter t)) := by
    filter_upwards [(cellSimplexInt_isOpen v t σ).mem_nhds hx] with y hy
    have hys := cellSimplexInt_subset_cellSimplex v t σ hy
    rw [interpD4_eq_cellInterp f hv t (cellSimplex_subset_delaunayCell v t σ hys),
      cellInterp_eq_affine_on_simplex f v t σ hys]
  let L : E4 →L[ℝ] E4 := (Matrix.toEuclideanLin (cellSimplexGrad f v t σ)).toContinuousLinearMap
  have h1 : HasFDerivAt (fun y : E4 => y - (v + orbitCenter t)) (ContinuousLinearMap.id ℝ E4) x :=
    (hasFDerivAt_id x).sub_const _
  have h2 : HasFDerivAt (fun y : E4 => L (y - (v + orbitCenter t))) L x := by
    have hc := L.hasFDerivAt.comp x h1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hc
  have h3 : HasFDerivAt (fun y : E4 => cellMean f v t + L (y - (v + orbitCenter t))) L x := by
    exact h2.const_add (cellMean f v t)
  exact h3.congr_of_eventuallyEq heq

private theorem hyperplane_measure_zero (u : E4) (hu : u ≠ 0) (c : ℝ) :
    (volume : Measure E4) {x : E4 | ⟪x, u⟫_ℝ = c} = 0 := by
  let φ : E4 →ₗ[ℝ] ℝ := innerSL ℝ u
  let K : Submodule ℝ E4 := LinearMap.ker φ
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have huK : u ∈ K := htop ▸ Submodule.mem_top
    have h0 : ⟪u, u⟫_ℝ = 0 := by
      simpa [K, φ, LinearMap.mem_ker, innerSL_apply_apply] using huK
    exact hu (inner_self_eq_zero.mp h0)
  let x₀ : E4 := (c / ‖u‖ ^ 2) • u
  have hx₀ : ⟪x₀, u⟫_ℝ = c := by
    dsimp [x₀]
    rw [inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
    have hnz : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    field_simp
  have hset : {x : E4 | ⟪x, u⟫_ℝ = c} = (fun y => x₀ + y) '' (K : Set E4) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, K, LinearMap.mem_ker, φ]
    constructor
    · intro hx
      refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
      change ⟪u, x - x₀⟫_ℝ = 0
      rw [inner_sub_right, real_inner_comm x u, real_inner_comm x₀ u, hx, hx₀, sub_self]
    · rintro ⟨y, hy, rfl⟩
      have hy' : ⟪u, y⟫_ℝ = 0 := hy
      rw [inner_add_left, hx₀, real_inner_comm, hy', add_zero]
  rw [hset]
  have htrans : (volume : Measure E4) ((fun y => x₀ + y) '' (K : Set E4)) = volume (K : Set E4) := by
    simpa [Set.image_add_left] using Measure.addHaar_preimage_add_left (volume : Measure E4) (-x₀) (K : Set E4)
  rw [htrans]
  exact Measure.addHaar_submodule (volume : Measure E4) K hK_ne_top

theorem delaunayCell_boundary_measure_zero :
    (volume : Measure E4) ((⋃ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool), cellSimplexInt (v : E4) t σ)ᶜ) = 0 := by
  haveI : Countable D4 := by
    let emb : D4 → (Fin 4 → ℤ) := fun v => Classical.choose v.2
    have hemb : Function.Injective emb := by
      intro a b hab
      apply Subtype.ext
      ext i
      have ha := (Classical.choose_spec a.2).1 i
      have hb := (Classical.choose_spec b.2).1 i
      have h_eq : Classical.choose a.2 i = Classical.choose b.2 i := congrFun hab i
      rw [ha, hb, h_eq]
    exact Function.Injective.countable hemb
  -- Every point outside the union of open simplex interiors lies on one of the countably many hyperplanes
  -- `⟪x - (v + orbitCenter t), orbitAxis t i⟫ = 0` or `∑ s_i ⟪x - (v + orbitCenter t), orbitAxis t i⟫ = 1`.
  have hsub : ((⋃ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool), cellSimplexInt (v : E4) t σ)ᶜ) ⊆
      (⋃ (v : D4) (t : Fin 3) (i : Fin 4), {x : E4 | ⟪x, orbitAxis t i⟫_ℝ = ⟪(v : E4) + orbitCenter t, orbitAxis t i⟫_ℝ}) ∪
      (⋃ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool),
        {x : E4 | ⟪x, ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) • orbitAxis t i⟫_ℝ =
          1 + ⟪(v : E4) + orbitCenter t, ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) • orbitAxis t i⟫_ℝ}) := by
    intro x hx
    rcases delaunayCell_cover x with ⟨v, hv, t, hxt⟩
    let σ : Fin 4 → Bool := fun i => decide (0 ≤ ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ)
    have hnot : x ∉ cellSimplexInt v t σ := fun h =>
      hx (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨σ, h⟩⟩⟩)
    by_cases hzero : ∃ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ = 0
    · rcases hzero with ⟨i, hi⟩
      left
      refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨i, ?_⟩⟩⟩
      show ⟪x, orbitAxis t i⟫_ℝ = ⟪v + orbitCenter t, orbitAxis t i⟫_ℝ
      rw [inner_sub_left] at hi; linarith
    · push Not at hzero
      right
      refine Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨σ, ?_⟩⟩⟩
      have hpos : ∀ i : Fin 4, 0 < (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ := by
        intro i
        dsimp [σ]
        by_cases h : 0 ≤ ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ
        · simp only [decide_eq_true h, ite_true, one_mul]
          exact lt_of_le_of_ne h (Ne.symm (hzero i))
        · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, neg_one_mul]
          linarith [lt_of_not_ge h]
      have hge1 : 1 ≤ ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ := by
        by_contra hlt; exact hnot ⟨hpos, lt_of_not_ge hlt⟩
      have habs : ∀ i : Fin 4,
          (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ =
          |⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ| := fun i => by
        dsimp [σ]
        by_cases h : 0 ≤ ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ
        · simp only [decide_eq_true h, ite_true, one_mul, abs_of_nonneg h]
        · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, neg_one_mul,
            abs_of_neg (lt_of_not_ge h)]
      have hl1 : ∑ i : Fin 4, |⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ| ≤ 1 := hxt
      have heq1 : ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ = 1 := by
        simp_rw [habs] at hge1 ⊢; linarith
      show ⟪x, ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) • orbitAxis t i⟫_ℝ =
        1 + ⟪v + orbitCenter t, ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) • orbitAxis t i⟫_ℝ
      have hlin : ⟪x - (v + orbitCenter t), ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) • orbitAxis t i⟫_ℝ = 1 := by
        rw [inner_sum]
        simpa only [inner_smul_right] using heq1
      rw [inner_sub_left] at hlin; linarith
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun v => measure_iUnion_null fun t => measure_iUnion_null fun i => ?_
    apply hyperplane_measure_zero
    intro h0
    have h1 := (orbitAxis_orthonormal t).1 i
    rw [h0, norm_zero] at h1; norm_num at h1
  · refine measure_iUnion_null fun v => measure_iUnion_null fun t => measure_iUnion_null fun σ => ?_
    apply hyperplane_measure_zero
    intro h0
    have hdot := congrArg (fun z => ⟪z, orbitAxis t 0⟫_ℝ) h0
    simp only [sum_inner, inner_smul_left, inner_zero_left, starRingEnd_apply, star_trivial] at hdot
    rw [Finset.sum_eq_single (0 : Fin 4)] at hdot
    · rw [real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t).1 0] at hdot
      cases hσ0 : σ 0 <;> simp only [hσ0, ite_true, Bool.false_eq_true, ite_false] at hdot <;> norm_num at hdot
    · intro j _ hj0; rw [(orbitAxis_orthonormal t).2 j 0 hj0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h

theorem cellSimplexInt_disjoint {v₁ v₂ : E4} (hv₁ : v₁ ∈ D4) (hv₂ : v₂ ∈ D4)
    (t₁ t₂ : Fin 3) (σ₁ σ₂ : Fin 4 → Bool) {x : E4}
    (hx₁ : x ∈ cellSimplexInt v₁ t₁ σ₁) (hx₂ : x ∈ cellSimplexInt v₂ t₂ σ₂) :
    v₁ = v₂ ∧ t₁ = t₂ ∧ σ₁ = σ₂ := by
  -- First show `c₁ = c₂`: if `c₁ ≠ c₂`, then every vertex of cell 1 with `cellWeight > 0` lies in cell 2.
  -- Since `x ∈ cellSimplexInt v₁ t₁ σ₁`, `1 - ∑ |λ_i| > 0`, so ALL 8 vertices of cell 1 have `cellWeight > 0`,
  -- contradicting `hno_anti`!
  let c₁ := v₁ + orbitCenter t₁
  let c₂ := v₂ + orbitCenter t₂
  have h1_lt : ∑ i : Fin 4, |⟪x - c₁, orbitAxis t₁ i⟫_ℝ| < 1 := by
    have habs : ∀ i : Fin 4,
        |⟪x - c₁, orbitAxis t₁ i⟫_ℝ| = (if σ₁ i then (1 : ℝ) else -1) * ⟪x - c₁, orbitAxis t₁ i⟫_ℝ := by
      intro i
      have hp := hx₁.1 i
      cases hσ : σ₁ i
      · simp only [hσ, Bool.false_eq_true, ite_false, neg_one_mul] at hp ⊢
        rw [abs_of_neg (by linarith)]
      · simp only [hσ, ite_true, one_mul] at hp ⊢
        rw [abs_of_pos hp]
    simp_rw [habs]; exact hx₁.2
  have hcell1 : x ∈ delaunayCell v₁ t₁ := le_of_lt h1_lt
  have hcell2 : x ∈ delaunayCell v₂ t₂ :=
    cellSimplex_subset_delaunayCell v₂ t₂ σ₂ (cellSimplexInt_subset_cellSimplex v₂ t₂ σ₂ hx₂)
  have hceq : c₁ = c₂ := by
    by_contra hne
    have hdist1 : ∀ (i : Fin 4) (σ : Bool), ‖(v₁ + orbitVertex t₁ i σ) - c₁‖ ^ 2 = 1 := fun i σ =>
      (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i σ))).2.mpr ⟨i, σ, rfl⟩
    have hdist2 : ∀ (i : Fin 4) (σ : Bool), ‖(v₂ + orbitVertex t₂ i σ) - c₂‖ ^ 2 = 1 := fun i σ =>
      (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ i σ))).2.mpr ⟨i, σ, rfl⟩
    have h1_c1 := variance_cellWeight v₁ t₁ x c₁
    have h1_c2 := variance_cellWeight v₁ t₁ x c₂
    have h2_c1 := variance_cellWeight v₂ t₂ x c₁
    have h2_c2 := variance_cellWeight v₂ t₂ x c₂
    have hlhs11 : ∑ i : Fin 4, (cellWeight v₁ t₁ x i true * ‖(v₁ + orbitVertex t₁ i true) - c₁‖ ^ 2 +
        cellWeight v₁ t₁ x i false * ‖(v₁ + orbitVertex t₁ i false) - c₁‖ ^ 2) = 1 := by
      simp_rw [hdist1, mul_one]; exact sum_cellWeight_eq_one v₁ t₁ x
    have hlhs22 : ∑ i : Fin 4, (cellWeight v₂ t₂ x i true * ‖(v₂ + orbitVertex t₂ i true) - c₂‖ ^ 2 +
        cellWeight v₂ t₂ x i false * ‖(v₂ + orbitVertex t₂ i false) - c₂‖ ^ 2) = 1 := by
      simp_rw [hdist2, mul_one]; exact sum_cellWeight_eq_one v₂ t₂ x
    have hlhs12_ge : 1 ≤ ∑ i : Fin 4, (cellWeight v₁ t₁ x i true * ‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 +
        cellWeight v₁ t₁ x i false * ‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2) := by
      calc (1 : ℝ) = ∑ i : Fin 4, (cellWeight v₁ t₁ x i true * 1 + cellWeight v₁ t₁ x i false * 1) := by
            simp_rw [mul_one]; exact (sum_cellWeight_eq_one v₁ t₁ x).symm
        _ ≤ _ := Finset.sum_le_sum fun i _ => add_le_add
            (mul_le_mul_of_nonneg_left
              (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i true))).1
              (cellWeight_nonneg hcell1 i true))
            (mul_le_mul_of_nonneg_left
              (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ i false))).1
              (cellWeight_nonneg hcell1 i false))
    have hlhs21_ge : 1 ≤ ∑ i : Fin 4, (cellWeight v₂ t₂ x i true * ‖(v₂ + orbitVertex t₂ i true) - c₁‖ ^ 2 +
        cellWeight v₂ t₂ x i false * ‖(v₂ + orbitVertex t₂ i false) - c₁‖ ^ 2) := by
      calc (1 : ℝ) = ∑ i : Fin 4, (cellWeight v₂ t₂ x i true * 1 + cellWeight v₂ t₂ x i false * 1) := by
            simp_rw [mul_one]; exact (sum_cellWeight_eq_one v₂ t₂ x).symm
        _ ≤ _ := Finset.sum_le_sum fun i _ => add_le_add
            (mul_le_mul_of_nonneg_left
              (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ i true))).1
              (cellWeight_nonneg hcell2 i true))
            (mul_le_mul_of_nonneg_left
              (delaunayCell_empty_sphere hv₁ t₁ (d4_add_mem_s2 hv₂ (orbitVertex_mem_D4 t₂ i false))).1
              (cellWeight_nonneg hcell2 i false))
    have hxc_eq : ‖x - c₁‖ ^ 2 = ‖x - c₂‖ ^ 2 := by linarith
    have hw_pos : ∀ (i : Fin 4) (σ : Bool), 0 < cellWeight v₁ t₁ x i σ := fun i σ => by
      dsimp [cellWeight]
      have hmax_nn : 0 ≤ (if σ then max ⟪x - c₁, orbitAxis t₁ i⟫_ℝ 0 else max (-⟪x - c₁, orbitAxis t₁ i⟫_ℝ) 0) := by
        cases σ <;> simp [le_max_right]
      linarith
    have hlhs12_eq : ∑ i : Fin 4, (cellWeight v₁ t₁ x i true * (‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 - 1) +
        cellWeight v₁ t₁ x i false * (‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2 - 1)) = 0 := by
      have : ∀ i : Fin 4,
          cellWeight v₁ t₁ x i true * (‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 - 1) +
          cellWeight v₁ t₁ x i false * (‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2 - 1) =
          (cellWeight v₁ t₁ x i true * ‖(v₁ + orbitVertex t₁ i true) - c₂‖ ^ 2 +
           cellWeight v₁ t₁ x i false * ‖(v₁ + orbitVertex t₁ i false) - c₂‖ ^ 2) -
          (cellWeight v₁ t₁ x i true + cellWeight v₁ t₁ x i false) := fun i => by ring
      simp_rw [this, Finset.sum_sub_distrib, sum_cellWeight_eq_one]
      linarith
    have hd_all : ∀ (σ : Bool), ‖(v₁ + orbitVertex t₁ 0 σ) - c₂‖ ^ 2 = 1 := by
      intro σ
      have hterm_nn : ∀ k : Fin 4, 0 ≤ cellWeight v₁ t₁ x k true * (‖(v₁ + orbitVertex t₁ k true) - c₂‖ ^ 2 - 1) +
          cellWeight v₁ t₁ x k false * (‖(v₁ + orbitVertex t₁ k false) - c₂‖ ^ 2 - 1) := fun k =>
        add_nonneg
          (mul_nonneg (cellWeight_nonneg hcell1 k true)
            (sub_nonneg.mpr (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ k true))).1))
          (mul_nonneg (cellWeight_nonneg hcell1 k false)
            (sub_nonneg.mpr (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ k false))).1))
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nn k)).mp hlhs12_eq 0 (Finset.mem_univ 0)
      have ht_nn := mul_nonneg (cellWeight_nonneg hcell1 0 true)
        (sub_nonneg.mpr (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ 0 true))).1)
      have hf_nn := mul_nonneg (cellWeight_nonneg hcell1 0 false)
        (sub_nonneg.mpr (delaunayCell_empty_sphere hv₂ t₂ (d4_add_mem_s2 hv₁ (orbitVertex_mem_D4 t₁ 0 false))).1)
      have hσ0 : cellWeight v₁ t₁ x 0 σ * (‖(v₁ + orbitVertex t₁ 0 σ) - c₂‖ ^ 2 - 1) = 0 := by
        cases σ <;> linarith
      rcases mul_eq_zero.mp hσ0 with h | h
      · linarith [hw_pos 0 σ]
      · linarith
    have hd_t := hd_all true; have hd_f := hd_all false
    have hvt : v₁ + orbitVertex t₁ 0 true - c₂ = (c₁ - c₂) + orbitAxis t₁ 0 := by
      dsimp [c₁]
      rw [show v₁ + orbitVertex t₁ 0 true - c₂ = (v₁ + orbitCenter t₁ - c₂) + (orbitVertex t₁ 0 true - orbitCenter t₁) by abel,
        orbitVertex_sub_center]; simp
    have hvf : v₁ + orbitVertex t₁ 0 false - c₂ = (c₁ - c₂) - orbitAxis t₁ 0 := by
      dsimp [c₁]
      rw [show v₁ + orbitVertex t₁ 0 false - c₂ = (v₁ + orbitCenter t₁ - c₂) + (orbitVertex t₁ 0 false - orbitCenter t₁) by abel,
        orbitVertex_sub_center]; simp [sub_eq_add_neg]
    rw [hvt, norm_add_sq_real] at hd_t; rw [hvf, norm_sub_sq_real] at hd_f
    have hax1 : ‖orbitAxis t₁ 0‖ ^ 2 = 1 := by rw [(orbitAxis_orthonormal t₁).1 0]; norm_num
    have hdiff0 : ‖c₁ - c₂‖ ^ 2 = 0 := by linarith
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (c₁ - c₂)])))
  rcases orbitCell_eq_of_center_eq hv₁ hv₂ hceq with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, ?_⟩
  funext i
  have h1 := hx₁.1 i; have h2 := hx₂.1 i
  cases hσ1 : σ₁ i <;> cases hσ2 : σ₂ i <;> simp [hσ1, hσ2] at h1 h2 ⊢ <;> linarith

/-! ### Elementary Hadamard/Banach global bi-Lipschitz homeomorphism theorem -/

private theorem global_bilip_of_local_ortho (f : E4 → E4)
    (hloc : ∀ x₀ : E4, ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x ∈ Metric.closedBall x₀ 1, ∀ y ∈ Metric.closedBall x₀ 1,
      ‖(O.symm (f x - f x₀) - (x - x₀)) - (O.symm (f y - f x₀) - (y - x₀))‖ ≤ (1 / 20 : ℝ) * ‖x - y‖) :
    LipschitzWith (11 / 10 : NNReal) f ∧
    (∀ x y : E4, (9 / 10 : ℝ) * ‖x - y‖ ≤ ‖f x - f y‖) ∧
    Function.Surjective f := by
  have hloc_bilip : ∀ x₀ : E4, ∀ x ∈ Metric.closedBall x₀ 1, ∀ y ∈ Metric.closedBall x₀ 1,
      (19 / 20 : ℝ) * ‖x - y‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ (21 / 20 : ℝ) * ‖x - y‖ := by
    intro x₀ x hx y hy
    rcases hloc x₀ with ⟨O, hO⟩
    have hdiff := hO x hx y hy
    have heq : (O.symm (f x - f x₀) - (x - x₀)) - (O.symm (f y - f x₀) - (y - x₀)) =
        O.symm (f x - f y) - (x - y) := by
      have hOsub : O.symm (f x - f y) = O.symm (f x - f x₀) - O.symm (f y - f x₀) := by
        rw [← map_sub]; congr 1; abel
      rw [hOsub]; abel
    rw [heq] at hdiff
    have hnormO : ‖O.symm (f x - f y)‖ = ‖f x - f y‖ := O.symm.norm_map (f x - f y)
    have hlo : ‖x - y‖ - ‖O.symm (f x - f y)‖ ≤ ‖O.symm (f x - f y) - (x - y)‖ := by
      have h := norm_sub_norm_le (x - y) (O.symm (f x - f y))
      rwa [norm_sub_rev (x - y) (O.symm (f x - f y))] at h
    have hhi : ‖O.symm (f x - f y)‖ - ‖x - y‖ ≤ ‖O.symm (f x - f y) - (x - y)‖ :=
      norm_sub_norm_le (O.symm (f x - f y)) (x - y)
    rw [hnormO] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  -- Global upper Lipschitz `11/10` by straight-segment subdivision
  have hlip : LipschitzWith (11 / 10 : NNReal) f := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    obtain ⟨N, hN_pos, hN_le⟩ : ∃ N : ℕ, 0 < N ∧ ‖x - y‖ ≤ (N : ℝ) :=
      ⟨Nat.ceil ‖x - y‖ + 1, by omega, by push_cast; linarith [Nat.le_ceil ‖x - y‖]⟩
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
    let p : ℕ → E4 := fun k => y + ((k : ℝ) / (N : ℝ)) • (x - y)
    have hp0 : p 0 = y := by simp [p]
    have hpN : p N = x := by
      dsimp [p]; rw [div_self hN0, one_smul]; abel
    have hstep : ∀ k : ℕ, ‖f (p (k + 1)) - f (p k)‖ ≤ (21 / 20 : ℝ) * (‖x - y‖ / (N : ℝ)) := by
      intro k
      have hdiff : p (k + 1) - p k = ((1 : ℝ) / (N : ℝ)) • (x - y) := by
        dsimp [p]; push_cast; rw [add_div, add_smul]; abel
      have hdist : ‖p (k + 1) - p k‖ = ‖x - y‖ / (N : ℝ) := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div, div_eq_inv_mul]
      have hmem : p (k + 1) ∈ Metric.closedBall (p k) 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, hdist]
        exact div_le_one_of_le₀ hN_le (by positivity)
      have hle := (hloc_bilip (p k) (p (k + 1)) hmem (p k) (Metric.mem_closedBall_self zero_le_one)).2
      rwa [hdist] at hle
    have hteles : f x - f y = ∑ k ∈ Finset.range N, (f (p (k + 1)) - f (p k)) := by
      rw [Finset.sum_range_sub (fun k => f (p k)), hpN, hp0]
    calc ‖f x - f y‖ = ‖∑ k ∈ Finset.range N, (f (p (k + 1)) - f (p k))‖ := by rw [hteles]
      _ ≤ ∑ k ∈ Finset.range N, ‖f (p (k + 1)) - f (p k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, ((21 / 20 : ℝ) * (‖x - y‖ / (N : ℝ))) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (21 / 20 : ℝ) * ‖x - y‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
      _ ≤ ((11 / 10 : NNReal) : ℝ) * ‖x - y‖ := by norm_num; linarith [norm_nonneg (x - y)]
  -- Local inverse via Banach fixed point theorem on `closedBall x₀ 1`
  have hex_locInv : ∀ (x₀ y : E4), ‖y - f x₀‖ ≤ 4 / 5 →
      ∃ x ∈ Metric.closedBall x₀ 1, f x = y ∧ ‖x - x₀‖ ≤ (20 / 19 : ℝ) * ‖y - f x₀‖ := by
    intro x₀ y hy
    rcases hloc x₀ with ⟨O, hO⟩
    let B := Metric.closedBall x₀ 1
    let T : B → B := fun z =>
      ⟨x₀ + O.symm (y - f x₀) - (O.symm (f z.1 - f x₀) - (z.1 - x₀)), by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : (x₀ + O.symm (y - f x₀) - (O.symm (f z.1 - f x₀) - (z.1 - x₀))) - x₀ =
            O.symm (y - f x₀) - ((O.symm (f z.1 - f x₀) - (z.1 - x₀)) -
              (O.symm (f x₀ - f x₀) - (x₀ - x₀))) := by
          simp only [sub_self, map_zero, sub_zero]; abel
        rw [hsub]
        have hz1 : ‖z.1 - x₀‖ ≤ 1 := by
          have hzB : z.1 ∈ Metric.closedBall x₀ 1 := z.2
          rwa [Metric.mem_closedBall, dist_eq_norm] at hzB
        have hg := hO z.1 z.2 x₀ (Metric.mem_closedBall_self zero_le_one)
        calc ‖O.symm (y - f x₀) - ((O.symm (f z.1 - f x₀) - (z.1 - x₀)) -
              (O.symm (f x₀ - f x₀) - (x₀ - x₀)))‖
            ≤ ‖O.symm (y - f x₀)‖ + ‖(O.symm (f z.1 - f x₀) - (z.1 - x₀)) -
              (O.symm (f x₀ - f x₀) - (x₀ - x₀))‖ := norm_sub_le _ _
          _ ≤ ‖y - f x₀‖ + (1 / 20 : ℝ) * ‖z.1 - x₀‖ := by rw [O.symm.norm_map]; linarith
          _ ≤ 4 / 5 + (1 / 20 : ℝ) * 1 := by linarith
          _ ≤ 1 := by norm_num⟩
    have hcontr : ContractingWith (1 / 20 : NNReal) T := by
      refine ⟨by norm_num, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      change ‖(x₀ + O.symm (y - f x₀) - (O.symm (f a.1 - f x₀) - (a.1 - x₀))) -
          (x₀ + O.symm (y - f x₀) - (O.symm (f b.1 - f x₀) - (b.1 - x₀)))‖ ≤
        ((1 / 20 : NNReal) : ℝ) * ‖a.1 - b.1‖
      rw [show (x₀ + O.symm (y - f x₀) - (O.symm (f a.1 - f x₀) - (a.1 - x₀))) -
            (x₀ + O.symm (y - f x₀) - (O.symm (f b.1 - f x₀) - (b.1 - x₀))) =
          -((O.symm (f a.1 - f x₀) - (a.1 - x₀)) - (O.symm (f b.1 - f x₀) - (b.1 - x₀))) by abel,
        norm_neg]
      simpa using hO a.1 a.2 b.1 b.2
    have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
    let z₀ : B := ⟨x₀, Metric.mem_closedBall_self zero_le_one⟩
    rcases hcontr.exists_fixedPoint z₀ (edist_ne_top z₀ (T z₀)) with ⟨x, hx_fix, _⟩
    have hfx : f x.1 = y := by
      have h1 : x₀ + O.symm (y - f x₀) - (O.symm (f x.1 - f x₀) - (x.1 - x₀)) = x.1 :=
        congrArg Subtype.val hx_fix
      have h2 : O.symm (y - f x₀) = O.symm (f x.1 - f x₀) := by
        have h3 : O.symm (y - f x₀) - O.symm (f x.1 - f x₀) = 0 := by
          have := congrArg (fun w => w - x.1) h1
          simp only [sub_self] at this
          rw [← this]; abel
        exact sub_eq_zero.mp h3
      have h3 : y - f x₀ = f x.1 - f x₀ := O.symm.injective h2
      have h4 := congrArg (fun w => w + f x₀) h3
      simpa using h4.symm
    have hdist : ‖x.1 - x₀‖ ≤ (20 / 19 : ℝ) * ‖y - f x₀‖ := by
      have hlo := (hloc_bilip x₀ x.1 x.2 x₀ (Metric.mem_closedBall_self zero_le_one)).1
      rw [hfx] at hlo; linarith
    exact ⟨x.1, x.2, hfx, hdist⟩
  -- Canonical local inverse function
  let locInv : E4 → E4 → E4 := fun x₀ y =>
    if h : ‖y - f x₀‖ ≤ 4 / 5 then Classical.choose (hex_locInv x₀ y h) else x₀
  have hlocInv_spec : ∀ x₀ y, ‖y - f x₀‖ ≤ 4 / 5 →
      locInv x₀ y ∈ Metric.closedBall x₀ 1 ∧ f (locInv x₀ y) = y ∧
      ‖locInv x₀ y - x₀‖ ≤ (20 / 19 : ℝ) * ‖y - f x₀‖ := fun x₀ y h => by
    simp only [locInv, h, ↓reduceDIte]
    exact Classical.choose_spec (hex_locInv x₀ y h)
  -- Uniqueness of continuous path lifts on `[0, 1]`
  have hlift_unique : ∀ (α β : ℝ → E4), ContinuousOn α (Set.Icc 0 1) → ContinuousOn β (Set.Icc 0 1) →
      α 0 = β 0 → (∀ t ∈ Set.Icc (0 : ℝ) 1, f (α t) = f (β t)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, α t = β t := by
    intro α β hα hβ h0 hfeq
    let S : Set (Set.Icc (0 : ℝ) 1) := {t | α t.1 = β t.1}
    have hS_closed : IsClosed S :=
      isClosed_eq hα.domRestrict hβ.domRestrict
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      have hcont : ContinuousAt (fun s : Set.Icc (0 : ℝ) 1 => (α s.1, β s.1)) t :=
        hα.domRestrict.continuousAt.prodMk hβ.domRestrict.continuousAt
      have hball : Metric.ball (α t.1) 1 ×ˢ Metric.ball (α t.1) 1 ∈ nhds (α t.1, β t.1) := by
        rw [← ht]; exact (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
          ⟨Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩
      filter_upwards [hcont hball] with s hs
      have h1 : α s.1 ∈ Metric.closedBall (α t.1) 1 := Metric.ball_subset_closedBall hs.1
      have h2 : β s.1 ∈ Metric.closedBall (α t.1) 1 := Metric.ball_subset_closedBall hs.2
      have hlo := (hloc_bilip (α t.1) (α s.1) h1 (β s.1) h2).1
      rw [hfeq s.1 s.2, sub_self, norm_zero] at hlo
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (α s.1 - β s.1)]))
    have hS_ne : S.Nonempty := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, h0⟩
    have hS_univ : S = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left hS_ne.ne_empty
    intro t ht
    have : (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ∈ S := hS_univ ▸ Set.mem_univ _
    exact this
  -- Lift any Lipschitz path `γ : ℝ → E4` on `[0, 1]` starting at `f x₀`
  have hlift_exists : ∀ (x₀ : E4) (γ : ℝ → E4) (L : ℝ), 0 ≤ L →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ s - γ t‖ ≤ L * |s - t|) →
      γ 0 = f x₀ →
      ∃ α : ℝ → E4, ContinuousOn α (Set.Icc 0 1) ∧ α 0 = x₀ ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, f (α t) = γ t) ∧
        ‖α 1 - α 0‖ ≤ (20 / 19 : ℝ) * L := by
    intro x₀ γ L hL hγ_lip hγ0
    obtain ⟨N, hN_pos, hN_le⟩ : ∃ N : ℕ, 0 < N ∧ L / (N : ℝ) ≤ 1 / 5 := by
      refine ⟨Nat.ceil (5 * L) + 1, by omega, ?_⟩
      have h1 : 5 * L ≤ (Nat.ceil (5 * L) + 1 : ℝ) := by linarith [Nat.le_ceil (5 * L)]
      have hpos : (0 : ℝ) < (Nat.ceil (5 * L) + 1 : ℕ) := by positivity
      rw [div_le_iff₀ hpos]; push_cast; linarith
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    -- Discrete chain `p k` at `t = k / N`
    let p : ℕ → E4 := fun k => Nat.rec x₀ (fun j prev => locInv prev (γ (((j + 1 : ℕ) : ℝ) / (N : ℝ)))) k
    have hp_spec : ∀ k ≤ N, f (p k) = γ ((k : ℝ) / (N : ℝ)) := by
      intro k hk
      induction k with
      | zero => simp [p, hγ0]
      | succ j ih =>
        have hj : j ≤ N := by omega
        have hprev := ih hj
        have hdiff : ‖γ (((j + 1 : ℕ) : ℝ) / (N : ℝ)) - f (p j)‖ ≤ 1 / 5 := by
          rw [hprev]
          have h1 : ((j + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩
          have h2 : (j : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)⟩
          have hlip' := hγ_lip _ h1 _ h2
          have hsub : |((j + 1 : ℕ) : ℝ) / (N : ℝ) - (j : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := by
            push_cast; rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
          rw [hsub] at hlip'
          linarith [mul_le_mul_of_nonneg_left (le_refl (1 / (N : ℝ))) hL,
            show L * (1 / (N : ℝ)) = L / (N : ℝ) by ring]
        exact (hlocInv_spec (p j) _ (by linarith)).2.1
    have hp_step : ∀ k < N, ‖p (k + 1) - p k‖ ≤ (20 / 19 : ℝ) * (L / (N : ℝ)) := by
      intro k hk
      have hprev := hp_spec k (le_of_lt hk)
      have h1 : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (Nat.succ_le_of_lt hk)) (by positivity)⟩
      have h2 : (k : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (le_of_lt hk)) (by positivity)⟩
      have hdiff : ‖γ (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - f (p k)‖ ≤ L / (N : ℝ) := by
        rw [hprev]
        have hlip' := hγ_lip _ h1 _ h2
        have hsub : |((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := by
          push_cast; rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
        rw [hsub] at hlip'; linarith [show L * (1 / (N : ℝ)) = L / (N : ℝ) by ring]
      have hstep' := (hlocInv_spec (p k) (γ (((k + 1 : ℕ) : ℝ) / (N : ℝ))) (by linarith)).2.2
      exact le_trans hstep' (mul_le_mul_of_nonneg_left hdiff (by norm_num))
    -- Interpolate continuously on `[0, 1]` using `locInv (p k) (γ t)` for `k = min (⌊N * t⌋₊) (N - 1)`
    let kIdx : ℝ → ℕ := fun t => min (Nat.floor ((N : ℝ) * t)) (N - 1)
    let α : ℝ → E4 := fun t => locInv (p (kIdx t)) (γ t)
    have hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t - f (p (kIdx t))‖ ≤ 1 / 5 := by
      intro t ht
      have hk_le : kIdx t ≤ N := le_trans (min_le_right _ _) (Nat.sub_le N 1)
      rw [hp_spec (kIdx t) hk_le]
      have htk : ((kIdx t : ℝ) / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk_le) (by positivity)⟩
      have habs : |t - (kIdx t : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        have hNt_nn : 0 ≤ (N : ℝ) * t := mul_nonneg (by positivity) ht.1
        have hfl_le : (Nat.floor ((N : ℝ) * t) : ℝ) ≤ (N : ℝ) * t := Nat.floor_le hNt_nn
        have hfl_lt : (N : ℝ) * t < (Nat.floor ((N : ℝ) * t) : ℝ) + 1 := Nat.lt_floor_add_one _
        have hNt_le : (N : ℝ) * t ≤ (N : ℝ) := by nlinarith [ht.2]
        have hlo : (kIdx t : ℝ) ≤ (N : ℝ) * t := by
          dsimp [kIdx]
          rcases le_total (Nat.floor ((N : ℝ) * t)) (N - 1) with h | h
          · rw [min_eq_left h]; exact hfl_le
          · rw [min_eq_right h]
            have h1 : (N - 1 : ℕ) ≤ Nat.floor ((N : ℝ) * t) := h
            have h2 : ((N - 1 : ℕ) : ℝ) ≤ (Nat.floor ((N : ℝ) * t) : ℝ) := by exact_mod_cast h1
            linarith
        have hhi : (N : ℝ) * t ≤ (kIdx t : ℝ) + 1 := by
          dsimp [kIdx]
          rcases le_total (Nat.floor ((N : ℝ) * t)) (N - 1) with h | h
          · rw [min_eq_left h]; linarith
          · rw [min_eq_right h]
            have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              have h1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
              exact_mod_cast h1
            linarith
        rw [abs_le]
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        constructor
        · have h1 : ((kIdx t : ℝ) - 1) / (N : ℝ) ≤ t := by
            rw [div_le_iff₀ hNpos]; linarith
          have h2 : -(1 / (N : ℝ)) + (kIdx t : ℝ) / (N : ℝ) = ((kIdx t : ℝ) - 1) / (N : ℝ) := by ring
          linarith
        · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]; linarith
      calc ‖γ t - γ ((kIdx t : ℝ) / (N : ℝ))‖ ≤ L * |t - (kIdx t : ℝ) / (N : ℝ)| := hγ_lip t ht _ htk
        _ ≤ L * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left habs hL
        _ = L / (N : ℝ) := by ring
        _ ≤ 1 / 5 := hN_le
    have hα_f : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (α t) = γ t := fun t ht =>
      (hlocInv_spec (p (kIdx t)) (γ t) (by linarith [hclose t ht])).2.1
    have hα0 : α 0 = x₀ := by
      have hk0 : kIdx 0 = 0 := by simp [kIdx]
      dsimp [α]; rw [hk0, hγ0]
      have hspec := hlocInv_spec (p 0) (f x₀) (by simp [p]; norm_num)
      have hlo := (hloc_bilip x₀ (locInv (p 0) (f x₀)) hspec.1 x₀ (Metric.mem_closedBall_self zero_le_one)).1
      rw [hspec.2.1, sub_self, norm_zero] at hlo
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (locInv (p 0) (f x₀) - x₀)]))
    have hα1 : α 1 = p N := by
      have hk1 : kIdx 1 = N - 1 := by
        dsimp [kIdx]; simp [Nat.floor_natCast]
      dsimp [α]; rw [hk1]
      have h1eq : (1 : ℝ) = (((N - 1) + 1 : ℕ) : ℝ) / (N : ℝ) := by
        rw [Nat.sub_add_cancel hN_pos, div_self hN0]
      have hpN_eq : p N = locInv (p (N - 1)) (γ (((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ))) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN_pos]
      rw [hpN_eq, ← h1eq]
    -- Local compatibility: for `|s - t| ≤ 1/(2N)` in `[0,1]`, `α s ∈ closedBall (α t) 1`!
    have hα_cont : ContinuousOn α (Set.Icc 0 1) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      refine ⟨min (1 / (2 * (N : ℝ))) (min (1 / (2 * (L + 1))) ((19 / 20 : ℝ) * ε / (L + 1))),
        lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun s hs hst => ?_⟩
      have hst_N : |s - t| < 1 / (2 * (N : ℝ)) := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hst (min_le_left _ _)
      have hst_L : |s - t| < 1 / (2 * (L + 1)) := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hst (le_trans (min_le_right _ _) (min_le_left _ _))
      have hst_eps : |s - t| < (19 / 20 : ℝ) * ε / (L + 1) := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hst (le_trans (min_le_right _ _) (min_le_right _ _))
      -- `|kIdx s - kIdx t| ≤ 1`!
      have hk_diff : kIdx s = kIdx t ∨ kIdx s = kIdx t + 1 ∨ kIdx t = kIdx s + 1 := by
        have hNs_Nt : |(N : ℝ) * s - (N : ℝ) * t| < 1 / 2 := by
          rw [← mul_sub, abs_mul, abs_of_pos hNpos]
          have := mul_lt_mul_of_pos_left hst_N hNpos
          have hcancel : (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2 := by field_simp
          linarith
        have hfl_diff : (Nat.floor ((N : ℝ) * s) : ℤ) - (Nat.floor ((N : ℝ) * t) : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by
          have hs1 := Nat.floor_le (mul_nonneg (le_of_lt hNpos) hs.1)
          have hs2 := Nat.lt_floor_add_one ((N : ℝ) * s)
          have ht1 := Nat.floor_le (mul_nonneg (le_of_lt hNpos) ht.1)
          have ht2 := Nat.lt_floor_add_one ((N : ℝ) * t)
          rw [abs_lt] at hNs_Nt
          have hlo : -2 < ((Nat.floor ((N : ℝ) * s) : ℤ) - (Nat.floor ((N : ℝ) * t) : ℤ) : ℝ) := by
            push_cast; linarith
          have hhi : ((Nat.floor ((N : ℝ) * s) : ℤ) - (Nat.floor ((N : ℝ) * t) : ℤ) : ℝ) < 2 := by
            push_cast; linarith
          have hloz : -1 ≤ (Nat.floor ((N : ℝ) * s) : ℤ) - (Nat.floor ((N : ℝ) * t) : ℤ) := by
            have : (-2 : ℤ) < (Nat.floor ((N : ℝ) * s) : ℤ) - (Nat.floor ((N : ℝ) * t) : ℤ) := by exact_mod_cast hlo
            omega
          have hhiz : (Nat.floor ((N : ℝ) * s) : ℤ) - (Nat.floor ((N : ℝ) * t) : ℤ) ≤ 1 := by
            have : (Nat.floor ((N : ℝ) * s) : ℤ) - (Nat.floor ((N : ℝ) * t) : ℤ) < (2 : ℤ) := by exact_mod_cast hhi
            omega
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfl_diff
        dsimp [kIdx]; omega
      -- Therefore `‖p (kIdx s) - p (kIdx t)‖ ≤ (20/19)*(1/5) = 4/19`!
      have hp_dist : ‖p (kIdx s) - p (kIdx t)‖ ≤ 4 / 19 := by
        rcases hk_diff with heq | hsucc | hpred
        · rw [heq, sub_self, norm_zero]; norm_num
        · rw [hsucc]
          have hlt : kIdx t < N := by
            have : kIdx t + 1 ≤ N - 1 := hsucc ▸ min_le_right _ _
            omega
          linarith [hp_step (kIdx t) hlt]
        · rw [hpred, norm_sub_rev]
          have hlt : kIdx s < N := by
            have : kIdx s + 1 ≤ N - 1 := hpred ▸ min_le_right _ _
            omega
          linarith [hp_step (kIdx s) hlt]
      -- Hence `‖α s - α t‖ ≤ ‖α s - p(kIdx s)‖ + ‖p(kIdx s) - p(kIdx t)‖ + ‖p(kIdx t) - α t‖ ≤ 4/19 + 4/19 + 4/19 = 12/19 ≤ 1`!
      have hs_close : ‖α s - p (kIdx s)‖ ≤ 4 / 19 := by
        have := (hlocInv_spec (p (kIdx s)) (γ s) (by linarith [hclose s hs])).2.2
        linarith [hclose s hs]
      have ht_close : ‖α t - p (kIdx t)‖ ≤ 4 / 19 := by
        have := (hlocInv_spec (p (kIdx t)) (γ t) (by linarith [hclose t ht])).2.2
        linarith [hclose t ht]
      have hα_ball : α s ∈ Metric.closedBall (α t) 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have htri : α s - α t = (α s - p (kIdx s)) + (p (kIdx s) - p (kIdx t)) - (α t - p (kIdx t)) := by abel
        calc ‖α s - α t‖ ≤ ‖(α s - p (kIdx s)) + (p (kIdx s) - p (kIdx t))‖ + ‖α t - p (kIdx t)‖ := by
              rw [htri]; exact norm_sub_le _ _
          _ ≤ ‖α s - p (kIdx s)‖ + ‖p (kIdx s) - p (kIdx t)‖ + ‖α t - p (kIdx t)‖ := by
              linarith [norm_add_le (α s - p (kIdx s)) (p (kIdx s) - p (kIdx t))]
          _ ≤ 1 := by linarith
      have hlo := (hloc_bilip (α t) (α s) hα_ball (α t) (Metric.mem_closedBall_self zero_le_one)).1
      rw [hα_f s hs, hα_f t ht] at hlo
      have hγst : ‖γ s - γ t‖ ≤ L * |s - t| := hγ_lip s hs t ht
      rw [dist_eq_norm]
      have hL1 : 0 < L + 1 := by linarith
      have hmul : (L + 1) * |s - t| < (19 / 20 : ℝ) * ε := by
        have := mul_lt_mul_of_pos_left hst_eps hL1
        rwa [mul_div_cancel₀ _ (ne_of_gt hL1)] at this
      have : L * |s - t| ≤ (L + 1) * |s - t| := by nlinarith [abs_nonneg (s - t)]
      linarith
    have hdisp : ‖α 1 - α 0‖ ≤ (20 / 19 : ℝ) * L := by
      rw [hα1, hα0]
      have hteles : p N - x₀ = ∑ k ∈ Finset.range N, (p (k + 1) - p k) := by
        simpa [p] using (Finset.sum_range_sub p N).symm
      calc ‖p N - x₀‖ = ‖∑ k ∈ Finset.range N, (p (k + 1) - p k)‖ := by rw [hteles]
        _ ≤ ∑ k ∈ Finset.range N, ‖p (k + 1) - p k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, ((20 / 19 : ℝ) * (L / (N : ℝ))) :=
            Finset.sum_le_sum fun k hk => hp_step k (Finset.mem_range.mp hk)
        _ = (20 / 19 : ℝ) * L := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    exact ⟨α, hα_cont, hα0, hα_f, hdisp⟩
  -- Surjectivity: lift straight segment `f 0 + t • (y - f 0)`!
  have hsurj : Function.Surjective f := by
    intro y
    let γ : ℝ → E4 := fun t => f 0 + t • (y - f 0)
    rcases hlift_exists 0 γ ‖y - f 0‖ (norm_nonneg _)
      (fun s _ t _ => by
        rw [show γ s - γ t = (s - t) • (y - f 0) by dsimp [γ]; rw [sub_smul]; abel,
          norm_smul, Real.norm_eq_abs, mul_comm])
      (by simp [γ]) with ⟨α, _, _, hαf, _⟩
    exact ⟨α 1, by simpa [γ] using hαf 1 (Set.right_mem_Icc.mpr zero_le_one)⟩
  -- Injectivity via homotopy lifting!
  have hinj : Function.Injective f := by
    intro x₁ x₂ hfx
    let y₀ := f x₁
    let α₀ : ℝ → E4 := fun t => x₁ + t • (x₂ - x₁)
    let γ₀ : ℝ → E4 := fun t => f (α₀ t)
    let H : ℝ → ℝ → E4 := fun s t => y₀ + (1 - s) • (γ₀ t - y₀)
    have hγ₀_lip : ∀ t₁ t₂ : ℝ, ‖γ₀ t₁ - γ₀ t₂‖ ≤ (11 / 10 : ℝ) * ‖x₂ - x₁‖ * |t₁ - t₂| := by
      intro t₁ t₂
      have h1 := lipschitzWith_iff_norm_sub_le.mp hlip (α₀ t₁) (α₀ t₂)
      have h2 : α₀ t₁ - α₀ t₂ = (t₁ - t₂) • (x₂ - x₁) := by dsimp [α₀]; rw [sub_smul]; abel
      rw [h2, norm_smul, Real.norm_eq_abs] at h1
      have hcast : ((11 / 10 : NNReal) : ℝ) = 11 / 10 := by norm_num
      rw [hcast] at h1; linarith [mul_assoc (11 / 10 : ℝ) |t₁ - t₂| ‖x₂ - x₁‖, mul_comm |t₁ - t₂| ‖x₂ - x₁‖]
    have hγ₀_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₀ t - y₀‖ ≤ (11 / 10 : ℝ) * ‖x₂ - x₁‖ := by
      intro t ht
      have h := hγ₀_lip t 0
      have hγ00 : γ₀ 0 = y₀ := by simp [γ₀, α₀, y₀]
      rw [hγ00, sub_zero, abs_of_nonneg ht.1] at h
      have : (11 / 10 : ℝ) * ‖x₂ - x₁‖ * t ≤ (11 / 10 : ℝ) * ‖x₂ - x₁‖ * 1 :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      linarith
    let L : ℝ := (11 / 10 : ℝ) * ‖x₂ - x₁‖ + 1
    have hL_pos : 0 < L := by positivity
    have hH_sub_t : ∀ s t₁ t₂ : ℝ, H s t₁ - H s t₂ = (1 - s) • (γ₀ t₁ - γ₀ t₂) := by
      intro s t₁ t₂; dsimp [H]; rw [add_sub_add_left_eq_sub, ← smul_sub]; congr 1; abel
    have hH_sub_s : ∀ s₁ s₂ t : ℝ, H s₁ t - H s₂ t = (s₂ - s₁) • (γ₀ t - y₀) := by
      intro s₁ s₂ t; dsimp [H]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
    -- For each `s ∈ [0, 1]`, lift `t ↦ H s t` starting at `x₁`
    have hex_lift : ∀ s : Set.Icc (0 : ℝ) 1,
        ∃ β : ℝ → E4, ContinuousOn β (Set.Icc 0 1) ∧ β 0 = x₁ ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, f (β t) = H s.1 t) := by
      intro s
      rcases hlift_exists x₁ (H s.1) L (le_of_lt hL_pos)
        (fun t₁ _ t₂ _ => by
          rw [hH_sub_t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
          have h1 := hγ₀_lip t₁ t₂
          have h1s : 1 - s.1 ≤ 1 := by linarith [s.2.1]
          calc (1 - s.1) * ‖γ₀ t₁ - γ₀ t₂‖ ≤ 1 * ((11 / 10 : ℝ) * ‖x₂ - x₁‖ * |t₁ - t₂|) :=
                mul_le_mul h1s h1 (norm_nonneg _) zero_le_one
            _ ≤ L * |t₁ - t₂| := by dsimp [L]; nlinarith [abs_nonneg (t₁ - t₂)])
        (by simp [H, γ₀, α₀, y₀]) with ⟨β, hc, h0, hfβ, _⟩
      exact ⟨β, hc, h0, hfβ⟩
    choose liftS hliftS_cont hliftS_0 hliftS_f using hex_lift
    -- Endpoint `s ↦ liftS s 1` is locally constant on `[0, 1]`!
    let E : Set.Icc (0 : ℝ) 1 → E4 := fun s => liftS s 1
    have hE_locConst : ∀ s₀ : Set.Icc (0 : ℝ) 1, ∀ᶠ s in nhds s₀, E s = E s₀ := by
      intro s₀
      have hball : {s : Set.Icc (0 : ℝ) 1 | |s.1 - s₀.1| < 1 / (10 * L)} ∈ nhds s₀ := by
        have hopen : IsOpen {s : Set.Icc (0 : ℝ) 1 | |s.1 - s₀.1| < 1 / (10 * L)} :=
          isOpen_lt ((continuous_subtypeVal.sub continuous_const).abs) continuous_const
        exact hopen.mem_nhds (by simp; positivity)
      filter_upwards [hball] with s hs
      have hHclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H s.1 t - H s₀.1 t‖ ≤ 1 / 10 := by
        intro t ht
        rw [hH_sub_s, norm_smul, Real.norm_eq_abs, abs_sub_comm]
        have hlt : |s.1 - s₀.1| * L ≤ 1 / 10 := by
          have h1 := mul_le_mul_of_nonneg_right (le_of_lt hs) (le_of_lt hL_pos)
          have h2 : 1 / (10 * L) * L = 1 / 10 := by field_simp
          linarith
        have hboundL : ‖γ₀ t - y₀‖ ≤ L := by dsimp [L]; linarith [hγ₀_bound t ht]
        calc |s.1 - s₀.1| * ‖γ₀ t - y₀‖ ≤ |s.1 - s₀.1| * L :=
              mul_le_mul_of_nonneg_left hboundL (abs_nonneg _)
          _ ≤ 1 / 10 := hlt
      let β : ℝ → E4 := fun t => locInv (liftS s₀ t) (H s.1 t)
      have hβ_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          β t ∈ Metric.closedBall (liftS s₀ t) 1 ∧ f (β t) = H s.1 t ∧ ‖β t - liftS s₀ t‖ ≤ 2 / 19 := by
        intro t ht
        have hd : ‖H s.1 t - f (liftS s₀ t)‖ ≤ 1 / 10 := by
          rw [hliftS_f s₀ t ht]; exact hHclose t ht
        have hsp := hlocInv_spec (liftS s₀ t) (H s.1 t) (by linarith)
        exact ⟨hsp.1, hsp.2.1, by linarith [hsp.2.2]⟩
      have hβ_cont : ContinuousOn β (Set.Icc 0 1) := by
        rw [Metric.continuousOn_iff]
        intro t ht ε hε
        have hcont0 := Metric.continuousOn_iff.mp (hliftS_cont s₀) t ht (1 / 4) (by norm_num)
        rcases hcont0 with ⟨δ₁, hδ₁, hδ₁_spec⟩
        refine ⟨min δ₁ ((19 / 20 : ℝ) * ε / L), lt_min hδ₁ (by positivity), fun t' ht' htt' => ?_⟩
        have hd0 : ‖liftS s₀ t' - liftS s₀ t‖ < 1 / 4 := by
          simpa [dist_eq_norm] using hδ₁_spec t' ht' (lt_of_lt_of_le htt' (min_le_left _ _))
        have hβ_in : β t' ∈ Metric.closedBall (liftS s₀ t) 1 := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have htri : β t' - liftS s₀ t = (β t' - liftS s₀ t') + (liftS s₀ t' - liftS s₀ t) := by abel
          calc ‖β t' - liftS s₀ t‖ ≤ ‖β t' - liftS s₀ t'‖ + ‖liftS s₀ t' - liftS s₀ t‖ := by
                rw [htri]; exact norm_add_le _ _
            _ ≤ 2 / 19 + 1 / 4 := by linarith [(hβ_spec t' ht').2.2]
            _ ≤ 1 := by norm_num
        have hlo := (hloc_bilip (liftS s₀ t) (β t') hβ_in (β t) (hβ_spec t ht).1).1
        rw [(hβ_spec t' ht').2.1, (hβ_spec t ht).2.1] at hlo
        have hHt : ‖H s.1 t' - H s.1 t‖ ≤ L * |t' - t| := by
          rw [hH_sub_t, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
          calc (1 - s.1) * ‖γ₀ t' - γ₀ t‖ ≤ 1 * ((11 / 10 : ℝ) * ‖x₂ - x₁‖ * |t' - t|) :=
                mul_le_mul (by linarith [s.2.1]) (hγ₀_lip t' t) (norm_nonneg _) zero_le_one
            _ ≤ L * |t' - t| := by dsimp [L]; nlinarith [abs_nonneg (t' - t)]
        have hlt_eps : |t' - t| < (19 / 20 : ℝ) * ε / L := by
          simpa [Real.dist_eq] using lt_of_lt_of_le htt' (min_le_right _ _)
        have hmul : L * |t' - t| < (19 / 20 : ℝ) * ε := by
          have := mul_lt_mul_of_pos_left hlt_eps hL_pos
          rwa [mul_div_cancel₀ _ (ne_of_gt hL_pos)] at this
        rw [dist_eq_norm]; linarith
      have hβ0 : β 0 = x₁ := by
        have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
        have hsp := hβ_spec 0 h0_mem
        rw [hliftS_0 s₀] at hsp
        have hlo := (hloc_bilip x₁ (β 0) hsp.1 x₁ (Metric.mem_closedBall_self zero_le_one)).1
        rw [hsp.2.1] at hlo
        have hH0 : H s.1 0 = f x₁ := by simp [H, γ₀, α₀, y₀]
        rw [hH0, sub_self, norm_zero] at hlo
        exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (β 0 - x₁)]))
      have hβ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, β t = liftS s t :=
        hlift_unique β (liftS s) hβ_cont (hliftS_cont s) (hβ0.trans (hliftS_0 s).symm)
          (fun t ht => by rw [(hβ_spec t ht).2.1, hliftS_f s t ht])
      have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
      have hsp1 := hβ_spec 1 h1_mem
      rw [hβ_eq 1 h1_mem] at hsp1
      have hlo := (hloc_bilip (liftS s₀ 1) (liftS s 1) hsp1.1 (liftS s₀ 1)
        (Metric.mem_closedBall_self zero_le_one)).1
      have hH1_s : H s.1 1 = y₀ := by
        have hγ1 : γ₀ 1 = y₀ := by simp [γ₀, α₀, y₀, hfx]
        simp [H, hγ1]
      have hH1_s0 : H s₀.1 1 = y₀ := by
        have hγ1 : γ₀ 1 = y₀ := by simp [γ₀, α₀, y₀, hfx]
        simp [H, hγ1]
      rw [hsp1.2.1, hliftS_f s₀ 1 h1_mem, hH1_s, hH1_s0, sub_self, norm_zero] at hlo
      exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (liftS s 1 - liftS s₀ 1)]))
    -- Connectedness of `[0, 1]` implies `E 0 = E 1`!
    let sZero : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let sOne : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    have hE_eq : E sZero = E sOne := by
      let S : Set (Set.Icc (0 : ℝ) 1) := {s | E s = E sZero}
      have hS_open : IsOpen S := by
        rw [isOpen_iff_mem_nhds]
        intro s hs
        filter_upwards [hE_locConst s] with s' hs'
        exact hs'.trans hs
      have hS_closed : IsClosed S := by
        rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro s hs
        filter_upwards [hE_locConst s] with s' hs'
        intro heq; exact hs (hs'.symm.trans heq)
      have hS_ne : S.Nonempty := ⟨sZero, rfl⟩
      have hS_univ : S = Set.univ :=
        (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left hS_ne.ne_empty
      have : sOne ∈ S := hS_univ ▸ Set.mem_univ _
      exact this.symm
    have hE0 : E sZero = x₂ := by
      have hα0_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, α₀ t = liftS sZero t :=
        hlift_unique α₀ (liftS sZero)
          ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
          (hliftS_cont sZero)
          (by simp [α₀, hliftS_0])
          (fun t ht => by rw [hliftS_f sZero t ht]; simp [H, sZero, γ₀])
      have h1 := hα0_eq 1 (Set.right_mem_Icc.mpr zero_le_one)
      simpa [E, α₀] using h1.symm
    have hE1 : E sOne = x₁ := by
      have hconst_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, x₁ = liftS sOne t :=
        hlift_unique (fun _ => x₁) (liftS sOne) continuousOn_const (hliftS_cont sOne)
          (hliftS_0 sOne).symm
          (fun t ht => by rw [hliftS_f sOne t ht]; simp [H, sOne, y₀])
      exact (hconst_eq 1 (Set.right_mem_Icc.mpr zero_le_one)).symm
    exact hE1.symm.trans (hE_eq.symm.trans hE0)
  -- Global lower Lipschitz `(9/10) ‖x - y‖ ≤ ‖f x - f y‖` by lifting straight segment `f x → f y`!
  have hinv_lip : ∀ x y : E4, (9 / 10 : ℝ) * ‖x - y‖ ≤ ‖f x - f y‖ := by
    intro x y
    let γ : ℝ → E4 := fun t => f y + t • (f x - f y)
    rcases hlift_exists y γ ‖f x - f y‖ (norm_nonneg _)
      (fun s _ t _ => by
        rw [show γ s - γ t = (s - t) • (f x - f y) by dsimp [γ]; rw [sub_smul]; abel,
          norm_smul, Real.norm_eq_abs, mul_comm])
      (by simp [γ]) with ⟨α, _, hα0, hαf, hdisp⟩
    have hα1 : α 1 = x := hinj (by simpa [γ] using hαf 1 (Set.right_mem_Icc.mpr zero_le_one))
    rw [hα1, hα0] at hdisp
    linarith [norm_nonneg (x - y)]
  exact ⟨hlip, hinv_lip, hsurj⟩

/-- Any two orientation-preserving rigid motions `(Q₁, a₁), (Q₂, a₂)` (`Q_i ∈ SO(4)`) that
agree on 4 affinely independent points `p₀, p₁, p₂, p₃` (certified via an invertible `4 × 4`
matrix `B` whose first 3 columns are `p_k - p₀` and whose 4th column is orthogonal to them)
must be identical. -/
private theorem rigid_eq_of_four_points
    {Q₁ Q₂ : Matrix (Fin 4) (Fin 4) ℝ} {a₁ a₂ : E4}
    (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁_det : Q₁.det = 1)
    (hQ₂ : Q₂ᵀ * Q₂ = 1) (hQ₂_det : Q₂.det = 1)
    (p₀ p₁ p₂ p₃ w : E4)
    (hBdet : (Matrix.of fun r (c : Fin 4) =>
      match c with
      | 0 => (p₁ - p₀) r
      | 1 => (p₂ - p₀) r
      | 2 => (p₃ - p₀) r
      | 3 => w r).det ≠ 0)
    (hw1 : ⟪w, p₁ - p₀⟫_ℝ = 0) (hw2 : ⟪w, p₂ - p₀⟫_ℝ = 0) (hw3 : ⟪w, p₃ - p₀⟫_ℝ = 0)
    (heq0 : Q₁.toEuclideanLin p₀ + a₁ = Q₂.toEuclideanLin p₀ + a₂)
    (heq1 : Q₁.toEuclideanLin p₁ + a₁ = Q₂.toEuclideanLin p₁ + a₂)
    (heq2 : Q₁.toEuclideanLin p₂ + a₁ = Q₂.toEuclideanLin p₂ + a₂)
    (heq3 : Q₁.toEuclideanLin p₃ + a₁ = Q₂.toEuclideanLin p₃ + a₂) :
    Q₁ = Q₂ ∧ a₁ = a₂ := by
  let R : Matrix (Fin 4) (Fin 4) ℝ := Q₁ᵀ * Q₂
  have hRtR : Rᵀ * R = 1 := by
    dsimp [R]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hQ₁' : Q₁ * Q₁ᵀ = 1 := by
      have hunit : IsUnit Q₁.det := by rw [hQ₁_det]; exact isUnit_one
      have hinv : Q₁⁻¹ = Q₁ᵀ := Matrix.inv_eq_left_inv hQ₁
      rw [← hinv]; exact Matrix.mul_nonsing_inv Q₁ hunit
    calc Q₂ᵀ * Q₁ * (Q₁ᵀ * Q₂) = Q₂ᵀ * (Q₁ * Q₁ᵀ) * Q₂ := by simp only [Matrix.mul_assoc]
      _ = Q₂ᵀ * 1 * Q₂ := by rw [hQ₁']
      _ = 1 := by rw [Matrix.mul_one, hQ₂]
  have hRdet : R.det = 1 := by
    dsimp [R]; rw [Matrix.det_mul, Matrix.det_transpose, hQ₁_det, hQ₂_det, mul_one]
  have hR_inner : ∀ x y : E4, ⟪R.toEuclideanLin x, R.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change dotProduct (R *ᵥ y.ofLp) (R *ᵥ x.ofLp) = dotProduct y.ofLp x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
      Matrix.one_mulVec]
  have hR_fix : ∀ x : E4, Q₁.toEuclideanLin x = Q₂.toEuclideanLin x → R.toEuclideanLin x = x := by
    intro x hx
    ext r
    change (R *ᵥ x.ofLp) r = x r
    dsimp [R]
    rw [← Matrix.mulVec_mulVec]
    have hmul : Q₂ *ᵥ x.ofLp = Q₁ *ᵥ x.ofLp := congrArg WithLp.ofLp hx.symm
    rw [hmul, Matrix.mulVec_mulVec, hQ₁, Matrix.one_mulVec]
  have hfix1 : R.toEuclideanLin (p₁ - p₀) = p₁ - p₀ := hR_fix _ (by
    rw [map_sub, map_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by
      have := congrArg (fun z => z - a₁) heq1
      have h0 := congrArg (fun z => z - a₁) heq0
      simp only [add_sub_cancel_right] at this h0
      rw [this, h0]; abel))
  have hfix2 : R.toEuclideanLin (p₂ - p₀) = p₂ - p₀ := hR_fix _ (by
    rw [map_sub, map_sub]
    have h1 := congrArg (fun z => z - a₁) heq2
    have h0 := congrArg (fun z => z - a₁) heq0
    simp only [add_sub_cancel_right] at h1 h0
    rw [h1, h0]; abel)
  have hfix3 : R.toEuclideanLin (p₃ - p₀) = p₃ - p₀ := hR_fix _ (by
    rw [map_sub, map_sub]
    have h1 := congrArg (fun z => z - a₁) heq3
    have h0 := congrArg (fun z => z - a₁) heq0
    simp only [add_sub_cancel_right] at h1 h0
    rw [h1, h0]; abel)
  -- Express `R w` in the basis `B`
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r (c : Fin 4) =>
    match c with | 0 => (p₁ - p₀) r | 1 => (p₂ - p₀) r | 2 => (p₃ - p₀) r | 3 => w r
  have hBunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  let coeff : E4 := B⁻¹.toEuclideanLin (R.toEuclideanLin w)
  have hRw_eq : R.toEuclideanLin w =
      coeff 0 • (p₁ - p₀) + coeff 1 • (p₂ - p₀) + coeff 2 • (p₃ - p₀) + coeff 3 • w := by
    have hmul : B.toEuclideanLin coeff = R.toEuclideanLin w := by
      ext r
      change (B *ᵥ (B⁻¹ *ᵥ (R.toEuclideanLin w).ofLp)) r = (R.toEuclideanLin w) r
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hBunit, Matrix.one_mulVec]
    rw [← hmul]
    ext r
    rw [toEuclideanLin_apply_coord]
    simp [B, Fin.sum_univ_four, mul_comm]
  -- Orthogonality of `R w` to `p_k - p₀` kills `coeff 0, coeff 1, coeff 2`!
  have horth_Rw : ∀ k : Fin 3,
      ⟪R.toEuclideanLin w, match k with | 0 => p₁ - p₀ | 1 => p₂ - p₀ | 2 => p₃ - p₀⟫_ℝ = 0 := by
    intro k
    fin_cases k
    · rw [← hfix1, hR_inner, hw1]
    · rw [← hfix2, hR_inner, hw2]
    · rw [← hfix3, hR_inner, hw3]
  have hcoeff_012 : coeff 0 = 0 ∧ coeff 1 = 0 ∧ coeff 2 = 0 := by
    -- Wait: `u = coeff 0 • (p₁-p₀) + coeff 1 • (p₂-p₀) + coeff 2 • (p₃-p₀) = R w - coeff 3 • w`
    -- is orthogonal to `p₁-p₀, p₂-p₀, p₃-p₀`, hence `⟪u, u⟫ = 0`, so `u = 0`!
    let u : E4 := coeff 0 • (p₁ - p₀) + coeff 1 • (p₂ - p₀) + coeff 2 • (p₃ - p₀)
    have hu_eq : u = R.toEuclideanLin w - coeff 3 • w := by dsimp [u]; rw [hRw_eq]; abel
    have hu1 : ⟪u, p₁ - p₀⟫_ℝ = 0 := by
      rw [hu_eq, inner_sub_left, inner_smul_left, horth_Rw 0, hw1]; simp
    have hu2 : ⟪u, p₂ - p₀⟫_ℝ = 0 := by
      rw [hu_eq, inner_sub_left, inner_smul_left, horth_Rw 1, hw2]; simp
    have hu3 : ⟪u, p₃ - p₀⟫_ℝ = 0 := by
      rw [hu_eq, inner_sub_left, inner_smul_left, horth_Rw 2, hw3]; simp
    have hu_sq : ‖u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hu1, hu2, hu3]
      simp
    have hu0 : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u])
    -- Now `B *ᵥ (coeff 0, coeff 1, coeff 2, 0) = u = 0`, so by invertibility of `B`, `coeff 0,1,2 = 0`!
    let v0 : E4 := WithLp.toLp 2 ![coeff 0, coeff 1, coeff 2, 0]
    have hBv0 : B.toEuclideanLin v0 = 0 := by
      rw [← hu0]
      ext r
      rw [toEuclideanLin_apply_coord]
      simp [B, v0, u, Fin.sum_univ_four, mul_comm]
    have hv0_eq : v0 = 0 := by
      ext r
      have h1 : (B⁻¹ *ᵥ (B *ᵥ v0.ofLp)) r = 0 := by
        have h0 : B *ᵥ v0.ofLp = 0 := congrArg WithLp.ofLp hBv0
        rw [h0, Matrix.mulVec_zero]; rfl
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hBunit, Matrix.one_mulVec] at h1
      exact h1
    exact ⟨congrFun (congrArg WithLp.ofLp hv0_eq) 0,
      congrFun (congrArg WithLp.ofLp hv0_eq) 1,
      congrFun (congrArg WithLp.ofLp hv0_eq) 2⟩
  have hRw_scale : R.toEuclideanLin w = coeff 3 • w := by
    rw [hRw_eq, hcoeff_012.1, hcoeff_012.2.1, hcoeff_012.2.2]
    simp
  -- Compute `R * B = B * diag(1, 1, 1, coeff 3)` and take `det`!
  have hRB : R * B = B * Matrix.diagonal ![1, 1, 1, coeff 3] := by
    ext r c
    have hcol : (R * B) r c = (R.toEuclideanLin (WithLp.toLp 2 fun k => B k c)) r := by
      rw [Matrix.mul_apply, toEuclideanLin_apply_coord]
    rw [hcol, Matrix.mul_diagonal]
    fin_cases c
    · change (R.toEuclideanLin (p₁ - p₀)) r = B r 0 * 1
      rw [hfix1]; simp [B]
    · change (R.toEuclideanLin (p₂ - p₀)) r = B r 1 * 1
      rw [hfix2]; simp [B]
    · change (R.toEuclideanLin (p₃ - p₀)) r = B r 2 * 1
      rw [hfix3]; simp [B]
    · change (R.toEuclideanLin w) r = B r 3 * coeff 3
      rw [hRw_scale]; simp [B, mul_comm]
  have hc3 : coeff 3 = 1 := by
    have hdet_eq : (R * B).det = (B * Matrix.diagonal ![1, 1, 1, coeff 3]).det := congrArg Matrix.det hRB
    rw [Matrix.det_mul R B, Matrix.det_mul B _, hRdet, one_mul, Matrix.det_diagonal] at hdet_eq
    simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdet_eq
    have hmul : B.det * coeff 3 = B.det * 1 := by linarith
    exact mul_left_cancel₀ hBdet hmul
  have hR_eq_1 : R = 1 := by
    rw [hc3] at hRB
    have hdiag1 : Matrix.diagonal (![(1 : ℝ), 1, 1, 1]) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag1, Matrix.mul_one] at hRB
    calc R = R * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hBunit, Matrix.mul_one]
      _ = (R * B) * B⁻¹ := (Matrix.mul_assoc R B B⁻¹).symm
      _ = B * B⁻¹ := by rw [hRB]
      _ = 1 := Matrix.mul_nonsing_inv B hBunit
  have hQ_eq : Q₁ = Q₂ := by
    have hQ₁' : Q₁ * Q₁ᵀ = 1 := by
      have hunit : IsUnit Q₁.det := by rw [hQ₁_det]; exact isUnit_one
      have hinv : Q₁⁻¹ = Q₁ᵀ := Matrix.inv_eq_left_inv hQ₁
      rw [← hinv]; exact Matrix.mul_nonsing_inv Q₁ hunit
    calc Q₁ = Q₁ * 1 := (Matrix.mul_one Q₁).symm
      _ = Q₁ * (Q₁ᵀ * Q₂) := by rw [← hR_eq_1]
      _ = (Q₁ * Q₁ᵀ) * Q₂ := by rw [Matrix.mul_assoc]
      _ = Q₂ := by rw [hQ₁', Matrix.one_mul]
  have ha_eq : a₁ = a₂ := by
    rw [hQ_eq] at heq0
    exact add_left_cancel heq0
  exact ⟨hQ_eq, ha_eq⟩

/-! ### Kissing-24 stability, 24-neighbor gap, `ValidLabeling`, and `D₄` frame transport -/

private theorem root_norm_sq {r : E4} (hr : r ∈ d4Shell 1) : ‖r‖ ^ 2 = 2 := by
  have := (mem_d4Shell_iff (m := 1)).mp hr; simpa using this.2

private theorem root_norm {r : E4} (hr : r ∈ d4Shell 1) : ‖r‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg r), root_norm_sq hr]

theorem root_neg_mem {r : E4} (hr : r ∈ d4Shell 1) : -r ∈ d4Shell 1 := by
  rw [mem_d4Shell_iff] at hr ⊢
  rcases hr with ⟨⟨z, hz, hev⟩, hsq⟩
  refine ⟨⟨fun i => -z i, fun i => by simp [hz i], ?_⟩, by simpa [norm_neg] using hsq⟩
  rw [Finset.sum_neg_distrib]; exact hev.neg

private theorem fin4_exhaust {i j k l m : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    m = i ∨ m = j ∨ m = k ∨ m = l := by
  have h1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have h2 : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have h3 : i.val ≠ l.val := fun h => hil (Fin.ext h)
  have h4 : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have h5 : j.val ≠ l.val := fun h => hjl (Fin.ext h)
  have h6 : k.val ≠ l.val := fun h => hkl (Fin.ext h)
  have hm : m.val = i.val ∨ m.val = j.val ∨ m.val = k.val ∨ m.val = l.val := by omega
  rcases hm with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem fin4_erase3_eq {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    (((Finset.univ : Finset (Fin 4)).erase i).erase j).erase k = {l} := by
  ext m; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_singleton, and_true]
  constructor
  · rintro ⟨hmk, hmj, hmi⟩
    rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with rfl | rfl | rfl | rfl
    · exact absurd rfl hmi
    · exact absurd rfl hmj
    · exact absurd rfl hmk
    · rfl
  · rintro rfl; exact ⟨hkl.symm, hjl.symm, hil.symm⟩

private theorem mkRoot2_mem {a b : Fin 4} {sa sb : ℝ} (hab : a ≠ b)
    (hsa : sa = 1 ∨ sa = -1) (hsb : sb = 1 ∨ sb = -1) :
    (WithLp.toLp 2 fun m : Fin 4 => if m = a then sa else if m = b then sb else 0) ∈ d4Shell 1 := by
  rw [mem_d4Shell_iff]
  let za : ℤ := if sa = 1 then 1 else -1
  let zb : ℤ := if sb = 1 then 1 else -1
  let zf : Fin 4 → ℤ := fun m => if m = a then za else if m = b then zb else 0
  have hza : (za : ℝ) = sa := by rcases hsa with rfl | rfl <;> dsimp [za] <;> norm_num
  have hzb : (zb : ℝ) = sb := by rcases hsb with rfl | rfl <;> dsimp [zb] <;> norm_num
  refine ⟨⟨zf, fun m => by by_cases hma : m = a <;> by_cases hmb : m = b <;> simp [zf, hma, hmb, hza, hzb], ?_⟩, ?_⟩
  · have hsum' : ∑ m : Fin 4, zf m = za + zb := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
      have h1 : zf a = za := by simp [zf]
      have h2 : zf b = zb := by simp [zf, hab.symm]
      have h3 : ∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase a).erase b, zf m = 0 :=
        Finset.sum_eq_zero fun m hm => by
          rw [Finset.mem_erase, Finset.mem_erase] at hm; simp [zf, hm.1, hm.2.1]
      rw [h1, h2, h3, add_zero]
    rw [hsum']
    rcases hsa with rfl | rfl <;> rcases hsb with rfl | rfl
    · exact ⟨1, by dsimp [za, zb]; norm_num⟩
    · exact ⟨0, by dsimp [za, zb]; norm_num⟩
    · exact ⟨0, by dsimp [za, zb]; norm_num⟩
    · exact ⟨-1, by dsimp [za, zb]; norm_num⟩
  · rw [EuclideanSpace.norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have h1 : ‖(if a = a then sa else if a = b then sb else 0)‖ ^ 2 = 1 := by
      simp only [↓reduceIte]; rcases hsa with rfl | rfl <;> norm_num
    have h2 : ‖(if b = a then sa else if b = b then sb else 0)‖ ^ 2 = 1 := by
      simp only [hab.symm, ↓reduceIte]; rcases hsb with rfl | rfl <;> norm_num
    have h3 : ∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase a).erase b,
        ‖(if m = a then sa else if m = b then sb else 0)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [Finset.mem_erase, Finset.mem_erase] at hm; simp [hm.1, hm.2.1]
    change ‖(if a = a then sa else if a = b then sb else 0)‖ ^ 2 +
      (‖(if b = a then sa else if b = b then sb else 0)‖ ^ 2 +
        ∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase a).erase b,
          ‖(if m = a then sa else if m = b then sb else 0)‖ ^ 2) = 2 * (1 : ℕ)
    rw [h1, h2, h3]; norm_num

private theorem inner_mkRoot2 (z : E4) {a b : Fin 4} {sa sb : ℝ} (hab : a ≠ b) :
    ⟪z, WithLp.toLp 2 fun m : Fin 4 => if m = a then sa else if m = b then sb else 0⟫_ℝ =
      sa * z a + sb * z b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase a).erase b,
      (if m = a then sa else if m = b then sb else 0) * (star z.ofLp) m = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [Finset.mem_erase, Finset.mem_erase] at hm; simp [hm.1, hm.2.1]
  rw [hrest, add_zero]
  simp only [Pi.star_apply, star_trivial, ite_true, hab.symm, ite_false]

private theorem root_inner_int {r s : E4} (hr : r ∈ d4Shell 1) (hs : s ∈ d4Shell 1) :
    ∃ k : ℤ, ⟪r, s⟫_ℝ = (k : ℝ) := by
  rcases ((mem_d4Shell_iff (m := 1)).mp hr).1 with ⟨zr, hzr, _⟩
  rcases ((mem_d4Shell_iff (m := 1)).mp hs).1 with ⟨zs, hzs, _⟩
  refine ⟨∑ i : Fin 4, zr i * zs i, ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun i _ => by simp [hzr i, hzs i, mul_comm]

/-- For every `w ∈ ℝ⁴`, some root `r ∈ d4Shell 1` satisfies `‖w - r‖² ≤ (‖w‖ - 1)² + 1`. -/
private theorem exists_root_close_of_norm_le (w : E4) :
    ∃ r ∈ d4Shell 1, ‖w - r‖ ^ 2 ≤ (‖w‖ - 1) ^ 2 + 1 := by
  have huniv_ne : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
  rcases Finset.exists_max_image Finset.univ (fun k : Fin 4 => |w k|) huniv_ne with ⟨i, _, hi_max⟩
  have herase_ne : ((Finset.univ : Finset (Fin 4)).erase i).Nonempty := by
    have : ((Finset.univ : Finset (Fin 4)).erase i).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp
    exact Finset.card_pos.mp (by omega)
  rcases Finset.exists_max_image ((Finset.univ : Finset (Fin 4)).erase i) (fun k : Fin 4 => |w k|)
    herase_ne with ⟨j, hj_mem, hj_max⟩
  have hij : j ≠ i := (Finset.mem_erase.mp hj_mem).1
  have hrest_le : ∀ k : Fin 4, k ≠ i → k ≠ j → |w k| ^ 2 ≤ |w i| * |w j| := by
    intro k hki hkj
    have h1 : |w k| ≤ |w i| := hi_max k (Finset.mem_univ k)
    have h2 : |w k| ≤ |w j| := hj_max k (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
    nlinarith [abs_nonneg (w k), abs_nonneg (w j)]
  have hnorm_le_sum : ‖w‖ ≤ |w i| + |w j| := by
    have hsq : ‖w‖ ^ 2 ≤ (|w i| + |w j|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsplit : ∑ k : Fin 4, ‖w k‖ ^ 2 =
          |w i| ^ 2 + |w j| ^ 2 + ∑ k ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j, |w k| ^ 2 := by
        have h1 : ∑ k : Fin 4, ‖w k‖ ^ 2 = ∑ k : Fin 4, |w k| ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs]
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj_mem]
        ring
      rw [hsplit]
      have hrem_card : (((Finset.univ : Finset (Fin 4)).erase i).erase j).card = 2 := by
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
      have hrem_le : ∑ k ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j, |w k| ^ 2 ≤
          2 * (|w i| * |w j|) := by
        calc ∑ k ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j, |w k| ^ 2
            ≤ ∑ _k ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j, (|w i| * |w j|) :=
              Finset.sum_le_sum fun k hk => by
                rw [Finset.mem_erase, Finset.mem_erase] at hk
                exact hrest_le k hk.2.1 hk.1
          _ = 2 * (|w i| * |w j|) := by rw [Finset.sum_const, hrem_card, nsmul_eq_mul]; norm_num
      linarith
    nlinarith [norm_nonneg w, abs_nonneg (w i), abs_nonneg (w j)]
  let si : ℤ := if 0 ≤ w i then 1 else -1
  let sj : ℤ := if 0 ≤ w j then 1 else -1
  let zr : Fin 4 → ℤ := fun k => if k = i then si else if k = j then sj else 0
  let r : E4 := intVec zr
  have hr_mem : r ∈ d4Shell 1 := by
    rw [mem_d4Shell_iff]
    refine ⟨⟨zr, fun _ => rfl, ?_⟩, ?_⟩
    · have hsum : ∑ k : Fin 4, zr k = si + sj := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ hj_mem]
        have hzi : zr i = si := by simp [zr]
        have hzj : zr j = sj := by simp [zr, hij]
        have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j, zr k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            simp [zr, hk.1, hk.2.1]
        rw [hzi, hzj, hrest, add_zero]
      rw [hsum]
      have hsi : si = 1 ∨ si = -1 := by dsimp [si]; split_ifs <;> simp
      have hsj : sj = 1 ∨ sj = -1 := by dsimp [sj]; split_ifs <;> simp
      rcases hsi with h1 | h1 <;> rcases hsj with h2 | h2 <;> rw [h1, h2]
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
    · rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ k : Fin 4, ‖r k‖ ^ 2 = ∑ k : Fin 4, (zr k : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by simp [r, intVec, Real.norm_eq_abs, sq_abs]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hj_mem]
      have hzi : (zr i : ℝ) ^ 2 = 1 := by
        have : zr i = si := by simp [zr]
        rw [this]; dsimp [si]; split_ifs <;> norm_num
      have hzj : (zr j : ℝ) ^ 2 = 1 := by
        have : zr j = sj := by simp [zr, hij]
        rw [this]; dsimp [sj]; split_ifs <;> norm_num
      have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j, (zr k : ℝ) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          simp [zr, hk.1, hk.2.1]
      rw [hzi, hzj, hrest]; norm_num
  have hinner : ⟪w, r⟫_ℝ = |w i| + |w j| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]
    have hti : r i * (star w.ofLp) i = |w i| := by
      simp only [Pi.star_apply, star_trivial, r, intVec, zr, ↓reduceIte]
      dsimp [si]; split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have htj : r j * (star w.ofLp) j = |w j| := by
      simp only [Pi.star_apply, star_trivial, r, intVec, zr, hij, ↓reduceIte]
      dsimp [sj]; split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hrest : ∑ k ∈ ((Finset.univ : Finset (Fin 4)).erase i).erase j, r k * (star w.ofLp) k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        simp [r, intVec, zr, hk.1, hk.2.1]
    rw [hti, htj, hrest, add_zero]
  refine ⟨r, hr_mem, ?_⟩
  rw [norm_sub_sq_real, root_norm_sq hr_mem, hinner]
  nlinarith

/-- The 24-neighbor set of `p` in `P` at threshold `ε`. -/
def neighborSet (ε : ℝ) (P : Set E4) (p : E4) : Set E4 :=
  {q : E4 | q ∈ P ∧ q ≠ p ∧ dist p q ≤ Real.sqrt 2 + ε}

/-- Spectral gap `(√2 + ε, 8/5]`: if `S ⊆ neighborSet ε P p` has 24 elements approximated
within `1/20` by `O(d4Shell 1)`, then EVERY `q ∈ P \ {p}` within `8/5` of `p` belongs to `S`. -/
private theorem neighborSet_eq_gap {ε : ℝ} (hε : ε < 1 / 10) {P : Set E4}
    (hreg : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → Real.sqrt 2 - ε ≤ dist x y) {p : E4} (hp : p ∈ P)
    {S : Finset E4} (hS_sub : (S : Set E4) ⊆ neighborSet ε P p)
    {O : E4 ≃ₗᵢ[ℝ] E4} {φ : d4Shell 1 → E4}
    (hφ_mem : ∀ r : d4Shell 1, φ r ∈ S)
    (hφ_close : ∀ r : d4Shell 1, ‖(φ r - p) - O (r : E4)‖ < 1 / 20) :
    ∀ q ∈ P, q ≠ p → dist p q ≤ 8 / 5 → q ∈ S := by
  intro q hq hqp hdq
  by_contra hqS
  let w : E4 := O.symm (q - p)
  have hw_lo : Real.sqrt 2 - ε ≤ ‖w‖ := by
    dsimp [w]; rw [O.symm.norm_map, ← dist_eq_norm, dist_comm]
    exact hreg p hp q hq hqp
  have hw_hi : ‖w‖ ≤ 8 / 5 := by
    dsimp [w]; rw [O.symm.norm_map, ← dist_eq_norm, dist_comm]; exact hdq
  rcases exists_root_close_of_norm_le w with ⟨r, hr, hwr⟩
  have hs2_ge : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hwr_le : ‖w - r‖ ≤ 6 / 5 := by
    have hsq : (‖w‖ - 1) ^ 2 + 1 ≤ (6 / 5 : ℝ) ^ 2 := by nlinarith
    have hsq2 : ‖w - r‖ ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := le_trans hwr hsq
    nlinarith [norm_nonneg (w - r)]
  have hφr_P : φ ⟨r, hr⟩ ∈ P := (hS_sub (Finset.mem_coe.mpr (hφ_mem ⟨r, hr⟩))).1
  have hq_ne_φr : q ≠ φ ⟨r, hr⟩ := fun h => hqS (h ▸ hφ_mem ⟨r, hr⟩)
  have hsep := hreg (φ ⟨r, hr⟩) hφr_P q hq hq_ne_φr
  have hdist_lt : dist (φ ⟨r, hr⟩) q < Real.sqrt 2 - ε := by
    rw [dist_eq_norm, norm_sub_rev]
    have htri : q - φ ⟨r, hr⟩ = ((q - p) - O r) - ((φ ⟨r, hr⟩ - p) - O r) := by abel
    have h1 : ‖(q - p) - O r‖ = ‖w - r‖ := by
      have : O (w - r) = (q - p) - O r := by rw [map_sub]; simp [w]
      rw [← this, O.norm_map]
    calc ‖q - φ ⟨r, hr⟩‖ ≤ ‖(q - p) - O r‖ + ‖(φ ⟨r, hr⟩ - p) - O r‖ := by
          rw [htri]; exact norm_sub_le _ _
      _ < 6 / 5 + 1 / 20 := by rw [h1]; linarith [hφ_close ⟨r, hr⟩]
      _ < Real.sqrt 2 - ε := by linarith
  linarith

/-- The 4 standard `D₄` basis vectors as elements of `d4Shell 1`. -/
def d4BasisRoot (i : Fin 4) : d4Shell 1 :=
  ⟨d4BasisVec i, by
    rw [mem_d4Shell_iff]
    fin_cases i
    · refine ⟨⟨![1, 1, 0, 0], fun j => by fin_cases j <;> simp [d4BasisVec], ⟨1, by decide⟩⟩, ?_⟩
      rw [EuclideanSpace.norm_sq_eq]; simp [d4BasisVec, Fin.sum_univ_four]; norm_num
    · refine ⟨⟨![1, -1, 0, 0], fun j => by fin_cases j <;> simp [d4BasisVec], ⟨0, by decide⟩⟩, ?_⟩
      rw [EuclideanSpace.norm_sq_eq]; simp [d4BasisVec, Fin.sum_univ_four]; norm_num
    · refine ⟨⟨![0, 1, 1, 0], fun j => by fin_cases j <;> simp [d4BasisVec], ⟨1, by decide⟩⟩, ?_⟩
      rw [EuclideanSpace.norm_sq_eq]; simp [d4BasisVec, Fin.sum_univ_four]; norm_num
    · refine ⟨⟨![0, 0, 1, 1], fun j => by fin_cases j <;> simp [d4BasisVec], ⟨1, by decide⟩⟩, ?_⟩
      rw [EuclideanSpace.norm_sq_eq]; simp [d4BasisVec, Fin.sum_univ_four]; norm_num⟩

/-- Canonical finite inner-product validity predicate for a 24-neighbor star labeling at `p ∈ P`. -/
def ValidLabeling (ε : ℝ) (P : Set E4) (p : E4) (φ : d4Shell 1 → E4) : Prop :=
  (∀ r : d4Shell 1, φ r ∈ P ∧ φ r ≠ p ∧ ‖φ r - p‖ ≤ Real.sqrt 2 + ε) ∧
  Function.Injective φ ∧
  (∀ r s : d4Shell 1, |⟪φ r - p, φ s - p⟫_ℝ - ⟪(r : E4), (s : E4)⟫_ℝ| ≤ 1 / 10)

/-- Signed volume determinant of a labeling `φ` on `(b₁, b₀, b₂, b₃)` (which equals `+2` for the
identity labeling of `D₄`). -/
def labelingOrientDet (p : E4) (φ : d4Shell 1 → E4) : ℝ :=
  (Matrix.of fun r (c : Fin 4) =>
    match c with
    | 0 => (φ (d4BasisRoot 1) - p) r
    | 1 => (φ (d4BasisRoot 0) - p) r
    | 2 => (φ (d4BasisRoot 2) - p) r
    | 3 => (φ (d4BasisRoot 3) - p) r).det

/-- Positively oriented canonical 24-neighbor labeling at `p ∈ P`. -/
def ValidLabelingPos (ε : ℝ) (P : Set E4) (p : E4) (φ : d4Shell 1 → E4) : Prop :=
  ValidLabeling ε P p φ ∧ 0 < labelingOrientDet p φ

private theorem validLabeling_of_close {ε δ : ℝ} (hε : ε < 1 / 10) (hδ : δ ≤ 1 / 100)
    {P : Set E4} {p : E4} {O : E4 ≃ₗᵢ[ℝ] E4} {φ : d4Shell 1 → E4}
    (hmem : ∀ r : d4Shell 1, φ r ∈ P ∧ φ r ≠ p ∧ ‖φ r - p‖ ≤ Real.sqrt 2 + ε)
    (hinj : Function.Injective φ)
    (hclose : ∀ r : d4Shell 1, ‖(φ r - p) - O (r : E4)‖ < δ) :
    ValidLabeling ε P p φ := by
  refine ⟨hmem, hinj, fun r s => ?_⟩
  have h1 : ⟪φ r - p, φ s - p⟫_ℝ - ⟪(r : E4), (s : E4)⟫_ℝ =
      ⟪(φ r - p) - O (r : E4), φ s - p⟫_ℝ + ⟪O (r : E4), (φ s - p) - O (s : E4)⟫_ℝ := by
    rw [inner_sub_left (φ r - p) (O (r : E4)) (φ s - p),
      inner_sub_right (O (r : E4)) (φ s - p) (O (s : E4)), O.inner_map_map]; ring
  rw [h1]
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnr : ‖O (r : E4)‖ = Real.sqrt 2 := by rw [O.norm_map, root_norm r.2]
  have hns : ‖φ s - p‖ ≤ Real.sqrt 2 + ε := (hmem s).2.2
  have hδ_pos : 0 ≤ δ := le_trans (norm_nonneg _) (le_of_lt (hclose r))
  calc |⟪(φ r - p) - O (r : E4), φ s - p⟫_ℝ + ⟪O (r : E4), (φ s - p) - O (s : E4)⟫_ℝ|
      ≤ |⟪(φ r - p) - O (r : E4), φ s - p⟫_ℝ| + |⟪O (r : E4), (φ s - p) - O (s : E4)⟫_ℝ| :=
        abs_add_le _ _
    _ ≤ ‖(φ r - p) - O (r : E4)‖ * ‖φ s - p‖ + ‖O (r : E4)‖ * ‖(φ s - p) - O (s : E4)‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ δ * (Real.sqrt 2 + ε) + Real.sqrt 2 * δ := by
        rw [hnr]
        have hcr := le_of_lt (hclose r)
        have hcs := le_of_lt (hclose s)
        nlinarith [norm_nonneg (φ s - p), norm_nonneg ((φ r - p) - O (r : E4)), Real.sqrt_nonneg 2]
    _ ≤ 1 / 10 := by nlinarith [Real.sqrt_nonneg 2]

/-- Any inner-product-preserving map `ψ : d4Shell 1 → d4Shell 1` extends to an orthogonal linear
isometry `U : E4 ≃ₗᵢ[ℝ] E4` with `U r = ψ r` for all `r ∈ d4Shell 1`. -/
theorem linearIsometry_of_root_isometry (ψ : d4Shell 1 → d4Shell 1)
    (hψ : ∀ r s : d4Shell 1, ⟪(ψ r : E4), (ψ s : E4)⟫_ℝ = ⟪(r : E4), (s : E4)⟫_ℝ) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, ∀ r : d4Shell 1, U (r : E4) = (ψ r : E4) := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by simp [finrank_euclideanSpace]
  let B : Module.Basis (Fin 4) ℝ E4 := basisOfLinearIndependentOfCardEqFinrank linearIndependent_d4BasisVec hcard
  let L : E4 →ₗ[ℝ] E4 := B.constr ℝ fun i => (ψ (d4BasisRoot i) : E4)
  have hL_basis : ∀ i : Fin 4, L (d4BasisVec i) = (ψ (d4BasisRoot i) : E4) := fun i => by
    have hBi : B i = d4BasisVec i := by simp [B]
    rw [← hBi]; exact B.constr_basis ℝ _ i
  have hL_inner : ∀ x y : E4, ⟪L x, L y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have hx : x = ∑ i : Fin 4, B.repr x i • d4BasisVec i := by
      simpa [B] using (B.sum_repr x).symm
    have hy : y = ∑ j : Fin 4, B.repr y j • d4BasisVec j := by
      simpa [B] using (B.sum_repr y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    simp only [map_sum, map_smul, hL_basis, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact hψ (d4BasisRoot i) (d4BasisRoot j)
  have hL_norm : ∀ x : E4, ‖L x‖ = ‖x‖ := fun x => by
    have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hL_inner]
    nlinarith [norm_nonneg (L x), norm_nonneg x]
  let li : E4 →ₗᵢ[ℝ] E4 := ⟨L, fun x => hL_norm x⟩
  let U : E4 ≃ₗᵢ[ℝ] E4 := li.toLinearIsometryEquiv rfl
  refine ⟨U, fun r => ?_⟩
  -- `U r - ψ r` is orthogonal to `U (d4BasisVec i)` for all `i`, hence orthogonal to all of `E4`!
  have horth_basis : ∀ i : Fin 4, ⟪U (r : E4) - (ψ r : E4), U (d4BasisVec i)⟫_ℝ = 0 := by
    intro i
    rw [inner_sub_left, U.inner_map_map]
    have hUi : U (d4BasisVec i) = (ψ (d4BasisRoot i) : E4) := hL_basis i
    rw [hUi, hψ r (d4BasisRoot i)]
    change ⟪(r : E4), d4BasisVec i⟫_ℝ - ⟪(r : E4), d4BasisVec i⟫_ℝ = 0
    ring
  have horth_all : ∀ y : E4, ⟪U (r : E4) - (ψ r : E4), y⟫_ℝ = 0 := by
    intro y
    have hy : y = U (U.symm y) := (U.apply_symm_apply y).symm
    have hdecomp : U.symm y = ∑ i : Fin 4, B.repr (U.symm y) i • d4BasisVec i := by
      simpa [B] using (B.sum_repr (U.symm y)).symm
    rw [hy, hdecomp, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, inner_smul_right, horth_basis i, mul_zero]
  have h0 : ‖U (r : E4) - (ψ r : E4)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]; exact horth_all _
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (U (r : E4) - (ψ r : E4))]))

/-- Coordinate-0 reflection on `d4Shell 1` (reverses orientation, preserves `d4Shell 1` and inner products). -/
private def rootRefl0 (r : d4Shell 1) : d4Shell 1 :=
  ⟨WithLp.toLp 2 fun i => if i = 0 then -(r : E4) 0 else (r : E4) i, by
    rw [mem_d4Shell_iff]
    rcases ((mem_d4Shell_iff (m := 1)).mp r.2) with ⟨⟨z, hz, ⟨m, hm⟩⟩, hsq⟩
    refine ⟨⟨fun i => if i = 0 then -z 0 else z i, fun i => by fin_cases i <;> simp [hz], ⟨m - z 0, ?_⟩⟩, ?_⟩
    · rw [Fin.sum_univ_four] at hm ⊢; simp only [ite_true, Fin.isValue, Fin.reduceEq, ite_false]; omega
    · rw [EuclideanSpace.norm_sq_eq] at hsq ⊢
      simpa [Fin.sum_univ_four] using hsq⟩

private theorem rootRefl0_inner (r s : d4Shell 1) :
    ⟪(rootRefl0 r : E4), (rootRefl0 s : E4)⟫_ℝ = ⟪(r : E4), (s : E4)⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [rootRefl0]

private theorem rootRefl0_invol (r : d4Shell 1) : rootRefl0 (rootRefl0 r) = r := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [rootRefl0]

/-- Exact determinant of the reference basis matrix `[b₁ | b₀ | b₂ | b₃]` is `+2`. -/
private theorem refBasisDet_eq_two :
    (Matrix.of fun r (c : Fin 4) =>
      match c with
      | 0 => (d4BasisVec 1) r
      | 1 => (d4BasisVec 0) r
      | 2 => (d4BasisVec 2) r
      | 3 => (d4BasisVec 3) r).det = 2 := by
  rw [det_fin_four_eq]
  simp [d4BasisVec]
  norm_num

/-- Matrix representation of a linear isometry `O : E4 ≃ₗᵢ[ℝ] E4` in the standard basis. -/
def orthoToMatrix (O : E4 ≃ₗᵢ[ℝ] E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r c => (O (EuclideanSpace.single c 1)) r

private theorem e4Single_apply (c r : Fin 4) :
    (EuclideanSpace.single c (1 : ℝ)) r = if r = c then 1 else 0 := by
  by_cases h : r = c
  · subst h; simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single, Pi.single_eq_of_ne h, h]

theorem orthoToMatrix_apply (O : E4 ≃ₗᵢ[ℝ] E4) (v : E4) :
    (orthoToMatrix O).toEuclideanLin v = O v := by
  have hv : v = ∑ c : Fin 4, v c • EuclideanSpace.single c (1 : ℝ) := by
    ext r
    have hsum : (∑ c : Fin 4, v c • EuclideanSpace.single c (1 : ℝ)).ofLp r =
        ∑ c : Fin 4, v c * (EuclideanSpace.single c (1 : ℝ)) r := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp
    rw [hsum, Finset.sum_eq_single r]
    · simp [e4Single_apply]
    · intro c _ hcr; simp [e4Single_apply, Ne.symm hcr]
    · intro h; exact absurd (Finset.mem_univ r) h
  conv_rhs => rw [hv, map_sum]
  ext r
  rw [toEuclideanLin_apply_coord]
  have hsum : (∑ c : Fin 4, O (v c • EuclideanSpace.single c (1 : ℝ))).ofLp r =
      ∑ c : Fin 4, (O (v c • EuclideanSpace.single c (1 : ℝ))) r := by
    simp [Fin.sum_univ_four]
  rw [hsum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul]; simp [orthoToMatrix, mul_comm]

theorem orthoToMatrix_orth (O : E4 ≃ₗᵢ[ℝ] E4) :
    (orthoToMatrix O)ᵀ * orthoToMatrix O = 1 ∧
    ((orthoToMatrix O).det = 1 ∨ (orthoToMatrix O).det = -1) := by
  have ht : (orthoToMatrix O)ᵀ * orthoToMatrix O = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hdot : ∑ r : Fin 4, (orthoToMatrix O)ᵀ i r * orthoToMatrix O r j =
        ⟪O (EuclideanSpace.single i 1), O (EuclideanSpace.single j 1)⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun r _ => by simp [orthoToMatrix, mul_comm]
    rw [hdot, O.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
      · simp [e4Single_apply]
      · intro k _ hki; simp [e4Single_apply, hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Matrix.one_apply_ne hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [e4Single_apply, hij]
      · simp [e4Single_apply, hki]
  have hdet2 : (orthoToMatrix O).det ^ 2 = 1 := by
    have := congrArg Matrix.det ht
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    nlinarith
  have hpm : (orthoToMatrix O).det = 1 ∨ (orthoToMatrix O).det = -1 := by
    rcases mul_eq_zero.mp (by linarith : ((orthoToMatrix O).det - 1) * ((orthoToMatrix O).det + 1) = 0) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact ⟨ht, hpm⟩

/-- Determinant Lipschitz bound for `4 × 4` matrices: if `|A r c - B r c| ≤ δ` and `|A r c|, |B r c| ≤ M`,
then `|A.det - B.det| ≤ 96 * M ^ 3 * δ`. -/
private theorem det_fin4_diff_le (A B : Matrix (Fin 4) (Fin 4) ℝ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hA : ∀ r c, |A r c| ≤ M) (hB : ∀ r c, |B r c| ≤ M)
    (hdiff : ∀ r c, |A r c - B r c| ≤ δ) :
    |A.det - B.det| ≤ 96 * M ^ 3 * δ := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  simp only [Units.smul_def, zsmul_eq_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, A (σ i) i -
       ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, B (σ i) i| ≤ 4 * M ^ 3 * δ := by
    intro σ
    rw [← mul_sub, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Fin.prod_univ_four, Fin.prod_univ_four]
    set a0 := A (σ 0) 0; set a1 := A (σ 1) 1; set a2 := A (σ 2) 2; set a3 := A (σ 3) 3
    set b0 := B (σ 0) 0; set b1 := B (σ 1) 1; set b2 := B (σ 2) 2; set b3 := B (σ 3) 3
    have htele : a0 * a1 * a2 * a3 - b0 * b1 * b2 * b3 =
        (a0 - b0) * a1 * a2 * a3 + b0 * (a1 - b1) * a2 * a3 +
        b0 * b1 * (a2 - b2) * a3 + b0 * b1 * b2 * (a3 - b3) := by ring
    rw [htele]
    have ha0 := hA (σ 0) 0; have ha1 := hA (σ 1) 1; have ha2 := hA (σ 2) 2; have ha3 := hA (σ 3) 3
    have hb0 := hB (σ 0) 0; have hb1 := hB (σ 1) 1; have hb2 := hB (σ 2) 2; have hb3 := hB (σ 3) 3
    have hd0 := hdiff (σ 0) 0; have hd1 := hdiff (σ 1) 1; have hd2 := hdiff (σ 2) 2; have hd3 := hdiff (σ 3) 3
    have h1 : |(a0 - b0) * a1 * a2 * a3| ≤ M ^ 3 * δ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |a0 - b0| * |a1| * |a2| * |a3| ≤ δ * M * M * M := by gcongr
        _ = M ^ 3 * δ := by ring
    have h2 : |b0 * (a1 - b1) * a2 * a3| ≤ M ^ 3 * δ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |b0| * |a1 - b1| * |a2| * |a3| ≤ M * δ * M * M := by gcongr
        _ = M ^ 3 * δ := by ring
    have h3 : |b0 * b1 * (a2 - b2) * a3| ≤ M ^ 3 * δ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |b0| * |b1| * |a2 - b2| * |a3| ≤ M * M * δ * M := by gcongr
        _ = M ^ 3 * δ := by ring
    have h4 : |b0 * b1 * b2 * (a3 - b3)| ≤ M ^ 3 * δ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |b0| * |b1| * |b2| * |a3 - b3| ≤ M * M * M * δ := by gcongr
        _ = M ^ 3 * δ := by ring
    calc |(a0 - b0) * a1 * a2 * a3 + b0 * (a1 - b1) * a2 * a3 +
          b0 * b1 * (a2 - b2) * a3 + b0 * b1 * b2 * (a3 - b3)|
        ≤ |(a0 - b0) * a1 * a2 * a3 + b0 * (a1 - b1) * a2 * a3 + b0 * b1 * (a2 - b2) * a3| +
          |b0 * b1 * b2 * (a3 - b3)| := abs_add_le _ _
      _ ≤ |(a0 - b0) * a1 * a2 * a3 + b0 * (a1 - b1) * a2 * a3| +
          |b0 * b1 * (a2 - b2) * a3| + |b0 * b1 * b2 * (a3 - b3)| := by linarith [abs_add_le ((a0 - b0) * a1 * a2 * a3 + b0 * (a1 - b1) * a2 * a3) (b0 * b1 * (a2 - b2) * a3)]
      _ ≤ |(a0 - b0) * a1 * a2 * a3| + |b0 * (a1 - b1) * a2 * a3| +
          |b0 * b1 * (a2 - b2) * a3| + |b0 * b1 * b2 * (a3 - b3)| := by linarith [abs_add_le ((a0 - b0) * a1 * a2 * a3) (b0 * (a1 - b1) * a2 * a3)]
      _ ≤ 4 * M ^ 3 * δ := by linarith
  calc |∑ σ : Equiv.Perm (Fin 4),
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, A (σ i) i -
           ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, B (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin 4),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, A (σ i) i -
           ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, B (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (4 * M ^ 3 * δ) := Finset.sum_le_sum fun σ _ => hterm σ
    _ = 96 * M ^ 3 * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        norm_num; ring

theorem labelingOrientDet_close {p : E4} {φ : d4Shell 1 → E4} {O : E4 ≃ₗᵢ[ℝ] E4}
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hclose : ∀ r : d4Shell 1, ‖(φ r - p) - O (r : E4)‖ ≤ δ) :
    |labelingOrientDet p φ - 2 * (orthoToMatrix O).det| ≤ 768 * δ := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r (c : Fin 4) =>
    match c with
    | 0 => (φ (d4BasisRoot 1) - p) r
    | 1 => (φ (d4BasisRoot 0) - p) r
    | 2 => (φ (d4BasisRoot 2) - p) r
    | 3 => (φ (d4BasisRoot 3) - p) r
  let Bref : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r (c : Fin 4) =>
    match c with
    | 0 => (d4BasisVec 1) r
    | 1 => (d4BasisVec 0) r
    | 2 => (d4BasisVec 2) r
    | 3 => (d4BasisVec 3) r
  let B : Matrix (Fin 4) (Fin 4) ℝ := orthoToMatrix O * Bref
  have hBcol : ∀ r (c : Fin 4), B r c =
      match c with
      | 0 => (O (d4BasisVec 1)) r
      | 1 => (O (d4BasisVec 0)) r
      | 2 => (O (d4BasisVec 2)) r
      | 3 => (O (d4BasisVec 3)) r := by
    intro r c
    match c with
    | ⟨0, _⟩ =>
      dsimp only [B]; rw [Matrix.mul_apply]
      change ∑ k : Fin 4, orthoToMatrix O r k * Bref k 0 = (O (d4BasisVec 1)) r
      have h1 : ∑ k : Fin 4, orthoToMatrix O r k * Bref k 0 = ((orthoToMatrix O).toEuclideanLin (d4BasisVec 1)) r := by
        rw [toEuclideanLin_apply_coord]; rfl
      rw [h1, orthoToMatrix_apply]
    | ⟨1, _⟩ =>
      dsimp only [B]; rw [Matrix.mul_apply]
      change ∑ k : Fin 4, orthoToMatrix O r k * Bref k 1 = (O (d4BasisVec 0)) r
      have h1 : ∑ k : Fin 4, orthoToMatrix O r k * Bref k 1 = ((orthoToMatrix O).toEuclideanLin (d4BasisVec 0)) r := by
        rw [toEuclideanLin_apply_coord]; rfl
      rw [h1, orthoToMatrix_apply]
    | ⟨2, _⟩ =>
      dsimp only [B]; rw [Matrix.mul_apply]
      change ∑ k : Fin 4, orthoToMatrix O r k * Bref k 2 = (O (d4BasisVec 2)) r
      have h1 : ∑ k : Fin 4, orthoToMatrix O r k * Bref k 2 = ((orthoToMatrix O).toEuclideanLin (d4BasisVec 2)) r := by
        rw [toEuclideanLin_apply_coord]; rfl
      rw [h1, orthoToMatrix_apply]
    | ⟨3, _⟩ =>
      dsimp only [B]; rw [Matrix.mul_apply]
      change ∑ k : Fin 4, orthoToMatrix O r k * Bref k 3 = (O (d4BasisVec 3)) r
      have h1 : ∑ k : Fin 4, orthoToMatrix O r k * Bref k 3 = ((orthoToMatrix O).toEuclideanLin (d4BasisVec 3)) r := by
        rw [toEuclideanLin_apply_coord]; rfl
      rw [h1, orthoToMatrix_apply]
  have hBdet : B.det = 2 * (orthoToMatrix O).det := by
    dsimp [B]; rw [Matrix.det_mul, refBasisDet_eq_two]; ring
  have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hB_le : ∀ r c, |B r c| ≤ 2 := by
    intro r c
    rw [hBcol r c]
    have hnorm : ∀ i : Fin 4, |(O (d4BasisVec i)) r| ≤ 2 := fun i => by
      have h1 : |(O (d4BasisVec i)) r| ≤ ‖O (d4BasisVec i)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (O (d4BasisVec i)) r
      have h2 : ‖O (d4BasisVec i)‖ = Real.sqrt 2 := by
        rw [O.norm_map]; exact root_norm (d4BasisRoot i).2
      linarith
    match c with
    | ⟨0, _⟩ => exact hnorm 1
    | ⟨1, _⟩ => exact hnorm 0
    | ⟨2, _⟩ => exact hnorm 2
    | ⟨3, _⟩ => exact hnorm 3
  have hdiff : ∀ r c, |A r c - B r c| ≤ δ := by
    intro r c
    rw [hBcol r c]
    have h1 : ∀ i : Fin 4, |(φ (d4BasisRoot i) - p) r - (O (d4BasisVec i)) r| ≤ δ := fun i => by
      have hna : |((φ (d4BasisRoot i) - p) - O (d4BasisRoot i : E4)) r| ≤
          ‖(φ (d4BasisRoot i) - p) - O (d4BasisRoot i : E4)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((φ (d4BasisRoot i) - p) - O (d4BasisRoot i : E4)) r
      exact le_trans hna (hclose (d4BasisRoot i))
    match c with
    | ⟨0, _⟩ => exact h1 1
    | ⟨1, _⟩ => exact h1 0
    | ⟨2, _⟩ => exact h1 2
    | ⟨3, _⟩ => exact h1 3
  have hA_le : ∀ r c, |A r c| ≤ 2 := by
    intro r c
    have h2 := hdiff r c
    have h3 : |A r c| ≤ |A r c - B r c| + |B r c| := by
      simpa [sub_add_cancel] using abs_add_le (A r c - B r c) (B r c)
    have hB15 : |B r c| ≤ 3 / 2 := by
      rw [hBcol r c]
      have hnorm : ∀ i : Fin 4, |(O (d4BasisVec i)) r| ≤ 3 / 2 := fun i => by
        have h1 : |(O (d4BasisVec i)) r| ≤ ‖O (d4BasisVec i)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (O (d4BasisVec i)) r
        have h2' : ‖O (d4BasisVec i)‖ = Real.sqrt 2 := by
          rw [O.norm_map]; exact root_norm (d4BasisRoot i).2
        linarith
      match c with
      | ⟨0, _⟩ => exact hnorm 1
      | ⟨1, _⟩ => exact hnorm 0
      | ⟨2, _⟩ => exact hnorm 2
      | ⟨3, _⟩ => exact hnorm 3
    linarith
  have h := det_fin4_diff_le A B (M := 2) (δ := δ) (by norm_num) hδ_nn hA_le hB_le hdiff
  change |A.det - 2 * (orthoToMatrix O).det| ≤ 768 * δ
  rw [← hBdet]
  have h96 : (96 : ℝ) * (2 : ℝ) ^ 3 * δ = 768 * δ := by ring
  linarith

/-- Radius tolerance used with directly matched stars. -/
structure StarScale (δ : ℝ) where
  ε₀ : ℝ
  hδ : 0 < δ
  hε₀_lt : ε₀ < 1 / 10

/-- Local star data obtained from a good cube in the zero-defect case. -/
def MatchedStar (δ ε : ℝ) (P : Set E4) (p : E4) : Prop :=
  (∃ (O : E4 ≃ₗᵢ[ℝ] E4) (φ : d4Shell 1 → E4),
    (∀ r, φ r ∈ neighborSet ε P p) ∧ Function.Injective φ ∧
    ∀ r : d4Shell 1, ‖(φ r - p) - O (r : E4)‖ < δ) ∧
  (∀ q ∈ P, q ≠ p → Real.sqrt 2 - ε ≤ dist p q)

/-- For `ε ≤ ks.ε₀` (with `δ ≤ 1 / 1000`), every `ε`-regular `P` has:
1. Exact 24-element `neighborSet ε P p` with spectral gap `(√2 + ε, 8/5]`,
2. Every `ValidLabeling ε P p φ` is a bijection onto `neighborSet ε P p` and is `δ`-close to
   a linear isometry `O : E4 ≃ₗᵢ[ℝ] E4`,
3. `ValidLabelingPos ε P p` is nonempty, and every `ValidLabelingPos` has `det O = +1`. -/
theorem regular_star_properties {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {p : E4} (hp : p ∈ P) :
    (∃ S : Finset E4, S.card = 24 ∧
      (∀ q, q ∈ S ↔ q ∈ P ∧ q ≠ p ∧ dist p q ≤ 8 / 5) ∧
      (S : Set E4) = neighborSet ε P p) ∧
    (∃ φ : d4Shell 1 → E4, ValidLabelingPos ε P p φ) ∧
    (∀ φ : d4Shell 1 → E4, ValidLabeling ε P p φ →
      (Set.range φ = neighborSet ε P p) ∧
      ∃ O : E4 ≃ₗᵢ[ℝ] E4, (∀ r : d4Shell 1, ‖(φ r - p) - O (r : E4)‖ < δ) ∧
        (ValidLabelingPos ε P p φ → (orthoToMatrix O).det = 1)) := by
  have hε_lt : ε < 1 / 10 := lt_of_le_of_lt hε ks.hε₀_lt
  obtain ⟨O₀, φ₀, hnb, hφ₀_inj, hφ₀_close⟩ := (hreg p hp).1
  let S := Finset.univ.image φ₀
  have hφ₀_mem (r : d4Shell 1) : φ₀ r ∈ S :=
    Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  have hS_card : S.card = 24 := by
    simp [S, Finset.card_image_of_injective _ hφ₀_inj, card_d4Shell_one]
  have hS_sub : (S : Set E4) ⊆ neighborSet ε P p := by
    intro q hq
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
    exact hnb r
  have hgap : ∀ q ∈ P, q ≠ p → dist p q ≤ 8 / 5 → q ∈ S :=
    neighborSet_eq_gap hε_lt (fun x hx => (hreg x hx).2) hp hS_sub hφ₀_mem
      (fun r => lt_trans (hφ₀_close r) (by linarith))
  have hS_eq_gap : ∀ q, q ∈ S ↔ q ∈ P ∧ q ≠ p ∧ dist p q ≤ 8 / 5 := by
    intro q
    constructor
    · intro hq
      have hm := hS_sub (Finset.mem_coe.mpr hq)
      have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact ⟨hm.1, hm.2.1, by linarith [hm.2.2]⟩
    · rintro ⟨hqP, hqne, hqd⟩; exact hgap q hqP hqne hqd
  have hS_eq_nb : (S : Set E4) = neighborSet ε P p := by
    ext q; constructor
    · intro hq; exact hS_sub hq
    · intro hq
      have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      exact Finset.mem_coe.mpr (hgap q hq.1 hq.2.1 (by linarith [hq.2.2]))
  have hφ₀_valid : ValidLabeling ε P p φ₀ :=
    validLabeling_of_close hε_lt (by linarith) (fun r => by
      have hm := hS_sub (Finset.mem_coe.mpr (hφ₀_mem r))
      exact ⟨hm.1, hm.2.1, by simpa [dist_eq_norm, norm_sub_rev] using hm.2.2⟩)
      hφ₀_inj hφ₀_close
  have hφ₀_range : Set.range φ₀ = (S : Set E4) := by
    ext q
    simp [S]
  have hvalid_approx : ∀ φ : d4Shell 1 → E4, ValidLabeling ε P p φ →
      Set.range φ = neighborSet ε P p ∧
      ∃ O : E4 ≃ₗᵢ[ℝ] E4, (∀ r : d4Shell 1, ‖(φ r - p) - O (r : E4)‖ < δ) ∧
        (ValidLabelingPos ε P p φ → (orthoToMatrix O).det = 1) := by
    intro φ hφ
    have hφ_sub : ∀ r : d4Shell 1, φ r ∈ S := fun r =>
      Finset.mem_coe.mp (hS_eq_nb ▸ ⟨(hφ.1 r).1, (hφ.1 r).2.1,
        by simpa [dist_eq_norm, norm_sub_rev] using (hφ.1 r).2.2⟩)
    have hφ_range : Set.range φ = neighborSet ε P p := by
      have himg : (Finset.univ.image φ) = S := Finset.eq_of_subset_of_card_le
        (fun q hq => by rcases Finset.mem_image.mp hq with ⟨r, _, rfl⟩; exact hφ_sub r)
        (by rw [Finset.card_image_of_injective _ hφ.2.1, Finset.card_univ, Fintype.card_coe,
          card_d4Shell_one, hS_card])
      rw [← hS_eq_nb, ← himg]; ext q; simp
    -- Since `Set.range φ = Set.range φ₀`, define `ψ : d4Shell 1 → d4Shell 1` with `φ₀ (ψ r) = φ r`!
    have hex_ψ : ∀ r : d4Shell 1, ∃ s : d4Shell 1, φ₀ s = φ r := fun r => by
      have : φ r ∈ Set.range φ₀ := by rw [hφ₀_range, hS_eq_nb, ← hφ_range]; exact Set.mem_range_self r
      exact this
    choose ψ hψ_eq using hex_ψ
    have hψ_inner : ∀ r s : d4Shell 1, ⟪(ψ r : E4), (ψ s : E4)⟫_ℝ = ⟪(r : E4), (s : E4)⟫_ℝ := by
      intro r s
      have h1 := hφ₀_valid.2.2 (ψ r) (ψ s)
      have h2 := hφ.2.2 r s
      rw [hψ_eq r, hψ_eq s] at h1
      have hdiff : |⟪(ψ r : E4), (ψ s : E4)⟫_ℝ - ⟪(r : E4), (s : E4)⟫_ℝ| ≤ 1 / 5 := by
        have htri := abs_sub_le ⟪(ψ r : E4), (ψ s : E4)⟫_ℝ ⟪φ r - p, φ s - p⟫_ℝ ⟪(r : E4), (s : E4)⟫_ℝ
        rw [abs_sub_comm ⟪(ψ r : E4), (ψ s : E4)⟫_ℝ ⟪φ r - p, φ s - p⟫_ℝ] at htri
        have h1' : |⟪φ r - p, φ s - p⟫_ℝ - ⟪(ψ r : E4), (ψ s : E4)⟫_ℝ| ≤ 1 / 10 := h1
        have h2' : |⟪φ r - p, φ s - p⟫_ℝ - ⟪(r : E4), (s : E4)⟫_ℝ| ≤ 1 / 10 := h2
        linarith
      rcases root_inner_int (ψ r).2 (ψ s).2 with ⟨k₁, hk₁⟩
      rcases root_inner_int r.2 s.2 with ⟨k₂, hk₂⟩
      rw [hk₁, hk₂] at hdiff ⊢
      have hlt : |(k₁ - k₂ : ℤ)| < 1 := by
        have : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by push_cast; linarith
        exact_mod_cast this
      rw [abs_lt] at hlt
      have hk_eq : k₁ = k₂ := by omega
      rw [hk_eq]
    rcases linearIsometry_of_root_isometry ψ hψ_inner with ⟨U, hU⟩
    let O : E4 ≃ₗᵢ[ℝ] E4 := U.trans O₀
    have hO_close : ∀ r : d4Shell 1, ‖(φ r - p) - O (r : E4)‖ < δ := fun r => by
      dsimp [O]; rw [hU r, ← hψ_eq r]; exact hφ₀_close (ψ r)
    refine ⟨hφ_range, O, hO_close, fun hpos => ?_⟩
    have hdet_c := labelingOrientDet_close (le_of_lt hδ_pos) hδ (fun r => le_of_lt (hO_close r))
    rcases (orthoToMatrix_orth O).2 with h1 | hm1
    · exact h1
    · exfalso; rw [hm1] at hdet_c; rw [abs_le] at hdet_c; linarith [hpos.2]
  -- Existence of a positively oriented labeling: either `φ₀` or `φ₀ ∘ rootRefl0`!
  have hex_pos : ∃ φ : d4Shell 1 → E4, ValidLabelingPos ε P p φ := by
    have hdet_c := labelingOrientDet_close (le_of_lt hδ_pos) hδ (fun r => le_of_lt (hφ₀_close r))
    rcases (orthoToMatrix_orth O₀).2 with h1 | hm1
    · refine ⟨φ₀, hφ₀_valid, ?_⟩
      rw [h1] at hdet_c; rw [abs_le] at hdet_c; linarith
    · let φ₁ : d4Shell 1 → E4 := fun r => φ₀ (rootRefl0 r)
      have hφ₁_valid : ValidLabeling ε P p φ₁ := by
        refine ⟨fun r => hφ₀_valid.1 (rootRefl0 r), fun r₁ r₂ h => ?_, fun r s => ?_⟩
        · have := hφ₀_valid.2.1 h
          have := congrArg rootRefl0 this
          simpa [rootRefl0_invol] using this
        · dsimp [φ₁]; rw [← rootRefl0_inner r s]; exact hφ₀_valid.2.2 (rootRefl0 r) (rootRefl0 s)
      -- `R₀ : E4 ≃ₗᵢ[ℝ] E4` reflecting coordinate 0 has `det = -1`, so `O₀ ∘ R₀` has `det = +1`!
      let R₀_lin : E4 →ₗ[ℝ] E4 :=
        (Matrix.diagonal (![(-1 : ℝ), 1, 1, 1])).toEuclideanLin
      have hR₀_apply : ∀ x : E4, ∀ i : Fin 4, (R₀_lin x) i = if i = 0 then -x 0 else x i := by
        intro x i
        change (Matrix.diagonal (![(-1 : ℝ), 1, 1, 1]) *ᵥ x.ofLp) i = _
        rw [Matrix.mulVec_diagonal]
        fin_cases i <;> simp
      have hR₀_norm : ∀ x : E4, ‖R₀_lin x‖ = ‖x‖ := fun x => by
        have hsq : ‖R₀_lin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hR₀_apply x i]; fin_cases i <;> simp
        nlinarith [norm_nonneg (R₀_lin x), norm_nonneg x]
      let R₀_li : E4 →ₗᵢ[ℝ] E4 := ⟨R₀_lin, hR₀_norm⟩
      let R₀ : E4 ≃ₗᵢ[ℝ] E4 := R₀_li.toLinearIsometryEquiv rfl
      let O₁ : E4 ≃ₗᵢ[ℝ] E4 := R₀.trans O₀
      have hR₀_root : ∀ r : d4Shell 1, R₀ (r : E4) = (rootRefl0 r : E4) := fun r => by
        ext i; exact hR₀_apply (r : E4) i
      have hφ₁_close : ∀ r : d4Shell 1, ‖(φ₁ r - p) - O₁ (r : E4)‖ < δ := fun r => by
        dsimp [φ₁, O₁]; rw [hR₀_root r]; exact hφ₀_close (rootRefl0 r)
      have hO₁_mat : orthoToMatrix O₁ = orthoToMatrix O₀ * Matrix.diagonal ![(-1 : ℝ), 1, 1, 1] := by
        ext r c
        have h1 : (orthoToMatrix O₁) r c = (O₀ (R₀ (EuclideanSpace.single c 1))) r := rfl
        have h2 : (orthoToMatrix O₀ * Matrix.diagonal ![(-1 : ℝ), 1, 1, 1]) r c =
            ((orthoToMatrix O₀).toEuclideanLin (R₀_lin (EuclideanSpace.single c 1))) r := by
          rw [Matrix.mul_diagonal, toEuclideanLin_apply_coord]
          rw [Finset.sum_eq_single c]
          · rw [hR₀_apply]; fin_cases c <;> simp [e4Single_apply]
          · intro k _ hkc
            rw [hR₀_apply]
            by_cases hk0 : k = 0
            · subst hk0; simp [e4Single_apply, hkc]
            · simp [hk0, e4Single_apply, hkc]
          · intro h; exact absurd (Finset.mem_univ c) h
        rw [h1, h2, orthoToMatrix_apply]; rfl
      have hO₁_det : (orthoToMatrix O₁).det = 1 := by
        rw [hO₁_mat, Matrix.det_mul, hm1, Matrix.det_diagonal]
        simp [Fin.prod_univ_four]
      have hdet₁ := labelingOrientDet_close (le_of_lt hδ_pos) hδ (fun r => le_of_lt (hφ₁_close r))
      rw [hO₁_det] at hdet₁; rw [abs_le] at hdet₁
      exact ⟨φ₁, hφ₁_valid, by linarith⟩
  exact ⟨⟨S, hS_card, hS_eq_gap, hS_eq_nb⟩, hex_pos, hvalid_approx⟩

/-- Every root `r ∈ d4Shell 1` has 2 nonzero `±1` coordinates and 2 zero coordinates. -/
private theorem root_coords_decomp {r : E4} (hr : r ∈ d4Shell 1) :
    ∃ (i j k l : Fin 4) (si sj : ℝ),
      i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      (si = 1 ∨ si = -1) ∧ (sj = 1 ∨ sj = -1) ∧
      ∀ m : Fin 4, r m = if m = i then si else if m = j then sj else 0 := by
  rcases (mem_d4Shell_iff (m := 1)).mp hr with ⟨⟨z, hz, _⟩, hsq⟩
  have hsq_z : ∑ m : Fin 4, z m ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq] at hsq
    have : ((∑ m : Fin 4, z m ^ 2 : ℤ) : ℝ) = 2 := by
      push_cast; simpa [hz, Real.norm_eq_abs, sq_abs] using hsq
    exact_mod_cast this
  have hzm : ∀ m : Fin 4, z m = -1 ∨ z m = 0 ∨ z m = 1 := by
    intro m
    have hle : z m ^ 2 ≤ 2 := by
      have := Finset.single_le_sum (f := fun t => z t ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ m)
      omega
    have : -1 ≤ z m ∧ z m ≤ 1 := by constructor <;> nlinarith
    omega
  rw [Fin.sum_univ_four] at hsq_z
  rcases hzm 0 with h0 | h0 | h0 <;> rcases hzm 1 with h1 | h1 | h1 <;>
    rcases hzm 2 with h2 | h2 | h2 <;> rcases hzm 3 with h3 | h3 | h3
  all_goals first
    | (exfalso; rw [h0, h1, h2, h3] at hsq_z; omega)
    | (have _ : z 0 ≠ 0 ∧ z 1 ≠ 0 := by omega
       refine ⟨0, 1, 2, 3, (z 0 : ℝ), (z 1 : ℝ), by decide, by decide, by decide, by decide, by decide, by decide,
        by rw [h0]; norm_num, by rw [h1]; norm_num,
        fun m => by fin_cases m <;> simp [hz, h0, h1, h2, h3] <;> norm_num⟩)
    | (have _ : z 0 ≠ 0 ∧ z 2 ≠ 0 := by omega
       refine ⟨0, 2, 1, 3, (z 0 : ℝ), (z 2 : ℝ), by decide, by decide, by decide, by decide, by decide, by decide,
        by rw [h0]; norm_num, by rw [h2]; norm_num,
        fun m => by fin_cases m <;> simp [hz, h0, h1, h2, h3] <;> norm_num⟩)
    | (have _ : z 0 ≠ 0 ∧ z 3 ≠ 0 := by omega
       refine ⟨0, 3, 1, 2, (z 0 : ℝ), (z 3 : ℝ), by decide, by decide, by decide, by decide, by decide, by decide,
        by rw [h0]; norm_num, by rw [h3]; norm_num,
        fun m => by fin_cases m <;> simp [hz, h0, h1, h2, h3] <;> norm_num⟩)
    | (have _ : z 1 ≠ 0 ∧ z 2 ≠ 0 := by omega
       refine ⟨1, 2, 0, 3, (z 1 : ℝ), (z 2 : ℝ), by decide, by decide, by decide, by decide, by decide, by decide,
        by rw [h1]; norm_num, by rw [h2]; norm_num,
        fun m => by fin_cases m <;> simp [hz, h0, h1, h2, h3] <;> norm_num⟩)
    | (have _ : z 1 ≠ 0 ∧ z 3 ≠ 0 := by omega
       refine ⟨1, 3, 0, 2, (z 1 : ℝ), (z 3 : ℝ), by decide, by decide, by decide, by decide, by decide, by decide,
        by rw [h1]; norm_num, by rw [h3]; norm_num,
        fun m => by fin_cases m <;> simp [hz, h0, h1, h2, h3] <;> norm_num⟩)
    | (have _ : z 2 ≠ 0 ∧ z 3 ≠ 0 := by omega
       refine ⟨2, 3, 0, 1, (z 2 : ℝ), (z 3 : ℝ), by decide, by decide, by decide, by decide, by decide, by decide,
        by rw [h2]; norm_num, by rw [h3]; norm_num,
        fun m => by fin_cases m <;> simp [hz, h0, h1, h2, h3] <;> norm_num⟩)

/-- Canonical aligned frame transport along root `r` from `p` to `q = φ r`. -/
private theorem exists_unique_transportStep {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {p : E4} (hp : p ∈ P)
    {φ : d4Shell 1 → E4} (hφ : ValidLabeling ε P p φ) (r : d4Shell 1) :
    ∃! φ' : d4Shell 1 → E4,
      ValidLabeling ε P (φ r) φ' ∧
      φ' ⟨-r.1, root_neg_mem r.2⟩ = p ∧
      ∀ (s : d4Shell 1) (hsr : (s : E4) - (r : E4) ∈ d4Shell 1),
        φ' ⟨(s : E4) - (r : E4), hsr⟩ = φ s := by
  have hε_lt : ε < 1 / 10 := lt_of_le_of_lt hε ks.hε₀_lt
  set q := φ r
  have hqP : q ∈ P := (hφ.1 r).1
  obtain ⟨_, _, hφ_star⟩ := regular_star_properties hδ_pos hδ ks hε hreg hp
  obtain ⟨_, O_p, hO_p_close, _⟩ := hφ_star φ hφ
  obtain ⟨⟨S_q, hSq_card, hSq_gap, hSq_nb⟩, ⟨ψ₀, hψ₀_pos⟩, hq_star⟩ :=
    regular_star_properties hδ_pos hδ ks hε hreg hqP
  have hψ₀ : ValidLabeling ε P q ψ₀ := hψ₀_pos.1
  obtain ⟨hψ₀_range, O_q, hO_q_close, _⟩ := hq_star ψ₀ hψ₀
  -- Define the target map on `T(r) = {-r} ∪ {s - r | s - r ∈ d4Shell 1}`
  have htarget_in_Sq : ∀ u : d4Shell 1,
      (u.1 = -r.1 ∨ ∃ s : d4Shell 1, (s : E4) - (r : E4) = u.1) →
      ∃ y ∈ neighborSet ε P q,
        (u.1 = -r.1 → y = p) ∧
        (∀ s : d4Shell 1, (s : E4) - (r : E4) = u.1 → y = φ s) ∧
        ‖(y - q) - O_p (u : E4)‖ < 2 * δ := by
    intro u hu
    rcases hu with hneg | ⟨s, hs⟩
    · refine ⟨p, ⟨hp, (hφ.1 r).2.1.symm, by simpa [dist_eq_norm] using (hφ.1 r).2.2⟩,
        fun _ => rfl, fun s hs => ?_, ?_⟩
      · exfalso
        have h0 : (s : E4) = 0 := by
          have := congrArg (· + (r : E4)) (hs.trans hneg); simpa using this
        have hsq := root_norm_sq s.2; rw [h0, norm_zero] at hsq; norm_num at hsq
      · rw [hneg, map_neg, show p - q - -O_p r.1 = -((φ r - p) - O_p r.1) by abel, norm_neg]
        linarith [hO_p_close r]
    · have hne_q : φ s ≠ q := fun h => by
        have hsr_eq : s = r := hφ.2.1 h
        rw [hsr_eq, sub_self] at hs
        have hsq := root_norm_sq u.2; rw [← hs, norm_zero] at hsq; norm_num at hsq
      have hclose_u : ‖(φ s - q) - O_p (u : E4)‖ < 2 * δ := by
        have hsub : (φ s - q) - O_p (u : E4) =
            ((φ s - p) - O_p (s : E4)) - ((φ r - p) - O_p (r : E4)) := by
          rw [← hs, map_sub]; dsimp [q]; abel
        rw [hsub]
        calc ‖((φ s - p) - O_p (s : E4)) - ((φ r - p) - O_p (r : E4))‖
            ≤ ‖(φ s - p) - O_p (s : E4)‖ + ‖(φ r - p) - O_p (r : E4)‖ := norm_sub_le _ _
          _ < δ + δ := add_lt_add (hO_p_close s) (hO_p_close r)
          _ = 2 * δ := by ring
      have hdist_le : dist q (φ s) ≤ 8 / 5 := by
        rw [dist_eq_norm, norm_sub_rev]
        have htri : ‖φ s - q‖ ≤ ‖(φ s - q) - O_p (u : E4)‖ + ‖O_p (u : E4)‖ := by
          simpa [sub_add_cancel] using norm_add_le ((φ s - q) - O_p (u : E4)) (O_p (u : E4))
        have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        rw [O_p.norm_map, root_norm u.2] at htri; linarith
      have hmem_nb : φ s ∈ neighborSet ε P q := by
        rw [← hSq_nb, Finset.mem_coe, hSq_gap]
        exact ⟨(hφ.1 s).1, hne_q, hdist_le⟩
      refine ⟨φ s, hmem_nb, fun hneg => ?_, fun s' hs' => ?_, hclose_u⟩
      · exfalso
        have h0 : (s : E4) = 0 := by
          have := congrArg (· + (r : E4)) (hs.trans hneg); simpa using this
        have hsq := root_norm_sq s.2; rw [h0, norm_zero] at hsq; norm_num at hsq
      · have hs_eq : s' = s := Subtype.ext (by
          have := congrArg (· + (r : E4)) (hs'.trans hs.symm); simpa using this)
        rw [hs_eq]
  -- Extract the 5 generating roots `u₁, u₂, u₃, u₄, u₅ ∈ T(r)` using `root_coords_decomp`!
  rcases root_coords_decomp r.2 with ⟨i, j, k, l, si, sj, hij, hik, hil, hjk, hjl, hkl, hsi, hsj, hr_eq⟩
  let u1 : d4Shell 1 := ⟨-r.1, root_neg_mem r.2⟩
  let u2 : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = j then -sj else if m = k then 1 else 0,
    mkRoot2_mem hjk (by rcases hsj with rfl | rfl <;> simp) (Or.inl rfl)⟩
  let u3 : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = j then -sj else if m = k then -1 else 0,
    mkRoot2_mem hjk (by rcases hsj with rfl | rfl <;> simp) (Or.inr rfl)⟩
  let u4 : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = j then -sj else if m = l then 1 else 0,
    mkRoot2_mem hjl (by rcases hsj with rfl | rfl <;> simp) (Or.inl rfl)⟩
  let u5 : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = i then -si else if m = k then 1 else 0,
    mkRoot2_mem hik (by rcases hsi with rfl | rfl <;> simp) (Or.inl rfl)⟩
  have hu_in_T : ∀ u ∈ ({u1, u2, u3, u4, u5} : Finset (d4Shell 1)),
      u.1 = -r.1 ∨ ∃ s : d4Shell 1, (s : E4) - (r : E4) = u.1 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · right
      refine ⟨⟨WithLp.toLp 2 fun m => if m = i then si else if m = k then 1 else 0,
        mkRoot2_mem hik hsi (Or.inl rfl)⟩, ?_⟩
      ext m; simp only [PiLp.sub_apply, hr_eq, u2]
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
        rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
    · right
      refine ⟨⟨WithLp.toLp 2 fun m => if m = i then si else if m = k then -1 else 0,
        mkRoot2_mem hik hsi (Or.inr rfl)⟩, ?_⟩
      ext m; simp only [PiLp.sub_apply, hr_eq, u3]
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
        rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
    · right
      refine ⟨⟨WithLp.toLp 2 fun m => if m = i then si else if m = l then 1 else 0,
        mkRoot2_mem hil hsi (Or.inl rfl)⟩, ?_⟩
      ext m; simp only [PiLp.sub_apply, hr_eq, u4]
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
        rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
    · right
      refine ⟨⟨WithLp.toLp 2 fun m => if m = j then sj else if m = k then 1 else 0,
        mkRoot2_mem hjk hsj (Or.inl rfl)⟩, ?_⟩
      ext m; simp only [PiLp.sub_apply, hr_eq, u5]
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
        rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
  -- Helper: any vector orthogonal to `u1, u2, u3, u4` is `0`!
  have hspan_orth : ∀ z : E4,
      ⟪z, u1.1⟫_ℝ = 0 → ⟪z, u2.1⟫_ℝ = 0 → ⟪z, u3.1⟫_ℝ = 0 → ⟪z, u4.1⟫_ℝ = 0 → z = 0 := by
    intro z h1 h2 h3 h4
    have h1' : -si * z i + -sj * z j = 0 := by
      have hu1 : u1.1 = WithLp.toLp 2 fun m => if m = i then -si else if m = j then -sj else 0 := by
        ext m; simp only [u1, PiLp.neg_apply, hr_eq]; split_ifs <;> simp
      rw [hu1, inner_mkRoot2 z hij] at h1; exact h1
    have h2' : -sj * z j + 1 * z k = 0 := by rw [inner_mkRoot2 z hjk] at h2; exact h2
    have h3' : -sj * z j + -1 * z k = 0 := by rw [inner_mkRoot2 z hjk] at h3; exact h3
    have h4' : -sj * z j + 1 * z l = 0 := by rw [inner_mkRoot2 z hjl] at h4; exact h4
    have hzj : z j = 0 := by rcases hsj with rfl | rfl <;> linarith
    have hzk : z k = 0 := by linarith
    have hzl : z l = 0 := by linarith
    have hzi : z i = 0 := by rcases hsi with rfl | rfl <;> linarith
    ext m
    rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
      rw [hm] <;> assumption
  -- Pull back `T(r)` via `ψ₀⁻¹` into `d4Shell 1`!
  have hpull : ∀ u : d4Shell 1,
      (u.1 = -r.1 ∨ ∃ s : d4Shell 1, (s : E4) - (r : E4) = u.1) →
      ∃ α : d4Shell 1,
        (u.1 = -r.1 → ψ₀ α = p) ∧
        (∀ s : d4Shell 1, (s : E4) - (r : E4) = u.1 → ψ₀ α = φ s) ∧
        ‖(ψ₀ α - q) - O_p (u : E4)‖ < 2 * δ := by
    intro u hu
    rcases htarget_in_Sq u hu with ⟨y, hy_nb, hy_neg, hy_s, hy_close⟩
    have hy_rng : y ∈ Set.range ψ₀ := hψ₀_range.symm ▸ hy_nb
    rcases hy_rng with ⟨α, rfl⟩
    exact ⟨α, hy_neg, hy_s, hy_close⟩
  -- For any two elements of `T(r)` with pullbacks `α, β`, `⟪α, β⟫ = ⟪u, v⟫`!
  have hpull_inner : ∀ (u v α β : d4Shell 1),
      ‖(ψ₀ α - q) - O_p (u : E4)‖ < 2 * δ → ‖(ψ₀ β - q) - O_p (v : E4)‖ < 2 * δ →
      ⟪(α : E4), (β : E4)⟫_ℝ = ⟪(u : E4), (v : E4)⟫_ℝ := by
    intro u v α β hα hβ
    have h1 := hψ₀.2.2 α β
    have h2 : |⟪ψ₀ α - q, ψ₀ β - q⟫_ℝ - ⟪(u : E4), (v : E4)⟫_ℝ| ≤ 1 / 5 := by
      have heq : ⟪ψ₀ α - q, ψ₀ β - q⟫_ℝ - ⟪(u : E4), (v : E4)⟫_ℝ =
          ⟪(ψ₀ α - q) - O_p u.1, ψ₀ β - q⟫_ℝ + ⟪O_p u.1, (ψ₀ β - q) - O_p v.1⟫_ℝ := by
        rw [inner_sub_left (ψ₀ α - q) (O_p u.1) (ψ₀ β - q),
          inner_sub_right (O_p u.1) (ψ₀ β - q) (O_p v.1), O_p.inner_map_map]; ring
      rw [heq]
      have hs2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hnu : ‖O_p u.1‖ = Real.sqrt 2 := by rw [O_p.norm_map, root_norm u.2]
      have hnb : ‖ψ₀ β - q‖ ≤ Real.sqrt 2 + ε := (hψ₀.1 β).2.2
      calc |⟪(ψ₀ α - q) - O_p u.1, ψ₀ β - q⟫_ℝ + ⟪O_p u.1, (ψ₀ β - q) - O_p v.1⟫_ℝ|
          ≤ ‖(ψ₀ α - q) - O_p u.1‖ * ‖ψ₀ β - q‖ + ‖O_p u.1‖ * ‖(ψ₀ β - q) - O_p v.1‖ :=
            le_trans (abs_add_le _ _) (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
        _ ≤ (2 * δ) * (Real.sqrt 2 + ε) + Real.sqrt 2 * (2 * δ) := by
            rw [hnu]; nlinarith [norm_nonneg (ψ₀ β - q), norm_nonneg ((ψ₀ α - q) - O_p u.1), Real.sqrt_nonneg 2]
        _ ≤ 1 / 5 := by nlinarith [Real.sqrt_nonneg 2]
    have hdiff : |⟪(α : E4), (β : E4)⟫_ℝ - ⟪(u : E4), (v : E4)⟫_ℝ| < 1 := by
      have htri := abs_sub_le ⟪(α : E4), (β : E4)⟫_ℝ ⟪ψ₀ α - q, ψ₀ β - q⟫_ℝ ⟪(u : E4), (v : E4)⟫_ℝ
      rw [abs_sub_comm ⟪(α : E4), (β : E4)⟫_ℝ ⟪ψ₀ α - q, ψ₀ β - q⟫_ℝ] at htri
      have h1' : |⟪ψ₀ α - q, ψ₀ β - q⟫_ℝ - ⟪(α : E4), (β : E4)⟫_ℝ| ≤ 1 / 10 := h1
      linarith
    rcases root_inner_int α.2 β.2 with ⟨k₁, hk₁⟩
    rcases root_inner_int u.2 v.2 with ⟨k₂, hk₂⟩
    rw [hk₁, hk₂] at hdiff ⊢
    have hlt : |(k₁ - k₂ : ℤ)| < 1 := by
      have : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by push_cast; exact hdiff
      exact_mod_cast this
    rw [abs_lt] at hlt
    have : k₁ = k₂ := by omega
    rw [this]
  -- Pick pullbacks `a1..a5` of `u1..u5`
  rcases hpull u1 (hu_in_T u1 (by simp)) with ⟨a1, ha1_neg, ha1_s, ha1_c⟩
  rcases hpull u2 (hu_in_T u2 (by simp)) with ⟨a2, ha2_neg, ha2_s, ha2_c⟩
  rcases hpull u3 (hu_in_T u3 (by simp)) with ⟨a3, ha3_neg, ha3_s, ha3_c⟩
  rcases hpull u4 (hu_in_T u4 (by simp)) with ⟨a4, ha4_neg, ha4_s, ha4_c⟩
  rcases hpull u5 (hu_in_T u5 (by simp)) with ⟨a5, ha5_neg, ha5_s, ha5_c⟩
  -- Build linear isometry `M : E4 →ₗ[ℝ] E4` sending `u1,u2,u3,u4 ↦ a1,a2,a3,a4`!
  let uVec : Fin 4 → E4 := ![u1.1, u2.1, u3.1, u4.1]
  let aVec : Fin 4 → E4 := ![a1.1, a2.1, a3.1, a4.1]
  have hu_linind : LinearIndependent ℝ uVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- `c 0 • u1 + c 1 • u2 + c 2 • u3 + c 3 • u4 = 0`: check coordinates `i, j, k, l`!
    have hci : c 0 * (-si) = 0 := by
      have := congrFun (congrArg WithLp.ofLp hc) i
      simp only [Fin.sum_univ_four, uVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        u1, u2, u3, u4, PiLp.neg_apply, hr_eq, hij, hik, hil, ite_true, ite_false] at this
      linarith
    have hc0 : c 0 = 0 := by rcases hsi with rfl | rfl <;> linarith
    have hcl : c 3 * 1 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hc) l
      simp only [Fin.sum_univ_four, uVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        u1, u2, u3, u4, PiLp.neg_apply, hr_eq, hil.symm, hjl.symm, hkl.symm, ite_true, ite_false] at this
      linarith
    have hc3 : c 3 = 0 := by linarith
    have hcj : (c 1 + c 2) * (-sj) = 0 := by
      have := congrFun (congrArg WithLp.ofLp hc) j
      simp only [Fin.sum_univ_four, uVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        u1, u2, u3, u4, PiLp.neg_apply, hr_eq, hij.symm, hjk, hjl, ite_true, ite_false, hc0, hc3] at this
      linarith
    have hck : c 1 - c 2 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hc) k
      simp only [Fin.sum_univ_four, uVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        u1, u2, u3, u4, PiLp.neg_apply, hr_eq, hik.symm, hjk.symm, hkl, ite_true, ite_false, hc0, hc3] at this
      linarith
    have hc12 : c 1 = 0 ∧ c 2 = 0 := by rcases hsj with rfl | rfl <;> constructor <;> linarith
    intro m; fin_cases m <;> [exact hc0; exact hc12.1; exact hc12.2; exact hc3]
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by simp [finrank_euclideanSpace]
  let B : Module.Basis (Fin 4) ℝ E4 := basisOfLinearIndependentOfCardEqFinrank hu_linind hcard
  let M : E4 →ₗ[ℝ] E4 := B.constr ℝ aVec
  have hM_basis : ∀ m : Fin 4, M (uVec m) = aVec m := fun m => by
    have hBm : B m = uVec m := by simp [B]
    rw [← hBm]; exact B.constr_basis ℝ _ m
  have hM_u1 : M u1.1 = a1.1 := hM_basis 0
  have hM_u2 : M u2.1 = a2.1 := hM_basis 1
  have hM_u3 : M u3.1 = a3.1 := hM_basis 2
  have hM_u4 : M u4.1 = a4.1 := hM_basis 3
  have hM_inner : ∀ x y : E4, ⟪M x, M y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have hx : x = ∑ m : Fin 4, B.repr x m • uVec m := by simpa [B] using (B.sum_repr x).symm
    have hy : y = ∑ n : Fin 4, B.repr y n • uVec n := by simpa [B] using (B.sum_repr y).symm
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    simp only [map_sum, map_smul, hM_basis, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    fin_cases m <;> fin_cases n
    · exact hpull_inner u1 u1 a1 a1 ha1_c ha1_c
    · exact hpull_inner u1 u2 a1 a2 ha1_c ha2_c
    · exact hpull_inner u1 u3 a1 a3 ha1_c ha3_c
    · exact hpull_inner u1 u4 a1 a4 ha1_c ha4_c
    · exact hpull_inner u2 u1 a2 a1 ha2_c ha1_c
    · exact hpull_inner u2 u2 a2 a2 ha2_c ha2_c
    · exact hpull_inner u2 u3 a2 a3 ha2_c ha3_c
    · exact hpull_inner u2 u4 a2 a4 ha2_c ha4_c
    · exact hpull_inner u3 u1 a3 a1 ha3_c ha1_c
    · exact hpull_inner u3 u2 a3 a2 ha3_c ha2_c
    · exact hpull_inner u3 u3 a3 a3 ha3_c ha3_c
    · exact hpull_inner u3 u4 a3 a4 ha3_c ha4_c
    · exact hpull_inner u4 u1 a4 a1 ha4_c ha1_c
    · exact hpull_inner u4 u2 a4 a2 ha4_c ha2_c
    · exact hpull_inner u4 u3 a4 a3 ha4_c ha3_c
    · exact hpull_inner u4 u4 a4 a4 ha4_c ha4_c
  have hM_norm : ∀ x : E4, ‖M x‖ = ‖x‖ := fun x => by
    have hsq : ‖M x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hM_inner]
    nlinarith [norm_nonneg (M x), norm_nonneg x]
  let M_li : E4 →ₗᵢ[ℝ] E4 := ⟨M, hM_norm⟩
  let M_iso : E4 ≃ₗᵢ[ℝ] E4 := M_li.toLinearIsometryEquiv rfl
  -- `M u = α` for EVERY `u ∈ T(r)` (including `u5`), because `M u - α ⊥ M(u1..u4)`!
  have hM_T : ∀ (u α : d4Shell 1), ‖(ψ₀ α - q) - O_p u.1‖ < 2 * δ → M u.1 = α.1 := by
    intro u α hαc
    have h1 : ⟪M u.1 - α.1, M u1.1⟫_ℝ = 0 := by
      rw [inner_sub_left, hM_inner, hM_u1, hpull_inner u u1 α a1 hαc ha1_c, sub_self]
    have h2 : ⟪M u.1 - α.1, M u2.1⟫_ℝ = 0 := by
      rw [inner_sub_left, hM_inner, hM_u2, hpull_inner u u2 α a2 hαc ha2_c, sub_self]
    have h3 : ⟪M u.1 - α.1, M u3.1⟫_ℝ = 0 := by
      rw [inner_sub_left, hM_inner, hM_u3, hpull_inner u u3 α a3 hαc ha3_c, sub_self]
    have h4 : ⟪M u.1 - α.1, M u4.1⟫_ℝ = 0 := by
      rw [inner_sub_left, hM_inner, hM_u4, hpull_inner u u4 α a4 hαc ha4_c, sub_self]
    have hM_iso_apply : ∀ x : E4, M_iso x = M x := fun _ => rfl
    have hpre : M_iso.symm (M u.1 - α.1) = 0 := hspan_orth _
      (by have := (M_iso.inner_map_map (M_iso.symm (M u.1 - α.1)) u1.1).symm; rwa [M_iso.apply_symm_apply, hM_iso_apply, h1] at this)
      (by have := (M_iso.inner_map_map (M_iso.symm (M u.1 - α.1)) u2.1).symm; rwa [M_iso.apply_symm_apply, hM_iso_apply, h2] at this)
      (by have := (M_iso.inner_map_map (M_iso.symm (M u.1 - α.1)) u3.1).symm; rwa [M_iso.apply_symm_apply, hM_iso_apply, h3] at this)
      (by have := (M_iso.inner_map_map (M_iso.symm (M u.1 - α.1)) u4.1).symm; rwa [M_iso.apply_symm_apply, hM_iso_apply, h4] at this)
    have := congrArg M_iso hpre
    simpa [sub_eq_zero] using this
  have hM_u5 : M u5.1 = a5.1 := hM_T u5 a5 ha5_c
  -- `M` maps `D4` into `D4` because every `v ∈ D4` is an integer linear combination of `u1, u2, u3, u4, u5`!
  have hM_D4 : ∀ v ∈ D4, M v ∈ D4 := by
    intro v hv
    rcases hv with ⟨z, hz, ⟨m, hm⟩⟩
    let szi : ℤ := if si = 1 then 1 else -1
    let szj : ℤ := if sj = 1 then 1 else -1
    have hszi : (szi : ℝ) = si := by rcases hsi with rfl | rfl <;> dsimp [szi] <;> norm_num
    have hszj : (szj : ℝ) = sj := by rcases hsj with rfl | rfl <;> dsimp [szj] <;> norm_num
    let a : ℤ := szi * z i
    let b : ℤ := szj * z j
    let c : ℤ := z k
    let d : ℤ := z l
    have hpar : Even (a + b + c + d) := by
      have hsum_all : z i + z j + z k + z l = 2 * m := by
        have hperm : ∑ t : Fin 4, z t = z i + z j + z k + z l := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩)]
          have hlast : (((Finset.univ : Finset (Fin 4)).erase i).erase j).erase k = {l} :=
            fin4_erase3_eq hij hik hil hjk hjl hkl
          rw [hlast, Finset.sum_singleton]; ring
        omega
      have hdiff_ev : Even ((a + b + c + d) - (z i + z j + z k + z l)) := by
        have h1 : (a + b + c + d) - (z i + z j + z k + z l) = (szi - 1) * z i + (szj - 1) * z j := by
          dsimp [a, b, c, d]; ring
        rw [h1]
        have he1 : Even (szi - 1) := by
          rcases hsi with rfl | rfl
          · exact ⟨0, by dsimp [szi]; norm_num⟩
          · exact ⟨-1, by dsimp [szi]; norm_num⟩
        have he2 : Even (szj - 1) := by
          rcases hsj with rfl | rfl
          · exact ⟨0, by dsimp [szj]; norm_num⟩
          · exact ⟨-1, by dsimp [szj]; norm_num⟩
        exact (he1.mul_right _).add (he2.mul_right _)
      rcases hdiff_ev with ⟨q', hq'⟩
      exact ⟨m + q', by omega⟩
    rcases hpar with ⟨q', hq'⟩
    let c4 : ℤ := d
    let c3 : ℤ := c - d
    let c2 : ℤ := q' - c
    let c1 : ℤ := a - c2
    -- Check `v = c1 • (u2 - u5) + c2 • (-u1) + c3 • (-u3) + c4 • (u4 - u3)`!
    have hv_eq : v = (c1 : ℝ) • (u2.1 - u5.1) + (c2 : ℝ) • (-u1.1) +
        (c3 : ℝ) • (-u3.1) + (c4 : ℝ) • (u4.1 - u3.1) := by
      have hbc : -c1 + c2 + c3 = b := by dsimp [c1, c2, c3, c4]; omega
      have hsi2 : si * si = 1 := by rcases hsi with rfl | rfl <;> norm_num
      have hsj2 : sj * sj = 1 := by rcases hsj with rfl | rfl <;> norm_num
      ext t
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := t) with ht | ht | ht | ht
      · rw [ht]; simp only [hz i, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul, u1, u2, u3, u4, u5, hr_eq, hij, hik, hil, ite_true, ite_false]
        have ha_r : (c1 : ℝ) + (c2 : ℝ) = si * (z i : ℝ) := by
          have : (c1 : ℝ) + (c2 : ℝ) = (a : ℝ) := by exact_mod_cast (by dsimp [c1]; omega : c1 + c2 = a)
          rw [this]; dsimp [a]; push_cast; rw [hszi]
        calc (z i : ℝ) = si * (si * (z i : ℝ)) := by rw [← mul_assoc, hsi2, one_mul]
          _ = si * ((c1 : ℝ) + (c2 : ℝ)) := by rw [ha_r]
          _ = _ := by ring
      · rw [ht]; simp only [hz j, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul, u1, u2, u3, u4, u5, hr_eq, hij.symm, hjk, hjl, ite_true, ite_false]
        have hb_r : -(c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ) = sj * (z j : ℝ) := by
          have : -(c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ) = (b : ℝ) := by exact_mod_cast hbc
          rw [this]; dsimp [b]; push_cast; rw [hszj]
        calc (z j : ℝ) = sj * (sj * (z j : ℝ)) := by rw [← mul_assoc, hsj2, one_mul]
          _ = sj * (-(c1 : ℝ) + (c2 : ℝ) + (c3 : ℝ)) := by rw [hb_r]
          _ = _ := by ring
      · rw [ht]; simp only [hz k, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul, u1, u2, u3, u4, u5, hr_eq, hik.symm, hjk.symm, hkl, ite_true, ite_false]
        have hc_r : (c3 : ℝ) + (c4 : ℝ) = (z k : ℝ) := by
          exact_mod_cast (by dsimp [c3, c4, c, d]; omega : c3 + c4 = z k)
        linarith
      · rw [ht]; simp only [hz l, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul, u1, u2, u3, u4, u5, hr_eq, hil.symm, hjl.symm, hkl.symm, ite_true, ite_false]
        dsimp [c4, d]; ring
    rw [hv_eq]
    simp only [map_add, map_sub, map_smul, map_neg, hM_u1, hM_u2, hM_u3, hM_u4, hM_u5]
    have hD4_zsmul : ∀ (n : ℤ) {w : E4}, w ∈ D4 → (n : ℝ) • w ∈ D4 := fun n {w} ⟨zw, hzw, hew⟩ =>
      ⟨fun t => n * zw t, fun t => by simp [hzw t], by rw [← Finset.mul_sum]; exact hew.mul_left n⟩
    have hD4_neg : ∀ {w : E4}, w ∈ D4 → -w ∈ D4 := fun {w} ⟨zw, hzw, hew⟩ =>
      ⟨fun t => -zw t, fun t => by simp [hzw t], by rw [Finset.sum_neg_distrib]; exact hew.neg⟩
    have ha1D : a1.1 ∈ D4 := ((mem_d4Shell_iff (m := 1)).mp a1.2).1
    have ha2D : a2.1 ∈ D4 := ((mem_d4Shell_iff (m := 1)).mp a2.2).1
    have ha3D : a3.1 ∈ D4 := ((mem_d4Shell_iff (m := 1)).mp a3.2).1
    have ha4D : a4.1 ∈ D4 := ((mem_d4Shell_iff (m := 1)).mp a4.2).1
    have ha5D : a5.1 ∈ D4 := ((mem_d4Shell_iff (m := 1)).mp a5.2).1
    exact d4_add_mem_s2 (d4_add_mem_s2 (d4_add_mem_s2
      (hD4_zsmul c1 (d4_sub_mem_s2 ha2D ha5D))
      (hD4_zsmul c2 (hD4_neg ha1D)))
      (hD4_zsmul c3 (hD4_neg ha3D)))
      (hD4_zsmul c4 (d4_sub_mem_s2 ha4D ha3D))
  -- Therefore `M` maps `d4Shell 1` into `d4Shell 1`!
  let M_root : d4Shell 1 → d4Shell 1 := fun t => ⟨M t.1, by
    rw [mem_d4Shell_iff]
    exact ⟨hM_D4 t.1 ((mem_d4Shell_iff (m := 1)).mp t.2).1, by rw [hM_norm t.1, root_norm_sq t.2]; norm_num⟩⟩
  let φ' : d4Shell 1 → E4 := fun t => ψ₀ (M_root t)
  have hφ'_valid : ValidLabeling ε P q φ' := by
    refine ⟨fun t => hψ₀.1 (M_root t), fun t₁ t₂ h => ?_, fun t₁ t₂ => ?_⟩
    · have hM_eq : M_root t₁ = M_root t₂ := hψ₀.2.1 h
      have hval : M_li t₁.1 = M_li t₂.1 := congrArg Subtype.val hM_eq
      exact Subtype.ext (M_li.injective hval)
    · dsimp [φ']; have := hψ₀.2.2 (M_root t₁) (M_root t₂)
      simpa [M_root, hM_inner] using this
  have hφ'_neg : φ' ⟨-r.1, root_neg_mem r.2⟩ = p := by
    dsimp only [φ']
    have h1 : M_root ⟨-r.1, root_neg_mem r.2⟩ = a1 := Subtype.ext hM_u1
    rw [h1]; exact ha1_neg rfl
  have hφ'_s : ∀ (s : d4Shell 1) (hsr : (s : E4) - (r : E4) ∈ d4Shell 1),
      φ' ⟨(s : E4) - (r : E4), hsr⟩ = φ s := by
    intro s hsr
    let u : d4Shell 1 := ⟨(s : E4) - (r : E4), hsr⟩
    rcases hpull u (Or.inr ⟨s, rfl⟩) with ⟨α, _, hα_s, hα_c⟩
    have hMu : M u.1 = α.1 := hM_T u α hα_c
    dsimp only [φ']
    have h1 : M_root u = α := Subtype.ext hMu
    rw [h1]; exact hα_s s rfl
  refine ⟨φ', ⟨hφ'_valid, hφ'_neg, hφ'_s⟩, ?_⟩
  -- Uniqueness: any two such `φ₁, φ'` agree on `u1, u2, u3, u4`, hence differ by an isometry fixing `u1..u4`, hence `id`!
  intro φ₁ ⟨hφ₁_valid, hφ₁_neg, hφ₁_s⟩
  obtain ⟨hφ₁_rng, _, _⟩ := hq_star φ₁ hφ₁_valid
  obtain ⟨hφ'_rng, _, _⟩ := hq_star φ' hφ'_valid
  have hex_β : ∀ t : d4Shell 1, ∃ t' : d4Shell 1, φ' t' = φ₁ t := fun t => by
    have : φ₁ t ∈ Set.range φ' := by rw [hφ'_rng, ← hφ₁_rng]; exact Set.mem_range_self t
    exact this
  choose β hβ_eq using hex_β
  have hβ_inner : ∀ t₁ t₂ : d4Shell 1, ⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ = ⟪(t₁ : E4), (t₂ : E4)⟫_ℝ := by
    intro t₁ t₂
    have h1 := hφ'_valid.2.2 (β t₁) (β t₂)
    have h2 := hφ₁_valid.2.2 t₁ t₂
    rw [hβ_eq t₁, hβ_eq t₂] at h1
    have hdiff : |⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ - ⟪(t₁ : E4), (t₂ : E4)⟫_ℝ| ≤ 1 / 5 := by
      have htri := abs_sub_le ⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ ⟪φ₁ t₁ - q, φ₁ t₂ - q⟫_ℝ ⟪(t₁ : E4), (t₂ : E4)⟫_ℝ
      rw [abs_sub_comm ⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ ⟪φ₁ t₁ - q, φ₁ t₂ - q⟫_ℝ] at htri
      have h1' : |⟪φ₁ t₁ - q, φ₁ t₂ - q⟫_ℝ - ⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ| ≤ 1 / 10 := h1
      have h2' : |⟪φ₁ t₁ - q, φ₁ t₂ - q⟫_ℝ - ⟪(t₁ : E4), (t₂ : E4)⟫_ℝ| ≤ 1 / 10 := h2
      linarith
    rcases root_inner_int (β t₁).2 (β t₂).2 with ⟨k₁, hk₁⟩
    rcases root_inner_int t₁.2 t₂.2 with ⟨k₂, hk₂⟩
    rw [hk₁, hk₂] at hdiff ⊢
    have hlt : |(k₁ - k₂ : ℤ)| < 1 := by
      have : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by push_cast; linarith
      exact_mod_cast this
    rw [abs_lt] at hlt
    have : k₁ = k₂ := by omega
    rw [this]
  have hβ_fix_T : ∀ u : d4Shell 1, (u.1 = -r.1 ∨ ∃ s : d4Shell 1, (s : E4) - (r : E4) = u.1) →
      β u = u := by
    intro u hu
    apply hφ'_valid.2.1
    rw [hβ_eq u]
    rcases hu with hneg | ⟨s, hs⟩
    · have hu_eq : u = ⟨-r.1, root_neg_mem r.2⟩ := Subtype.ext hneg
      rw [hu_eq, hφ₁_neg, hφ'_neg]
    · have hu_eq : u = ⟨(s : E4) - (r : E4), hs ▸ u.2⟩ := Subtype.ext hs.symm
      rw [hu_eq, hφ₁_s s _, hφ'_s s _]
  funext t
  rw [← hβ_eq t]
  congr 1
  apply Subtype.ext
  have hsub0 : (β t : E4) - (t : E4) = 0 := hspan_orth _
    (by rw [inner_sub_left, ← hβ_fix_T u1 (hu_in_T u1 (by simp)), hβ_inner t u1, hβ_fix_T u1 (hu_in_T u1 (by simp)), sub_self])
    (by rw [inner_sub_left, ← hβ_fix_T u2 (hu_in_T u2 (by simp)), hβ_inner t u2, hβ_fix_T u2 (hu_in_T u2 (by simp)), sub_self])
    (by rw [inner_sub_left, ← hβ_fix_T u3 (hu_in_T u3 (by simp)), hβ_inner t u3, hβ_fix_T u3 (hu_in_T u3 (by simp)), sub_self])
    (by rw [inner_sub_left, ← hβ_fix_T u4 (hu_in_T u4 (by simp)), hβ_inner t u4, hβ_fix_T u4 (hu_in_T u4 (by simp)), sub_self])
  exact sub_eq_zero.mp hsub0

/-- Canonical transport of a `ValidLabeling` along a root step `r`. -/
def transportStep (ε : ℝ) (P : Set E4) (p : E4) (φ : d4Shell 1 → E4) (r : d4Shell 1) :
    d4Shell 1 → E4 :=
  if h : ∃ φ' : d4Shell 1 → E4,
      ValidLabeling ε P (φ r) φ' ∧
      φ' ⟨-r.1, root_neg_mem r.2⟩ = p ∧
      ∀ (s : d4Shell 1) (hsr : (s : E4) - (r : E4) ∈ d4Shell 1),
        φ' ⟨(s : E4) - (r : E4), hsr⟩ = φ s
  then Classical.choose h else φ

theorem transportStep_spec {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {p : E4} (hp : p ∈ P)
    {φ : d4Shell 1 → E4} (hφ : ValidLabeling ε P p φ) (r : d4Shell 1) :
    ValidLabeling ε P (φ r) (transportStep ε P p φ r) ∧
    transportStep ε P p φ r ⟨-r.1, root_neg_mem r.2⟩ = p ∧
    (∀ (s : d4Shell 1) (hsr : (s : E4) - (r : E4) ∈ d4Shell 1),
      transportStep ε P p φ r ⟨(s : E4) - (r : E4), hsr⟩ = φ s) := by
  have hex := (exists_unique_transportStep hδ_pos hδ ks hε hreg hp hφ r).exists
  unfold transportStep
  split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd hex h

theorem transportStep_unique {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {p : E4} (hp : p ∈ P)
    {φ φ₁ : d4Shell 1 → E4} (hφ : ValidLabeling ε P p φ) (r : d4Shell 1)
    (h1 : ValidLabeling ε P (φ r) φ₁)
    (h2 : φ₁ ⟨-r.1, root_neg_mem r.2⟩ = p)
    (h3 : ∀ (s : d4Shell 1) (hsr : (s : E4) - (r : E4) ∈ d4Shell 1),
      φ₁ ⟨(s : E4) - (r : E4), hsr⟩ = φ s) :
    φ₁ = transportStep ε P p φ r := by
  rcases exists_unique_transportStep hδ_pos hδ ks hε hreg hp hφ r with ⟨φ₀, _, huniq⟩
  have hspec := transportStep_spec hδ_pos hδ ks hε hreg hp hφ r
  exact (huniq φ₁ ⟨h1, h2, h3⟩).trans (huniq _ hspec).symm

/-- Reversibility of frame transport: transporting along `r` then `-r` returns to `(p, φ)`. -/
theorem transportStep_rev {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {p : E4} (hp : p ∈ P)
    {φ : d4Shell 1 → E4} (hφ : ValidLabeling ε P p φ) (r : d4Shell 1) :
    transportStep ε P (φ r) (transportStep ε P p φ r) ⟨-r.1, root_neg_mem r.2⟩ = φ := by
  have hsp := transportStep_spec hδ_pos hδ ks hε hreg hp hφ r
  have hqP : φ r ∈ P := (hφ.1 r).1
  symm
  refine transportStep_unique hδ_pos hδ ks hε hreg hqP hsp.1 ⟨-r.1, root_neg_mem r.2⟩ ?_ ?_ ?_
  · simpa [hsp.2.1] using hφ
  · have hneg : (⟨-(-r.1), root_neg_mem (root_neg_mem r.2)⟩ : d4Shell 1) = r := Subtype.ext (neg_neg r.1)
    rw [hneg]
  · intro s hsr
    have hsr' : (s : E4) + (r : E4) ∈ d4Shell 1 := by simpa [sub_neg_eq_add] using hsr
    let t : d4Shell 1 := ⟨(s : E4) + (r : E4), hsr'⟩
    have ht_sub : (t : E4) - (r : E4) = (s : E4) := by dsimp [t]; abel
    have h1 := hsp.2.2 t (ht_sub ▸ s.2)
    have h2 : (⟨(t : E4) - (r : E4), ht_sub ▸ s.2⟩ : d4Shell 1) = s := Subtype.ext ht_sub
    rw [h2] at h1
    have h3 : (⟨(s : E4) - -r.1, hsr⟩ : d4Shell 1) = t := Subtype.ext (by dsimp [t]; abel)
    rw [h3, h1]

/-- Triangle consistency of frame transport: if `r₁ + r₂ ∈ d4Shell 1`, transporting along `r₁`
then `r₂` equals transporting directly along `r₁ + r₂`. -/
private theorem transportStep_tri {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {p : E4} (hp : p ∈ P)
    {φ : d4Shell 1 → E4} (hφ : ValidLabeling ε P p φ)
    (r₁ r₂ : d4Shell 1) (hsum : (r₁ : E4) + (r₂ : E4) ∈ d4Shell 1) :
    let r₁₂ : d4Shell 1 := ⟨(r₁ : E4) + (r₂ : E4), hsum⟩
    let φ₁ := transportStep ε P p φ r₁
    φ₁ r₂ = φ r₁₂ ∧
    transportStep ε P (φ r₁) φ₁ r₂ = transportStep ε P p φ r₁₂ := by
  intro r₁₂ φ₁
  have hsp1 := transportStep_spec hδ_pos hδ ks hε hreg hp hφ r₁
  have hsp12 := transportStep_spec hδ_pos hδ ks hε hreg hp hφ r₁₂
  have hφ1_r2 : φ₁ r₂ = φ r₁₂ := by
    have hsub : (r₁₂ : E4) - (r₁ : E4) = (r₂ : E4) := by dsimp [r₁₂]; abel
    have h1 := hsp1.2.2 r₁₂ (hsub ▸ r₂.2)
    have h2 : (⟨(r₁₂ : E4) - (r₁ : E4), hsub ▸ r₂.2⟩ : d4Shell 1) = r₂ := Subtype.ext hsub
    rwa [h2] at h1
  refine ⟨hφ1_r2, ?_⟩
  set φ₂ := transportStep ε P (φ r₁) φ₁ r₂
  set φ₁₂ := transportStep ε P p φ r₁₂
  have hq1P : φ r₁ ∈ P := (hφ.1 r₁).1
  have hsp2 := transportStep_spec hδ_pos hδ ks hε hreg hq1P hsp1.1 r₂
  have hφ2_valid : ValidLabeling ε P (φ r₁₂) φ₂ := hφ1_r2 ▸ hsp2.1
  have hq2P : φ r₁₂ ∈ P := (hφ.1 r₁₂).1
  obtain ⟨_, _, hq2_star⟩ := regular_star_properties hδ_pos hδ ks hε hreg hq2P
  obtain ⟨hφ2_rng, _, _⟩ := hq2_star φ₂ hφ2_valid
  obtain ⟨hφ12_rng, _, _⟩ := hq2_star φ₁₂ hsp12.1
  -- Pull back `φ₂` through `φ₁₂`: `φ₁₂ (β t) = φ₂ t`
  have hex_β : ∀ t : d4Shell 1, ∃ t' : d4Shell 1, φ₁₂ t' = φ₂ t := fun t => by
    have : φ₂ t ∈ Set.range φ₁₂ := by rw [hφ12_rng, ← hφ2_rng]; exact Set.mem_range_self t
    exact this
  choose β hβ_eq using hex_β
  have hβ_inner : ∀ t₁ t₂ : d4Shell 1, ⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ = ⟪(t₁ : E4), (t₂ : E4)⟫_ℝ := by
    intro t₁ t₂
    have h1 := hsp12.1.2.2 (β t₁) (β t₂)
    have h2 := hφ2_valid.2.2 t₁ t₂
    rw [hβ_eq t₁, hβ_eq t₂] at h1
    have hdiff : |⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ - ⟪(t₁ : E4), (t₂ : E4)⟫_ℝ| ≤ 1 / 5 := by
      have htri := abs_sub_le ⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ ⟪φ₂ t₁ - φ r₁₂, φ₂ t₂ - φ r₁₂⟫_ℝ ⟪(t₁ : E4), (t₂ : E4)⟫_ℝ
      rw [abs_sub_comm ⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ ⟪φ₂ t₁ - φ r₁₂, φ₂ t₂ - φ r₁₂⟫_ℝ] at htri
      have h1' : |⟪φ₂ t₁ - φ r₁₂, φ₂ t₂ - φ r₁₂⟫_ℝ - ⟪(β t₁ : E4), (β t₂ : E4)⟫_ℝ| ≤ 1 / 10 := h1
      have h2' : |⟪φ₂ t₁ - φ r₁₂, φ₂ t₂ - φ r₁₂⟫_ℝ - ⟪(t₁ : E4), (t₂ : E4)⟫_ℝ| ≤ 1 / 10 := h2
      linarith
    rcases root_inner_int (β t₁).2 (β t₂).2 with ⟨k₁, hk₁⟩
    rcases root_inner_int t₁.2 t₂.2 with ⟨k₂, hk₂⟩
    rw [hk₁, hk₂] at hdiff ⊢
    have hlt : |(k₁ - k₂ : ℤ)| < 1 := by
      have : |((k₁ - k₂ : ℤ) : ℝ)| < 1 := by push_cast; linarith
      exact_mod_cast this
    rw [abs_lt] at hlt
    have : k₁ = k₂ := by omega
    rw [this]
  -- `β` fixes `-r₂`, `-r₁₂`, and every `t - r₁₂` where `t, t - r₁, t - r₁₂ ∈ d4Shell 1`!
  have hβ_fix_r2 : β ⟨-r₂.1, root_neg_mem r₂.2⟩ = ⟨-r₂.1, root_neg_mem r₂.2⟩ := by
    apply hsp12.1.2.1
    rw [hβ_eq]
    have h2neg : φ₂ ⟨-r₂.1, root_neg_mem r₂.2⟩ = φ r₁ := hsp2.2.1
    rw [h2neg]
    have hsub : (r₁ : E4) - (r₁₂ : E4) = -r₂.1 := by dsimp [r₁₂]; abel
    have h1 := hsp12.2.2 r₁ (hsub ▸ root_neg_mem r₂.2)
    have h2 : (⟨(r₁ : E4) - (r₁₂ : E4), hsub ▸ root_neg_mem r₂.2⟩ : d4Shell 1) = ⟨-r₂.1, root_neg_mem r₂.2⟩ :=
      Subtype.ext hsub
    rw [h2] at h1; exact h1.symm
  have hβ_fix_r12 : β ⟨-r₁₂.1, root_neg_mem r₁₂.2⟩ = ⟨-r₁₂.1, root_neg_mem r₁₂.2⟩ := by
    apply hsp12.1.2.1
    rw [hβ_eq]
    have h12neg : φ₁₂ ⟨-r₁₂.1, root_neg_mem r₁₂.2⟩ = p := hsp12.2.1
    rw [h12neg]
    have hsub : (-r₁.1) - (r₂ : E4) = -r₁₂.1 := by dsimp [r₁₂]; abel
    have h1 : φ₂ ⟨-r₁.1 - (r₂ : E4), hsub ▸ root_neg_mem r₁₂.2⟩ = φ₁ ⟨-r₁.1, root_neg_mem r₁.2⟩ :=
      hsp2.2.2 ⟨-r₁.1, root_neg_mem r₁.2⟩ (hsub ▸ root_neg_mem r₁₂.2)
    have h2 : (⟨-r₁.1 - (r₂ : E4), hsub ▸ root_neg_mem r₁₂.2⟩ : d4Shell 1) = ⟨-r₁₂.1, root_neg_mem r₁₂.2⟩ :=
      Subtype.ext hsub
    have h1neg : φ₁ ⟨-r₁.1, root_neg_mem r₁.2⟩ = p := hsp1.2.1
    rw [h2, h1neg] at h1; exact h1
  have hβ_fix_common : ∀ (t : d4Shell 1) (ht1 : (t : E4) - (r₁ : E4) ∈ d4Shell 1)
      (ht12 : (t : E4) - (r₁₂ : E4) ∈ d4Shell 1),
      β ⟨(t : E4) - (r₁₂ : E4), ht12⟩ = ⟨(t : E4) - (r₁₂ : E4), ht12⟩ := by
    intro t ht1 ht12
    apply hsp12.1.2.1
    rw [hβ_eq]
    have h12t : φ₁₂ ⟨(t : E4) - (r₁₂ : E4), ht12⟩ = φ t := hsp12.2.2 t ht12
    rw [h12t]
    have hsub : ((t : E4) - (r₁ : E4)) - (r₂ : E4) = (t : E4) - (r₁₂ : E4) := by dsimp [r₁₂]; abel
    have h1 : φ₂ ⟨((t : E4) - (r₁ : E4)) - (r₂ : E4), hsub ▸ ht12⟩ = φ₁ ⟨(t : E4) - (r₁ : E4), ht1⟩ :=
      hsp2.2.2 ⟨(t : E4) - (r₁ : E4), ht1⟩ (hsub ▸ ht12)
    have h2 : (⟨(t : E4) - (r₁ : E4) - (r₂ : E4), hsub ▸ ht12⟩ : d4Shell 1) = ⟨(t : E4) - (r₁₂ : E4), ht12⟩ :=
      Subtype.ext hsub
    have h1t : φ₁ ⟨(t : E4) - (r₁ : E4), ht1⟩ = φ t := hsp1.2.2 t ht1
    rw [h2, h1t] at h1; exact h1
  have hdot12 : ⟪(r₁ : E4), (r₂ : E4)⟫_ℝ = -1 := by
    have h1 := root_norm_sq hsum
    rw [norm_add_sq_real, root_norm_sq r₁.2, root_norm_sq r₂.2] at h1; linarith
  rcases root_coords_decomp r₁.2 with ⟨i₁, j₁, k₁, l₁, s1, s2, h12, h13, h14, h23, h24, h34, hs1, hs2, hr1_eq⟩
  have hr2_dot : s1 * (r₂ : E4) i₁ + s2 * (r₂ : E4) j₁ = -1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ j₁⟩)] at hdot12
    have hrest : ∑ m ∈ ((Finset.univ : Finset (Fin 4)).erase i₁).erase j₁,
        (r₂.1 m) * (star r₁.1.ofLp) m = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [Finset.mem_erase, Finset.mem_erase] at hm; simp [Pi.star_apply, hr1_eq m, hm.1, hm.2.1]
    rw [hrest, add_zero] at hdot12
    simp only [Pi.star_apply, star_trivial, hr1_eq, h12.symm, ite_true, ite_false] at hdot12
    linarith
  have hroot_coord_val : ∀ (u : d4Shell 1) (m : Fin 4), (u : E4) m = -1 ∨ (u : E4) m = 0 ∨ (u : E4) m = 1 := by
    intro u m
    rcases root_coords_decomp u.2 with ⟨a, b, _, _, sa, sb, _, _, _, _, _, _, hsa, hsb, hu_eq⟩
    rw [hu_eq m]; split_ifs
    · rcases hsa with rfl | rfl <;> simp
    · rcases hsb with rfl | rfl <;> simp
    · simp
  have hspan_tri : ∀ z : E4,
      ⟪z, -r₂.1⟫_ℝ = 0 → ⟪z, -r₁₂.1⟫_ℝ = 0 →
      (∀ (t : d4Shell 1), (t : E4) - (r₁ : E4) ∈ d4Shell 1 → (t : E4) - (r₁₂ : E4) ∈ d4Shell 1 →
        ⟪z, (t : E4) - (r₁₂ : E4)⟫_ℝ = 0) →
      z = 0 := by
    intro z hz2 hz12 hzt
    have hsq_r2 : (r₂.1 i₁) ^ 2 + (r₂.1 j₁) ^ 2 + (r₂.1 k₁) ^ 2 + (r₂.1 l₁) ^ 2 = 2 := by
      have hsq := root_norm_sq r₂.2
      rw [EuclideanSpace.norm_sq_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ j₁⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ k₁⟩⟩),
        fin4_erase3_eq h12 h13 h14 h23 h24 h34, Finset.sum_singleton] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq; linarith
    have hcase : (∃ (i j k l : Fin 4) (si sj sk : ℝ),
        i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        (si = 1 ∨ si = -1) ∧ (sj = 1 ∨ sj = -1) ∧ (sk = 1 ∨ sk = -1) ∧
        (∀ m, (r₁ : E4) m = if m = i then si else if m = j then sj else 0) ∧
        (∀ m, (r₂ : E4) m = if m = i then -si else if m = k then sk else 0)) := by
      have hij_case : ((r₂ : E4) i₁ = -s1 ∧ (r₂ : E4) j₁ = 0) ∨
          ((r₂ : E4) i₁ = 0 ∧ (r₂ : E4) j₁ = -s2) := by
        rcases hroot_coord_val r₂ i₁ with hi0 | hi0 | hi0 <;>
          rcases hroot_coord_val r₂ j₁ with hj0 | hj0 | hj0 <;>
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
          first | linarith | (left; exact ⟨by linarith, by linarith⟩) | (right; exact ⟨by linarith, by linarith⟩)
      have hsq_kl : (r₂.1 k₁) ^ 2 + (r₂.1 l₁) ^ 2 = 1 := by
        rcases hij_case with ⟨hi0, hj0⟩ | ⟨hi0, hj0⟩
        · rcases hs1 with rfl | rfl <;> (rw [hi0, hj0] at hsq_r2; linarith)
        · rcases hs2 with rfl | rfl <;> (rw [hi0, hj0] at hsq_r2; linarith)
      have hkl_case : (((r₂ : E4) k₁ = 1 ∨ (r₂ : E4) k₁ = -1) ∧ (r₂ : E4) l₁ = 0) ∨
          (((r₂ : E4) l₁ = 1 ∨ (r₂ : E4) l₁ = -1) ∧ (r₂ : E4) k₁ = 0) := by
        rcases hroot_coord_val r₂ k₁ with hk0 | hk0 | hk0 <;>
          rcases hroot_coord_val r₂ l₁ with hl0 | hl0 | hl0 <;>
          first
            | (rw [hk0, hl0] at hsq_kl; norm_num at hsq_kl; done)
            | (left; exact ⟨by rw [hk0]; simp, hl0⟩; done)
            | (right; exact ⟨by rw [hl0]; simp, hk0⟩; done)
      rcases hij_case with ⟨hi0, hj0⟩ | ⟨hi0, hj0⟩ <;> rcases hkl_case with ⟨hk0, hl0⟩ | ⟨hl0, hk0⟩
      · refine ⟨i₁, j₁, k₁, l₁, s1, s2, (r₂ : E4) k₁, h12, h13, h14, h23, h24, h34, hs1, hs2, hk0, hr1_eq, fun m => ?_⟩
        rcases fin4_exhaust h12 h13 h14 h23 h24 h34 (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hi0, hj0, hl0, h12.symm, h13.symm, h14.symm, h23, h34.symm]
      · refine ⟨i₁, j₁, l₁, k₁, s1, s2, (r₂ : E4) l₁, h12, h14, h13, h24, h23, h34.symm, hs1, hs2, hl0, hr1_eq, fun m => ?_⟩
        rcases fin4_exhaust h12 h13 h14 h23 h24 h34 (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hi0, hj0, hk0, h12.symm, h13.symm, h14.symm, h24, h34]
      · refine ⟨j₁, i₁, k₁, l₁, s2, s1, (r₂ : E4) k₁, h12.symm, h23, h24, h13, h14, h34, hs2, hs1, hk0,
          fun m => by
            rcases fin4_exhaust h12 h13 h14 h23 h24 h34 (m := m) with hm | hm | hm | hm <;>
              rw [hm] <;> simp [hr1_eq, h12, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm],
          fun m => ?_⟩
        rcases fin4_exhaust h12 h13 h14 h23 h24 h34 (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hi0, hj0, hl0, h12, h13, h23.symm, h24.symm, h34.symm]
      · refine ⟨j₁, i₁, l₁, k₁, s2, s1, (r₂ : E4) l₁, h12.symm, h24, h23, h14, h13, h34.symm, hs2, hs1, hl0,
          fun m => by
            rcases fin4_exhaust h12 h13 h14 h23 h24 h34 (m := m) with hm | hm | hm | hm <;>
              rw [hm] <;> simp [hr1_eq, h12, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm],
          fun m => ?_⟩
        rcases fin4_exhaust h12 h13 h14 h23 h24 h34 (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hi0, hj0, hk0, h12, h14, h23.symm, h24.symm, h34]
    rcases hcase with ⟨i, j, k, l, si, sj, sk, hij, hik, hil, hjk, hjl, hkl, hsi, hsj, hsk, hr1', hr2'⟩
    let tp : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = j then sj else if m = l then 1 else 0,
      mkRoot2_mem hjl hsj (Or.inl rfl)⟩
    let tm : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = j then sj else if m = l then -1 else 0,
      mkRoot2_mem hjl hsj (Or.inr rfl)⟩
    have htp1 : tp.1 - r₁.1 ∈ d4Shell 1 := by
      have : tp.1 - r₁.1 = WithLp.toLp 2 fun m => if m = i then -si else if m = l then 1 else 0 := by
        ext m; simp only [PiLp.sub_apply, tp, hr1']
        rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
      rw [this]; exact mkRoot2_mem hil (by rcases hsi with rfl | rfl <;> simp) (Or.inl rfl)
    have htm1 : tm.1 - r₁.1 ∈ d4Shell 1 := by
      have : tm.1 - r₁.1 = WithLp.toLp 2 fun m => if m = i then -si else if m = l then -1 else 0 := by
        ext m; simp only [PiLp.sub_apply, tm, hr1']
        rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
      rw [this]; exact mkRoot2_mem hil (by rcases hsi with rfl | rfl <;> simp) (Or.inr rfl)
    have hr12_eq : ∀ m, (r₁₂ : E4) m = if m = j then sj else if m = k then sk else 0 := by
      intro m; change (r₁ : E4) m + (r₂ : E4) m = _
      rw [hr1' m, hr2' m]
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
        rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
    have htp12 : tp.1 - r₁₂.1 ∈ d4Shell 1 := by
      have : tp.1 - r₁₂.1 = WithLp.toLp 2 fun m => if m = k then -sk else if m = l then 1 else 0 := by
        ext m; simp only [PiLp.sub_apply, tp, hr12_eq]
        rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
      rw [this]; exact mkRoot2_mem hkl (by rcases hsk with rfl | rfl <;> simp) (Or.inl rfl)
    have htm12 : tm.1 - r₁₂.1 ∈ d4Shell 1 := by
      have : tm.1 - r₁₂.1 = WithLp.toLp 2 fun m => if m = k then -sk else if m = l then -1 else 0 := by
        ext m; simp only [PiLp.sub_apply, tm, hr12_eq]
        rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
      rw [this]; exact mkRoot2_mem hkl (by rcases hsk with rfl | rfl <;> simp) (Or.inr rfl)
    have h3 := hzt tp htp1 htp12
    have h4 := hzt tm htm1 htm12
    have h3' : -sk * z k + 1 * z l = 0 := by
      have heq : tp.1 - r₁₂.1 = WithLp.toLp 2 fun m => if m = k then -sk else if m = l then 1 else 0 := by
        ext m; simp only [PiLp.sub_apply, tp, hr12_eq]
        rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
      rw [heq, inner_mkRoot2 z hkl] at h3; exact h3
    have h4' : -sk * z k + -1 * z l = 0 := by
      have heq : tm.1 - r₁₂.1 = WithLp.toLp 2 fun m => if m = k then -sk else if m = l then -1 else 0 := by
        ext m; simp only [PiLp.sub_apply, tm, hr12_eq]
        rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
          rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
      rw [heq, inner_mkRoot2 z hkl] at h4; exact h4
    have h2' : si * z i + -sk * z k = 0 := by
      have heq : -r₂.1 = WithLp.toLp 2 fun m => if m = i then si else if m = k then -sk else 0 := by
        ext m; simp only [PiLp.neg_apply, hr2']; split_ifs <;> simp
      rw [heq, inner_mkRoot2 z hik] at hz2; exact hz2
    have h12' : -sj * z j + -sk * z k = 0 := by
      have heq : -r₁₂.1 = WithLp.toLp 2 fun m => if m = j then -sj else if m = k then -sk else 0 := by
        ext m; simp only [PiLp.neg_apply, hr12_eq]; split_ifs <;> simp
      rw [heq, inner_mkRoot2 z hjk] at hz12; exact hz12
    have hzk : z k = 0 := by rcases hsk with rfl | rfl <;> linarith
    have hzl : z l = 0 := by linarith
    have hzj : z j = 0 := by rcases hsj with rfl | rfl <;> linarith
    have hzi : z i = 0 := by rcases hsi with rfl | rfl <;> linarith
    ext m
    rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
      rw [hm] <;> assumption
  funext t
  rw [← hβ_eq t]
  congr 1
  apply Subtype.ext
  have hsub0 : (β t : E4) - (t : E4) = 0 := hspan_tri _
    (by
      let w : d4Shell 1 := ⟨-r₂.1, root_neg_mem r₂.2⟩
      have hw : β w = w := hβ_fix_r2
      change ⟪(β t : E4) - (t : E4), (w : E4)⟫_ℝ = 0
      rw [inner_sub_left, ← hw, hβ_inner t w, hw, sub_self])
    (by
      let w : d4Shell 1 := ⟨-r₁₂.1, root_neg_mem r₁₂.2⟩
      have hw : β w = w := hβ_fix_r12
      change ⟪(β t : E4) - (t : E4), (w : E4)⟫_ℝ = 0
      rw [inner_sub_left, ← hw, hβ_inner t w, hw, sub_self])
    (fun s hs1 hs12 => by
      let w : d4Shell 1 := ⟨(s : E4) - (r₁₂ : E4), hs12⟩
      have hw : β w = w := hβ_fix_common s hs1 hs12
      change ⟪(β t : E4) - (t : E4), (w : E4)⟫_ℝ = 0
      rw [inner_sub_left, ← hw, hβ_inner t w, hw, sub_self])
  exact sub_eq_zero.mp hsub0

/-- Valid state `(p, φ)` for canonical frame transport on `P`. -/
def IsValidState (ε : ℝ) (P : Set E4) (s : E4 × (d4Shell 1 → E4)) : Prop :=
  s.1 ∈ P ∧ ValidLabeling ε P s.1 s.2

/-- Single root-step frame transport on pairs `(p, φ)`. -/
def stepPos (ε : ℝ) (P : Set E4) (r : d4Shell 1) (s : E4 × (d4Shell 1 → E4)) :
    E4 × (d4Shell 1 → E4) :=
  (s.2 r, transportStep ε P s.1 s.2 r)

private theorem stepPos_valid {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r : d4Shell 1)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    IsValidState ε P (stepPos ε P r s) :=
  ⟨(hs.2.1 r).1, (transportStep_spec hδ_pos hδ ks hε hreg hs.1 hs.2 r).1⟩

private theorem stepPos_rev {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r : d4Shell 1)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    stepPos ε P ⟨-r.1, root_neg_mem r.2⟩ (stepPos ε P r s) = s := by
  ext1
  · exact (transportStep_spec hδ_pos hδ ks hε hreg hs.1 hs.2 r).2.1
  · exact transportStep_rev hδ_pos hδ ks hε hreg hs.1 hs.2 r

private theorem stepPos_tri {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r₁ r₂ : d4Shell 1)
    (hsum : (r₁ : E4) + (r₂ : E4) ∈ d4Shell 1)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    stepPos ε P r₂ (stepPos ε P r₁ s) = stepPos ε P ⟨(r₁ : E4) + (r₂ : E4), hsum⟩ s := by
  have htri := transportStep_tri hδ_pos hδ ks hε hreg hs.1 hs.2 r₁ r₂ hsum
  exact Prod.ext htri.1 htri.2

private theorem stepPos_comm_of_add {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r₁ r₂ : d4Shell 1)
    (hsum : (r₁ : E4) + (r₂ : E4) ∈ d4Shell 1)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    stepPos ε P r₂ (stepPos ε P r₁ s) = stepPos ε P r₁ (stepPos ε P r₂ s) := by
  have hsum' : (r₂ : E4) + (r₁ : E4) ∈ d4Shell 1 := by rw [add_comm]; exact hsum
  rw [stepPos_tri hδ_pos hδ ks hε hreg r₁ r₂ hsum hs,
    stepPos_tri hδ_pos hδ ks hε hreg r₂ r₁ hsum' hs]
  congr 1; exact Subtype.ext (add_comm r₁.1 r₂.1)

private theorem stepPos_comm_of_sub {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r₁ r₂ : d4Shell 1)
    (hsub : (r₁ : E4) - (r₂ : E4) ∈ d4Shell 1)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    stepPos ε P r₂ (stepPos ε P r₁ s) = stepPos ε P r₁ (stepPos ε P r₂ s) := by
  let nr₂ : d4Shell 1 := ⟨-r₂.1, root_neg_mem r₂.2⟩
  have hsum : (r₁ : E4) + (nr₂ : E4) ∈ d4Shell 1 := by simpa [nr₂, sub_eq_add_neg] using hsub
  have hs2 : IsValidState ε P (stepPos ε P r₂ s) := stepPos_valid hδ_pos hδ ks hε hreg r₂ hs
  have hcomm := stepPos_comm_of_add hδ_pos hδ ks hε hreg r₁ nr₂ hsum hs2
  have hrev1 : stepPos ε P nr₂ (stepPos ε P r₂ s) = s := stepPos_rev hδ_pos hδ ks hε hreg r₂ hs
  rw [hrev1] at hcomm
  have h1 := congrArg (stepPos ε P r₂) hcomm
  have hs12 : IsValidState ε P (stepPos ε P r₁ (stepPos ε P r₂ s)) :=
    stepPos_valid hδ_pos hδ ks hε hreg r₁ hs2
  have hrev2 : stepPos ε P r₂ (stepPos ε P nr₂ (stepPos ε P r₁ (stepPos ε P r₂ s))) =
      stepPos ε P r₁ (stepPos ε P r₂ s) := by
    have hnn := stepPos_rev hδ_pos hδ ks hε hreg nr₂ hs12
    have hEq : (⟨-nr₂.1, root_neg_mem nr₂.2⟩ : d4Shell 1) = r₂ := Subtype.ext (neg_neg r₂.1)
    rwa [hEq] at hnn
  rw [hrev2] at h1
  exact h1.symm

private theorem stepPos_comm_via {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r₁ r₂ u : d4Shell 1)
    (hsub : (r₁ : E4) - (u : E4) ∈ d4Shell 1)
    (hu : ∀ s, IsValidState ε P s → stepPos ε P r₂ (stepPos ε P u s) = stepPos ε P u (stepPos ε P r₂ s))
    (hv : ∀ s, IsValidState ε P s →
      stepPos ε P r₂ (stepPos ε P ⟨(r₁ : E4) - (u : E4), hsub⟩ s) =
        stepPos ε P ⟨(r₁ : E4) - (u : E4), hsub⟩ (stepPos ε P r₂ s))
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    stepPos ε P r₂ (stepPos ε P r₁ s) = stepPos ε P r₁ (stepPos ε P r₂ s) := by
  let v : d4Shell 1 := ⟨(r₁ : E4) - (u : E4), hsub⟩
  have huv : (u : E4) + (v : E4) ∈ d4Shell 1 := by
    have : (u : E4) + (v : E4) = r₁.1 := by dsimp [v]; abel
    rw [this]; exact r₁.2
  have huv_eq : (⟨(u : E4) + (v : E4), huv⟩ : d4Shell 1) = r₁ := Subtype.ext (by dsimp [v]; abel)
  have hfac : ∀ s', IsValidState ε P s' → stepPos ε P r₁ s' = stepPos ε P v (stepPos ε P u s') := fun s' hs' => by
    rw [stepPos_tri hδ_pos hδ ks hε hreg u v huv hs', huv_eq]
  rw [hfac s hs, hfac (stepPos ε P r₂ s) (stepPos_valid hδ_pos hδ ks hε hreg r₂ hs)]
  rw [hv (stepPos ε P u s) (stepPos_valid hδ_pos hδ ks hε hreg u hs), hu s hs]

private theorem mkVec_mem_d4Shell_one (a b c d : ℝ)
    (h : WithLp.toLp 2 ![a, b, c, d] ∈ d4Shell 1) : WithLp.toLp 2 ![a, b, c, d] ∈ d4Shell 1 := h

private theorem stepPos_basis_comm {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (i j : Fin 4)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    stepPos ε P (d4BasisRoot j) (stepPos ε P (d4BasisRoot i) s) =
      stepPos ε P (d4BasisRoot i) (stepPos ε P (d4BasisRoot j) s) := by
  have hmem_vec : ∀ (z : Fin 4 → ℤ), Even (∑ k : Fin 4, z k) → ∑ k : Fin 4, z k ^ 2 = 2 →
      intVec z ∈ d4Shell 1 := fun z hev hsq => by
    rw [mem_d4Shell_iff]
    refine ⟨⟨z, fun _ => rfl, hev⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have : ∑ k : Fin 4, ‖intVec z k‖ ^ 2 = ((∑ k : Fin 4, z k ^ 2 : ℤ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => by simp [intVec, Real.norm_eq_abs, sq_abs]
    rw [this, hsq]; norm_num
  let u02 : d4Shell 1 := ⟨intVec ![1, 0, 1, 0], hmem_vec ![1, 0, 1, 0] ⟨1, by decide⟩ (by decide)⟩
  have hcomm_symm : ∀ (a b : d4Shell 1),
      (∀ s', IsValidState ε P s' → stepPos ε P b (stepPos ε P a s') = stepPos ε P a (stepPos ε P b s')) →
      ∀ s', IsValidState ε P s' → stepPos ε P a (stepPos ε P b s') = stepPos ε P b (stepPos ε P a s') :=
    fun _ _ h s' hs' => (h s' hs').symm
  have h02 : ∀ s', IsValidState ε P s' →
      stepPos ε P (d4BasisRoot 2) (stepPos ε P (d4BasisRoot 0) s') =
        stepPos ε P (d4BasisRoot 0) (stepPos ε P (d4BasisRoot 2) s') := fun s' hs' =>
    stepPos_comm_of_sub hδ_pos hδ ks hε hreg (d4BasisRoot 0) (d4BasisRoot 2) (by
      have heq : (d4BasisRoot 0 : E4) - (d4BasisRoot 2 : E4) = intVec ![1, 0, -1, 0] := by
        ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, intVec]
      rw [heq]; exact hmem_vec ![1, 0, -1, 0] ⟨0, by decide⟩ (by decide)) hs'
  have h12 : ∀ s', IsValidState ε P s' →
      stepPos ε P (d4BasisRoot 2) (stepPos ε P (d4BasisRoot 1) s') =
        stepPos ε P (d4BasisRoot 1) (stepPos ε P (d4BasisRoot 2) s') := fun s' hs' =>
    stepPos_comm_of_add hδ_pos hδ ks hε hreg (d4BasisRoot 1) (d4BasisRoot 2) (by
      have heq : (d4BasisRoot 1 : E4) + (d4BasisRoot 2 : E4) = intVec ![1, 0, 1, 0] := by
        ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, intVec]
      rw [heq]; exact hmem_vec ![1, 0, 1, 0] ⟨1, by decide⟩ (by decide)) hs'
  have h23 : ∀ s', IsValidState ε P s' →
      stepPos ε P (d4BasisRoot 3) (stepPos ε P (d4BasisRoot 2) s') =
        stepPos ε P (d4BasisRoot 2) (stepPos ε P (d4BasisRoot 3) s') := fun s' hs' =>
    stepPos_comm_of_sub hδ_pos hδ ks hε hreg (d4BasisRoot 2) (d4BasisRoot 3) (by
      have heq : (d4BasisRoot 2 : E4) - (d4BasisRoot 3 : E4) = intVec ![0, 1, 0, -1] := by
        ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, intVec]
      rw [heq]; exact hmem_vec ![0, 1, 0, -1] ⟨0, by decide⟩ (by decide)) hs'
  have h01 : ∀ s', IsValidState ε P s' →
      stepPos ε P (d4BasisRoot 1) (stepPos ε P (d4BasisRoot 0) s') =
        stepPos ε P (d4BasisRoot 0) (stepPos ε P (d4BasisRoot 1) s') := fun s' hs' =>
    stepPos_comm_via hδ_pos hδ ks hε hreg (d4BasisRoot 0) (d4BasisRoot 1) u02
      (by
        have heq : (d4BasisRoot 0 : E4) - (u02 : E4) = intVec ![0, 1, -1, 0] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![0, 1, -1, 0] ⟨0, by decide⟩ (by decide))
      (fun s'' hs'' => stepPos_comm_of_sub hδ_pos hδ ks hε hreg u02 (d4BasisRoot 1) (by
        have heq : (u02 : E4) - (d4BasisRoot 1 : E4) = intVec ![0, 1, 1, 0] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![0, 1, 1, 0] ⟨1, by decide⟩ (by decide)) hs'')
      (fun s'' hs'' => stepPos_comm_of_add hδ_pos hδ ks hε hreg _ (d4BasisRoot 1) (by
        have heq : ((d4BasisRoot 0 : E4) - (u02 : E4)) + (d4BasisRoot 1 : E4) = intVec ![1, 0, -1, 0] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![1, 0, -1, 0] ⟨0, by decide⟩ (by decide)) hs'') hs'
  have h03 : ∀ s', IsValidState ε P s' →
      stepPos ε P (d4BasisRoot 3) (stepPos ε P (d4BasisRoot 0) s') =
        stepPos ε P (d4BasisRoot 0) (stepPos ε P (d4BasisRoot 3) s') := fun s' hs' =>
    stepPos_comm_via hδ_pos hδ ks hε hreg (d4BasisRoot 0) (d4BasisRoot 3) u02
      (by
        have heq : (d4BasisRoot 0 : E4) - (u02 : E4) = intVec ![0, 1, -1, 0] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![0, 1, -1, 0] ⟨0, by decide⟩ (by decide))
      (fun s'' hs'' => stepPos_comm_of_sub hδ_pos hδ ks hε hreg u02 (d4BasisRoot 3) (by
        have heq : (u02 : E4) - (d4BasisRoot 3 : E4) = intVec ![1, 0, 0, -1] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![1, 0, 0, -1] ⟨0, by decide⟩ (by decide)) hs'')
      (fun s'' hs'' => stepPos_comm_of_add hδ_pos hδ ks hε hreg _ (d4BasisRoot 3) (by
        have heq : ((d4BasisRoot 0 : E4) - (u02 : E4)) + (d4BasisRoot 3 : E4) = intVec ![0, 1, 0, 1] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![0, 1, 0, 1] ⟨1, by decide⟩ (by decide)) hs'') hs'
  have h13 : ∀ s', IsValidState ε P s' →
      stepPos ε P (d4BasisRoot 3) (stepPos ε P (d4BasisRoot 1) s') =
        stepPos ε P (d4BasisRoot 1) (stepPos ε P (d4BasisRoot 3) s') := fun s' hs' =>
    stepPos_comm_via hδ_pos hδ ks hε hreg (d4BasisRoot 1) (d4BasisRoot 3) u02
      (by
        have heq : (d4BasisRoot 1 : E4) - (u02 : E4) = intVec ![0, -1, -1, 0] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![0, -1, -1, 0] ⟨-1, by decide⟩ (by decide))
      (fun s'' hs'' => stepPos_comm_of_sub hδ_pos hδ ks hε hreg u02 (d4BasisRoot 3) (by
        have heq : (u02 : E4) - (d4BasisRoot 3 : E4) = intVec ![1, 0, 0, -1] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![1, 0, 0, -1] ⟨0, by decide⟩ (by decide)) hs'')
      (fun s'' hs'' => stepPos_comm_of_add hδ_pos hδ ks hε hreg _ (d4BasisRoot 3) (by
        have heq : ((d4BasisRoot 1 : E4) - (u02 : E4)) + (d4BasisRoot 3 : E4) = intVec ![0, -1, 0, 1] := by
          ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, u02, intVec]
        rw [heq]; exact hmem_vec ![0, -1, 0, 1] ⟨0, by decide⟩ (by decide)) hs'') hs'
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01 s hs
  · exact h02 s hs
  · exact h03 s hs
  · exact hcomm_symm _ _ h01 s hs
  · rfl
  · exact h12 s hs
  · exact h13 s hs
  · exact hcomm_symm _ _ h02 s hs
  · exact hcomm_symm _ _ h12 s hs
  · rfl
  · exact h23 s hs
  · exact hcomm_symm _ _ h03 s hs
  · exact hcomm_symm _ _ h13 s hs
  · exact hcomm_symm _ _ h23 s hs
  · rfl

/-- Signed integer iteration of `stepPos ε P r`. -/
def iterateStep (ε : ℝ) (P : Set E4) (r : d4Shell 1) :
    ℤ → (E4 × (d4Shell 1 → E4)) → (E4 × (d4Shell 1 → E4))
  | Int.ofNat n, s => (stepPos ε P r)^[n] s
  | Int.negSucc n, s => (stepPos ε P ⟨-r.1, root_neg_mem r.2⟩)^[n + 1] s

private theorem iterateStep_valid {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r : d4Shell 1) (k : ℤ)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    IsValidState ε P (iterateStep ε P r k s) := by
  have hiter : ∀ (u : d4Shell 1) (n : ℕ) (s' : E4 × (d4Shell 1 → E4)),
      IsValidState ε P s' → IsValidState ε P ((stepPos ε P u)^[n] s') := by
    intro u n
    induction n with
    | zero => intro s' hs'; exact hs'
    | succ n ih =>
      intro s' hs'
      rw [Function.iterate_succ_apply']
      exact stepPos_valid hδ_pos hδ ks hε hreg u (ih s' hs')
  cases k with
  | ofNat n => exact hiter r n s hs
  | negSucc n => exact hiter ⟨-r.1, root_neg_mem r.2⟩ (n + 1) s hs

private theorem iterateStep_add_one {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r : d4Shell 1) (k : ℤ)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    iterateStep ε P r (k + 1) s = stepPos ε P r (iterateStep ε P r k s) := by
  cases k with
  | ofNat n =>
    change (stepPos ε P r)^[n + 1] s = stepPos ε P r ((stepPos ε P r)^[n] s)
    exact Function.iterate_succ_apply' _ n s
  | negSucc n =>
    cases n with
    | zero =>
      change s = stepPos ε P r (stepPos ε P ⟨-r.1, root_neg_mem r.2⟩ s)
      have h1 := stepPos_rev hδ_pos hδ ks hε hreg ⟨-r.1, root_neg_mem r.2⟩ hs
      have hEq : (⟨-(-r.1), root_neg_mem (root_neg_mem r.2)⟩ : d4Shell 1) = r := Subtype.ext (neg_neg r.1)
      rw [hEq] at h1; exact h1.symm
    | succ m =>
      have hsub : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hsub]
      change (stepPos ε P ⟨-r.1, root_neg_mem r.2⟩)^[m + 1] s =
        stepPos ε P r ((stepPos ε P ⟨-r.1, root_neg_mem r.2⟩)^[m + 2] s)
      conv_rhs => rw [Function.iterate_succ_apply']
      have hv : IsValidState ε P ((stepPos ε P ⟨-r.1, root_neg_mem r.2⟩)^[m + 1] s) :=
        iterateStep_valid hδ_pos hδ ks hε hreg r (Int.negSucc m) hs
      have h1 := stepPos_rev hδ_pos hδ ks hε hreg ⟨-r.1, root_neg_mem r.2⟩ hv
      have hEq : (⟨-(-r.1), root_neg_mem (root_neg_mem r.2)⟩ : d4Shell 1) = r := Subtype.ext (neg_neg r.1)
      rw [hEq] at h1; exact h1.symm

private theorem iterateStep_sub_one {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r : d4Shell 1) (k : ℤ)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    iterateStep ε P r (k - 1) s = stepPos ε P ⟨-r.1, root_neg_mem r.2⟩ (iterateStep ε P r k s) := by
  have hk : k = (k - 1) + 1 := by omega
  conv_rhs => rw [hk]
  rw [iterateStep_add_one hδ_pos hδ ks hε hreg r (k - 1) hs]
  exact (stepPos_rev hδ_pos hδ ks hε hreg r
    (iterateStep_valid hδ_pos hδ ks hε hreg r (k - 1) hs)).symm

private theorem iterateStep_add {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r : d4Shell 1) (a b : ℤ)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    iterateStep ε P r (a + b) s = iterateStep ε P r a (iterateStep ε P r b s) := by
  induction a using Int.induction_on with
  | zero => simp [iterateStep]
  | succ n ih =>
    have h1 : (n : ℤ) + 1 + b = (n + b) + 1 := by omega
    rw [h1, iterateStep_add_one hδ_pos hδ ks hε hreg r (n + b) hs, ih,
      ← iterateStep_add_one hδ_pos hδ ks hε hreg r n
        (iterateStep_valid hδ_pos hδ ks hε hreg r b hs)]
  | pred n ih =>
    have h1 : (-(n : ℤ)) - 1 + b = (-(n : ℤ) + b) - 1 := by omega
    rw [h1, iterateStep_sub_one hδ_pos hδ ks hε hreg r (-(n : ℤ) + b) hs, ih,
      ← iterateStep_sub_one hδ_pos hδ ks hε hreg r (-(n : ℤ))
        (iterateStep_valid hδ_pos hδ ks hε hreg r b hs)]

private theorem iterateStep_comm {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r₁ r₂ : d4Shell 1)
    (hcomm : ∀ s', IsValidState ε P s' →
      stepPos ε P r₂ (stepPos ε P r₁ s') = stepPos ε P r₁ (stepPos ε P r₂ s'))
    (a b : ℤ) {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    iterateStep ε P r₁ a (iterateStep ε P r₂ b s) =
      iterateStep ε P r₂ b (iterateStep ε P r₁ a s) := by
  have hcomm_neg1 : ∀ s', IsValidState ε P s' →
      stepPos ε P r₂ (stepPos ε P ⟨-r₁.1, root_neg_mem r₁.2⟩ s') =
        stepPos ε P ⟨-r₁.1, root_neg_mem r₁.2⟩ (stepPos ε P r₂ s') := by
    intro s' hs'
    let nr₁ : d4Shell 1 := ⟨-r₁.1, root_neg_mem r₁.2⟩
    have h1 := hcomm (stepPos ε P nr₁ s') (stepPos_valid hδ_pos hδ ks hε hreg nr₁ hs')
    have hrev : stepPos ε P r₁ (stepPos ε P nr₁ s') = s' := by
      have h := stepPos_rev hδ_pos hδ ks hε hreg nr₁ hs'
      have hEq : (⟨-nr₁.1, root_neg_mem nr₁.2⟩ : d4Shell 1) = r₁ := Subtype.ext (neg_neg r₁.1)
      rwa [hEq] at h
    rw [hrev] at h1
    have h2 := congrArg (stepPos ε P nr₁) h1
    have hv := stepPos_valid hδ_pos hδ ks hε hreg r₂ (stepPos_valid hδ_pos hδ ks hε hreg nr₁ hs')
    rw [stepPos_rev hδ_pos hδ ks hε hreg r₁ hv] at h2
    exact h2.symm
  have hcomm_b : ∀ (u : d4Shell 1),
      (∀ s', IsValidState ε P s' → stepPos ε P r₂ (stepPos ε P u s') = stepPos ε P u (stepPos ε P r₂ s')) →
      ∀ s', IsValidState ε P s' →
        stepPos ε P u (iterateStep ε P r₂ b s') = iterateStep ε P r₂ b (stepPos ε P u s') := by
    intro u hu
    induction b using Int.induction_on with
    | zero => intro s' _; simp [iterateStep]
    | succ n ih =>
      intro s' hs'
      rw [iterateStep_add_one hδ_pos hδ ks hε hreg r₂ n hs',
        iterateStep_add_one hδ_pos hδ ks hε hreg r₂ n (stepPos_valid hδ_pos hδ ks hε hreg u hs'),
        ← hu _ (iterateStep_valid hδ_pos hδ ks hε hreg r₂ n hs'), ih s' hs']
    | pred n ih =>
      intro s' hs'
      have hu_neg2 : ∀ s'', IsValidState ε P s'' →
          stepPos ε P u (stepPos ε P ⟨-r₂.1, root_neg_mem r₂.2⟩ s'') =
            stepPos ε P ⟨-r₂.1, root_neg_mem r₂.2⟩ (stepPos ε P u s'') := by
        intro s'' hs''
        let nr₂ : d4Shell 1 := ⟨-r₂.1, root_neg_mem r₂.2⟩
        have h1 := hu (stepPos ε P nr₂ s'') (stepPos_valid hδ_pos hδ ks hε hreg nr₂ hs'')
        have hrev : stepPos ε P r₂ (stepPos ε P nr₂ s'') = s'' := by
          have h := stepPos_rev hδ_pos hδ ks hε hreg nr₂ hs''
          have hEq : (⟨-nr₂.1, root_neg_mem nr₂.2⟩ : d4Shell 1) = r₂ := Subtype.ext (neg_neg r₂.1)
          rwa [hEq] at h
        rw [hrev] at h1
        have h2 := congrArg (stepPos ε P nr₂) h1
        have hv := stepPos_valid hδ_pos hδ ks hε hreg u (stepPos_valid hδ_pos hδ ks hε hreg nr₂ hs'')
        rw [stepPos_rev hδ_pos hδ ks hε hreg r₂ hv] at h2
        exact h2
      rw [iterateStep_sub_one hδ_pos hδ ks hε hreg r₂ (-(n : ℤ)) hs',
        iterateStep_sub_one hδ_pos hδ ks hε hreg r₂ (-(n : ℤ)) (stepPos_valid hδ_pos hδ ks hε hreg u hs'),
        hu_neg2 _ (iterateStep_valid hδ_pos hδ ks hε hreg r₂ (-(n : ℤ)) hs'), ih s' hs']
  induction a using Int.induction_on with
  | zero => simp [iterateStep]
  | succ n ih =>
    rw [iterateStep_add_one hδ_pos hδ ks hε hreg r₁ n (iterateStep_valid hδ_pos hδ ks hε hreg r₂ b hs),
      iterateStep_add_one hδ_pos hδ ks hε hreg r₁ n hs, ih,
      hcomm_b r₁ hcomm _ (iterateStep_valid hδ_pos hδ ks hε hreg r₁ n hs)]
  | pred n ih =>
    rw [iterateStep_sub_one hδ_pos hδ ks hε hreg r₁ (-(n : ℤ)) (iterateStep_valid hδ_pos hδ ks hε hreg r₂ b hs),
      iterateStep_sub_one hδ_pos hδ ks hε hreg r₁ (-(n : ℤ)) hs, ih,
      hcomm_b ⟨-r₁.1, root_neg_mem r₁.2⟩ hcomm_neg1 _ (iterateStep_valid hδ_pos hδ ks hε hreg r₁ (-(n : ℤ)) hs)]

/-- Explicit integer coordinates of `v ∈ D₄` in the basis `d4BasisVec 0..3`. -/
def d4Coord (v : E4) : Fin 4 → ℤ :=
  let z : Fin 4 → ℤ := fun i => ⌊v i⌋
  let m : ℤ := (z 0 + z 1 + z 2 + z 3) / 2
  ![m - z 2, z 0 - (m - z 2), z 2 - z 3, z 3]

private theorem d4Coord_zero : d4Coord 0 = 0 := by
  ext i; fin_cases i <;> simp [d4Coord]

private theorem d4Coord_add {u v : E4} (hu : u ∈ D4) (hv : v ∈ D4) :
    d4Coord (u + v) = d4Coord u + d4Coord v := by
  rcases hu with ⟨zu, hzu, ⟨mu, hmu⟩⟩
  rcases hv with ⟨zv, hzv, ⟨mv, hmv⟩⟩
  have hfu : ∀ i : Fin 4, ⌊u i⌋ = zu i := fun i => by rw [hzu i, Int.floor_intCast]
  have hfv : ∀ i : Fin 4, ⌊v i⌋ = zv i := fun i => by rw [hzv i, Int.floor_intCast]
  have hfuv : ∀ i : Fin 4, ⌊u i + v i⌋ = zu i + zv i := fun i => by
    rw [hzu i, hzv i]; exact_mod_cast Int.floor_intCast (zu i + zv i)
  rw [Fin.sum_univ_four] at hmu hmv
  have hdiv_u : (zu 0 + zu 1 + zu 2 + zu 3) / 2 = mu := by omega
  have hdiv_v : (zv 0 + zv 1 + zv 2 + zv 3) / 2 = mv := by omega
  have hdiv_uv : ((zu 0 + zv 0) + (zu 1 + zv 1) + (zu 2 + zv 2) + (zu 3 + zv 3)) / 2 = mu + mv := by omega
  ext i
  fin_cases i <;> simp [d4Coord, hfu, hfv, hfuv, hdiv_u, hdiv_v, hdiv_uv] <;> omega

private theorem d4Coord_basis (i : Fin 4) :
    d4Coord (d4BasisVec i) = Pi.single i 1 := by
  have hf0 : ∀ k : Fin 4, ⌊(d4BasisVec 0) k⌋ = (![1, 1, 0, 0] : Fin 4 → ℤ) k := fun k => by
    fin_cases k <;> simp [d4BasisVec] <;> norm_num
  have hf1 : ∀ k : Fin 4, ⌊(d4BasisVec 1) k⌋ = (![1, -1, 0, 0] : Fin 4 → ℤ) k := fun k => by
    fin_cases k <;> simp [d4BasisVec] <;> norm_num
  have hf2 : ∀ k : Fin 4, ⌊(d4BasisVec 2) k⌋ = (![0, 1, 1, 0] : Fin 4 → ℤ) k := fun k => by
    fin_cases k <;> simp [d4BasisVec] <;> norm_num
  have hf3 : ∀ k : Fin 4, ⌊(d4BasisVec 3) k⌋ = (![0, 0, 1, 1] : Fin 4 → ℤ) k := fun k => by
    fin_cases k <;> simp [d4BasisVec] <;> norm_num
  fin_cases i <;> ext k <;> fin_cases k <;> simp [d4Coord, hf0, hf1, hf2, hf3]

/-- Canonical `D₄`-action on valid labelings `(p, φ)` via commuting basis-root frame transport. -/
def d4Action (ε : ℝ) (P : Set E4) (v : E4) (s : E4 × (d4Shell 1 → E4)) :
    E4 × (d4Shell 1 → E4) :=
  let c := d4Coord v
  iterateStep ε P (d4BasisRoot 0) (c 0)
    (iterateStep ε P (d4BasisRoot 1) (c 1)
      (iterateStep ε P (d4BasisRoot 2) (c 2)
        (iterateStep ε P (d4BasisRoot 3) (c 3) s)))

theorem d4Action_valid {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (v : E4)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    IsValidState ε P (d4Action ε P v s) := by
  dsimp [d4Action]
  exact iterateStep_valid hδ_pos hδ ks hε hreg _ _
    (iterateStep_valid hδ_pos hδ ks hε hreg _ _
      (iterateStep_valid hδ_pos hδ ks hε hreg _ _
        (iterateStep_valid hδ_pos hδ ks hε hreg _ _ hs)))

theorem d4Action_zero (ε : ℝ) (P : Set E4) (s : E4 × (d4Shell 1 → E4)) :
    d4Action ε P 0 s = s := by
  simp [d4Action, d4Coord_zero, iterateStep]

theorem d4Action_add {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {u v : E4} (hu : u ∈ D4) (hv : v ∈ D4)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    d4Action ε P (u + v) s = d4Action ε P u (d4Action ε P v s) := by
  have hc : d4Coord (u + v) = d4Coord u + d4Coord v := d4Coord_add hu hv
  have hcomm : ∀ (i j : Fin 4) (a b : ℤ) (s' : E4 × (d4Shell 1 → E4)), IsValidState ε P s' →
      iterateStep ε P (d4BasisRoot i) a (iterateStep ε P (d4BasisRoot j) b s') =
        iterateStep ε P (d4BasisRoot j) b (iterateStep ε P (d4BasisRoot i) a s') :=
    fun i j a b s' hs' =>
      iterateStep_comm hδ_pos hδ ks hε hreg (d4BasisRoot i) (d4BasisRoot j)
        (fun s'' hs'' => stepPos_basis_comm hδ_pos hδ ks hε hreg i j hs'') a b hs'
  have hv_iter : ∀ (i : Fin 4) (a : ℤ) {s' : E4 × (d4Shell 1 → E4)}, IsValidState ε P s' →
      IsValidState ε P (iterateStep ε P (d4BasisRoot i) a s') :=
    fun i a _ hs' => iterateStep_valid hδ_pos hδ ks hε hreg (d4BasisRoot i) a hs'
  have hadd : ∀ (i : Fin 4) (a b : ℤ) {s' : E4 × (d4Shell 1 → E4)}, IsValidState ε P s' →
      iterateStep ε P (d4BasisRoot i) (a + b) s' =
        iterateStep ε P (d4BasisRoot i) a (iterateStep ε P (d4BasisRoot i) b s') :=
    fun i a b _ hs' => iterateStep_add hδ_pos hδ ks hε hreg (d4BasisRoot i) a b hs'
  dsimp only [d4Action]
  rw [hc]
  simp only [Pi.add_apply]
  set a0 := d4Coord u 0; set a1 := d4Coord u 1; set a2 := d4Coord u 2; set a3 := d4Coord u 3
  set b0 := d4Coord v 0; set b1 := d4Coord v 1; set b2 := d4Coord v 2; set b3 := d4Coord v 3
  have hs3 : IsValidState ε P (iterateStep ε P (d4BasisRoot 3) (a3 + b3) s) := hv_iter 3 _ hs
  have hs2 : IsValidState ε P (iterateStep ε P (d4BasisRoot 2) (a2 + b2)
      (iterateStep ε P (d4BasisRoot 3) (a3 + b3) s)) := hv_iter 2 _ hs3
  have hs1 : IsValidState ε P (iterateStep ε P (d4BasisRoot 1) (a1 + b1)
      (iterateStep ε P (d4BasisRoot 2) (a2 + b2)
        (iterateStep ε P (d4BasisRoot 3) (a3 + b3) s))) := hv_iter 1 _ hs2
  rw [hadd 0 a0 b0 hs1, hadd 1 a1 b1 hs2, hadd 2 a2 b2 hs3, hadd 3 a3 b3 hs]
  congr 1
  rw [hcomm 0 1 b0 a1 _ (hv_iter 1 b1 (hv_iter 2 a2 (hv_iter 2 b2 (hv_iter 3 a3 (hv_iter 3 b3 hs)))))]
  congr 1
  rw [hcomm 1 2 b1 a2 _ (hv_iter 2 b2 (hv_iter 3 a3 (hv_iter 3 b3 hs)))]
  rw [hcomm 0 2 b0 a2 _ (hv_iter 1 b1 (hv_iter 2 b2 (hv_iter 3 a3 (hv_iter 3 b3 hs))))]
  congr 1
  rw [hcomm 2 3 b2 a3 _ (hv_iter 3 b3 hs)]
  rw [hcomm 1 3 b1 a3 _ (hv_iter 2 b2 (hv_iter 3 b3 hs))]
  rw [hcomm 0 3 b0 a3 _ (hv_iter 1 b1 (hv_iter 2 b2 (hv_iter 3 b3 hs)))]

theorem d4Action_basis (ε : ℝ) (P : Set E4) (i : Fin 4) (s : E4 × (d4Shell 1 → E4)) :
    d4Action ε P (d4BasisVec i) s = stepPos ε P (d4BasisRoot i) s := by
  dsimp [d4Action]
  rw [d4Coord_basis i]
  fin_cases i <;> simp [iterateStep]

set_option maxHeartbeats 400000 in
/-- For every root `r ∈ d4Shell 1`, `d4Action ε P r s = stepPos ε P r s`. -/
theorem d4Action_root {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (r : d4Shell 1)
    {s : E4 × (d4Shell 1 → E4)} (hs : IsValidState ε P s) :
    d4Action ε P (r : E4) s = stepPos ε P r s := by
  have hneg : ∀ (u : d4Shell 1),
      (∀ s', IsValidState ε P s' → d4Action ε P (u : E4) s' = stepPos ε P u s') →
      ∀ s', IsValidState ε P s' →
        d4Action ε P (-(u : E4)) s' = stepPos ε P ⟨-u.1, root_neg_mem u.2⟩ s' := by
    intro u hu s' hs'
    let nu : d4Shell 1 := ⟨-u.1, root_neg_mem u.2⟩
    have h1 := d4Action_add hδ_pos hδ ks hε hreg ((mem_d4Shell_iff (m := 1)).mp u.2).1
      ((mem_d4Shell_iff (m := 1)).mp nu.2).1 hs'
    have hsum0 : (u : E4) + (nu : E4) = 0 := by dsimp [nu]; abel
    rw [hsum0, d4Action_zero, hu _ (d4Action_valid hδ_pos hδ ks hε hreg _ hs')] at h1
    have h2 := congrArg (stepPos ε P nu) h1
    rw [stepPos_rev hδ_pos hδ ks hε hreg u (d4Action_valid hδ_pos hδ ks hε hreg _ hs')] at h2
    exact h2.symm
  have htri : ∀ (u v : d4Shell 1) (hsum : (u : E4) + (v : E4) ∈ d4Shell 1),
      (∀ s', IsValidState ε P s' → d4Action ε P (u : E4) s' = stepPos ε P u s') →
      (∀ s', IsValidState ε P s' → d4Action ε P (v : E4) s' = stepPos ε P v s') →
      ∀ s', IsValidState ε P s' →
        d4Action ε P ((u : E4) + (v : E4)) s' = stepPos ε P ⟨(u : E4) + (v : E4), hsum⟩ s' := by
    intro u v hsum hu hv s' hs'
    rw [d4Action_add hδ_pos hδ ks hε hreg ((mem_d4Shell_iff (m := 1)).mp u.2).1
      ((mem_d4Shell_iff (m := 1)).mp v.2).1 hs',
      hv s' hs', hu _ (stepPos_valid hδ_pos hδ ks hε hreg v hs'),
      stepPos_tri hδ_pos hδ ks hε hreg v u (by rw [add_comm]; exact hsum) hs']
    congr 1; exact Subtype.ext (add_comm v.1 u.1)
  have hmem_vec : ∀ (z : Fin 4 → ℤ), Even (∑ k : Fin 4, z k) → ∑ k : Fin 4, z k ^ 2 = 2 →
      intVec z ∈ d4Shell 1 := fun z hev hsq => by
    rw [mem_d4Shell_iff]
    refine ⟨⟨z, fun _ => rfl, hev⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have : ∑ k : Fin 4, ‖intVec z k‖ ^ 2 = ((∑ k : Fin 4, z k ^ 2 : ℤ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => by simp [intVec, Real.norm_eq_abs, sq_abs]
    rw [this, hsq]; norm_num
  have hmk : ∀ (z : Fin 4 → ℤ) (h : intVec z ∈ d4Shell 1) (u : d4Shell 1),
      u.1 = intVec z →
      (∀ s', IsValidState ε P s' → d4Action ε P u.1 s' = stepPos ε P u s') →
      ∀ s', IsValidState ε P s' → d4Action ε P (intVec z) s' = stepPos ε P ⟨intVec z, h⟩ s' := by
    intro z h u hu hact s' hs'
    have hEq : (⟨intVec z, h⟩ : d4Shell 1) = u := Subtype.ext hu.symm
    rw [hEq, ← hu]; exact hact s' hs'
  -- The 12 positive roots via a triangle ladder from `d4BasisRoot 0..3`!
  let p01p : d4Shell 1 := ⟨intVec ![1, 1, 0, 0], hmem_vec ![1, 1, 0, 0] ⟨1, by decide⟩ (by decide)⟩
  let p01m : d4Shell 1 := ⟨intVec ![1, -1, 0, 0], hmem_vec ![1, -1, 0, 0] ⟨0, by decide⟩ (by decide)⟩
  let p12p : d4Shell 1 := ⟨intVec ![0, 1, 1, 0], hmem_vec ![0, 1, 1, 0] ⟨1, by decide⟩ (by decide)⟩
  let p23p : d4Shell 1 := ⟨intVec ![0, 0, 1, 1], hmem_vec ![0, 0, 1, 1] ⟨1, by decide⟩ (by decide)⟩
  let p02p : d4Shell 1 := ⟨intVec ![1, 0, 1, 0], hmem_vec ![1, 0, 1, 0] ⟨1, by decide⟩ (by decide)⟩
  let p02m : d4Shell 1 := ⟨intVec ![1, 0, -1, 0], hmem_vec ![1, 0, -1, 0] ⟨0, by decide⟩ (by decide)⟩
  let p13m : d4Shell 1 := ⟨intVec ![0, 1, 0, -1], hmem_vec ![0, 1, 0, -1] ⟨0, by decide⟩ (by decide)⟩
  let p03m : d4Shell 1 := ⟨intVec ![1, 0, 0, -1], hmem_vec ![1, 0, 0, -1] ⟨0, by decide⟩ (by decide)⟩
  let p03p : d4Shell 1 := ⟨intVec ![1, 0, 0, 1], hmem_vec ![1, 0, 0, 1] ⟨1, by decide⟩ (by decide)⟩
  let p13p : d4Shell 1 := ⟨intVec ![0, 1, 0, 1], hmem_vec ![0, 1, 0, 1] ⟨1, by decide⟩ (by decide)⟩
  let p12m : d4Shell 1 := ⟨intVec ![0, 1, -1, 0], hmem_vec ![0, 1, -1, 0] ⟨0, by decide⟩ (by decide)⟩
  let p23m : d4Shell 1 := ⟨intVec ![0, 0, 1, -1], hmem_vec ![0, 0, 1, -1] ⟨0, by decide⟩ (by decide)⟩
  have h01p : ∀ s', IsValidState ε P s' → d4Action ε P p01p.1 s' = stepPos ε P p01p s' :=
    hmk _ _ (d4BasisRoot 0) (by ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, intVec])
      (fun s' _ => d4Action_basis ε P 0 s')
  have h01m : ∀ s', IsValidState ε P s' → d4Action ε P p01m.1 s' = stepPos ε P p01m s' :=
    hmk _ _ (d4BasisRoot 1) (by ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, intVec])
      (fun s' _ => d4Action_basis ε P 1 s')
  have h12p : ∀ s', IsValidState ε P s' → d4Action ε P p12p.1 s' = stepPos ε P p12p s' :=
    hmk _ _ (d4BasisRoot 2) (by ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, intVec])
      (fun s' _ => d4Action_basis ε P 2 s')
  have h23p : ∀ s', IsValidState ε P s' → d4Action ε P p23p.1 s' = stepPos ε P p23p s' :=
    hmk _ _ (d4BasisRoot 3) (by ext m; fin_cases m <;> simp [d4BasisRoot, d4BasisVec, intVec])
      (fun s' _ => d4Action_basis ε P 3 s')
  have h02p : ∀ s', IsValidState ε P s' → d4Action ε P p02p.1 s' = stepPos ε P p02p s' := by
    have heq : p01m.1 + p12p.1 = p02p.1 := by ext m; fin_cases m <;> simp [p01m, p12p, p02p, intVec]
    exact hmk _ _ ⟨p01m.1 + p12p.1, heq ▸ p02p.2⟩ heq (htri p01m p12p (heq ▸ p02p.2) h01m h12p)
  have h02m : ∀ s', IsValidState ε P s' → d4Action ε P p02m.1 s' = stepPos ε P p02m s' := by
    let n12p : d4Shell 1 := ⟨-p12p.1, root_neg_mem p12p.2⟩
    have heq : p01p.1 + n12p.1 = p02m.1 := by ext m; fin_cases m <;> simp [p01p, n12p, p12p, p02m, intVec]
    exact hmk _ _ ⟨p01p.1 + n12p.1, heq ▸ p02m.2⟩ heq (htri p01p n12p (heq ▸ p02m.2) h01p (hneg p12p h12p))
  have h13m : ∀ s', IsValidState ε P s' → d4Action ε P p13m.1 s' = stepPos ε P p13m s' := by
    let n23p : d4Shell 1 := ⟨-p23p.1, root_neg_mem p23p.2⟩
    have heq : p12p.1 + n23p.1 = p13m.1 := by ext m; fin_cases m <;> simp [p12p, n23p, p23p, p13m, intVec]
    exact hmk _ _ ⟨p12p.1 + n23p.1, heq ▸ p13m.2⟩ heq (htri p12p n23p (heq ▸ p13m.2) h12p (hneg p23p h23p))
  have h03m : ∀ s', IsValidState ε P s' → d4Action ε P p03m.1 s' = stepPos ε P p03m s' := by
    let n23p : d4Shell 1 := ⟨-p23p.1, root_neg_mem p23p.2⟩
    have heq : p02p.1 + n23p.1 = p03m.1 := by ext m; fin_cases m <;> simp [p02p, n23p, p23p, p03m, intVec]
    exact hmk _ _ ⟨p02p.1 + n23p.1, heq ▸ p03m.2⟩ heq (htri p02p n23p (heq ▸ p03m.2) h02p (hneg p23p h23p))
  have h03p : ∀ s', IsValidState ε P s' → d4Action ε P p03p.1 s' = stepPos ε P p03p s' := by
    have heq : p02m.1 + p23p.1 = p03p.1 := by ext m; fin_cases m <;> simp [p02m, p23p, p03p, intVec]
    exact hmk _ _ ⟨p02m.1 + p23p.1, heq ▸ p03p.2⟩ heq (htri p02m p23p (heq ▸ p03p.2) h02m h23p)
  have h13p : ∀ s', IsValidState ε P s' → d4Action ε P p13p.1 s' = stepPos ε P p13p s' := by
    let n03m : d4Shell 1 := ⟨-p03m.1, root_neg_mem p03m.2⟩
    have heq : p01p.1 + n03m.1 = p13p.1 := by ext m; fin_cases m <;> simp [p01p, n03m, p03m, p13p, intVec]
    exact hmk _ _ ⟨p01p.1 + n03m.1, heq ▸ p13p.2⟩ heq (htri p01p n03m (heq ▸ p13p.2) h01p (hneg p03m h03m))
  have h12m : ∀ s', IsValidState ε P s' → d4Action ε P p12m.1 s' = stepPos ε P p12m s' := by
    let n23p : d4Shell 1 := ⟨-p23p.1, root_neg_mem p23p.2⟩
    have heq : p13p.1 + n23p.1 = p12m.1 := by ext m; fin_cases m <;> simp [p13p, n23p, p23p, p12m, intVec]
    exact hmk _ _ ⟨p13p.1 + n23p.1, heq ▸ p12m.2⟩ heq (htri p13p n23p (heq ▸ p12m.2) h13p (hneg p23p h23p))
  have h23m : ∀ s', IsValidState ε P s' → d4Action ε P p23m.1 s' = stepPos ε P p23m s' := by
    let n13p : d4Shell 1 := ⟨-p13p.1, root_neg_mem p13p.2⟩
    have heq : p12p.1 + n13p.1 = p23m.1 := by ext m; fin_cases m <;> simp [p12p, n13p, p13p, p23m, intVec]
    exact hmk _ _ ⟨p12p.1 + n13p.1, heq ▸ p23m.2⟩ heq (htri p12p n13p (heq ▸ p23m.2) h12p (hneg p13p h13p))
  -- Match any `r : d4Shell 1` against the 12 positive roots and their 12 negatives!
  have hmatch : ∀ (u : d4Shell 1),
      (∀ s', IsValidState ε P s' → d4Action ε P u.1 s' = stepPos ε P u s') →
      (r.1 = u.1 ∨ r.1 = -u.1) → d4Action ε P r.1 s = stepPos ε P r s := by
    intro u hu hru
    rcases hru with h | h
    · have : r = u := Subtype.ext h; rw [this]; exact hu s hs
    · have : r = ⟨-u.1, root_neg_mem u.2⟩ := Subtype.ext h
      rw [this]; exact hneg u hu s hs
  rcases ((mem_d4Shell_iff (m := 1)).mp r.2) with ⟨⟨z, hz, _⟩, hsq⟩
  have hsq_z : ∑ m : Fin 4, z m ^ 2 = 2 := by
    have : ((∑ m : Fin 4, z m ^ 2 : ℤ) : ℝ) = 2 := by
      rw [EuclideanSpace.norm_sq_eq] at hsq
      push_cast; simpa [hz, Real.norm_eq_abs, sq_abs] using hsq
    exact_mod_cast this
  have hzm : ∀ m : Fin 4, z m = -1 ∨ z m = 0 ∨ z m = 1 := by
    intro m
    have hle : z m ^ 2 ≤ 2 := by
      have := Finset.single_le_sum (f := fun t => z t ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ m)
      omega
    have : -1 ≤ z m ∧ z m ≤ 1 := by constructor <;> nlinarith
    omega
  rw [Fin.sum_univ_four] at hsq_z
  rcases hzm 0 with h0 | h0 | h0 <;> rcases hzm 1 with h1 | h1 | h1 <;>
    rcases hzm 2 with h2 | h2 | h2 <;> rcases hzm 3 with h3 | h3 | h3
  all_goals first
    | (exfalso; rw [h0, h1, h2, h3] at hsq_z; omega)
    | (refine hmatch p01p h01p (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p01p, intVec] <;> norm_num; done)
    | (refine hmatch p01p h01p (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p01p, intVec] <;> norm_num; done)
    | (refine hmatch p01m h01m (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p01m, intVec] <;> norm_num; done)
    | (refine hmatch p01m h01m (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p01m, intVec] <;> norm_num; done)
    | (refine hmatch p12p h12p (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p12p, intVec] <;> norm_num; done)
    | (refine hmatch p12p h12p (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p12p, intVec] <;> norm_num; done)
    | (refine hmatch p23p h23p (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p23p, intVec] <;> norm_num; done)
    | (refine hmatch p23p h23p (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p23p, intVec] <;> norm_num; done)
    | (refine hmatch p02p h02p (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p02p, intVec] <;> norm_num; done)
    | (refine hmatch p02p h02p (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p02p, intVec] <;> norm_num; done)
    | (refine hmatch p02m h02m (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p02m, intVec] <;> norm_num; done)
    | (refine hmatch p02m h02m (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p02m, intVec] <;> norm_num; done)
    | (refine hmatch p13m h13m (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p13m, intVec] <;> norm_num; done)
    | (refine hmatch p13m h13m (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p13m, intVec] <;> norm_num; done)
    | (refine hmatch p03m h03m (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p03m, intVec] <;> norm_num; done)
    | (refine hmatch p03m h03m (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p03m, intVec] <;> norm_num; done)
    | (refine hmatch p03p h03p (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p03p, intVec] <;> norm_num; done)
    | (refine hmatch p03p h03p (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p03p, intVec] <;> norm_num; done)
    | (refine hmatch p13p h13p (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p13p, intVec] <;> norm_num; done)
    | (refine hmatch p13p h13p (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p13p, intVec] <;> norm_num; done)
    | (refine hmatch p12m h12m (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p12m, intVec] <;> norm_num; done)
    | (refine hmatch p12m h12m (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p12m, intVec] <;> norm_num; done)
    | (refine hmatch p23m h23m (Or.inl ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p23m, intVec] <;> norm_num; done)
    | (refine hmatch p23m h23m (Or.inr ?_); ext m; fin_cases m <;> simp [hz, h0, h1, h2, h3, p23m, intVec] <;> norm_num; done)

/-- Two frames related by one matched star edge. Only the reverse edge and
the common neighbors are needed. This version also allows exact matches. -/
theorem matched_edge_drift {δ : ℝ} (hδ_pos : 0 ≤ δ) (hδ : δ ≤ 1 / 1000)
    {p : E4} {φ φ' : d4Shell 1 → E4} (r : d4Shell 1)
    (hrev : φ' ⟨-r.1, root_neg_mem r.2⟩ = p)
    (hcommon : ∀ (s : d4Shell 1) (hsr : (s : E4) - (r : E4) ∈ d4Shell 1),
      φ' ⟨(s : E4) - (r : E4), hsr⟩ = φ s)
    {O_p O_q : E4 ≃ₗᵢ[ℝ] E4}
    (hOp : ∀ t : d4Shell 1, ‖(φ t - p) - O_p (t : E4)‖ ≤ δ)
    (hOq : ∀ t : d4Shell 1, ‖(φ' t - φ r) - O_q (t : E4)‖ ≤ δ) :
    (∀ x : E4, ‖O_q x - O_p x‖ ≤ 24 * δ * ‖x‖) ∧
    (orthoToMatrix O_q).det = (orthoToMatrix O_p).det := by
  let q := φ r
  rcases root_coords_decomp r.2 with ⟨i, j, k, l, si, sj, hij, hik, hil, hjk, hjl, hkl, hsi, hsj, hr_eq⟩
  let u1 : d4Shell 1 := ⟨-r.1, root_neg_mem r.2⟩
  let u2 : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = j then -sj else if m = k then 1 else 0,
    mkRoot2_mem hjk (by rcases hsj with rfl | rfl <;> simp) (Or.inl rfl)⟩
  let u3 : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = j then -sj else if m = k then -1 else 0,
    mkRoot2_mem hjk (by rcases hsj with rfl | rfl <;> simp) (Or.inr rfl)⟩
  let u4 : d4Shell 1 := ⟨WithLp.toLp 2 fun m => if m = j then -sj else if m = l then 1 else 0,
    mkRoot2_mem hjl (by rcases hsj with rfl | rfl <;> simp) (Or.inl rfl)⟩
  have hdiff_u1 : ‖O_q u1.1 - O_p u1.1‖ ≤ 2 * δ := by
    have h1 : φ' u1 - q = -(φ r - p) := by dsimp only [u1, q]; rw [hrev]; abel
    have h2 : O_q u1.1 - O_p u1.1 = -((φ' u1 - q) - O_q u1.1) - ((φ r - p) - O_p r.1) := by
      have hOp_u1 : O_p u1.1 = -O_p r.1 := by dsimp [u1]; exact map_neg O_p r.1
      rw [hOp_u1, h1]; abel
    rw [h2, norm_sub_rev]
    calc ‖((φ r - p) - O_p r.1) - -((φ' u1 - q) - O_q u1.1)‖
        ≤ ‖(φ r - p) - O_p r.1‖ + ‖-((φ' u1 - q) - O_q u1.1)‖ := norm_sub_le _ _
      _ = ‖(φ r - p) - O_p r.1‖ + ‖(φ' u1 - q) - O_q u1.1‖ := by rw [norm_neg]
      _ ≤ δ + δ := by linarith [hOp r, hOq u1]
      _ = 2 * δ := by ring
  have hdiff_sub : ∀ (u s : d4Shell 1), (s : E4) - (r : E4) = u.1 → ‖O_q u.1 - O_p u.1‖ ≤ 3 * δ := by
    intro u s hs
    have hφ'u : φ' u = φ s := by
      have h1 := hcommon s (hs.symm ▸ u.2)
      have hEq : (⟨(s : E4) - (r : E4), hs.symm ▸ u.2⟩ : d4Shell 1) = u := Subtype.ext hs
      rwa [hEq] at h1
    have htri : O_q u.1 - O_p u.1 =
        ((φ s - p) - O_p s.1) - ((φ r - p) - O_p r.1) - ((φ' u - q) - O_q u.1) := by
      have hOpu : O_p u.1 = O_p s.1 - O_p r.1 := by rw [← hs, map_sub]
      rw [hφ'u, hOpu]; dsimp [q]; abel
    rw [htri]
    calc ‖((φ s - p) - O_p s.1) - ((φ r - p) - O_p r.1) - ((φ' u - q) - O_q u.1)‖
        ≤ ‖((φ s - p) - O_p s.1) - ((φ r - p) - O_p r.1)‖ + ‖(φ' u - q) - O_q u.1‖ := norm_sub_le _ _
      _ ≤ ‖(φ s - p) - O_p s.1‖ + ‖(φ r - p) - O_p r.1‖ + ‖(φ' u - q) - O_q u.1‖ := by
          linarith [norm_sub_le ((φ s - p) - O_p s.1) ((φ r - p) - O_p r.1)]
      _ ≤ 3 * δ := by linarith [hOp s, hOp r, hOq u]
  have hdiff_u2 : ‖O_q u2.1 - O_p u2.1‖ ≤ 3 * δ := hdiff_sub u2
    ⟨WithLp.toLp 2 fun m => if m = i then si else if m = k then 1 else 0, mkRoot2_mem hik hsi (Or.inl rfl)⟩
    (by
      ext m; simp only [PiLp.sub_apply, hr_eq, u2]
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
        rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm])
  have hdiff_u3 : ‖O_q u3.1 - O_p u3.1‖ ≤ 3 * δ := hdiff_sub u3
    ⟨WithLp.toLp 2 fun m => if m = i then si else if m = k then -1 else 0, mkRoot2_mem hik hsi (Or.inr rfl)⟩
    (by
      ext m; simp only [PiLp.sub_apply, hr_eq, u3]
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
        rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm])
  have hdiff_u4 : ‖O_q u4.1 - O_p u4.1‖ ≤ 3 * δ := hdiff_sub u4
    ⟨WithLp.toLp 2 fun m => if m = i then si else if m = l then 1 else 0, mkRoot2_mem hil hsi (Or.inl rfl)⟩
    (by
      ext m; simp only [PiLp.sub_apply, hr_eq, u4]
      rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
        rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm])
  -- Bound `‖O_q e_m - O_p e_m‖ ≤ 6 * δ` for every standard basis vector `e_m`!
  have he_k : EuclideanSpace.single k (1 : ℝ) = (1 / 2 : ℝ) • (u2.1 - u3.1) := by
    ext m; simp only [e4Single_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, u2, u3]
    rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
      rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm] <;> ring
  have he_j : EuclideanSpace.single j (1 : ℝ) = (-sj / 2 : ℝ) • (u2.1 + u3.1) := by
    ext m; simp only [e4Single_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, u2, u3]
    rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
      rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm]
    rcases hsj with rfl | rfl <;> ring
  have he_l : EuclideanSpace.single l (1 : ℝ) = u4.1 - (1 / 2 : ℝ) • (u2.1 + u3.1) := by
    ext m; simp only [e4Single_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, u2, u3, u4]
    rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
      rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm] <;> ring
  have he_i : EuclideanSpace.single i (1 : ℝ) = (-si) • (u1.1 - (1 / 2 : ℝ) • (u2.1 + u3.1)) := by
    ext m; simp only [e4Single_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply,
      smul_eq_mul, u1, u2, u3, hr_eq]
    rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;>
      rw [hm] <;> simp [hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm] <;>
      rcases hsi with h | h <;> simp [h] <;> ring
  have hD_smul : ∀ (c : ℝ) (v : E4), O_q (c • v) - O_p (c • v) = c • (O_q v - O_p v) := fun c v => by
    rw [map_smul, map_smul, smul_sub]
  have hD_add : ∀ (v w : E4), O_q (v + w) - O_p (v + w) = (O_q v - O_p v) + (O_q w - O_p w) := fun v w => by
    rw [map_add, map_add]; abel
  have hD_sub : ∀ (v w : E4), O_q (v - w) - O_p (v - w) = (O_q v - O_p v) - (O_q w - O_p w) := fun v w => by
    rw [map_sub, map_sub]; abel
  have hbasis_le : ∀ m : Fin 4, ‖O_q (EuclideanSpace.single m 1) - O_p (EuclideanSpace.single m 1)‖ ≤ 6 * δ := by
    intro m
    rcases fin4_exhaust hij hik hil hjk hjl hkl (m := m) with hm | hm | hm | hm <;> rw [hm]
    · rw [he_i, hD_smul, hD_sub, hD_smul, hD_add, norm_smul, Real.norm_eq_abs]
      have habs : |-si| = 1 := by rcases hsi with rfl | rfl <;> norm_num
      rw [habs, one_mul]
      calc ‖(O_q u1.1 - O_p u1.1) - (1 / 2 : ℝ) • ((O_q u2.1 - O_p u2.1) + (O_q u3.1 - O_p u3.1))‖
          ≤ ‖O_q u1.1 - O_p u1.1‖ + ‖(1 / 2 : ℝ) • ((O_q u2.1 - O_p u2.1) + (O_q u3.1 - O_p u3.1))‖ := norm_sub_le _ _
        _ ≤ 2 * δ + (1 / 2 : ℝ) * (‖O_q u2.1 - O_p u2.1‖ + ‖O_q u3.1 - O_p u3.1‖) := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [norm_add_le (O_q u2.1 - O_p u2.1) (O_q u3.1 - O_p u3.1)]
        _ ≤ 6 * δ := by linarith
    · rw [he_j, hD_smul, hD_add, norm_smul, Real.norm_eq_abs]
      have habs : |-sj / 2| = 1 / 2 := by rcases hsj with rfl | rfl <;> norm_num
      rw [habs]
      calc (1 / 2 : ℝ) * ‖(O_q u2.1 - O_p u2.1) + (O_q u3.1 - O_p u3.1)‖
          ≤ (1 / 2 : ℝ) * (‖O_q u2.1 - O_p u2.1‖ + ‖O_q u3.1 - O_p u3.1‖) := by
            linarith [norm_add_le (O_q u2.1 - O_p u2.1) (O_q u3.1 - O_p u3.1)]
        _ ≤ 6 * δ := by linarith
    · rw [he_k, hD_smul, hD_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * ‖(O_q u2.1 - O_p u2.1) - (O_q u3.1 - O_p u3.1)‖
          ≤ (1 / 2 : ℝ) * (‖O_q u2.1 - O_p u2.1‖ + ‖O_q u3.1 - O_p u3.1‖) := by
            linarith [norm_sub_le (O_q u2.1 - O_p u2.1) (O_q u3.1 - O_p u3.1)]
        _ ≤ 6 * δ := by linarith
    · rw [he_l, hD_sub, hD_smul, hD_add]
      calc ‖(O_q u4.1 - O_p u4.1) - (1 / 2 : ℝ) • ((O_q u2.1 - O_p u2.1) + (O_q u3.1 - O_p u3.1))‖
          ≤ ‖O_q u4.1 - O_p u4.1‖ + ‖(1 / 2 : ℝ) • ((O_q u2.1 - O_p u2.1) + (O_q u3.1 - O_p u3.1))‖ := norm_sub_le _ _
        _ ≤ 3 * δ + (1 / 2 : ℝ) * (‖O_q u2.1 - O_p u2.1‖ + ‖O_q u3.1 - O_p u3.1‖) := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [norm_add_le (O_q u2.1 - O_p u2.1) (O_q u3.1 - O_p u3.1)]
        _ ≤ 6 * δ := by linarith
  refine ⟨fun x => ?_, ?_⟩
  · have hx : x = ∑ m : Fin 4, x m • EuclideanSpace.single m (1 : ℝ) := by
      ext r'; fin_cases r' <;> simp [Fin.sum_univ_four, e4Single_apply]
    have hlin : O_q x - O_p x = ∑ m : Fin 4, x m • (O_q (EuclideanSpace.single m 1) - O_p (EuclideanSpace.single m 1)) := by
      conv_lhs => arg 1; rw [hx]
      conv_lhs => arg 2; rw [hx]
      simp only [map_sum, map_smul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => (smul_sub (x m) _ _).symm
    rw [hlin]
    calc ‖∑ m : Fin 4, x m • (O_q (EuclideanSpace.single m 1) - O_p (EuclideanSpace.single m 1))‖
        ≤ ∑ m : Fin 4, ‖x m • (O_q (EuclideanSpace.single m 1) - O_p (EuclideanSpace.single m 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin 4, (‖x‖ * (6 * δ)) := Finset.sum_le_sum fun m _ => by
          rw [norm_smul, Real.norm_eq_abs]
          have hxm : |x m| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x m
          exact mul_le_mul hxm (hbasis_le m) (norm_nonneg _) (norm_nonneg x)
      _ = 24 * δ * ‖x‖ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hsingle_norm : ∀ b : Fin 4, ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := fun b => by
      have hsq : ‖EuclideanSpace.single b (1 : ℝ)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single b]
        · simp [e4Single_apply]
        · intro k _ hkb; simp [e4Single_apply, hkb]
        · intro h; exact absurd (Finset.mem_univ b) h
      nlinarith [norm_nonneg (EuclideanSpace.single b (1 : ℝ))]
    have hA_le : ∀ a b, |orthoToMatrix O_q a b| ≤ 1 := fun a b => by
      have h1 : |(O_q (EuclideanSpace.single b 1)) a| ≤ ‖O_q (EuclideanSpace.single b 1)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (O_q (EuclideanSpace.single b 1)) a
      have h2 : ‖O_q (EuclideanSpace.single b 1)‖ = 1 := by rw [O_q.norm_map, hsingle_norm b]
      simpa [orthoToMatrix, h2] using h1
    have hB_le : ∀ a b, |orthoToMatrix O_p a b| ≤ 1 := fun a b => by
      have h1 : |(O_p (EuclideanSpace.single b 1)) a| ≤ ‖O_p (EuclideanSpace.single b 1)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (O_p (EuclideanSpace.single b 1)) a
      have h2 : ‖O_p (EuclideanSpace.single b 1)‖ = 1 := by rw [O_p.norm_map, hsingle_norm b]
      simpa [orthoToMatrix, h2] using h1
    have hdiff_mat : ∀ a b, |orthoToMatrix O_q a b - orthoToMatrix O_p a b| ≤ 6 * δ := fun a b => by
      have h1 : |(O_q (EuclideanSpace.single b 1) - O_p (EuclideanSpace.single b 1)) a| ≤
          ‖O_q (EuclideanSpace.single b 1) - O_p (EuclideanSpace.single b 1)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (O_q (EuclideanSpace.single b 1) - O_p (EuclideanSpace.single b 1)) a
      exact le_trans h1 (hbasis_le b)
    have hdet := det_fin4_diff_le (orthoToMatrix O_q) (orthoToMatrix O_p) (M := 1) (δ := 6 * δ)
      zero_le_one (by linarith) hA_le hB_le hdiff_mat
    rcases (orthoToMatrix_orth O_q).2 with hq | hq <;>
      rcases (orthoToMatrix_orth O_p).2 with hp | hp
    · rw [hq, hp]
    · rw [hq, hp] at hdet; norm_num at hdet; linarith
    · rw [hq, hp] at hdet; norm_num at hdet; linarith
    · rw [hq, hp]

/-- One-step orthogonal drift and orientation preservation under `stepPos`. -/
private theorem transportStep_ortho_drift {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {p : E4} (hp : p ∈ P)
    {φ : d4Shell 1 → E4} (hφ : ValidLabeling ε P p φ) (r : d4Shell 1)
    {O_p O_q : E4 ≃ₗᵢ[ℝ] E4}
    (hOp : ∀ t : d4Shell 1, ‖(φ t - p) - O_p (t : E4)‖ < δ)
    (hOq : ∀ t : d4Shell 1, ‖(transportStep ε P p φ r t - φ r) - O_q (t : E4)‖ < δ) :
    (∀ x : E4, ‖O_q x - O_p x‖ ≤ 24 * δ * ‖x‖) ∧
    (orthoToMatrix O_q).det = (orthoToMatrix O_p).det := by
  have hsp := transportStep_spec hδ_pos hδ ks hε hreg hp hφ r
  exact matched_edge_drift hδ_pos.le hδ r hsp.2.1 hsp.2.2
    (fun t => (hOp t).le) (fun t => (hOq t).le)

theorem transportStep_pos {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) {p : E4} (hp : p ∈ P)
    {φ : d4Shell 1 → E4} (hφ : ValidLabelingPos ε P p φ) (r : d4Shell 1) :
    ValidLabelingPos ε P (φ r) (transportStep ε P p φ r) := by
  have hsp := transportStep_spec hδ_pos hδ ks hε hreg hp hφ.1 r
  have hqP : φ r ∈ P := (hφ.1.1 r).1
  obtain ⟨_, _, hp_star⟩ := regular_star_properties hδ_pos hδ ks hε hreg hp
  obtain ⟨_, _, hq_star⟩ := regular_star_properties hδ_pos hδ ks hε hreg hqP
  obtain ⟨_, O_p, hOp, hOp_det⟩ := hp_star φ hφ.1
  obtain ⟨_, O_q, hOq, _⟩ := hq_star _ hsp.1
  have hdet_eq := (transportStep_ortho_drift hδ_pos hδ ks hε hreg hp hφ.1 r hOp hOq).2
  have hOq_det : (orthoToMatrix O_q).det = 1 := hdet_eq.trans (hOp_det hφ)
  have hdet_c := labelingOrientDet_close (le_of_lt hδ_pos) hδ (fun t => le_of_lt (hOq t))
  rw [hOq_det, mul_one, abs_le] at hdet_c
  exact ⟨hsp.1, by linarith⟩

theorem d4Action_pos {δ : ℝ} (hδ_pos : 0 < δ) (hδ : δ ≤ 1 / 1000)
    (ks : StarScale δ) {ε : ℝ} (hε : ε ≤ ks.ε₀) {P : Set E4}
    (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (v : E4)
    {s : E4 × (d4Shell 1 → E4)} (hs_mem : s.1 ∈ P) (hs_pos : ValidLabelingPos ε P s.1 s.2) :
    (d4Action ε P v s).1 ∈ P ∧ ValidLabelingPos ε P (d4Action ε P v s).1 (d4Action ε P v s).2 := by
  have hiter : ∀ (u : d4Shell 1) (n : ℕ) (s' : E4 × (d4Shell 1 → E4)),
      s'.1 ∈ P → ValidLabelingPos ε P s'.1 s'.2 →
      ((stepPos ε P u)^[n] s').1 ∈ P ∧
        ValidLabelingPos ε P ((stepPos ε P u)^[n] s').1 ((stepPos ε P u)^[n] s').2 := by
    intro u n
    induction n with
    | zero => intro s' h1 h2; exact ⟨h1, h2⟩
    | succ n ih =>
      intro s' h1 h2
      rw [Function.iterate_succ_apply']
      rcases ih s' h1 h2 with ⟨ih1, ih2⟩
      exact ⟨(ih2.1.1 u).1, transportStep_pos hδ_pos hδ ks hε hreg ih1 ih2 u⟩
  have hit : ∀ (u : d4Shell 1) (k : ℤ) (s' : E4 × (d4Shell 1 → E4)),
      s'.1 ∈ P → ValidLabelingPos ε P s'.1 s'.2 →
      (iterateStep ε P u k s').1 ∈ P ∧
        ValidLabelingPos ε P (iterateStep ε P u k s').1 (iterateStep ε P u k s').2 := by
    intro u k s' h1 h2
    cases k with
    | ofNat n => exact hiter u n s' h1 h2
    | negSucc n => exact hiter ⟨-u.1, root_neg_mem u.2⟩ (n + 1) s' h1 h2
  dsimp [d4Action]
  rcases hit _ _ s hs_mem hs_pos with ⟨h3a, h3b⟩
  rcases hit _ _ _ h3a h3b with ⟨h2a, h2b⟩
  rcases hit _ _ _ h2a h2b with ⟨h1a, h1b⟩
  exact hit _ _ _ h1a h1b

/-- Every `w ∈ D₄` with `‖w‖² ≤ 4` is either `0`, a single root, or a sum of two roots. -/
private theorem exists_two_roots_of_norm_sq_le_four {w : E4} (hw : w ∈ D4) (hsq : ‖w‖ ^ 2 ≤ 4) :
    w = 0 ∨ w ∈ d4Shell 1 ∨ ∃ r₁ r₂ : d4Shell 1, w = (r₁ : E4) + (r₂ : E4) := by
  rcases hw with ⟨z, hz, ⟨m, hm⟩⟩
  have hsq_z : ∑ i : Fin 4, z i ^ 2 ≤ 4 := by
    have : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq] at hsq
      push_cast; simpa [hz, Real.norm_eq_abs, sq_abs] using hsq
    exact_mod_cast this
  have hzm : ∀ i : Fin 4, z i = -2 ∨ z i = -1 ∨ z i = 0 ∨ z i = 1 ∨ z i = 2 := by
    intro i
    have hle : z i ^ 2 ≤ 4 := by
      have := Finset.single_le_sum (f := fun t => z t ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ i)
      omega
    have : -2 ≤ z i ∧ z i ≤ 2 := by constructor <;> nlinarith
    omega
  have hmem_vec : ∀ (a : Fin 4 → ℤ), Even (∑ k : Fin 4, a k) → ∑ k : Fin 4, a k ^ 2 = 2 →
      intVec a ∈ d4Shell 1 := fun a hev ha => by
    rw [mem_d4Shell_iff]
    refine ⟨⟨a, fun _ => rfl, hev⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have : ∑ k : Fin 4, ‖intVec a k‖ ^ 2 = ((∑ k : Fin 4, a k ^ 2 : ℤ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => by simp [intVec, Real.norm_eq_abs, sq_abs]
    rw [this, ha]; norm_num
  have hsum_even : Even (∑ i : Fin 4, z i ^ 2) := by
    rw [Fin.sum_univ_four] at hm ⊢
    have hdiff : Even ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - (z 0 + z 1 + z 2 + z 3)) := by
      have h1 : ∀ t : ℤ, Even (t ^ 2 - t) := fun t => by
        rcases Int.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
        · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
      have heq : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - (z 0 + z 1 + z 2 + z 3) =
          (z 0 ^ 2 - z 0) + (z 1 ^ 2 - z 1) + (z 2 ^ 2 - z 2) + (z 3 ^ 2 - z 3) := by ring
      rw [heq]; exact (((h1 (z 0)).add (h1 (z 1))).add (h1 (z 2))).add (h1 (z 3))
    rcases hdiff with ⟨k, hk⟩
    exact ⟨m + k, by omega⟩
  rcases hsum_even with ⟨q, hq⟩
  have hsum_nn : 0 ≤ ∑ i : Fin 4, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq_cases with rfl | rfl | rfl
  · left
    ext i
    have hi0 : z i ^ 2 = 0 := by
      have h1 := Finset.single_le_sum (f := fun t => z t ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 := sq_nonneg (z i)
      omega
    have hzi : z i = 0 := by nlinarith
    rw [hz i, hzi]; simp
  · right; left
    rw [mem_d4Shell_iff]
    refine ⟨⟨z, hz, ⟨m, hm⟩⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have : ∑ i : Fin 4, ‖w i‖ ^ 2 = ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ => by simp [hz i, Real.norm_eq_abs, sq_abs]
    rw [this, hq]; norm_num
  · right; right
    -- Either one coordinate has `|z i| = 2` and others `0`, OR all four have `|z i| = 1`!
    rw [Fin.sum_univ_four] at hq
    by_cases hall1 : ∀ i : Fin 4, z i = 1 ∨ z i = -1
    · refine ⟨⟨intVec ![z 0, z 1, 0, 0], hmem_vec ![z 0, z 1, 0, 0]
          (by rcases hall1 0 with h0 | h0 <;> rcases hall1 1 with h1 | h1 <;> rw [h0, h1]
              · exact ⟨1, by decide⟩
              · exact ⟨0, by decide⟩
              · exact ⟨0, by decide⟩
              · exact ⟨-1, by decide⟩)
          (by rcases hall1 0 with h0 | h0 <;> rcases hall1 1 with h1 | h1 <;> rw [h0, h1] <;> decide)⟩,
        ⟨intVec ![0, 0, z 2, z 3], hmem_vec ![0, 0, z 2, z 3]
          (by rcases hall1 2 with h2 | h2 <;> rcases hall1 3 with h3 | h3 <;> rw [h2, h3]
              · exact ⟨1, by decide⟩
              · exact ⟨0, by decide⟩
              · exact ⟨0, by decide⟩
              · exact ⟨-1, by decide⟩)
          (by rcases hall1 2 with h2 | h2 <;> rcases hall1 3 with h3 | h3 <;> rw [h2, h3] <;> decide)⟩, ?_⟩
      ext i; fin_cases i <;> simp [hz, intVec]
    · push Not at hall1
      rcases hall1 with ⟨i₀, hi₀⟩
      have h2case : (z 0 = 2 ∨ z 0 = -2) ∨ (z 1 = 2 ∨ z 1 = -2) ∨ (z 2 = 2 ∨ z 2 = -2) ∨ (z 3 = 2 ∨ z 3 = -2) := by
        have h0 := hzm 0; have h1 := hzm 1; have h2 := hzm 2; have h3 := hzm 3
        by_contra hnot; push Not at hnot
        have hb0 : z 0 ^ 2 ≤ 1 := by rcases h0 with h | h | h | h | h <;> simp_all
        have hb1 : z 1 ^ 2 ≤ 1 := by rcases h1 with h | h | h | h | h <;> simp_all
        have hb2 : z 2 ^ 2 ≤ 1 := by rcases h2 with h | h | h | h | h <;> simp_all
        have hb3 : z 3 ^ 2 ≤ 1 := by rcases h3 with h | h | h | h | h <;> simp_all
        have ha0 : z 0 ^ 2 = 1 := by linarith
        have ha1 : z 1 ^ 2 = 1 := by linarith
        have ha2 : z 2 ^ 2 = 1 := by linarith
        have ha3 : z 3 ^ 2 = 1 := by linarith
        have hi : z i₀ ^ 2 = 1 := by fin_cases i₀ <;> assumption
        have := hzm i₀
        rcases this with h | h | h | h | h <;> simp_all
      rcases h2case with (h0 | h0) | (h1 | h1) | (h2 | h2) | (h3 | h3)
      · have hz123 : z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 := by
          have : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 0 := by rw [h0] at hq; omega
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        refine ⟨⟨intVec ![1, 1, 0, 0], hmem_vec ![1, 1, 0, 0] ⟨1, by decide⟩ (by decide)⟩,
          ⟨intVec ![1, -1, 0, 0], hmem_vec ![1, -1, 0, 0] ⟨0, by decide⟩ (by decide)⟩,
          by ext i; fin_cases i <;> simp [hz, h0, hz123, intVec] <;> norm_num⟩
      · have hz123 : z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 := by
          have : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 0 := by rw [h0] at hq; omega
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        refine ⟨⟨intVec ![-1, 1, 0, 0], hmem_vec ![-1, 1, 0, 0] ⟨0, by decide⟩ (by decide)⟩,
          ⟨intVec ![-1, -1, 0, 0], hmem_vec ![-1, -1, 0, 0] ⟨-1, by decide⟩ (by decide)⟩,
          by ext i; fin_cases i <;> simp [hz, h0, hz123, intVec] <;> norm_num⟩
      · have hz023 : z 0 = 0 ∧ z 2 = 0 ∧ z 3 = 0 := by
          have : z 0 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 0 := by rw [h1] at hq; omega
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        refine ⟨⟨intVec ![1, 1, 0, 0], hmem_vec ![1, 1, 0, 0] ⟨1, by decide⟩ (by decide)⟩,
          ⟨intVec ![-1, 1, 0, 0], hmem_vec ![-1, 1, 0, 0] ⟨0, by decide⟩ (by decide)⟩,
          by ext i; fin_cases i <;> simp [hz, h1, hz023, intVec] <;> norm_num⟩
      · have hz023 : z 0 = 0 ∧ z 2 = 0 ∧ z 3 = 0 := by
          have : z 0 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 0 := by rw [h1] at hq; omega
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        refine ⟨⟨intVec ![1, -1, 0, 0], hmem_vec ![1, -1, 0, 0] ⟨0, by decide⟩ (by decide)⟩,
          ⟨intVec ![-1, -1, 0, 0], hmem_vec ![-1, -1, 0, 0] ⟨-1, by decide⟩ (by decide)⟩,
          by ext i; fin_cases i <;> simp [hz, h1, hz023, intVec] <;> norm_num⟩
      · have hz013 : z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 := by
          have : z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2 = 0 := by rw [h2] at hq; omega
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        refine ⟨⟨intVec ![0, 0, 1, 1], hmem_vec ![0, 0, 1, 1] ⟨1, by decide⟩ (by decide)⟩,
          ⟨intVec ![0, 0, 1, -1], hmem_vec ![0, 0, 1, -1] ⟨0, by decide⟩ (by decide)⟩,
          by ext i; fin_cases i <;> simp [hz, h2, hz013, intVec] <;> norm_num⟩
      · have hz013 : z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 := by
          have : z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2 = 0 := by rw [h2] at hq; omega
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        refine ⟨⟨intVec ![0, 0, -1, 1], hmem_vec ![0, 0, -1, 1] ⟨0, by decide⟩ (by decide)⟩,
          ⟨intVec ![0, 0, -1, -1], hmem_vec ![0, 0, -1, -1] ⟨-1, by decide⟩ (by decide)⟩,
          by ext i; fin_cases i <;> simp [hz, h2, hz013, intVec] <;> norm_num⟩
      · have hz012 : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 := by
          have : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by rw [h3] at hq; omega
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        refine ⟨⟨intVec ![0, 0, 1, 1], hmem_vec ![0, 0, 1, 1] ⟨1, by decide⟩ (by decide)⟩,
          ⟨intVec ![0, 0, -1, 1], hmem_vec ![0, 0, -1, 1] ⟨0, by decide⟩ (by decide)⟩,
          by ext i; fin_cases i <;> simp [hz, h3, hz012, intVec] <;> norm_num⟩
      · have hz012 : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 := by
          have : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by rw [h3] at hq; omega
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        refine ⟨⟨intVec ![0, 0, 1, -1], hmem_vec ![0, 0, 1, -1] ⟨0, by decide⟩ (by decide)⟩,
          ⟨intVec ![0, 0, -1, -1], hmem_vec ![0, 0, -1, -1] ⟨-1, by decide⟩ (by decide)⟩,
          by ext i; fin_cases i <;> simp [hz, h3, hz012, intVec] <;> norm_num⟩

/-- Canonical gradient field of a coned-cell piecewise-affine interpolant `interpD4 f`:
equals `cellSimplexGrad f v t σ` on every open simplex interior `cellSimplexInt v t σ`
(`v ∈ D₄`) and `1 ∈ SO(4)` on the measure-zero cell-boundary skeleton. -/
def canonicalChartGrad (f : E4 → E4) (x : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  if h : ∃ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool), x ∈ cellSimplexInt (v : E4) t σ then
    let v := Classical.choose h
    let t := Classical.choose (Classical.choose_spec h)
    let σ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    cellSimplexGrad f (v : E4) t σ
  else 1

theorem canonicalChartGrad_eq_simplexInt (f : E4 → E4) {v : E4} (hv : v ∈ D4)
    (t : Fin 3) (σ : Fin 4 → Bool) {x : E4} (hx : x ∈ cellSimplexInt v t σ) :
    canonicalChartGrad f x = cellSimplexGrad f v t σ := by
  have hex : ∃ (v' : D4) (t' : Fin 3) (σ' : Fin 4 → Bool), x ∈ cellSimplexInt (v' : E4) t' σ' :=
    ⟨⟨v, hv⟩, t, σ, hx⟩
  unfold canonicalChartGrad
  rw [dif_pos hex]
  set v' := Classical.choose hex
  set t' := Classical.choose (Classical.choose_spec hex)
  set σ' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  have hx' : x ∈ cellSimplexInt (v' : E4) t' σ' :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  rcases cellSimplexInt_disjoint v'.2 hv t' t σ' σ hx' hx with ⟨hv_eq, rfl, rfl⟩
  change cellSimplexGrad f v'.1 t' σ' = cellSimplexGrad f v t' σ'
  rw [hv_eq]

/-- Joint measurability of `canonicalChartGrad (Y ω) x i j` on `Ω × E4` whenever vertex evaluations
`ω ↦ Y ω v` (`v ∈ D₄`) are measurable. -/
theorem canonicalChartGrad_measurable_prod {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → E4 → E4) (hY : ∀ v ∈ D4, Measurable (fun ω => Y ω v)) (i j : Fin 4) :
    Measurable (fun p : Ω × E4 => canonicalChartGrad (Y p.1) p.2 i j) := by
  haveI : Countable D4 := by
    let emb : D4 → (Fin 4 → ℤ) := fun v => Classical.choose v.2
    have hemb : Function.Injective emb := fun a b hab => Subtype.ext (by
      ext k
      have hk : Classical.choose a.2 k = Classical.choose b.2 k := congrFun hab k
      rw [(Classical.choose_spec a.2).1 k, (Classical.choose_spec b.2).1 k, hk])
    exact Function.Injective.countable hemb
  let Idx := D4 × Fin 3 × (Fin 4 → Bool)
  let U : Idx → Set E4 := fun idx => cellSimplexInt (idx.1 : E4) idx.2.1 idx.2.2
  let g : Idx → Ω → ℝ := fun idx ω => cellSimplexGrad (Y ω) (idx.1 : E4) idx.2.1 idx.2.2 i j
  have hg_meas : ∀ idx : Idx, Measurable (g idx) := by
    intro ⟨v, t, σ⟩
    dsimp [g, cellSimplexGrad]
    refine Finset.measurable_sum Finset.univ fun k _ => Measurable.mul ?_ measurable_const
    have hcoord : ∀ w ∈ D4, Measurable (fun ω => Y ω w i) := fun w hw =>
      (EuclideanSpace.proj i).continuous.measurable.comp (hY w hw)
    have h1 : Measurable (fun ω => Y ω ((v : E4) + orbitVertex t k (σ k)) i) :=
      hcoord _ (d4_add_mem_s2 v.2 (orbitVertex_mem_D4 t k (σ k)))
    have hmean : Measurable (fun ω => (cellMean (Y ω) (v : E4) t) i) := by
      have heq : ∀ ω, (cellMean (Y ω) (v : E4) t) i =
          (1 / 8 : ℝ) * ∑ l : Fin 4, (Y ω ((v : E4) + orbitVertex t l true) i +
            Y ω ((v : E4) + orbitVertex t l false) i) := fun ω => by
        simp [cellMean, Fin.sum_univ_four]; ring
      simp_rw [heq]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ => ?_)
      exact (hcoord _ (d4_add_mem_s2 v.2 (orbitVertex_mem_D4 t l true))).add
        (hcoord _ (d4_add_mem_s2 v.2 (orbitVertex_mem_D4 t l false)))
    exact h1.sub hmean
  intro S hS
  have hpre : (fun p : Ω × E4 => canonicalChartGrad (Y p.1) p.2 i j) ⁻¹' S =
      (⋃ idx : Idx, (g idx ⁻¹' S) ×ˢ U idx) ∪
      (((fun _ : Ω => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ⁻¹' S) ×ˢ (⋃ idx : Idx, U idx)ᶜ) := by
    ext ⟨ω, x⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_prod, Set.mem_compl_iff]
    by_cases hex : ∃ idx : Idx, x ∈ U idx
    · rcases hex with ⟨⟨v, t, σ⟩, hmem⟩
      have hgrad := canonicalChartGrad_eq_simplexInt (Y ω) v.2 t σ hmem
      constructor
      · intro h
        left; refine ⟨⟨v, t, σ⟩, ?_, hmem⟩
        dsimp [g]; rwa [← hgrad]
      · rintro (⟨⟨v', t', σ'⟩, hg', hmem'⟩ | ⟨_, hnot⟩)
        · rcases cellSimplexInt_disjoint v'.2 v.2 t' t σ' σ hmem' hmem with ⟨hv_eq, rfl, rfl⟩
          have hv_sub : v' = v := Subtype.ext hv_eq
          subst hv_sub
          rw [hgrad]; exact hg'
        · exact absurd ⟨⟨v, t, σ⟩, hmem⟩ hnot
    · have hnot : ¬ ∃ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool), x ∈ cellSimplexInt (v : E4) t σ := by
        rintro ⟨v, t, σ, h⟩; exact hex ⟨⟨v, t, σ⟩, h⟩
      have hgrad : canonicalChartGrad (Y ω) x = 1 := by
        unfold canonicalChartGrad; rw [dif_neg hnot]
      constructor
      · intro h; right; exact ⟨by rwa [← hgrad], hex⟩
      · rintro (⟨idx, _, hmem⟩ | ⟨h1, _⟩)
        · exact absurd ⟨idx, hmem⟩ hex
        · rwa [hgrad]
  rw [hpre]
  refine MeasurableSet.union
    (MeasurableSet.iUnion fun idx => (hg_meas idx hS).prod (cellSimplexInt_isOpen _ _ _).measurableSet)
    ((measurable_const hS).prod (MeasurableSet.iUnion fun idx =>
      (cellSimplexInt_isOpen _ _ _).measurableSet).compl)

/-- Exact algebraic identity: the average of `det(cellSimplexGrad f v t σ)` over the 16 coned
simplices of cell `(v, t)` (weighted by simplex volume `1/24`) equals `deformedCellVol`! -/
theorem deformedCellVol_eq_sum_simplexGrad_det (f : E4 → E4) (v : E4) (t : Fin 3) :
    ∑ σ : Fin 4 → Bool, (1 / 24 : ℝ) * (cellSimplexGrad f v t σ).det =
      deformedCellVol (fun i σ => f (v + orbitVertex t i σ)) := by
  let m := cellMean f v t
  let a : Fin 4 → Bool → E4 := fun i b => f (v + orbitVertex t i b) - m
  have hdet_σ : ∀ σ : Fin 4 → Bool,
      (cellSimplexGrad f v t σ).det =
        (∏ i : Fin 4, (if σ i then (1 : ℝ) else -1)) *
          (Matrix.of fun r (i : Fin 4) => a i (σ i) r).det := by
    intro σ
    let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r (i : Fin 4) => a i (σ i) r
    let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i : Fin 4 => if σ i then (1 : ℝ) else -1
    have hfac : cellSimplexGrad f v t σ = W * D * (orbitAxisMat t)ᵀ := by
      ext r c
      rw [Matrix.mul_apply]
      simp only [D, Matrix.mul_diagonal, cellSimplexGrad, Matrix.of_apply, W, orbitAxisMat,
        Matrix.transpose_apply, a, m]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
      (orbitAxisMat_orth t).2.2, mul_one, mul_comm]
  simp_rw [hdet_σ, ← Finset.mul_sum]
  have hsum_det' : ∑ σ : Fin 4 → Bool,
      (∏ i : Fin 4, (if σ i then (1 : ℝ) else -1)) *
        (Matrix.of fun r (i : Fin 4) => a i (σ i) r).det =
      (Matrix.of fun r (i : Fin 4) => (a i true - a i false) r).det := by
    simp_rw [Matrix.det_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
    have hfactor : ∑ σ : Fin 4 → Bool,
        (∏ i : Fin 4, (if σ i then (1 : ℝ) else -1)) *
          (((Equiv.Perm.sign p : ℤ) : ℝ) * ∏ i : Fin 4, a i (σ i) (p i)) =
        ((Equiv.Perm.sign p : ℤ) : ℝ) *
          ∑ σ : Fin 4 → Bool, ∏ i : Fin 4, ((if σ i then (1 : ℝ) else -1) * a i (σ i) (p i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by rw [Finset.prod_mul_distrib]; ring
    rw [hfactor]
    congr 1
    rw [← Fintype.prod_sum (fun (i : Fin 4) (b : Bool) => (if b then (1 : ℝ) else -1) * a i b (p i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [hsum_det']
  unfold deformedCellVol
  have hscale : (Matrix.of fun r (i : Fin 4) => (a i true - a i false) r) =
      (2 : ℝ) • (Matrix.of fun r (i : Fin 4) => ((1 / 2 : ℝ) • (f (v + orbitVertex t i true) - f (v + orbitVertex t i false))) r) := by
    ext r i; simp only [Matrix.smul_apply, Matrix.of_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a]; ring
  rw [hscale, Matrix.det_smul, Fintype.card_fin]
  ring

/-- Operator norm bound `‖A x‖ ≤ frobNorm A * ‖x‖` for any `4 × 4` matrix `A`. -/
private theorem norm_toEuclideanLin_le_frobNorm (A : Matrix (Fin 4) (Fin 4) ℝ) (x : E4) :
    ‖A.toEuclideanLin x‖ ≤ frobNorm A * ‖x‖ := by
  have hnn : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 ≤ (frobNorm A * ‖x‖) ^ 2 := by
    rw [mul_pow, frobNorm, Real.sq_sqrt hnn]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [toEuclideanLin_apply_coord, Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) (fun c => A r c) (fun c => x c)
    simpa only [Real.norm_eq_abs, sq_abs] using hcs
  have hfn : 0 ≤ frobNorm A := Real.sqrt_nonneg _
  have hprod_nn : 0 ≤ frobNorm A * ‖x‖ := mul_nonneg hfn (norm_nonneg x)
  nlinarith [norm_nonneg (A.toEuclideanLin x)]

/-- Frobenius-norm and determinant closeness of `cellSimplexGrad f v t σ` to `orthoToMatrix O`
when all 8 vertices of cell `(v, t)` match `f v + O (orbitVertex t i σ)` within `M`. -/
private theorem cellSimplexGrad_close_ortho (f : E4 → E4) (v : E4) (t : Fin 3) (σ : Fin 4 → Bool)
    (O : E4 ≃ₗᵢ[ℝ] E4) {M : ℝ} (hM : 0 ≤ M)
    (hvert : ∀ (i : Fin 4) (b : Bool), ‖(f (v + orbitVertex t i b) - f v) - O (orbitVertex t i b)‖ ≤ M) :
    frobNorm (cellSimplexGrad f v t σ - orthoToMatrix O) ≤ 4 * M := by
  -- Mean error: `‖(cellMean f v t - f v) - O (orbitCenter t)‖ ≤ M`!
  have hmean_err : ‖(cellMean f v t - f v) - O (orbitCenter t)‖ ≤ M := by
    have hsum_vert : ∑ i : Fin 4, (orbitVertex t i true + orbitVertex t i false) = (8 : ℝ) • orbitCenter t := by
      have hterm : ∀ i : Fin 4, orbitVertex t i true + orbitVertex t i false = (2 : ℝ) • orbitCenter t := fun i => by
        simp only [orbitVertex, cellVertex0, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_one_smul]
        rw [show (2 : ℝ) • orbitCenter t = orbitCenter t + orbitCenter t by rw [two_smul]]
        abel
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ext r; simp; ring
    have hde : (cellMean f v t - f v) - O (orbitCenter t) =
        (1 / 8 : ℝ) • ∑ i : Fin 4,
          (((f (v + orbitVertex t i true) - f v) - O (orbitVertex t i true)) +
           ((f (v + orbitVertex t i false) - f v) - O (orbitVertex t i false))) := by
      have h1 : (1 / 8 : ℝ) • ∑ _i : Fin 4, (f v + f v) = f v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ext r; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, nsmul_eq_mul]; ring
      have h2 : (1 / 8 : ℝ) • ∑ i : Fin 4, (O (orbitVertex t i true) + O (orbitVertex t i false)) = O (orbitCenter t) := by
        have hsumO : ∑ i : Fin 4, (O (orbitVertex t i true) + O (orbitVertex t i false)) =
            O (∑ i : Fin 4, (orbitVertex t i true + orbitVertex t i false)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_add O _ _).symm
        rw [hsumO, hsum_vert, map_smul, smul_smul]; norm_num
      conv_lhs => rw [cellMean, ← h1, ← h2]
      rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by abel
    rw [hde, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 8 : ℝ) * ‖∑ i : Fin 4,
            (((f (v + orbitVertex t i true) - f v) - O (orbitVertex t i true)) +
             ((f (v + orbitVertex t i false) - f v) - O (orbitVertex t i false)))‖
        ≤ (1 / 8 : ℝ) * ∑ i : Fin 4,
            (‖(f (v + orbitVertex t i true) - f v) - O (orbitVertex t i true)‖ +
             ‖(f (v + orbitVertex t i false) - f v) - O (orbitVertex t i false)‖) := by
          gcongr
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => norm_add_le _ _)
      _ ≤ (1 / 8 : ℝ) * ∑ _i : Fin 4, (M + M) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => add_le_add (hvert i true) (hvert i false)) (by norm_num)
      _ = M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Write `cellSimplexGrad f v t σ - orthoToMatrix O = D * (orbitAxisMat t)ᵀ`
  let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r (i : Fin 4) =>
    ((if σ i then (1 : ℝ) else -1) •
      ((f (v + orbitVertex t i (σ i)) - cellMean f v t) - O (orbitVertex t i (σ i) - orbitCenter t))) r
  have hfac : cellSimplexGrad f v t σ - orthoToMatrix O = D * (orbitAxisMat t)ᵀ := by
    have hOU : orthoToMatrix O = (orthoToMatrix O * orbitAxisMat t) * (orbitAxisMat t)ᵀ := by
      rw [Matrix.mul_assoc, (orbitAxisMat_orth t).2.1, Matrix.mul_one]
    have hOU_entry : ∀ r i, (orthoToMatrix O * orbitAxisMat t) r i = (O (orbitAxis t i)) r := fun r i => by
      rw [Matrix.mul_apply]
      have h1 : ∑ k : Fin 4, orthoToMatrix O r k * orbitAxisMat t k i =
          ((orthoToMatrix O).toEuclideanLin (orbitAxis t i)) r := by
        rw [toEuclideanLin_apply_coord]; rfl
      rw [h1, orthoToMatrix_apply]
    ext r c
    rw [Matrix.sub_apply, hOU, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [hOU_entry]
    simp only [cellSimplexGrad, Matrix.of_apply, D, orbitAxisMat, Matrix.transpose_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvsub : orbitVertex t i (σ i) - orbitCenter t = (if σ i then (1 : ℝ) else -1) • orbitAxis t i :=
      orbitVertex_sub_center t i (σ i)
    rw [hvsub, map_smul]
    cases σ i <;>
      simp only [ite_true, Bool.false_eq_true, ite_false, one_smul, neg_one_smul,
        PiLp.neg_apply, PiLp.sub_apply, one_mul, neg_one_mul] <;> ring
  rw [hfac, frobNorm]
  -- Orthogonal right-multiplication preserves Frobenius norm squared!
  have hU_orth : ∀ w : Fin 4 → ℝ, ∑ c : Fin 4, (∑ i : Fin 4, w i * (orbitAxisMat t)ᵀ i c) ^ 2 =
      ∑ i : Fin 4, w i ^ 2 := by
    intro w
    have hdot : ∑ c : Fin 4, (∑ i : Fin 4, w i * (orbitAxisMat t)ᵀ i c) ^ 2 =
        dotProduct (orbitAxisMat t *ᵥ w) (orbitAxisMat t *ᵥ w) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sq, Matrix.mulVec, dotProduct]
      congr 1 <;> (refine Finset.sum_congr rfl fun i _ => ?_; simp [Matrix.transpose_apply, mul_comm])
    rw [hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      show (orbitAxisMat t)ᵀ * orbitAxisMat t = 1 from (orbitAxisMat_orth t).1,
      Matrix.vecMul_one, dotProduct]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hfrob_eq : ∑ r : Fin 4, ∑ c : Fin 4, ((D * (orbitAxisMat t)ᵀ) r c) ^ 2 =
      ∑ i : Fin 4, ∑ r : Fin 4, (D r i) ^ 2 := by
    have h1 : ∑ r : Fin 4, ∑ c : Fin 4, ((D * (orbitAxisMat t)ᵀ) r c) ^ 2 =
        ∑ r : Fin 4, ∑ i : Fin 4, (D r i) ^ 2 :=
      Finset.sum_congr rfl fun r _ => by simpa only [Matrix.mul_apply] using hU_orth (fun i => D r i)
    rw [h1, Finset.sum_comm]
  rw [hfrob_eq]
  have hcol_le : ∀ i : Fin 4, ∑ r : Fin 4, (D r i) ^ 2 ≤ (2 * M) ^ 2 := by
    intro i
    let e : E4 := (f (v + orbitVertex t i (σ i)) - cellMean f v t) - O (orbitVertex t i (σ i) - orbitCenter t)
    have he_norm : ‖e‖ ≤ 2 * M := by
      have hde : e = ((f (v + orbitVertex t i (σ i)) - f v) - O (orbitVertex t i (σ i))) -
          ((cellMean f v t - f v) - O (orbitCenter t)) := by
        dsimp [e]; rw [map_sub]; abel
      rw [hde]
      calc ‖((f (v + orbitVertex t i (σ i)) - f v) - O (orbitVertex t i (σ i))) -
            ((cellMean f v t - f v) - O (orbitCenter t))‖
          ≤ ‖(f (v + orbitVertex t i (σ i)) - f v) - O (orbitVertex t i (σ i))‖ +
            ‖(cellMean f v t - f v) - O (orbitCenter t)‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hvert i (σ i)) hmean_err
        _ = 2 * M := by ring
    have hsum_eq : ∑ r : Fin 4, (D r i) ^ 2 = ‖e‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [D, e]
      cases σ i <;>
        simp only [ite_true, Bool.false_eq_true, ite_false, sq_abs] <;> ring
    rw [hsum_eq]; nlinarith [norm_nonneg e]
  have htot : ∑ i : Fin 4, ∑ r : Fin 4, (D r i) ^ 2 ≤ (4 * M) ^ 2 := by
    calc ∑ i : Fin 4, ∑ r : Fin 4, (D r i) ^ 2
        ≤ ∑ _i : Fin 4, (2 * M) ^ 2 := Finset.sum_le_sum fun i _ => hcol_le i
      _ = (4 * M) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, htot⟩

/-- Every `x ∈ ℝ⁴` lies within Euclidean distance `1` of some lattice point `w ∈ D₄`
(covering radius of `D₄` is `1`). -/
private theorem exists_d4_dist_le_one (x : E4) : ∃ w ∈ D4, ‖x - w‖ ≤ 1 := by
  rcases delaunayCell_cover x with ⟨v, hv, t, hxt⟩
  let lam : Fin 4 → ℝ := fun i => ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ
  have hl1 : ∑ i : Fin 4, |lam i| ≤ 1 := hxt
  rcases Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun i => |lam i|) Finset.univ_nonempty with
    ⟨i₀, _, hi₀_max⟩
  let b : Bool := decide (0 ≤ lam i₀)
  refine ⟨v + orbitVertex t i₀ b, d4_add_mem_s2 hv (orbitVertex_mem_D4 t i₀ b), ?_⟩
  have hsq : ‖x - (v + orbitVertex t i₀ b)‖ ^ 2 ≤ 1 := by
    have hsub : x - (v + orbitVertex t i₀ b) =
        (x - (v + orbitCenter t)) - (if b then (1 : ℝ) else -1) • orbitAxis t i₀ := by
      have := orbitVertex_sub_center t i₀ b
      rw [← this]; abel
    rw [hsub, norm_sub_sq_real, norm_smul, (orbitAxis_orthonormal t).1 i₀, mul_one]
    have hs_sq : ‖(if b then (1 : ℝ) else -1)‖ ^ 2 = 1 := by cases b <;> norm_num
    rw [hs_sq, inner_smul_right]
    have hproj : (if b then (1 : ℝ) else -1) * lam i₀ = |lam i₀| := by
      dsimp [b]
      by_cases h : 0 ≤ lam i₀
      · simp [decide_eq_true h, abs_of_nonneg h]
      · simp [decide_eq_false h, abs_of_neg (lt_of_not_ge h)]
    change ‖x - (v + orbitCenter t)‖ ^ 2 - 2 * ((if b then (1 : ℝ) else -1) * lam i₀) + 1 ≤ 1
    rw [hproj]
    have hnorm_sq : ‖x - (v + orbitCenter t)‖ ^ 2 = ∑ i : Fin 4, |lam i| ^ 2 := by
      have h1 := EuclideanSpace.norm_sq_eq (x - (v + orbitCenter t))
      let U := orbitAxisMat t
      have h2 : ‖x - (v + orbitCenter t)‖ ^ 2 =
          dotProduct (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp) (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
          show (Uᵀ)ᵀ * Uᵀ = 1 by rw [Matrix.transpose_transpose]; exact (orbitAxisMat_orth t).2.1,
          Matrix.vecMul_one, dotProduct, h1]
        refine Finset.sum_congr rfl fun r _ => by simp [Real.norm_eq_abs, sq_abs, sq]
      rw [h2, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoord : (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp) i = lam i := by
        dsimp only [lam]
        rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [U, orbitAxisMat, Matrix.transpose_apply, mul_comm]
      rw [hcoord, sq_abs, sq]
    rw [hnorm_sq]
    have hsum_le : ∑ i : Fin 4, |lam i| ^ 2 ≤ |lam i₀| := by
      calc ∑ i : Fin 4, |lam i| ^ 2
          ≤ ∑ i : Fin 4, (|lam i₀| * |lam i|) := Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hi₀_max i (Finset.mem_univ i)) (abs_nonneg _)
        _ = |lam i₀| * ∑ i : Fin 4, |lam i| := by rw [← Finset.mul_sum]
        _ ≤ |lam i₀| * 1 := mul_le_mul_of_nonneg_left hl1 (abs_nonneg _)
        _ = |lam i₀| := mul_one _
    linarith [abs_nonneg (lam i₀)]
  nlinarith [norm_nonneg (x - (v + orbitVertex t i₀ b))]

/-- Closed characterization of `cellSimplex v t σ` as an intersection of 5 closed half-spaces. -/
theorem cellSimplex_isClosed (v : E4) (t : Fin 3) (σ : Fin 4 → Bool) :
    IsClosed (cellSimplex v t σ) := by
  have heq : cellSimplex v t σ =
      (⋂ i : Fin 4, {x : E4 | 0 ≤ (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ}) ∩
      {x : E4 | ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ ≤ 1} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨lam, hlam_nn, hlam_sum, rfl⟩
      have hinner : ∀ i : Fin 4,
          (if σ i then (1 : ℝ) else -1) *
            ⟪v + orbitCenter t + (∑ j : Fin 4, lam j • ((if σ j then (1 : ℝ) else -1) • orbitAxis t j)) -
              (v + orbitCenter t), orbitAxis t i⟫_ℝ = lam i := by
        intro i
        simp only [add_sub_cancel_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t).1 i]; cases σ i <;> simp
        · intro j _ hji; rw [(orbitAxis_orthonormal t).2 j i hji, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hinner]; exact ⟨hlam_nn, hlam_sum⟩
    · rintro ⟨hnn, hsum⟩
      let lam : Fin 4 → ℝ := fun i => (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ
      refine ⟨lam, hnn, hsum, ?_⟩
      have hdecomp : x - (v + orbitCenter t) =
          ∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i := by
        let U := orbitAxisMat t
        have hUUt := (orbitAxisMat_orth t).2.1
        ext r
        have hmul : (U *ᵥ (Uᵀ *ᵥ (x - (v + orbitCenter t)).ofLp)) r = (x - (v + orbitCenter t)) r := by
          rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
        rw [← hmul, Matrix.mulVec, dotProduct]
        have hsum' : (∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i).ofLp r =
            ∑ i : Fin 4, ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ * orbitAxis t i r := by
          simp [Fin.sum_univ_four]
        rw [hsum']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [U, orbitAxisMat, Matrix.of_apply, Matrix.transpose_apply, Pi.star_apply, star_trivial]
        rw [mul_comm]
      have hsmul : ∀ i : Fin 4,
          lam i • ((if σ i then (1 : ℝ) else -1) • orbitAxis t i) =
          ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i := fun i => by
        rw [smul_smul]; dsimp [lam]; cases σ i <;> simp
      simp_rw [hsmul, ← hdecomp]; abel
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

private theorem cellVertex0_mem_D4_s2 (k : Fin 24) (i : Fin 4) (b : Bool) : cellVertex0 k i b ∈ D4 := by
  by_cases hk : k.val < 8
  · let idx : Fin 4 := ⟨k.val / 2, by omega⟩
    let sc : ℤ := if k.val % 2 = 0 then 1 else -1
    let sb : ℤ := if b then 1 else -1
    let z : Fin 4 → ℤ := fun j => (if j = idx then sc else 0) + (if j = i then sb else 0)
    refine ⟨z, fun j => ?_, ?_⟩
    · simp only [cellVertex0, cellCenter0, cellAxis0, hk, ↓reduceDIte, ↓reduceIte, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, z, Int.cast_add]
      congr 1
      · by_cases hji : j = idx
        · simp [hji, sc, idx]
        · simp [hji, sc, idx]
      · by_cases hji : j = i <;> cases b <;> simp [hji, sb]
    · rw [Finset.sum_add_distrib]
      have h1 : ∑ j : Fin 4, (if j = idx then sc else 0) = sc := by
        rw [Finset.sum_ite_eq' Finset.univ idx (fun _ => sc)]; simp
      have h2 : ∑ j : Fin 4, (if j = i then sb else 0) = sb := by
        rw [Finset.sum_ite_eq' Finset.univ i (fun _ => sb)]; simp
      rw [h1, h2]
      have hsc : sc = 1 ∨ sc = -1 := by dsimp [sc]; split_ifs <;> simp
      have hsb : sb = 1 ∨ sb = -1 := by dsimp [sb]; cases b <;> simp
      rcases hsc with h | h <;> rcases hsb with h' | h' <;> rw [h, h']
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨-1, by decide⟩
  · let m : ℕ := k.val - 8
    let sc : Fin 4 → ℤ := fun j => if (m / (2 ^ j.val)) % 2 = 0 then 1 else -1
    let p : ℤ := sc 0 * sc 1 * sc 2 * sc 3
    let flip : ℤ := if i = 0 ∧ p = 1 then -1 else 1
    let sb : ℤ := if b then 1 else -1
    let hmat : Fin 4 → Fin 4 → ℤ := fun i' j =>
      match i', j with
      | 0, _ => 1
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 | 2, 3 => -1
      | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => -1 | 3, 3 => 1
    let z : Fin 4 → ℤ := fun j => ((1 + sb * flip * hmat i j) / 2) * sc j
    have hsc_c : ∀ j : Fin 4, cellCenter0 k j = (sc j : ℝ) / 2 := fun j => by
      simp only [cellCenter0, hk, ↓reduceDIte, sc, m]; split_ifs <;> norm_num
    have hH : ∀ j : Fin 4, 2 * H4Mat i j = (hmat i j : ℝ) := by
      have hall : ∀ i' j : Fin 4, 2 * H4Mat i' j = (hmat i' j : ℝ) := fun i' j => by
        fin_cases i' <;> fin_cases j <;> simp [H4Mat, hmat] <;> norm_num
      exact hall i
    have hp_eq : (2 * cellCenter0 k 0) * (2 * cellCenter0 k 1) * (2 * cellCenter0 k 2) * (2 * cellCenter0 k 3) = (p : ℝ) := by
      simp only [hsc_c, p]; push_cast; ring
    have hflip_eq : (if i = 0 ∧ (2 * cellCenter0 k 0) * (2 * cellCenter0 k 1) * (2 * cellCenter0 k 2) * (2 * cellCenter0 k 3) = 1
        then (-1 : ℝ) else 1) = (flip : ℝ) := by
      rw [hp_eq]; dsimp [flip]
      by_cases h : i = 0 ∧ p = 1
      · simp [h]
      · simp [h]
    have hterm_pm : ∀ j : Fin 4, sb * flip * hmat i j = 1 ∨ sb * flip * hmat i j = -1 := fun j => by
      have h1 : sb = 1 ∨ sb = -1 := by dsimp [sb]; cases b <;> simp
      have h2 : flip = 1 ∨ flip = -1 := by dsimp [flip]; split_ifs <;> simp
      have h3all : ∀ i' j' : Fin 4, hmat i' j' = 1 ∨ hmat i' j' = -1 := fun i' j' => by
        fin_cases i' <;> fin_cases j' <;> simp [hmat]
      have h3 := h3all i j
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h1, h2, h3] <;> simp
    refine ⟨z, fun j => ?_, ?_⟩
    · simp only [cellVertex0, cellAxis0, hk, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hflip_eq, hH j, hsc_c j]
      have hsb_r : (if b then (1 : ℝ) else -1) = (sb : ℝ) := by dsimp [sb]; cases b <;> norm_num
      rw [hsb_r]
      rcases hterm_pm j with ht | ht
      · have hzr : (z j : ℝ) = (sc j : ℝ) := by dsimp [z]; rw [ht]; norm_num
        have htr : (sb : ℝ) * (flip : ℝ) * (hmat i j : ℝ) = 1 := by exact_mod_cast ht
        rw [hzr]; linear_combination ((sc j : ℝ) / 2) * htr
      · have hzr : (z j : ℝ) = 0 := by dsimp [z]; rw [ht]; norm_num
        have htr : (sb : ℝ) * (flip : ℝ) * (hmat i j : ℝ) = -1 := by exact_mod_cast ht
        rw [hzr]; linear_combination ((sc j : ℝ) / 2) * htr
    · have hpar : ∀ j : Fin 4, Even (z j - (1 + sb * flip * hmat i j) / 2) := fun j => by
        dsimp [z]
        have h1 : sc j = 1 ∨ sc j = -1 := by dsimp [sc]; split_ifs <;> simp
        rcases h1 with h1 | h1 <;> rw [h1]
        · exact ⟨0, by ring⟩
        · exact ⟨-((1 + sb * flip * hmat i j) / 2), by ring⟩
      have hsum_half : Even (∑ j : Fin 4, (1 + sb * flip * hmat i j) / 2) := by
        have h1 : sb * flip = 1 ∨ sb * flip = -1 := by
          have ha : sb = 1 ∨ sb = -1 := by dsimp [sb]; cases b <;> simp
          have hb' : flip = 1 ∨ flip = -1 := by dsimp [flip]; split_ifs <;> simp
          rcases ha with ha | ha <;> rcases hb' with hb' | hb' <;> rw [ha, hb'] <;> simp
        rw [Fin.sum_univ_four]
        rcases h1 with h1 | h1 <;> rw [h1] <;> fin_cases i <;> simp only [hmat]
        all_goals first | exact ⟨2, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
      have hdiff : Even ((∑ j : Fin 4, z j) - ∑ j : Fin 4, (1 + sb * flip * hmat i j) / 2) := by
        rw [← Finset.sum_sub_distrib, Fin.sum_univ_four]
        exact (((hpar 0).add (hpar 1)).add (hpar 2)).add (hpar 3)
      rcases hsum_half with ⟨a, ha⟩; rcases hdiff with ⟨b', hb'⟩
      exact ⟨a + b', by omega⟩

set_option maxHeartbeats 400000 in
private theorem cellAxis0_det_eq_one (k : Fin 24) :
    (Matrix.of fun r (c : Fin 4) => cellAxis0 k c r).det = 1 := by
  rw [det_fin_four_eq]
  fin_cases k <;> simp [cellAxis0, cellCenter0, H4Mat] <;> norm_num

set_option maxHeartbeats 600000 in
/-- Local `(1/20)`-orthogonal approximation on every unit ball `closedBall x₀ 1` for `interpD4 f`. -/
private theorem exists_canonicalChart_hloc {δ : ℝ} (hδ_pos : 0 < δ) (hδ_small : δ ≤ 1 / 1000000)
    (f : E4 → E4) (O_can : D4 → (E4 ≃ₗᵢ[ℝ] E4))
    (hO_can_close : ∀ (v : D4) (r : d4Shell 1), ‖(f (v.1 + r.1) - f v.1) - O_can v r.1‖ < δ)
    (hv_close_le4 : ∀ {v : E4}, v ∈ D4 → ∀ {O_v : E4 ≃ₗᵢ[ℝ] E4},
      (∀ r : d4Shell 1, ‖(f (v + r.1) - f v) - O_v r.1‖ < δ) →
      ∀ {w : E4}, w ∈ D4 → ‖w‖ ^ 2 ≤ 4 → ‖(f (v + w) - f v) - O_v w‖ ≤ 38 * δ)
    (hv_multi_drift : ∀ (v₀ v : D4) (x : E4),
      ‖O_can v x - O_can v₀ x‖ ≤
        24 * ((∑ i : Fin 4, Int.natAbs (d4Coord (v.1 - v₀.1) i) : ℕ) : ℝ) * δ * ‖x‖)
    (hcv_norm : ∀ (k : Fin 24) (i : Fin 4) (b : Bool), ‖cellVertex0 k i b‖ ^ 2 ≤ 4) :
    ∀ x₀ : E4, ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x ∈ Metric.closedBall x₀ 1, ∀ y ∈ Metric.closedBall x₀ 1,
      ‖(O.symm (interpD4 f x - interpD4 f x₀) - (x - x₀)) -
        (O.symm (interpD4 f y - interpD4 f x₀) - (y - x₀))‖ ≤ (1 / 20 : ℝ) * ‖x - y‖ := by
  let Y : E4 → E4 := interpD4 f
  intro x₀
  rcases delaunayCell_cover x₀ with ⟨v₀, hv₀, t₀, hx₀t₀⟩
  let v0 : D4 := ⟨v₀, hv₀⟩
  let O := O_can v0
  refine ⟨O, fun x hx y hy => ?_⟩
  let g : E4 → E4 := fun z => O.symm (Y z) - z
  have hgsub : (O.symm (Y x - Y x₀) - (x - x₀)) - (O.symm (Y y - Y x₀) - (y - x₀)) = g x - g y := by
    dsimp [g]; rw [map_sub, map_sub]; abel
  change ‖(O.symm (Y x - Y x₀) - (x - x₀)) - (O.symm (Y y - Y x₀) - (y - x₀))‖ ≤ (1 / 20 : ℝ) * ‖x - y‖
  rw [hgsub]
  have hg_cont : Continuous g := (O.symm.continuous.comp (interpD4_continuous f)).sub continuous_id
  have horbit_norm : ∀ t : Fin 3, ‖orbitCenter t‖ = 1 := fun t => by
    have hsq : ‖orbitCenter t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      match t with
      | ⟨0, _⟩ => change ∑ i : Fin 4, ‖(orbitCenter 0) i‖ ^ 2 = 1; rw [orbitCenter_eq_vec 0]; simp [Fin.sum_univ_four]
      | ⟨1, _⟩ => change ∑ i : Fin 4, ‖(orbitCenter 1) i‖ ^ 2 = 1; rw [orbitCenter_eq_vec 1]; simp [Fin.sum_univ_four]; norm_num
      | ⟨2, _⟩ => change ∑ i : Fin 4, ‖(orbitCenter 2) i‖ ^ 2 = 1; rw [orbitCenter_eq_vec 2]; simp [Fin.sum_univ_four]; norm_num
    nlinarith [norm_nonneg (orbitCenter t)]
  have hx0_v0 : ‖x₀ - v₀‖ ≤ 2 := by
    have h1 : ‖x₀ - (v₀ + orbitCenter t₀)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using delaunayCell_subset_closedBall v₀ t₀ hx₀t₀
    have h2 : x₀ - v₀ = (x₀ - (v₀ + orbitCenter t₀)) + orbitCenter t₀ := by abel
    rw [h2]; linarith [norm_add_le (x₀ - (v₀ + orbitCenter t₀)) (orbitCenter t₀), horbit_norm t₀]
  let B : ℕ := Nat.ceil (‖x₀‖ + 6)
  let V : Finset E4 := (d4IntBox B).image intVec
  let F : Finset (E4 × Fin 3 × (Fin 4 → Bool)) :=
    (V ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 4 → Bool)))).filter
      fun p => p.1 ∈ D4 ∧ ‖p.1 - v₀‖ ≤ 5
  have hF_cover : ∀ z ∈ Metric.closedBall x₀ 1, ∃ p ∈ F, z ∈ cellSimplex p.1 p.2.1 p.2.2 := by
    intro z hz
    rcases delaunayCell_cover z with ⟨v, hv, t, hzt⟩
    let σ : Fin 4 → Bool := fun i => decide (0 ≤ ⟪z - (v + orbitCenter t), orbitAxis t i⟫_ℝ)
    have hz_simp : z ∈ cellSimplex v t σ := by
      let lam : Fin 4 → ℝ := fun i => (if σ i then (1 : ℝ) else -1) * ⟪z - (v + orbitCenter t), orbitAxis t i⟫_ℝ
      have hlam_eq : ∀ i : Fin 4, lam i = |⟪z - (v + orbitCenter t), orbitAxis t i⟫_ℝ| := fun i => by
        dsimp [lam, σ]
        by_cases h : 0 ≤ ⟪z - (v + orbitCenter t), orbitAxis t i⟫_ℝ
        · simp [decide_eq_true h, abs_of_nonneg h]
        · simp [decide_eq_false h, abs_of_neg (lt_of_not_ge h)]
      refine ⟨lam, fun i => by rw [hlam_eq i]; exact abs_nonneg _, by simp_rw [hlam_eq]; exact hzt, ?_⟩
      have hdecomp : z - (v + orbitCenter t) =
          ∑ i : Fin 4, ⟪z - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i := by
        let U := orbitAxisMat t
        have hUUt := (orbitAxisMat_orth t).2.1
        ext r
        have hmul : (U *ᵥ (Uᵀ *ᵥ (z - (v + orbitCenter t)).ofLp)) r = (z - (v + orbitCenter t)) r := by
          rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
        rw [← hmul, Matrix.mulVec, dotProduct]
        have hsum' : (∑ i : Fin 4, ⟪z - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i).ofLp r =
            ∑ i : Fin 4, ⟪z - (v + orbitCenter t), orbitAxis t i⟫_ℝ * orbitAxis t i r := by
          simp [Fin.sum_univ_four]
        rw [hsum']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [U, orbitAxisMat, Matrix.of_apply, Matrix.transpose_apply, Pi.star_apply, star_trivial]
        rw [mul_comm]
      have hsmul : ∀ i : Fin 4,
          lam i • ((if σ i then (1 : ℝ) else -1) • orbitAxis t i) =
          ⟪z - (v + orbitCenter t), orbitAxis t i⟫_ℝ • orbitAxis t i := fun i => by
        rw [smul_smul]; dsimp [lam]; cases σ i <;> simp
      simp_rw [hsmul, ← hdecomp]; abel
    have hzc : ‖z - (v + orbitCenter t)‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using delaunayCell_subset_closedBall v t hzt
    have hzx0 : ‖z - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hzv : ‖z - v‖ ≤ 2 := by
      have h1 : z - v = (z - (v + orbitCenter t)) + orbitCenter t := by abel
      rw [h1]; linarith [norm_add_le (z - (v + orbitCenter t)) (orbitCenter t), horbit_norm t]
    have hvv0 : ‖v - v₀‖ ≤ 5 := by
      have h1 : v - v₀ = -(z - v) + (z - x₀) + (x₀ - v₀) := by abel
      rw [h1]
      have a := norm_add_le (-(z - v) + (z - x₀)) (x₀ - v₀)
      have b := norm_add_le (-(z - v)) (z - x₀)
      rw [norm_neg] at b; linarith
    have hvV : v ∈ V := by
      have hv_norm : ‖v‖ ≤ ‖x₀‖ + 3 := by
        have h1 : v = x₀ + (z - x₀) - (z - v) := by abel
        rw [h1]
        linarith [norm_sub_le (x₀ + (z - x₀)) (z - v), norm_add_le x₀ (z - x₀)]
      rcases hv with ⟨zv, hzv', hev⟩
      rw [Finset.mem_image]
      refine ⟨zv, ?_, by ext i; exact (hzv' i).symm⟩
      simp only [d4IntBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      refine ⟨fun i => ?_, Int.even_iff.mp hev⟩
      have hzi : |(zv i : ℝ)| ≤ ‖v‖ := by rw [← hzv' i]; exact PiLp.norm_apply_le v i
      have hB : ‖x₀‖ + 6 ≤ (B : ℝ) := Nat.le_ceil _
      have hleB : |(zv i : ℝ)| ≤ (B : ℝ) := by linarith
      rw [abs_le] at hleB
      exact ⟨by exact_mod_cast hleB.1, by exact_mod_cast hleB.2⟩
    exact ⟨(v, t, σ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvV, Finset.mem_product.mpr
      ⟨Finset.mem_univ t, Finset.mem_univ σ⟩⟩, hv, hvv0⟩, hz_simp⟩
  have hF_lip : ∀ p ∈ F, ∀ a ∈ cellSimplex p.1 p.2.1 p.2.2, ∀ b ∈ cellSimplex p.1 p.2.1 p.2.2,
      ‖g a - g b‖ ≤ (1 / 20 : ℝ) * ‖a - b‖ := by
    intro ⟨v, t, σ⟩ hp a ha b hb
    have hvD4 : v ∈ D4 := (Finset.mem_filter.mp hp).2.1
    have hvv0 : ‖v - v₀‖ ≤ 5 := (Finset.mem_filter.mp hp).2.2
    let vD : D4 := ⟨v, hvD4⟩
    have hYa : Y a = cellMean f v t + (cellSimplexGrad f v t σ).toEuclideanLin (a - (v + orbitCenter t)) := by
      dsimp only [Y]
      rw [interpD4_eq_cellInterp f hvD4 t (cellSimplex_subset_delaunayCell v t σ ha),
        cellInterp_eq_affine_on_simplex f v t σ ha]
    have hYb : Y b = cellMean f v t + (cellSimplexGrad f v t σ).toEuclideanLin (b - (v + orbitCenter t)) := by
      dsimp only [Y]
      rw [interpD4_eq_cellInterp f hvD4 t (cellSimplex_subset_delaunayCell v t σ hb),
        cellInterp_eq_affine_on_simplex f v t σ hb]
    have hYab : Y a - Y b = (cellSimplexGrad f v t σ).toEuclideanLin (a - b) := by
      rw [hYa, hYb]; simp only [add_sub_add_left_eq_sub, ← map_sub]
      congr 1; abel
    have hgab : ‖g a - g b‖ = ‖(cellSimplexGrad f v t σ).toEuclideanLin (a - b) - O (a - b)‖ := by
      have h1 : g a - g b = O.symm ((Y a - Y b) - O (a - b)) := by
        dsimp [g]; rw [map_sub, map_sub, O.symm_apply_apply]; abel
      rw [h1, O.symm.norm_map, hYab]
    rw [hgab]
    have hfrob := cellSimplexGrad_close_ortho f v t σ (O_can vD) (by linarith)
      (fun i s => hv_close_le4 hvD4 (hO_can_close vD) (orbitVertex_mem_D4 t i s) (hcv_norm (orbitCellIdx t) i s))
    have hpart1 : ‖(cellSimplexGrad f v t σ).toEuclideanLin (a - b) - O_can vD (a - b)‖ ≤ 152 * δ * ‖a - b‖ := by
      have hsub_lin : (cellSimplexGrad f v t σ).toEuclideanLin (a - b) - O_can vD (a - b) =
          (cellSimplexGrad f v t σ - orthoToMatrix (O_can vD)).toEuclideanLin (a - b) := by
        rw [← orthoToMatrix_apply (O_can vD) (a - b)]
        ext r; simp only [PiLp.sub_apply, toEuclideanLin_apply_coord, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hsub_lin]
      have hle := norm_toEuclideanLin_le_frobNorm (cellSimplexGrad f v t σ - orthoToMatrix (O_can vD)) (a - b)
      calc ‖(cellSimplexGrad f v t σ - orthoToMatrix (O_can vD)).toEuclideanLin (a - b)‖
          ≤ frobNorm (cellSimplexGrad f v t σ - orthoToMatrix (O_can vD)) * ‖a - b‖ := hle
        _ ≤ (4 * (38 * δ)) * ‖a - b‖ := mul_le_mul_of_nonneg_right hfrob (norm_nonneg _)
        _ = 152 * δ * ‖a - b‖ := by ring
    have hcoord_sum : (∑ i : Fin 4, Int.natAbs (d4Coord (v - v₀) i) : ℕ) ≤ 50 := by
      rcases d4_sub_mem_s2 hvD4 hv₀ with ⟨zd, hzd, ⟨md, hmd⟩⟩
      have hfz : ∀ i : Fin 4, ⌊v i - v₀ i⌋ = zd i := fun i => by
        have h1 : ⌊(v - v₀) i⌋ = zd i := by rw [hzd i, Int.floor_intCast]
        simpa [PiLp.sub_apply] using h1
      have hzb : ∀ i : Fin 4, -5 ≤ zd i ∧ zd i ≤ 5 := fun i => by
        have h1 : |(zd i : ℝ)| ≤ 5 := by
          rw [← hzd i]; exact le_trans (PiLp.norm_apply_le (v - v₀) i) hvv0
        rw [abs_le] at h1
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      rw [Fin.sum_univ_four] at hmd
      have hdiv : (zd 0 + zd 1 + zd 2 + zd 3) / 2 = md := by omega
      have hc0 : d4Coord (v - v₀) 0 = md - zd 2 := by simp [d4Coord, hfz, hdiv]
      have hc1 : d4Coord (v - v₀) 1 = zd 0 - (md - zd 2) := by simp [d4Coord, hfz, hdiv]
      have hc2 : d4Coord (v - v₀) 2 = zd 2 - zd 3 := by simp [d4Coord, hfz, hdiv]
      have hc3 : d4Coord (v - v₀) 3 = zd 3 := by simp [d4Coord, hfz, hdiv]
      rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]
      have h0 := hzb 0; have h1 := hzb 1; have h2 := hzb 2; have h3 := hzb 3
      omega
    have hpart2 : ‖O_can vD (a - b) - O (a - b)‖ ≤ 1200 * δ * ‖a - b‖ := by
      have hd := hv_multi_drift v0 vD (a - b)
      have hnat : ((∑ i : Fin 4, Int.natAbs (d4Coord (v - v₀) i) : ℕ) : ℝ) ≤ 50 := by exact_mod_cast hcoord_sum
      have h1 : 24 * ((∑ i : Fin 4, Int.natAbs (d4Coord (v - v₀) i) : ℕ) : ℝ) * δ * ‖a - b‖ ≤
          24 * 50 * δ * ‖a - b‖ := by
        gcongr
      linarith
    have htri : (cellSimplexGrad f v t σ).toEuclideanLin (a - b) - O (a - b) =
        ((cellSimplexGrad f v t σ).toEuclideanLin (a - b) - O_can vD (a - b)) +
        (O_can vD (a - b) - O (a - b)) := by abel
    rw [htri]
    calc ‖((cellSimplexGrad f v t σ).toEuclideanLin (a - b) - O_can vD (a - b)) +
          (O_can vD (a - b) - O (a - b))‖
        ≤ ‖(cellSimplexGrad f v t σ).toEuclideanLin (a - b) - O_can vD (a - b)‖ +
          ‖O_can vD (a - b) - O (a - b)‖ := norm_add_le _ _
      _ ≤ 152 * δ * ‖a - b‖ + 1200 * δ * ‖a - b‖ := add_le_add hpart1 hpart2
      _ ≤ (1 / 20 : ℝ) * ‖a - b‖ := by nlinarith [norm_nonneg (a - b)]
  let γ : ℝ → E4 := fun t => y + t • (x - y)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall x₀ 1 := by
    intro t ⟨ht0, ht1⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hconv : γ t - x₀ = (1 - t) • (y - x₀) + t • (x - x₀) := by
      ext r; simp [γ]; ring
    rw [hconv]
    have hyn : ‖y - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hxn : ‖x - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    calc ‖(1 - t) • (y - x₀) + t • (x - x₀)‖
        ≤ ‖(1 - t) • (y - x₀)‖ + ‖t • (x - x₀)‖ := norm_add_le _ _
      _ = (1 - t) * ‖y - x₀‖ + t * ‖x - x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 := by nlinarith
      _ = 1 := by ring
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | ‖g (γ t) - g (γ 0)‖ ≤ (1 / 20 : ℝ) * t * ‖x - y‖}
  have h0A : (0 : ℝ) ∈ A := ⟨Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  have hA_bdd : BddAbove A := ⟨1, fun _ ht => ht.1.2⟩
  have hA_closed : IsClosed A :=
    isClosed_Icc.inter (isClosed_le ((hg_cont.comp hγ_cont).sub continuous_const).norm (by fun_prop))
  let tstar := sSup A
  have htstar_mem : tstar ∈ A := hA_closed.csSup_mem ⟨0, h0A⟩ hA_bdd
  have htstar_eq1 : tstar = 1 := by
    by_contra hne
    have hlt : tstar < 1 := lt_of_le_of_ne htstar_mem.1.2 hne
    let seq : ℕ → ℝ := fun n => tstar + (1 - tstar) / ((n : ℝ) + 1)
    have hseq_gt : ∀ n : ℕ, tstar < seq n := fun n => by
      dsimp [seq]; have : 0 < (1 - tstar) / ((n : ℝ) + 1) := by positivity
      linarith
    have hseq_le1 : ∀ n : ℕ, seq n ≤ 1 := fun n => by
      dsimp [seq]
      have h1 : (1 - tstar) / ((n : ℝ) + 1) ≤ 1 - tstar :=
        div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hseq_tendsto : Tendsto seq atTop (nhds tstar) := by
      have h0 : Tendsto (fun n : ℕ => (1 - tstar) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    have hpick : ∀ n : ℕ, ∃ p ∈ F, γ (seq n) ∈ cellSimplex p.1 p.2.1 p.2.2 := fun n =>
      hF_cover (γ (seq n)) (hγ_ball (seq n) ⟨by linarith [htstar_mem.1.1, hseq_gt n], hseq_le1 n⟩)
    choose pf hpf_mem hpf_in using hpick
    have hex_inf : ∃ p₀ ∈ F, Set.Infinite {n : ℕ | pf n = p₀} := by
      by_contra hall
      push Not at hall
      have huniv_fin : (Set.univ : Set ℕ).Finite := by
        have hsub : (Set.univ : Set ℕ) ⊆ ⋃ p ∈ F, {n : ℕ | pf n = p} := fun n _ =>
          Set.mem_biUnion (hpf_mem n) rfl
        exact (F.finite_toSet.biUnion hall).subset hsub
      exact Set.infinite_univ huniv_fin
    rcases hex_inf with ⟨p₀, hp₀F, hinf⟩
    have hgt_ex : ∀ N : ℕ, ∃ n ≥ N, pf n = p₀ := fun N => by
      rcases hinf.exists_gt N with ⟨n, hn, hgt⟩
      exact ⟨n, le_of_lt hgt, hn⟩
    choose next hnext_ge hnext_eq using hgt_ex
    have hγ_tstar_in : γ tstar ∈ cellSimplex p₀.1 p₀.2.1 p₀.2.2 := by
      have hlim : Tendsto (fun k : ℕ => γ (seq (next k))) atTop (nhds (γ tstar)) :=
        (hγ_cont.tendsto tstar).comp (hseq_tendsto.comp (tendsto_atTop_mono hnext_ge tendsto_id))
      exact (cellSimplex_isClosed p₀.1 p₀.2.1 p₀.2.2).mem_of_tendsto hlim
        (Eventually.of_forall fun k => by rw [← hnext_eq k]; exact hpf_in (next k))
    let n₀ := next 0
    have hn₀_in : γ (seq n₀) ∈ cellSimplex p₀.1 p₀.2.1 p₀.2.2 := by
      rw [← hnext_eq 0]; exact hpf_in n₀
    have hstep := hF_lip p₀ hp₀F (γ (seq n₀)) hn₀_in (γ tstar) hγ_tstar_in
    have hγdiff : ‖γ (seq n₀) - γ tstar‖ = (seq n₀ - tstar) * ‖x - y‖ := by
      have : γ (seq n₀) - γ tstar = (seq n₀ - tstar) • (x - y) := by
        dsimp [γ]; rw [sub_smul]; abel
      rw [this, norm_smul, Real.norm_of_nonneg (by linarith [hseq_gt n₀])]
    rw [hγdiff] at hstep
    have hn₀_A : seq n₀ ∈ A := by
      refine ⟨⟨by linarith [htstar_mem.1.1, hseq_gt n₀], hseq_le1 n₀⟩, ?_⟩
      have htri : g (γ (seq n₀)) - g (γ 0) = (g (γ (seq n₀)) - g (γ tstar)) + (g (γ tstar) - g (γ 0)) := by abel
      rw [htri]
      calc ‖(g (γ (seq n₀)) - g (γ tstar)) + (g (γ tstar) - g (γ 0))‖
          ≤ ‖g (γ (seq n₀)) - g (γ tstar)‖ + ‖g (γ tstar) - g (γ 0)‖ := norm_add_le _ _
        _ ≤ (1 / 20 : ℝ) * ((seq n₀ - tstar) * ‖x - y‖) + (1 / 20 : ℝ) * tstar * ‖x - y‖ :=
            add_le_add hstep htstar_mem.2
        _ = (1 / 20 : ℝ) * seq n₀ * ‖x - y‖ := by ring
    linarith [le_csSup hA_bdd hn₀_A, hseq_gt n₀]
  have h1A : (1 : ℝ) ∈ A := htstar_eq1 ▸ htstar_mem
  simpa [γ] using h1A.2

private theorem cellCenter0_norm_eq_one (k : Fin 24) : ‖cellCenter0 k‖ = 1 := by
  have hsq : ‖cellCenter0 k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    by_cases hk : k.val < 8
    · let idx : Fin 4 := ⟨k.val / 2, by omega⟩
      rw [Finset.sum_eq_single idx]
      · simp only [cellCenter0, hk, ↓reduceDIte, idx, ↓reduceIte]; split_ifs <;> norm_num
      · intro j _ hj; simp [cellCenter0, hk, idx, hj]
      · intro h; exact absurd (Finset.mem_univ idx) h
    · have hterm : ∀ j : Fin 4, ‖cellCenter0 k j‖ ^ 2 = 1 / 4 := fun j => by
        simp only [cellCenter0, hk, ↓reduceDIte]; split_ifs <;> norm_num
      simp_rw [hterm]; norm_num
  nlinarith [norm_nonneg (cellCenter0 k)]

private theorem cellAxis0_norm_eq_one (k : Fin 24) (i : Fin 4) : ‖cellAxis0 k i‖ = 1 := by
  have hsq : ‖cellAxis0 k i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    by_cases hk : k.val < 8
    · rw [Finset.sum_eq_single i]
      · simp [cellAxis0, hk]
      · intro j _ hj; simp [cellAxis0, hk, hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · have hterm : ∀ j : Fin 4, ‖cellAxis0 k i j‖ ^ 2 = 1 / 4 := fun j => by
        have hc : (cellCenter0 k j) ^ 2 = 1 / 4 := by
          simp only [cellCenter0, hk, ↓reduceDIte]; split_ifs <;> norm_num
        have hH : (2 * H4Mat i j) ^ 2 = 1 := by
          fin_cases i <;> fin_cases j <;> simp [H4Mat] <;> norm_num
        have hfl : (if i = 0 ∧ (2 * cellCenter0 k 0) * (2 * cellCenter0 k 1) * (2 * cellCenter0 k 2) * (2 * cellCenter0 k 3) = 1
            then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
        simp only [cellAxis0, hk, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        nlinarith [mul_pow (if i = 0 ∧ (2 * cellCenter0 k 0) * (2 * cellCenter0 k 1) * (2 * cellCenter0 k 2) * (2 * cellCenter0 k 3) = 1 then (-1 : ℝ) else 1) (2 * H4Mat i j) 2,
          mul_pow ((if i = 0 ∧ (2 * cellCenter0 k 0) * (2 * cellCenter0 k 1) * (2 * cellCenter0 k 2) * (2 * cellCenter0 k 3) = 1 then (-1 : ℝ) else 1) * (2 * H4Mat i j)) (cellCenter0 k j) 2]
      simp_rw [hterm]; norm_num
  nlinarith [norm_nonneg (cellAxis0 k i)]

private theorem cellVertex0_norm_sq_le_four (k : Fin 24) (i : Fin 4) (b : Bool) : ‖cellVertex0 k i b‖ ^ 2 ≤ 4 := by
  have htri : ‖cellVertex0 k i b‖ ≤ 2 := by
    dsimp [cellVertex0]
    calc ‖cellCenter0 k + (if b then (1 : ℝ) else -1) • cellAxis0 k i‖
        ≤ ‖cellCenter0 k‖ + ‖(if b then (1 : ℝ) else -1) • cellAxis0 k i‖ := norm_add_le _ _
      _ = 2 := by rw [cellCenter0_norm_eq_one k, norm_smul, cellAxis0_norm_eq_one k i, mul_one]; cases b <;> norm_num
  nlinarith [norm_nonneg (cellVertex0 k i b)]

private theorem canonicalChartGrad_simplex_ae (f : E4 → E4) {v : E4} (hv : v ∈ D4)
    (t : Fin 3) (σ : Fin 4 → Bool) :
    ∀ᵐ x ∂(volume.restrict (cellSimplex v t σ)),
      canonicalChartGrad f x = cellSimplexGrad (interpD4 f) v t σ := by
  rw [ae_restrict_iff' (cellSimplex_isClosed v t σ).measurableSet]
  filter_upwards [mem_ae_iff.mpr delaunayCell_boundary_measure_zero] with x hx hxs
  rcases Set.mem_iUnion.mp hx with ⟨v', hx⟩
  rcases Set.mem_iUnion.mp hx with ⟨t', hx⟩
  rcases Set.mem_iUnion.mp hx with ⟨σ', hx⟩
  have hEq : v' = ⟨v, hv⟩ ∧ t' = t ∧ σ' = σ := by
    let bary : E4 := v + orbitCenter t +
      ∑ i : Fin 4, (1 / 8 : ℝ) • ((if σ i then (1 : ℝ) else -1) • orbitAxis t i)
    have hbary : bary ∈ cellSimplexInt v t σ := by
      refine ⟨fun i => ?_, ?_⟩
      · have hinner : ⟪bary - (v + orbitCenter t), orbitAxis t i⟫_ℝ =
            (if σ i then (1 : ℝ) else -1) * (1 / 8 : ℝ) := by
          dsimp [bary]
          simp only [add_sub_cancel_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
          rw [Finset.sum_eq_single i]
          · rw [real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t).1 i]; ring
          · intro j _ hji; rw [(orbitAxis_orthonormal t).2 j i hji, mul_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hinner]; cases σ i <;> norm_num
      · have hterm : ∀ i : Fin 4,
            (if σ i then (1 : ℝ) else -1) * ⟪bary - (v + orbitCenter t), orbitAxis t i⟫_ℝ = 1 / 8 := by
          intro i
          have hinner : ⟪bary - (v + orbitCenter t), orbitAxis t i⟫_ℝ =
              (if σ i then (1 : ℝ) else -1) * (1 / 8 : ℝ) := by
            dsimp [bary]
            simp only [add_sub_cancel_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
            rw [Finset.sum_eq_single i]
            · rw [real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t).1 i]; ring
            · intro j _ hji; rw [(orbitAxis_orthonormal t).2 j i hji, mul_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hinner]; cases σ i <;> norm_num
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hopen := (cellSimplexInt_isOpen v'.1 t' σ').mem_nhds hx
    have hlim : Tendsto (fun s : ℝ => x + s • (bary - x)) (nhds 0) (nhds x) := by
      have h1 : Continuous (fun s : ℝ => x + s • (bary - x)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using h1.tendsto 0
    have hev := hlim.eventually hopen
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨r, hr_pos, hr_spec⟩
    let s : ℝ := min (r / 2) (1 / 2)
    have hs_pos : 0 < s := lt_min (by linarith) (by norm_num)
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hs_dist : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let y : E4 := x + s • (bary - x)
    have hy1 : y ∈ cellSimplexInt v'.1 t' σ' := hr_spec hs_dist
    have hy2 : y ∈ cellSimplexInt v t σ := by
      have hy_conv : y - (v + orbitCenter t) =
          (1 - s) • (x - (v + orbitCenter t)) + s • (bary - (v + orbitCenter t)) := by
        ext j; simp [y]; ring
      rcases hxs with ⟨lam, hlam_nn, hlam_sum, hxeq⟩
      have hx_coord : ∀ i : Fin 4,
          (if σ i then (1 : ℝ) else -1) * ⟪x - (v + orbitCenter t), orbitAxis t i⟫_ℝ = lam i := by
        intro i; rw [hxeq]
        simp only [add_sub_cancel_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, (orbitAxis_orthonormal t).1 i]; cases σ i <;> simp
        · intro j _ hji; rw [(orbitAxis_orthonormal t).2 j i hji, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hy_coord : ∀ i : Fin 4,
          (if σ i then (1 : ℝ) else -1) * ⟪y - (v + orbitCenter t), orbitAxis t i⟫_ℝ =
          (1 - s) * lam i + s * ((if σ i then (1 : ℝ) else -1) * ⟪bary - (v + orbitCenter t), orbitAxis t i⟫_ℝ) := by
        intro i
        rw [hy_conv, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]
        rw [mul_add, ← mul_assoc, mul_comm _ (1 - s), mul_assoc, hx_coord i]; ring
      refine ⟨fun i => ?_, ?_⟩
      · rw [hy_coord i]
        have h1 : 0 ≤ (1 - s) * lam i := mul_nonneg (by linarith) (hlam_nn i)
        have h2 : 0 < s * ((if σ i then (1 : ℝ) else -1) * ⟪bary - (v + orbitCenter t), orbitAxis t i⟫_ℝ) :=
          mul_pos hs_pos (hbary.1 i)
        linarith
      · simp_rw [hy_coord, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : (1 - s) * ∑ i : Fin 4, lam i ≤ 1 - s :=
          mul_le_of_le_one_right (by linarith) hlam_sum
        have h2 : s * ∑ i : Fin 4, (if σ i then (1 : ℝ) else -1) * ⟪bary - (v + orbitCenter t), orbitAxis t i⟫_ℝ < s :=
          mul_lt_of_lt_one_right hs_pos hbary.2
        linarith
    rcases cellSimplexInt_disjoint v'.2 hv t' t σ' σ hy1 hy2 with ⟨hv_eq, ht_eq, hσ_eq⟩
    exact ⟨Subtype.ext hv_eq, ht_eq, hσ_eq⟩
  rcases hEq with ⟨hv_sub, rfl, rfl⟩
  rw [canonicalChartGrad_eq_simplexInt f hv t' σ' (by simpa [hv_sub] using hx)]
  have hY_eq : ∀ (i : Fin 4) (b : Bool), interpD4 f (v + orbitVertex t' i b) = f (v + orbitVertex t' i b) := fun i b =>
    interpD4_D4 f (d4_add_mem_s2 hv (orbitVertex_mem_D4 t' i b))
  ext r c
  simp only [cellSimplexGrad, cellMean, Matrix.of_apply, hY_eq]

private theorem canonicalChart_multi_drift {δ : ℝ} (hδ_pos : 0 < δ)
    (f : E4 → E4) (O_can : D4 → (E4 ≃ₗᵢ[ℝ] E4))
    (hO_can_close : ∀ (v : D4) (r : d4Shell 1), ‖(f (v.1 + r.1) - f v.1) - O_can v r.1‖ < δ)
    (hv_step_drift : ∀ {v : E4}, v ∈ D4 → ∀ (r : d4Shell 1) (O_v O_vr : E4 ≃ₗᵢ[ℝ] E4),
      (∀ t : d4Shell 1, ‖(f (v + t.1) - f v) - O_v t.1‖ < δ) →
      (∀ t : d4Shell 1, ‖(f (v + r.1 + t.1) - f (v + r.1)) - O_vr t.1‖ < δ) →
      ∀ x : E4, ‖O_vr x - O_v x‖ ≤ 24 * δ * ‖x‖) :
    ∀ (v₀ v : D4) (x : E4),
      ‖O_can v x - O_can v₀ x‖ ≤
        24 * ((∑ i : Fin 4, Int.natAbs (d4Coord (v.1 - v₀.1) i) : ℕ) : ℝ) * δ * ‖x‖ := by
  have hD4_zsmul : ∀ (k : ℤ) {u : E4}, u ∈ D4 → (k : ℝ) • u ∈ D4 := fun k {u} ⟨zu, hzu, heu⟩ =>
    ⟨fun m => k * zu m, fun m => by simp [hzu m], by rw [← Finset.mul_sum]; exact heu.mul_left k⟩
  have hstep_n : ∀ (u : d4Shell 1) (n : ℕ) (w : D4) (x : E4),
      let w' : D4 := ⟨w.1 + (n : ℝ) • u.1,
        d4_add_mem_s2 w.2 (by simpa using hD4_zsmul (n : ℤ) ((mem_d4Shell_iff (m := 1)).mp u.2).1)⟩
      ‖O_can w' x - O_can w x‖ ≤ 24 * (n : ℝ) * δ * ‖x‖ := by
    intro u n
    induction n with
    | zero =>
      intro w x; dsimp only
      have heq : (⟨w.1 + ((0 : ℕ) : ℝ) • u.1,
          d4_add_mem_s2 w.2 (by simpa using hD4_zsmul ((0 : ℕ) : ℤ) ((mem_d4Shell_iff (m := 1)).mp u.2).1)⟩ : D4) = w :=
        Subtype.ext (by simp)
      rw [heq, sub_self, norm_zero]; simp
    | succ n ih =>
      intro w x
      let wm : D4 := ⟨w.1 + (n : ℝ) • u.1,
        d4_add_mem_s2 w.2 (by simpa using hD4_zsmul (n : ℤ) ((mem_d4Shell_iff (m := 1)).mp u.2).1)⟩
      let wp : D4 := ⟨w.1 + ((n + 1 : ℕ) : ℝ) • u.1,
        d4_add_mem_s2 w.2 (by simpa using hD4_zsmul ((n + 1 : ℕ) : ℤ) ((mem_d4Shell_iff (m := 1)).mp u.2).1)⟩
      have hwp : wp.1 = wm.1 + u.1 := by dsimp [wp, wm]; push_cast; rw [add_smul, one_smul]; abel
      have hstep1 := hv_step_drift wm.2 u (O_can wm) (O_can wp) (hO_can_close wm)
        (fun t => by rw [← hwp]; exact hO_can_close wp t) x
      have htri : O_can wp x - O_can w x = (O_can wp x - O_can wm x) + (O_can wm x - O_can w x) := by abel
      dsimp only
      change ‖O_can wp x - O_can w x‖ ≤ 24 * ((n + 1 : ℕ) : ℝ) * δ * ‖x‖
      rw [htri]
      calc ‖(O_can wp x - O_can wm x) + (O_can wm x - O_can w x)‖
          ≤ ‖O_can wp x - O_can wm x‖ + ‖O_can wm x - O_can w x‖ := norm_add_le _ _
        _ ≤ 24 * δ * ‖x‖ + 24 * (n : ℝ) * δ * ‖x‖ := add_le_add hstep1 (ih w x)
        _ = 24 * ((n + 1 : ℕ) : ℝ) * δ * ‖x‖ := by push_cast; ring
  have hstep_z : ∀ (u : d4Shell 1) (k : ℤ) (w : D4) (x : E4),
      let w' : D4 := ⟨w.1 + (k : ℝ) • u.1,
        d4_add_mem_s2 w.2 (hD4_zsmul k ((mem_d4Shell_iff (m := 1)).mp u.2).1)⟩
      ‖O_can w' x - O_can w x‖ ≤ 24 * (Int.natAbs k : ℝ) * δ * ‖x‖ := by
    intro u k w x
    cases k with
    | ofNat n => exact hstep_n u n w x
    | negSucc n =>
      let nu : d4Shell 1 := ⟨-u.1, root_neg_mem u.2⟩
      have heq : (⟨w.1 + (Int.negSucc n : ℝ) • u.1,
          d4_add_mem_s2 w.2 (hD4_zsmul (Int.negSucc n) ((mem_d4Shell_iff (m := 1)).mp u.2).1)⟩ : D4) =
          ⟨w.1 + ((n + 1 : ℕ) : ℝ) • nu.1,
            d4_add_mem_s2 w.2 (by simpa using hD4_zsmul ((n + 1 : ℕ) : ℤ) ((mem_d4Shell_iff (m := 1)).mp nu.2).1)⟩ := by
        apply Subtype.ext; dsimp [nu]
        rw [smul_neg, ← neg_smul]; congr 2
        have : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := by omega
        exact_mod_cast this
      dsimp only; rw [heq]; simpa [Int.natAbs] using hstep_n nu (n + 1) w x
  have hd4_decomp : ∀ {w : E4}, w ∈ D4 →
      w = (d4Coord w 0 : ℝ) • d4BasisVec 0 + (d4Coord w 1 : ℝ) • d4BasisVec 1 +
          (d4Coord w 2 : ℝ) • d4BasisVec 2 + (d4Coord w 3 : ℝ) • d4BasisVec 3 := by
    intro w ⟨z, hz, ⟨m, hm⟩⟩
    have hf : ∀ i : Fin 4, ⌊w i⌋ = z i := fun i => by rw [hz i, Int.floor_intCast]
    rw [Fin.sum_univ_four] at hm
    have hdiv : (z 0 + z 1 + z 2 + z 3) / 2 = m := by omega
    have hc0 : d4Coord w 0 = m - z 2 := by simp [d4Coord, hf, hdiv]
    have hc1 : d4Coord w 1 = z 0 - (m - z 2) := by simp [d4Coord, hf, hdiv]
    have hc2 : d4Coord w 2 = z 2 - z 3 := by simp [d4Coord, hf, hdiv]
    have hc3 : d4Coord w 3 = z 3 := by simp [d4Coord, hf, hdiv]
    ext i; rw [hc0, hc1, hc2, hc3]
    have hz1 : (z 1 : ℝ) = 2 * (m : ℝ) - (z 0 : ℝ) - (z 2 : ℝ) - (z 3 : ℝ) := by
      exact_mod_cast (by omega : z 1 = 2 * m - z 0 - z 2 - z 3)
    fin_cases i <;> simp [hz, d4BasisVec] <;> linarith
  intro v₀ v x
  let c := d4Coord (v.1 - v₀.1)
  let w1 : D4 := ⟨v₀.1 + (c 0 : ℝ) • (d4BasisRoot 0 : E4),
    d4_add_mem_s2 v₀.2 (hD4_zsmul (c 0) ((mem_d4Shell_iff (m := 1)).mp (d4BasisRoot 0).2).1)⟩
  let w2 : D4 := ⟨w1.1 + (c 1 : ℝ) • (d4BasisRoot 1 : E4),
    d4_add_mem_s2 w1.2 (hD4_zsmul (c 1) ((mem_d4Shell_iff (m := 1)).mp (d4BasisRoot 1).2).1)⟩
  let w3 : D4 := ⟨w2.1 + (c 2 : ℝ) • (d4BasisRoot 2 : E4),
    d4_add_mem_s2 w2.2 (hD4_zsmul (c 2) ((mem_d4Shell_iff (m := 1)).mp (d4BasisRoot 2).2).1)⟩
  let w4 : D4 := ⟨w3.1 + (c 3 : ℝ) • (d4BasisRoot 3 : E4),
    d4_add_mem_s2 w3.2 (hD4_zsmul (c 3) ((mem_d4Shell_iff (m := 1)).mp (d4BasisRoot 3).2).1)⟩
  have hw4 : w4 = v := Subtype.ext (by
    have hd := hd4_decomp (d4_sub_mem_s2 v.2 v₀.2)
    change v₀.1 + (c 0 : ℝ) • d4BasisVec 0 + (c 1 : ℝ) • d4BasisVec 1 +
      (c 2 : ℝ) • d4BasisVec 2 + (c 3 : ℝ) • d4BasisVec 3 = v.1
    have : v.1 = v₀.1 + (v.1 - v₀.1) := by abel
    rw [this, hd]; abel)
  have h0 : ‖O_can w1 x - O_can v₀ x‖ ≤ 24 * (Int.natAbs (c 0) : ℝ) * δ * ‖x‖ := hstep_z (d4BasisRoot 0) (c 0) v₀ x
  have h1 : ‖O_can w2 x - O_can w1 x‖ ≤ 24 * (Int.natAbs (c 1) : ℝ) * δ * ‖x‖ := hstep_z (d4BasisRoot 1) (c 1) w1 x
  have h2 : ‖O_can w3 x - O_can w2 x‖ ≤ 24 * (Int.natAbs (c 2) : ℝ) * δ * ‖x‖ := hstep_z (d4BasisRoot 2) (c 2) w2 x
  have h3 : ‖O_can w4 x - O_can w3 x‖ ≤ 24 * (Int.natAbs (c 3) : ℝ) * δ * ‖x‖ := hstep_z (d4BasisRoot 3) (c 3) w3 x
  have hsum : ((∑ i : Fin 4, Int.natAbs (c i) : ℕ) : ℝ) =
      (Int.natAbs (c 0) : ℝ) + (Int.natAbs (c 1) : ℝ) + (Int.natAbs (c 2) : ℝ) + (Int.natAbs (c 3) : ℝ) := by
    rw [Fin.sum_univ_four]; push_cast; ring
  change ‖O_can v x - O_can v₀ x‖ ≤ 24 * ((∑ i : Fin 4, Int.natAbs (c i) : ℕ) : ℝ) * δ * ‖x‖
  rw [hsum]; conv_lhs => rw [← hw4]
  have htri : O_can w4 x - O_can v₀ x =
      (O_can w4 x - O_can w3 x) + (O_can w3 x - O_can w2 x) +
      (O_can w2 x - O_can w1 x) + (O_can w1 x - O_can v₀ x) := by abel
  rw [htri]
  calc ‖(O_can w4 x - O_can w3 x) + (O_can w3 x - O_can w2 x) +
        (O_can w2 x - O_can w1 x) + (O_can w1 x - O_can v₀ x)‖
      ≤ ‖O_can w4 x - O_can w3 x‖ + ‖O_can w3 x - O_can w2 x‖ +
        ‖O_can w2 x - O_can w1 x‖ + ‖O_can w1 x - O_can v₀ x‖ := by
          have a := norm_add_le ((O_can w4 x - O_can w3 x) + (O_can w3 x - O_can w2 x) + (O_can w2 x - O_can w1 x)) (O_can w1 x - O_can v₀ x)
          have b := norm_add_le ((O_can w4 x - O_can w3 x) + (O_can w3 x - O_can w2 x)) (O_can w2 x - O_can w1 x)
          have c' := norm_add_le (O_can w4 x - O_can w3 x) (O_can w3 x - O_can w2 x)
          linarith
    _ ≤ 24 * (Int.natAbs (c 3) : ℝ) * δ * ‖x‖ + 24 * (Int.natAbs (c 2) : ℝ) * δ * ‖x‖ +
        24 * (Int.natAbs (c 1) : ℝ) * δ * ‖x‖ + 24 * (Int.natAbs (c 0) : ℝ) * δ * ‖x‖ :=
          add_le_add (add_le_add (add_le_add h3 h2) h1) h0
    _ = _ := by ring

private theorem canonicalChart_grad_det_pos {δ : ℝ} (hδ_pos : 0 < δ) (hδ_small : δ ≤ 1 / 1000000)
    (f : E4 → E4) (O_can : D4 → (E4 ≃ₗᵢ[ℝ] E4))
    (hO_can_det : ∀ v : D4, (orthoToMatrix (O_can v)).det = 1)
    (hgrad_frob : ∀ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool),
      frobNorm (cellSimplexGrad f v.1 t σ - orthoToMatrix (O_can v)) ≤ 152 * δ)
    (x : E4) : 0 < (canonicalChartGrad f x).det := by
  have hsingle_norm : ∀ b : Fin 4, ‖EuclideanSpace.single b (1 : ℝ)‖ = 1 := fun b => by
    have hsq : ‖EuclideanSpace.single b (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single b]
      · simp
      · intro k _ hkb; simp [hkb]
      · intro h; exact absurd (Finset.mem_univ b) h
    nlinarith [norm_nonneg (EuclideanSpace.single b (1 : ℝ))]
  by_cases h : ∃ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool), x ∈ cellSimplexInt (v : E4) t σ
  · rcases h with ⟨v, t, σ, hx⟩
    rw [canonicalChartGrad_eq_simplexInt f v.2 t σ hx]
    have hfrob := hgrad_frob v t σ
    have hdiff : ∀ a b, |cellSimplexGrad f v.1 t σ a b - orthoToMatrix (O_can v) a b| ≤ 152 * δ := fun a b => by
      have hsq : (cellSimplexGrad f v.1 t σ a b - orthoToMatrix (O_can v) a b) ^ 2 ≤ (152 * δ) ^ 2 := by
        have hle1 : (cellSimplexGrad f v.1 t σ a b - orthoToMatrix (O_can v) a b) ^ 2 ≤
            ∑ i : Fin 4, ∑ j : Fin 4, ((cellSimplexGrad f v.1 t σ - orthoToMatrix (O_can v)) i j) ^ 2 := by
          have hinner : ((cellSimplexGrad f v.1 t σ - orthoToMatrix (O_can v)) a b) ^ 2 ≤
              ∑ j : Fin 4, ((cellSimplexGrad f v.1 t σ - orthoToMatrix (O_can v)) a j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ b)
          exact le_trans hinner (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a))
        have hle2 : ∑ i : Fin 4, ∑ j : Fin 4, ((cellSimplexGrad f v.1 t σ - orthoToMatrix (O_can v)) i j) ^ 2 ≤
            (152 * δ) ^ 2 := (Real.sqrt_le_iff.mp hfrob).2
        exact le_trans hle1 hle2
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by linarith : 0 ≤ 152 * δ)] at habs
    have hB1 : ∀ a b, |orthoToMatrix (O_can v) a b| ≤ 1 := fun a b => by
      have h1 : |(O_can v (EuclideanSpace.single b 1)) a| ≤ ‖O_can v (EuclideanSpace.single b 1)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (O_can v (EuclideanSpace.single b 1)) a
      have h2 : ‖O_can v (EuclideanSpace.single b 1)‖ = 1 := by rw [(O_can v).norm_map, hsingle_norm b]
      change |(O_can v (EuclideanSpace.single b 1)) a| ≤ 1; linarith
    have hB_le : ∀ a b, |orthoToMatrix (O_can v) a b| ≤ 2 := fun a b => by linarith [hB1 a b]
    have hA_le : ∀ a b, |cellSimplexGrad f v.1 t σ a b| ≤ 2 := fun a b => by
      have h1 : |cellSimplexGrad f v.1 t σ a b| ≤
          |cellSimplexGrad f v.1 t σ a b - orthoToMatrix (O_can v) a b| + |orthoToMatrix (O_can v) a b| := by
        simpa [sub_add_cancel] using abs_add_le (cellSimplexGrad f v.1 t σ a b - orthoToMatrix (O_can v) a b) (orthoToMatrix (O_can v) a b)
      linarith [hdiff a b, hB1 a b]
    have hdet := det_fin4_diff_le (cellSimplexGrad f v.1 t σ) (orthoToMatrix (O_can v)) (M := 2) (δ := 152 * δ)
      (by norm_num) (by linarith) hA_le hB_le hdiff
    rw [hO_can_det v, abs_le] at hdet; linarith
  · have h1 : canonicalChartGrad f x = 1 := by unfold canonicalChartGrad; rw [dite_eq_right (fun hc => absurd hc h)]
    rw [h1, Matrix.det_one]; norm_num

private theorem canonicalChart_cell_vol_pos {δ : ℝ} (hδ_pos : 0 < δ) (hδ_small : δ ≤ 1 / 1000000)
    (f : E4 → E4) (O_can : D4 → (E4 ≃ₗᵢ[ℝ] E4))
    (hO_can_close : ∀ (v : D4) (r : d4Shell 1), ‖(f (v.1 + r.1) - f v.1) - O_can v r.1‖ < δ)
    (hO_can_det : ∀ v : D4, (orthoToMatrix (O_can v)).det = 1)
    (hv_close_le4 : ∀ {v : E4}, v ∈ D4 → ∀ {O_v : E4 ≃ₗᵢ[ℝ] E4},
      (∀ r : d4Shell 1, ‖(f (v + r.1) - f v) - O_v r.1‖ < δ) →
      ∀ {w : E4}, w ∈ D4 → ‖w‖ ^ 2 ≤ 4 → ‖(f (v + w) - f v) - O_v w‖ ≤ 38 * δ)
    (v : E4) (hv : v ∈ D4) (k : Fin 24) :
    0 < deformedCellVol (fun i σ => interpD4 f (v + cellVertex0 k i σ)) := by
  let vD : D4 := ⟨v, hv⟩
  unfold deformedCellVol
  have hY_eq : ∀ (i : Fin 4) (b : Bool), interpD4 f (v + cellVertex0 k i b) = f (v + cellVertex0 k i b) := fun i b =>
    interpD4_D4 f (d4_add_mem_s2 hv (cellVertex0_mem_D4_s2 k i b))
  simp_rw [hY_eq]
  let H_half : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun r (c : Fin 4) => ((1 / 2 : ℝ) • (f (v + cellVertex0 k c true) - f (v + cellVertex0 k c false))) r
  let U_k : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r (c : Fin 4) => cellAxis0 k c r
  let B : Matrix (Fin 4) (Fin 4) ℝ := orthoToMatrix (O_can vD) * U_k
  have hBcol : ∀ r c, B r c = (O_can vD (cellAxis0 k c)) r := fun r c => by
    dsimp [B]; rw [Matrix.mul_apply]
    have h1 : ∑ l : Fin 4, orthoToMatrix (O_can vD) r l * U_k l c =
        ((orthoToMatrix (O_can vD)).toEuclideanLin (cellAxis0 k c)) r := by
      rw [toEuclideanLin_apply_coord]; rfl
    rw [h1, orthoToMatrix_apply]
  have hBdet : B.det = 1 := by
    dsimp [B]; rw [Matrix.det_mul, hO_can_det vD, cellAxis0_det_eq_one k, mul_one]
  have hdiff : ∀ r c, |H_half r c - B r c| ≤ 38 * δ := fun r c => by
    rw [hBcol r c]
    have hct := hv_close_le4 hv (hO_can_close vD) (cellVertex0_mem_D4_s2 k c true) (cellVertex0_norm_sq_le_four k c true)
    have hcf := hv_close_le4 hv (hO_can_close vD) (cellVertex0_mem_D4_s2 k c false) (cellVertex0_norm_sq_le_four k c false)
    have hax : (1 / 2 : ℝ) • (cellVertex0 k c true - cellVertex0 k c false) = cellAxis0 k c := by
      simp only [cellVertex0, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_one_smul]
      ext j; simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have heq : (1 / 2 : ℝ) • (f (v + cellVertex0 k c true) - f (v + cellVertex0 k c false)) -
        O_can vD (cellAxis0 k c) =
        (1 / 2 : ℝ) • (((f (v + cellVertex0 k c true) - f v) - O_can vD (cellVertex0 k c true)) -
          ((f (v + cellVertex0 k c false) - f v) - O_can vD (cellVertex0 k c false))) := by
      rw [← hax, map_smul, map_sub]; ext j; simp; ring
    have hnorm : ‖(1 / 2 : ℝ) • (f (v + cellVertex0 k c true) - f (v + cellVertex0 k c false)) -
        O_can vD (cellAxis0 k c)‖ ≤ 38 * δ := by
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * ‖((f (v + cellVertex0 k c true) - f v) - O_can vD (cellVertex0 k c true)) -
            ((f (v + cellVertex0 k c false) - f v) - O_can vD (cellVertex0 k c false))‖
          ≤ (1 / 2 : ℝ) * (‖(f (v + cellVertex0 k c true) - f v) - O_can vD (cellVertex0 k c true)‖ +
            ‖(f (v + cellVertex0 k c false) - f v) - O_can vD (cellVertex0 k c false)‖) := by
            linarith [norm_sub_le ((f (v + cellVertex0 k c true) - f v) - O_can vD (cellVertex0 k c true))
              ((f (v + cellVertex0 k c false) - f v) - O_can vD (cellVertex0 k c false))]
        _ ≤ 38 * δ := by linarith
    have hcoord : |H_half r c - (O_can vD (cellAxis0 k c)) r| ≤
        ‖(1 / 2 : ℝ) • (f (v + cellVertex0 k c true) - f (v + cellVertex0 k c false)) -
          O_can vD (cellAxis0 k c)‖ := by
      simpa [H_half, Real.norm_eq_abs] using
        PiLp.norm_apply_le ((1 / 2 : ℝ) • (f (v + cellVertex0 k c true) - f (v + cellVertex0 k c false)) -
          O_can vD (cellAxis0 k c)) r
    exact le_trans hcoord hnorm
  have hB1 : ∀ r c, |B r c| ≤ 1 := fun r c => by
    rw [hBcol r c]
    have h1 : |(O_can vD (cellAxis0 k c)) r| ≤ ‖O_can vD (cellAxis0 k c)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (O_can vD (cellAxis0 k c)) r
    rw [(O_can vD).norm_map, cellAxis0_norm_eq_one k c] at h1; exact h1
  have hB2 : ∀ r c, |B r c| ≤ 2 := fun r c => by linarith [hB1 r c]
  have hH2 : ∀ r c, |H_half r c| ≤ 2 := fun r c => by
    have h1 : |H_half r c| ≤ |H_half r c - B r c| + |B r c| := by
      simpa [sub_add_cancel] using abs_add_le (H_half r c - B r c) (B r c)
    linarith [hdiff r c, hB1 r c]
  have hdet := det_fin4_diff_le H_half B (M := 2) (δ := 38 * δ) (by norm_num) (by linarith) hH2 hB2 hdiff
  rw [hBdet, abs_le] at hdet
  change 0 < (2 / 3 : ℝ) * H_half.det
  linarith

private theorem exists_canonicalChart_core {δ ε : ℝ} (hδ_pos : 0 < δ) (hδ1000 : δ ≤ 1 / 1000)
    (ks : StarScale δ) (hε : ε ≤ ks.ε₀)
    {P : Set E4} (hreg : ∀ x ∈ P, MatchedStar δ ε P x)
    {p₀ : E4} (hp₀ : p₀ ∈ P) {φ₀ : d4Shell 1 → E4} (hφ₀ : ValidLabelingPos ε P p₀ φ₀)
    (f : E4 → E4) (hf : ∀ v, f v = (d4Action ε P v (p₀, φ₀)).1) :
    ∃ O_can : D4 → (E4 ≃ₗᵢ[ℝ] E4),
      (∀ (v : D4) (r : d4Shell 1), ‖(f (v.1 + r.1) - f v.1) - O_can v r.1‖ < δ) ∧
      (∀ (v : D4), (orthoToMatrix (O_can v)).det = 1) ∧
      (∀ {v : E4}, v ∈ D4 → ∀ (r : d4Shell 1) (O_v O_vr : E4 ≃ₗᵢ[ℝ] E4),
        (∀ t : d4Shell 1, ‖(f (v + t.1) - f v) - O_v t.1‖ < δ) →
        (∀ t : d4Shell 1, ‖(f (v + r.1 + t.1) - f (v + r.1)) - O_vr t.1‖ < δ) →
        ∀ x : E4, ‖O_vr x - O_v x‖ ≤ 24 * δ * ‖x‖) ∧
      (∀ {v : E4}, v ∈ D4 → ∀ {O_v : E4 ≃ₗᵢ[ℝ] E4},
        (∀ r : d4Shell 1, ‖(f (v + r.1) - f v) - O_v r.1‖ < δ) →
        ∀ {w : E4}, w ∈ D4 → ‖w‖ ^ 2 ≤ 4 → ‖(f (v + w) - f v) - O_v w‖ ≤ 38 * δ) := by
  have hv_pos : ∀ v ∈ D4,
      (d4Action ε P v (p₀, φ₀)).1 ∈ P ∧
      ValidLabelingPos ε P (d4Action ε P v (p₀, φ₀)).1 (d4Action ε P v (p₀, φ₀)).2 :=
    fun v _ => d4Action_pos hδ_pos hδ1000 ks hε hreg v hp₀ hφ₀
  have hv_iso : ∀ v ∈ D4, ∃ O : E4 ≃ₗᵢ[ℝ] E4,
      (∀ r : d4Shell 1, ‖(f (v + r.1) - f v) - O r.1‖ < δ) ∧
      (orthoToMatrix O).det = 1 := by
    intro v hv
    rcases hv_pos v hv with ⟨hmem, hpos⟩
    obtain ⟨_, _, hstar⟩ := regular_star_properties hδ_pos hδ1000 ks hε hreg hmem
    obtain ⟨_, O, hO_close, hO_det⟩ := hstar _ hpos.1
    refine ⟨O, fun r => ?_, hO_det hpos⟩
    have hstep : f (v + r.1) = (d4Action ε P v (p₀, φ₀)).2 r := by
      rw [hf (v + r.1), add_comm v r.1,
        d4Action_add hδ_pos hδ1000 ks hε hreg ((mem_d4Shell_iff (m := 1)).mp r.2).1 hv ⟨hp₀, hφ₀.1⟩,
        d4Action_root hδ_pos hδ1000 ks hε hreg r ⟨hmem, hpos.1⟩]; rfl
    rw [hstep, hf v]; exact hO_close r
  have hv_step_drift : ∀ {v : E4}, v ∈ D4 → ∀ (r : d4Shell 1) (O_v O_vr : E4 ≃ₗᵢ[ℝ] E4),
      (∀ t : d4Shell 1, ‖(f (v + t.1) - f v) - O_v t.1‖ < δ) →
      (∀ t : d4Shell 1, ‖(f (v + r.1 + t.1) - f (v + r.1)) - O_vr t.1‖ < δ) →
      ∀ x : E4, ‖O_vr x - O_v x‖ ≤ 24 * δ * ‖x‖ := by
    intro v hv r O_v O_vr hOv hOvr
    rcases hv_pos v hv with ⟨hmem, hpos⟩
    have hstep_v : ∀ t : d4Shell 1, (d4Action ε P v (p₀, φ₀)).2 t = f (v + t.1) := fun t => by
      rw [hf (v + t.1), add_comm v t.1,
        d4Action_add hδ_pos hδ1000 ks hε hreg ((mem_d4Shell_iff (m := 1)).mp t.2).1 hv ⟨hp₀, hφ₀.1⟩,
        d4Action_root hδ_pos hδ1000 ks hε hreg t ⟨hmem, hpos.1⟩]; rfl
    have hvrD4 : v + r.1 ∈ D4 := d4_add_mem_s2 hv ((mem_d4Shell_iff (m := 1)).mp r.2).1
    have hstep_vr_eq : d4Action ε P (v + r.1) (p₀, φ₀) = stepPos ε P r (d4Action ε P v (p₀, φ₀)) := by
      rw [add_comm v r.1, d4Action_add hδ_pos hδ1000 ks hε hreg ((mem_d4Shell_iff (m := 1)).mp r.2).1 hv ⟨hp₀, hφ₀.1⟩,
        d4Action_root hδ_pos hδ1000 ks hε hreg r ⟨hmem, hpos.1⟩]
    have hstep_vr : ∀ t : d4Shell 1,
        transportStep ε P (d4Action ε P v (p₀, φ₀)).1 (d4Action ε P v (p₀, φ₀)).2 r t = f (v + r.1 + t.1) := by
      intro t
      have h1 : (d4Action ε P (v + r.1) (p₀, φ₀)).2 t = f (v + r.1 + t.1) := by
        rcases hv_pos (v + r.1) hvrD4 with ⟨hm', hp'⟩
        rw [hf (v + r.1 + t.1), add_comm (v + r.1) t.1,
          d4Action_add hδ_pos hδ1000 ks hε hreg ((mem_d4Shell_iff (m := 1)).mp t.2).1 hvrD4 ⟨hp₀, hφ₀.1⟩,
          d4Action_root hδ_pos hδ1000 ks hε hreg t ⟨hm', hp'.1⟩]; rfl
      rw [← h1, hstep_vr_eq]; rfl
    exact (transportStep_ortho_drift hδ_pos hδ1000 ks hε hreg hmem hpos.1 r
      (fun t => by rw [hstep_v t, ← hf v]; exact hOv t)
      (fun t => by rw [hstep_vr t, hstep_v r]; exact hOvr t)).1
  have hv_close_le4 : ∀ {v : E4}, v ∈ D4 → ∀ {O_v : E4 ≃ₗᵢ[ℝ] E4},
      (∀ r : d4Shell 1, ‖(f (v + r.1) - f v) - O_v r.1‖ < δ) →
      ∀ {w : E4}, w ∈ D4 → ‖w‖ ^ 2 ≤ 4 → ‖(f (v + w) - f v) - O_v w‖ ≤ 38 * δ := by
    intro v hv O_v hOv w hw hsq
    rcases exists_two_roots_of_norm_sq_le_four hw hsq with rfl | hr | ⟨r₁, r₂, rfl⟩
    · simp only [add_zero, sub_self, map_zero, norm_zero]; linarith
    · exact le_trans (le_of_lt (hOv ⟨w, hr⟩)) (by linarith)
    · have hvr1 : v + r₁.1 ∈ D4 := d4_add_mem_s2 hv ((mem_d4Shell_iff (m := 1)).mp r₁.2).1
      rcases hv_iso (v + r₁.1) hvr1 with ⟨O_1, hO1, _⟩
      have hdrift := hv_step_drift hv r₁ O_v O_1 hOv hO1 r₂.1
      have hs2 : ‖r₂.1‖ ≤ 3 / 2 := by
        rw [root_norm r₂.2]; have : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      have htri : (f (v + (r₁.1 + r₂.1)) - f v) - O_v (r₁.1 + r₂.1) =
          ((f (v + r₁.1) - f v) - O_v r₁.1) +
          ((f (v + r₁.1 + r₂.1) - f (v + r₁.1)) - O_1 r₂.1) +
          (O_1 r₂.1 - O_v r₂.1) := by
        rw [← add_assoc v r₁.1 r₂.1, map_add]; abel
      rw [htri]
      calc ‖((f (v + r₁.1) - f v) - O_v r₁.1) +
            ((f (v + r₁.1 + r₂.1) - f (v + r₁.1)) - O_1 r₂.1) + (O_1 r₂.1 - O_v r₂.1)‖
          ≤ ‖(f (v + r₁.1) - f v) - O_v r₁.1‖ + ‖(f (v + r₁.1 + r₂.1) - f (v + r₁.1)) - O_1 r₂.1‖ +
            ‖O_1 r₂.1 - O_v r₂.1‖ := le_trans (norm_add_le _ _) (by linarith [norm_add_le ((f (v + r₁.1) - f v) - O_v r₁.1) ((f (v + r₁.1 + r₂.1) - f (v + r₁.1)) - O_1 r₂.1)])
        _ ≤ δ + δ + 24 * δ * (3 / 2) := by linarith [hOv r₁, hO1 r₂, mul_le_mul_of_nonneg_left hs2 (by linarith : 0 ≤ 24 * δ)]
        _ = 38 * δ := by ring
  exact ⟨fun v => Classical.choose (hv_iso v.1 v.2),
    fun v => (Classical.choose_spec (hv_iso v.1 v.2)).1,
    fun v => (Classical.choose_spec (hv_iso v.1 v.2)).2,
    hv_step_drift, hv_close_le4⟩

private theorem canonicalChart_image_D4 {δ ε : ℝ} (ks : StarScale δ) (hε : ε ≤ ks.ε₀)
    {P : Set E4} (hreg : ∀ x ∈ P, MatchedStar δ ε P x) (f : E4 → E4)
    (hf_mem : ∀ v ∈ D4, f v ∈ P)
    (hlip : LipschitzWith (11 / 10 : NNReal) (interpD4 f))
    (hsurj : Function.Surjective (interpD4 f)) :
    interpD4 f '' D4 = P := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [interpD4_D4 f hv]; exact hf_mem v hv
  · intro hqP
    rcases hsurj q with ⟨x, hYx⟩
    rcases exists_d4_dist_le_one x with ⟨w, hwD4, hxw⟩
    have hYwP : interpD4 f w ∈ P := by rw [interpD4_D4 f hwD4]; exact hf_mem w hwD4
    have hdist : dist (interpD4 f w) q ≤ 11 / 10 := by
      rw [← hYx, dist_eq_norm]
      have h1 := lipschitzWith_iff_norm_sub_le.mp hlip w x
      rw [norm_sub_rev w x] at h1
      have hcoe : ((11 / 10 : NNReal) : ℝ) = (11 / 10 : ℝ) := by norm_num
      rw [hcoe] at h1
      calc ‖interpD4 f w - interpD4 f x‖ ≤ (11 / 10 : ℝ) * ‖x - w‖ := h1
        _ ≤ (11 / 10 : ℝ) * 1 := by linarith
        _ = 11 / 10 := mul_one _
    have hs2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hε_lt : ε < 1 / 10 := lt_of_le_of_lt hε ks.hε₀_lt
    have hEq : q = interpD4 f w := by
      by_contra hne
      have hsep := (hreg (interpD4 f w) hYwP).2 q hqP hne
      linarith
    exact ⟨w, hwD4, hEq.symm⟩

private theorem canonicalChart_grad_near_SO4 {δ η : ℝ} (hδ_pos : 0 < δ) (hδ_eta : 200 * δ ≤ η)
    (f : E4 → E4) (O_can : D4 → (E4 ≃ₗᵢ[ℝ] E4))
    (hO_can_det : ∀ v : D4, (orthoToMatrix (O_can v)).det = 1)
    (hgrad_frob : ∀ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool),
      frobNorm (cellSimplexGrad f v.1 t σ - orthoToMatrix (O_can v)) ≤ 152 * δ)
    (x : E4) : distToSO4 (canonicalChartGrad f x) ≤ η := by
  have hSO4_mem : ∀ v : D4, orthoToMatrix (O_can v) ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun v => by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, hO_can_det v⟩
    rw [Matrix.mem_orthogonalGroup_iff']
    exact (orthoToMatrix_orth (O_can v)).1
  by_cases h : ∃ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool), x ∈ cellSimplexInt (v : E4) t σ
  · rcases h with ⟨v, t, σ, hx⟩
    rw [canonicalChartGrad_eq_simplexInt f v.2 t σ hx]
    have hbdd : BddBelow {d : ℝ | ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, d = frobNorm (cellSimplexGrad f v.1 t σ - Q)} :=
      ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact Real.sqrt_nonneg _⟩
    have hle := csInf_le hbdd ⟨orthoToMatrix (O_can v), hSO4_mem v, rfl⟩
    exact le_trans hle (le_trans (hgrad_frob v t σ) (by linarith))
  · have h1 : canonicalChartGrad f x = 1 := by unfold canonicalChartGrad; rw [dite_eq_right (fun hc => absurd hc h)]
    rw [h1]
    have hbdd : BddBelow {d : ℝ | ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, d = frobNorm (1 - Q)} :=
      ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact Real.sqrt_nonneg _⟩
    have hmem1 : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
      Submonoid.one_mem _
    have h0 : frobNorm ((1 : Matrix (Fin 4) (Fin 4) ℝ) - 1) = 0 := by simp [frobNorm]
    exact le_trans (csInf_le hbdd ⟨1, hmem1, h0.symm⟩) (by linarith)

private theorem canonicalChart_grad_ae_fderiv (f : E4 → E4) :
    ∀ᵐ x ∂(volume : Measure E4),
      HasFDerivAt (interpD4 f) (Matrix.toEuclideanLin (canonicalChartGrad f x)).toContinuousLinearMap x := by
  filter_upwards [mem_ae_iff.mpr delaunayCell_boundary_measure_zero] with x hx
  rcases Set.mem_iUnion.mp hx with ⟨v, hx⟩
  rcases Set.mem_iUnion.mp hx with ⟨t, hx⟩
  rcases Set.mem_iUnion.mp hx with ⟨σ, hx⟩
  rw [canonicalChartGrad_eq_simplexInt f v.2 t σ hx]
  exact interpD4_hasFDerivAt_simplexInt f v.2 t σ hx

private theorem canonicalChart_root_edge_bound {δ ε : ℝ} (hδ_pos : 0 < δ) (hδ1000 : δ ≤ 1 / 1000)
    (ks : StarScale δ) (hε : ε ≤ ks.ε₀)
    {P : Set E4} (hreg : ∀ x ∈ P, MatchedStar δ ε P x)
    {p₀ : E4} (hp₀ : p₀ ∈ P) {φ₀ : d4Shell 1 → E4} (hφ₀ : ValidLabelingPos ε P p₀ φ₀)
    (f : E4 → E4) (hf : ∀ v, f v = (d4Action ε P v (p₀, φ₀)).1) :
    ∀ v ∈ D4, ∀ r ∈ d4Shell 1,
      Real.sqrt 2 - ε ≤ ‖interpD4 f (v + r) - interpD4 f v‖ ∧
      ‖interpD4 f (v + r) - interpD4 f v‖ ≤ Real.sqrt 2 + ε := by
  intro v hv r hr
  rw [interpD4_D4 f (d4_add_mem_s2 hv ((mem_d4Shell_iff (m := 1)).mp hr).1), interpD4_D4 f hv]
  rcases d4Action_pos hδ_pos hδ1000 ks hε hreg v (s := (p₀, φ₀)) hp₀ hφ₀ with ⟨hmem, hpos⟩
  have hstep : f (v + r) = (d4Action ε P v (p₀, φ₀)).2 ⟨r, hr⟩ := by
    rw [hf (v + r), add_comm v r,
      d4Action_add hδ_pos hδ1000 ks hε hreg ((mem_d4Shell_iff (m := 1)).mp hr).1 hv ⟨hp₀, hφ₀.1⟩,
      d4Action_root hδ_pos hδ1000 ks hε hreg ⟨r, hr⟩ ⟨hmem, hpos.1⟩]; rfl
  rw [hstep, hf v]
  have h1 := hpos.1.1 ⟨r, hr⟩
  have hlo := (hreg _ hmem).2 _ h1.1 h1.2.1
  rw [dist_eq_norm, norm_sub_rev] at hlo
  exact ⟨hlo, h1.2.2⟩

private theorem canonicalChart_grad_measurable (f : E4 → E4) (i j : Fin 4) :
    Measurable (fun x : E4 => canonicalChartGrad f x i j) := by
  have : Countable D4 := by
    let emb : D4 → (Fin 4 → ℤ) := fun v => Classical.choose v.2
    have hemb : Function.Injective emb := fun a b hab => Subtype.ext (by
      ext k
      have hk : Classical.choose a.2 k = Classical.choose b.2 k := congrFun hab k
      rw [(Classical.choose_spec a.2).1 k, (Classical.choose_spec b.2).1 k, hk])
    exact Function.Injective.countable hemb
  let Idx := D4 × Fin 3 × (Fin 4 → Bool)
  let U : Idx → Set E4 := fun idx => cellSimplexInt (idx.1 : E4) idx.2.1 idx.2.2
  let c : Idx → ℝ := fun idx => cellSimplexGrad f (idx.1 : E4) idx.2.1 idx.2.2 i j
  intro S _
  have hpre : (fun x : E4 => canonicalChartGrad f x i j) ⁻¹' S =
      (⋃ idx ∈ {idx : Idx | c idx ∈ S}, U idx) ∪
      (if (1 : Matrix (Fin 4) (Fin 4) ℝ) i j ∈ S then (⋃ idx : Idx, U idx)ᶜ else ∅) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    by_cases hex : ∃ idx : Idx, x ∈ U idx
    · rcases hex with ⟨⟨v, t, σ⟩, hmem⟩
      have hgrad := canonicalChartGrad_eq_simplexInt f v.2 t σ hmem
      constructor
      · intro h; left; exact ⟨⟨v, t, σ⟩, by dsimp [c]; rwa [← hgrad], hmem⟩
      · rintro (⟨⟨v', t', σ'⟩, hc', hmem'⟩ | hright)
        · rcases cellSimplexInt_disjoint v'.2 v.2 t' t σ' σ hmem' hmem with ⟨hv_eq, rfl, rfl⟩
          have hv_sub : v' = v := Subtype.ext hv_eq; subst hv_sub; rw [hgrad]; exact hc'
        · split_ifs at hright
          · exact absurd (Set.mem_iUnion.mpr ⟨⟨v, t, σ⟩, hmem⟩) hright
          · exact False.elim hright
    · have hnot : ¬ ∃ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool), x ∈ cellSimplexInt (v : E4) t σ := by
        rintro ⟨v, t, σ, h⟩; exact hex ⟨⟨v, t, σ⟩, h⟩
      have hgrad : canonicalChartGrad f x = 1 := by unfold canonicalChartGrad; rw [dite_eq_right (fun h => absurd h hnot)]
      rw [hgrad]
      constructor
      · intro h; right; simp [h]; intro idx hmem; exact hex ⟨idx, hmem⟩
      · rintro (⟨idx, _, hmem⟩ | hright)
        · exact absurd ⟨idx, hmem⟩ hex
        · by_contra hnotS; simp [hnotS] at hright
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.biUnion (Set.to_countable _) fun idx _ => (cellSimplexInt_isOpen _ _ _).measurableSet) ?_
  split_ifs
  · exact (MeasurableSet.iUnion fun idx => (cellSimplexInt_isOpen _ _ _).measurableSet).compl
  · exact MeasurableSet.empty

/-- Canonical `ConcreteChart ε η P` built from any positively oriented initial star `(p₀, φ₀)`. -/
theorem exists_canonicalChart {δ η ε : ℝ} (hδ_pos : 0 < δ) (hδ_small : δ ≤ 1 / 1000000)
    (hδ_eta : 200 * δ ≤ η) (ks : StarScale δ) (hε : ε ≤ ks.ε₀)
    {P : Set E4} (hreg : ∀ x ∈ P, MatchedStar δ ε P x)
    {p₀ : E4} (hp₀ : p₀ ∈ P) {φ₀ : d4Shell 1 → E4} (hφ₀ : ValidLabelingPos ε P p₀ φ₀) :
    ∃ ch : ConcreteChart ε η P,
      ch.map = interpD4 (fun v => (d4Action ε P v (p₀, φ₀)).1) ∧
      ch.grad = canonicalChartGrad (fun v => (d4Action ε P v (p₀, φ₀)).1) := by
  have hδ1000 : δ ≤ 1 / 1000 := by linarith
  generalize hf_eq : (fun v => (d4Action ε P v (p₀, φ₀)).1) = f
  have hf : ∀ v, f v = (d4Action ε P v (p₀, φ₀)).1 := fun v => by rw [← hf_eq]
  have hf_mem : ∀ v ∈ D4, f v ∈ P := fun v _ => by
    rw [hf v]; exact (d4Action_pos hδ_pos hδ1000 ks hε hreg v (s := (p₀, φ₀)) hp₀ hφ₀).1
  obtain ⟨O_can, hO_can_close, hO_can_det, hv_step_drift, hv_close_le4⟩ :=
    exists_canonicalChart_core hδ_pos hδ1000 ks hε hreg hp₀ hφ₀ f hf
  have hv_multi_drift := canonicalChart_multi_drift hδ_pos f O_can hO_can_close hv_step_drift
  have hloc := exists_canonicalChart_hloc hδ_pos hδ_small f O_can hO_can_close hv_close_le4
    hv_multi_drift cellVertex0_norm_sq_le_four
  rcases global_bilip_of_local_ortho (interpD4 f) hloc with ⟨hlip, hinv_lip, hsurj⟩
  have hgrad_frob : ∀ (v : D4) (t : Fin 3) (σ : Fin 4 → Bool),
      frobNorm (cellSimplexGrad f v.1 t σ - orthoToMatrix (O_can v)) ≤ 152 * δ := fun v t σ =>
    le_trans (cellSimplexGrad_close_ortho f v.1 t σ (O_can v) (by linarith)
      (fun i b => hv_close_le4 v.2 (hO_can_close v) (orbitVertex_mem_D4 t i b) (cellVertex0_norm_sq_le_four (orbitCellIdx t) i b)))
      (by linarith)
  exact ⟨
    { map := interpD4 f
      grad := canonicalChartGrad f
      lip := hlip
      inv_lip := hinv_lip
      image_D4 := canonicalChart_image_D4 ks hε hreg f hf_mem hlip hsurj
      root_edge_bound := canonicalChart_root_edge_bound hδ_pos hδ1000 ks hε hreg hp₀ hφ₀ f hf
      grad_measurable := canonicalChart_grad_measurable f
      grad_ae_fderiv := canonicalChart_grad_ae_fderiv f
      grad_near_SO4 := canonicalChart_grad_near_SO4 hδ_pos hδ_eta f O_can hO_can_det hgrad_frob
      grad_det_pos := canonicalChart_grad_det_pos hδ_pos hδ_small f O_can hO_can_det hgrad_frob
      cell_vol_pos := canonicalChart_cell_vol_pos hδ_pos hδ_small f O_can hO_can_close hO_can_det hv_close_le4
      grad_simplex_ae := fun v hv t σ => canonicalChartGrad_simplex_ae f hv t σ }, rfl, rfl⟩


/-- At zero tolerance every edge has exactly the reference length. -/
theorem chart_of_matched_stars {P : Set E4} (hne : P.Nonempty)
    (hreg : ∀ p ∈ P, MatchedStar (1 / 1000000) 0 P p) :
    Nonempty (ConcreteChart 0 (1 / 1000) P) := by
  let ks : StarScale (1 / 1000000) := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨_, ⟨φ, hφ⟩, _⟩ := regular_star_properties (by norm_num) (by norm_num) ks le_rfl hreg hp
  obtain ⟨ch, _, _⟩ := exists_canonicalChart (η := 1 / 1000) (by norm_num)
    (by norm_num) (by norm_num) ks le_rfl hreg hp hφ
  exact ⟨ch⟩

/-- **Section 2/5 Rigidity Lemma:** If a concrete chart (with small `η`) has every root edge
of length `√2`, then `P = ch.map '' D4` is an isometric copy of `D₄`. -/
theorem rigid_of_unit_root_edges {ε η : ℝ} (_hε : ε < 1 / 10) (_hη : η < 1 / 10) {P : Set E4}
    (ch : ConcreteChart ε η P)
    (heq : ∀ v ∈ D4, ∀ r ∈ d4Shell 1, ‖ch.map (v + r) - ch.map v‖ = Real.sqrt 2) :
    ∃ Φ : E4 ≃ᵢ E4, P = Φ '' D4 := by
  -- Step 1: On every cell `(v, t)` (`v ∈ D4`, `t : Fin 3`), `ch.map` restricts to a unique
  -- orientation-preserving rigid motion `x ↦ Q x + a` on the 8 vertices of `(v, t)`.
  have hcell_rigid : ∀ (v : E4), v ∈ D4 → ∀ (t : Fin 3),
      ∃ (Q : Matrix (Fin 4) (Fin 4) ℝ) (a : E4),
        Qᵀ * Q = 1 ∧ Q.det = 1 ∧
        ∀ (i : Fin 4) (σ : Bool),
          ch.map (v + orbitVertex t i σ) = Q.toEuclideanLin (v + orbitVertex t i σ) + a := by
    intro v hv t
    let p : Fin 4 → Bool → E4 := fun i σ => ch.map (v + orbitVertex t i σ)
    let m : Fin 4 → E4 := fun i => (1 / 2 : ℝ) • (p i true + p i false)
    let h : Fin 4 → E4 := fun i => (1 / 2 : ℝ) • (p i true - p i false)
    have hp_eq : ∀ i σ, p i σ = m i + (if σ then (1 : ℝ) else -1) • h i := fun i σ => by
      cases σ <;> (ext r; simp [m, h]; ring)
    have hedge2 : ∀ i j : Fin 4, i ≠ j → ∀ σ τ : Bool, ‖p i σ - p j τ‖ ^ 2 = 2 := by
      intro i j hij σ τ
      have hr : orbitVertex t i σ - orbitVertex t j τ ∈ d4Shell 1 :=
        orbitVertex_diff_mem_root t hij σ τ
      have hvj : v + orbitVertex t j τ ∈ D4 := d4_add_mem_s2 hv (orbitVertex_mem_D4 t j τ)
      have hadd : (v + orbitVertex t j τ) + (orbitVertex t i σ - orbitVertex t j τ) =
          v + orbitVertex t i σ := by abel
      have hlen := heq (v + orbitVertex t j τ) hvj (orbitVertex t i σ - orbitVertex t j τ) hr
      rw [hadd] at hlen
      dsimp [p]
      rw [hlen, Real.sq_sqrt (by norm_num)]
    have hE_expand : ∀ i j : Fin 4, ∀ σ τ : Bool,
        let s : ℝ := if σ then 1 else -1
        let t' : ℝ := if τ then 1 else -1
        ‖p i σ - p j τ‖ ^ 2 =
          ‖m i - m j‖ ^ 2 + ‖h i‖ ^ 2 + ‖h j‖ ^ 2 +
            2 * s * ⟪m i - m j, h i⟫_ℝ - 2 * t' * ⟪m i - m j, h j⟫_ℝ - 2 * s * t' * ⟪h i, h j⟫_ℝ := by
      intro i j σ τ s t'
      have hdiff : p i σ - p j τ = (m i - m j) + (s • h i - t' • h j) := by
        rw [hp_eq i σ, hp_eq j τ]; abel
      have hgen : ∀ (a b c : E4),
          ‖a + (s • b - t' • c)‖ ^ 2 =
            ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * s * ⟪a, b⟫_ℝ - 2 * t' * ⟪a, c⟫_ℝ - 2 * s * t' * ⟪b, c⟫_ℝ := by
        intro a b c
        rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_right, inner_smul_right, inner_smul_right,
          inner_smul_left, inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hs2 : |s| ^ 2 = 1 := by cases σ <;> simp [s]
        have ht2 : |t'| ^ 2 = 1 := by cases τ <;> simp [t']
        simp only [mul_pow, hs2, ht2, one_mul, starRingEnd_apply, star_trivial]
        ring
      rw [hdiff]; exact hgen (m i - m j) (h i) (h j)
    have hhh : ∀ i j : Fin 4, i ≠ j → ⟪h i, h j⟫_ℝ = 0 := by
      intro i j hij
      have h1 := hE_expand i j true true; have h2 := hE_expand i j true false
      have h3 := hE_expand i j false true; have h4 := hE_expand i j false false
      rw [hedge2 i j hij true true] at h1; rw [hedge2 i j hij true false] at h2
      rw [hedge2 i j hij false true] at h3; rw [hedge2 i j hij false false] at h4
      simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4
      linarith
    have hmh_self : ∀ i j : Fin 4, i ≠ j → ⟪m i - m j, h i⟫_ℝ = 0 := by
      intro i j hij
      have h1 := hE_expand i j true true; have h2 := hE_expand i j true false
      have h3 := hE_expand i j false true; have h4 := hE_expand i j false false
      rw [hedge2 i j hij true true] at h1; rw [hedge2 i j hij true false] at h2
      rw [hedge2 i j hij false true] at h3; rw [hedge2 i j hij false false] at h4
      simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4
      linarith
    have hmh_all : ∀ i j l : Fin 4, ⟪m i - m j, h l⟫_ℝ = 0 := by
      intro i j l
      have hsplit : m i - m j = (m i - m l) - (m j - m l) := by abel
      rw [hsplit, inner_sub_left]
      have hi : ⟪m i - m l, h l⟫_ℝ = 0 := by
        by_cases hil : i = l
        · subst hil; simp
        · have := hmh_self l i (Ne.symm hil)
          rw [show m l - m i = -(m i - m l) by abel, inner_neg_left] at this
          linarith
      have hj : ⟪m j - m l, h l⟫_ℝ = 0 := by
        by_cases hjl : j = l
        · subst hjl; simp
        · have := hmh_self l j (Ne.symm hjl)
          rw [show m l - m j = -(m j - m l) by abel, inner_neg_left] at this
          linarith
      linarith
    have hsum_sq : ∀ i j : Fin 4, i ≠ j → ‖m i - m j‖ ^ 2 + ‖h i‖ ^ 2 + ‖h j‖ ^ 2 = 2 := by
      intro i j hij
      have h1 := hE_expand i j true true; have h2 := hE_expand i j true false
      have h3 := hE_expand i j false true; have h4 := hE_expand i j false false
      rw [hedge2 i j hij true true] at h1; rw [hedge2 i j hij true false] at h2
      rw [hedge2 i j hij false true] at h3; rw [hedge2 i j hij false false] at h4
      simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2 h3 h4
      linarith
    let Hmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => h c r
    have hHdet_pos : 0 < Hmat.det := by
      have hvol := ch.cell_vol_pos v hv (orbitCellIdx t)
      unfold deformedCellVol at hvol
      change 0 < (2 / 3 : ℝ) * Hmat.det at hvol
      linarith
    have hHunit : IsUnit Hmat.det := isUnit_iff_ne_zero.mpr (ne_of_gt hHdet_pos)
    have hm_eq : ∀ i j : Fin 4, m i = m j := by
      intro i j
      let u := m i - m j
      have hHt_u : Hmatᵀ.toEuclideanLin u = 0 := by
        ext c
        rw [toEuclideanLin_apply_coord]
        have hdot : ∑ r : Fin 4, Hmatᵀ c r * u r = ⟪u, h c⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun r _ => by simp [Hmat, mul_comm]
        rw [hdot]; exact hmh_all i j c
      have hu0 : u = 0 := by
        have hHt_unit : IsUnit Hmatᵀ.det := by rw [Matrix.det_transpose]; exact hHunit
        ext r
        have h1 : (Hmatᵀ⁻¹ *ᵥ (Hmatᵀ *ᵥ u.ofLp)) r = 0 := by
          have h0 : Hmatᵀ *ᵥ u.ofLp = 0 := congrArg WithLp.ofLp hHt_u
          rw [h0, Matrix.mulVec_zero]; rfl
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Hmatᵀ hHt_unit, Matrix.one_mulVec] at h1
        exact h1
      exact sub_eq_zero.mp hu0
    have hhi_one : ∀ i : Fin 4, ‖h i‖ ^ 2 = 1 := by
      intro i
      have hex : ∃ j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
        fin_cases i
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      rcases hex with ⟨j, l, hij, hil, hjl⟩
      have h1 := hsum_sq i j hij; have h2 := hsum_sq i l hil; have h3 := hsum_sq j l hjl
      rw [hm_eq i j, sub_self, norm_zero, zero_pow (by norm_num)] at h1
      rw [hm_eq i l, sub_self, norm_zero, zero_pow (by norm_num)] at h2
      rw [hm_eq j l, sub_self, norm_zero, zero_pow (by norm_num)] at h3
      linarith
    have hHtH : Hmatᵀ * Hmat = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      have hdot : ∑ r : Fin 4, Hmatᵀ i r * Hmat r j = ⟪h i, h j⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun r _ => by simp [Hmat, mul_comm]
      rw [hdot]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, hhi_one i]
      · rw [Matrix.one_apply_ne hij, hhh i j hij]
    have hHdet_one : Hmat.det = 1 := by
      have hsq : Hmat.det ^ 2 = 1 := by
        have := congrArg Matrix.det hHtH
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
        nlinarith
      nlinarith
    let U := orbitAxisMat t
    obtain ⟨hUtU, hUUt, hUdet⟩ := orbitAxisMat_orth t
    let Q : Matrix (Fin 4) (Fin 4) ℝ := Hmat * Uᵀ
    let a : E4 := m 0 - Q.toEuclideanLin (v + orbitCenter t)
    have hQtQ : Qᵀ * Q = 1 := by
      dsimp [Q]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc U * Hmatᵀ * (Hmat * Uᵀ) = U * (Hmatᵀ * Hmat) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by rw [hHtH]
        _ = 1 := by rw [Matrix.mul_one, hUUt]
    have hQdet : Q.det = 1 := by
      dsimp [Q]; rw [Matrix.det_mul, Matrix.det_transpose, hHdet_one, hUdet, mul_one]
    refine ⟨Q, a, hQtQ, hQdet, fun i σ => ?_⟩
    have hQu : Q.toEuclideanLin (orbitAxis t i) = h i := by
      ext r
      rw [toEuclideanLin_apply_coord]
      have hstep : (Q *ᵥ (orbitAxis t i).ofLp) r = (Hmat *ᵥ (Uᵀ *ᵥ (orbitAxis t i).ofLp)) r := by
        dsimp [Q]; rw [Matrix.mulVec_mulVec]
      change (Q *ᵥ (orbitAxis t i).ofLp) r = h i r
      rw [hstep]
      have hUti : Uᵀ *ᵥ (orbitAxis t i).ofLp = Pi.single i 1 := by
        ext c
        rw [Matrix.mulVec, dotProduct]
        have hcol : ∑ k : Fin 4, Uᵀ c k * orbitAxis t i k = (Uᵀ * U) c i := by
          rw [Matrix.mul_apply]; rfl
        rw [hcol, hUtU]
        by_cases hci : c = i
        · subst hci; simp
        · simp [hci]
      rw [hUti, Matrix.mulVec_single_one]
      rfl
    have hvert : v + orbitVertex t i σ = (v + orbitCenter t) + (if σ then (1 : ℝ) else -1) • orbitAxis t i := by
      simp [orbitVertex, cellVertex0, orbitCenter, orbitAxis, add_assoc]
    change p i σ = _
    rw [hp_eq i σ, hm_eq i 0, hvert, map_add, map_smul, hQu]
    dsimp [a]
    abel
  -- Pick canonical non-dependent `(Q0 v, a0 v)` on cell `(v, 0)` for `v ∈ D4`
  let Q0 : E4 → Matrix (Fin 4) (Fin 4) ℝ := fun v =>
    if hv : v ∈ D4 then Classical.choose (hcell_rigid v hv 0) else 1
  let a0 : E4 → E4 := fun v =>
    if hv : v ∈ D4 then Classical.choose (Classical.choose_spec (hcell_rigid v hv 0)) else 0
  have hQ0_spec : ∀ (v : E4), v ∈ D4 →
      (Q0 v)ᵀ * Q0 v = 1 ∧ (Q0 v).det = 1 ∧
      ∀ i σ, ch.map (v + orbitVertex 0 i σ) = (Q0 v).toEuclideanLin (v + orbitVertex 0 i σ) + a0 v := by
    intro v hv
    simp only [Q0, a0, hv, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hcell_rigid v hv 0))
  have hcell0_eq : ∀ (v : E4), v ∈ D4 → ∀ (t : Fin 3)
      (Q : Matrix (Fin 4) (Fin 4) ℝ) (a : E4),
      Qᵀ * Q = 1 → Q.det = 1 →
      (∀ i σ, ch.map (v + orbitVertex t i σ) = Q.toEuclideanLin (v + orbitVertex t i σ) + a) →
      ∀ (v' : E4), v' ∈ D4 →
      ∀ (p₀ p₁ p₂ p₃ w : E4),
      (Matrix.of fun r (c : Fin 4) =>
        match c with | 0 => (p₁ - p₀) r | 1 => (p₂ - p₀) r | 2 => (p₃ - p₀) r | 3 => w r).det ≠ 0 →
      ⟪w, p₁ - p₀⟫_ℝ = 0 → ⟪w, p₂ - p₀⟫_ℝ = 0 → ⟪w, p₃ - p₀⟫_ℝ = 0 →
      (∃ i σ, v + orbitVertex t i σ = p₀) → (∃ i σ, v' + orbitVertex 0 i σ = p₀) →
      (∃ i σ, v + orbitVertex t i σ = p₁) → (∃ i σ, v' + orbitVertex 0 i σ = p₁) →
      (∃ i σ, v + orbitVertex t i σ = p₂) → (∃ i σ, v' + orbitVertex 0 i σ = p₂) →
      (∃ i σ, v + orbitVertex t i σ = p₃) → (∃ i σ, v' + orbitVertex 0 i σ = p₃) →
      Q = Q0 v' ∧ a = a0 v' := by
    intro v _hv t Q a hQtQ hQdet hQmap v' hv' p₀ p₁ p₂ p₃ w hBdet hw1 hw2 hw3
      hp0a hp0b hp1a hp1b hp2a hp2b hp3a hp3b
    have heq_pt : ∀ p, (∃ i σ, v + orbitVertex t i σ = p) → (∃ i σ, v' + orbitVertex 0 i σ = p) →
        Q.toEuclideanLin p + a = (Q0 v').toEuclideanLin p + a0 v' := by
      rintro p ⟨i₁, σ₁, rfl⟩ ⟨i₂, σ₂, h2⟩
      rw [← hQmap i₁ σ₁, ← h2, (hQ0_spec v' hv').2.2 i₂ σ₂]
    exact rigid_eq_of_four_points hQtQ hQdet (hQ0_spec v' hv').1 (hQ0_spec v' hv').2.1
      p₀ p₁ p₂ p₃ w hBdet hw1 hw2 hw3
      (heq_pt p₀ hp0a hp0b) (heq_pt p₁ hp1a hp1b) (heq_pt p₂ hp2a hp2b) (heq_pt p₃ hp3a hp3b)
  have hv0 : ∀ (i : Fin 4) (σ : Bool),
      orbitVertex 0 i σ = match i, σ with
        | 0, true => WithLp.toLp 2 ![2, 0, 0, 0]
        | 0, false => WithLp.toLp 2 ![0, 0, 0, 0]
        | 1, true => WithLp.toLp 2 ![1, 1, 0, 0]
        | 1, false => WithLp.toLp 2 ![1, -1, 0, 0]
        | 2, true => WithLp.toLp 2 ![1, 0, 1, 0]
        | 2, false => WithLp.toLp 2 ![1, 0, -1, 0]
        | 3, true => WithLp.toLp 2 ![1, 0, 0, 1]
        | 3, false => WithLp.toLp 2 ![1, 0, 0, -1] := by
    intro i σ; rw [orbitVertex_eq_int]; fin_cases i <;> cases σ <;> (ext r; fin_cases r <;> simp [intVec])
  have hv1 : ∀ (i : Fin 4) (σ : Bool),
      orbitVertex 1 i σ = match i, σ with
        | 0, true => WithLp.toLp 2 ![0, 0, 0, 0]
        | 0, false => WithLp.toLp 2 ![1, 1, 1, 1]
        | 1, true => WithLp.toLp 2 ![1, 1, 0, 0]
        | 1, false => WithLp.toLp 2 ![0, 0, 1, 1]
        | 2, true => WithLp.toLp 2 ![1, 0, 1, 0]
        | 2, false => WithLp.toLp 2 ![0, 1, 0, 1]
        | 3, true => WithLp.toLp 2 ![1, 0, 0, 1]
        | 3, false => WithLp.toLp 2 ![0, 1, 1, 0] := by
    intro i σ; rw [orbitVertex_eq_int]; fin_cases i <;> cases σ <;> (ext r; fin_cases r <;> simp [intVec])
  let g1 : E4 := WithLp.toLp 2 ![-1, 1, 0, 0]
  let g2 : E4 := WithLp.toLp 2 ![-1, 0, 1, 0]
  let g3 : E4 := WithLp.toLp 2 ![-1, 0, 0, 1]
  let g4 : E4 := WithLp.toLp 2 ![0, 1, 1, 0]
  have hg1 : g1 ∈ D4 := ⟨![-1, 1, 0, 0], fun j => by fin_cases j <;> simp [g1], by decide⟩
  have hg2 : g2 ∈ D4 := ⟨![-1, 0, 1, 0], fun j => by fin_cases j <;> simp [g2], by decide⟩
  have hg3 : g3 ∈ D4 := ⟨![-1, 0, 0, 1], fun j => by fin_cases j <;> simp [g3], by decide⟩
  have hg4 : g4 ∈ D4 := ⟨![0, 1, 1, 0], fun j => by fin_cases j <;> simp [g4], by decide⟩
  have hshift_gens : ∀ (v : E4), v ∈ D4 →
      (Q0 (v + g1) = Q0 v ∧ a0 (v + g1) = a0 v) ∧
      (Q0 (v + g2) = Q0 v ∧ a0 (v + g2) = a0 v) ∧
      (Q0 (v + g3) = Q0 v ∧ a0 (v + g3) = a0 v) ∧
      (Q0 (v + g4) = Q0 v ∧ a0 (v + g4) = a0 v) := by
    intro v hv
    obtain ⟨Q1, a1, hQ1t, hQ1d, hQ1m⟩ := hcell_rigid v hv 1
    have h01 : Q1 = Q0 v ∧ a1 = a0 v :=
      hcell0_eq v hv 1 Q1 a1 hQ1t hQ1d hQ1m v hv
        (v + WithLp.toLp 2 ![0, 0, 0, 0]) (v + WithLp.toLp 2 ![1, 1, 0, 0])
        (v + WithLp.toLp 2 ![1, 0, 1, 0]) (v + WithLp.toLp 2 ![1, 0, 0, 1])
        (WithLp.toLp 2 ![-1, 1, 1, 1])
        (by rw [det_fin_four_eq]; simp; norm_num)
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        ⟨0, true, by rw [hv1]⟩ ⟨0, false, by rw [hv0]⟩
        ⟨1, true, by rw [hv1]⟩ ⟨1, true, by rw [hv0]⟩
        ⟨2, true, by rw [hv1]⟩ ⟨2, true, by rw [hv0]⟩
        ⟨3, true, by rw [hv1]⟩ ⟨3, true, by rw [hv0]⟩
    have h1g : Q1 = Q0 (v + g1) ∧ a1 = a0 (v + g1) :=
      hcell0_eq v hv 1 Q1 a1 hQ1t hQ1d hQ1m (v + g1) (d4_add_mem_s2 hv hg1)
        (v + WithLp.toLp 2 ![0, 0, 0, 0]) (v + WithLp.toLp 2 ![1, 1, 0, 0])
        (v + WithLp.toLp 2 ![0, 1, 1, 0]) (v + WithLp.toLp 2 ![0, 1, 0, 1])
        (WithLp.toLp 2 ![1, -1, 1, 1])
        (by rw [det_fin_four_eq]; simp; norm_num)
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        ⟨0, true, by rw [hv1]⟩ ⟨1, false, by rw [hv0]; ext r; fin_cases r <;> simp [g1]⟩
        ⟨1, true, by rw [hv1]⟩ ⟨0, true, by rw [hv0]; ext r; fin_cases r <;> simp [g1]; ring⟩
        ⟨3, false, by rw [hv1]⟩ ⟨2, true, by rw [hv0]; ext r; fin_cases r <;> simp [g1]⟩
        ⟨2, false, by rw [hv1]⟩ ⟨3, true, by rw [hv0]; ext r; fin_cases r <;> simp [g1]⟩
    have h2g : Q1 = Q0 (v + g2) ∧ a1 = a0 (v + g2) :=
      hcell0_eq v hv 1 Q1 a1 hQ1t hQ1d hQ1m (v + g2) (d4_add_mem_s2 hv hg2)
        (v + WithLp.toLp 2 ![0, 0, 0, 0]) (v + WithLp.toLp 2 ![1, 0, 1, 0])
        (v + WithLp.toLp 2 ![0, 1, 1, 0]) (v + WithLp.toLp 2 ![0, 0, 1, 1])
        (WithLp.toLp 2 ![1, 1, -1, 1])
        (by rw [det_fin_four_eq]; simp; norm_num)
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        ⟨0, true, by rw [hv1]⟩ ⟨2, false, by rw [hv0]; ext r; fin_cases r <;> simp [g2]⟩
        ⟨2, true, by rw [hv1]⟩ ⟨0, true, by rw [hv0]; ext r; fin_cases r <;> simp [g2]; ring⟩
        ⟨3, false, by rw [hv1]⟩ ⟨1, true, by rw [hv0]; ext r; fin_cases r <;> simp [g2]⟩
        ⟨1, false, by rw [hv1]⟩ ⟨3, true, by rw [hv0]; ext r; fin_cases r <;> simp [g2]⟩
    have h3g : Q1 = Q0 (v + g3) ∧ a1 = a0 (v + g3) :=
      hcell0_eq v hv 1 Q1 a1 hQ1t hQ1d hQ1m (v + g3) (d4_add_mem_s2 hv hg3)
        (v + WithLp.toLp 2 ![0, 0, 0, 0]) (v + WithLp.toLp 2 ![1, 0, 0, 1])
        (v + WithLp.toLp 2 ![0, 1, 0, 1]) (v + WithLp.toLp 2 ![0, 0, 1, 1])
        (WithLp.toLp 2 ![1, 1, 1, -1])
        (by rw [det_fin_four_eq]; simp; norm_num)
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        ⟨0, true, by rw [hv1]⟩ ⟨3, false, by rw [hv0]; ext r; fin_cases r <;> simp [g3]⟩
        ⟨3, true, by rw [hv1]⟩ ⟨0, true, by rw [hv0]; ext r; fin_cases r <;> simp [g3]; ring⟩
        ⟨2, false, by rw [hv1]⟩ ⟨1, true, by rw [hv0]; ext r; fin_cases r <;> simp [g3]⟩
        ⟨1, false, by rw [hv1]⟩ ⟨2, true, by rw [hv0]; ext r; fin_cases r <;> simp [g3]⟩
    have h4g : Q1 = Q0 (v + g4) ∧ a1 = a0 (v + g4) :=
      hcell0_eq v hv 1 Q1 a1 hQ1t hQ1d hQ1m (v + g4) (d4_add_mem_s2 hv hg4)
        (v + WithLp.toLp 2 ![0, 1, 1, 0]) (v + WithLp.toLp 2 ![1, 1, 0, 0])
        (v + WithLp.toLp 2 ![1, 0, 1, 0]) (v + WithLp.toLp 2 ![1, 1, 1, 1])
        (WithLp.toLp 2 ![1, 1, 1, -1])
        (by rw [det_fin_four_eq]; simp; norm_num)
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        (by simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four])
        ⟨3, false, by rw [hv1]⟩ ⟨0, false, by rw [hv0]; ext r; fin_cases r <;> simp [g4]⟩
        ⟨1, true, by rw [hv1]⟩ ⟨2, false, by rw [hv0]; ext r; fin_cases r <;> simp [g4]⟩
        ⟨2, true, by rw [hv1]⟩ ⟨1, false, by rw [hv0]; ext r; fin_cases r <;> simp [g4]⟩
        ⟨0, false, by rw [hv1]⟩ ⟨3, true, by rw [hv0]; ext r; fin_cases r <;> simp [g4]⟩
    exact ⟨⟨h1g.1.symm.trans h01.1, h1g.2.symm.trans h01.2⟩,
      ⟨h2g.1.symm.trans h01.1, h2g.2.symm.trans h01.2⟩,
      ⟨h3g.1.symm.trans h01.1, h3g.2.symm.trans h01.2⟩,
      ⟨h4g.1.symm.trans h01.1, h4g.2.symm.trans h01.2⟩⟩
  have hshift_zsmul : ∀ (g : E4) (hg : g ∈ D4),
      (∀ (v : E4), v ∈ D4 → Q0 (v + g) = Q0 v ∧ a0 (v + g) = a0 v) →
      ∀ (k : ℤ) (v : E4), v ∈ D4 →
        Q0 (v + (k : ℝ) • g) = Q0 v ∧ a0 (v + (k : ℝ) • g) = a0 v := by
    intro g hg hstep k
    have hneg : ∀ (v : E4), v ∈ D4 → Q0 (v - g) = Q0 v ∧ a0 (v - g) = a0 v := by
      intro v hv
      have h := hstep (v - g) (d4_sub_mem_s2 hv hg)
      rw [sub_add_cancel] at h
      exact ⟨h.1.symm, h.2.symm⟩
    induction k using Int.induction_on with
    | zero => intro v _hv; simp
    | succ n ih =>
      intro v hv
      have hvn : v + ((n : ℤ) : ℝ) • g ∈ D4 := by
        rcases hg with ⟨zg, hzg, heg⟩
        exact d4_add_mem_s2 hv ⟨fun i => (n : ℤ) * zg i, fun i => by simp [hzg i],
          by rw [← Finset.mul_sum]; exact heg.mul_left (n : ℤ)⟩
      have hsub : v + (((n + 1 : ℤ) : ℝ)) • g = (v + ((n : ℤ) : ℝ) • g) + g := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hsub]
      have h1 := hstep _ hvn
      have h2 := ih v hv
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    | pred n ih =>
      intro v hv
      have hvn : v + ((-(n : ℤ) : ℤ) : ℝ) • g ∈ D4 := by
        rcases hg with ⟨zg, hzg, heg⟩
        exact d4_add_mem_s2 hv ⟨fun i => (-(n : ℤ)) * zg i, fun i => by simp [hzg i],
          by rw [← Finset.mul_sum]; exact heg.mul_left (-(n : ℤ))⟩
      have hsub : v + (((-(n : ℤ) - 1 : ℤ) : ℝ)) • g = (v + ((-(n : ℤ) : ℤ) : ℝ) • g) - g := by
        push_cast; rw [sub_smul, one_smul, add_sub_assoc]
      rw [hsub]
      have h1 := hneg _ hvn
      have h2 := ih v hv
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hQ0_const : ∀ (v : E4), v ∈ D4 → Q0 v = Q0 0 ∧ a0 v = a0 0 := by
    intro v hv
    rcases hv with ⟨z, hz, ⟨m, hm⟩⟩
    let c3 : ℤ := z 3
    let c4 : ℤ := m
    let c1 : ℤ := z 1 - m
    let c2 : ℤ := z 2 - m
    have hv_decomp : v = (((0 + (c1 : ℝ) • g1) + (c2 : ℝ) • g2) + (c3 : ℝ) • g3) + (c4 : ℝ) • g4 := by
      ext r
      rw [hz r]
      rw [Fin.sum_univ_four] at hm
      fin_cases r
      · simp only [g1, g2, g3, g4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        have h0 : z 0 = -c1 - c2 - c3 := by dsimp [c1, c2, c3, c4]; omega
        change (z 0 : ℝ) = _
        rw [h0]; push_cast; norm_num; ring
      · simp only [g1, g2, g3, g4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        have h1 : z 1 = c1 + c4 := by dsimp [c1, c4]; omega
        change (z 1 : ℝ) = _
        rw [h1]; push_cast; norm_num
      · simp only [g1, g2, g3, g4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        have h2 : z 2 = c2 + c4 := by dsimp [c2, c4]; omega
        change (z 2 : ℝ) = _
        rw [h2]; push_cast; norm_num
      · simp only [g1, g2, g3, g4, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        change (z 3 : ℝ) = _
        dsimp [c3]; norm_num
    have h1 := hshift_zsmul g1 hg1 (fun w hw => (hshift_gens w hw).1) c1 0 zero_mem_D4
    have hv1' : (0 : E4) + (c1 : ℝ) • g1 ∈ D4 := by
      rcases hg1 with ⟨zg, hzg, heg⟩
      exact d4_add_mem_s2 zero_mem_D4 ⟨fun i => c1 * zg i, fun i => by simp [hzg i],
        by rw [← Finset.mul_sum]; exact heg.mul_left c1⟩
    have h2 := hshift_zsmul g2 hg2 (fun w hw => (hshift_gens w hw).2.1) c2 _ hv1'
    have hv2' : ((0 : E4) + (c1 : ℝ) • g1) + (c2 : ℝ) • g2 ∈ D4 := by
      rcases hg2 with ⟨zg, hzg, heg⟩
      exact d4_add_mem_s2 hv1' ⟨fun i => c2 * zg i, fun i => by simp [hzg i],
        by rw [← Finset.mul_sum]; exact heg.mul_left c2⟩
    have h3 := hshift_zsmul g3 hg3 (fun w hw => (hshift_gens w hw).2.2.1) c3 _ hv2'
    have hv3' : (((0 : E4) + (c1 : ℝ) • g1) + (c2 : ℝ) • g2) + (c3 : ℝ) • g3 ∈ D4 := by
      rcases hg3 with ⟨zg, hzg, heg⟩
      exact d4_add_mem_s2 hv2' ⟨fun i => c3 * zg i, fun i => by simp [hzg i],
        by rw [← Finset.mul_sum]; exact heg.mul_left c3⟩
    have h4 := hshift_zsmul g4 hg4 (fun w hw => (hshift_gens w hw).2.2.2) c4 _ hv3'
    rw [hv_decomp]
    exact ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)),
      h4.2.trans (h3.2.trans (h2.2.trans h1.2))⟩
  let Q := Q0 0
  let a := a0 0
  have hQtQ : Qᵀ * Q = 1 := (hQ0_spec 0 zero_mem_D4).1
  have hQdet : Q.det = 1 := (hQ0_spec 0 zero_mem_D4).2.1
  have hQQt : Q * Qᵀ = 1 := by
    have hunit : IsUnit Q.det := by rw [hQdet]; exact isUnit_one
    have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQtQ
    rw [← hinv]; exact Matrix.mul_nonsing_inv Q hunit
  let Φ : E4 ≃ᵢ E4 :=
    { toFun := fun x => Q.toEuclideanLin x + a
      invFun := fun y => Qᵀ.toEuclideanLin (y - a)
      left_inv := fun x => by
        dsimp only
        rw [add_sub_cancel_right]
        ext r
        change (Qᵀ *ᵥ (Q *ᵥ x.ofLp)) r = x r
        rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
      right_inv := fun y => by
        dsimp only
        have h : Q.toEuclideanLin (Qᵀ.toEuclideanLin (y - a)) = y - a := by
          ext r
          change (Q *ᵥ (Qᵀ *ᵥ (y - a).ofLp)) r = (y - a) r
          rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
        rw [h, sub_add_cancel]
      isometry_toFun := by
        refine Isometry.of_dist_eq fun x y => ?_
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : (Q.toEuclideanLin x + a) - (Q.toEuclideanLin y + a) = Q.toEuclideanLin (x - y) := by
          rw [map_sub]; abel
        rw [hsub]
        have hsq : ‖Q.toEuclideanLin (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          change dotProduct (Q *ᵥ (x - y).ofLp) (Q *ᵥ (x - y).ofLp) =
            dotProduct (x - y).ofLp (x - y).ofLp
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQtQ,
            Matrix.one_mulVec]
        nlinarith [norm_nonneg (Q.toEuclideanLin (x - y)), norm_nonneg (x - y)] }
  have hmap_eq : ∀ v ∈ D4, ch.map v = Φ v := by
    intro v hv
    have hv_vert : v + orbitVertex 0 0 false = v := by
      rw [hv0]; ext r; fin_cases r <;> simp
    have hmap := (hQ0_spec v hv).2.2 0 false
    rw [hv_vert] at hmap
    have hQeq : Q0 v = Q := (hQ0_const v hv).1
    have haeq : a0 v = a := (hQ0_const v hv).2
    rw [hQeq, haeq] at hmap
    exact hmap
  refine ⟨Φ, ?_⟩
  rw [← ch.image_D4]
  ext y
  simp only [Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, (hmap_eq v hv).symm⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hmap_eq v hv⟩

end D4GaussianOptimality
