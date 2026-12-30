-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.Defs

/-!
# Non-Vacuous Witnesses and Fundamental Constants

Concrete compiled checks showing:
1. `deltaStar = √(1 - cStar²)` and `0.973 < deltaStar`.
2. The explicit orthogonal map `d4ProjIso : E4 ≃ₗᵢ[ℝ] E4` realizing the planar projection
   `((x₀ + x₁ + x₂)/√3, x₃)` of `D₄` onto the triangular lattice of minimum `2/√3` and covolume
   `2/√3 = 1/α`, with `A₂` fibers of covolume `√3`.
3. `checkerboard` satisfies `LatticeIndexedPlanes checkerboard alpha` (hence `deltaStar + σ`)
   and `PlanarBravaisLayers checkerboard (√3)`.
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real
open scoped InnerProductSpace Matrix

/-- `deltaStar = √(1 - cStar²)`. -/
theorem deltaStar_eq_sqrt_one_sub_sq :
    deltaStar = Real.sqrt (1 - cStar ^ 2) := by
  unfold deltaStar cStar
  congr 1
  have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- The threshold `δ_*` is strictly greater than `0.973` (as stated in the abstract). -/
theorem deltaStar_gt_973 : (973 / 1000 : ℝ) < deltaStar := by
  unfold deltaStar
  rw [Real.lt_sqrt (by norm_num)]
  have h33 : (5744 / 1000 : ℝ) < Real.sqrt 33 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  nlinarith

/-- `alpha < deltaStar`. -/
theorem alpha_lt_deltaStar : alpha < deltaStar := by
  unfold alpha deltaStar
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h33 : (5 : ℝ) < Real.sqrt 33 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [Real.lt_sqrt (by positivity)]
  nlinarith

/-- Explicit orthogonal matrix sending `D₄` to its layered `A₂ × P` representation:
horizontal rows `(1/√2, -1/√2, 0, 0)`, `(1/√6, 1/√6, -2/√6, 0)`;
transverse rows `(1/√3, 1/√3, 1/√3, 0)`, `(0, 0, 0, 1)`. -/
def d4ProjMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0, 0;
     1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6), 0;
     1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3, 0;
     0, 0, 0, 1]

theorem d4ProjMat_mul_transpose : d4ProjMat * d4ProjMatᵀ = 1 := by
  ext i j
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have h6ne : Real.sqrt 6 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp [d4ProjMat, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;>
    nlinarith

theorem d4ProjMat_transpose_mul : d4ProjMatᵀ * d4ProjMat = 1 := by
  ext i j
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have h6ne : Real.sqrt 6 ≠ 0 := by positivity
  fin_cases i <;> fin_cases j <;>
    simp [d4ProjMat, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;>
    simp only [h2, h3, h6] <;>
    ring

private theorem toEuclideanLin_apply_coord (M : Matrix (Fin 4) (Fin 4) ℝ) (v : E4) (i : Fin 4) :
    (M.toEuclideanLin v) i = ∑ j : Fin 4, M i j * v j := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct]

/-- The orthogonal linear isometry `d4ProjIso : E4 ≃ₗᵢ[ℝ] E4` from `d4ProjMat`. -/
def d4ProjIso : E4 ≃ₗᵢ[ℝ] E4 :=
  { toLinearEquiv :=
      { toFun := d4ProjMat.toEuclideanLin
        invFun := d4ProjMatᵀ.toEuclideanLin
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun v => by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
          have h2ne : Real.sqrt 2 ≠ 0 := by positivity
          have h3ne : Real.sqrt 3 ≠ 0 := by positivity
          have h6ne : Real.sqrt 6 ≠ 0 := by positivity
          ext i
          fin_cases i <;>
            simp [toEuclideanLin_apply_coord, d4ProjMat, Fin.sum_univ_four] <;>
            field_simp <;>
            simp only [h2, h3, h6] <;>
            ring
        right_inv := fun v => by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
          have h2ne : Real.sqrt 2 ≠ 0 := by positivity
          have h3ne : Real.sqrt 3 ≠ 0 := by positivity
          have h6ne : Real.sqrt 6 ≠ 0 := by positivity
          ext i
          fin_cases i <;>
            simp [toEuclideanLin_apply_coord, d4ProjMat, Fin.sum_univ_four] <;>
            field_simp <;>
            simp only [h2, h3, h6] <;>
            ring }
    norm_map' := fun v => by
      have hsq : ‖d4ProjMat.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
        have h2ne : Real.sqrt 2 ≠ 0 := by positivity
        have h3ne : Real.sqrt 3 ≠ 0 := by positivity
        have h6ne : Real.sqrt 6 ≠ 0 := by positivity
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_four, toEuclideanLin_apply_coord, d4ProjMat,
          Real.norm_eq_abs, sq_abs]
        field_simp
        simp only [h2, h3, h6]
        ring
      change ‖d4ProjMat.toEuclideanLin v‖ = ‖v‖
      nlinarith [norm_nonneg (d4ProjMat.toEuclideanLin v), norm_nonneg v] }

theorem d4ProjIso_apply_coord (v : E4) (i : Fin 4) :
    (d4ProjIso v) i = ∑ j : Fin 4, d4ProjMat i j * v j :=
  toEuclideanLin_apply_coord d4ProjMat v i

/-- Standard triangular transverse basis of minimum `2/√3` and covolume `2/√3 = 1/α`. -/
def triTransBasis : Fin 2 → E2 :=
  ![WithLp.toLp 2 ![1 / Real.sqrt 3, 1], WithLp.toLp 2 ![1 / Real.sqrt 3, -1]]

theorem covol2_triTransBasis : covol2 triTransBasis = 2 / Real.sqrt 3 := by
  unfold covol2 triTransBasis
  have hpos : (0 : ℝ) < Real.sqrt 3 := by positivity
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
  have hval : (1 / Real.sqrt 3) * (-1 : ℝ) - 1 * (1 / Real.sqrt 3) = -(2 / Real.sqrt 3) := by ring
  rw [hval, abs_neg, abs_of_pos (by positivity)]

theorem triTransBasis_linIndep : LinearIndependent ℝ triTransBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : E2 => v 0) hg
  have h1 := congrArg (fun v : E2 => v 1) hg
  simp only [Fin.sum_univ_two, triTransBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
  have hsum : g 0 + g 1 = 0 := by
    have : (g 0 + g 1) * (1 / Real.sqrt 3) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  have hdiff : g 0 - g 1 = 0 := by linarith
  intro i
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith

/-- Standard horizontal `A₂` basis of minimum `√2` and covolume `√3`. -/
def triHorizBasis : Fin 2 → E2 :=
  ![WithLp.toLp 2 ![Real.sqrt 2, 0], WithLp.toLp 2 ![-(1 / Real.sqrt 2), Real.sqrt 3 / Real.sqrt 2]]

theorem covol2_triHorizBasis : covol2 triHorizBasis = Real.sqrt 3 := by
  unfold covol2 triHorizBasis
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h3pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
  have hval : Real.sqrt 2 * (Real.sqrt 3 / Real.sqrt 2) - 0 * -(1 / Real.sqrt 2) = Real.sqrt 3 := by
    field_simp
    ring
  rw [hval, abs_of_pos h3pos]

theorem triHorizBasis_linIndep : LinearIndependent ℝ triHorizBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : E2 => v 0) hg
  have h1 := congrArg (fun v : E2 => v 1) hg
  simp only [Fin.sum_univ_two, triHorizBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
  have hg1 : g 1 = 0 := by
    have : g 1 * (Real.sqrt 3 / Real.sqrt 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_mul, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right (by positivity)
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Non-vacuous witness for Theorem 3: `checkerboard` satisfies `LatticeIndexedPlanes` at
density `α = √3/2 < δ_*`. -/
theorem checkerboard_latticeIndexedPlanes :
    LatticeIndexedPlanes checkerboard alpha := by
  refine ⟨d4ProjIso, triTransBasis, 0, triTransBasis_linIndep, ?_, ?_⟩
  · rw [covol2_triTransBasis]
    unfold alpha
    have h3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    rfl
  · intro v
    rcases v.property with ⟨z, hz, ⟨k, hk⟩⟩
    rw [Fin.sum_univ_four] at hk
    let m : ℤ := z 0 + z 1 + z 2
    have hmn : m + z 3 = 2 * k := by omega
    refine ⟨![k, m - k], ?_⟩
    ext j
    fin_cases j
    · simp [projY, shift2, triTransBasis, checkerboard, d4ProjIso_apply_coord, d4ProjMat,
        Fin.sum_univ_four, hz]
      have hm : (m : ℝ) = (z 0 : ℝ) + (z 1 : ℝ) + (z 2 : ℝ) := by push_cast [m]; rfl
      rw [hm]; ring
    · simp [projY, shift2, triTransBasis, checkerboard, d4ProjIso_apply_coord, d4ProjMat,
        Fin.sum_univ_four, hz]
      have hmnr : (m : ℝ) + (z 3 : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hmn
      linarith

/-- Non-vacuous witness for Theorem 2: `checkerboard` satisfies `PlanarBravaisLayers` with
covolume `√3`. -/
theorem checkerboard_planarBravaisLayers :
    PlanarBravaisLayers checkerboard (Real.sqrt 3) := by
  -- Index layers by `(k, q) : ℤ × ℤ`, representing `m = k + q` and `z₃ = k - q`.
  -- Within each fiber `z₀ + z₁ + z₂ = m`, write `(z₀, z₁, z₂) = (u, v - u, m - v)` for `(u, v) : ℤ × ℤ`.
  let I := ℤ × ℤ
  let y : I → E2 := fun pq => shift2 triTransBasis ![pq.1, pq.2]
  let p : I → E2 := fun pq =>
    WithLp.toLp 2 ![0, -(((pq.1 + pq.2 : ℤ) : ℝ) * (2 / Real.sqrt 6))]
  let b : I → Fin 2 → E2 := fun _ => triHorizBasis
  let toSite : I × (Fin 2 → ℤ) → checkerboard.Site := fun ⟨⟨k, q⟩, n⟩ =>
    ⟨intVec ![n 0, n 1 - n 0, (k + q) - n 1, k - q],
      ⟨![n 0, n 1 - n 0, (k + q) - n 1, k - q], fun _ => rfl,
        ⟨k, by simp [Fin.sum_univ_four]⟩⟩⟩
  let fromSite : checkerboard.Site → I × (Fin 2 → ℤ) := fun v =>
    let z := v.property.choose
    let k := v.property.choose_spec.2.choose
    let m := z 0 + z 1 + z 2
    ((k, m - k), ![z 0, z 0 + z 1])
  have hleft : Function.LeftInverse fromSite toSite := by
    rintro ⟨⟨k, q⟩, n⟩
    dsimp only [fromSite, toSite]
    have hz := (toSite ((k, q), n)).property.choose_spec.1
    have hk := (toSite ((k, q), n)).property.choose_spec.2.choose_spec
    have h0 : ((toSite ((k, q), n)).property.choose 0 : ℝ) = (n 0 : ℝ) := (hz 0).symm
    have h1 : ((toSite ((k, q), n)).property.choose 1 : ℝ) = ((n 1 - n 0 : ℤ) : ℝ) := (hz 1).symm
    have h2 : ((toSite ((k, q), n)).property.choose 2 : ℝ) = (((k + q) - n 1 : ℤ) : ℝ) := (hz 2).symm
    have h3 : ((toSite ((k, q), n)).property.choose 3 : ℝ) = ((k - q : ℤ) : ℝ) := (hz 3).symm
    have hz0 : (toSite ((k, q), n)).property.choose 0 = n 0 := by exact_mod_cast h0
    have hz1 : (toSite ((k, q), n)).property.choose 1 = n 1 - n 0 := by exact_mod_cast h1
    have hz2 : (toSite ((k, q), n)).property.choose 2 = (k + q) - n 1 := by exact_mod_cast h2
    have hz3 : (toSite ((k, q), n)).property.choose 3 = k - q := by exact_mod_cast h3
    have hk' : (toSite ((k, q), n)).property.choose 0 +
        (toSite ((k, q), n)).property.choose 1 +
        (toSite ((k, q), n)).property.choose 2 +
        (toSite ((k, q), n)).property.choose 3 =
        (toSite ((k, q), n)).property.choose_spec.2.choose +
        (toSite ((k, q), n)).property.choose_spec.2.choose := by
      simpa [Fin.sum_univ_four] using hk
    rw [hz0, hz1, hz2, hz3] at hk'
    have hk_eq : (toSite ((k, q), n)).property.choose_spec.2.choose = k := by omega
    apply Prod.ext
    · apply Prod.ext
      · exact hk_eq
      · dsimp only; rw [hz0, hz1, hz2, hk_eq]; omega
    · ext j
      fin_cases j
      · simp [hz0]
      · simp [hz0, hz1]
  have hright : Function.RightInverse fromSite toSite := by
    intro v
    apply Subtype.ext
    ext j
    dsimp only [fromSite, toSite]
    have hz := v.property.choose_spec.1
    have hk := v.property.choose_spec.2.choose_spec
    have hk' : v.property.choose 0 + v.property.choose 1 + v.property.choose 2 +
        v.property.choose 3 =
        v.property.choose_spec.2.choose + v.property.choose_spec.2.choose := by
      simpa [Fin.sum_univ_four] using hk
    fin_cases j
    · simp [intVec, hz 0]
    · simp [intVec, hz 1]
    · simp [intVec, hz 2]
    · simp [intVec]
      rw [hz 3]
      have h3eq : v.property.choose_spec.2.choose -
          (v.property.choose 0 + v.property.choose 1 + v.property.choose 2 -
            v.property.choose_spec.2.choose) = v.property.choose 3 := by omega
      have h3r : ((v.property.choose_spec.2.choose -
          (v.property.choose 0 + v.property.choose 1 + v.property.choose 2 -
            v.property.choose_spec.2.choose) : ℤ) : ℝ) = (v.property.choose 3 : ℝ) := by
        exact_mod_cast h3eq
      push_cast at h3r
      exact h3r
  let e : I × (Fin 2 → ℤ) ≃ checkerboard.Site := ⟨toSite, fromSite, hleft, hright⟩
  refine ⟨d4ProjIso, I, y, p, b, e,
    fun _ => ⟨triHorizBasis_linIndep, covol2_triHorizBasis.le⟩, ?_⟩
  rintro ⟨k, q⟩ n
  ext j
  change (d4ProjIso (checkerboard.pos (toSite ((k, q), n)))) j =
    (combine2 (p (k, q) + shift2 (b (k, q)) n) (y (k, q))) j
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have h6ne : Real.sqrt 6 ≠ 0 := by positivity
  fin_cases j
  · simp [checkerboard, toSite, d4ProjIso_apply_coord, d4ProjMat, intVec,
      combine2, p, b, shift2, triHorizBasis, Fin.sum_univ_four]
    field_simp
    rw [h2]; ring
  · simp [checkerboard, toSite, d4ProjIso_apply_coord, d4ProjMat, intVec,
      combine2, p, b, shift2, triHorizBasis, Fin.sum_univ_four]
    rw [h6]
    field_simp
    rw [h3]; ring
  · simp [checkerboard, toSite, d4ProjIso_apply_coord, d4ProjMat, intVec,
      combine2, y, shift2, triTransBasis, Fin.sum_univ_four]
    ring
  · simp [checkerboard, toSite, d4ProjIso_apply_coord, d4ProjMat, intVec,
      combine2, y, shift2, triTransBasis, Fin.sum_univ_four]
    ring

/-- Non-vacuous witness: `checkerboard` (`D₄`) has centered-ball density `1 / 2`. -/
theorem checkerboard_halfDensity : checkerboard.HalfDensity := by
  open MeasureTheory Filter Topology in
  -- Fundamental domain `F0 = [0,1)^3 × [0,2)` tiles `ℝ⁴` pairwise disjointly under `D₄`,
  -- has volume `2`, and diameter bound `‖u‖ ≤ 3`.
  let B0 : Set (Fin 4 → ℝ) :=
    Set.univ.pi fun i : Fin 4 => if i = 3 then Set.Ico (0 : ℝ) 2 else Set.Ico (0 : ℝ) 1
  let F0 : Set E4 := WithLp.toLp 2 '' B0
  have hB0_meas : MeasurableSet B0 :=
    MeasurableSet.univ_pi fun i => by split <;> exact measurableSet_Ico
  have hF0_meas : MeasurableSet F0 :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding.measurableSet_image.mpr hB0_meas
  have hF0_vol : volume F0 = 2 := by
    have hpre : F0 = (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹' B0 :=
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).toEquiv.image_eq_preimage_symm B0
    rw [hpre, (PiLp.volume_preserving_toLp (Fin 4)).symm.measure_preimage hB0_meas.nullMeasurableSet]
    rw [volume_pi, Measure.pi_pi]
    simp [Fin.prod_univ_four, Real.volume_Ico]
  have hF0_norm : ∀ u ∈ F0, ‖u‖ ≤ 3 := by
    rintro _ ⟨x, hx, rfl⟩
    have h0 : 0 ≤ x 0 ∧ x 0 < 1 := by simpa using hx 0 (Set.mem_univ _)
    have h1 : 0 ≤ x 1 ∧ x 1 < 1 := by simpa using hx 1 (Set.mem_univ _)
    have h2 : 0 ≤ x 2 ∧ x 2 < 1 := by simpa using hx 2 (Set.mem_univ _)
    have h3 : 0 ≤ x 3 ∧ x 3 < 2 := by simpa using hx 3 (Set.mem_univ _)
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ 9 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 x)]
  let tile : checkerboard.Site → Set E4 := fun v => (fun u => checkerboard.pos v + u) '' F0
  have htile_meas (v : checkerboard.Site) : MeasurableSet (tile v) :=
    (measurableEmbedding_addLeft (checkerboard.pos v)).measurableSet_image.mpr hF0_meas
  have htile_vol (v : checkerboard.Site) : volume (tile v) = 2 := by
    have hpre : tile v = (fun x => -checkerboard.pos v + x) ⁻¹' F0 := by
      ext x; simp only [tile, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩; simpa using hu
      · intro hx; exact ⟨-checkerboard.pos v + x, hx, by abel⟩
    rw [hpre, (measurePreserving_add_left volume (-checkerboard.pos v)).measure_preimage hF0_meas.nullMeasurableSet,
      hF0_vol]
  have htile_disj : Set.PairwiseDisjoint (Set.univ : Set checkerboard.Site) tile := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨u₁, ⟨x₁, hx₁, rfl⟩, hx1⟩ ⟨u₂, ⟨x₂, hx₂, rfl⟩, hx2⟩
    have heq : checkerboard.pos v₁ + WithLp.toLp 2 x₁ = checkerboard.pos v₂ + WithLp.toLp 2 x₂ :=
      hx1.trans hx2.symm
    rcases v₁.property with ⟨z₁, hz₁, he₁⟩
    rcases v₂.property with ⟨z₂, hz₂, he₂⟩
    have hcoord (i : Fin 4) : (z₁ i : ℝ) + x₁ i = (z₂ i : ℝ) + x₂ i := by
      have := congrArg (fun w : E4 => w i) heq
      simpa [checkerboard, hz₁ i, hz₂ i] using this
    have h0 : z₁ 0 = z₂ 0 := by
      have a1 : 0 ≤ x₁ 0 ∧ x₁ 0 < 1 := by simpa using hx₁ 0 (Set.mem_univ _)
      have a2 : 0 ≤ x₂ 0 ∧ x₂ 0 < 1 := by simpa using hx₂ 0 (Set.mem_univ _)
      have : |((z₁ 0 - z₂ 0 : ℤ) : ℝ)| < 1 := by
        push_cast; rw [abs_lt]; constructor <;> linarith [hcoord 0]
      have : |(z₁ 0 - z₂ 0 : ℤ)| < 1 := by exact_mod_cast this
      rcases abs_lt.mp this with ⟨hA, hB⟩; omega
    have h1 : z₁ 1 = z₂ 1 := by
      have a1 : 0 ≤ x₁ 1 ∧ x₁ 1 < 1 := by simpa using hx₁ 1 (Set.mem_univ _)
      have a2 : 0 ≤ x₂ 1 ∧ x₂ 1 < 1 := by simpa using hx₂ 1 (Set.mem_univ _)
      have : |((z₁ 1 - z₂ 1 : ℤ) : ℝ)| < 1 := by
        push_cast; rw [abs_lt]; constructor <;> linarith [hcoord 1]
      have : |(z₁ 1 - z₂ 1 : ℤ)| < 1 := by exact_mod_cast this
      rcases abs_lt.mp this with ⟨hA, hB⟩; omega
    have h2 : z₁ 2 = z₂ 2 := by
      have a1 : 0 ≤ x₁ 2 ∧ x₁ 2 < 1 := by simpa using hx₁ 2 (Set.mem_univ _)
      have a2 : 0 ≤ x₂ 2 ∧ x₂ 2 < 1 := by simpa using hx₂ 2 (Set.mem_univ _)
      have : |((z₁ 2 - z₂ 2 : ℤ) : ℝ)| < 1 := by
        push_cast; rw [abs_lt]; constructor <;> linarith [hcoord 2]
      have : |(z₁ 2 - z₂ 2 : ℤ)| < 1 := by exact_mod_cast this
      rcases abs_lt.mp this with ⟨hA, hB⟩; omega
    have h3 : z₁ 3 = z₂ 3 := by
      have a1 : 0 ≤ x₁ 3 ∧ x₁ 3 < 2 := by simpa using hx₁ 3 (Set.mem_univ _)
      have a2 : 0 ≤ x₂ 3 ∧ x₂ 3 < 2 := by simpa using hx₂ 3 (Set.mem_univ _)
      have : |((z₁ 3 - z₂ 3 : ℤ) : ℝ)| < 2 := by
        push_cast; rw [abs_lt]; constructor <;> linarith [hcoord 3]
      have : |(z₁ 3 - z₂ 3 : ℤ)| < 2 := by exact_mod_cast this
      rcases abs_lt.mp this with ⟨hA, hB⟩
      rcases he₁ with ⟨k₁, hk₁⟩; rcases he₂ with ⟨k₂, hk₂⟩
      rw [Fin.sum_univ_four] at hk₁ hk₂; omega
    apply hne; apply Subtype.ext; ext i
    rw [hz₁ i, hz₂ i]; fin_cases i <;> simp [h0, h1, h2, h3]
  have hcover (x : E4) : ∃ v : checkerboard.Site, x ∈ tile v := by
    let s : ℤ := ⌊x 0⌋ + ⌊x 1⌋ + ⌊x 2⌋ + ⌊x 3⌋
    let z3 : ℤ := if Even s then ⌊x 3⌋ else ⌊x 3⌋ - 1
    let z : Fin 4 → ℤ := ![⌊x 0⌋, ⌊x 1⌋, ⌊x 2⌋, z3]
    have hz_even : Even (∑ i : Fin 4, z i) := by
      rw [Fin.sum_univ_four]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases hs : Even s
      · simp only [z3, ite_eq_left hs]; exact hs
      · simp only [z3, ite_eq_right hs]
        rcases Int.even_or_odd s with he | ⟨k, hk⟩
        · exact (hs he).elim
        · exact ⟨k, by dsimp only [s] at hk; omega⟩
    let v : checkerboard.Site := ⟨intVec z, ⟨z, fun _ => rfl, hz_even⟩⟩
    refine ⟨v, x - checkerboard.pos v, ?_, add_sub_cancel _ _⟩
    refine ⟨fun i => x i - (z i : ℝ), fun i _ => ?_, by ext i; rfl⟩
    fin_cases i
    · change 0 ≤ x 0 - (⌊x 0⌋ : ℝ) ∧ x 0 - (⌊x 0⌋ : ℝ) < 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    · change 0 ≤ x 1 - (⌊x 1⌋ : ℝ) ∧ x 1 - (⌊x 1⌋ : ℝ) < 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    · change 0 ≤ x 2 - (⌊x 2⌋ : ℝ) ∧ x 2 - (⌊x 2⌋ : ℝ) < 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    · change 0 ≤ x 3 - (z3 : ℝ) ∧ x 3 - (z3 : ℝ) < 2
      by_cases hs : Even s
      · simp only [z3, ite_eq_left hs]
        exact ⟨sub_nonneg.mpr (Int.floor_le _),
          by linarith [Int.lt_floor_add_one (x 3)]⟩
      · simp only [z3, ite_eq_right hs, Int.cast_sub, Int.cast_one]
        exact ⟨by linarith [Int.floor_le (x 3)], by linarith [Int.lt_floor_add_one (x 3)]⟩
  -- Explicit formula for `volume.real (Metric.ball (0 : E4) s)` for `0 ≤ s`.
  have hball_vol (s : ℝ) (hs : 0 ≤ s) :
      volume (Metric.ball (0 : E4) s) = ENNReal.ofReal ((Real.pi ^ 2 / 2) * s ^ 4) := by
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hgam : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
      have h1 : (((4 : ℕ) : ℝ) / 2 + 1) = (2 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      have h2 : (2 : ℝ) = (1 : ℝ) + 1 := by norm_num
      rw [h2, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one]; ring
    have hpi : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    rw [hgam, hpi, ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hball_real (s : ℝ) (hs : 0 ≤ s) :
      volume.real (Metric.ball (0 : E4) s) = (Real.pi ^ 2 / 2) * s ^ 4 := by
    rw [Measure.real, hball_vol s hs, ENNReal.toReal_ofReal (by positivity)]
  -- Sandwich inequality for all `r > 3`.
  have hbounds : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) * ((r - 3) / r) ^ 4 ≤
        ((checkerboard.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r) ∧
      ((checkerboard.window r).card : ℝ) / volume.real (Metric.ball (0 : E4) r) ≤
        (1 / 2 : ℝ) * ((r + 3) / r) ^ 4 := by
    refine Filter.eventually_atTop.mpr ⟨4, fun r hr => ?_⟩
    have hr_pos : 0 < r := by linarith
    have hr3_pos : 0 ≤ r - 3 := by linarith
    have hrp3_pos : 0 ≤ r + 3 := by linarith
    -- Upper bound: `⋃_{v ∈ window r} tile v ⊆ ball 0 (r + 3)`.
    have hup_sub : (⋃ v ∈ checkerboard.window r, tile v) ⊆ Metric.ball (0 : E4) (r + 3) := by
      rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, u, hu, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hnv : ‖checkerboard.pos v‖ < r := by
        simpa [Config.window] using hv
      have hnu : ‖u‖ ≤ 3 := hF0_norm u hu
      calc ‖checkerboard.pos v + u‖ ≤ ‖checkerboard.pos v‖ + ‖u‖ := norm_add_le _ _
        _ < r + 3 := by linarith
    have hup_vol : ((checkerboard.window r).card : ℝ) * 2 ≤
        volume.real (Metric.ball (0 : E4) (r + 3)) := by
      have h1 : (∑ v ∈ checkerboard.window r, volume (tile v)) ≤ volume (Metric.ball (0 : E4) (r + 3)) := by
        rw [← measure_biUnion_finset (htile_disj.subset (Set.subset_univ _)) (fun v _ => htile_meas v)]
        exact measure_mono hup_sub
      simp_rw [htile_vol] at h1
      rw [Finset.sum_const, nsmul_eq_mul, hball_vol (r + 3) hrp3_pos,
        show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
      rw [hball_real (r + 3) hrp3_pos]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    -- Lower bound: `ball 0 (r - 3) ⊆ ⋃_{v ∈ window r} tile v`.
    have hlo_sub : Metric.ball (0 : E4) (r - 3) ⊆ (⋃ v ∈ checkerboard.window r, tile v) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      obtain ⟨v, hv⟩ := hcover x
      rcases hv with ⟨u, hu, rfl⟩
      refine Set.mem_iUnion₂.mpr ⟨v, ?_, u, hu, rfl⟩
      have hnu : ‖u‖ ≤ 3 := hF0_norm u hu
      have hnv : ‖checkerboard.pos v‖ < r := by
        calc ‖checkerboard.pos v‖ = ‖(checkerboard.pos v + u) - u‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖checkerboard.pos v + u‖ + ‖u‖ := norm_sub_le _ _
          _ < r := by linarith
      simpa [Config.window] using hnv
    have hlo_vol : volume.real (Metric.ball (0 : E4) (r - 3)) ≤
        ((checkerboard.window r).card : ℝ) * 2 := by
      have h1 : volume (Metric.ball (0 : E4) (r - 3)) ≤ ∑ v ∈ checkerboard.window r, volume (tile v) := by
        rw [← measure_biUnion_finset (htile_disj.subset (Set.subset_univ _)) (fun v _ => htile_meas v)]
        exact measure_mono hlo_sub
      simp_rw [htile_vol] at h1
      rw [Finset.sum_const, nsmul_eq_mul, hball_vol (r - 3) hr3_pos,
        show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
      rw [hball_real (r - 3) hr3_pos]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hvol_r_pos : 0 < volume.real (Metric.ball (0 : E4) r) := by
      rw [hball_real r hr_pos.le]; positivity
    constructor
    · rw [le_div_iff₀ hvol_r_pos, hball_real r hr_pos.le]
      rw [hball_real (r - 3) hr3_pos] at hlo_vol
      have heq : (1 / 2 : ℝ) * ((r - 3) / r) ^ 4 * ((Real.pi ^ 2 / 2) * r ^ 4) =
          (Real.pi ^ 2 / 2) * (r - 3) ^ 4 / 2 := by field_simp [hr_pos.ne']
      linarith
    · rw [div_le_iff₀ hvol_r_pos, hball_real r hr_pos.le]
      rw [hball_real (r + 3) hrp3_pos] at hup_vol
      have heq : (1 / 2 : ℝ) * ((r + 3) / r) ^ 4 * ((Real.pi ^ 2 / 2) * r ^ 4) =
          (Real.pi ^ 2 / 2) * (r + 3) ^ 4 / 2 := by field_simp [hr_pos.ne']
      linarith
  have ht_lo : Tendsto (fun r : ℝ => (1 / 2 : ℝ) * ((r - 3) / r) ^ 4) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun r : ℝ => (r - 3) / r) atTop (𝓝 1) := by
      have hrew : (fun r : ℝ => (r - 3) / r) =ᶠ[atTop] fun r : ℝ => 1 - 3 * r⁻¹ := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        field_simp [hr.ne']
      have ht : Tendsto (fun r : ℝ => (1 : ℝ) - 3 * r⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul 3)
      exact ht.congr' hrew.symm
    simpa using (h1.pow 4).const_mul (1 / 2 : ℝ)
  have ht_hi : Tendsto (fun r : ℝ => (1 / 2 : ℝ) * ((r + 3) / r) ^ 4) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun r : ℝ => (r + 3) / r) atTop (𝓝 1) := by
      have hrew : (fun r : ℝ => (r + 3) / r) =ᶠ[atTop] fun r : ℝ => 1 + 3 * r⁻¹ := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
        field_simp [hr.ne']
      have ht : Tendsto (fun r : ℝ => (1 : ℝ) + 3 * r⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul 3)
      exact ht.congr' hrew.symm
    simpa using (h1.pow 4).const_mul (1 / 2 : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- Explicit `o(r²)` boundary-error function witnessing Theorem 1 for `checkerboard`. -/
def hChecker (r : ℝ) : ℝ := 6 * alpha * Real.pi * r + 9 * alpha * Real.pi

theorem checkerboard_h_nonneg : ∀ r : ℝ, 1 ≤ r → 0 ≤ hChecker r := by
  intro r hr; unfold hChecker alpha; positivity

theorem checkerboard_h_littleO :
    Filter.Tendsto (fun r : ℝ => hChecker r / r ^ 2) Filter.atTop (nhds 0) := by
  open Filter in
  have hrew : (fun r : ℝ => hChecker r / r ^ 2) =ᶠ[atTop]
      fun r : ℝ => (6 * alpha * Real.pi) * r⁻¹ + (9 * alpha * Real.pi) * (r ^ 2)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold hChecker; field_simp [hr.ne']
  have h1 : Tendsto (fun r : ℝ => (6 * alpha * Real.pi) * r⁻¹) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (6 * alpha * Real.pi)
  have h2 : Tendsto (fun r : ℝ => (9 * alpha * Real.pi) * (r ^ 2)⁻¹) atTop (nhds 0) := by
    have hinv2 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (nhds (0 : ℝ)) := by
      simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    simpa using hinv2.const_mul (9 * alpha * Real.pi)
  have h12 : Tendsto (fun r : ℝ => (6 * alpha * Real.pi) * r⁻¹ + (9 * alpha * Real.pi) * (r ^ 2)⁻¹)
      atTop (nhds 0) := by
    simpa using h1.add h2
  exact h12.congr' hrew.symm

/-- Non-vacuous witness for Theorem 1: `checkerboard` satisfies `LocalSparsePlanarProj`
for all `R : ℕ`, all `ε ≥ 0`, and the explicit `o(r²)` error `hChecker`. -/
theorem checkerboard_localSparsePlanarProj (R : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    LocalSparsePlanarProj checkerboard R ε hChecker := by
  open MeasureTheory in
  intro z
  -- Take `O = d4ProjIso` and `Y` the finite set of transverse projections of sites in `B(z, R)`.
  have hfin : {v : checkerboard.Site | dist (checkerboard.pos v) z < (R : ℝ)}.Finite := by
    refine (checkerboard.finite ((R : ℝ) + ‖z‖ + 1)).subset fun v hv => ?_
    change dist (checkerboard.pos v) z < (R : ℝ) at hv
    change ‖checkerboard.pos v‖ < (R : ℝ) + ‖z‖ + 1
    have ht := dist_triangle (checkerboard.pos v) z (0 : E4)
    simp only [dist_zero_right] at ht; linarith
  let Y : Finset E2 := hfin.toFinset.image fun v => projY (d4ProjIso (checkerboard.pos v))
  refine ⟨d4ProjIso, Y, ?_, ?_⟩
  · intro i hi
    refine ⟨projY (d4ProjIso (checkerboard.pos i)),
      Finset.mem_image.mpr ⟨i, hfin.mem_toFinset.mpr hi, rfl⟩, by simp [hε]⟩
  · -- Every point `p ∈ Y` lies in `shift2 triTransBasis (ℤ²)`.
    have hY_lat : ∀ p ∈ Y, ∃ n : Fin 2 → ℤ, p = shift2 triTransBasis n := by
      intro p hp
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
      rcases v.property with ⟨w, hw, ⟨k, hk⟩⟩
      rw [Fin.sum_univ_four] at hk
      let m : ℤ := w 0 + w 1 + w 2
      have hmn : m + w 3 = 2 * k := by omega
      refine ⟨![k, m - k], ?_⟩
      ext j; fin_cases j
      · simp [projY, shift2, triTransBasis, checkerboard, d4ProjIso_apply_coord, d4ProjMat,
          Fin.sum_univ_four, hw]
        have hm : (m : ℝ) = (w 0 : ℝ) + (w 1 : ℝ) + (w 2 : ℝ) := by push_cast [m]; rfl
        rw [hm]; ring
      · simp [projY, shift2, triTransBasis, checkerboard, d4ProjIso_apply_coord, d4ProjMat,
          Fin.sum_univ_four, hw]
        have hmnr : (m : ℝ) + (w 3 : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hmn
        linarith
    -- Fundamental parallelogram `P_tri` of `triTransBasis` has area `2/√3 = α⁻¹` and `‖u‖ ≤ 3`.
    let Tmat : Matrix (Fin 2) (Fin 2) ℝ := !![1 / Real.sqrt 3, 1 / Real.sqrt 3; 1, -1]
    let Tlin : E2 ≃L[ℝ] E2 :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun u => u 0 • triTransBasis 0 + u 1 • triTransBasis 1
          invFun := fun x => WithLp.toLp 2 ![(Real.sqrt 3 / 2) * x 0 + (1 / 2) * x 1,
            (Real.sqrt 3 / 2) * x 0 - (1 / 2) * x 1]
          map_add' := fun u v => by simp only [PiLp.add_apply, add_smul]; abel
          map_smul' := fun c u => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
          left_inv := fun u => by
            have h3 : Real.sqrt 3 ≠ 0 := by positivity
            ext i; fin_cases i <;> simp [triTransBasis] <;> field_simp <;> ring
          right_inv := fun x => by
            have h3 : Real.sqrt 3 ≠ 0 := by positivity
            ext i; fin_cases i <;> simp [triTransBasis] <;> field_simp <;> ring }
    have hdet_T : LinearMap.det ((Tlin : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) = -(2 / Real.sqrt 3) := by
      let eb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix eb, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix eb eb ((Tlin : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 0 0 = 1 / Real.sqrt 3 := by
        simp [LinearMap.toMatrix_apply, Tlin, triTransBasis, eb]
      have h01 : LinearMap.toMatrix eb eb ((Tlin : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 0 1 = 1 / Real.sqrt 3 := by
        simp [LinearMap.toMatrix_apply, Tlin, triTransBasis, eb]
      have h10 : LinearMap.toMatrix eb eb ((Tlin : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 1 0 = 1 := by
        simp [LinearMap.toMatrix_apply, Tlin, triTransBasis, eb]
      have h11 : LinearMap.toMatrix eb eb ((Tlin : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 1 1 = -1 := by
        simp [LinearMap.toMatrix_apply, Tlin, triTransBasis, eb]
      rw [h00, h01, h10, h11]; ring
    let Q0 : Set E2 := WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)
    let P_tri : Set E2 := Tlin '' Q0
    have hQ0_meas : MeasurableSet Q0 :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.measurableSet_image.mpr
        (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    have hP_meas : MeasurableSet P_tri :=
      Tlin.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hQ0_meas
    have hQ0_vol : volume Q0 = 1 := by
      have hpre : Q0 = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
          (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) :=
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).toEquiv.image_eq_preimage_symm _
      rw [hpre, (PiLp.volume_preserving_toLp (Fin 2)).symm.measure_preimage
        (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
        volume_pi, Measure.pi_pi]
      simp [Real.volume_Ico]
    have hP_vol : volume P_tri = ENNReal.ofReal (2 / Real.sqrt 3) := by
      rw [Measure.addHaar_image_continuousLinearEquiv, hdet_T, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.sqrt 3), hQ0_vol, mul_one]
    have hP_norm : ∀ u ∈ P_tri, ‖u‖ ≤ 3 := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx0 : 0 ≤ x 0 ∧ x 0 < 1 := by simpa using hx 0 (Set.mem_univ _)
      have hx1 : 0 ≤ x 1 ∧ x 1 < 1 := by simpa using hx 1 (Set.mem_univ _)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq : ‖Tlin (WithLp.toLp 2 x)‖ ^ 2 ≤ 9 := by
        change ‖x 0 • triTransBasis 0 + x 1 • triTransBasis 1‖ ^ 2 ≤ 9
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, triTransBasis, PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        have hinv3 : (x 0 * (1 / Real.sqrt 3) + x 1 * (1 / Real.sqrt 3)) ^ 2 =
            (x 0 + x 1) ^ 2 * (1 / 3 : ℝ) := by
          have : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, h3]
          calc (x 0 * (1 / Real.sqrt 3) + x 1 * (1 / Real.sqrt 3)) ^ 2
              = (x 0 + x 1) ^ 2 * (1 / Real.sqrt 3) ^ 2 := by ring
            _ = (x 0 + x 1) ^ 2 * (1 / 3 : ℝ) := by rw [this]
        nlinarith [hinv3]
      nlinarith [norm_nonneg (Tlin (WithLp.toLp 2 x))]
    intro y r hr1 _
    let F := Y.filter fun p => dist p y < (r : ℝ)
    let tile : E2 → Set E2 := fun p => (fun u => p + u) '' P_tri
    have hdisj : Set.PairwiseDisjoint (F : Set E2) tile := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨u₁, ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩, hx1⟩ ⟨u₂, ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩, hx2⟩
      have heq_p : p₁ + Tlin (WithLp.toLp 2 x₁) = p₂ + Tlin (WithLp.toLp 2 x₂) := hx1.trans hx2.symm
      obtain ⟨n₁, rfl⟩ := hY_lat p₁ (Finset.mem_filter.mp hp₁).1
      obtain ⟨n₂, rfl⟩ := hY_lat p₂ (Finset.mem_filter.mp hp₂).1
      have hT_eq : Tlin.symm (shift2 triTransBasis n₁ + Tlin (WithLp.toLp 2 x₁)) =
          Tlin.symm (shift2 triTransBasis n₂ + Tlin (WithLp.toLp 2 x₂)) :=
        congrArg Tlin.symm heq_p
      have hT_sh (n : Fin 2 → ℤ) : Tlin.symm (shift2 triTransBasis n) =
          WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)] := by
        apply Tlin.injective
        rw [Tlin.apply_symm_apply]; simp [Tlin, shift2]
      rw [map_add, map_add, Tlin.symm_apply_apply, Tlin.symm_apply_apply, hT_sh, hT_sh] at hT_eq
      have h0 : n₁ 0 = n₂ 0 := by
        have hc := congrArg (fun v : E2 => v 0) hT_eq
        simp only [PiLp.add_apply, Matrix.cons_val_zero] at hc
        have a1 : 0 ≤ x₁ 0 ∧ x₁ 0 < 1 := by simpa using hx₁ 0 (Set.mem_univ _)
        have a2 : 0 ≤ x₂ 0 ∧ x₂ 0 < 1 := by simpa using hx₂ 0 (Set.mem_univ _)
        have : |((n₁ 0 - n₂ 0 : ℤ) : ℝ)| < 1 := by push_cast; rw [abs_lt]; constructor <;> linarith
        have : |(n₁ 0 - n₂ 0 : ℤ)| < 1 := by exact_mod_cast this
        rcases abs_lt.mp this with ⟨hA, hB⟩; omega
      have h1 : n₁ 1 = n₂ 1 := by
        have hc := congrArg (fun v : E2 => v 1) hT_eq
        simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hc
        have a1 : 0 ≤ x₁ 1 ∧ x₁ 1 < 1 := by simpa using hx₁ 1 (Set.mem_univ _)
        have a2 : 0 ≤ x₂ 1 ∧ x₂ 1 < 1 := by simpa using hx₂ 1 (Set.mem_univ _)
        have : |((n₁ 1 - n₂ 1 : ℤ) : ℝ)| < 1 := by push_cast; rw [abs_lt]; constructor <;> linarith
        have : |(n₁ 1 - n₂ 1 : ℤ)| < 1 := by exact_mod_cast this
        rcases abs_lt.mp this with ⟨hA, hB⟩; omega
      apply hne; congr 1; funext i; fin_cases i <;> assumption
    have hsub : (⋃ p ∈ F, tile p) ⊆ Metric.ball y ((r : ℝ) + 3) := by
      rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, u, hu, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hpy : ‖p - y‖ < (r : ℝ) := by simpa [dist_eq_norm] using (Finset.mem_filter.mp hp).2
      have hnu : ‖u‖ ≤ 3 := hP_norm u hu
      calc ‖(p + u) - y‖ = ‖(p - y) + u‖ := by congr 1; abel
        _ ≤ ‖p - y‖ + ‖u‖ := norm_add_le _ _
        _ < (r : ℝ) + 3 := by linarith
    have hvol_le : (∑ p ∈ F, volume (tile p)) ≤ volume (Metric.ball y ((r : ℝ) + 3)) := by
      rw [← measure_biUnion_finset hdisj (fun p _ =>
        (measurableEmbedding_addLeft p).measurableSet_image.mpr hP_meas)]
      exact measure_mono hsub
    have htile_v (p : E2) : volume (tile p) = ENNReal.ofReal (2 / Real.sqrt 3) := by
      have hpre : tile p = (fun x => -p + x) ⁻¹' P_tri := by
        ext x; simp only [tile, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; simpa using hu
        · intro hx; exact ⟨-p + x, hx, by abel⟩
      rw [hpre, (measurePreserving_add_left volume (-p)).measure_preimage hP_meas.nullMeasurableSet,
        hP_vol]
    have hball_v : volume (Metric.ball y ((r : ℝ) + 3)) =
        ENNReal.ofReal (Real.pi * ((r : ℝ) + 3) ^ 2) := by
      rw [EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin]
      have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
        have : (((2 : ℕ) : ℝ) / 2 + 1) = (1 : ℝ) + 1 := by norm_num
        rw [this, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, one_mul]
      rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le,
        ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (r : ℝ) + 3),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [htile_v] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, hball_v,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
    have hreal : (F.card : ℝ) * (2 / Real.sqrt 3) ≤ Real.pi * ((r : ℝ) + 3) ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
    have hα_pos : 0 < alpha := by unfold alpha; positivity
    have hmul := mul_le_mul_of_nonneg_left hreal hα_pos.le
    have hlhs : alpha * ((F.card : ℝ) * (2 / Real.sqrt 3)) = (F.card : ℝ) := by
      unfold alpha; field_simp
    rw [hlhs] at hmul
    have hrhs : alpha * (Real.pi * ((r : ℝ) + 3) ^ 2) = alpha * Real.pi * (r : ℝ) ^ 2 + hChecker (r : ℝ) := by
      unfold hChecker; ring
    rw [hrhs] at hmul
    have hε_term : 0 ≤ ε * Real.pi * (r : ℝ) ^ 2 := by positivity
    linarith

end PlanarProj
