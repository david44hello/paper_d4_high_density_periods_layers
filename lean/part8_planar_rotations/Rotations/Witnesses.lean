-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs

/-!
# Concrete non-vacuous witnesses and definition-agreement checks
Version 1.00. Verifies on concrete configurations (`D₄` checkerboard and marked `ℤ²`)
that our core definitions (`PlanarLayerDecomp`, `RotatedCopies`, `HasShortReciprocal`,
`HasRectangularLongSide`, `TranslationBounded`, `IsMarkedSquare`, `energyD4`, `diskOverlap`,
`movingFrac`) are non-vacuous and agree with standard Euclidean formulas.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.Witnesses

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-- Agreement theorem: `area2 b` equals `√(det(Gram(b)))`, the standard Euclidean
fundamental parallelogram area in `ℝ²`. -/
theorem area2_eq_sqrt_gram_det (b : Frame2) :
    area2 b = Real.sqrt (Matrix.det (Matrix.of fun i j : Fin 2 => ⟪b i, b j⟫_ℝ)) := by
  have hdet :
      Matrix.det (Matrix.of fun i j : Fin 2 => ⟪b i, b j⟫_ℝ) = (det2 b) ^ 2 := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two, det2]
    ring
  rw [hdet, Real.sqrt_sq_eq_abs, area2]

lemma rot2_apply (θ : ℝ) (x : E2) : rot2 θ x = rot2Map θ x := rfl

/-- Agreement theorem: `rot2 θ` preserves orientation (`det = 1`). -/
theorem rot2_det_eq_one (θ : ℝ) :
    det2 (fun i => rot2 θ (WithLp.toLp 2 (fun j => if i = j then (1 : ℝ) else 0))) = 1 := by
  simp only [det2, rot2_apply, rot2Map, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Fin.isValue, ite_true, zero_ne_one, ite_false, one_ne_zero]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- Explicit basis for the even-sum 2D checkerboard lattice `D₂ = {(a, b) ∈ ℤ² : Even (a + b)}`
of area `2`, isometric to `√2 ℤ²`. -/
def basisD2 : Frame2 :=
  ![WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]

theorem basisD2_area : area2 basisD2 = 2 := by
  simp [area2, det2, basisD2]
  norm_num

theorem basisD2_orthogonal : ⟪basisD2 0, basisD2 1⟫_ℝ = 0 := by
  simp [basisD2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

theorem basisD2_indep : LinearIndependent ℝ basisD2 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : E2 => v 0) hg
  have h1 := congrArg (fun v : E2 => v 1) hg
  simp [Fin.sum_univ_two, basisD2] at h0 h1
  intro i
  fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith

/-- Non-vacuous short reciprocal vector witness: `(1/2, 1/2) ∈ DualLattice2 basisD2`
has norm `1/√2`. -/
theorem basisD2_short_dual :
    ∃ a ∈ DualLattice2 basisD2, a ≠ 0 ∧ ‖a‖ = 1 / Real.sqrt 2 := by
  refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2], ?_, ?_, ?_⟩
  · intro n
    refine ⟨n 0, ?_⟩
    simp [shift2, basisD2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  · intro h
    have h0 := congrArg (fun v : E2 => v 0) h
    norm_num at h0
  · have hsq : ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]‖ ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    have h1 : 0 ≤ ‖WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2]‖ := norm_nonneg _
    have h2 : 0 ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith [hsq, h1, h2]

private lemma d4_coords_spec (v : D4) :
    (∀ i : Fin 4, v.1 i = ((Int.floor (v.1 i) : ℤ) : ℝ)) ∧
    Even (∑ i : Fin 4, Int.floor (v.1 i)) := by
  obtain ⟨z, hz, hev⟩ := v.2
  have hfl : ∀ i : Fin 4, Int.floor (v.1 i) = z i := fun i => by
    rw [hz i, Int.floor_intCast]
  refine ⟨fun i => by rw [hfl i, hz i], ?_⟩
  simpa [hfl] using hev

/-- Concrete non-vacuous `PlanarLayerDecomp` of `checkerboard` (`D₄`) into parallel
horizontal layers of type `D₂` (isometric to `√2 ℤ²`, area `2`) indexed by transverse
positions in `ℤ²` (area `1`, injective). -/
def checkerboardLayerDecomp : PlanarLayerDecomp checkerboard where
  orient := LinearIsometryEquiv.refl ℝ E4
  Layer := ℤ × ℤ
  transverse p := intVec2 p.1 p.2
  offset p := if Even (p.1 + p.2) then 0 else WithLp.toLp 2 ![(1 : ℝ), 0]
  basis _ := basisD2
  indep _ := basisD2_indep
  label :=
    { toFun := fun ⟨p, n⟩ =>
        ⟨embed4 ((if Even (p.1 + p.2) then 0 else WithLp.toLp 2 ![(1 : ℝ), 0]) +
            shift2 basisD2 n) (intVec2 p.1 p.2), by
          refine ⟨![(if Even (p.1 + p.2) then (0 : ℤ) else 1) + n 0 + n 1,
                    n 0 - n 1, p.1, p.2], ?_, ?_⟩
          · intro i
            fin_cases i <;> by_cases hp : Even (p.1 + p.2) <;>
              simp [hp, embed4, shift2, basisD2, intVec2] <;> ring
          · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            by_cases hp : Even (p.1 + p.2)
            · simp only [hp, ↓reduceIte]
              rcases hp with ⟨k, hk⟩
              exact ⟨n 0 + k, by omega⟩
            · simp only [hp, ↓reduceIte]
              rcases Int.not_even_iff_odd.mp hp with ⟨k, hk⟩
              exact ⟨n 0 + k + 1, by omega⟩⟩
      invFun := fun v =>
        let z0 : ℤ := Int.floor (v.1 0)
        let z1 : ℤ := Int.floor (v.1 1)
        let z2 : ℤ := Int.floor (v.1 2)
        let z3 : ℤ := Int.floor (v.1 3)
        let o : ℤ := if Even (z2 + z3) then 0 else 1
        ((z2, z3), ![(z0 - o + z1) / 2, (z0 - o - z1) / 2])
      left_inv := by
        rintro ⟨⟨p1, p2⟩, n⟩
        have hfl0 : Int.floor ((embed4 ((if Even (p1 + p2) then 0 else
            WithLp.toLp 2 ![(1 : ℝ), 0]) + shift2 basisD2 n) (intVec2 p1 p2)) 0) =
            (if Even (p1 + p2) then (0 : ℤ) else 1) + n 0 + n 1 := by
          by_cases hp : Even (p1 + p2) <;> simp [hp, embed4, shift2, basisD2]
          · have hcast : (1 : ℝ) + ((n 0 : ℝ) + (n 1 : ℝ)) = ((1 + n 0 + n 1 : ℤ) : ℝ) := by
              push_cast; ring
            rw [hcast, Int.floor_intCast]
        have hfl1 : Int.floor ((embed4 ((if Even (p1 + p2) then 0 else
            WithLp.toLp 2 ![(1 : ℝ), 0]) + shift2 basisD2 n) (intVec2 p1 p2)) 1) =
            n 0 - n 1 := by
          by_cases hp : Even (p1 + p2) <;> simp [hp, embed4, shift2, basisD2] <;>
            · rw [← Int.cast_neg, Int.floor_intCast]; omega
        have hfl2 : Int.floor ((embed4 ((if Even (p1 + p2) then 0 else
            WithLp.toLp 2 ![(1 : ℝ), 0]) + shift2 basisD2 n) (intVec2 p1 p2)) 2) = p1 := by
          simp [embed4, intVec2]
        have hfl3 : Int.floor ((embed4 ((if Even (p1 + p2) then 0 else
            WithLp.toLp 2 ![(1 : ℝ), 0]) + shift2 basisD2 n) (intVec2 p1 p2)) 3) = p2 := by
          simp [embed4, intVec2]
        dsimp only
        rw [hfl0, hfl1, hfl2, hfl3]
        apply Prod.ext
        · rfl
        · ext i; fin_cases i
          · change (((if Even (p1 + p2) then (0 : ℤ) else 1) + n 0 + n 1 -
              (if Even (p1 + p2) then (0 : ℤ) else 1) + (n 0 - n 1)) / 2) = n 0
            omega
          · change (((if Even (p1 + p2) then (0 : ℤ) else 1) + n 0 + n 1 -
              (if Even (p1 + p2) then (0 : ℤ) else 1) - (n 0 - n 1)) / 2) = n 1
            omega
      right_inv := by
        intro v
        apply Subtype.ext
        have ⟨hcoord, hev⟩ := d4_coords_spec v
        set z0 : ℤ := Int.floor (v.1 0)
        set z1 : ℤ := Int.floor (v.1 1)
        set z2 : ℤ := Int.floor (v.1 2)
        set z3 : ℤ := Int.floor (v.1 3)
        have hsum : Even (z0 + z1 + z2 + z3) := by
          simpa [Fin.sum_univ_four, add_assoc] using hev
        ext i
        fin_cases i
        · change (embed4 ((if Even (z2 + z3) then 0 else WithLp.toLp 2 ![(1 : ℝ), 0]) +
            shift2 basisD2 ![(z0 - (if Even (z2 + z3) then 0 else 1) + z1) / 2,
              (z0 - (if Even (z2 + z3) then 0 else 1) - z1) / 2]) (intVec2 z2 z3)) 0 = v.1 0
          rw [hcoord 0]
          by_cases hp : Even (z2 + z3)
          · simp only [hp, ↓reduceIte, embed4, shift2, basisD2, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
              zero_add, mul_one]
            rcases hp with ⟨k, hk⟩; rcases hsum with ⟨m, hm⟩
            have h1 : (z0 - 0 + z1) / 2 + (z0 - 0 - z1) / 2 = z0 := by omega
            exact_mod_cast h1
          · simp only [hp, ↓reduceIte, embed4, shift2, basisD2, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
            rcases Int.not_even_iff_odd.mp hp with ⟨k, hk⟩; rcases hsum with ⟨m, hm⟩
            have h1 : 1 + ((z0 - 1 + z1) / 2 + (z0 - 1 - z1) / 2) = z0 := by omega
            exact_mod_cast h1
        · change (embed4 ((if Even (z2 + z3) then 0 else WithLp.toLp 2 ![(1 : ℝ), 0]) +
            shift2 basisD2 ![(z0 - (if Even (z2 + z3) then 0 else 1) + z1) / 2,
              (z0 - (if Even (z2 + z3) then 0 else 1) - z1) / 2]) (intVec2 z2 z3)) 1 = v.1 1
          rw [hcoord 1]
          by_cases hp : Even (z2 + z3)
          · simp only [hp, ↓reduceIte, embed4, shift2, basisD2, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
              zero_add, mul_one, mul_neg]
            rcases hp with ⟨k, hk⟩; rcases hsum with ⟨m, hm⟩
            have h1 : (z0 - 0 + z1) / 2 + -((z0 - 0 - z1) / 2) = z1 := by omega
            exact_mod_cast h1
          · simp only [hp, ↓reduceIte, embed4, shift2, basisD2, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
              zero_add, mul_one, mul_neg]
            rcases Int.not_even_iff_odd.mp hp with ⟨k, hk⟩; rcases hsum with ⟨m, hm⟩
            have h1 : (z0 - 1 + z1) / 2 + -((z0 - 1 - z1) / 2) = z1 := by omega
            exact_mod_cast h1
        · change (embed4 _ (intVec2 z2 z3)) 2 = v.1 2
          rw [hcoord 2]; simp [embed4, intVec2]; rfl
        · change (embed4 _ (intVec2 z2 z3)) 3 = v.1 3
          rw [hcoord 3]; simp [embed4, intVec2]; rfl }
  sites l n := by rfl

/-- Non-vacuous witness: `checkerboard` (`D₄`) satisfies `RotatedCopies checkerboard 2`,
`HasShortReciprocal checkerboardLayerDecomp (1 / √2)`, `HasRectangularLongSide ... √2`,
and `checkerboard.Rigid`. -/
theorem checkerboard_witnesses :
    RotatedCopies checkerboard 2 ∧
    HasShortReciprocal checkerboardLayerDecomp (1 / Real.sqrt 2) ∧
    HasRectangularLongSide checkerboardLayerDecomp (Real.sqrt 2) ∧
    checkerboard.Rigid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨checkerboardLayerDecomp, basisD2, basisD2_indep, by rw [basisD2_area], ?_⟩
    intro l
    refine ⟨0, ?_⟩
    have hrot : rot2 0 = LinearIsometryEquiv.refl ℝ E2 := by
      ext x i; fin_cases i <;> simp [rot2_apply, rot2Map]
    simp [checkerboardLayerDecomp, hrot]
  · obtain ⟨a, ha, ha0, hanorm⟩ := basisD2_short_dual
    exact ⟨(0, 0), a, ha, ha0, hanorm.le⟩
  · refine ⟨(0, 0), basisD2, basisD2_indep, rfl, basisD2_orthogonal, ?_⟩
    have hnorm : ‖basisD2 0‖ = Real.sqrt 2 := by
      have hsq : ‖basisD2 0‖ ^ 2 = 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, basisD2]; norm_num
      have h0 : 0 ≤ ‖basisD2 0‖ := norm_nonneg _
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq, h0, Real.sqrt_nonneg 2]
    exact le_trans hnorm.ge (le_max_left _ _)
  · exact ⟨IsometryEquiv.refl E4, Equiv.refl D4, fun _ => rfl⟩

/-- `checkerboard` (`D₄`) is translation-bounded (at most `3⁴ = 81` sites per open unit ball). -/
theorem checkerboard_translationBounded : checkerboard.TranslationBounded := by
  refine ⟨81, fun t => ?_⟩
  let c : Fin 4 → ℤ := fun i => Int.floor (-t i)
  have hsub :
      ((checkerboard.translate t).window 1).card ≤
      (Fintype.piFinset fun i : Fin 4 => Finset.Icc (c i) (c i + 2)).card := by
    refine Finset.card_le_card_of_injOn
      (fun v : D4 => fun i : Fin 4 => Int.floor (v.1 i)) ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Config.window, Set.Finite.mem_toFinset] at hv
      change ‖v.1 + t‖ < 1 at hv
      have ⟨hcoord, _⟩ := d4_coords_spec v
      refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_)
      have hle : |((Int.floor (v.1 i) : ℤ) : ℝ) + t i| < 1 := by
        rw [← hcoord i, ← Real.norm_eq_abs]
        exact lt_of_le_of_lt (PiLp.norm_apply_le (v.1 + t) i) hv
      have hfl1 : (c i : ℝ) ≤ -t i := Int.floor_le (-t i)
      have hfl2 : -t i < (c i : ℝ) + 1 := Int.lt_floor_add_one (-t i)
      constructor
      · have hgt : (c i : ℝ) - 1 < (Int.floor (v.1 i) : ℝ) := by linarith [(abs_lt.mp hle).1]
        have : c i - 1 < Int.floor (v.1 i) := by exact_mod_cast hgt
        dsimp only; omega
      · have hlt : (Int.floor (v.1 i) : ℝ) < (c i : ℝ) + 2 := by linarith [(abs_lt.mp hle).2]
        have : Int.floor (v.1 i) < c i + 2 := by exact_mod_cast hlt
        dsimp only; omega
    · intro v₁ _ v₂ _ heq
      apply Subtype.ext
      ext i
      rw [(d4_coords_spec v₁).1 i, (d4_coords_spec v₂).1 i]
      exact congrArg (fun f : Fin 4 → ℤ => (f i : ℝ)) heq
  have hcard3 : (Fintype.piFinset fun i : Fin 4 => Finset.Icc (c i) (c i + 2)).card = 81 := by
    rw [Fintype.card_piFinset]
    have h1 : ∀ i : Fin 4, (Finset.Icc (c i) (c i + 2)).card = 3 := fun i => by
      rw [Int.card_Icc]; omega
    simp [h1]
  omega

/-- Concrete marked unit square lattice `ℤ²` with parity marks `(-1)^(i+j)`. -/
def markedZ2 : Config2 where
  Site := ℤ × ℤ
  pos p := intVec2 p.1 p.2
  finite r := by
    obtain ⟨N, hN⟩ := exists_nat_gt r
    let B : Finset (ℤ × ℤ) :=
      Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine B.finite_toSet.subset ?_
    intro p hp
    change ‖intVec2 p.1 p.2‖ < r at hp
    have h1 : |(p.1 : ℝ)| ≤ (N : ℝ) := by
      have := (PiLp.norm_apply_le (intVec2 p.1 p.2) 0).trans (lt_trans hp hN).le
      simpa [intVec2, Real.norm_eq_abs] using this
    have h2 : |(p.2 : ℝ)| ≤ (N : ℝ) := by
      have := (PiLp.norm_apply_le (intVec2 p.1 p.2) 1).trans (lt_trans hp hN).le
      simpa [intVec2, Real.norm_eq_abs] using this
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩)
    · constructor <;> [exact Int.cast_le.mp (by simpa using (abs_le.mp h1).1);
                       exact Int.cast_le.mp (by simpa using (abs_le.mp h1).2)]
    · constructor <;> [exact Int.cast_le.mp (by simpa using (abs_le.mp h2).1);
                       exact Int.cast_le.mp (by simpa using (abs_le.mp h2).2)]

/-- Alternating parity marks `(-1)^(i+j)` on `markedZ2`. -/
def markedZ2_w (p : markedZ2.Site) : ℂ := (-1 : ℂ) ^ (p.1 + p.2)

/-- Non-vacuous witness: `(markedZ2, markedZ2_w)` satisfies `IsMarkedSquare`. -/
theorem markedZ2_isMarkedSquare : Config2.IsMarkedSquare markedZ2 markedZ2_w :=
  ⟨IsometryEquiv.refl E2, 1, Equiv.refl (ℤ × ℤ), by simp, fun _ => rfl, fun p => by
    simp [markedZ2_w]; rfl⟩

/-- Boundary values of `diskOverlap` and `movingFrac`. -/
theorem diskOverlap_zero (s : ℝ) (hs : 0 < s) : diskOverlap s s 0 = Real.pi * s ^ 2 := by
  have h1 : ¬ (s ≤ 0 ∨ s ≤ 0 ∨ s + s ≤ 0) := by push Not; exact ⟨hs, hs, by linarith⟩
  unfold diskOverlap
  rw [ite_eq_right h1, ite_eq_left (by simp)]
  simp

theorem diskOverlap_disjoint (s t d : ℝ) (hd : s + t ≤ d) : diskOverlap s t d = 0 := by
  unfold diskOverlap
  rw [ite_eq_left (Or.inr (Or.inr hd))]

theorem movingFrac_small_eq_one (s r : ℝ) (hs : 0 < s) (hr : 0 ≤ r) (h : r + s < 1 / 2) :
    movingFrac s r = 1 := by
  have h1 : ¬ (s ≤ 0 ∨ r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s) := by
    push Not; exact ⟨hs, hr, by linarith, by linarith⟩
  unfold movingFrac
  rw [ite_eq_right h1, ite_eq_left (Or.inl h)]

theorem movingFrac_ge_eq_zero (s r : ℝ) (h : 1 / 2 + s ≤ r) : movingFrac s r = 0 := by
  unfold movingFrac
  rw [ite_eq_left (Or.inr (Or.inr (Or.inl h)))]

/-- Summability and positivity of the `D₄` Gaussian energy series `energyD4 a` for `a > 0`. -/
theorem energyD4_summable (a : ℝ) (ha : 0 < a) :
    Summable (fun v : D4Nonzero => Real.exp (-a * ‖(v : E4)‖ ^ 2)) := by
  have h1d : Summable (fun k : ℤ => Real.exp (-a * (k : ℝ) ^ 2)) := by
    have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ))) := by
      have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom := summable_geometric_of_lt_one (Real.exp_nonneg (-a)) hlt
      refine hgeom.congr fun n => ?_
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have hnat_sq : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun n => ?_) hnat
      apply Real.exp_le_exp.mpr
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        cases n with
        | zero => simp
        | succ m =>
          have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
      nlinarith
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat_sq, by simpa using hnat_sq⟩
  have h4d : Summable (fun z : Fin 4 → ℤ => ∏ i : Fin 4, Real.exp (-a * (z i : ℝ) ^ 2)) := by
    have hpair : Summable (fun p : ℤ × ℤ => Real.exp (-a * (p.1 : ℝ) ^ 2) * Real.exp (-a * (p.2 : ℝ) ^ 2)) :=
      h1d.mul_of_nonneg h1d (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
    have hquad := hpair.mul_of_nonneg hpair (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    let e : (Fin 4 → ℤ) ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
      { toFun := fun z => ((z 0, z 1), (z 2, z 3))
        invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
        left_inv := fun z => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    refine (e.summable_iff.mpr hquad).congr fun z => ?_
    simp [e, Fin.prod_univ_four, mul_assoc]
  let f : D4Nonzero → (Fin 4 → ℤ) := fun v i => Int.floor (v.1 i)
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ h
    apply Subtype.ext; ext i
    rw [(d4_coords_spec ⟨v₁.1, v₁.2.1⟩).1 i, (d4_coords_spec ⟨v₂.1, v₂.2.1⟩).1 i]
    exact congrArg (fun g : Fin 4 → ℤ => (g i : ℝ)) h
  refine (h4d.comp_injective hf_inj).congr fun v => ?_
  dsimp only [Function.comp_apply, f]
  have hcoord := (d4_coords_spec ⟨v.1, v.2.1⟩).1
  rw [← Real.exp_sum]
  congr 1
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hcoord i]

theorem energyD4_pos (a : ℝ) (ha : 0 < a) : 0 < energyD4 a := by
  let v0 : D4Nonzero :=
    ⟨WithLp.toLp 2 ![(1 : ℝ), 1, 0, 0],
      ⟨![1, 1, 0, 0], fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_four]⟩,
      fun h => by have := congrArg (fun x : E4 => x 0) h; norm_num at this⟩
  have hle : Real.exp (-a * ‖(v0 : E4)‖ ^ 2) ≤ energyD4 a :=
    (energyD4_summable a ha).le_tsum v0 (fun _ _ => Real.exp_nonneg _)
  exact lt_of_lt_of_le (Real.exp_pos _) hle

end RotationsPlanar.Witnesses
