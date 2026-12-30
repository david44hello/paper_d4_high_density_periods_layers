-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Part III: Reduced reciprocal triangle classification and acyclic path sign propagation
Version 1.00. Proves existence of a Lagrange-reduced basis `(v, w)` for any planar Bravais
lattice, the short-vector list `{±v, ±w, ±(w - v)}` for `|v|² > 1/2`, type uniqueness when
`x < y < z` or square/triangular, degree `≤ 2` of the shared-direction line graph for
`x = y < z` and `x < y = z`, and consistent sign propagation on acyclic components.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartIIIGeometry

open Real RotationsPlanar
open scoped InnerProductSpace

/-- A Lagrange-reduced basis `(v, w)` of a planar lattice `Lattice2 b` with
`0 < ‖v‖² ≤ ‖w‖² ≤ ‖v - w‖²` and `0 ≤ ⟪v, w⟫ ≤ ‖v‖² / 2`. -/
structure ReducedBasis2 (L : Set E2) where
  v : E2
  w : E2
  indep : LinearIndependent ℝ ![v, w]
  gen : Lattice2 ![v, w] = L
  v_pos : 0 < ‖v‖
  le_vw : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2
  inner_nonneg : 0 ≤ ⟪v, w⟫_ℝ
  inner_le_half : ⟪v, w⟫_ℝ ≤ ‖v‖ ^ 2 / 2

private lemma det2_ne_zero_of_indep {b : Frame2} (hb : LinearIndependent ℝ b) : det2 b ≠ 0 := by
  have hb0_ne : b 0 ≠ 0 := hb.ne_zero 0
  intro hdet
  rw [Fintype.linearIndependent_iff] at hb
  by_cases h00 : b 0 0 ≠ 0 ∨ b 1 0 ≠ 0
  · let g : Fin 2 → ℝ := ![b 1 0, -b 0 0]
    have hsum : ∑ i : Fin 2, g i • b i = 0 := by
      ext j; fin_cases j
      · simp [g, Fin.sum_univ_two]; ring
      · simp only [g, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        change b 1 0 * b 0 1 + -(b 0 0) * b 1 1 = 0
        dsimp [det2] at hdet; linarith
    have h0 := hb g hsum 0
    have h1 := hb g hsum 1
    simp [g] at h0 h1
    rcases h00 with h | h <;> exact h (by assumption)
  · push Not at h00
    let g : Fin 2 → ℝ := ![b 1 1, -b 0 1]
    have hsum : ∑ i : Fin 2, g i • b i = 0 := by
      ext j; fin_cases j
      · simp [g, Fin.sum_univ_two, h00.1, h00.2]
      · simp only [g, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
        change b 1 1 * b 0 1 + -(b 0 1) * b 1 1 = 0; ring
    have h0 := hb g hsum 0
    have h1 := hb g hsum 1
    simp [g] at h0 h1
    have hb0 : b 0 = 0 := by ext j; fin_cases j <;> [exact h00.1; exact h1]
    exact hb0_ne hb0

private lemma indep_of_det2_ne_zero {b : Frame2} (hdet : det2 b ≠ 0) : LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun v : E2 => v 0) hg
  have h1 := congrArg (fun v : E2 => v 1) hg
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at h0 h1
  have hg0 : g 0 * det2 b = 0 := by
    dsimp [det2]; linear_combination b 1 1 * h0 - b 1 0 * h1
  have hg1 : g 1 * det2 b = 0 := by
    dsimp [det2]; linear_combination -b 0 1 * h0 + b 0 0 * h1
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

private lemma det2_sq_eq (v w : E2) :
    (det2 ![v, w]) ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 := by
  simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma det2_unimodular (b : Frame2) (p q r s : ℤ) :
    det2 ![(p : ℝ) • b 0 + (q : ℝ) • b 1, (r : ℝ) • b 0 + (s : ℝ) • b 1] =
      ((p * s - q * r : ℤ) : ℝ) * det2 b := by
  simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Int.cast_sub, Int.cast_mul]
  ring

private lemma lattice2_unimodular (b : Frame2) (p q r s : ℤ)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) :
    Lattice2 ![(p : ℝ) • b 0 + (q : ℝ) • b 1, (r : ℝ) • b 0 + (s : ℝ) • b 1] = Lattice2 b := by
  ext x; constructor
  · rintro ⟨n, rfl⟩
    refine ⟨![n 0 * p + n 1 * r, n 0 * q + n 1 * s], ?_⟩
    simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_mul]
    ext j; simp; ring
  · rintro ⟨n, rfl⟩
    let ε : ℤ := p * s - q * r
    have hε2 : ε * ε = 1 := by rcases hdet with h | h <;> simp [ε, h]
    refine ⟨![ε * (s * n 0 - r * n 1), ε * (-q * n 0 + p * n 1)], ?_⟩
    simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_mul,
      Int.cast_sub, Int.cast_neg]
    have hε_r : ((ε : ℤ) : ℝ) * ((p : ℝ) * s - q * r) = 1 := by
      have : ((ε * ε : ℤ) : ℝ) = 1 := by exact_mod_cast hε2
      simpa [ε, Int.cast_mul, Int.cast_sub] using this
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((n 0 : ℝ) * b 0 j + (n 1 : ℝ) * b 1 j) * hε_r

private lemma lattice2_finite_closedBall (b : Frame2) (hb : LinearIndependent ℝ b) (R : ℝ) :
    {x ∈ Lattice2 b | ‖x‖ ≤ R}.Finite := by
  have hd : det2 b ≠ 0 := det2_ne_zero_of_indep hb
  have hd_pos : 0 < |det2 b| := abs_pos.mpr hd
  let C : ℝ := 2 * (|R| + 1) * (‖b 0‖ + ‖b 1‖ + 1) / |det2 b|
  obtain ⟨N, hN⟩ := exists_nat_gt C
  let B : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine (B.finite_toSet.image (shift2 b)).subset ?_
  rintro x ⟨⟨n, rfl⟩, hnorm⟩
  refine ⟨n, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_), rfl⟩
  have hx0 : |shift2 b n 0| ≤ ‖shift2 b n‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
  have hx1 : |shift2 b n 1| ≤ ‖shift2 b n‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 1
  have hb00 : |b 0 0| ≤ ‖b 0‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
  have hb01 : |b 0 1| ≤ ‖b 0‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 1
  have hb10 : |b 1 0| ≤ ‖b 1‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0
  have hb11 : |b 1 1| ≤ ‖b 1‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 1
  have hR_le : ‖shift2 b n‖ ≤ |R| := hnorm.trans (le_abs_self R)
  have hni : |(n i : ℝ)| ≤ (N : ℝ) := by
    have hmul : |(n i : ℝ)| * |det2 b| ≤ 2 * (|R| + 1) * (‖b 0‖ + ‖b 1‖ + 1) := by
      fin_cases i
      · change |(n 0 : ℝ)| * |det2 b| ≤ _
        have heq : (n 0 : ℝ) * det2 b = shift2 b n 0 * b 1 1 - shift2 b n 1 * b 1 0 := by
          simp [shift2, det2]; ring
        rw [← abs_mul, heq]
        have htri := abs_sub (shift2 b n 0 * b 1 1) (shift2 b n 1 * b 1 0)
        rw [abs_mul, abs_mul] at htri
        have h1 : |shift2 b n 0| * |b 1 1| ≤ |R| * ‖b 1‖ :=
          mul_le_mul (hx0.trans hR_le) hb11 (abs_nonneg _) (abs_nonneg _)
        have h2 : |shift2 b n 1| * |b 1 0| ≤ |R| * ‖b 1‖ :=
          mul_le_mul (hx1.trans hR_le) hb10 (abs_nonneg _) (abs_nonneg _)
        nlinarith [htri, h1, h2, abs_nonneg R, norm_nonneg (b 0), norm_nonneg (b 1)]
      · change |(n 1 : ℝ)| * |det2 b| ≤ _
        have heq : (n 1 : ℝ) * det2 b = b 0 0 * shift2 b n 1 - b 0 1 * shift2 b n 0 := by
          simp [shift2, det2]; ring
        rw [← abs_mul, heq]
        have htri := abs_sub (b 0 0 * shift2 b n 1) (b 0 1 * shift2 b n 0)
        rw [abs_mul, abs_mul] at htri
        have h1 : |b 0 0| * |shift2 b n 1| ≤ ‖b 0‖ * |R| :=
          mul_le_mul hb00 (hx1.trans hR_le) (abs_nonneg _) (norm_nonneg _)
        have h2 : |b 0 1| * |shift2 b n 0| ≤ ‖b 0‖ * |R| :=
          mul_le_mul hb01 (hx0.trans hR_le) (abs_nonneg _) (norm_nonneg _)
        nlinarith [htri, h1, h2, abs_nonneg R, norm_nonneg (b 0), norm_nonneg (b 1)]
    have hleC : |(n i : ℝ)| ≤ C := by
      dsimp [C]; rw [le_div_iff₀ hd_pos]; exact hmul
    exact hleC.trans hN.le
  constructor
  · exact Int.cast_le.mp (by simpa using (abs_le.mp hni).1)
  · exact Int.cast_le.mp (by simpa using (abs_le.mp hni).2)

/-- Every rank-two planar Bravais lattice admits a Lagrange-reduced basis `(v, w)`
satisfying `‖v‖² ≤ ‖w‖² ≤ ‖w - v‖² ≤ ‖v‖² + ‖w‖²` and `area2 ![v, w] = area2 b`. -/
theorem exists_reduced_basis (b : Frame2) (hb : LinearIndependent ℝ b) :
    ∃ R : ReducedBasis2 (Lattice2 b), area2 ![R.v, R.w] = area2 b := by
  let S : Set E2 := {x ∈ Lattice2 b | x ≠ 0 ∧ ‖x‖ ≤ ‖b 0‖}
  have hS_fin : S.Finite :=
    (lattice2_finite_closedBall b hb ‖b 0‖).subset fun x hx => ⟨hx.1, hx.2.2⟩
  have hb0_mem : b 0 ∈ S :=
    ⟨⟨![1, 0], by simp [shift2]⟩, hb.ne_zero 0, le_rfl⟩
  obtain ⟨v, hv_mem, hv_min⟩ := Set.exists_min_image S (fun x => ‖x‖) hS_fin ⟨b 0, hb0_mem⟩
  have hv_le_all : ∀ x ∈ Lattice2 b, x ≠ 0 → ‖v‖ ≤ ‖x‖ := by
    intro x hx hx0
    rcases le_total ‖x‖ ‖b 0‖ with h | h
    · exact hv_min x ⟨hx, hx0, h⟩
    · exact hv_mem.2.2.trans h
  obtain ⟨m, rfl⟩ := hv_mem.1
  set v := shift2 b m
  have hv_ne : v ≠ 0 := hv_mem.2.1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  -- Show `Int.gcd (m 0) (m 1) = 1`
  have hgcd : Int.gcd (m 0) (m 1) = 1 := by
    set g : ℕ := Int.gcd (m 0) (m 1)
    have hg_ne : g ≠ 0 := by
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      apply hv_ne; simp [v, shift2, h0.1, h0.2]
    by_contra hg1
    have hg_gt1 : 1 < g := by omega
    have hd0 : (g : ℤ) ∣ m 0 := Int.gcd_dvd_left (m 0) (m 1)
    have hd1 : (g : ℤ) ∣ m 1 := Int.gcd_dvd_right (m 0) (m 1)
    rcases hd0 with ⟨q0, hq0⟩
    rcases hd1 with ⟨q1, hq1⟩
    let v' : E2 := shift2 b ![q0, q1]
    have hv_eq : v = (g : ℝ) • v' := by
      simp [v, v', shift2, hq0, hq1, smul_add, mul_smul]
    have hv'_ne : v' ≠ 0 := by
      intro h0; rw [h0, smul_zero] at hv_eq; exact hv_ne hv_eq
    have hv'_le := hv_le_all v' ⟨![q0, q1], rfl⟩ hv'_ne
    have hnorm : ‖v‖ = (g : ℝ) * ‖v'‖ := by
      rw [hv_eq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg g)]
    have hg_r : (1 : ℝ) < (g : ℝ) := by exact_mod_cast hg_gt1
    have hv'_pos : 0 < ‖v'‖ := norm_pos_iff.mpr hv'_ne
    nlinarith [hv'_le, hnorm, hg_r, hv'_pos]
  -- Bezout extension `m 0 * s - m 1 * r = 1`
  let r : ℤ := -Int.gcdB (m 0) (m 1)
  let s : ℤ := Int.gcdA (m 0) (m 1)
  have hbez : m 0 * s - m 1 * r = 1 := by
    have h := Int.gcd_eq_gcd_ab (m 0) (m 1)
    rw [hgcd, Nat.cast_one] at h
    dsimp [r, s]; linarith
  let w0 : E2 := shift2 b ![r, s]
  -- Shift `w0` by `k • v` so `|⟪v, w1⟫| ≤ ‖v‖² / 2`
  let k : ℤ := -Int.floor (⟪v, w0⟫_ℝ / ‖v‖ ^ 2 + 1 / 2)
  let w1 : E2 := w0 + (k : ℝ) • v
  have hw1_inner : |⟪v, w1⟫_ℝ| ≤ ‖v‖ ^ 2 / 2 := by
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
    have hfl1 := Int.floor_le (⟪v, w0⟫_ℝ / ‖v‖ ^ 2 + 1 / 2)
    have hfl2 := Int.lt_floor_add_one (⟪v, w0⟫_ℝ / ‖v‖ ^ 2 + 1 / 2)
    have heq : ⟪v, w1⟫_ℝ = ⟪v, w0⟫_ℝ + (k : ℝ) * ‖v‖ ^ 2 := by
      simp [w1, inner_add_right, inner_smul_right]
    have hk_r : (k : ℝ) = -(Int.floor (⟪v, w0⟫_ℝ / ‖v‖ ^ 2 + 1 / 2) : ℝ) := by simp [k]
    rw [heq, hk_r, abs_le]
    have hdiv1 : ⟪v, w0⟫_ℝ / ‖v‖ ^ 2 - (Int.floor (⟪v, w0⟫_ℝ / ‖v‖ ^ 2 + 1 / 2) : ℝ) ≤ 1 / 2 := by
      linarith
    have hdiv2 : -(1 / 2) ≤ ⟪v, w0⟫_ℝ / ‖v‖ ^ 2 - (Int.floor (⟪v, w0⟫_ℝ / ‖v‖ ^ 2 + 1 / 2) : ℝ) := by
      linarith
    have hm1 := mul_le_mul_of_nonneg_right hdiv1 hv2.le
    have hm2 := mul_le_mul_of_nonneg_right hdiv2 hv2.le
    rw [sub_mul, div_mul_cancel₀ _ hv2.ne'] at hm1 hm2
    constructor <;> linarith
  -- Choose sign `σ ∈ {1, -1}` so `⟪v, σ • w1⟫ ≥ 0`
  let σ : ℤ := if 0 ≤ ⟪v, w1⟫_ℝ then 1 else -1
  let w : E2 := (σ : ℝ) • w1
  have hw_inner_nn : 0 ≤ ⟪v, w⟫_ℝ := by
    dsimp [w, σ]; split_ifs with h
    · simp [h]
    · push Not at h; simp; linarith
  have hw_inner_le : ⟪v, w⟫_ℝ ≤ ‖v‖ ^ 2 / 2 := by
    dsimp [w, σ]; split_ifs with h
    · simpa using (abs_le.mp hw1_inner).2
    · simp; linarith [(abs_le.mp hw1_inner).1]
  have hw_comb : w = (σ * (r + k * m 0) : ℤ) • b 0 + (σ * (s + k * m 1) : ℤ) • b 1 := by
    simp only [w, w1, w0, v, shift2, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext j; simp; ring
  have hdet_uni : m 0 * (σ * (s + k * m 1)) - m 1 * (σ * (r + k * m 0)) = σ := by
    linear_combination σ * hbez
  have hσ_pm : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hframe_eq : ![v, w] = ![(m 0 : ℝ) • b 0 + (m 1 : ℝ) • b 1,
      ((σ * (r + k * m 0) : ℤ) : ℝ) • b 0 + ((σ * (s + k * m 1) : ℤ) : ℝ) • b 1] := by
    ext i j; fin_cases i
    · simp [v, shift2]
    · simp [hw_comb]
  have hlat_eq : Lattice2 ![v, w] = Lattice2 b := by
    rw [hframe_eq]
    exact lattice2_unimodular b (m 0) (m 1) (σ * (r + k * m 0)) (σ * (s + k * m 1))
      (by rw [hdet_uni]; exact hσ_pm)
  have harea_eq : area2 ![v, w] = area2 b := by
    rw [area2, area2, hframe_eq, det2_unimodular, hdet_uni, abs_mul]
    rcases hσ_pm with h | h <;> simp [h]
  have hindep : LinearIndependent ℝ ![v, w] := by
    apply indep_of_det2_ne_zero
    intro h0
    have ha0 : area2 ![v, w] = 0 := by simp [area2, h0]
    rw [harea_eq, area2, abs_eq_zero] at ha0
    exact det2_ne_zero_of_indep hb ha0
  have hw_le : ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hw_mem : w ∈ Lattice2 b := by
      rw [← hlat_eq]; exact ⟨![0, 1], by simp [shift2]⟩
    have hw_ne : w ≠ 0 := hindep.ne_zero 1
    have hnorm := hv_le_all w hw_mem hw_ne
    nlinarith [hnorm, hv_pos, norm_nonneg w]
  exact ⟨⟨v, w, hindep, hlat_eq, hv_pos, hw_le, hw_inner_nn, hw_inner_le⟩, harea_eq⟩

/-- Determinant identity for a reduced basis: if `x = ‖v‖²`, `y = ‖w‖²`, `z = ‖v - w‖²`,
and `area2 ![v, w] = 1 / (2u)` (reciprocal lattice of area `2u`), then
`(2u)⁻¹ = √(xy - ⟪v,w⟫²)` and `u⁻² = 4xy - (x + y - z)²`. -/
theorem reduced_det_identity {L : Set E2} (R : ReducedBasis2 L) (u : ℝ) (hu : 0 < u)
    (harea : area2 ![R.v, R.w] = 1 / (2 * u)) :
    let x := ‖R.v‖ ^ 2
    let y := ‖R.w‖ ^ 2
    let z := ‖R.v - R.w‖ ^ 2
    x ≤ y ∧ y ≤ z ∧ z ≤ x + y ∧ u ^ (-2 : ℤ) = 4 * x * y - (x + y - z) ^ 2 := by
  intro x y z
  have hz : z = x + y - 2 * ⟪R.v, R.w⟫_ℝ := by
    dsimp [x, y, z]; rw [norm_sub_sq_real]; ring
  refine ⟨R.le_vw, by linarith [R.inner_le_half], by linarith [R.inner_nonneg], ?_⟩
  have hsq : (area2 ![R.v, R.w]) ^ 2 = x * y - ⟪R.v, R.w⟫_ℝ ^ 2 := by
    rw [area2, sq_abs]; exact det2_sq_eq R.v R.w
  rw [harea] at hsq
  have hinv : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  rw [hinv]
  have h2i : 2 * ⟪R.v, R.w⟫_ℝ = x + y - z := by linarith
  have h1 : (u ^ 2)⁻¹ = 4 * (1 / (2 * u)) ^ 2 := by field_simp [hu.ne']; ring
  rw [h1, hsq]
  have hsq2 : (x + y - z) ^ 2 = 4 * ⟪R.v, R.w⟫_ℝ ^ 2 := by rw [← h2i]; ring
  linarith

/-- Short vector list (Part III): if `‖v‖² > 1/2`, every vector `a ∈ L` with
`0 < ‖a‖ < 1` is one of `±v, ±w, ±(w - v)`. -/
theorem short_vectors_in_reduced {L : Set E2} (R : ReducedBasis2 L) (hx : 1 / 2 < ‖R.v‖ ^ 2)
    {a : E2} (ha : a ∈ L) (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) :
    a = R.v ∨ a = -R.v ∨ a = R.w ∨ a = -R.w ∨ a = R.w - R.v ∨ a = -(R.w - R.v) := by
  rw [← R.gen] at ha
  obtain ⟨n, rfl⟩ := ha
  set m0 : ℤ := n 0
  set m1 : ℤ := n 1
  set x : ℝ := ‖R.v‖ ^ 2
  set y : ℝ := ‖R.w‖ ^ 2
  set ip : ℝ := ⟪R.v, R.w⟫_ℝ
  have hsq : ‖shift2 ![R.v, R.w] n‖ ^ 2 =
      (m0 : ℝ) ^ 2 * x + 2 * (m0 : ℝ) * (m1 : ℝ) * ip + (m1 : ℝ) ^ 2 * y := by
    simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
      conj_trivial]
    ring
  have hlt1 : ‖shift2 ![R.v, R.w] n‖ ^ 2 < 1 := by
    nlinarith [ha1, norm_nonneg (shift2 ![R.v, R.w] n)]
  have hx_pos : 0 < x := by linarith
  have hcomp : x * ((m0 : ℝ) ^ 2 * x + 2 * (m0 : ℝ) * (m1 : ℝ) * ip + (m1 : ℝ) ^ 2 * y) =
      ((m0 : ℝ) * x + (m1 : ℝ) * ip) ^ 2 + (m1 : ℝ) ^ 2 * (x * y - ip ^ 2) := by ring
  have hdet_lb : (3 / 4 : ℝ) * x ^ 2 ≤ x * y - ip ^ 2 := by
    nlinarith [R.le_vw, R.inner_nonneg, R.inner_le_half, hx_pos]
  have hm1_abs : |m1| ≤ 1 := by
    by_contra hge
    push Not at hge
    have h2 : (2 : ℤ) ≤ |m1| := by omega
    have h2r : (4 : ℝ) ≤ (m1 : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ |(m1 : ℝ)| := by exact_mod_cast h2
      nlinarith [sq_abs (m1 : ℝ)]
    have hlb : x * (3 / 2 : ℝ) < x * ‖shift2 ![R.v, R.w] n‖ ^ 2 := by
      rw [hsq, hcomp]
      nlinarith [hdet_lb, h2r, hx, hx_pos, sq_nonneg ((m0 : ℝ) * x + (m1 : ℝ) * ip)]
    nlinarith [hlb, hlt1, hx_pos]
  have hm1_cases : m1 = 0 ∨ m1 = 1 ∨ m1 = -1 := by
    have ⟨hlo, hhi⟩ := abs_le.mp hm1_abs; omega
  rcases hm1_cases with hm1 | hm1 | hm1
  · -- `m1 = 0`
    have hm0_sq : (m0 : ℝ) ^ 2 < 2 := by
      rw [hsq, hm1] at hlt1; simp at hlt1; nlinarith [hlt1, hx]
    have hm0_ne : m0 ≠ 0 := by
      intro h0; apply ha0; simp [shift2, m0, m1] at *; rw [h0, hm1]; simp
    have hm0_cases : m0 = 1 ∨ m0 = -1 := by
      by_contra h
      push Not at h
      have h2 : (2 : ℤ) ≤ |m0| := by
        rcases le_or_gt 0 m0 with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      have : (4 : ℝ) ≤ (m0 : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ |(m0 : ℝ)| := by exact_mod_cast h2
        nlinarith [sq_abs (m0 : ℝ)]
      linarith
    rcases hm0_cases with h | h
    · left; simp [shift2, show n 0 = 1 from h, show n 1 = 0 from hm1]
    · right; left; simp [shift2, show n 0 = -1 from h, show n 1 = 0 from hm1]
  · -- `m1 = 1`
    rw [hsq, hm1] at hlt1; simp only [Int.cast_one, mul_one, one_pow, one_mul] at hlt1
    have hm0_le0 : m0 ≤ 0 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hge
      nlinarith [hlt1, h1, hx, R.le_vw, R.inner_nonneg]
    have hm0_ge_m1 : -1 ≤ m0 := by
      by_contra hlt; push Not at hlt
      have h2 : (m0 : ℝ) ≤ -2 := by exact_mod_cast (show m0 ≤ -2 by omega)
      have hip_lb : (m0 : ℝ) * x ≤ 2 * (m0 : ℝ) * ip := by
        have hle := R.inner_le_half
        nlinarith [hle, h2]
      have hquad_lb : 2 ≤ (m0 : ℝ) ^ 2 + (m0 : ℝ) := by nlinarith [h2]
      have h2x : 2 * x ≤ ((m0 : ℝ) ^ 2 + (m0 : ℝ)) * x := by nlinarith [hquad_lb, hx_pos]
      nlinarith [hlt1, h2x, hx, R.le_vw, hip_lb]
    have hm0_cases : m0 = 0 ∨ m0 = -1 := by omega
    rcases hm0_cases with h | h
    · right; right; left; simp [shift2, show n 0 = 0 from h, show n 1 = 1 from hm1]
    · right; right; right; right; left
      simp [shift2, show n 0 = -1 from h, show n 1 = 1 from hm1, sub_eq_neg_add]
  · -- `m1 = -1`
    rw [hsq, hm1] at hlt1
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_sq, one_pow, one_mul] at hlt1
    have hm0_ge0 : 0 ≤ m0 := by
      by_contra hlt; push Not at hlt
      have h1 : (m0 : ℝ) ≤ -1 := by exact_mod_cast (show m0 ≤ -1 by omega)
      nlinarith [hlt1, h1, hx, R.le_vw, R.inner_nonneg]
    have hm0_le1 : m0 ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h2 : (2 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast (show 2 ≤ m0 by omega)
      have hip_lb : -(m0 : ℝ) * x ≤ -(2 * (m0 : ℝ)) * ip := by
        have hle := R.inner_le_half
        nlinarith [hle, h2]
      have hquad_lb : 2 ≤ (m0 : ℝ) ^ 2 - (m0 : ℝ) := by nlinarith [h2]
      have h2x : 2 * x ≤ ((m0 : ℝ) ^ 2 - (m0 : ℝ)) * x := by nlinarith [hquad_lb, hx_pos]
      nlinarith [hlt1, h2x, hx, R.le_vw, hip_lb]
    have hm0_cases : m0 = 0 ∨ m0 = 1 := by omega
    rcases hm0_cases with h | h
    · right; right; right; left
      simp [shift2, show n 0 = 0 from h, show n 1 = -1 from hm1]
    · right; right; right; right; right
      simp [shift2, show n 0 = 1 from h, show n 1 = -1 from hm1, sub_eq_add_neg]

private lemma rot2_add (θ₁ θ₂ : ℝ) (x : E2) :
    rot2 (θ₁ + θ₂) x = rot2 θ₁ (rot2 θ₂ x) := by
  ext i; fin_cases i <;>
    simp [rot2, rot2Map, Real.cos_add, Real.sin_add] <;> ring

private lemma rot2_zero (x : E2) : rot2 0 x = x := by
  ext i; fin_cases i <;> simp [rot2, rot2Map]

private lemma rot2_eq_id_of_fix {φ : ℝ} {v : E2} (hv : v ≠ 0) (hfix : rot2 φ v = v) :
    ∀ x : E2, rot2 φ x = x := by
  have h0 := congrArg (fun u : E2 => u 0) hfix
  have h1 := congrArg (fun u : E2 => u 1) hfix
  simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hsq : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro hz
    apply hv; ext i; fin_cases i
    · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hcos : Real.cos φ = 1 := by
    have : (Real.cos φ - 1) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination v 0 * h0 + v 1 * h1
    linarith [(mul_eq_zero.mp this).resolve_right hsq]
  have hsin : Real.sin φ = 0 := by
    have : Real.sin φ * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination -v 1 * h0 + v 0 * h1
    exact (mul_eq_zero.mp this).resolve_right hsq
  intro x; ext i; fin_cases i <;> simp [rot2, rot2Map, hcos, hsin]

private lemma rot2_eq_neg_of_neg {φ : ℝ} {v : E2} (hv : v ≠ 0) (hneg : rot2 φ v = -v) :
    ∀ x : E2, rot2 φ x = -x := by
  have h0 := congrArg (fun u : E2 => u 0) hneg
  have h1 := congrArg (fun u : E2 => u 1) hneg
  simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.neg_apply] at h0 h1
  have hsq : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro hz; apply hv; ext i; fin_cases i
    · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hcos : Real.cos φ = -1 := by
    have : (Real.cos φ + 1) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination v 0 * h0 + v 1 * h1
    linarith [(mul_eq_zero.mp this).resolve_right hsq]
  have hsin : Real.sin φ = 0 := by
    have : Real.sin φ * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      linear_combination -v 1 * h0 + v 0 * h1
    exact (mul_eq_zero.mp this).resolve_right hsq
  intro x; ext i; fin_cases i <;> simp [rot2, rot2Map, hcos, hsin]

private lemma lattice2_neg_mem (b : Frame2) {x : E2} (hx : x ∈ Lattice2 b) :
    -x ∈ Lattice2 b := by
  obtain ⟨n, rfl⟩ := hx
  refine ⟨-n, ?_⟩
  simp [shift2]; ext i; simp; ring

/-- Uniqueness of rotated type from a single unique-length line: if `R` is a reduced basis
of `L` and two orientation-preserving rotations `rot2 θ₁ '' L` and `rot2 θ₂ '' L` share a
nonzero vector `a` whose norm appears only on one line `{±v₀}` in `L`, then the two
rotated lattices coincide (`rot2 θ₁ '' L = rot2 θ₂ '' L`). -/
theorem rotated_type_unique_of_unique_line
    (b : Frame2) (_hb : LinearIndependent ℝ b)
    (v₀ : E2) (_hv₀ : v₀ ∈ Lattice2 b) (hv₀_ne : v₀ ≠ 0)
    (huniq : ∀ u ∈ Lattice2 b, ‖u‖ = ‖v₀‖ → u = v₀ ∨ u = -v₀)
    (θ₁ θ₂ : ℝ) (a : E2) (hnorm : ‖a‖ = ‖v₀‖)
    (h1 : a ∈ (rot2 θ₁) '' Lattice2 b) (h2 : a ∈ (rot2 θ₂) '' Lattice2 b) :
    (rot2 θ₁) '' Lattice2 b = (rot2 θ₂) '' Lattice2 b := by
  obtain ⟨u₁, hu₁, rfl⟩ := h1
  obtain ⟨u₂, hu₂, h2eq⟩ := h2
  have hn1 : ‖u₁‖ = ‖v₀‖ := by simpa [LinearIsometryEquiv.norm_map] using hnorm
  have hn2 : ‖u₂‖ = ‖v₀‖ := by
    have : ‖rot2 θ₂ u₂‖ = ‖v₀‖ := (congrArg norm h2eq).trans hnorm
    simpa [LinearIsometryEquiv.norm_map] using this
  have hrot_eq : rot2 (θ₁ - θ₂) u₁ = u₂ := by
    have hcomp := congrArg (rot2 (-θ₂)) h2eq.symm
    rw [← rot2_add, ← rot2_add] at hcomp
    have h0 : -θ₂ + θ₂ = 0 := neg_add_cancel θ₂
    have hsub : -θ₂ + θ₁ = θ₁ - θ₂ := by ring
    rw [h0, hsub, rot2_zero] at hcomp
    exact hcomp
  have hpm : rot2 (θ₁ - θ₂) v₀ = v₀ ∨ rot2 (θ₁ - θ₂) v₀ = -v₀ := by
    rcases huniq u₁ hu₁ hn1 with rfl | rfl <;> rcases huniq u₂ hu₂ hn2 with rfl | rfl
    · exact Or.inl hrot_eq
    · exact Or.inr hrot_eq
    · rw [map_neg] at hrot_eq; exact Or.inr (neg_eq_iff_eq_neg.mp hrot_eq)
    · rw [map_neg] at hrot_eq; exact Or.inl (neg_inj.mp hrot_eq)
  have haction : (∀ x, rot2 (θ₁ - θ₂) x = x) ∨ (∀ x, rot2 (θ₁ - θ₂) x = -x) := by
    rcases hpm with h | h
    · exact Or.inl (rot2_eq_id_of_fix hv₀_ne h)
    · exact Or.inr (rot2_eq_neg_of_neg hv₀_ne h)
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    have hrew : rot2 θ₁ u = rot2 θ₂ (rot2 (θ₁ - θ₂) u) := by
      rw [← rot2_add]; congr 2; ring
    rw [hrew]
    rcases haction with hid | hneg
    · exact ⟨u, hu, by rw [hid]⟩
    · exact ⟨-u, lattice2_neg_mem b hu, by rw [hneg]⟩
  · rintro ⟨u, hu, rfl⟩
    have hrew : rot2 θ₂ u = rot2 θ₁ (rot2 (-(θ₁ - θ₂)) u) := by
      rw [← rot2_add]; congr 2; ring
    rw [hrew]
    rcases haction with hid | hneg
    · have hinv : rot2 (-(θ₁ - θ₂)) u = u := by
        have := congrArg (rot2 (-(θ₁ - θ₂))) (hid u).symm
        rw [← rot2_add, neg_add_cancel, rot2_zero] at this; exact this
      exact ⟨u, hu, by rw [hinv]⟩
    · have hinv : rot2 (-(θ₁ - θ₂)) u = -u := by
        have := congrArg (rot2 (-(θ₁ - θ₂))) (hneg u).symm
        rw [map_neg, ← rot2_add, neg_add_cancel, rot2_zero] at this
        exact neg_eq_iff_eq_neg.mp this
      exact ⟨-u, lattice2_neg_mem b hu, by rw [hinv]⟩

/-- Rectangular layer corollary helper (Theorem 2): if `b` is orthogonal (`⟪b 0, b 1⟫ = 0`)
and `s ≤ max ‖b 0‖ ‖b 1‖` (`s > 0`), then `DualLattice2 b` has a nonzero vector of norm `≤ 1/s`. -/
theorem short_dual_of_rectangular (b : Frame2) (hb : LinearIndependent ℝ b)
    (horth : ⟪b 0, b 1⟫_ℝ = 0) {s : ℝ} (hs : 0 < s) (hmax : s ≤ max ‖b 0‖ ‖b 1‖) :
    ∃ a ∈ DualLattice2 b, a ≠ 0 ∧ ‖a‖ ≤ 1 / s := by
  have hb0_pos : 0 < ‖b 0‖ := norm_pos_iff.mpr (hb.ne_zero 0)
  have hb1_pos : 0 < ‖b 1‖ := norm_pos_iff.mpr (hb.ne_zero 1)
  rcases le_max_iff.mp hmax with h0 | h1
  · refine ⟨(‖b 0‖ ^ 2)⁻¹ • b 0, ?_, ?_, ?_⟩
    · intro n
      refine ⟨n 0, ?_⟩
      simp only [shift2, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        horth, mul_zero, add_zero, real_inner_self_eq_norm_sq]
      field_simp [hb0_pos.ne']
    · exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hb0_pos.ne')) (hb.ne_zero 0)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have heq : (‖b 0‖ ^ 2)⁻¹ * ‖b 0‖ = 1 / ‖b 0‖ := by field_simp [hb0_pos.ne']
      rw [heq]
      exact one_div_le_one_div_of_le hs h0
  · refine ⟨(‖b 1‖ ^ 2)⁻¹ • b 1, ?_, ?_, ?_⟩
    · intro n
      refine ⟨n 1, ?_⟩
      have horth' : ⟪b 1, b 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
      simp only [shift2, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
        horth', mul_zero, zero_add, real_inner_self_eq_norm_sq]
      field_simp [hb1_pos.ne']
    · exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hb1_pos.ne')) (hb.ne_zero 1)
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have heq : (‖b 1‖ ^ 2)⁻¹ * ‖b 1‖ = 1 / ‖b 1‖ := by field_simp [hb1_pos.ne']
      rw [heq]
      exact one_div_le_one_div_of_le hs h1

/-- For `x < y = z` (`1/2 < x < y ≤ 19/24`), the angle `θ` between the two unoriented
lines `w` and `w - v` satisfies `cos θ = 1 - x / (2y)` and `π/4 < θ < π/3`. -/
theorem longer_pair_angle_bounds (x y : ℝ) (hx : 1 / 2 < x) (hxy : x < y) (hy : y ≤ 19 / 24) :
    let θ := Real.arccos (1 - x / (2 * y))
    Real.pi / 4 < θ ∧ θ < Real.pi / 3 := by
  intro θ
  have hy_pos : 0 < y := by linarith
  have h1 : (1 / 2 : ℝ) < 1 - x / (2 * y) := by
    have : x / (2 * y) < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  have h2 : 1 - x / (2 * y) < Real.sqrt 2 / 2 := by
    have hdiv : (6 / 19 : ℝ) < x / (2 * y) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have h13 : (13 / 19 : ℝ) < Real.sqrt 2 / 2 := by
      have hsq : ((13 / 19 : ℝ) * 2) ^ 2 < 2 := by norm_num
      nlinarith [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  have hmem_θ : 1 - x / (2 * y) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> [linarith; nlinarith [h2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]]
  constructor
  · have hpi4 : Real.pi / 4 = Real.arccos (Real.sqrt 2 / 2) := by
      rw [← Real.cos_pi_div_four]
      exact (Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
    rw [hpi4]
    exact Real.strictAntiOn_arccos hmem_θ
      ⟨by linarith [Real.sqrt_nonneg 2], by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]⟩ h2
  · have hpi3 : Real.pi / 3 = Real.arccos (1 / 2) := by
      rw [← Real.cos_pi_div_three]
      exact (Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
    rw [hpi3]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ hmem_θ h1

private def walkTransport {V : Type*} {G : SimpleGraph V} {α : Type*}
    (step : ∀ {u v : V}, G.Adj u v → α → α) : ∀ {u v : V}, G.Walk u v → α → α
  | _, _, .nil, o => o
  | _, _, .cons h p, o => walkTransport step p (step h o)

private lemma walkTransport_append {V : Type*} {G : SimpleGraph V} {α : Type*}
    (step : ∀ {u v : V}, G.Adj u v → α → α)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (o : α) :
    walkTransport step (p.append q) o = walkTransport step q (walkTransport step p o) := by
  induction p generalizing o with
  | nil => rfl
  | cons h p ih => exact ih q (step h o)

/-- Acyclic path sign propagation (Part III): given a countable family of rotated types
in the `x < y = z` case whose shared-direction line graph has no cycles, one can choose
for every occurring type `T` an ordered reduced basis `(v_T, w_T)` of `T` such that
whenever two types share a line of length `√y`, they assign that line to the SAME role
(`w` vs `w - v`) and with the SAME sign. -/
theorem acyclic_path_sign_propagation
    (b₀ : Frame2) (hb₀ : LinearIndependent ℝ b₀)
    (R₀ : ReducedBasis2 (Lattice2 b₀))
    (hx : 1 / 2 < ‖R₀.v‖ ^ 2) (hxy : ‖R₀.v‖ ^ 2 < ‖R₀.w‖ ^ 2)
    (hyz : ‖R₀.w‖ ^ 2 = ‖R₀.v - R₀.w‖ ^ 2)
    (Θ : Set ℝ)
    (hacyc : ∀ (n : ℕ) (f : Fin n → ℝ) (hn : 3 ≤ n),
      (∀ i, f i ∈ Θ) →
      (∀ i j : Fin n, i ≠ j → (rot2 (f i)) '' Lattice2 b₀ ≠ (rot2 (f j)) '' Lattice2 b₀) →
      ¬ (∀ i : Fin n, ∃ a : E2, ‖a‖ = ‖R₀.w‖ ∧
          a ∈ (rot2 (f i)) '' Lattice2 b₀ ∧
          a ∈ (rot2 (f ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) '' Lattice2 b₀)) :
    ∃ (vRole wRole : Θ → E2),
      (∀ t : Θ, Lattice2 ![vRole t, wRole t] = (rot2 t.1) '' Lattice2 b₀ ∧
        ‖vRole t‖ = ‖R₀.v‖ ∧ ‖wRole t‖ = ‖R₀.w‖ ∧ ‖wRole t - vRole t‖ = ‖R₀.w‖) ∧
      (∀ t₁ t₂ : Θ, (rot2 t₁.1) '' Lattice2 b₀ ≠ (rot2 t₂.1) '' Lattice2 b₀ →
        (wRole t₁ ≠ -(wRole t₂)) ∧
        (wRole t₁ ≠ wRole t₂ - vRole t₂) ∧
        (wRole t₁ ≠ -(wRole t₂ - vRole t₂)) ∧
        (wRole t₁ - vRole t₁ ≠ -(wRole t₂ - vRole t₂))) := by
  classical
  -- Set of distinct rotated lattice types
  let V := {L : Set E2 // ∃ θ ∈ Θ, L = (rot2 θ) '' Lattice2 b₀}
  let θT : V → ℝ := fun T => T.2.choose
  have hθT_mem : ∀ T : V, θT T ∈ Θ := fun T => T.2.choose_spec.1
  have hθT_eq : ∀ T : V, (rot2 (θT T)) '' Lattice2 b₀ = T.1 := fun T => T.2.choose_spec.2.symm
  let v0 : V → E2 := fun T => rot2 (θT T) R₀.v
  let w0 : V → E2 := fun T => rot2 (θT T) R₀.w
  let u0 : V → E2 := fun T => rot2 (θT T) (R₀.w - R₀.v)
  have hu0_eq : ∀ T, u0 T = w0 T - v0 T := fun T => by simp [u0, w0, v0]
  have hw0_norm : ∀ T, ‖w0 T‖ = ‖R₀.w‖ := fun T => LinearIsometryEquiv.norm_map _ _
  have hv0_norm : ∀ T, ‖v0 T‖ = ‖R₀.v‖ := fun T => LinearIsometryEquiv.norm_map _ _
  have hu0_norm : ∀ T, ‖u0 T‖ = ‖R₀.w‖ := fun T => by
    dsimp only [u0]
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    have hnn1 : 0 ≤ ‖R₀.v - R₀.w‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖R₀.w‖ := norm_nonneg _
    nlinarith [hyz, hnn1, hnn2]
  have hw0_pos : 0 < ‖R₀.w‖ := by
    nlinarith [hx, hxy, norm_nonneg R₀.w, R₀.v_pos]
  have hinner_vw : 2 * ⟪R₀.v, R₀.w⟫_ℝ = ‖R₀.v‖ ^ 2 := by
    have h := norm_sub_sq_real R₀.v R₀.w; linarith
  -- `w0 T` and `u0 T` are linearly independent (not `±` each other) and generate `T.1`
  have hw_ne_pm_u : ∀ T, w0 T ≠ u0 T ∧ w0 T ≠ -(u0 T) := fun T => by
    constructor
    · intro h
      have hv0 : v0 T = 0 := by
        rw [hu0_eq] at h
        exact sub_eq_self.mp h.symm
      have := hv0_norm T; rw [hv0, norm_zero] at this; linarith [R₀.v_pos]
    · intro h
      have : 2 * ⟪R₀.w, R₀.w - R₀.v⟫_ℝ = 2 * ‖R₀.w‖ ^ 2 - ‖R₀.v‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]; linarith
      have hip : ⟪w0 T, u0 T⟫_ℝ = ⟪R₀.w, R₀.w - R₀.v⟫_ℝ :=
        LinearIsometryEquiv.inner_map_map (rot2 (θT T)) _ _
      rw [h, inner_neg_left, real_inner_self_eq_norm_sq, hu0_norm T] at hip
      nlinarith [hx, hxy, hip, this]
  -- 4 valid orientations `o : Fin 4` of a type `T : V`
  let vOri : V → Fin 4 → E2 := fun T o =>
    match o.1 with
    | 0 => v0 T
    | 1 => -(v0 T)
    | 2 => -(v0 T)
    | _ => v0 T
  let wOri : V → Fin 4 → E2 := fun T o =>
    match o.1 with
    | 0 => w0 T
    | 1 => -(w0 T)
    | 2 => u0 T
    | _ => -(u0 T)
  let uOri : V → Fin 4 → E2 := fun T o => wOri T o - vOri T o
  have huOri_val : ∀ T (o : Fin 4),
      uOri T o = match o.1 with
        | 0 => u0 T
        | 1 => -(u0 T)
        | 2 => w0 T
        | _ => -(w0 T) := fun T o => by
    fin_cases o <;> simp [uOri, wOri, vOri, hu0_eq] <;> abel
  -- Each orientation generates `T.1` with the right norms
  have hgen_ori : ∀ T (o : Fin 4),
      Lattice2 ![vOri T o, wOri T o] = T.1 ∧
      ‖vOri T o‖ = ‖R₀.v‖ ∧ ‖wOri T o‖ = ‖R₀.w‖ ∧ ‖wOri T o - vOri T o‖ = ‖R₀.w‖ := by
    intro T o
    have hlat0 : Lattice2 ![v0 T, w0 T] = T.1 := by
      rw [← hθT_eq T, ← R₀.gen]
      ext y; constructor
      · rintro ⟨n, rfl⟩
        refine ⟨shift2 ![R₀.v, R₀.w] n, ⟨n, rfl⟩, ?_⟩
        simp [shift2, v0, w0]
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by simp [shift2, v0, w0]⟩
    have hlat_o : Lattice2 ![vOri T o, wOri T o] = Lattice2 ![v0 T, w0 T] := by
      rcases o with ⟨k, hk⟩
      interval_cases k
      · rfl
      · have hf : ![vOri T ⟨1, by omega⟩, wOri T ⟨1, by omega⟩] =
            ![((-1 : ℤ) : ℝ) • v0 T + ((0 : ℤ) : ℝ) • w0 T,
              ((0 : ℤ) : ℝ) • v0 T + ((-1 : ℤ) : ℝ) • w0 T] := by
          ext i j; fin_cases i <;> simp [vOri, wOri]
        rw [hf]
        exact lattice2_unimodular ![v0 T, w0 T] (-1) 0 0 (-1) (Or.inl (by norm_num))
      · have hf : ![vOri T ⟨2, by omega⟩, wOri T ⟨2, by omega⟩] =
            ![((-1 : ℤ) : ℝ) • v0 T + ((0 : ℤ) : ℝ) • w0 T,
              ((-1 : ℤ) : ℝ) • v0 T + ((1 : ℤ) : ℝ) • w0 T] := by
          ext i j; fin_cases i <;> simp [vOri, wOri, hu0_eq, sub_eq_neg_add]
        rw [hf]
        exact lattice2_unimodular ![v0 T, w0 T] (-1) 0 (-1) 1 (Or.inr (by norm_num))
      · have hf : ![vOri T ⟨3, by omega⟩, wOri T ⟨3, by omega⟩] =
            ![((1 : ℤ) : ℝ) • v0 T + ((0 : ℤ) : ℝ) • w0 T,
              ((1 : ℤ) : ℝ) • v0 T + ((-1 : ℤ) : ℝ) • w0 T] := by
          ext i j; fin_cases i <;> simp [vOri, wOri, hu0_eq, sub_eq_add_neg]
        rw [hf]
        exact lattice2_unimodular ![v0 T, w0 T] 1 0 1 (-1) (Or.inr (by norm_num))
    refine ⟨hlat_o.trans hlat0, ?_, ?_, ?_⟩
    · fin_cases o <;> simp [vOri, hv0_norm]
    · fin_cases o <;> simp [wOri, hw0_norm, hu0_norm]
    · change ‖uOri T o‖ = ‖R₀.w‖
      fin_cases o <;> simp [huOri_val, hw0_norm, hu0_norm]
  -- Long vector set `LongSet T = {±w0 T, ±u0 T}`
  let LongSet : V → Set E2 := fun T => {w0 T, -(w0 T), u0 T, -(u0 T)}
  have hLong_mem : ∀ T a, a ∈ LongSet T → ‖a‖ = ‖R₀.w‖ ∧ a ∈ T.1 := by
    intro T a ha
    have hlat0 : Lattice2 ![v0 T, w0 T] = T.1 := (hgen_ori T 0).1
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨hw0_norm T, hlat0 ▸ ⟨![0, 1], by simp [shift2]⟩⟩
    · exact ⟨by simp [hw0_norm T], hlat0 ▸ ⟨![0, -1], by simp [shift2]⟩⟩
    · exact ⟨hu0_norm T, hlat0 ▸ ⟨![-1, 1], by simp [shift2, hu0_eq, sub_eq_neg_add]⟩⟩
    · exact ⟨by simp [hu0_norm T], hlat0 ▸ ⟨![1, -1], by simp [shift2, hu0_eq, sub_eq_add_neg]⟩⟩
  have hLong_ori : ∀ T o a, a ∈ LongSet T ↔
      a = wOri T o ∨ a = -(wOri T o) ∨ a = uOri T o ∨ a = -(uOri T o) := by
    intro T o a
    fin_cases o <;> simp [LongSet, wOri, huOri_val] <;> tauto
  -- Key uniqueness: distinct types `T₁ ≠ T₂` share AT MOST ONE line `{±a}` in `LongSet`!
  have hshared_line : ∀ T₁ T₂ : V, T₁ ≠ T₂ →
      ∀ a b, a ∈ LongSet T₁ → a ∈ LongSet T₂ → b ∈ LongSet T₁ → b ∈ LongSet T₂ →
        b = a ∨ b = -a := by
    intro T₁ T₂ hne a b ha1 ha2 hb1 hb2
    by_contra hnot
    push Not at hnot
    -- Then `{a, b}` contains one of `{±w0 T₁}` and one of `{±u0 T₁}`, hence generates `T₁.1`
    have hspan : ∀ c d : E2, c ∈ LongSet T₁ → d ∈ LongSet T₁ → d ≠ c → d ≠ -c →
        c ∈ T₂.1 → d ∈ T₂.1 → T₁.1 ⊆ T₂.1 := by
      intro c d hc1 hd1 hdc hdnc hc2 hd2
      have hw_mem : w0 T₁ ∈ T₂.1 ∧ u0 T₁ ∈ T₂.1 := by
        have hneg2 : ∀ x ∈ T₂.1, -x ∈ T₂.1 := fun x hx => by
          rw [← hθT_eq T₂] at hx ⊢
          rcases hx with ⟨y, hy, rfl⟩
          exact ⟨-y, lattice2_neg_mem b₀ hy, map_neg _ _⟩
        rcases hc1 with rfl | rfl | rfl | rfl <;> rcases hd1 with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl hdc
          | exact absurd rfl hdnc
          | exact absurd (neg_neg _).symm hdnc
          | exact ⟨hc2, hd2⟩
          | exact ⟨hc2, by simpa using hneg2 _ hd2⟩
          | exact ⟨by simpa using hneg2 _ hc2, hd2⟩
          | exact ⟨by simpa using hneg2 _ hc2, by simpa using hneg2 _ hd2⟩
          | exact ⟨hd2, hc2⟩
          | exact ⟨hd2, by simpa using hneg2 _ hc2⟩
          | exact ⟨by simpa using hneg2 _ hd2, hc2⟩
          | exact ⟨by simpa using hneg2 _ hd2, by simpa using hneg2 _ hc2⟩
      have hadd2 : ∀ x y, x ∈ T₂.1 → y ∈ T₂.1 → x + y ∈ T₂.1 := fun x y hx hy => by
        rw [← hθT_eq T₂] at hx hy ⊢
        rcases hx with ⟨x', ⟨nx, rfl⟩, rfl⟩
        rcases hy with ⟨y', ⟨ny, rfl⟩, rfl⟩
        exact ⟨shift2 b₀ (nx + ny), ⟨nx + ny, rfl⟩, by simp [shift2, add_smul]; abel⟩
      have hzsmul2 : ∀ (k : ℤ) x, x ∈ T₂.1 → (k : ℝ) • x ∈ T₂.1 := fun k x hx => by
        rw [← hθT_eq T₂] at hx ⊢
        rcases hx with ⟨x', ⟨nx, rfl⟩, rfl⟩
        refine ⟨shift2 b₀ (fun i => k * nx i), ⟨fun i => k * nx i, rfl⟩, ?_⟩
        simp [shift2, mul_smul, smul_add]
      have hv_mem : v0 T₁ ∈ T₂.1 := by
        have hv_eq : v0 T₁ = w0 T₁ + (-1 : ℤ) • u0 T₁ := by
          rw [hu0_eq]; simp [sub_eq_add_neg]
        rw [hv_eq]
        exact hadd2 _ _ hw_mem.1 (by simpa [zsmul_eq_mul] using hzsmul2 (-1) _ hw_mem.2)
      intro x hx1
      rw [← (hgen_ori T₁ 0).1] at hx1
      rcases hx1 with ⟨n, rfl⟩
      simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, vOri, wOri]
      exact hadd2 _ _ (hzsmul2 (n 0) _ hv_mem) (hzsmul2 (n 1) _ hw_mem.1)
    have hsub12 : T₁.1 ⊆ T₂.1 :=
      hspan a b ha1 hb1 hnot.1 hnot.2 (hLong_mem T₂ a ha2).2 (hLong_mem T₂ b hb2).2
    -- Symmetrically `T₂.1 ⊆ T₁.1`!
    have hsub21 : T₂.1 ⊆ T₁.1 := by
      have hspan2 : ∀ c d : E2, c ∈ LongSet T₂ → d ∈ LongSet T₂ → d ≠ c → d ≠ -c →
          c ∈ T₁.1 → d ∈ T₁.1 → T₂.1 ⊆ T₁.1 := by
        intro c d hc2 hd2 hdc hdnc hc1 hd1
        have hw_mem : w0 T₂ ∈ T₁.1 ∧ u0 T₂ ∈ T₁.1 := by
          have hneg1 : ∀ x ∈ T₁.1, -x ∈ T₁.1 := fun x hx => by
            rw [← hθT_eq T₁] at hx ⊢
            rcases hx with ⟨y, hy, rfl⟩
            exact ⟨-y, lattice2_neg_mem b₀ hy, map_neg _ _⟩
          rcases hc2 with rfl | rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl | rfl <;>
            first
            | exact absurd rfl hdc
            | exact absurd rfl hdnc
            | exact absurd (neg_neg _).symm hdnc
            | exact ⟨hc1, hd1⟩
            | exact ⟨hc1, by simpa using hneg1 _ hd1⟩
            | exact ⟨by simpa using hneg1 _ hc1, hd1⟩
            | exact ⟨by simpa using hneg1 _ hc1, by simpa using hneg1 _ hd1⟩
            | exact ⟨hd1, hc1⟩
            | exact ⟨hd1, by simpa using hneg1 _ hc1⟩
            | exact ⟨by simpa using hneg1 _ hd1, hc1⟩
            | exact ⟨by simpa using hneg1 _ hd1, by simpa using hneg1 _ hc1⟩
        have hadd1 : ∀ x y, x ∈ T₁.1 → y ∈ T₁.1 → x + y ∈ T₁.1 := fun x y hx hy => by
          rw [← hθT_eq T₁] at hx hy ⊢
          rcases hx with ⟨x', ⟨nx, rfl⟩, rfl⟩
          rcases hy with ⟨y', ⟨ny, rfl⟩, rfl⟩
          exact ⟨shift2 b₀ (nx + ny), ⟨nx + ny, rfl⟩, by simp [shift2, add_smul]; abel⟩
        have hzsmul1 : ∀ (k : ℤ) x, x ∈ T₁.1 → (k : ℝ) • x ∈ T₁.1 := fun k x hx => by
          rw [← hθT_eq T₁] at hx ⊢
          rcases hx with ⟨x', ⟨nx, rfl⟩, rfl⟩
          refine ⟨shift2 b₀ (fun i => k * nx i), ⟨fun i => k * nx i, rfl⟩, ?_⟩
          simp [shift2, mul_smul, smul_add]
        have hv_mem : v0 T₂ ∈ T₁.1 := by
          have hv_eq : v0 T₂ = w0 T₂ + (-1 : ℤ) • u0 T₂ := by
            rw [hu0_eq]; simp [sub_eq_add_neg]
          rw [hv_eq]
          exact hadd1 _ _ hw_mem.1 (by simpa [zsmul_eq_mul] using hzsmul1 (-1) _ hw_mem.2)
        intro x hx2
        rw [← (hgen_ori T₂ 0).1] at hx2
        rcases hx2 with ⟨n, rfl⟩
        simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, vOri, wOri]
        exact hadd1 _ _ (hzsmul1 (n 0) _ hv_mem) (hzsmul1 (n 1) _ hw_mem.1)
      exact hspan2 a b ha2 hb2 hnot.1 hnot.2 (hLong_mem T₁ a ha1).2 (hLong_mem T₁ b hb1).2
    exact hne (Subtype.ext (Set.Subset.antisymm hsub12 hsub21))
  -- Define simple graph `G` on `V`
  let G : SimpleGraph V :=
    { Adj := fun T₁ T₂ => T₁ ≠ T₂ ∧ ∃ a, a ∈ LongSet T₁ ∧ a ∈ LongSet T₂
      symm := ⟨fun _ _ ⟨hne, a, h1, h2⟩ => ⟨hne.symm, a, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  have hG_acyc : G.IsAcyclic := by
    intro v p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    set n := p.length with hn_def
    let f : Fin n → ℝ := fun i => θT (p.getVert i.1)
    apply hacyc n f hlen (fun i => hθT_mem _)
    · intro i j hij heq
      have hsub : p.getVert i.1 = p.getVert j.1 :=
        Subtype.ext ((hθT_eq _).symm.trans (heq.trans (hθT_eq _)))
      have hnodup : p.support.tail.Nodup := hp.support_nodup
      have hnodup_init : (List.ofFn (fun k : Fin n => p.getVert k.1)).Nodup := by
        have hlen_sup : p.support.length = n + 1 := p.length_support
        have h1 : p.support.tail.length = n := by rw [List.length_tail, hlen_sup]; omega
        rw [List.nodup_ofFn]
        intro a b hab
        dsimp only at hab
        by_contra hne
        have hget : ∀ k : ℕ, (hk : k < n) → p.support.tail[k]'(by rw [h1]; exact hk) = p.getVert (k + 1) := by
          intro k hk
          rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by rw [← hn_def]; omega)]
        have h0_eq : p.getVert 0 = p.getVert n := by
          rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
        have hidx : ∀ k : Fin n, ∃ m : Fin p.support.tail.length,
            p.support.tail[m.1] = p.getVert k.1 ∧
            (m.1 = if k.1 = 0 then n - 1 else k.1 - 1) := by
          intro k
          by_cases hk0 : k.1 = 0
          · refine ⟨⟨n - 1, by rw [h1]; omega⟩, ?_, by simp [hk0]⟩
            rw [hget (n - 1) (by omega), show n - 1 + 1 = n by omega, ← h0_eq, hk0]
          · refine ⟨⟨k.1 - 1, by rw [h1]; omega⟩, ?_, by simp [hk0]⟩
            rw [hget (k.1 - 1) (by omega), show k.1 - 1 + 1 = k.1 by omega]
        obtain ⟨ma, hma, hma_val⟩ := hidx a
        obtain ⟨mb, hmb, hmb_val⟩ := hidx b
        have heq_m : ma = mb :=
          (List.nodup_iff_injective_getElem.mp hnodup)
            (show p.support.tail[ma.1] = p.support.tail[mb.1] by rw [hma, hmb, hab])
        have hval_eq : ma.1 = mb.1 := congrArg Fin.val heq_m
        rw [hma_val, hmb_val] at hval_eq
        split_ifs at hval_eq with ha0 hb0 <;> exact hne (Fin.ext (by omega))
      exact hij ((List.nodup_ofFn.mp hnodup_init) hsub)
    · intro i
      have hadj : G.Adj (p.getVert i.1) (p.getVert ((i.1 + 1) % n)) := by
        by_cases hlast : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlast]
          exact p.adj_getVert_succ (by omega)
        · have hi : i.1 + 1 = n := by omega
          rw [hi, Nat.mod_self]
          have h0 : p.getVert 0 = p.getVert n := by
            rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
          rw [h0]
          have hstep := p.adj_getVert_succ (by rw [← hn_def]; omega : i.1 < p.length)
          rwa [hi] at hstep
      obtain ⟨_, a, ha1, ha2⟩ := hadj
      refine ⟨a, (hLong_mem _ a ha1).1, ?_, ?_⟩
      · rw [hθT_eq]; exact (hLong_mem _ a ha1).2
      · rw [hθT_eq]; exact (hLong_mem _ a ha2).2
  -- Compatibility predicate between `(T₁, o₁)` and `(T₂, o₂)`:
  -- whenever `T₁ ≠ T₂`, their roles/signs do not conflict!
  let Compat (T₁ T₂ : V) (o₁ o₂ : Fin 4) : Prop :=
    wOri T₁ o₁ ≠ -(wOri T₂ o₂) ∧
    wOri T₁ o₁ ≠ uOri T₂ o₂ ∧
    wOri T₁ o₁ ≠ -(uOri T₂ o₂) ∧
    uOri T₁ o₁ ≠ -(uOri T₂ o₂) ∧
    wOri T₂ o₂ ≠ uOri T₁ o₁ ∧
    wOri T₂ o₂ ≠ -(uOri T₁ o₁)
  -- For any edge `h : G.Adj T₁ T₂` and any `o₁ : Fin 4`, there is a UNIQUE `o₂ : Fin 4` with `Compat T₁ T₂ o₁ o₂`!
  have hmatch : ∀ {T₁ T₂ : V} (_ : G.Adj T₁ T₂) (o₁ : Fin 4),
      ∃! o₂ : Fin 4, Compat T₁ T₂ o₁ o₂ := by
    intro T₁ T₂ ⟨hne, a, ha1, ha2⟩ o₁
    -- Pick the oriented representative `a'` of `{±a}` that equals `wOri T₁ o₁` or `uOri T₁ o₁`
    have h4distinct : ∀ T, w0 T ≠ -(w0 T) ∧ u0 T ≠ -(u0 T) := fun T => by
      constructor
      · intro h; have : (2 : ℝ) • w0 T = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
        have h0 := (smul_eq_zero.mp this).resolve_left (by norm_num)
        have := hw0_norm T; rw [h0, norm_zero] at this; linarith [hw0_pos]
      · intro h; have : (2 : ℝ) • u0 T = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
        have h0 := (smul_eq_zero.mp this).resolve_left (by norm_num)
        have := hu0_norm T; rw [h0, norm_zero] at this; linarith [hw0_pos]
    have hneg_Long : ∀ T x, x ∈ LongSet T → -x ∈ LongSet T := fun T x hx => by
      rcases hx with rfl | rfl | rfl | rfl <;> simp [LongSet]
    have hchoose : ∃ a', a' ∈ LongSet T₁ ∧ a' ∈ LongSet T₂ ∧
        (a' = wOri T₁ o₁ ∨ a' = uOri T₁ o₁) := by
      rcases (hLong_ori T₁ o₁ a).mp ha1 with h | h | h | h
      · exact ⟨a, ha1, ha2, Or.inl h⟩
      · exact ⟨-a, hneg_Long T₁ a ha1, hneg_Long T₂ a ha2, Or.inl (by rw [h, neg_neg])⟩
      · exact ⟨a, ha1, ha2, Or.inr h⟩
      · exact ⟨-a, hneg_Long T₁ a ha1, hneg_Long T₂ a ha2, Or.inr (by rw [h, neg_neg])⟩
    obtain ⟨a', ha'1, ha'2, ha'_role⟩ := hchoose
    -- For ANY `x ∈ LongSet T₂`, there is a unique `o₂ : Fin 4` with `wOri T₂ o₂ = x` (resp. `uOri T₂ o₂ = x`)
    have hcompat_iff : ∀ o₂ : Fin 4, Compat T₁ T₂ o₁ o₂ ↔
        (a' = wOri T₁ o₁ → wOri T₂ o₂ = a') ∧ (a' = uOri T₁ o₁ → uOri T₂ o₂ = a') := by
      intro o₂
      have hw1_mem : wOri T₁ o₁ ∈ LongSet T₁ := (hLong_ori T₁ o₁ _).mpr (Or.inl rfl)
      have hu1_mem : uOri T₁ o₁ ∈ LongSet T₁ := (hLong_ori T₁ o₁ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hw2_mem : wOri T₂ o₂ ∈ LongSet T₂ := (hLong_ori T₂ o₂ _).mpr (Or.inl rfl)
      have hu2_mem : uOri T₂ o₂ ∈ LongSet T₂ := (hLong_ori T₂ o₂ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hdistinct_gen : ∀ (T : V) (o : Fin 4),
          wOri T o ≠ uOri T o ∧ wOri T o ≠ -(uOri T o) ∧
          wOri T o ≠ -(wOri T o) ∧ uOri T o ≠ -(uOri T o) := by
        intro T o
        have hwu : w0 T ≠ u0 T := (hw_ne_pm_u T).1
        have hwnu : w0 T ≠ -(u0 T) := (hw_ne_pm_u T).2
        have hwnw : w0 T ≠ -(w0 T) := (h4distinct T).1
        have hunu : u0 T ≠ -(u0 T) := (h4distinct T).2
        have hnw_nu : -(w0 T) ≠ -(u0 T) := fun h => hwu (neg_inj.mp h)
        have hnw_u : -(w0 T) ≠ u0 T := fun h => hwnu (neg_eq_iff_eq_neg.mp h)
        have hnu_w : -(u0 T) ≠ w0 T := fun h => hwnu h.symm
        have hu_nw : u0 T ≠ -(w0 T) := fun h => hwnu (neg_eq_iff_eq_neg.mp h.symm)
        have hnw_w : -(w0 T) ≠ w0 T := fun h => hwnw h.symm
        have hnu_u : -(u0 T) ≠ u0 T := fun h => hunu h.symm
        rcases o with ⟨k, hk⟩
        interval_cases k
        · simp [wOri, huOri_val]; exact ⟨hwu, hwnu, hwnw, hunu⟩
        · simp [wOri, huOri_val]; exact ⟨hwu, hnw_u, hnw_w, hnu_u⟩
        · simp [wOri, huOri_val]; exact ⟨hwu.symm, hu_nw, hunu, hwnw⟩
        · simp [wOri, huOri_val]; exact ⟨hwu.symm, hnu_w, hnu_u, hnw_w⟩
      have hdistinct1 := hdistinct_gen T₁ o₁
      have hdistinct2 := hdistinct_gen T₂ o₂
      constructor
      · intro ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩
        constructor
        · intro haw
          rcases (hLong_ori T₂ o₂ a').mp ha'2 with h | h | h | h
          · exact h.symm
          · exfalso; exact hc1 (haw.symm.trans h)
          · exfalso; exact hc2 (haw.symm.trans h)
          · exfalso; exact hc3 (haw.symm.trans h)
        · intro hau
          rcases (hLong_ori T₂ o₂ a').mp ha'2 with h | h | h | h
          · exfalso; exact hc5 (h.symm.trans hau)
          · exfalso; exact hc6 (neg_eq_iff_eq_neg.mp (h.symm.trans hau))
          · exact h.symm
          · exfalso; exact hc4 (hau.symm.trans h)
      · intro ⟨hw_eq, hu_eq⟩
        rcases ha'_role with haw | hau
        · have h2w : wOri T₂ o₂ = a' := hw_eq haw
          have hno_u1 : uOri T₁ o₁ ∉ LongSet T₂ := fun hm => by
            rcases hshared_line T₁ T₂ hne a' (uOri T₁ o₁) ha'1 ha'2 hu1_mem hm with h | h
            · exact hdistinct1.1 (haw.symm.trans h.symm)
            · exact hdistinct1.2.1 (haw.symm.trans (by rw [← neg_neg a', ← h]))
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← haw, h2w]; exact fun h => hdistinct1.2.2.1 (by rw [← haw]; exact h.trans (by rw [haw]))
          · rw [← haw, ← h2w]; exact hdistinct2.1
          · rw [← haw, ← h2w]; exact hdistinct2.2.1
          · intro h; exact hno_u1 (h ▸ hneg_Long T₂ _ hu2_mem)
          · intro h; exact hno_u1 (h.symm ▸ hw2_mem)
          · intro h; exact hno_u1 (by
              have h' : uOri T₁ o₁ = -(wOri T₂ o₂) := by rw [← neg_neg (uOri T₁ o₁), ← h]
              exact h' ▸ hneg_Long T₂ _ hw2_mem)
        · have h2u : uOri T₂ o₂ = a' := hu_eq hau
          have hno_w1 : wOri T₁ o₁ ∉ LongSet T₂ := fun hm => by
            rcases hshared_line T₁ T₂ hne a' (wOri T₁ o₁) ha'1 ha'2 hw1_mem hm with h | h
            · exact hdistinct1.1 (h.trans hau)
            · exact hdistinct1.2.1 (h.trans (congrArg Neg.neg hau))
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro h; exact hno_w1 (h ▸ hneg_Long T₂ _ hw2_mem)
          · intro h; exact hno_w1 (h ▸ hu2_mem)
          · intro h; exact hno_w1 (h ▸ hneg_Long T₂ _ hu2_mem)
          · rw [← hau, h2u]; intro h; exact hdistinct1.2.2.2 (hau.symm.trans (h.trans (congrArg Neg.neg hau)))
          · rw [← hau, ← h2u]; exact hdistinct2.1
          · rw [← hau, ← h2u]; exact hdistinct2.2.1
    -- Exhibit the unique `o₂` from `ha'2 : a' ∈ {w0 T₂, -w0 T₂, u0 T₂, -u0 T₂}`
    have h4ne2 : w0 T₂ ≠ -(w0 T₂) ∧ u0 T₂ ≠ -(u0 T₂) ∧ w0 T₂ ≠ u0 T₂ ∧ w0 T₂ ≠ -(u0 T₂) :=
      ⟨(h4distinct T₂).1, (h4distinct T₂).2, (hw_ne_pm_u T₂).1, (hw_ne_pm_u T₂).2⟩
    rcases ha'_role with haw | hau
    · have hne_u : a' ≠ uOri T₁ o₁ := by
        intro h; rw [haw] at h
        have h1 := hw_ne_pm_u T₁
        rcases o₁ with ⟨k, hk⟩; interval_cases k <;> simp [wOri, huOri_val] at h
        · exact h1.1 h
        · exact h1.1 h
        · exact h1.1 h.symm
        · exact h1.1 h.symm
      rcases ha'2 with h | h | h | h
      · refine ⟨0, (hcompat_iff 0).mpr ⟨fun _ => h.symm, fun hu => absurd hu hne_u⟩, fun o₂ ho₂ => ?_⟩
        have hw2 := ((hcompat_iff o₂).mp ho₂).1 haw
        rw [h] at hw2
        fin_cases o₂ <;> simp [wOri] at hw2 ⊢
        · exact absurd hw2.symm h4ne2.1
        · exact absurd hw2.symm h4ne2.2.2.1
        · exact absurd hw2.symm h4ne2.2.2.2
      · refine ⟨1, (hcompat_iff 1).mpr ⟨fun _ => h.symm, fun hu => absurd hu hne_u⟩, fun o₂ ho₂ => ?_⟩
        have hw2 := ((hcompat_iff o₂).mp ho₂).1 haw
        rw [h] at hw2
        fin_cases o₂ <;> simp [wOri] at hw2 ⊢
        · exact absurd hw2 h4ne2.1
        · exact absurd (neg_eq_iff_eq_neg.mp hw2.symm) h4ne2.2.2.2
        · exact absurd hw2.symm h4ne2.2.2.1
      · refine ⟨2, (hcompat_iff 2).mpr ⟨fun _ => h.symm, fun hu => absurd hu hne_u⟩, fun o₂ ho₂ => ?_⟩
        have hw2 := ((hcompat_iff o₂).mp ho₂).1 haw
        rw [h] at hw2
        fin_cases o₂ <;> simp [wOri] at hw2 ⊢
        · exact absurd hw2 h4ne2.2.2.1
        · exact absurd (neg_eq_iff_eq_neg.mp hw2) h4ne2.2.2.2
        · exact absurd hw2.symm h4ne2.2.1
      · refine ⟨3, (hcompat_iff 3).mpr ⟨fun _ => h.symm, fun hu => absurd hu hne_u⟩, fun o₂ ho₂ => ?_⟩
        have hw2 := ((hcompat_iff o₂).mp ho₂).1 haw
        rw [h] at hw2
        fin_cases o₂ <;> simp [wOri] at hw2 ⊢
        · exact absurd hw2 h4ne2.2.2.2
        · exact absurd hw2 h4ne2.2.2.1
        · exact absurd hw2 h4ne2.2.1
    · have hne_w : a' ≠ wOri T₁ o₁ := by
        intro h; rw [hau] at h
        have h1 := hw_ne_pm_u T₁
        rcases o₁ with ⟨k, hk⟩; interval_cases k <;> simp [wOri, huOri_val] at h
        · exact h1.1 h.symm
        · exact h1.1 h.symm
        · exact h1.1 h
        · exact h1.1 h
      rcases ha'2 with h | h | h | h
      · refine ⟨2, (hcompat_iff 2).mpr ⟨fun hw => absurd hw hne_w, fun _ => by simp [huOri_val, h]⟩, fun o₂ ho₂ => ?_⟩
        have hu2 := ((hcompat_iff o₂).mp ho₂).2 hau
        rw [h] at hu2
        fin_cases o₂ <;> simp [huOri_val] at hu2 ⊢
        · exact absurd hu2.symm h4ne2.2.2.1
        · exact absurd hu2.symm h4ne2.2.2.2
        · exact absurd hu2.symm h4ne2.1
      · refine ⟨3, (hcompat_iff 3).mpr ⟨fun hw => absurd hw hne_w, fun _ => by simp [huOri_val, h]⟩, fun o₂ ho₂ => ?_⟩
        have hu2 := ((hcompat_iff o₂).mp ho₂).2 hau
        rw [h] at hu2
        fin_cases o₂ <;> simp [huOri_val] at hu2 ⊢
        · exact absurd (neg_eq_iff_eq_neg.mp hu2.symm) h4ne2.2.2.2
        · exact absurd hu2.symm h4ne2.2.2.1
        · exact absurd hu2 h4ne2.1
      · refine ⟨0, (hcompat_iff 0).mpr ⟨fun hw => absurd hw hne_w, fun _ => by simp [huOri_val, h]⟩, fun o₂ ho₂ => ?_⟩
        have hu2 := ((hcompat_iff o₂).mp ho₂).2 hau
        rw [h] at hu2
        fin_cases o₂ <;> simp [huOri_val] at hu2 ⊢
        · exact absurd hu2.symm h4ne2.2.1
        · exact absurd hu2 h4ne2.2.2.1
        · exact absurd (neg_eq_iff_eq_neg.mp hu2) h4ne2.2.2.2
      · refine ⟨1, (hcompat_iff 1).mpr ⟨fun hw => absurd hw hne_w, fun _ => by simp [huOri_val, h.symm]⟩, fun o₂ ho₂ => ?_⟩
        have hu2 := ((hcompat_iff o₂).mp ho₂).2 hau
        rw [h] at hu2
        fin_cases o₂ <;> simp [huOri_val] at hu2 ⊢
        · exact absurd hu2 h4ne2.2.1
        · exact absurd hu2 h4ne2.2.2.2
        · exact absurd hu2 h4ne2.2.2.1
  -- Step function along an edge, symmetric!
  let step : ∀ {T₁ T₂ : V}, G.Adj T₁ T₂ → Fin 4 → Fin 4 :=
    fun h o₁ => (hmatch h o₁).choose
  have hstep_compat : ∀ {T₁ T₂ : V} (h : G.Adj T₁ T₂) (o₁ : Fin 4),
      Compat T₁ T₂ o₁ (step h o₁) := fun h o₁ => (hmatch h o₁).choose_spec.1
  have hcompat_symm : ∀ {T₁ T₂ : V} {o₁ o₂ : Fin 4},
      Compat T₁ T₂ o₁ o₂ → Compat T₂ T₁ o₂ o₁ := by
    intro T₁ T₂ o₁ o₂ ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨fun h => h1 (by rw [h, neg_neg]), h5, h6,
           fun h => h4 (by rw [h, neg_neg]), h2, h3⟩
  -- Walk transport along paths from chosen component roots
  let transport : ∀ {T₁ T₂ : V}, G.Walk T₁ T₂ → Fin 4 → Fin 4 :=
    fun p o => walkTransport step p o
  have htransport_append : ∀ {T₁ T₂ T₃ : V} (p : G.Walk T₁ T₂) (q : G.Walk T₂ T₃) (o : Fin 4),
      transport (p.append q) o = transport q (transport p o) :=
    fun p q o => walkTransport_append step p q o
  -- Assign orientation `oriOf T` using the unique simple path from `(G.connectedComponentMk T).out`
  let rootOf (T : V) : V := (G.connectedComponentMk T).out
  have hreach : ∀ T : V, G.Reachable (rootOf T) T := fun T => by
    have hcomp : G.connectedComponentMk (rootOf T) = G.connectedComponentMk T :=
      Quot.out_eq (G.connectedComponentMk T)
    exact SimpleGraph.ConnectedComponent.exact hcomp
  let pathOf (T : V) : G.Path (rootOf T) T :=
    (hreach T).some.toPath
  let oriOf (T : V) : Fin 4 := transport (pathOf T).1 0
  -- Map `t : Θ` to its type `typeOf t : V`
  let typeOf (t : Θ) : V := ⟨(rot2 t.1) '' Lattice2 b₀, ⟨t.1, t.2, rfl⟩⟩
  refine ⟨fun t => vOri (typeOf t) (oriOf (typeOf t)),
          fun t => wOri (typeOf t) (oriOf (typeOf t)), ?_, ?_⟩
  · intro t
    exact hgen_ori (typeOf t) (oriOf (typeOf t))
  · intro t₁ t₂ hne
    dsimp only
    set T₁ := typeOf t₁
    set T₂ := typeOf t₂
    change wOri T₁ (oriOf T₁) ≠ -(wOri T₂ (oriOf T₂)) ∧
      wOri T₁ (oriOf T₁) ≠ uOri T₂ (oriOf T₂) ∧
      wOri T₁ (oriOf T₁) ≠ -(uOri T₂ (oriOf T₂)) ∧
      uOri T₁ (oriOf T₁) ≠ -(uOri T₂ (oriOf T₂))
    have hTne : T₁ ≠ T₂ := fun h => hne (congrArg Subtype.val h)
    by_cases hadj : G.Adj T₁ T₂
    · -- `T₁` and `T₂` are adjacent in the forest `G`, so they share the same component root `r`
      have hsame_comp : G.connectedComponentMk T₁ = G.connectedComponentMk T₂ :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      have hroot_eq : rootOf T₁ = rootOf T₂ := by dsimp [rootOf]; rw [hsame_comp]
      have hsub := SimpleGraph.isAcyclic_iff_subsingleton_path.mp hG_acyc
      -- Transport `pathOf T₂` along `hroot_eq` cleanly via an auxiliary lemma
      have hcast_ori : ∀ {r₁ r₂ : V} (hr : r₁ = r₂) (p : G.Path r₂ T₂),
          ∃ p' : G.Path r₁ T₂, transport p'.1 0 = transport p.1 0 := by
        rintro r₁ _ rfl p; exact ⟨p, rfl⟩
      obtain ⟨p2, hp2_tr⟩ := hcast_ori hroot_eq (pathOf T₂)
      let p1 : G.Path (rootOf T₁) T₁ := pathOf T₁
      by_cases hmem : T₂ ∈ p1.1.support
      · have hnotmem : T₁ ∉ p2.1.support := by
          intro h1m
          let htake : G.Path (rootOf T₁) T₂ := ⟨p1.1.takeUntil T₂ hmem, p1.2.takeUntil hmem⟩
          have heq_p2 : htake = p2 := (hsub (rootOf T₁) T₂).elim htake p2
          rw [← heq_p2] at h1m
          have hcat : (p1.1.takeUntil T₂ hmem).append (p1.1.dropUntil T₂ hmem) = p1.1 :=
            p1.1.take_spec hmem
          have hnodup := p1.2.support_nodup
          rw [← hcat, SimpleGraph.Walk.support_append] at hnodup
          have hT1_in_tail : T₁ ∈ (p1.1.dropUntil T₂ hmem).support.tail := by
            have hmem_tail : ∀ {u v : V} (w : G.Walk u v), u ≠ v → v ∈ w.support.tail := by
              intro u v w huv
              cases w with
              | nil => exact absurd rfl huv
              | cons _ q =>
                simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
                exact q.end_mem_support
            exact hmem_tail (p1.1.dropUntil T₂ hmem) hTne.symm
          exact (List.disjoint_of_nodup_append hnodup) h1m hT1_in_tail
        let pcat : G.Path (rootOf T₁) T₁ := ⟨p2.1.concat hadj.symm, p2.2.concat hnotmem hadj.symm⟩
        have heq_p1 : p1 = pcat := (hsub (rootOf T₁) T₁).elim p1 pcat
        have hori1 : oriOf T₁ = step hadj.symm (oriOf T₂) := by
          change transport p1.1 0 = step hadj.symm (transport (pathOf T₂).1 0)
          rw [heq_p1]
          change transport (p2.1.concat hadj.symm) 0 = _
          rw [SimpleGraph.Walk.concat_eq_append, htransport_append, hp2_tr]
          rfl
        rw [hori1]
        have hc := hcompat_symm (hstep_compat hadj.symm (oriOf T₂))
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
      · let pcat : G.Path (rootOf T₁) T₂ := ⟨p1.1.concat hadj, p1.2.concat hmem hadj⟩
        have heq_p2 : p2 = pcat := (hsub (rootOf T₁) T₂).elim p2 pcat
        have hori2 : oriOf T₂ = step hadj (oriOf T₁) := by
          change transport (pathOf T₂).1 0 = step hadj (transport p1.1 0)
          rw [← hp2_tr, heq_p2]
          change transport (p1.1.concat hadj) 0 = _
          rw [SimpleGraph.Walk.concat_eq_append, htransport_append]
          rfl
        rw [hori2]
        have hc := hstep_compat hadj (oriOf T₁)
        exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · -- `T₁` and `T₂` are NOT adjacent: `LongSet T₁ ∩ LongSet T₂ = ∅`!
      have hdisj : ∀ a, a ∈ LongSet T₁ → a ∉ LongSet T₂ := fun a h1 h2 =>
        hadj ⟨hTne, a, h1, h2⟩
      have hw1 : wOri T₁ (oriOf T₁) ∈ LongSet T₁ := (hLong_ori T₁ _ _).mpr (Or.inl rfl)
      have hu1 : uOri T₁ (oriOf T₁) ∈ LongSet T₁ := (hLong_ori T₁ _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hnw2 : -(wOri T₂ (oriOf T₂)) ∈ LongSet T₂ := (hLong_ori T₂ _ _).mpr (Or.inr (Or.inl rfl))
      have hu2 : uOri T₂ (oriOf T₂) ∈ LongSet T₂ := (hLong_ori T₂ _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hnu2 : -(uOri T₂ (oriOf T₂)) ∈ LongSet T₂ := (hLong_ori T₂ _ _).mpr (Or.inr (Or.inr (Or.inr rfl)))
      refine ⟨fun h => hdisj _ hw1 (h ▸ hnw2),
              fun h => hdisj _ hw1 (h ▸ hu2),
              fun h => hdisj _ hw1 (h ▸ hnu2),
              fun h => hdisj _ hu1 (h ▸ hnu2)⟩

end RotationsPlanar.PartIIIGeometry
