-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Foundation
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical

lemma det2_ne_zero_of_indep {b : Frame2} (hb : LinearIndependent ℝ b) : det2 b ≠ 0 := by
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

lemma indep_of_det2_ne_zero {b : Frame2} (hdet : det2 b ≠ 0) : LinearIndependent ℝ b := by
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

lemma det2_sq_eq (v w : E2) :
    (det2 ![v, w]) ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 := by
  simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  ring

lemma det2_unimodular (b : Frame2) (p q r s : ℤ) :
    det2 ![(p : ℝ) • b 0 + (q : ℝ) • b 1, (r : ℝ) • b 0 + (s : ℝ) • b 1] =
      ((p * s - q * r : ℤ) : ℝ) * det2 b := by
  simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Int.cast_sub, Int.cast_mul]
  ring

lemma lattice2_unimodular (b : Frame2) (p q r s : ℤ)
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

lemma lattice2_finite_closedBall (b : Frame2) (hb : LinearIndependent ℝ b) (R : ℝ) :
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

/-- Assume `u > 0` and a reduced basis of area `1 / (2u)`, as for the reciprocal
of a lattice of area `2u`. With `x = ‖v‖²`, `y = ‖w‖²` and `z = ‖v - w‖²`, we have
`x ≤ y ≤ z ≤ x + y` and `u⁻² = 4xy - (x + y - z)²`. -/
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

/-- Short vector list (Z Part III). If `‖v‖² > 1/2`, every vector `a ∈ L` with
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

/-- Rectangular layer corollary helper (Z Theorem 2). If `b` is an orthogonal basis
and `0 < s ≤ max ‖b 0‖ ‖b 1‖`, then `DualLattice2 b` has a nonzero vector of norm `≤ 1/s`. -/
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

/-- Explicit reciprocal (dual) basis of a linearly independent `b : Frame2` in `ℝ²`. -/
def dualBasis2 (b : Frame2) : Frame2 :=
  let d := det2 b
  ![WithLp.toLp 2 ![b 1 1 / d, -b 1 0 / d],
    WithLp.toLp 2 ![-b 0 1 / d, b 0 0 / d]]

/-- `dualBasis2 b` generates `DualLattice2 b` and has area `(area2 b)⁻¹`. -/
theorem dualBasis2_spec (b : Frame2) (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (dualBasis2 b) ∧
    Lattice2 (dualBasis2 b) = DualLattice2 b ∧
    area2 (dualBasis2 b) = (area2 b)⁻¹ ∧
    (∀ i j : Fin 2, ⟪dualBasis2 b i, b j⟫_ℝ = if i = j then 1 else 0) := by
  have hd := det2_ne_zero_of_indep hb
  have hbiorth : ∀ i j : Fin 2, ⟪dualBasis2 b i, b j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change b 0 0 * (b 1 1 / det2 b) + b 0 1 * (-b 1 0 / det2 b) = 1
      field_simp [hd]
      unfold det2
      ring
    · rw [ite_eq_right (by decide)]
      change b 1 0 * (b 1 1 / det2 b) + b 1 1 * (-b 1 0 / det2 b) = 0
      ring
    · rw [ite_eq_right (by decide)]
      change b 0 0 * (-b 0 1 / det2 b) + b 0 1 * (b 0 0 / det2 b) = 0
      ring
    · change b 1 0 * (-b 0 1 / det2 b) + b 1 1 * (b 0 0 / det2 b) = 1
      field_simp [hd]
      unfold det2
      ring
  have harea : area2 (dualBasis2 b) = (area2 b)⁻¹ := by
    have hdet_dual : det2 (dualBasis2 b) = (det2 b)⁻¹ := by
      simp only [det2, dualBasis2, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      dsimp [det2] at hd ⊢
      field_simp [hd]
    rw [area2, area2, hdet_dual, abs_inv]
  have hindep : LinearIndependent ℝ (dualBasis2 b) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hinner := congrArg (fun v : E2 => ⟪v, b i⟫_ℝ) hg
    simp only [sum_inner, inner_smul_left, conj_trivial, hbiorth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_zero_left] at hinner
    exact hinner
  have hlat : Lattice2 (dualBasis2 b) = DualLattice2 b := by
    ext a; constructor
    · rintro ⟨m, rfl⟩ n
      refine ⟨m 0 * n 0 + m 1 * n 1, ?_⟩
      simp only [shift2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hbiorth, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
        add_zero, zero_add, Int.cast_add, Int.cast_mul]
      ring
    · intro ha
      obtain ⟨m0, hm0⟩ := ha ![1, 0]
      obtain ⟨m1, hm1⟩ := ha ![0, 1]
      simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
        one_smul, zero_smul, add_zero, zero_add] at hm0 hm1
      refine ⟨![m0, m1], ?_⟩
      have h0 : ⟪shift2 (dualBasis2 b) ![m0, m1] - a, b 0⟫_ℝ = 0 := by
        rw [inner_sub_left, hm0]
        simp only [shift2, inner_add_left, inner_smul_left, conj_trivial, hbiorth,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
          add_zero, sub_self]
      have h1 : ⟪shift2 (dualBasis2 b) ![m0, m1] - a, b 1⟫_ℝ = 0 := by
        rw [inner_sub_left, hm1]
        simp only [shift2, inner_add_left, inner_smul_left, conj_trivial, hbiorth,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
          zero_add, sub_self]
      set d := shift2 (dualBasis2 b) ![m0, m1] - a
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two] at h0 h1
      have hd0 : d 0 * det2 b = 0 := by
        dsimp [det2]; linear_combination b 1 1 * h0 - b 0 1 * h1
      have hd1 : d 1 * det2 b = 0 := by
        dsimp [det2]; linear_combination -b 1 0 * h0 + b 0 0 * h1
      have hz : d = 0 := by
        ext j; fin_cases j
        · exact (mul_eq_zero.mp hd0).resolve_right hd
        · exact (mul_eq_zero.mp hd1).resolve_right hd
      exact sub_eq_zero.mp hz
  exact ⟨hindep, hlat, harea, hbiorth⟩


end Layers
