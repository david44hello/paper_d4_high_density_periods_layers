-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions

/-!
# Section 8.4. Separating short lengths of rescaled lattices

The scale acts on the direct lattice. Orthogonal changes can include reflections,
and the layer offsets are free. Area ratios always use the actual layer bases.
-/

@[expose] public section
noncomputable section

namespace Layers
open FourierGaps Real
open scoped InnerProductSpace Classical

/-- Positive uniform scaling of a reference lattice followed by an arbitrary
orthogonal map. The recorded layer basis need not be the transformed basis. -/
def ScaledCopy (b c : Frame2) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Congruent (r • b) c

/-- The three reduced squared lengths, with repetitions removed. -/
def ReducedBasis2.squares {L : Set E2} (R : ReducedBasis2 L) : Set ℝ :=
  {‖R.v‖ ^ 2, ‖R.w‖ ^ 2, ‖R.v - R.w‖ ^ 2}

variable {X : Config}

/-- Distinct cell areas must avoid the ratios of distinct reference values. -/
def AvoidsAreaRatios (D : PlanarLayerDecomp X) (S : Set ℝ) : Prop :=
  ∀ i j, area2 (D.basis i) ≠ area2 (D.basis j) →
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → area2 (D.basis i) / area2 (D.basis j) ≠ x / y

theorem exists_reduced_dual (b : Frame2) (hb : LinearIndependent ℝ b) :
    ∃ R : ReducedBasis2 (DualLattice2 b), area2 ![R.v, R.w] = (area2 b)⁻¹ := by
  obtain ⟨hd, hgen, ha, _⟩ := dualBasis2_spec b hb
  rw [← hgen, ← ha]
  exact exists_reduced_basis _ hd

/-! ## Area and label transport -/

private lemma det2_multiple {b c : Frame2} (h : Lattice2 b = Lattice2 c) :
    ∃ m : ℤ, det2 b = (m : ℝ) * det2 c := by
  have h0 : b 0 ∈ Lattice2 c := by rw [← h]; exact ⟨![1, 0], by simp [shift2]⟩
  have h1 : b 1 ∈ Lattice2 c := by rw [← h]; exact ⟨![0, 1], by simp [shift2]⟩
  obtain ⟨p, hp⟩ := h0
  obtain ⟨q, hq⟩ := h1
  refine ⟨p 0 * q 1 - p 1 * q 0, ?_⟩
  change det2 ![b 0, b 1] = _
  rw [← hp, ← hq]
  exact det2_unimodular c _ _ _ _

theorem area2_eq_of_lattice_eq {b c : Frame2} (h : Lattice2 b = Lattice2 c) :
    area2 b = area2 c := by
  obtain ⟨m, hm⟩ := det2_multiple h
  obtain ⟨n, hn⟩ := det2_multiple h.symm
  by_cases hb : det2 b = 0
  · simp [area2, hn, hb]
  have hmn : (m : ℝ) * n = 1 := by
    apply mul_right_cancel₀ hb
    rw [mul_assoc, ← hn, ← hm, one_mul]
  have hmn' : m * n = 1 := by exact_mod_cast hmn
  rw [area2, area2, hm, abs_mul]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn' with h | h <;> simp [h]

theorem area2_smul (r : ℝ) (b : Frame2) : area2 (r • b) = r ^ 2 * area2 b := by
  have hd : det2 (r • b) = r ^ 2 * det2 b := by simp [det2]; ring
  rw [area2, area2, hd, abs_mul, abs_of_nonneg (sq_nonneg r)]

private lemma lattice2_isometry (U : E2 ≃ₗᵢ[ℝ] E2) (b : Frame2) :
    Lattice2 (fun i => U (b i)) = U '' Lattice2 b := by
  rw [Lattice2, Lattice2, ← Set.range_comp]
  congr 1
  funext n
  simp [shift2]

theorem Congruent.area_eq {b c : Frame2} (h : Congruent b c) : area2 b = area2 c := by
  obtain ⟨U, hU⟩ := h
  rw [← lattice2_isometry] at hU
  rw [area2_eq_of_lattice_eq hU, area2, area2, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
  change √(det2 ![b 0, b 1] ^ 2) = √(det2 ![U (b 0), U (b 1)] ^ 2)
  rw [det2_sq_eq, det2_sq_eq, U.norm_map, U.norm_map, U.inner_map_map]

theorem Congruent.hasSq {b c : Frame2} (h : Congruent b c) {x : ℝ} (hx : HasSq b x) :
    HasSq c x := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨a, ⟨ha, ha0⟩, rfl⟩ := hx
  refine ⟨U a, ⟨?_, by simpa using ha0⟩, by rw [U.norm_map]⟩
  intro n
  have hn : shift2 c n ∈ Lattice2 c := ⟨n, rfl⟩
  rw [hU] at hn
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hn
  rw [← hm, U.inner_map_map]
  exact ha m

private lemma shift2_smul (r : ℝ) (b : Frame2) (n : Fin 2 → ℤ) :
    shift2 (r • b) n = r • shift2 b n := by
  simp only [shift2, Pi.smul_apply, smul_add]
  rw [smul_comm (n 0 : ℝ) r, smul_comm (n 1 : ℝ) r]

theorem dualLattice2_smul {r : ℝ} (hr : 0 < r) (b : Frame2) :
    DualLattice2 (r • b) = (fun a => r⁻¹ • a) '' DualLattice2 b := by
  have iff_mem (a : E2) : a ∈ DualLattice2 (r • b) ↔ r • a ∈ DualLattice2 b := by
    simp only [DualLattice2, Set.mem_ofPred_eq, shift2_smul, real_inner_smul_left,
      real_inner_smul_right]
  ext a
  rw [iff_mem]
  constructor
  · exact fun ha => ⟨r • a, ha, inv_smul_smul₀ hr.ne' a⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [smul_inv_smul₀ hr.ne']

/-! ## The reduced list at an arbitrary scale -/

private lemma smul_pair (r : ℝ) (v w : E2) :
    ![r • v, r • w] = r • ![v, w] := by
  funext i
  fin_cases i <;> rfl

private lemma indep_smul {r : ℝ} (hr : 0 < r) {b : Frame2} (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (r • b) := by
  apply indep_of_det2_ne_zero
  apply abs_pos.mp
  change 0 < area2 (r • b)
  rw [area2_smul]
  exact mul_pos (sq_pos_of_pos hr) (abs_pos.mpr (det2_ne_zero_of_indep hb))

/-- The reduced reciprocal basis scales inversely to the direct basis. -/
def ReducedBasis2.rescale {b : Frame2} (R : ReducedBasis2 (DualLattice2 b))
    {r : ℝ} (hr : 0 < r) : ReducedBasis2 (DualLattice2 (r • b)) where
  v := r⁻¹ • R.v
  w := r⁻¹ • R.w
  indep := by rw [smul_pair]; exact indep_smul (inv_pos.mpr hr) R.indep
  gen := by
    rw [smul_pair, dualLattice2_smul hr]
    refine Eq.trans ?_ (congrArg (Set.image (fun a : E2 => r⁻¹ • a)) R.gen)
    rw [Lattice2, Lattice2, ← Set.range_comp]
    congr 1
    funext n
    exact shift2_smul _ _ _
  v_pos := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact mul_pos (inv_pos.mpr hr) R.v_pos
  le_vw := by
    rw [norm_smul, norm_smul, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left R.le_vw (sq_nonneg _)
  inner_nonneg := by
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg (inv_pos.mpr hr).le (mul_nonneg (inv_pos.mpr hr).le R.inner_nonneg)
  inner_le_half := by
    rw [real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hr).le]
    linarith only [mul_le_mul_of_nonneg_left R.inner_le_half (sq_nonneg r⁻¹)]

theorem ReducedBasis2.hasSq_v {b : Frame2} (R : ReducedBasis2 (DualLattice2 b)) :
    HasSq b (‖R.v‖ ^ 2) :=
  ⟨R.v, ⟨R.gen.subset ⟨![1, 0], by simp [shift2]⟩, norm_pos_iff.mp R.v_pos⟩, rfl⟩

theorem ReducedBasis2.short_mem_squares {b : Frame2} (R : ReducedBasis2 (DualLattice2 b))
    (hlow : 1 / 2 < ‖R.v‖ ^ 2) {x : ℝ} (hx : HasSq b x) (hlt : x < 1) :
    x ∈ R.squares := by
  obtain ⟨a, ⟨ha, ha0⟩, rfl⟩ := hx
  have ha1 : ‖a‖ < 1 := by nlinarith
  rcases short_vectors_in_reduced R hlow ha ha0 ha1 with h|h|h|h|h|h <;>
    rw [h] <;> simp [squares, norm_sub_rev R.w R.v]

theorem ReducedBasis2.half_lt {b : Frame2} (R : ReducedBasis2 (DualLattice2 b))
    (hlow : 1 / 2 < ‖R.v‖ ^ 2) {x : ℝ} (hx : HasSq b x) : 1 / 2 < x := by
  by_contra! h
  have hmem := R.short_mem_squares hlow hx (by linarith)
  have hw : ‖R.w‖ ^ 2 ≤ ‖R.v - R.w‖ ^ 2 := by
    rw [norm_sub_sq_real]
    linarith [R.inner_le_half]
  simp only [squares, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with he|he|he <;> linarith [R.le_vw]

/-- If a copy has no label of squared length at most one half, multiplying
any short squared length by the area factor recovers a reference value. -/
theorem ReducedBasis2.scaled_short_mem {b c : Frame2} (R : ReducedBasis2 (DualLattice2 b))
    {r : ℝ} (hr : 0 < r) (hc : Congruent (r • b) c)
    (hmin : ∀ y, HasSq c y → 1 / 2 < y) {x : ℝ} (hx : HasSq c x) (hlt : x < 1) :
    r ^ 2 * x ∈ R.squares := by
  have hlow := hmin _ (hc.hasSq (R.rescale hr).hasSq_v)
  have h := (R.rescale hr).short_mem_squares hlow (hc.symm.hasSq hx) hlt
  have hnorm (a : E2) : r ^ 2 * ‖r⁻¹ • a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  simp only [squares, Set.mem_insert_iff, Set.mem_singleton_iff, rescale, ← smul_sub] at h ⊢
  rcases h with h | h | h <;> rw [h, hnorm] <;> simp

/-- Section 8.4. Once labels of squared length at most one half are excluded,
a common short length at unequal areas forces the area ratio to equal the
ratio of two distinct entries of the reduced list. No area bound is needed. -/
theorem separate_or_short_of_scaled (D : PlanarLayerDecomp X) {b : Frame2}
    (hb : LinearIndependent ℝ b) (R : ReducedBasis2 (DualLattice2 b))
    (hcopy : ∀ i, ScaledCopy b (D.basis i)) (havoid : AvoidsAreaRatios D R.squares) :
    Separate D ∨ Short D := by
  by_cases hshort : Short D
  · exact Or.inr hshort
  have hmin (i : D.Layer) (x : ℝ) (h : HasSq (D.basis i) x) : 1 / 2 < x :=
    lt_of_not_ge fun hle => hshort ⟨i, x, h, hle⟩
  left
  intro i j x hi hj hx hlt
  obtain ⟨r, hr, hri⟩ := hcopy i
  obtain ⟨s, hs, hsj⟩ := hcopy j
  have hx0 : 0 < x := by linarith
  have hb0 : 0 < area2 b := abs_pos.mpr (det2_ne_zero_of_indep hb)
  have he : r = s := by
    by_contra hne
    have hsq : r ^ 2 ≠ s ^ 2 := fun h => hne ((sq_eq_sq₀ hr.le hs.le).mp h)
    have ha : area2 (D.basis i) ≠ area2 (D.basis j) := by
      rw [← hri.area_eq, ← hsj.area_eq, area2_smul, area2_smul]
      exact fun h => hsq (mul_right_cancel₀ hb0.ne' h)
    apply havoid i j ha _ (R.scaled_short_mem hr hri (hmin i) hi hlt)
      _ (R.scaled_short_mem hs hsj (hmin j) hj hlt) (fun h => hsq (mul_right_cancel₀ hx0.ne' h))
    rw [← hri.area_eq, ← hsj.area_eq, area2_smul, area2_smul]
    field_simp
  subst s
  exact hri.symm.trans hsj

/-! ## Triangular layers -/

/-- A triangular lattice admits two equal-length generators meeting at 60 degrees. -/
def Triangular (b : Frame2) : Prop :=
  ∃ c : Frame2, LinearIndependent ℝ c ∧ Lattice2 c = Lattice2 b ∧
    ‖c 0‖ = ‖c 1‖ ∧ ⟪c 0, c 1⟫_ℝ = ‖c 0‖ ^ 2 / 2

/-- The unit-side equilateral triangle with its first vertex at the origin. -/
def triangularBasis : Frame2 :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, √3 / 2]]

theorem triangularBasis_area : area2 triangularBasis = √3 / 2 := by
  simp [area2, det2, triangularBasis, abs_of_nonneg (show (0 : ℝ) ≤ √3 / 2 by positivity)]

theorem triangularBasis_indep : LinearIndependent ℝ triangularBasis := by
  apply indep_of_det2_ne_zero
  apply abs_pos.mp
  change 0 < area2 triangularBasis
  rw [triangularBasis_area]
  positivity

private lemma triangularBasis_gram (i j : Fin 2) :
    ⟪triangularBasis i, triangularBasis j⟫_ℝ = if i = j then 1 else 1 / 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    norm_num [triangularBasis, dotProduct, Fin.sum_univ_two, div_mul_div_comm]

/-- Equal Gram matrices give congruent lattices, with no orientation constraint. -/
theorem Congruent.of_gram {b c : Frame2} (hb : LinearIndependent ℝ b)
    (hg : ∀ i j, ⟪c i, c j⟫_ℝ = ⟪b i, b j⟫_ℝ) : Congruent b c := by
  let B : Module.Basis (Fin 2) ℝ E2 :=
    basisOfLinearIndependentOfCardEqFinrank hb (by simp [finrank_euclideanSpace])
  let T := B.constr ℝ c
  have hB (i : Fin 2) : B i = b i := by simp [B]
  have hT (i : Fin 2) : T (b i) = c i := by
    rw [← hB i]
    exact B.constr_basis ℝ c i
  have hinner (x y : E2) : ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← B.sum_repr x, ← B.sum_repr y]
    simp only [hB, map_sum, map_smul, hT, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hg]
  have hnorm (x : E2) : ‖T x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
  let U : E2 ≃ₗᵢ[ℝ] E2 := (⟨T, hnorm⟩ : E2 →ₗᵢ[ℝ] E2).toLinearIsometryEquiv rfl
  refine ⟨U, ?_⟩
  rw [← lattice2_isometry]
  exact congrArg Lattice2 (funext fun i => (hT i).symm)

/-- The generating-pair definition is equivalent to arbitrary positive scales
and orthogonal images of the usual unit-side lattice. -/
theorem triangular_iff_scaledCopy {b : Frame2} : Triangular b ↔ ScaledCopy triangularBasis b := by
  constructor
  · rintro ⟨c, hc, hgen, hlen, hip⟩
    have hr := norm_pos_iff.mpr (hc.ne_zero 0)
    have hcon : Congruent (‖c 0‖ • triangularBasis) c := by
      apply Congruent.of_gram (indep_smul hr triangularBasis_indep)
      intro i j
      have hrev := (real_inner_comm (c 0) (c 1)).trans hip
      simp only [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, triangularBasis_gram]
      fin_cases i <;> fin_cases j <;> simp [hip, hrev, ← hlen] <;> ring
    obtain ⟨U, hU⟩ := hcon
    exact ⟨_, hr, U, hgen.symm.trans hU⟩
  · rintro ⟨r, hr, U, hU⟩
    let c : Frame2 := fun i => U ((r • triangularBasis) i)
    have hg (i j : Fin 2) : ⟪c i, c j⟫_ℝ = if i = j then r ^ 2 else r ^ 2 / 2 := by
      simp only [c, U.inner_map_map, Pi.smul_apply, real_inner_smul_left,
        real_inner_smul_right, triangularBasis_gram]
      split <;> ring
    have hnorm (i : Fin 2) : ‖c i‖ ^ 2 = r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hg, ite_eq_left rfl]
    refine ⟨c, ?_, (lattice2_isometry U _).trans hU.symm,
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((hnorm 0).trans (hnorm 1).symm), ?_⟩
    · exact (indep_smul hr triangularBasis_indep).map' U.toLinearEquiv.toLinearMap
        (LinearMap.ker_eq_bot.mpr U.injective)
    · rw [hg, hnorm, ite_eq_right zero_ne_one]

/-- Negating the second reciprocal generator gives another equilateral pair,
with all three squared lengths equal to four thirds. -/
theorem triangularBasis_reduced :
    ∃ R : ReducedBasis2 (DualLattice2 triangularBasis), R.squares = {4 / 3} := by
  let d := dualBasis2 triangularBasis
  obtain ⟨hd, hgen, _⟩ := dualBasis2_spec triangularBasis triangularBasis_indep
  have hflip : Lattice2 ![d 0, -d 1] = Lattice2 d := by
    simpa using lattice2_unimodular d 1 0 0 (-1) (by norm_num)
  have hi : LinearIndependent ℝ ![d 0, -d 1] := by
    apply indep_of_det2_ne_zero
    have he : det2 ![d 0, -d 1] = -det2 d := by simp [det2]; ring
    rw [he]
    exact neg_ne_zero.mpr (det2_ne_zero_of_indep hd)
  have hv : ‖d 0‖ ^ 2 = 4 / 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    norm_num [d, dualBasis2, triangularBasis, det2, Fin.sum_univ_two, div_pow]
  have hw : ‖-d 1‖ ^ 2 = 4 / 3 := by
    rw [norm_neg, EuclideanSpace.norm_sq_eq]
    norm_num [d, dualBasis2, triangularBasis, det2, Fin.sum_univ_two, div_pow]
  have hip : ⟪d 0, -d 1⟫_ℝ = 2 / 3 := by
    rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [d, dualBasis2, triangularBasis, det2, dotProduct, Fin.sum_univ_two,
      div_mul_div_comm]
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hsub : ‖d 0 - -d 1‖ ^ 2 = 4 / 3 := by
    rw [norm_sub_sq_real, hv, hw, hip]
    norm_num
  refine ⟨⟨d 0, -d 1, hi, hflip.trans hgen, norm_pos_iff.mpr (hd.ne_zero 0),
    (hv.trans hw.symm).le, by rw [hip]; norm_num, by rw [hip, hv]; norm_num⟩, ?_⟩
  simp only [ReducedBasis2.squares, hv, hw, hsub]
  simp

/-- Section 8.4 for mixtures of triangular layers. Each scale and each
orientation is independent, with no ratio hypothesis. -/
theorem separate_or_short_of_triangular (D : PlanarLayerDecomp X)
    (ht : ∀ i, Triangular (D.basis i)) : Separate D ∨ Short D := by
  obtain ⟨R, hR⟩ := triangularBasis_reduced
  apply separate_or_short_of_scaled D triangularBasis_indep R
    (fun i => triangular_iff_scaledCopy.mp (ht i))
  rw [hR]
  intro i j _ x hx y hy hxy
  simp only [Set.mem_singleton_iff] at hx hy
  exact (hxy (hx.trans hy.symm)).elim

/-- Within the area bound of Section 8, every nonzero reciprocal vector
of a triangular lattice has squared length strictly above one half. -/
theorem Triangular.half_lt {b : Frame2} (ht : Triangular b) (ha : area2 b ≤ 2)
    {x : ℝ} (hx : HasSq b x) : 1 / 2 < x := by
  obtain ⟨r, hr, hc⟩ := triangular_iff_scaledCopy.mp ht
  obtain ⟨R, hR⟩ := triangularBasis_reduced
  have hv : ‖R.v‖ ^ 2 ∈ R.squares := by simp [ReducedBasis2.squares]
  rw [hR, Set.mem_singleton_iff] at hv
  rw [← hc.area_eq, area2_smul, triangularBasis_area] at ha
  have hroot : 3 / 2 < √3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  apply (R.rescale hr).half_lt _ (hc.symm.hasSq hx)
  change 1 / 2 < ‖r⁻¹ • R.v‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hv, inv_pow, inv_mul_eq_div,
    lt_div_iff₀ (sq_pos_of_pos hr)]
  linarith [mul_lt_mul_of_pos_left hroot (sq_pos_of_pos hr)]

/-- For triangular layers of areas at most two, separation holds directly. -/
theorem separate_of_triangular (D : PlanarLayerDecomp X) (ha : Areas D 2)
    (ht : ∀ i, Triangular (D.basis i)) : Separate D := by
  apply (separate_or_short_of_triangular D ht).resolve_right
  rintro ⟨i, x, hx, hle⟩
  exact ((ht i).half_lt (ha i) hx).not_ge hle

end Layers
