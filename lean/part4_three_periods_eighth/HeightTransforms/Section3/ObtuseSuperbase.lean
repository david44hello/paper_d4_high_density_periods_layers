-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Defs
public import HeightTransforms.Section3.CertSound
public import FourierGaps.Reciprocal

/-!
# Section 3.2: Obtuse superbase, conorms, and 16-tree determinant

For `√6 ≤ u ≤ √8` and shortest nonzero reciprocal vector length `b ≥ 0.53`:
1. Selling reduction produces four vectors `v₀, v₁, v₂, v₃ ∈ spectrum3 v b`
   summing to `0`, any three forming a `ℤ`-basis of `spectrum3 v b`, with all
   pairwise inner products nonpositive (`x_{ij} = -⟨vᵢ, vⱼ⟩ ≥ 0`).
2. `‖∑ cᵢ vᵢ‖² = ∑_{i < j} x_{ij} (cᵢ - cⱼ)²`, and the 16-tree determinant
   satisfies `det6R x = 1 / (4 u²)` by Cauchy–Binet.
3. Relabeling puts `x₀₁` largest and `x₀₂ ≥ x₀₃, x₁₂, x₁₃`; cut lower bounds
   `≥ 0.2809` then force `x_{ij} < 0.73`, so `ValidConorm u x` holds, and
   `ConormTriangle u x` implies `TriangleCriterion u (spectrum3 v b) b`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section3

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Real
open scoped InnerProductSpace Matrix Classical

private lemma shift_eq_sum (c : Frame) (m : Fin 3 → ℤ) :
    shift c m = ∑ i : Fin 3, (m i : ℝ) • c i := by
  simp [shift, Int.cast_smul_eq_zsmul, add_assoc]

private lemma mem_range_shift_self (c : Frame) (i : Fin 3) : c i ∈ Set.range (shift c) := by
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  rw [shift_eq_sum]
  fin_cases i <;> simp [Fin.sum_univ_three]

private lemma add_mem_range_shift {c : Frame} {x y : E4}
    (hx : x ∈ Set.range (shift c)) (hy : y ∈ Set.range (shift c)) :
    x + y ∈ Set.range (shift c) := by
  rcases hx with ⟨m, rfl⟩
  rcases hy with ⟨n, rfl⟩
  refine ⟨m + n, ?_⟩
  simp [shift_eq_sum, add_smul, Finset.sum_add_distrib]

private lemma neg_mem_range_shift {c : Frame} {x : E4}
    (hx : x ∈ Set.range (shift c)) : -x ∈ Set.range (shift c) := by
  rcases hx with ⟨m, rfl⟩
  refine ⟨-m, ?_⟩
  simp [shift_eq_sum, neg_smul, Finset.sum_neg_distrib]

private lemma zsmul_mem_range_shift {c : Frame} {x : E4}
    (hx : x ∈ Set.range (shift c)) (k : ℤ) :
    (k : ℝ) • x ∈ Set.range (shift c) := by
  rcases hx with ⟨m, rfl⟩
  refine ⟨fun i => k * m i, ?_⟩
  simp [shift_eq_sum, mul_smul, Finset.smul_sum]

private lemma range_shift_le_iff {c d : Frame} :
    Set.range (shift c) ⊆ Set.range (shift d) ↔ ∀ i : Fin 3, c i ∈ Set.range (shift d) := by
  refine ⟨fun h i => h (mem_range_shift_self c i), fun h y hy => ?_⟩
  rcases hy with ⟨m, rfl⟩
  rw [shift_eq_sum, Fin.sum_univ_three]
  exact add_mem_range_shift
    (add_mem_range_shift (zsmul_mem_range_shift (h 0) (m 0)) (zsmul_mem_range_shift (h 1) (m 1)))
    (zsmul_mem_range_shift (h 2) (m 2))

private lemma w_mem_range_shift_of_sum_zero (u : Fin 4 → E4) (hu : ∑ r : Fin 4, u r = 0) :
    ∀ r : Fin 4, u r ∈ Set.range (shift (fun s : Fin 3 => u s.castSucc)) := by
  let c : Frame := fun s : Fin 3 => u s.castSucc
  have h0 : u 0 ∈ Set.range (shift c) := mem_range_shift_self c 0
  have h1 : u 1 ∈ Set.range (shift c) := mem_range_shift_self c 1
  have h2 : u 2 ∈ Set.range (shift c) := mem_range_shift_self c 2
  have h3_eq : u 3 = -(c 0 + c 1 + c 2) := by
    have h := hu
    rw [Fin.sum_univ_four] at h
    change c 0 + c 1 + c 2 + u 3 = 0 at h
    calc u 3 = (c 0 + c 1 + c 2 + u 3) - (c 0 + c 1 + c 2) := by abel
      _ = -(c 0 + c 1 + c 2) := by rw [h, zero_sub]
  have h3 : u 3 ∈ Set.range (shift c) := by
    rw [h3_eq]
    exact neg_mem_range_shift (add_mem_range_shift (add_mem_range_shift h0 h1) h2)
  intro r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma covol_sq_eq_gram_det {c : Frame} (hc : LinearIndependent ℝ c) :
    covol c ^ 2 = (Matrix.of fun i j : Fin 3 => ⟪c i, c j⟫_ℝ).det := by
  rw [LayerFrame.gram_formula hc, Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  rw [real_inner_self_eq_norm_sq (c 0), real_inner_self_eq_norm_sq (c 1),
      real_inner_self_eq_norm_sq (c 2),
      real_inner_comm (c 0) (c 1), real_inner_comm (c 0) (c 2), real_inner_comm (c 1) (c 2)]
  ring

private lemma frame_equiv_of_range_shift_eq {c c' : Frame}
    (hc : LinearIndependent ℝ c) (hEq : Set.range (shift c') = Set.range (shift c)) :
    LinearIndependent ℝ c' ∧ covol c' ^ 2 = covol c ^ 2 := by
  have hc_mem : ∀ i : Fin 3, c i ∈ Set.range (shift c') :=
    fun i => hEq.symm ▸ mem_range_shift_self c i
  have hc'_mem : ∀ j : Fin 3, c' j ∈ Set.range (shift c) :=
    fun j => hEq ▸ mem_range_shift_self c' j
  choose M hM using hc_mem
  choose N hN using hc'_mem
  let MZ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of M
  let NZ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of N
  let A : Matrix (Fin 3) (Fin 3) ℝ := MZ.map (fun z : ℤ => (z : ℝ))
  let B : Matrix (Fin 3) (Fin 3) ℝ := NZ.map (fun z : ℤ => (z : ℝ))
  have hA_eq : ∀ i : Fin 3, c i = ∑ j : Fin 3, A i j • c' j := by
    intro i
    simpa only [shift_eq_sum, A, MZ, Matrix.map_apply, Matrix.of_apply] using (hM i).symm
  have hB_eq : ∀ j : Fin 3, c' j = ∑ k : Fin 3, B j k • c k := by
    intro j
    simpa only [shift_eq_sum, B, NZ, Matrix.map_apply, Matrix.of_apply] using (hN j).symm
  have hAB : A * B = 1 := by
    refine Matrix.ext fun i k => ?_
    have lhs_eq : (A * B) i 0 • c 0 + (A * B) i 1 • c 1 + (A * B) i 2 • c 2 = c i := by
      calc (A * B) i 0 • c 0 + (A * B) i 1 • c 1 + (A * B) i 2 • c 2
          = A i 0 • (B 0 0 • c 0 + B 0 1 • c 1 + B 0 2 • c 2) +
            A i 1 • (B 1 0 • c 0 + B 1 1 • c 1 + B 1 2 • c 2) +
            A i 2 • (B 2 0 • c 0 + B 2 1 • c 1 + B 2 2 • c 2) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_three, add_smul, smul_add, mul_smul]
            abel
        _ = ∑ j : Fin 3, A i j • c' j := by
            rw [Fin.sum_univ_three, hB_eq 0, hB_eq 1, hB_eq 2,
                Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        _ = c i := (hA_eq i).symm
    have rhs_eq :
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 • c 0 +
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1 • c 1 +
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 • c 2 = c i := by
      fin_cases i <;> simp [Matrix.one_apply]
    have hdiff : ∑ s : Fin 3, ((A * B) i s - (1 : Matrix (Fin 3) (Fin 3) ℝ) i s) • c s = 0 := by
      rw [Fin.sum_univ_three]
      simp only [sub_smul]
      calc ((A * B) i 0 • c 0 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 • c 0) +
           ((A * B) i 1 • c 1 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1 • c 1) +
           ((A * B) i 2 • c 2 - (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 • c 2)
          = ((A * B) i 0 • c 0 + (A * B) i 1 • c 1 + (A * B) i 2 • c 2) -
            ((1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 • c 0 +
             (1 : Matrix (Fin 3) (Fin 3) ℝ) i 1 • c 1 +
             (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 • c 2) := by abel
        _ = 0 := by rw [lhs_eq, rhs_eq, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hc _ hdiff k)
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr fun h0 => by
    have hd := congr_arg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one, h0, mul_zero] at hd
    norm_num at hd
  have hBA : B * A = 1 := by
    calc B * A = B * A * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv B hBdet, Matrix.mul_one]
      _ = B * (A * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hAB, Matrix.mul_one, Matrix.mul_nonsing_inv B hBdet]
  have hc' : LinearIndependent ℝ c' := by
    rw [Fintype.linearIndependent_iff]
    intro r hr j
    have hrc : ∑ k : Fin 3, (∑ s : Fin 3, r s * B s k) • c k = 0 := by
      rw [Fin.sum_univ_three]
      calc (∑ s : Fin 3, r s * B s 0) • c 0 +
           (∑ s : Fin 3, r s * B s 1) • c 1 +
           (∑ s : Fin 3, r s * B s 2) • c 2
          = r 0 • (B 0 0 • c 0 + B 0 1 • c 1 + B 0 2 • c 2) +
            r 1 • (B 1 0 • c 0 + B 1 1 • c 1 + B 1 2 • c 2) +
            r 2 • (B 2 0 • c 0 + B 2 1 • c 1 + B 2 2 • c 2) := by
            simp only [Fin.sum_univ_three, add_smul, smul_add, mul_smul]
            abel
        _ = ∑ s : Fin 3, r s • c' s := by
            rw [Fin.sum_univ_three, hB_eq 0, hB_eq 1, hB_eq 2,
                Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        _ = 0 := hr
    have hzero : ∀ k : Fin 3, ∑ s : Fin 3, r s * B s k = 0 :=
      Fintype.linearIndependent_iff.mp hc _ hrc
    have hsumA : ∑ k : Fin 3, (∑ s : Fin 3, r s * B s k) * A k j = 0 := by
      simp [hzero]
    have hrij : ∑ k : Fin 3, (∑ s : Fin 3, r s * B s k) * A k j = r j := by
      calc ∑ k : Fin 3, (∑ s : Fin 3, r s * B s k) * A k j
          = r 0 * (B * A) 0 j + r 1 * (B * A) 1 j + r 2 * (B * A) 2 j := by
            simp only [Matrix.mul_apply, Fin.sum_univ_three]
            ring
        _ = r 0 * (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j +
            r 1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j +
            r 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 j := by rw [hBA]
        _ = r j := by fin_cases j <;> simp [Matrix.one_apply]
    linarith
  have hMN : MZ * NZ = 1 := by
    refine Matrix.ext fun i k => ?_
    have hik := congr_fun (congr_fun hAB i) k
    simp only [A, B, MZ, NZ, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.one_apply] at hik ⊢
    split_ifs at hik ⊢
    · exact_mod_cast hik
    · exact_mod_cast hik
  have hdetMN : MZ.det * NZ.det = 1 := by
    rw [← Matrix.det_mul, hMN, Matrix.det_one]
  have hBdet_sq : B.det ^ 2 = 1 := by
    have hcast : B.det = (NZ.det : ℝ) := (Int.cast_det NZ).symm
    rw [hcast]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdetMN with ⟨_, hN1⟩ | ⟨_, hN1⟩ <;>
      simp [hN1]
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 => ⟪c i, c j⟫_ℝ
  let G' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 => ⟪c' i, c' j⟫_ℝ
  have hG' : G' = B * G * Bᵀ := by
    refine Matrix.ext fun i j => ?_
    simp only [G', G, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hB_eq, Fin.sum_univ_three, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hcov : covol c' ^ 2 = covol c ^ 2 := by
    rw [covol_sq_eq_gram_det hc', covol_sq_eq_gram_det hc]
    change G'.det = G.det
    rw [hG', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc B.det * G.det * B.det = (B.det ^ 2) * G.det := by ring
      _ = G.det := by rw [hBdet_sq, one_mul]
  exact ⟨hc', hcov⟩

private lemma reciprocal_linearIndependent {v : E4} {b : Frame} (hn : NormalFrame v b) :
    LinearIndependent ℝ (reciprocal v b) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr j
  have h := congr_arg (fun z => ⟪z, b j⟫_ℝ) hr
  simp only [sum_inner, real_inner_smul_left, NormalFrame.reciprocal_inner hn,
    inner_zero_left] at h
  fin_cases j <;> simpa [Fin.sum_univ_three] using h

private def IsSuperbase (v : E4) (b : Frame) (w : Fin 4 → E4) : Prop :=
  (∀ i, w i ∈ spectrum3 v b) ∧
  (∑ i : Fin 4, w i = 0) ∧
  LinearIndependent ℝ (fun i : Fin 3 => w i.castSucc) ∧
  (spectrum3 v b = Set.range (shift (fun i : Fin 3 => w i.castSucc)))

private def sellStep (i j : Fin 4) (w : Fin 4 → E4) : Fin 4 → E4 :=
  fun r => if r = i then -w i else if r = j then w j else w r + w i

private lemma sellStep_inv (i j : Fin 4) (w : Fin 4 → E4) :
    sellStep i j (sellStep i j w) = w := by
  funext r
  by_cases hri : r = i
  · subst hri
    simp [sellStep]
  · by_cases hrj : r = j
    · subst hrj
      simp [sellStep, hri]
    · simp [sellStep, hri, hrj]

private lemma sellStep_sum (w : Fin 4 → E4) (hsum : ∑ r : Fin 4, w r = 0)
    {i j : Fin 4} (hij : i ≠ j) :
    ∑ r : Fin 4, sellStep i j w r = 0 := by
  have hpt : ∀ r : Fin 4,
      sellStep i j w r =
        (w r + w i) - (if r = i then w i + w i + w i else 0) - (if r = j then w i else 0) := by
    intro r
    by_cases hri : r = i
    · subst hri
      simp only [sellStep, hij, ↓reduceIte]
      abel
    · by_cases hrj : r = j
      · subst hrj
        simp only [sellStep, hri, ↓reduceIte]
        abel
      · simp only [sellStep, hri, hrj, ↓reduceIte]
        abel
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum,
    Fintype.sum_ite_eq' i (fun _ => w i + w i + w i),
    Fintype.sum_ite_eq' j (fun _ => w i),
    Fin.sum_univ_four]
  abel

private lemma sellStep_energy (w : Fin 4 → E4) (hsum : ∑ r : Fin 4, w r = 0)
    {i j : Fin 4} (hij : i ≠ j) :
    (∑ r : Fin 4, ‖sellStep i j w r‖ ^ 2) =
      (∑ r : Fin 4, ‖w r‖ ^ 2) - 2 * ⟪w i, w j⟫_ℝ := by
  have hpt : ∀ r : Fin 4,
      ‖sellStep i j w r‖ ^ 2 =
        (‖w r‖ ^ 2 + 2 * ⟪w r, w i⟫_ℝ + ‖w i‖ ^ 2) -
        (if r = i then 2 * ⟪w i, w i⟫_ℝ + ‖w i‖ ^ 2 else 0) -
        (if r = j then 2 * ⟪w j, w i⟫_ℝ + ‖w i‖ ^ 2 else 0) := by
    intro r
    by_cases hri : r = i
    · subst hri
      simp only [sellStep, hij, ↓reduceIte, norm_neg]
      ring
    · by_cases hrj : r = j
      · subst hrj
        simp only [sellStep, hri, ↓reduceIte]
        ring
      · simp only [sellStep, hri, hrj, ↓reduceIte, norm_add_sq_real]
        ring
  have hinner_sum : ∑ r : Fin 4, (2 * ⟪w r, w i⟫_ℝ) = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, hsum, inner_zero_left, mul_zero]
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hinner_sum,
    Fintype.sum_ite_eq' i (fun _ => 2 * ⟪w i, w i⟫_ℝ + ‖w i‖ ^ 2),
    Fintype.sum_ite_eq' j (fun _ => 2 * ⟪w j, w i⟫_ℝ + ‖w i‖ ^ 2),
    Fin.sum_univ_four (fun _ : Fin 4 => ‖w i‖ ^ 2),
    real_inner_self_eq_norm_sq (w i), real_inner_comm (w i) (w j)]
  ring

private lemma sellStep_mem_range {c : Frame} {w : Fin 4 → E4}
    (hw : ∀ r : Fin 4, w r ∈ Set.range (shift c)) (i j r : Fin 4) :
    sellStep i j w r ∈ Set.range (shift c) := by
  dsimp only [sellStep]
  split_ifs
  · exact neg_mem_range_shift (hw i)
  · exact hw j
  · exact add_mem_range_shift (hw r) (hw i)

private lemma sellStep_isSuperbase {v : E4} {b : Frame} {w : Fin 4 → E4}
    (hw : IsSuperbase v b w) {i j : Fin 4} (hij : i ≠ j) :
    IsSuperbase v b (sellStep i j w) := by
  rcases hw with ⟨_, hw_sum, hw_indep, hw_span⟩
  let c : Frame := fun s : Fin 3 => w s.castSucc
  let w' : Fin 4 → E4 := sellStep i j w
  let c' : Frame := fun s : Fin 3 => w' s.castSucc
  have hw_in_c : ∀ r : Fin 4, w r ∈ Set.range (shift c) :=
    w_mem_range_shift_of_sum_zero w hw_sum
  have hw'_in_c : ∀ r : Fin 4, w' r ∈ Set.range (shift c) :=
    fun r => sellStep_mem_range hw_in_c i j r
  have hw'_sum : ∑ r : Fin 4, w' r = 0 := sellStep_sum w hw_sum hij
  have hw'_in_c' : ∀ r : Fin 4, w' r ∈ Set.range (shift c') :=
    w_mem_range_shift_of_sum_zero w' hw'_sum
  have hw_in_c' : ∀ r : Fin 4, w r ∈ Set.range (shift c') := by
    intro r
    have hinv := congr_fun (sellStep_inv i j w) r
    rw [← hinv]
    exact sellStep_mem_range hw'_in_c' i j r
  have hEq : Set.range (shift c') = Set.range (shift c) :=
    Set.Subset.antisymm
      (range_shift_le_iff.mpr fun s => hw'_in_c s.castSucc)
      (range_shift_le_iff.mpr fun s => hw_in_c' s.castSucc)
  have hc'_indep : LinearIndependent ℝ c' :=
    (frame_equiv_of_range_shift_eq hw_indep hEq).1
  have hw'_span : spectrum3 v b = Set.range (shift c') := hw_span.trans hEq.symm
  exact ⟨fun r => hw_span ▸ hw'_in_c r, hw'_sum, hc'_indep, hw'_span⟩

/-- Selling reduction: any rank-3 lattice `spectrum3 v b` admits four vectors
`w : Fin 4 → E4` summing to `0`, with `w 0, w 1, w 2` a `ℤ`-basis of
`spectrum3 v b` and all pairwise inner products nonpositive. -/
theorem exists_obtuse_superbase {v : E4} {b : Frame} (hn : NormalFrame v b) :
    ∃ w : Fin 4 → E4,
      (∀ i, w i ∈ spectrum3 v b) ∧
      (∑ i : Fin 4, w i = 0) ∧
      LinearIndependent ℝ (fun i : Fin 3 => w i.castSucc) ∧
      (spectrum3 v b = Set.range (shift (fun i : Fin 3 => w i.castSucc))) ∧
      (∀ i j : Fin 4, i ≠ j → ⟪w i, w j⟫_ℝ ≤ 0) := by
  let e : Frame := reciprocal v b
  have he_range : Set.range (shift e) = spectrum3 v b := (reciprocal_frame hn).2.2.1
  have he_indep : LinearIndependent ℝ e := reciprocal_linearIndependent hn
  let w₀ : Fin 4 → E4 := ![e 0, e 1, e 2, -(e 0 + e 1 + e 2)]
  have hw₀_sum : ∑ i : Fin 4, w₀ i = 0 := by
    rw [Fin.sum_univ_four]
    change e 0 + e 1 + e 2 + -(e 0 + e 1 + e 2) = 0
    abel
  have hw₀_frame : (fun i : Fin 3 => w₀ i.castSucc) = e := by
    funext i
    fin_cases i <;> rfl
  have hw₀_span : spectrum3 v b = Set.range (shift (fun i : Fin 3 => w₀ i.castSucc)) := by
    rw [hw₀_frame, he_range]
  have hw₀_mem : ∀ i : Fin 4, w₀ i ∈ spectrum3 v b := by
    intro i
    rw [hw₀_span]
    exact w_mem_range_shift_of_sum_zero w₀ hw₀_sum i
  have hw₀_indep : LinearIndependent ℝ (fun i : Fin 3 => w₀ i.castSucc) := by
    rw [hw₀_frame]
    exact he_indep
  have hw₀_sb : IsSuperbase v b w₀ := ⟨hw₀_mem, hw₀_sum, hw₀_indep, hw₀_span⟩
  let energy : (Fin 4 → E4) → ℝ := fun w => ∑ i : Fin 4, ‖w i‖ ^ 2
  let R : ℝ := Real.sqrt (energy w₀)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let K : ℝ := R * ∑ k : Fin 3, ‖b k‖
  let B : ℤ := ⌈K⌉
  have hball_fin : {x : E4 | x ∈ spectrum3 v b ∧ ‖x‖ ≤ R}.Finite := by
    refine ((Set.Finite.pi fun _ : Fin 3 => Set.finite_Icc (-B) B).image (shift e)).subset ?_
    rintro x ⟨hx_mem, hx_norm⟩
    rw [← he_range] at hx_mem
    rcases hx_mem with ⟨m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    intro j _
    have hmj : ⟪shift e m, b j⟫_ℝ = (m j : ℝ) := by
      rw [shift_eq_sum]
      dsimp only [e]
      simp only [sum_inner, real_inner_smul_left, NormalFrame.reciprocal_inner hn]
      fin_cases j <;> simp
    have habs : |(m j : ℝ)| ≤ (B : ℝ) := by
      have h1 : |(m j : ℝ)| ≤ ‖shift e m‖ * ‖b j‖ := by
        rw [← hmj]
        exact abs_real_inner_le_norm (shift e m) (b j)
      have hbj : ‖b j‖ ≤ ∑ k : Fin 3, ‖b k‖ :=
        Finset.single_le_sum (fun k _ => norm_nonneg (b k)) (Finset.mem_univ j)
      have h2 : ‖shift e m‖ * ‖b j‖ ≤ K :=
        mul_le_mul hx_norm hbj (norm_nonneg (b j)) hR_nn
      exact (h1.trans h2).trans (Int.le_ceil K)
    rw [abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  let S : Set (Fin 4 → E4) := {w | IsSuperbase v b w ∧ energy w ≤ energy w₀}
  have hS_fin : S.Finite := by
    refine (Set.Finite.pi fun _ : Fin 4 => hball_fin).subset ?_
    rintro w ⟨hw_sb, hw_le⟩ i _
    refine ⟨hw_sb.1 i, ?_⟩
    have hwi_sq : ‖w i‖ ^ 2 ≤ energy w₀ := by
      have hle : ‖w i‖ ^ 2 ≤ energy w :=
        Finset.single_le_sum (fun r _ => sq_nonneg ‖w r‖) (Finset.mem_univ i)
      exact hle.trans hw_le
    calc ‖w i‖ = Real.sqrt (‖w i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (w i))).symm
      _ ≤ Real.sqrt (energy w₀) := Real.sqrt_le_sqrt hwi_sq
  have hS_ne : S.Nonempty := ⟨w₀, hw₀_sb, le_rfl⟩
  obtain ⟨w, ⟨hw_sb, hw_le0⟩, hw_min⟩ := Set.exists_min_image S energy hS_fin hS_ne
  refine ⟨w, hw_sb.1, hw_sb.2.1, hw_sb.2.2.1, hw_sb.2.2.2, ?_⟩
  intro i j hij
  by_contra hgt
  have hpos : 0 < ⟪w i, w j⟫_ℝ := lt_of_not_ge hgt
  let w' : Fin 4 → E4 := sellStep i j w
  have hw'_sb : IsSuperbase v b w' := sellStep_isSuperbase hw_sb hij
  have hw'_energy : energy w' = energy w - 2 * ⟪w i, w j⟫_ℝ :=
    sellStep_energy w hw_sb.2.1 hij
  have hw'_lt : energy w' < energy w := by linarith
  have hw'_in_S : w' ∈ S := ⟨hw'_sb, hw'_lt.le.trans hw_le0⟩
  have hmin_le : energy w ≤ energy w' := hw_min w' hw'_in_S
  linarith

/-- For any four vectors summing to `0` with conorms `x = (-⟨w_i, w_j⟩)` in
order `(01, 02, 03, 12, 13, 23)`, the squared norm of `∑ c_i w_i` equals
`∑_{i<j} x_{ij} (c_i - c_j)²`, and the Gram determinant of `(w 0, w 1, w 2)`
equals the 16-tree sum `det6R x`. -/
theorem conorm_form_and_det (w : Fin 4 → E4) (hsum : ∑ i : Fin 4, w i = 0) :
    let x : Fin 6 → ℝ :=
      ![-⟪w 0, w 1⟫_ℝ, -⟪w 0, w 2⟫_ℝ, -⟪w 0, w 3⟫_ℝ,
        -⟪w 1, w 2⟫_ℝ, -⟪w 1, w 3⟫_ℝ, -⟪w 2, w 3⟫_ℝ]
    (∀ c : Fin 4 → ℝ,
      ‖∑ i : Fin 4, c i • w i‖ ^ 2 =
        x 0 * (c 0 - c 1) ^ 2 + x 1 * (c 0 - c 2) ^ 2 + x 2 * (c 0 - c 3) ^ 2 +
        x 3 * (c 1 - c 2) ^ 2 + x 4 * (c 1 - c 3) ^ 2 + x 5 * (c 2 - c 3) ^ 2) ∧
    (Matrix.of fun i j : Fin 3 => ⟪w i.castSucc, w j.castSucc⟫_ℝ).det = det6R x := by
  let x : Fin 6 → ℝ :=
    ![-⟪w 0, w 1⟫_ℝ, -⟪w 0, w 2⟫_ℝ, -⟪w 0, w 3⟫_ℝ,
      -⟪w 1, w 2⟫_ℝ, -⟪w 1, w 3⟫_ℝ, -⟪w 2, w 3⟫_ℝ]
  change (∀ c : Fin 4 → ℝ,
      ‖∑ i : Fin 4, c i • w i‖ ^ 2 =
        x 0 * (c 0 - c 1) ^ 2 + x 1 * (c 0 - c 2) ^ 2 + x 2 * (c 0 - c 3) ^ 2 +
        x 3 * (c 1 - c 2) ^ 2 + x 4 * (c 1 - c 3) ^ 2 + x 5 * (c 2 - c 3) ^ 2) ∧
    (Matrix.of fun i j : Fin 3 => ⟪w i.castSucc, w j.castSucc⟫_ℝ).det = det6R x
  have hw4 : w 0 + w 1 + w 2 + w 3 = 0 := by
    rwa [Fin.sum_univ_four] at hsum
  have hx0 : x 0 = -⟪w 0, w 1⟫_ℝ := rfl
  have hx1 : x 1 = -⟪w 0, w 2⟫_ℝ := rfl
  have hx2 : x 2 = -⟪w 0, w 3⟫_ℝ := rfl
  have hx3 : x 3 = -⟪w 1, w 2⟫_ℝ := rfl
  have hx4 : x 4 = -⟪w 1, w 3⟫_ℝ := rfl
  have hx5 : x 5 = -⟪w 2, w 3⟫_ℝ := rfl
  have h00 : ⟪w 0, w 0⟫_ℝ = -⟪w 0, w 1⟫_ℝ - ⟪w 0, w 2⟫_ℝ - ⟪w 0, w 3⟫_ℝ := by
    have h := congr_arg (fun z => ⟪w 0, z⟫_ℝ) hw4
    simp only [inner_add_right, inner_zero_right] at h
    linarith
  have h11 : ⟪w 1, w 1⟫_ℝ = -⟪w 0, w 1⟫_ℝ - ⟪w 1, w 2⟫_ℝ - ⟪w 1, w 3⟫_ℝ := by
    have h := congr_arg (fun z => ⟪w 1, z⟫_ℝ) hw4
    simp only [inner_add_right, inner_zero_right] at h
    rw [real_inner_comm (w 0) (w 1)] at h
    linarith
  have h22 : ⟪w 2, w 2⟫_ℝ = -⟪w 0, w 2⟫_ℝ - ⟪w 1, w 2⟫_ℝ - ⟪w 2, w 3⟫_ℝ := by
    have h := congr_arg (fun z => ⟪w 2, z⟫_ℝ) hw4
    simp only [inner_add_right, inner_zero_right] at h
    rw [real_inner_comm (w 0) (w 2), real_inner_comm (w 1) (w 2)] at h
    linarith
  have h33 : ⟪w 3, w 3⟫_ℝ = -⟪w 0, w 3⟫_ℝ - ⟪w 1, w 3⟫_ℝ - ⟪w 2, w 3⟫_ℝ := by
    have h := congr_arg (fun z => ⟪w 3, z⟫_ℝ) hw4
    simp only [inner_add_right, inner_zero_right] at h
    rw [real_inner_comm (w 0) (w 3), real_inner_comm (w 1) (w 3), real_inner_comm (w 2) (w 3)] at h
    linarith
  refine ⟨?_, ?_⟩
  · intro c
    rw [← real_inner_self_eq_norm_sq, Fin.sum_univ_four]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (w 0) (w 1), real_inner_comm (w 0) (w 2), real_inner_comm (w 0) (w 3),
        real_inner_comm (w 1) (w 2), real_inner_comm (w 1) (w 3), real_inner_comm (w 2) (w 3),
        h00, h11, h22, h33, hx0, hx1, hx2, hx3, hx4, hx5]
    ring
  · have hc0 : (0 : Fin 3).castSucc = 0 := rfl
    have hc1 : (1 : Fin 3).castSucc = 1 := rfl
    have hc2 : (2 : Fin 3).castSucc = 2 := rfl
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hc0, hc1, hc2, det6R]
    rw [real_inner_comm (w 0) (w 1), real_inner_comm (w 0) (w 2), real_inner_comm (w 1) (w 2),
        h00, h11, h22, hx0, hx1, hx2, hx3, hx4, hx5]
    ring

private lemma tri_prod_lower_aux {a b c L : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hab_le : a ≤ b) (hac_le : a ≤ c)
    (hab : L ≤ a + b) (hac : L ≤ a + c) :
    3 * L ^ 2 / 4 ≤ a * b + a * c + b * c := by
  rcases le_total (L / 2) a with haL | haL
  · have hbL : L / 2 ≤ b := haL.trans hab_le
    have hcL : L / 2 ≤ c := haL.trans hac_le
    nlinarith [mul_nonneg (sub_nonneg.mpr haL) (sub_nonneg.mpr hbL),
      mul_nonneg (sub_nonneg.mpr haL) (sub_nonneg.mpr hcL),
      mul_nonneg (sub_nonneg.mpr hbL) (sub_nonneg.mpr hcL),
      mul_nonneg hL (sub_nonneg.mpr haL),
      mul_nonneg hL (sub_nonneg.mpr hbL),
      mul_nonneg hL (sub_nonneg.mpr hcL)]
  · have hb' : 0 ≤ b - (L - a) := by linarith
    have hc' : 0 ≤ c - (L - a) := by linarith
    have hL2m : 0 ≤ L / 2 - a := by linarith
    have hL2p : 0 ≤ L / 2 + a := by linarith
    nlinarith [mul_nonneg hL hb', mul_nonneg hL hc', mul_nonneg hb' hc', mul_nonneg hL2m hL2p]

private lemma tri_prod_lower {a b c L : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : L ≤ a + b) (hac : L ≤ a + c) (hbc : L ≤ b + c) :
    3 * L ^ 2 / 4 ≤ a * b + a * c + b * c := by
  rcases le_total a b with hab_le | hba_le
  · rcases le_total a c with hac_le | hca_le
    · exact tri_prod_lower_aux hL ha hab_le hac_le hab hac
    · calc 3 * L ^ 2 / 4 ≤ c * a + c * b + a * b :=
          tri_prod_lower_aux hL hc hca_le (hca_le.trans hab_le) (by linarith) (by linarith)
        _ = a * b + a * c + b * c := by ring
  · rcases le_total b c with hbc_le | hcb_le
    · calc 3 * L ^ 2 / 4 ≤ b * a + b * c + a * c :=
          tri_prod_lower_aux hL hb hba_le hbc_le (by linarith) hbc
        _ = a * b + a * c + b * c := by ring
    · calc 3 * L ^ 2 / 4 ≤ c * a + c * b + a * b :=
          tri_prod_lower_aux hL hc (hcb_le.trans hba_le) hcb_le (by linarith) (by linarith)
        _ = a * b + a * c + b * c := by ring

private lemma edge_lt_73 (xk a b c rem : ℝ)
    (hxk : 0 ≤ xk) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hrem : 0 ≤ rem)
    (hab : (2809 : ℝ) / 10000 ≤ a + b)
    (hac : (2809 : ℝ) / 10000 ≤ a + c)
    (hbc : (2809 : ℝ) / 10000 ≤ b + c)
    (hd : xk * (a * b + a * c + b * c) + rem ≤ 1 / 24) :
    xk < 73 / 100 := by
  have htri : 3 * ((2809 : ℝ) / 10000) ^ 2 / 4 ≤ a * b + a * c + b * c :=
    tri_prod_lower (by norm_num) ha hb hc hab hac hbc
  have hmul : xk * (3 * ((2809 : ℝ) / 10000) ^ 2 / 4) ≤ xk * (a * b + a * c + b * c) :=
    mul_le_mul_of_nonneg_left htri hxk
  have hle : xk * (3 * ((2809 : ℝ) / 10000) ^ 2 / 4) ≤ 1 / 24 := by linarith
  have hconst : (3 : ℝ) * ((2809 : ℝ) / 10000) ^ 2 / 4 = 23671443 / 400000000 := by norm_num
  rw [hconst] at hle
  linarith

/-- Section 3.2 upper bound: if `x ≥ 0`, all 7 binary cuts are `≥ 0.2809`, and
`det6R x ≤ 1 / 24`, then every `x k < 0.73` (hence `≤ 73 / 100`). -/
theorem conorm_lt_73 {x : Fin 6 → ℝ}
    (hnn : ∀ k, 0 ≤ x k)
    (c1 : (2809 : ℝ) / 10000 ≤ x 0 + x 1 + x 2)
    (c2 : (2809 : ℝ) / 10000 ≤ x 0 + x 3 + x 4)
    (c3 : (2809 : ℝ) / 10000 ≤ x 1 + x 2 + x 3 + x 4)
    (c4 : (2809 : ℝ) / 10000 ≤ x 1 + x 3 + x 5)
    (c5 : (2809 : ℝ) / 10000 ≤ x 0 + x 2 + x 3 + x 5)
    (c6 : (2809 : ℝ) / 10000 ≤ x 0 + x 1 + x 4 + x 5)
    (c7 : (2809 : ℝ) / 10000 ≤ x 2 + x 4 + x 5)
    (hd : det6R x ≤ 1 / 24) :
    ∀ k, x k < 73 / 100 := by
  have h0 : 0 ≤ x 0 := hnn 0
  have h1 : 0 ≤ x 1 := hnn 1
  have h2 : 0 ≤ x 2 := hnn 2
  have h3 : 0 ≤ x 3 := hnn 3
  have h4 : 0 ≤ x 4 := hnn 4
  have h5 : 0 ≤ x 5 := hnn 5
  have hk0 : x 0 < 73 / 100 := by
    refine edge_lt_73 (x 0) (x 1 + x 3) (x 2 + x 4) (x 5)
      (x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 + x 1 * x 3 * x 5 +
       x 1 * x 4 * x 5 + x 2 * x 3 * x 4 + x 2 * x 3 * x 5 + x 2 * x 4 * x 5)
      h0 (by linarith) (by linarith) h5 (by positivity)
      (by linarith) (by linarith) (by linarith) ?_
    refine (le_of_eq ?_).trans hd
    unfold det6R
    ring
  have hk1 : x 1 < 73 / 100 := by
    refine edge_lt_73 (x 1) (x 0 + x 3) (x 2 + x 5) (x 4)
      (x 0 * x 2 * x 3 + x 0 * x 2 * x 5 + x 0 * x 3 * x 4 + x 0 * x 3 * x 5 +
       x 0 * x 4 * x 5 + x 2 * x 3 * x 4 + x 2 * x 3 * x 5 + x 2 * x 4 * x 5)
      h1 (by linarith) (by linarith) h4 (by positivity)
      (by linarith) (by linarith) (by linarith) ?_
    refine (le_of_eq ?_).trans hd
    unfold det6R
    ring
  have hk2 : x 2 < 73 / 100 := by
    refine edge_lt_73 (x 2) (x 0 + x 4) (x 1 + x 5) (x 3)
      (x 0 * x 1 * x 4 + x 0 * x 1 * x 5 + x 0 * x 3 * x 4 + x 0 * x 3 * x 5 +
       x 0 * x 4 * x 5 + x 1 * x 3 * x 4 + x 1 * x 3 * x 5 + x 1 * x 4 * x 5)
      h2 (by linarith) (by linarith) h3 (by positivity)
      (by linarith) (by linarith) (by linarith) ?_
    refine (le_of_eq ?_).trans hd
    unfold det6R
    ring
  have hk3 : x 3 < 73 / 100 := by
    refine edge_lt_73 (x 3) (x 0 + x 1) (x 4 + x 5) (x 2)
      (x 0 * x 1 * x 2 + x 0 * x 1 * x 4 + x 0 * x 1 * x 5 + x 0 * x 2 * x 5 +
       x 0 * x 4 * x 5 + x 1 * x 2 * x 4 + x 1 * x 4 * x 5 + x 2 * x 4 * x 5)
      h3 (by linarith) (by linarith) h2 (by positivity)
      (by linarith) (by linarith) (by linarith) ?_
    refine (le_of_eq ?_).trans hd
    unfold det6R
    ring
  have hk4 : x 4 < 73 / 100 := by
    refine edge_lt_73 (x 4) (x 0 + x 2) (x 3 + x 5) (x 1)
      (x 0 * x 1 * x 2 + x 0 * x 1 * x 5 + x 0 * x 2 * x 3 + x 0 * x 2 * x 5 +
       x 0 * x 3 * x 5 + x 1 * x 2 * x 3 + x 1 * x 3 * x 5 + x 2 * x 3 * x 5)
      h4 (by linarith) (by linarith) h1 (by positivity)
      (by linarith) (by linarith) (by linarith) ?_
    refine (le_of_eq ?_).trans hd
    unfold det6R
    ring
  have hk5 : x 5 < 73 / 100 := by
    refine edge_lt_73 (x 5) (x 1 + x 2) (x 3 + x 4) (x 0)
      (x 0 * x 1 * x 2 + x 0 * x 1 * x 4 + x 0 * x 2 * x 3 + x 0 * x 3 * x 4 +
       x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 + x 2 * x 3 * x 4)
      h5 (by linarith) (by linarith) h0 (by positivity)
      (by linarith) (by linarith) (by linarith) ?_
    refine (le_of_eq ?_).trans hd
    unfold det6R
    ring
  intro k
  fin_cases k
  · exact hk0
  · exact hk1
  · exact hk2
  · exact hk3
  · exact hk4
  · exact hk5

private lemma labelVec_last_zero (idx : Fin 15) : labelVec idx 3 = 0 := by
  unfold labelVec
  split_ifs <;> rfl

private def recoverIdx (c0 c1 c2 : ℤ) : ℕ :=
  let z : ℤ := c0 + 2 * c1 + 4 * c2
  z.toNat + match (-z).toNat with
    | 0 => 0
    | n + 1 => n + 8

private lemma recoverIdx_labelVec (idx : Fin 15) :
    recoverIdx (labelVec idx (0 : Fin 3).castSucc)
      (labelVec idx (1 : Fin 3).castSucc)
      (labelVec idx (2 : Fin 3).castSucc) = idx.val := by
  fin_cases idx <;> rfl

private lemma labelVec_inj (p q : Fin 15)
    (h : ∀ s : Fin 3, labelVec p s.castSucc = labelVec q s.castSucc) : p = q := by
  apply Fin.ext
  rw [← recoverIdx_labelVec p, ← recoverIdx_labelVec q, h 0, h 1, h 2]

private lemma sq_toNat_cast (d : ℤ) : ((d * d).toNat : ℝ) = (d : ℝ) ^ 2 := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_self_nonneg d), Int.cast_mul, sq]

private lemma pairLenR_eq_conorm (p q : Fin 15) (x : Fin 6 → ℝ) :
    let c : Fin 4 → ℝ := fun r => (labelVec p r : ℝ) - (labelVec q r : ℝ)
    pairLenR p q x =
      x 0 * (c 0 - c 1) ^ 2 + x 1 * (c 0 - c 2) ^ 2 + x 2 * (c 0 - c 3) ^ 2 +
      x 3 * (c 1 - c 2) ^ 2 + x 4 * (c 1 - c 3) ^ 2 + x 5 * (c 2 - c 3) ^ 2 := by
  dsimp only
  have h0 : (edgeCost p q 0 : ℝ) =
      (((labelVec p 0 - labelVec q 0) - (labelVec p 1 - labelVec q 1) : ℤ) : ℝ) ^ 2 :=
    sq_toNat_cast _
  have h1 : (edgeCost p q 1 : ℝ) =
      (((labelVec p 0 - labelVec q 0) - (labelVec p 2 - labelVec q 2) : ℤ) : ℝ) ^ 2 :=
    sq_toNat_cast _
  have h2 : (edgeCost p q 2 : ℝ) =
      (((labelVec p 0 - labelVec q 0) - (labelVec p 3 - labelVec q 3) : ℤ) : ℝ) ^ 2 :=
    sq_toNat_cast _
  have h3 : (edgeCost p q 3 : ℝ) =
      (((labelVec p 1 - labelVec q 1) - (labelVec p 2 - labelVec q 2) : ℤ) : ℝ) ^ 2 :=
    sq_toNat_cast _
  have h4 : (edgeCost p q 4 : ℝ) =
      (((labelVec p 1 - labelVec q 1) - (labelVec p 3 - labelVec q 3) : ℤ) : ℝ) ^ 2 :=
    sq_toNat_cast _
  have h5 : (edgeCost p q 5 : ℝ) =
      (((labelVec p 2 - labelVec q 2) - (labelVec p 3 - labelVec q 3) : ℤ) : ℝ) ^ 2 :=
    sq_toNat_cast _
  unfold pairLenR
  rw [h0, h1, h2, h3, h4, h5]
  push_cast
  ring

/-- Combine Section 3.2 with a `ConormTriangle` conclusion: if `b ≥ 0.53` and
`√6 ≤ u ≤ √8`, there is a relabeled obtuse superbase whose conorms satisfy
`ValidConorm u x`, and `ConormTriangle u x` yields `TriangleCriterion`. -/
theorem large_vector_from_conorm {u : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    {v : E4} {b : Frame} (hn : NormalFrame v b) (hc : covol b = 2 * u)
    {v₁ : E4} (hv₁ : v₁ ∈ spectrum3 v b) (hv₁0 : v₁ ≠ 0)
    (hmin : ∀ w ∈ spectrum3 v b, w ≠ 0 → ‖v₁‖ ≤ ‖w‖)
    (hb : (53 : ℝ) / 100 ≤ ‖v₁‖)
    (htri : ∀ x : Fin 6 → ℝ, ValidConorm u x → ConormTriangle u x) :
    TriangleCriterion u (spectrum3 v b) ‖v₁‖ := by
  have hu1' : Real.sqrt 6 ≤ u := (And.intro hu1 hu2).1
  have hb' : (53 : ℝ) / 100 ≤ ‖v₁‖ := (And.intro hv₁ (And.intro hv₁0 hb)).2.2
  have hu_sq : (6 : ℝ) ≤ u ^ 2 := by
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hnn6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    nlinarith [mul_nonneg (sub_nonneg.mpr hu1') (show 0 ≤ u + Real.sqrt 6 by linarith)]
  obtain ⟨w, hw_mem, hw_sum, _, hw_span, hw_obt⟩ := exists_obtuse_superbase hn
  obtain ⟨σ₀, _, hσ₀⟩ :=
    Finset.exists_max_image Finset.univ (fun τ : Equiv.Perm (Fin 4) => -⟪w (τ 0), w (τ 1)⟫_ℝ)
      Finset.univ_nonempty
  let T : Finset (Equiv.Perm (Fin 4)) :=
    Finset.univ.filter (fun τ : Equiv.Perm (Fin 4) => -⟪w (τ 0), w (τ 1)⟫_ℝ = -⟪w (σ₀ 0), w (σ₀ 1)⟫_ℝ)
  have hT_ne : T.Nonempty := ⟨σ₀, by simp [T]⟩
  obtain ⟨σ, hσT, hσ⟩ :=
    Finset.exists_max_image T (fun τ : Equiv.Perm (Fin 4) => -⟪w (τ 0), w (τ 2)⟫_ℝ) hT_ne
  have hσ0_eq : -⟪w (σ 0), w (σ 1)⟫_ℝ = -⟪w (σ₀ 0), w (σ₀ 1)⟫_ℝ :=
    (Finset.mem_filter.mp hσT).2
  let c : Frame := fun s : Fin 3 => w s.castSucc
  let w' : Fin 4 → E4 := fun r => w (σ r)
  let c' : Frame := fun s : Fin 3 => w' s.castSucc
  have hw'_mem : ∀ r : Fin 4, w' r ∈ spectrum3 v b := fun r => hw_mem (σ r)
  have hw'_sum : ∑ r : Fin 4, w' r = 0 := by
    dsimp only [w']
    rw [Equiv.sum_comp σ w, hw_sum]
  have hw'_obt : ∀ i j : Fin 4, i ≠ j → ⟪w' i, w' j⟫_ℝ ≤ 0 :=
    fun i j hij => hw_obt (σ i) (σ j) (σ.injective.ne hij)
  let e : Frame := reciprocal v b
  have hrec := reciprocal_frame hn
  have he_covol : covol e = (covol b)⁻¹ := hrec.2.1
  have he_range : Set.range (shift e) = spectrum3 v b := hrec.2.2.1
  have he_indep : LinearIndependent ℝ e := reciprocal_linearIndependent hn
  have hw'_in_c' : ∀ r : Fin 4, w' r ∈ Set.range (shift c') :=
    w_mem_range_shift_of_sum_zero w' hw'_sum
  have hc_sub_c' : Set.range (shift c) ⊆ Set.range (shift c') := by
    refine range_shift_le_iff.mpr fun s => ?_
    have h := hw'_in_c' (σ.symm s.castSucc)
    simpa only [c, w', Equiv.apply_symm_apply] using h
  have hc'_eq_e : Set.range (shift c') = Set.range (shift e) := by
    refine Set.Subset.antisymm ?_ ?_
    · exact range_shift_le_iff.mpr fun s => he_range.symm ▸ hw'_mem s.castSucc
    · calc Set.range (shift e) = spectrum3 v b := he_range
        _ = Set.range (shift c) := hw_span
        _ ⊆ Set.range (shift c') := hc_sub_c'
  have hw'_span : spectrum3 v b = Set.range (shift c') := he_range.symm.trans hc'_eq_e.symm
  obtain ⟨hc'_indep, hc'_covol⟩ := frame_equiv_of_range_shift_eq he_indep hc'_eq_e
  let x : Fin 6 → ℝ :=
    ![-⟪w' 0, w' 1⟫_ℝ, -⟪w' 0, w' 2⟫_ℝ, -⟪w' 0, w' 3⟫_ℝ,
      -⟪w' 1, w' 2⟫_ℝ, -⟪w' 1, w' 3⟫_ℝ, -⟪w' 2, w' 3⟫_ℝ]
  obtain ⟨hform, hdet⟩ := conorm_form_and_det w' hw'_sum
  let vec : Fin 15 → E4 := fun idx => ∑ r : Fin 4, (labelVec idx r : ℝ) • w' r
  have hvec_eq_shift : ∀ idx : Fin 15,
      vec idx = shift c' (fun s : Fin 3 => labelVec idx s.castSucc) := by
    intro idx
    rw [shift_eq_sum, Fin.sum_univ_three]
    dsimp only [vec, c']
    rw [Fin.sum_univ_four, labelVec_last_zero idx]
    change (labelVec idx 0 : ℝ) • w' 0 + (labelVec idx 1 : ℝ) • w' 1 +
        (labelVec idx 2 : ℝ) • w' 2 + ((0 : ℤ) : ℝ) • w' 3 =
      (labelVec idx 0 : ℝ) • w' 0 + (labelVec idx 1 : ℝ) • w' 1 + (labelVec idx 2 : ℝ) • w' 2
    simp
  have hvec_mem : ∀ idx : Fin 15, vec idx ∈ spectrum3 v b := by
    intro idx
    rw [hw'_span, hvec_eq_shift idx]
    exact Set.mem_range_self _
  have hvec0 : vec 0 = 0 := by
    rw [hvec_eq_shift 0, shift_eq_sum, Fin.sum_univ_three]
    rw [show labelVec 0 (0 : Fin 3).castSucc = 0 from rfl,
        show labelVec 0 (1 : Fin 3).castSucc = 0 from rfl,
        show labelVec 0 (2 : Fin 3).castSucc = 0 from rfl]
    simp
  have hvec_inj : Function.Injective vec := by
    intro p q hpq
    rw [hvec_eq_shift p, hvec_eq_shift q] at hpq
    have hfun := PeriodOrbits.shift_injective c' hc'_indep hpq
    exact labelVec_inj p q (fun s => congr_fun hfun s)
  have hvec_dist : ∀ p q : Fin 15, ‖vec p - vec q‖ ^ 2 = pairLenR p q x := by
    intro p q
    have hsub : vec p - vec q =
        ∑ r : Fin 4, ((labelVec p r : ℝ) - (labelVec q r : ℝ)) • w' r := by
      dsimp only [vec]
      simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hsub, hform, pairLenR_eq_conorm p q x]
  have hpair_v1 : ∀ idx : Fin 15, idx ≠ 0 → ‖v₁‖ ^ 2 ≤ pairLenR 0 idx x := by
    intro idx hidx
    have hv_ne : vec idx ≠ 0 := fun h0 => hidx (hvec_inj (h0.trans hvec0.symm))
    have hle : ‖v₁‖ ≤ ‖vec idx‖ := hmin (vec idx) (hvec_mem idx) hv_ne
    have hdist0 : pairLenR 0 idx x = ‖vec idx‖ ^ 2 := by
      rw [← hvec_dist 0 idx, hvec0, zero_sub, norm_neg]
    rw [hdist0]
    have hv1_nn : 0 ≤ ‖v₁‖ := norm_nonneg v₁
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ ‖vec idx‖ + ‖v₁‖ by linarith)]
  have hv1_sq : (2809 : ℝ) / 10000 ≤ ‖v₁‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') (show (0 : ℝ) ≤ ‖v₁‖ + 53 / 100 by linarith)]
  have hcut1 : (2809 : ℝ) / 10000 ≤ x 0 + x 1 + x 2 := by
    have hlb : (2809 : ℝ) / 10000 ≤ pairLenR 0 1 x := hv1_sq.trans (hpair_v1 1 (by simp))
    have heq : pairLenR 0 1 x = x 0 + x 1 + x 2 := by
      unfold pairLenR
      rw [show edgeCost 0 1 0 = 1 from rfl, show edgeCost 0 1 1 = 1 from rfl,
          show edgeCost 0 1 2 = 1 from rfl, show edgeCost 0 1 3 = 0 from rfl,
          show edgeCost 0 1 4 = 0 from rfl, show edgeCost 0 1 5 = 0 from rfl]
      push_cast; ring
    rwa [heq] at hlb
  have hcut2 : (2809 : ℝ) / 10000 ≤ x 0 + x 3 + x 4 := by
    have hlb : (2809 : ℝ) / 10000 ≤ pairLenR 0 2 x := hv1_sq.trans (hpair_v1 2 (by simp))
    have heq : pairLenR 0 2 x = x 0 + x 3 + x 4 := by
      unfold pairLenR
      rw [show edgeCost 0 2 0 = 1 from rfl, show edgeCost 0 2 1 = 0 from rfl,
          show edgeCost 0 2 2 = 0 from rfl, show edgeCost 0 2 3 = 1 from rfl,
          show edgeCost 0 2 4 = 1 from rfl, show edgeCost 0 2 5 = 0 from rfl]
      push_cast; ring
    rwa [heq] at hlb
  have hcut3 : (2809 : ℝ) / 10000 ≤ x 1 + x 2 + x 3 + x 4 := by
    have hlb : (2809 : ℝ) / 10000 ≤ pairLenR 0 3 x := hv1_sq.trans (hpair_v1 3 (by simp))
    have heq : pairLenR 0 3 x = x 1 + x 2 + x 3 + x 4 := by
      unfold pairLenR
      rw [show edgeCost 0 3 0 = 0 from rfl, show edgeCost 0 3 1 = 1 from rfl,
          show edgeCost 0 3 2 = 1 from rfl, show edgeCost 0 3 3 = 1 from rfl,
          show edgeCost 0 3 4 = 1 from rfl, show edgeCost 0 3 5 = 0 from rfl]
      push_cast; ring
    rwa [heq] at hlb
  have hcut4 : (2809 : ℝ) / 10000 ≤ x 1 + x 3 + x 5 := by
    have hlb : (2809 : ℝ) / 10000 ≤ pairLenR 0 4 x := hv1_sq.trans (hpair_v1 4 (by simp))
    have heq : pairLenR 0 4 x = x 1 + x 3 + x 5 := by
      unfold pairLenR
      rw [show edgeCost 0 4 0 = 0 from rfl, show edgeCost 0 4 1 = 1 from rfl,
          show edgeCost 0 4 2 = 0 from rfl, show edgeCost 0 4 3 = 1 from rfl,
          show edgeCost 0 4 4 = 0 from rfl, show edgeCost 0 4 5 = 1 from rfl]
      push_cast; ring
    rwa [heq] at hlb
  have hcut5 : (2809 : ℝ) / 10000 ≤ x 0 + x 2 + x 3 + x 5 := by
    have hlb : (2809 : ℝ) / 10000 ≤ pairLenR 0 5 x := hv1_sq.trans (hpair_v1 5 (by simp))
    have heq : pairLenR 0 5 x = x 0 + x 2 + x 3 + x 5 := by
      unfold pairLenR
      rw [show edgeCost 0 5 0 = 1 from rfl, show edgeCost 0 5 1 = 0 from rfl,
          show edgeCost 0 5 2 = 1 from rfl, show edgeCost 0 5 3 = 1 from rfl,
          show edgeCost 0 5 4 = 0 from rfl, show edgeCost 0 5 5 = 1 from rfl]
      push_cast; ring
    rwa [heq] at hlb
  have hcut6 : (2809 : ℝ) / 10000 ≤ x 0 + x 1 + x 4 + x 5 := by
    have hlb : (2809 : ℝ) / 10000 ≤ pairLenR 0 6 x := hv1_sq.trans (hpair_v1 6 (by simp))
    have heq : pairLenR 0 6 x = x 0 + x 1 + x 4 + x 5 := by
      unfold pairLenR
      rw [show edgeCost 0 6 0 = 1 from rfl, show edgeCost 0 6 1 = 1 from rfl,
          show edgeCost 0 6 2 = 0 from rfl, show edgeCost 0 6 3 = 0 from rfl,
          show edgeCost 0 6 4 = 1 from rfl, show edgeCost 0 6 5 = 1 from rfl]
      push_cast; ring
    rwa [heq] at hlb
  have hcut7 : (2809 : ℝ) / 10000 ≤ x 2 + x 4 + x 5 := by
    have hlb : (2809 : ℝ) / 10000 ≤ pairLenR 0 7 x := hv1_sq.trans (hpair_v1 7 (by simp))
    have heq : pairLenR 0 7 x = x 2 + x 4 + x 5 := by
      unfold pairLenR
      rw [show edgeCost 0 7 0 = 0 from rfl, show edgeCost 0 7 1 = 0 from rfl,
          show edgeCost 0 7 2 = 1 from rfl, show edgeCost 0 7 3 = 0 from rfl,
          show edgeCost 0 7 4 = 1 from rfl, show edgeCost 0 7 5 = 1 from rfl]
      push_cast; ring
    rwa [heq] at hlb
  have hnn0 : 0 ≤ x 0 := neg_nonneg.mpr (hw'_obt 0 1 (by simp))
  have hnn1 : 0 ≤ x 1 := neg_nonneg.mpr (hw'_obt 0 2 (by simp))
  have hnn2 : 0 ≤ x 2 := neg_nonneg.mpr (hw'_obt 0 3 (by simp))
  have hnn3 : 0 ≤ x 3 := neg_nonneg.mpr (hw'_obt 1 2 (by simp))
  have hnn4 : 0 ≤ x 4 := neg_nonneg.mpr (hw'_obt 1 3 (by simp))
  have hnn5 : 0 ≤ x 5 := neg_nonneg.mpr (hw'_obt 2 3 (by simp))
  have hnn : ∀ k : Fin 6, 0 ≤ x k := by
    intro k
    fin_cases k
    · exact hnn0
    · exact hnn1
    · exact hnn2
    · exact hnn3
    · exact hnn4
    · exact hnn5
  have hdet_eq : det6R x = 1 / (4 * u ^ 2) := by
    have h1 : det6R x = covol c' ^ 2 := by
      rw [← hdet, covol_sq_eq_gram_det hc'_indep]
    rw [h1, hc'_covol, he_covol, hc, inv_pow, one_div, show (2 * u) ^ 2 = 4 * u ^ 2 by ring]
  have hdet_le : det6R x ≤ 1 / 24 := by
    rw [hdet_eq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmax0 : ∀ ρ : Equiv.Perm (Fin 4), -⟪w' (ρ 0), w' (ρ 1)⟫_ℝ ≤ x 0 := by
    intro ρ
    have h := hσ₀ (ρ.trans σ) (Finset.mem_univ _)
    change -⟪w' (ρ 0), w' (ρ 1)⟫_ℝ ≤ -⟪w (σ₀ 0), w (σ₀ 1)⟫_ℝ at h
    rwa [← hσ0_eq] at h
  have hord0_0 : x 0 ≤ x 0 := le_rfl
  have hord0_1 : x 1 ≤ x 0 := by
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 2
    have h := hmax0 ρ
    have hp0 : ρ 0 = 0 := by simp [ρ, Equiv.swap_apply_def]
    have hp1 : ρ 1 = 2 := by simp [ρ, Equiv.swap_apply_def]
    rw [hp0, hp1] at h
    exact h
  have hord0_2 : x 2 ≤ x 0 := by
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap (1 : Fin 4) 3
    have h := hmax0 ρ
    have hp0 : ρ 0 = 0 := by simp [ρ, Equiv.swap_apply_def]
    have hp1 : ρ 1 = 3 := by simp [ρ, Equiv.swap_apply_def]
    rw [hp0, hp1] at h
    exact h
  have hord0_3 : x 3 ≤ x 0 := by
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2
    have h := hmax0 ρ
    have hp0 : ρ 0 = 2 := by simp [ρ, Equiv.swap_apply_def]
    have hp1 : ρ 1 = 1 := by simp [ρ, Equiv.swap_apply_def]
    rw [hp0, hp1, real_inner_comm (w' 1) (w' 2)] at h
    exact h
  have hord0_4 : x 4 ≤ x 0 := by
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 3
    have h := hmax0 ρ
    have hp0 : ρ 0 = 3 := by simp [ρ, Equiv.swap_apply_def]
    have hp1 : ρ 1 = 1 := by simp [ρ, Equiv.swap_apply_def]
    rw [hp0, hp1, real_inner_comm (w' 1) (w' 3)] at h
    exact h
  have hord0_5 : x 5 ≤ x 0 := by
    let ρ : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    have h := hmax0 ρ
    have hp0 : ρ 0 = 2 := by simp [ρ, Equiv.swap_apply_def]
    have hp1 : ρ 1 = 3 := by simp [ρ, Equiv.swap_apply_def]
    rw [hp0, hp1] at h
    exact h
  have hord0 : ∀ k : Fin 6, x k ≤ x 0 := by
    intro k
    fin_cases k
    · exact hord0_0
    · exact hord0_1
    · exact hord0_2
    · exact hord0_3
    · exact hord0_4
    · exact hord0_5
  have hmax1 : ∀ ρ : Equiv.Perm (Fin 4),
      -⟪w' (ρ 0), w' (ρ 1)⟫_ℝ = x 0 → -⟪w' (ρ 0), w' (ρ 2)⟫_ℝ ≤ x 1 := by
    intro ρ hρ0
    have hmem : ρ.trans σ ∈ T := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change -⟪w' (ρ 0), w' (ρ 1)⟫_ℝ = -⟪w (σ₀ 0), w (σ₀ 1)⟫_ℝ
      rw [hρ0]
      exact hσ0_eq
    exact hσ (ρ.trans σ) hmem
  have hord12 : x 2 ≤ x 1 := by
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have hp0 : ρ 0 = 0 := by simp [ρ, Equiv.swap_apply_def]
    have hp1 : ρ 1 = 1 := by simp [ρ, Equiv.swap_apply_def]
    have hp2 : ρ 2 = 3 := by simp [ρ, Equiv.swap_apply_def]
    have h := hmax1 ρ (by rw [hp0, hp1]; rfl)
    rw [hp0, hp2] at h
    exact h
  have hord13 : x 3 ≤ x 1 := by
    let ρ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    have hp0 : ρ 0 = 1 := by simp [ρ, Equiv.swap_apply_def]
    have hp1 : ρ 1 = 0 := by simp [ρ, Equiv.swap_apply_def]
    have hp2 : ρ 2 = 2 := by simp [ρ, Equiv.swap_apply_def]
    have h := hmax1 ρ (by rw [hp0, hp1, real_inner_comm (w' 0) (w' 1)]; rfl)
    rw [hp0, hp2] at h
    exact h
  have hord14 : x 4 ≤ x 1 := by
    let ρ : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
    have hp0 : ρ 0 = 1 := by simp [ρ, Equiv.swap_apply_def]
    have hp1 : ρ 1 = 0 := by simp [ρ, Equiv.swap_apply_def]
    have hp2 : ρ 2 = 3 := by simp [ρ, Equiv.swap_apply_def]
    have h := hmax1 ρ (by rw [hp0, hp1, real_inner_comm (w' 0) (w' 1)]; rfl)
    rw [hp0, hp2] at h
    exact h
  have hupper73 : ∀ k : Fin 6, x k ≤ 73 / 100 :=
    fun k => (conorm_lt_73 hnn hcut1 hcut2 hcut3 hcut4 hcut5 hcut6 hcut7 hdet_le k).le
  have hvalid : ValidConorm u x :=
    { nonneg := hnn
      upper73 := hupper73
      ord0 := hord0
      ord12 := hord12
      ord13 := hord13
      ord14 := hord14
      cut1 := hcut1
      cut2 := hcut2
      cut3 := hcut3
      cut4 := hcut4
      cut5 := hcut5
      cut6 := hcut6
      cut7 := hcut7
      det_eq := hdet_eq }
  obtain ⟨imax, i, j, himax1, _, hi1, _, hij_lt,
      _, hpl_0i, hpl_0j, hpl_ij, hmin_ineq, hsum_ineq⟩ := htri x hvalid
  have himax_ne : imax ≠ 0 := by
    rintro rfl
    simp at himax1
  have h0i_ne : (0 : Fin 15) ≠ i := by
    rintro rfl
    simp at hi1
  have h0j_ne : (0 : Fin 15) ≠ j := by
    rintro rfl
    simp at hij_lt
  have hij_ne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hij_lt
  have hnorm_lt : ∀ p q : Fin 15, pairLenR p q x < 1 → ‖vec p - vec q‖ < 1 := by
    intro p q hlt
    have hsq : ‖vec p - vec q‖ ^ 2 < 1 := by rwa [hvec_dist p q]
    by_contra hge
    have h1 : 1 ≤ ‖vec p - vec q‖ := le_of_not_gt hge
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ ‖vec p - vec q‖ + 1 by linarith)]
  have himax_sqrt : Real.sqrt (1 - pairLenR 0 imax x) ≤ heightOfLen ‖v₁‖ := by
    unfold heightOfLen
    exact Real.sqrt_le_sqrt (by linarith [hpair_v1 imax himax_ne])
  refine Or.inr ⟨vec 0, vec i, vec j,
    hvec_mem 0, hvec_mem i, hvec_mem j,
    fun h => h0i_ne (hvec_inj h),
    fun h => h0j_ne (hvec_inj h),
    fun h => hij_ne (hvec_inj h),
    hnorm_lt 0 i hpl_0i,
    hnorm_lt 0 j hpl_0j,
    hnorm_lt i j hpl_ij,
    ?_, ?_⟩
  · have h0i_h : heightOfLen ‖vec 0 - vec i‖ = Real.sqrt (1 - pairLenR 0 i x) := by
      unfold heightOfLen; rw [hvec_dist 0 i]
    have h0j_h : heightOfLen ‖vec 0 - vec j‖ = Real.sqrt (1 - pairLenR 0 j x) := by
      unfold heightOfLen; rw [hvec_dist 0 j]
    have hij_h : heightOfLen ‖vec i - vec j‖ = Real.sqrt (1 - pairLenR i j x) := by
      unfold heightOfLen; rw [hvec_dist i j]
    rw [h0i_h, h0j_h, hij_h]
    linarith
  · unfold heightOfLen
    rw [hvec_dist 0 i, hvec_dist 0 j, hvec_dist i j]
    exact hsum_ineq

end HeightTransforms.Section3
