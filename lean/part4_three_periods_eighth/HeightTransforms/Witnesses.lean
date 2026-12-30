-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Defs
public import FourierGaps.Examples

/-!
# Concrete non-vacuous witnesses

Verifies that all core predicates and inputs (`ParallelPlaneLattice` for
`K_PartII_Planes`, `ThreePeriods checkerboard √8`, and `periodsEighth`) hold on
concrete non-degenerate instances of `D₄`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms

open D4GaussianOptimality FourierGaps Real
open scoped InnerProductSpace Matrix Classical

/-! ## Witness 1: `checkerboard` satisfies `ParallelPlaneLattice` (K, Part II) -/

/-- Standard transverse basis `(1, 0, 0, 0), (0, 1, 0, 0)` of covolume `1`. -/
def stdTransverse : Frame2 :=
  ![WithLp.toLp 2 ![1, 0, 0, 0], WithLp.toLp 2 ![0, 1, 0, 0]]

/-- Horizontal planar `D₂` basis `(0, 0, 1, 1), (0, 0, 1, -1)` orthogonal to `stdTransverse`. -/
def stdHorizD2 : Frame2 :=
  ![WithLp.toLp 2 ![0, 0, 1, 1], WithLp.toLp 2 ![0, 0, 1, -1]]

/-- Parity indicator `0` if `k₀ + k₁` is even, `1` if odd. -/
def parityBit (k : Fin 2 → ℤ) : ℤ :=
  if Even (k 0 + k 1) then 0 else 1

/-- Horizontal parity shift `(0, 0, parityBit k, 0)`. -/
def stdParityShift (k : Fin 2 → ℤ) : E4 :=
  WithLp.toLp 2 ![0, 0, (parityBit k : ℝ), 0]

theorem stdTransverse_independent : LinearIndependent ℝ stdTransverse := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h0 := congrArg (fun v : E4 => v 0) ha
  have h1 := congrArg (fun v : E4 => v 1) ha
  simp [stdTransverse, Fin.sum_univ_two] at h0 h1
  fin_cases i <;> dsimp <;> linarith

theorem stdTransverse_covol2 : covol2 stdTransverse = 1 := by
  unfold covol2
  have hdet : (Matrix.of fun i j : Fin 2 =>
      ⟪stdTransverse i, stdTransverse j⟫_ℝ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [stdTransverse, PiLp.inner_apply, Fin.sum_univ_four]
  rw [hdet, Real.sqrt_one]

theorem stdHorizD2_independent : LinearIndependent ℝ stdHorizD2 := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h2 := congrArg (fun v : E4 => v 2) ha
  have h3 := congrArg (fun v : E4 => v 3) ha
  simp [stdHorizD2, Fin.sum_univ_two] at h2 h3
  fin_cases i <;> dsimp <;> linarith

theorem parityBit_even (k : Fin 2 → ℤ) : Even (k 0 + k 1 + parityBit k) := by
  unfold parityBit
  by_cases h : Even (k 0 + k 1)
  · rw [ite_eq_left h]
    simpa using h
  · rw [ite_eq_right h]
    obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp h
    exact ⟨r + 1, by omega⟩

theorem checkerboard_parallelPlaneLattice : ParallelPlaneLattice checkerboard := by
  let J : Set (Fin 2 → ℤ) := Set.univ
  let q : J → E4 := fun k => stdParityShift k.1
  let c : J → Frame2 := fun _ => stdHorizD2
  have hmap : ∀ (k : J) (m : Fin 2 → ℤ),
      shift2 stdTransverse k.1 + q k + shift2 (c k) m ∈ D4 := by
    intro k m
    refine ⟨![k.1 0, k.1 1, parityBit k.1 + m 0 + m 1, m 0 - m 1], ?_, ?_⟩
    · intro i
      fin_cases i <;>
        simp [shift2, stdTransverse, q, stdParityShift, c, stdHorizD2, Fin.sum_univ_two] <;>
        ring
    · obtain ⟨r, hr⟩ := parityBit_even k.1
      refine ⟨r + m 0, ?_⟩
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three]
      change k.1 0 + k.1 1 + (parityBit k.1 + m 0 + m 1) + (m 0 - m 1) = (r + m 0) + (r + m 0)
      omega
  let toFun : (Σ _ : J, Fin 2 → ℤ) → checkerboard.Site :=
    fun ⟨k, m⟩ => ⟨shift2 stdTransverse k.1 + q k + shift2 (c k) m, hmap k m⟩
  have hinv_aux : ∀ v : checkerboard.Site,
      ∃! km : (Σ _ : J, Fin 2 → ℤ), toFun km = v := by
    intro v
    obtain ⟨z, hz, hev⟩ := v.property
    let k : J := ⟨![z 0, z 1], trivial⟩
    have hpb : Even (z 0 + z 1 + parityBit k.1) := parityBit_even k.1
    obtain ⟨r, hr⟩ := hev
    simp only [Fin.sum_univ_four] at hr
    obtain ⟨s, hs⟩ := hpb
    have hsum : Even (z 2 + z 3 - parityBit k.1) := ⟨r - s, by omega⟩
    obtain ⟨m0, hm0⟩ := hsum
    have hdiff : Even (z 2 - z 3 - parityBit k.1) := ⟨m0 - z 3, by omega⟩
    obtain ⟨m1, hm1⟩ := hdiff
    let m : Fin 2 → ℤ := ![m0, m1]
    have hmk : toFun ⟨k, m⟩ = v := by
      apply Subtype.ext
      ext i
      rw [hz i]
      fin_cases i <;>
        simp [toFun, shift2, stdTransverse, q, stdParityShift, c, stdHorizD2, k, m,
          Fin.sum_univ_two]
      · exact_mod_cast (by change parityBit k.1 + (m0 + m1) = z 2; omega)
      · exact_mod_cast (by omega : m0 + -m1 = z 3)
    refine ⟨⟨k, m⟩, hmk, ?_⟩
    rintro ⟨⟨k', _⟩, m'⟩ h'
    have h0 := congrArg (fun u : D4 => (u : E4) 0) (h'.trans hmk.symm)
    have h1 := congrArg (fun u : D4 => (u : E4) 1) (h'.trans hmk.symm)
    have h2 := congrArg (fun u : D4 => (u : E4) 2) (h'.trans hmk.symm)
    have h3 := congrArg (fun u : D4 => (u : E4) 3) (h'.trans hmk.symm)
    simp [toFun, shift2, stdTransverse, q, stdParityShift, c, stdHorizD2, Fin.sum_univ_two]
      at h0 h1 h2 h3
    have hk0 : k' 0 = k.1 0 := by exact_mod_cast h0
    have hk1 : k' 1 = k.1 1 := by exact_mod_cast h1
    have hkeq : k' = k.1 := by ext i; fin_cases i <;> assumption
    subst hkeq
    have hm0' : m' 0 = m 0 := by exact_mod_cast (by linarith : (m' 0 : ℝ) = m 0)
    have hm1' : m' 1 = m 1 := by exact_mod_cast (by linarith : (m' 1 : ℝ) = m 1)
    have hmeq : m' = m := by ext i; fin_cases i <;> assumption
    subst hmeq
    rfl
  let e : (Σ _ : J, Fin 2 → ℤ) ≃ checkerboard.Site :=
    Equiv.ofBijective toFun
      ⟨fun _ y hxy => (hinv_aux (toFun y)).unique hxy rfl,
       fun v => let ⟨km, hkm, _⟩ := hinv_aux v; ⟨km, hkm⟩⟩
  refine ⟨stdTransverse, 0, J, q, c, e, stdTransverse_independent,
    stdTransverse_covol2.ge, fun _ => stdHorizD2_independent, ?_, ?_, ?_⟩
  · intro k i
    fin_cases i <;>
      simp [stdTransverse, q, stdParityShift, PiLp.inner_apply, Fin.sum_univ_four]
  · intro k i j
    fin_cases i <;> fin_cases j <;>
      simp [stdTransverse, c, stdHorizD2, PiLp.inner_apply, Fin.sum_univ_four]
  · intro k m
    change (toFun ⟨k, m⟩).1 = 0 + shift2 stdTransverse k.1 + q k + shift2 (c k) m
    simp [toFun]

/-! ## Witness 2: `checkerboard` attains the exact closed endpoint `u = √8` -/

/-- Index-two sublattice of the primitive `(1,1,0,0)`-normal section of `D₄`,
with covolume `2√8` (as noted in Section 1 of the paper). -/
def eighthFrame : Frame :=
  ![WithLp.toLp 2 ![2, -2, 0, 0],
    WithLp.toLp 2 ![0, 0, 1, 1],
    WithLp.toLp 2 ![0, 0, 1, -1]]

theorem eighthFrame_independent : LinearIndependent ℝ eighthFrame := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h0 := congrArg (fun v : E4 => v 0) ha
  have h2 := congrArg (fun v : E4 => v 2) ha
  have h3 := congrArg (fun v : E4 => v 3) ha
  simp [eighthFrame, Fin.sum_univ_three] at h0 h2 h3
  fin_cases i <;> dsimp <;> linarith

theorem eighthFrame_covol : covol eighthFrame = 2 * Real.sqrt 8 := by
  unfold covol
  have hdet : (Matrix.of fun i j : Fin 3 =>
      ⟪eighthFrame i, eighthFrame j⟫_ℝ).det = 32 := by
    rw [Matrix.det_fin_three]
    simp [eighthFrame, PiLp.inner_apply, Fin.sum_univ_four]
    ring
  rw [hdet]
  have h32 : (32 : ℝ) = (2 * Real.sqrt 8) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    norm_num
  rw [h32, Real.sqrt_sq (by positivity)]

theorem eighthFrame_period (m : Fin 3 → ℤ) :
    IsPeriod checkerboard (shift eighthFrame m) := by
  apply checkerboard_period
  refine ⟨![2 * m 0, -2 * m 0, m 1 + m 2, m 1 - m 2], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [shift, eighthFrame, Fin.sum_univ_three] <;> ring
  · refine ⟨m 1, ?_⟩
    simp only [Fin.sum_univ_four]
    change 2 * m 0 + (-2 * m 0) + (m 1 + m 2) + (m 1 - m 2) = m 1 + m 1
    omega

/-- Concrete non-vacuous witness attaining the exact closed endpoint `u = √8`
in Theorem 1 and Theorem 2. -/
theorem checkerboard_threePeriods_sqrt8 :
    ThreePeriods checkerboard (Real.sqrt 8) ∧
    checkerboard.TranslationBounded ∧
    checkerboard.UnitGap ∧
    ParallelPlaneLattice checkerboard :=
  ⟨(threePeriods_iff_isPeriod _ _).mpr
    ⟨eighthFrame, eighthFrame_independent, eighthFrame_covol, eighthFrame_period⟩,
   checkerboard_bounded, checkerboard_gap, checkerboard_parallelPlaneLattice⟩

theorem checkerboard_mem_periodsEighth {σ : ℝ} (hσ : 0 ≤ σ) :
    checkerboard ∈ periodsEighth σ :=
  ⟨checkerboard_density, Real.sqrt 8, Real.sqrt_pos.mpr (by norm_num),
    by linarith, checkerboard_threePeriods_sqrt8.1⟩

/-! ## Witness 3: Non-degenerate `n = 2` instance of `HeightTheorem` at `u = √8` -/

/-- Unit normal `v = (1, 1, 0, 0) / √2` orthogonal to `eighthFrame`. -/
def eighthNormal : E4 :=
  (1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 ![1, 1, 0, 0]

/-- Two distinct reciprocal labels `y₀ = 0`, `y₁ = (1, -1, 0, 0) / 4` in `spectrum3 eighthNormal eighthFrame`. -/
def eighthLabels2 : Fin 2 → E4 :=
  ![0, (1 / 4 : ℝ) • WithLp.toLp 2 ![1, -1, 0, 0]]

theorem eighthNormal_frame : NormalFrame eighthNormal eighthFrame := by
  refine ⟨?_, eighthFrame_independent, ?_⟩
  · unfold eighthNormal
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnorm : ‖(WithLp.toLp 2 ![1, 1, 0, 0] : E4)‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_four]
      norm_num
    rw [hnorm, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))]
  · intro i
    fin_cases i <;>
      simp [eighthNormal, eighthFrame, PiLp.inner_apply, Fin.sum_univ_four]

theorem eighthLabels2_witness :
    Function.Injective eighthLabels2 ∧
    (∀ i, eighthLabels2 i ∈ spectrum3 eighthNormal eighthFrame) ∧
    (∀ i j, ‖eighthLabels2 i - eighthLabels2 j‖ < 1) ∧
    (∀ j : ℕ, (h1 : 1 ≤ j) → (hj : j ≤ 2) →
      Real.sqrt 8 < minPermWeight eighthLabels2 j hj +
        minPermWeight eighthLabels2 (2 + 1 - j) (by omega)) := by
  have hnorm1 : ‖eighthLabels2 1‖ ^ 2 = 1 / 8 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [eighthLabels2, Fin.sum_univ_four]
    norm_num
  have hdist : ∀ i j : Fin 2, ‖eighthLabels2 i - eighthLabels2 j‖ ^ 2 = if i = j then 0 else 1 / 8 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [eighthLabels2]
    · simpa [eighthLabels2] using hnorm1
    · simpa [eighthLabels2] using hnorm1
  have hpw : ∀ i j : Fin 2, pairWeight eighthLabels2 i j = if i = j then 1 else Real.sqrt (7 / 8) := by
    intro i j
    unfold pairWeight
    rw [hdist i j]
    split_ifs <;> norm_num
  have hlt1 : Real.sqrt (7 / 8) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hge_w : ∀ i j : Fin 2, Real.sqrt (7 / 8) ≤ pairWeight eighthLabels2 i j := by
    intro i j
    rw [hpw i j]
    split_ifs
    · exact hlt1.le
    · exact le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have h0 : ‖eighthLabels2 i - eighthLabels2 j‖ ^ 2 = 0 := by rw [hij, sub_self, norm_zero]; norm_num
    rw [hdist i j, ite_eq_right hne] at h0
    norm_num at h0
  · intro i
    fin_cases i
    · exact ⟨by simp [eighthLabels2], fun r => ⟨0, by simp [eighthLabels2]⟩⟩
    · refine ⟨?_, ?_⟩
      · simp [eighthLabels2, eighthNormal, PiLp.inner_apply, Fin.sum_univ_four]
      · intro r
        fin_cases r
        · refine ⟨1, ?_⟩
          simp [eighthLabels2, eighthFrame, PiLp.inner_apply, Fin.sum_univ_four]
          ring
        · refine ⟨0, ?_⟩
          simp [eighthLabels2, eighthFrame, PiLp.inner_apply, Fin.sum_univ_four]
        · refine ⟨0, ?_⟩
          simp [eighthLabels2, eighthFrame, PiLp.inner_apply, Fin.sum_univ_four]
  · intro i j
    have hsq : ‖eighthLabels2 i - eighthLabels2 j‖ ^ 2 < 1 := by
      rw [hdist i j]; split_ifs <;> norm_num
    nlinarith [norm_nonneg (eighthLabels2 i - eighthLabels2 j)]
  · intro j h1 hj
    have hd1 : (1 : ℝ) ≤ minPermWeight eighthLabels2 1 (by decide) := by
      unfold minPermWeight
      refine Finset.le_inf' _ _ (fun B hB => ?_)
      have hcard : 1 ≤ B.card := (Finset.mem_filter.mp hB).2
      unfold permWeight
      refine Finset.le_inf' _ _ (fun σ _ => ?_)
      rcases eq_or_ne B.card 1 with hc1 | hcne
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
        have hdiag : ∀ t : ({a} : Finset (Fin 2)), pairWeight eighthLabels2 t.1 (σ t).1 = 1 := by
          intro t
          have ht1 : t.1 = a := Finset.mem_singleton.mp t.2
          have ht2 : (σ t).1 = a := Finset.mem_singleton.mp (σ t).2
          rw [ht1, ht2, hpw]; simp
        simp [hdiag]
      · have hc2 : 2 ≤ B.card := by omega
        calc (1 : ℝ) ≤ 2 * Real.sqrt (7 / 8) := by
              have hsq : (1 : ℝ) ≤ (2 * Real.sqrt (7 / 8)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 8)]; norm_num
              nlinarith [Real.sqrt_nonneg (7 / 8)]
          _ ≤ (B.card : ℝ) * Real.sqrt (7 / 8) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) (Real.sqrt_nonneg _)
          _ = ∑ _i : B, Real.sqrt (7 / 8) := by simp
          _ ≤ ∑ i : B, pairWeight eighthLabels2 i.1 (σ i).1 :=
              Finset.sum_le_sum (fun i _ => hge_w i.1 (σ i).1)
    have hd2 : 2 * Real.sqrt (7 / 8) ≤ minPermWeight eighthLabels2 2 le_rfl := by
      unfold minPermWeight
      refine Finset.le_inf' _ _ (fun B hB => ?_)
      have hcard : 2 ≤ B.card := (Finset.mem_filter.mp hB).2
      unfold permWeight
      refine Finset.le_inf' _ _ (fun σ _ => ?_)
      calc 2 * Real.sqrt (7 / 8)
          ≤ (B.card : ℝ) * Real.sqrt (7 / 8) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)
        _ = ∑ _i : B, Real.sqrt (7 / 8) := by simp
        _ ≤ ∑ i : B, pairWeight eighthLabels2 i.1 (σ i).1 :=
            Finset.sum_le_sum (fun i _ => hge_w i.1 (σ i).1)
    have hsum_gt : Real.sqrt 8 < 1 + 2 * Real.sqrt (7 / 8) := by
      have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
      have hsq7 : Real.sqrt (7 / 8) ^ 2 = 7 / 8 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 8)
      have h8_lo : (11 : ℝ) / 4 < Real.sqrt 8 := by nlinarith [Real.sqrt_nonneg 8, hsq8]
      have h7_lo : (93 : ℝ) / 100 < Real.sqrt (7 / 8) := by nlinarith [Real.sqrt_nonneg (7 / 8), hsq7]
      have h8_hi : Real.sqrt 8 < (283 : ℝ) / 100 := by nlinarith [Real.sqrt_nonneg 8, hsq8]
      linarith
    have hj_cases : j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl
    · linarith
    · linarith

end HeightTransforms
