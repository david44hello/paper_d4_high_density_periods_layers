-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.Poisson2D
public import Rotations.PartV_Slots

/-!
# Part VI: Deterministic marked planar equality (Corollary)
Version 1.00. Proves the Part VI Corollary by lifting each marked planar site `(p, w_p)`
to a horizontal translate of `√2 ℤ²` whose reciprocal basis phases both equal `w_p`,
verifying the 4D unit Fourier gap via horizontal Poisson summation, applying Theorem 1
for `D₄` rigidity, and extracting the marked unit square lattice directly from `D₄`.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartVICorollary

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-! ## 1. 4D-to-2D Schwartz slices and iterated Fourier transform -/

/-- Horizontal 2D slice `u ↦ F (embed4 u v)` of a 4D Schwartz function. -/
private def sliceH (F : 𝓢(E4, ℂ)) (v : E2) : 𝓢(E2, ℂ) :=
  let L : E2 →L[ℝ] E4 :=
    { toLinearMap :=
        { toFun := fun u => embed4 u 0
          map_add' := fun a b => by ext i; fin_cases i <;> simp [embed4]
          map_smul' := fun c a => by ext i; fin_cases i <;> simp [embed4] }
      cont := by unfold embed4; fun_prop }
  let Fshift : 𝓢(E4, ℂ) := SchwartzMap.compSubConstCLM ℂ (-embed4 0 v) F
  have hcomp : (fun u : E2 => F (embed4 u v)) = (Fshift : E4 → ℂ) ∘ L := by
    funext u
    change F (embed4 u v) = F (L u - (-embed4 0 v))
    rw [sub_neg_eq_add]; congr 1; ext i; fin_cases i <;> simp [L, embed4]
  have hL_norm : ∀ u : E2, ‖L u‖ = ‖u‖ := fun u => by
    have hsq : ‖L u‖ ^ 2 = ‖u‖ ^ 2 := by
      simp [L, embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]
    nlinarith [hsq, norm_nonneg (L u), norm_nonneg u]
  ⟨fun u => F (embed4 u v), by rw [hcomp]; exact Fshift.smooth'.comp L.contDiff, by
    intro k n
    obtain ⟨C, hC⟩ := Fshift.decay' k n
    refine ⟨C * ‖L‖ ^ n, fun u => ?_⟩
    have hsm : ContDiff ℝ ∞ (Fshift : E4 → ℂ) := Fshift.smooth'
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L hsm u (by exact_mod_cast le_top)]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n (Fshift : E4 → ℂ) (L u)) (fun _ : Fin n => L)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := hC (L u)
    rw [hL_norm u] at h2
    calc ‖u‖ ^ k * ‖(iteratedFDeriv ℝ n (Fshift : E4 → ℂ) (L u)).compContinuousLinearMap fun _ => L‖
        ≤ ‖u‖ ^ k * (‖iteratedFDeriv ℝ n (Fshift : E4 → ℂ) (L u)‖ * ‖L‖ ^ n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (‖u‖ ^ k * ‖iteratedFDeriv ℝ n (Fshift : E4 → ℂ) (L u)‖) * ‖L‖ ^ n := by ring
      _ ≤ C * ‖L‖ ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)⟩

/-- Transverse 2D slice `y ↦ F (embed4 a y)` of a 4D Schwartz function. -/
private def sliceT (F : 𝓢(E4, ℂ)) (a : E2) : 𝓢(E2, ℂ) :=
  let L : E2 →L[ℝ] E4 :=
    { toLinearMap :=
        { toFun := fun y => embed4 0 y
          map_add' := fun b c => by ext i; fin_cases i <;> simp [embed4]
          map_smul' := fun c b => by ext i; fin_cases i <;> simp [embed4] }
      cont := by unfold embed4; fun_prop }
  let Fshift : 𝓢(E4, ℂ) := SchwartzMap.compSubConstCLM ℂ (-embed4 a 0) F
  have hcomp : (fun y : E2 => F (embed4 a y)) = (Fshift : E4 → ℂ) ∘ L := by
    funext y
    change F (embed4 a y) = F (L y - (-embed4 a 0))
    rw [sub_neg_eq_add]; congr 1; ext i; fin_cases i <;> simp [L, embed4]
  have hL_norm : ∀ y : E2, ‖L y‖ = ‖y‖ := fun y => by
    have hsq : ‖L y‖ ^ 2 = ‖y‖ ^ 2 := by
      simp [L, embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]
    nlinarith [hsq, norm_nonneg (L y), norm_nonneg y]
  ⟨fun y => F (embed4 a y), by rw [hcomp]; exact Fshift.smooth'.comp L.contDiff, by
    intro k n
    obtain ⟨C, hC⟩ := Fshift.decay' k n
    refine ⟨C * ‖L‖ ^ n, fun y => ?_⟩
    have hsm : ContDiff ℝ ∞ (Fshift : E4 → ℂ) := Fshift.smooth'
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L hsm y (by exact_mod_cast le_top)]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n (Fshift : E4 → ℂ) (L y)) (fun _ : Fin n => L)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := hC (L y)
    rw [hL_norm y] at h2
    calc ‖y‖ ^ k * ‖(iteratedFDeriv ℝ n (Fshift : E4 → ℂ) (L y)).compContinuousLinearMap fun _ => L‖
        ≤ ‖y‖ ^ k * (‖iteratedFDeriv ℝ n (Fshift : E4 → ℂ) (L y)‖ * ‖L‖ ^ n) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (‖y‖ ^ k * ‖iteratedFDeriv ℝ n (Fshift : E4 → ℂ) (L y)‖) * ‖L‖ ^ n := by ring
      _ ≤ C * ‖L‖ ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)⟩

/-- Iterated 2D+2D formula for the 4D Fourier transform of `f : 𝓢(E4, ℂ)`. -/
private lemma fourier_E4_eq_iterated (f : 𝓢(E4, ℂ)) (u v : E2) :
    (𝓕 f) (embed4 u v) =
      ∫ a : E2, Complex.exp (((-2 * Real.pi * ⟪a, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        (𝓕 (sliceT f a)) v := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  let e : E4 ≃ᵐ E2 × E2 :=
    Poisson2D.splitE4.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (E2 × E2)).symm
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp (U := E2) (V := E2)).comp Poisson2D.splitE4.measurePreserving
  let H : E2 × E2 → ℂ := fun p =>
    Complex.exp (((-2 * Real.pi * (⟪p.1, u⟫_ℝ + ⟪p.2, v⟫_ℝ) : ℝ) : ℂ) * Complex.I) *
      f (embed4 p.1 p.2)
  have hHeq : ∀ z : E4,
      Complex.exp (((-2 * Real.pi * ⟪z, embed4 u v⟫_ℝ : ℝ) : ℂ) * Complex.I) • f z = H (e z) := fun z => by
    have hez : e z = (projH z, projT z) := rfl
    have hz : embed4 (projH z) (projT z) = z := by ext i; fin_cases i <;> rfl
    have hip : ⟪z, embed4 u v⟫_ℝ = ⟪projH z, u⟫_ℝ + ⟪projT z, v⟫_ℝ := by
      simp [embed4, projH, projT, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two]; ring
    dsimp [H]; rw [hez, hz, hip]
  simp_rw [hHeq]
  rw [hmp.integral_comp e.measurableEmbedding H]
  have hintH : Integrable H (volume.prod volume) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    refine f.integrable.norm.mono' (by
      have hcont : Continuous (fun z : E4 => H (e z)) := by
        simp_rw [← hHeq]; exact (Continuous.cexp (by fun_prop)).smul f.continuous
      exact hcont.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply]
    rw [← hHeq z, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_prod H hintH]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [H]
  change Complex.exp (((-2 * Real.pi * (⟪a, u⟫_ℝ + ⟪y, v⟫_ℝ) : ℝ) : ℂ) * Complex.I) * f (embed4 a y) =
    Complex.exp (((-2 * Real.pi * ⟪a, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((-2 * Real.pi * ⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I) • f (embed4 a y))
  rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Horizontal inverse Fourier transform of `sliceH (𝓕 f) v` equals `a ↦ (𝓕 (sliceT f a)) v`. -/
private lemma fourierInv_sliceH_eq (f : 𝓢(E4, ℂ)) (hf_supp : HasCompactSupport f) (v a : E2) :
    (𝓕⁻ (sliceH (𝓕 f) v)) a = (𝓕 (sliceT f a)) v := by
  let g : E2 → ℂ := fun x => (𝓕 (sliceT f x)) v
  obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : E4)
  set R' : ℝ := max 0 R
  have hf_zero : ∀ x y : E2, R' < ‖x‖ ∨ R' < ‖y‖ → f (embed4 x y) = 0 := by
    intro x y hxy
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hnorm := Metric.mem_closedBall.mp (hR hm)
    rw [dist_zero_right] at hnorm
    have hsq : ‖embed4 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]; ring
    have hR' : R ≤ R' := le_max_right 0 R
    have h0R' : 0 ≤ R' := le_max_left 0 R
    rcases hxy with hx | hy
    · have : R' ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      nlinarith [hsq, hnorm, norm_nonneg (embed4 x y), sq_nonneg ‖y‖]
    · have : R' ^ 2 < ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      nlinarith [hsq, hnorm, norm_nonneg (embed4 x y), sq_nonneg ‖x‖]
  have hg_cont : Continuous g := by
    have heq : g = fun x : E2 => ∫ y : E2,
        Complex.exp (((-2 * Real.pi * ⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I) * f (embed4 x y) := by
      funext x; dsimp [g]; rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); rfl
    rw [heq]
    obtain ⟨M, hM⟩ := hf_supp.isCompact.exists_bound_of_continuousOn f.continuous.continuousOn
    let B : E2 → ℝ := (Metric.closedBall (0 : E2) R').indicator (fun _ => max 0 M)
    have hB_int : Integrable B volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    refine continuous_of_dominated (bound := B)
      (fun x => ((Continuous.cexp (by fun_prop)).mul
        (f.continuous.comp (by unfold embed4; fun_prop))).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun y => ?_) hB_int
      (Filter.Eventually.of_forall fun y =>
        continuous_const.mul (f.continuous.comp (by unfold embed4; fun_prop)))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    by_cases hy : y ∈ Metric.closedBall (0 : E2) R'
    · dsimp only [B]; rw [Set.indicator_of_mem hy]
      by_cases hm : embed4 x y ∈ tsupport f
      · exact le_trans (hM _ hm) (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_left _ _
    · dsimp only [B]; rw [Set.indicator_of_notMem hy]
      have hgt : R' < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      rw [hf_zero x y (Or.inr hgt), norm_zero]
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) R') fun x hx => ?_
    have hgt : R' < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    dsimp [g]; rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    have h0 : ∀ y : E2, Complex.exp (((-2 * Real.pi * ⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        sliceT f x y = 0 := fun y => by
      change Complex.exp _ • f (embed4 x y) = 0
      rw [hf_zero x y (Or.inl hgt), smul_zero]
    simp_rw [h0]; exact integral_zero _ _
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
  have hFg : 𝓕 g = (sliceH (𝓕 f) v : E2 → ℂ) := by
    funext u
    rw [Real.fourier_eq']
    change (∫ x : E2, Complex.exp (((-2 * Real.pi * ⟪x, u⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (𝓕 (sliceT f x)) v) = (𝓕 f) (embed4 u v)
    rw [fourier_E4_eq_iterated f u v]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); rfl
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int (by rw [hFg]; exact (sliceH (𝓕 f) v).integrable)) a
  rw [SchwartzMap.fourierInv_coe, ← hFg]
  exact hinv

/-! ## 2. Elementary linear part of an affine isometry and `D₄` orthogonal complement -/

/-- Linear part `O : E4 ≃ₗᵢ[ℝ] E4` of an isometry equivalence `g : E4 ≃ᵢ E4` (`g x = O x + g 0`). -/
private lemma isometryEquiv_linearPart (g : E4 ≃ᵢ E4) :
    ∃ O : E4 ≃ₗᵢ[ℝ] E4, ∀ x : E4, g x = O x + g 0 := by
  let f : E4 → E4 := fun x => g x - g 0
  let fInv : E4 → E4 := fun y => g.symm (y + g 0)
  have hf_norm : ∀ x : E4, ‖f x‖ = ‖x‖ := fun x => by
    dsimp [f]; rw [← dist_eq_norm, g.dist_eq, dist_zero_right]
  have hf_sub : ∀ x y : E4, ‖f x - f y‖ = ‖x - y‖ := fun x y => by
    dsimp [f]; rw [sub_sub_sub_cancel_right, ← dist_eq_norm, g.dist_eq, dist_eq_norm]
  have hf_inner : ∀ x y : E4, ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    have h1 := norm_sub_sq_real (f x) (f y)
    have h2 := norm_sub_sq_real x y
    rw [hf_sub, hf_norm, hf_norm] at h1
    linarith
  have hf_add : ∀ x y : E4, f (x + y) = f x + f y := fun x y => by
    apply sub_eq_zero.mp; rw [← norm_eq_zero]
    have hsq : ‖f (x + y) - (f x + f y)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hf_inner]
      ring
    nlinarith [hsq, norm_nonneg (f (x + y) - (f x + f y))]
  have hf_smul : ∀ (c : ℝ) (x : E4), f (c • x) = c • f x := fun c x => by
    apply sub_eq_zero.mp; rw [← norm_eq_zero]
    have hsq : ‖f (c • x) - c • f x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, hf_inner]
      ring
    nlinarith [hsq, norm_nonneg (f (c • x) - c • f x)]
  refine ⟨{
    toLinearEquiv :=
      { toFun := f
        invFun := fInv
        map_add' := hf_add
        map_smul' := hf_smul
        left_inv := fun x => by dsimp [f, fInv]; rw [sub_add_cancel, g.symm_apply_apply]
        right_inv := fun y => by dsimp [f, fInv]; rw [g.apply_symm_apply, add_sub_cancel_right] }
    norm_map' := hf_norm }, fun x => by change g x = (g x - g 0) + g 0; abel⟩

/-- Standard basis vector `e_i` in `E4`. -/
private def std4 (i : Fin 4) : E4 :=
  WithLp.toLp 2 (fun j : Fin 4 => if j = i then (1 : ℝ) else 0)

private lemma inner_intVec4_std4 (z : Fin 4 → ℤ) (i : Fin 4) :
    ⟪intVec4 z, std4 i⟫_ℝ = (z i : ℝ) := by
  simp [intVec4, std4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma inner_std4_std4 (i j : Fin 4) :
    ⟪std4 i, std4 j⟫_ℝ = if i = j then 1 else 0 := by
  simp [std4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, eq_comm]

set_option maxHeartbeats 600000 in
/-- For any two orthogonal norm-`√2` vectors `intVec4 z₁, intVec4 z₂` in `ℤ⁴`, their orthogonal
complement in `ℝ⁴` has an orthonormal basis `(u₁, u₂)` such that projecting `D₄` onto `span(u₁, u₂)`
yields the exact unit square lattice `ℤ u₁ + ℤ u₂`, and for every `z ∈ D₄` the parity of
`⟪z, z₁⟫` equals the parity of `⟪z, u₁⟫ + ⟪z, u₂⟫`. -/
private lemma d4_perp_square_basis (z₁ z₂ : Fin 4 → ℤ)
    (h1 : ∑ i : Fin 4, z₁ i ^ 2 = 2)
    (h2 : ∑ i : Fin 4, z₂ i ^ 2 = 2)
    (horth : ∑ i : Fin 4, z₁ i * z₂ i = 0) :
    ∃ u₁ u₂ : E4,
      ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧ ⟪u₁, u₂⟫_ℝ = 0 ∧
      ⟪u₁, intVec4 z₁⟫_ℝ = 0 ∧ ⟪u₁, intVec4 z₂⟫_ℝ = 0 ∧
      ⟪u₂, intVec4 z₁⟫_ℝ = 0 ∧ ⟪u₂, intVec4 z₂⟫_ℝ = 0 ∧
      (∀ z : Fin 4 → ℤ, Even (∑ i : Fin 4, z i) →
        ∃ a b : ℤ, ⟪intVec4 z, u₁⟫_ℝ = (a : ℝ) ∧ ⟪intVec4 z, u₂⟫_ℝ = (b : ℝ) ∧
          Even ((∑ i : Fin 4, z i * z₁ i) - (a + b))) ∧
      (∀ a b : ℤ, ∃ z : Fin 4 → ℤ, Even (∑ i : Fin 4, z i) ∧
        ⟪intVec4 z, u₁⟫_ℝ = (a : ℝ) ∧ ⟪intVec4 z, u₂⟫_ℝ = (b : ℝ)) := by
  -- Every coordinate of `z₁, z₂` lies in `{-1, 0, 1}`, and `z₁` has two nonzero and two zero entries.
  have h1_sum : z₁ 0 ^ 2 + z₁ 1 ^ 2 + z₁ 2 ^ 2 + z₁ 3 ^ 2 = 2 := by
    simpa [Fin.sum_univ_four] using h1
  have h2_sum : z₂ 0 ^ 2 + z₂ 1 ^ 2 + z₂ 2 ^ 2 + z₂ 3 ^ 2 = 2 := by
    simpa [Fin.sum_univ_four] using h2
  have hint_bd : ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 → a = 1 ∨ a = -1 ∨ a = 0 := by
    intro a b c d hsum
    have hle : a ^ 2 ≤ 2 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    by_contra h; push Not at h
    have hge : a ≤ -2 ∨ 2 ≤ a := by omega
    rcases hge with h1 | h1 <;> nlinarith
  have h1_bd : ∀ i : Fin 4, z₁ i = 1 ∨ z₁ i = -1 ∨ z₁ i = 0 := fun i => by
    fin_cases i
    · exact hint_bd (z₁ 0) (z₁ 1) (z₁ 2) (z₁ 3) (by linarith)
    · exact hint_bd (z₁ 1) (z₁ 0) (z₁ 2) (z₁ 3) (by linarith)
    · exact hint_bd (z₁ 2) (z₁ 0) (z₁ 1) (z₁ 3) (by linarith)
    · exact hint_bd (z₁ 3) (z₁ 0) (z₁ 1) (z₁ 2) (by linarith)
  have h2_bd : ∀ i : Fin 4, z₂ i = 1 ∨ z₂ i = -1 ∨ z₂ i = 0 := fun i => by
    fin_cases i
    · exact hint_bd (z₂ 0) (z₂ 1) (z₂ 2) (z₂ 3) (by linarith)
    · exact hint_bd (z₂ 1) (z₂ 0) (z₂ 2) (z₂ 3) (by linarith)
    · exact hint_bd (z₂ 2) (z₂ 0) (z₂ 1) (z₂ 3) (by linarith)
    · exact hint_bd (z₂ 3) (z₂ 0) (z₂ 1) (z₂ 2) (by linarith)
  -- Find a permutation `σ : Fin 4 ≃ Fin 4` putting the two nonzero coordinates of `z₁` at `σ 0, σ 1`!
  have hnz_bd : ∀ i : Fin 4, z₁ i ≠ 0 → (z₁ i = 1 ∨ z₁ i = -1) ∧ z₁ i ^ 2 = 1 := fun i hne => by
    rcases h1_bd i with h | h | h
    · exact ⟨Or.inl h, by rw [h]; norm_num⟩
    · exact ⟨Or.inr h, by rw [h]; norm_num⟩
    · exact absurd h hne
  have hex_perm : ∃ σ : Fin 4 ≃ Fin 4,
      (z₁ (σ 0) = 1 ∨ z₁ (σ 0) = -1) ∧ (z₁ (σ 1) = 1 ∨ z₁ (σ 1) = -1) ∧
      z₁ (σ 2) = 0 ∧ z₁ (σ 3) = 0 := by
    by_cases h0 : z₁ 0 = 0 <;> by_cases h1' : z₁ 1 = 0 <;>
      by_cases h2' : z₁ 2 = 0 <;> by_cases h3' : z₁ 3 = 0
    · rw [h0, h1', h2', h3'] at h1_sum; norm_num at h1_sum
    · have := (hnz_bd 3 h3').2; rw [h0, h1', h2', this] at h1_sum; norm_num at h1_sum
    · have := (hnz_bd 2 h2').2; rw [h0, h1', h3', this] at h1_sum; norm_num at h1_sum
    · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3),
        by simpa [Equiv.swap_apply_def] using (hnz_bd 2 h2').1,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 3 h3').1,
        by simpa [Equiv.swap_apply_def] using h0,
        by simpa [Equiv.swap_apply_def] using h1'⟩
    · have := (hnz_bd 1 h1').2; rw [h0, h2', h3', this] at h1_sum; norm_num at h1_sum
    · exact ⟨Equiv.swap 0 3,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 3 h3').1,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 1 h1').1,
        by simpa [Equiv.swap_apply_def] using h2',
        by simpa [Equiv.swap_apply_def] using h0⟩
    · exact ⟨Equiv.swap 0 2,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 2 h2').1,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 1 h1').1,
        by simpa [Equiv.swap_apply_def] using h0,
        by simpa [Equiv.swap_apply_def] using h3'⟩
    · have h1s := (hnz_bd 1 h1').2; have h2s := (hnz_bd 2 h2').2; have h3s := (hnz_bd 3 h3').2
      rw [h0, h1s, h2s, h3s] at h1_sum; norm_num at h1_sum
    · have := (hnz_bd 0 h0).2; rw [h1', h2', h3', this] at h1_sum; norm_num at h1_sum
    · exact ⟨Equiv.swap 1 3,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 0 h0).1,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 3 h3').1,
        by simpa [Equiv.swap_apply_def] using h2',
        by simpa [Equiv.swap_apply_def] using h1'⟩
    · exact ⟨Equiv.swap 1 2,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 0 h0).1,
        by simpa [Equiv.swap_apply_def] using (hnz_bd 2 h2').1,
        by simpa [Equiv.swap_apply_def] using h1',
        by simpa [Equiv.swap_apply_def] using h3'⟩
    · have h0s := (hnz_bd 0 h0).2; have h2s := (hnz_bd 2 h2').2; have h3s := (hnz_bd 3 h3').2
      rw [h1', h0s, h2s, h3s] at h1_sum; norm_num at h1_sum
    · exact ⟨Equiv.refl (Fin 4), (hnz_bd 0 h0).1, (hnz_bd 1 h1').1, h2', h3'⟩
    · have h0s := (hnz_bd 0 h0).2; have h1s := (hnz_bd 1 h1').2; have h3s := (hnz_bd 3 h3').2
      rw [h2', h0s, h1s, h3s] at h1_sum; norm_num at h1_sum
    · have h0s := (hnz_bd 0 h0).2; have h1s := (hnz_bd 1 h1').2; have h2s := (hnz_bd 2 h2').2
      rw [h3', h0s, h1s, h2s] at h1_sum; norm_num at h1_sum
    · have h0s := (hnz_bd 0 h0).2; have h1s := (hnz_bd 1 h1').2
      have h2s := (hnz_bd 2 h2').2; have h3s := (hnz_bd 3 h3').2
      rw [h0s, h1s, h2s, h3s] at h1_sum; norm_num at h1_sum
  obtain ⟨σ, hs0, hs1, hz1_2, hz1_3⟩ := hex_perm
  have h1_σ : z₁ (σ 0) ^ 2 + z₁ (σ 1) ^ 2 + z₁ (σ 2) ^ 2 + z₁ (σ 3) ^ 2 = 2 := by
    have := Equiv.sum_comp σ (fun i => z₁ i ^ 2); simpa [Fin.sum_univ_four] using this.trans h1
  have h2_σ : z₂ (σ 0) ^ 2 + z₂ (σ 1) ^ 2 + z₂ (σ 2) ^ 2 + z₂ (σ 3) ^ 2 = 2 := by
    have := Equiv.sum_comp σ (fun i => z₂ i ^ 2); simpa [Fin.sum_univ_four] using this.trans h2
  have horth_σ : z₁ (σ 0) * z₂ (σ 0) + z₁ (σ 1) * z₂ (σ 1) +
      z₁ (σ 2) * z₂ (σ 2) + z₁ (σ 3) * z₂ (σ 3) = 0 := by
    have := Equiv.sum_comp σ (fun i => z₁ i * z₂ i); simpa [Fin.sum_univ_four] using this.trans horth
  have hz2_eq_sq : z₂ (σ 0) ^ 2 = z₂ (σ 1) ^ 2 := by
    rw [hz1_2, hz1_3] at horth_σ
    rcases hs0 with h0 | h0 <;> rcases hs1 with h1' | h1' <;>
      (rw [h0, h1'] at horth_σ; have hpm : z₂ (σ 0) = z₂ (σ 1) ∨ z₂ (σ 0) = -z₂ (σ 1) := by omega
       rcases hpm with h | h
       · rw [h]
       · rw [h]; ring)
  have hsum_z : ∀ z : Fin 4 → ℤ,
      ∑ i : Fin 4, z i = z (σ 0) + z (σ 1) + z (σ 2) + z (σ 3) := fun z => by
    rw [← Equiv.sum_comp σ z, Fin.sum_univ_four]
  have hsum_zz1 : ∀ z : Fin 4 → ℤ,
      ∑ i : Fin 4, z i * z₁ i = z (σ 0) * z₁ (σ 0) + z (σ 1) * z₁ (σ 1) := fun z => by
    rw [← Equiv.sum_comp σ (fun i => z i * z₁ i), Fin.sum_univ_four, hz1_2, hz1_3]; ring
  have h_even_pm : ∀ (s x : ℤ), (s = 1 ∨ s = -1) → Even (x * s - x) := fun s x hs => by
    rcases hs with rfl | rfl
    · exact ⟨0, by ring⟩
    · exact ⟨-x, by ring⟩
  by_cases hcase : z₂ (σ 0) ≠ 0
  · -- Case A: `supp(z₂) = {σ 0, σ 1}`, so `z₂ (σ 2) = z₂ (σ 3) = 0`!
    have hz2_01 : z₂ (σ 0) ^ 2 = 1 ∧ z₂ (σ 1) ^ 2 = 1 := by
      rcases h2_bd (σ 0) with h | h | h
      · exact ⟨by rw [h]; norm_num, by rw [← hz2_eq_sq, h]; norm_num⟩
      · exact ⟨by rw [h]; norm_num, by rw [← hz2_eq_sq, h]; norm_num⟩
      · exact absurd h hcase
    have hz2_2 : z₂ (σ 2) = 0 := by nlinarith [h2_σ, hz2_01.1, hz2_01.2, sq_nonneg (z₂ (σ 3))]
    have hz2_3 : z₂ (σ 3) = 0 := by nlinarith [h2_σ, hz2_01.1, hz2_01.2, sq_nonneg (z₂ (σ 2))]
    refine ⟨std4 (σ 2), std4 (σ 3), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hsq : ‖std4 (σ 2)‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_std4_std4]; simp
      nlinarith [hsq, norm_nonneg (std4 (σ 2))]
    · have hsq : ‖std4 (σ 3)‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_std4_std4]; simp
      nlinarith [hsq, norm_nonneg (std4 (σ 3))]
    · rw [inner_std4_std4, ite_eq_right (σ.injective.ne (by decide))]
    · rw [real_inner_comm, inner_intVec4_std4, hz1_2, Int.cast_zero]
    · rw [real_inner_comm, inner_intVec4_std4, hz2_2, Int.cast_zero]
    · rw [real_inner_comm, inner_intVec4_std4, hz1_3, Int.cast_zero]
    · rw [real_inner_comm, inner_intVec4_std4, hz2_3, Int.cast_zero]
    · intro z hze
      refine ⟨z (σ 2), z (σ 3), inner_intVec4_std4 z (σ 2), inner_intVec4_std4 z (σ 3), ?_⟩
      rw [hsum_zz1]; rw [hsum_z] at hze
      obtain ⟨k, hk⟩ := hze
      rcases hs0 with h0 | h0 <;> rcases hs1 with h1' | h1'
      · rw [h0, h1']; exact ⟨k - z (σ 2) - z (σ 3), by omega⟩
      · rw [h0, h1']; exact ⟨k - z (σ 1) - z (σ 2) - z (σ 3), by omega⟩
      · rw [h0, h1']; exact ⟨k - z (σ 0) - z (σ 2) - z (σ 3), by omega⟩
      · rw [h0, h1']; exact ⟨k - z (σ 0) - z (σ 1) - z (σ 2) - z (σ 3), by omega⟩
    · intro a b
      let z : Fin 4 → ℤ := fun i =>
        if i = σ 0 then a + b else if i = σ 2 then a else if i = σ 3 then b else 0
      refine ⟨z, ?_, ?_, ?_⟩
      · rw [hsum_z]
        have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
        have hne03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
        have hne10 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
        have hne13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
        have hne23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
        simp only [z, ite_true, if_neg hne10, if_neg hne12, if_neg hne13,
          if_neg hne02.symm, if_neg hne03.symm, if_neg hne23.symm]
        exact ⟨a + b, by ring⟩
      · rw [inner_intVec4_std4]
        have hne20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
        simp [z, hne20]
      · rw [inner_intVec4_std4]
        have hne30 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
        have hne32 : σ 3 ≠ σ 2 := σ.injective.ne (by decide)
        simp [z, hne30, hne32]
  · -- Case B: `z₂ (σ 0) = z₂ (σ 1) = 0`, so `supp(z₂) = {σ 2, σ 3}`!
    push Not at hcase
    have hz2_1 : z₂ (σ 1) = 0 := by nlinarith [hz2_eq_sq, hcase]
    have hs2 : z₂ (σ 2) = 1 ∨ z₂ (σ 2) = -1 := by
      rcases h2_bd (σ 2) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have : z₂ (σ 3) ^ 2 = 2 := by rw [hcase, hz2_1, h] at h2_σ; linarith
        rcases h2_bd (σ 3) with h3 | h3 | h3 <;> (rw [h3] at this; norm_num at this)
    have hs3 : z₂ (σ 3) = 1 ∨ z₂ (σ 3) = -1 := by
      rcases h2_bd (σ 3) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have : z₂ (σ 2) ^ 2 = 2 := by rw [hcase, hz2_1, h] at h2_σ; linarith
        rcases hs2 with h2' | h2' <;> (rw [h2'] at this; norm_num at this)
    set s0 : ℤ := z₁ (σ 0)
    set s1 : ℤ := z₁ (σ 1)
    set s2 : ℤ := z₂ (σ 2)
    set s3 : ℤ := z₂ (σ 3)
    have hs0_sq : (s0 : ℝ) ^ 2 = 1 := by rcases hs0 with h | h <;> simp [s0, h]
    have hs1_sq : (s1 : ℝ) ^ 2 = 1 := by rcases hs1 with h | h <;> simp [s1, h]
    have hs2_sq : (s2 : ℝ) ^ 2 = 1 := by rcases hs2 with h | h <;> simp [s2, h]
    have hs3_sq : (s3 : ℝ) ^ 2 = 1 := by rcases hs3 with h | h <;> simp [s3, h]
    let u₁ : E4 := (1 / 2 : ℝ) • ((s0 : ℝ) • std4 (σ 0) - (s1 : ℝ) • std4 (σ 1) +
      (s2 : ℝ) • std4 (σ 2) - (s3 : ℝ) • std4 (σ 3))
    let u₂ : E4 := (1 / 2 : ℝ) • ((s0 : ℝ) • std4 (σ 0) - (s1 : ℝ) • std4 (σ 1) -
      (s2 : ℝ) • std4 (σ 2) + (s3 : ℝ) • std4 (σ 3))
    have h_ip_u1 : ∀ z : Fin 4 → ℤ,
        ⟪intVec4 z, u₁⟫_ℝ = (((s0 * z (σ 0) - s1 * z (σ 1) + s2 * z (σ 2) - s3 * z (σ 3) : ℤ) : ℝ) / 2) := by
      intro z
      simp only [u₁, inner_smul_right, inner_sub_right, inner_add_right, inner_intVec4_std4]
      push_cast; ring
    have h_ip_u2 : ∀ z : Fin 4 → ℤ,
        ⟪intVec4 z, u₂⟫_ℝ = (((s0 * z (σ 0) - s1 * z (σ 1) - s2 * z (σ 2) + s3 * z (σ 3) : ℤ) : ℝ) / 2) := by
      intro z
      simp only [u₂, inner_smul_right, inner_sub_right, inner_add_right, inner_intVec4_std4]
      push_cast; ring
    have hcoord_u1 : ∀ j : Fin 4, u₁ (σ j) =
        match j with | 0 => (s0 : ℝ) / 2 | 1 => -(s1 : ℝ) / 2 | 2 => (s2 : ℝ) / 2 | 3 => -(s3 : ℝ) / 2 := by
      intro j; fin_cases j <;>
        simp [u₁, std4, σ.injective.eq_iff] <;> ring
    have hcoord_u2 : ∀ j : Fin 4, u₂ (σ j) =
        match j with | 0 => (s0 : ℝ) / 2 | 1 => -(s1 : ℝ) / 2 | 2 => -(s2 : ℝ) / 2 | 3 => (s3 : ℝ) / 2 := by
      intro j; fin_cases j <;>
        simp [u₂, std4, σ.injective.eq_iff] <;> ring
    have hinner_σ : ∀ x y : E4, ⟪x, y⟫_ℝ =
        x (σ 0) * y (σ 0) + x (σ 1) * y (σ 1) + x (σ 2) * y (σ 2) + x (σ 3) * y (σ 3) := fun x y => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Equiv.sum_comp σ, Fin.sum_univ_four]
      simp only [star_trivial]; ring
    refine ⟨u₁, u₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hsq : ‖u₁‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner_σ, hcoord_u1 0, hcoord_u1 1, hcoord_u1 2, hcoord_u1 3]
        nlinarith [hs0_sq, hs1_sq, hs2_sq, hs3_sq]
      nlinarith [hsq, norm_nonneg u₁]
    · have hsq : ‖u₂‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner_σ, hcoord_u2 0, hcoord_u2 1, hcoord_u2 2, hcoord_u2 3]
        nlinarith [hs0_sq, hs1_sq, hs2_sq, hs3_sq]
      nlinarith [hsq, norm_nonneg u₂]
    · rw [hinner_σ, hcoord_u1 0, hcoord_u1 1, hcoord_u1 2, hcoord_u1 3,
        hcoord_u2 0, hcoord_u2 1, hcoord_u2 2, hcoord_u2 3]
      nlinarith [hs0_sq, hs1_sq, hs2_sq, hs3_sq]
    · rw [real_inner_comm, h_ip_u1, hz1_2, hz1_3]
      push_cast; nlinarith [hs0_sq, hs1_sq]
    · rw [real_inner_comm, h_ip_u1, hcase, hz2_1]
      push_cast; nlinarith [hs2_sq, hs3_sq]
    · rw [real_inner_comm, h_ip_u2, hz1_2, hz1_3]
      push_cast; nlinarith [hs0_sq, hs1_sq]
    · rw [real_inner_comm, h_ip_u2, hcase, hz2_1]
      push_cast; nlinarith [hs2_sq, hs3_sq]
    · intro z hze
      rw [hsum_z] at hze
      obtain ⟨k, hk⟩ := hze
      obtain ⟨k0, hk0⟩ := h_even_pm s0 (z (σ 0)) hs0
      obtain ⟨k1, hk1⟩ := h_even_pm s1 (z (σ 1)) hs1
      obtain ⟨k2, hk2⟩ := h_even_pm s2 (z (σ 2)) hs2
      obtain ⟨k3, hk3⟩ := h_even_pm s3 (z (σ 3)) hs3
      set f1 : ℤ := s0 * z (σ 0) - s1 * z (σ 1)
      set f2 : ℤ := s2 * z (σ 2) - s3 * z (σ 3)
      have hev1 : ∃ a : ℤ, f1 + f2 = 2 * a :=
        ⟨k + k0 - k1 + k2 - k3 - z (σ 1) - z (σ 3), by dsimp [f1, f2]; linarith⟩
      have hev2 : ∃ b : ℤ, f1 - f2 = 2 * b :=
        ⟨k + k0 - k1 - k2 + k3 - z (σ 1) - z (σ 2), by dsimp [f1, f2]; linarith⟩
      obtain ⟨a, ha⟩ := hev1
      obtain ⟨b, hb⟩ := hev2
      refine ⟨a, b, ?_, ?_, ?_⟩
      · rw [h_ip_u1]
        have heq1 : s0 * z (σ 0) - s1 * z (σ 1) + s2 * z (σ 2) - s3 * z (σ 3) = 2 * a := by
          dsimp [f1, f2] at ha; linarith
        rw [heq1]; push_cast; ring
      · rw [h_ip_u2]
        have heq2 : s0 * z (σ 0) - s1 * z (σ 1) - s2 * z (σ 2) + s3 * z (σ 3) = 2 * b := by
          dsimp [f1, f2] at hb; linarith
        rw [heq2]; push_cast; ring
      · rw [hsum_zz1]
        have hab : a + b = f1 := by linarith
        rw [hab]
        exact ⟨z (σ 1) * s1, by dsimp [f1, s0, s1]; ring⟩
    · intro a b
      let z : Fin 4 → ℤ := fun i =>
        if i = σ 0 then s0 * (a + b) else if i = σ 2 then s2 * (a - b) else 0
      have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
      have hne10 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
      have hne30 : σ 3 ≠ σ 0 := σ.injective.ne (by decide)
      have hne32 : σ 3 ≠ σ 2 := σ.injective.ne (by decide)
      have hz0 : z (σ 0) = s0 * (a + b) := by simp [z]
      have hz1 : z (σ 1) = 0 := by simp [z, hne10, hne12]
      have hz2 : z (σ 2) = s2 * (a - b) := by simp [z, hne02.symm]
      have hz3 : z (σ 3) = 0 := by simp [z, hne30, hne32]
      refine ⟨z, ?_, ?_, ?_⟩
      · rw [hsum_z, hz0, hz1, hz2, hz3]
        have hs0' : s0 = 1 ∨ s0 = -1 := hs0
        have hs2' : s2 = 1 ∨ s2 = -1 := hs2
        rcases hs0' with h0 | h0 <;> rcases hs2' with h2' | h2'
        · rw [h0, h2']; exact ⟨a, by ring⟩
        · rw [h0, h2']; exact ⟨b, by ring⟩
        · rw [h0, h2']; exact ⟨-b, by ring⟩
        · rw [h0, h2']; exact ⟨-a, by ring⟩
      · rw [h_ip_u1, hz0, hz1, hz2, hz3]
        push_cast
        have h1 : (s0 : ℝ) * ((s0 : ℝ) * ((a : ℝ) + (b : ℝ))) = (a : ℝ) + (b : ℝ) := by
          rw [← mul_assoc, ← sq, hs0_sq, one_mul]
        have h2 : (s2 : ℝ) * ((s2 : ℝ) * ((a : ℝ) - (b : ℝ))) = (a : ℝ) - (b : ℝ) := by
          rw [← mul_assoc, ← sq, hs2_sq, one_mul]
        linarith
      · rw [h_ip_u2, hz0, hz1, hz2, hz3]
        push_cast
        have h1 : (s0 : ℝ) * ((s0 : ℝ) * ((a : ℝ) + (b : ℝ))) = (a : ℝ) + (b : ℝ) := by
          rw [← mul_assoc, ← sq, hs0_sq, one_mul]
        have h2 : (s2 : ℝ) * ((s2 : ℝ) * ((a : ℝ) - (b : ℝ))) = (a : ℝ) - (b : ℝ) := by
          rw [← mul_assoc, ← sq, hs2_sq, one_mul]
        linarith

/-! ## 3. Main Corollary proof -/

set_option maxHeartbeats 800000 in
/-- Proof of **Corollary** (Part VI) from Theorem 1 (`PartVSlots.theorem_1_proof`). -/
theorem corollary_marked_planar_proof
    (hY : Input_Y) (hJ : Input_J) (hK : Input_K) (hH : Input_H)
    (ν : Config2) (w : ν.Site → ℂ)
    (hb : ν.TranslationBounded2) (hg : ν.PlanarGap 1)
    (hm : ν.MarkedGap w (1 / Real.sqrt 2)) :
    Config2.IsMarkedSquare ν w := by
  -- Step 1: Build horizontal lattice `√2 ℤ²`, phase offsets `offset p`, and 4D lifted `Config` `X`!
  let b₀ : Frame2 := ![WithLp.toLp 2 ![Real.sqrt 2, 0], WithLp.toLp 2 ![0, Real.sqrt 2]]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdet_b0 : det2 b₀ = 2 := by
    simp [det2, b₀]
  have harea_b0 : area2 b₀ = 2 := by rw [area2, hdet_b0]; norm_num
  have hb0_indep : LinearIndependent ℝ b₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : E2 => v 0) hc
    have h1 := congrArg (fun v : E2 => v 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, b₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      add_zero, zero_add] at h0 h1
    have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_right hpos
    · exact (mul_eq_zero.mp h1).resolve_right hpos
  let θ : ν.Site → ℝ := fun p => Complex.arg (w p) / (2 * Real.pi)
  have hexp_θ : ∀ p : ν.Site, Complex.exp (2 * Real.pi * Complex.I * (θ p : ℂ)) = w p := fun p => by
    have hw : ‖w p‖ = 1 := hm.1 p
    have harg := Complex.norm_mul_exp_arg_mul_I (w p)
    rw [hw, Complex.ofReal_one, one_mul] at harg
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (θ p : ℂ) = (Complex.arg (w p) : ℂ) * Complex.I := by
      dsimp [θ]; push_cast; field_simp [hpi]
    rw [heq, harg]
  let offset : ν.Site → E2 := fun p => WithLp.toLp 2 ![Real.sqrt 2 * θ p, Real.sqrt 2 * θ p]
  have hX_fin : ∀ r : ℝ, {i : ν.Site × (Fin 2 → ℤ) |
      ‖embed4 (offset i.1 + shift2 b₀ i.2) (ν.pos i.1)‖ < r}.Finite := by
    intro r
    have hp_fin : {p : ν.Site | ‖ν.pos p‖ < r}.Finite := ν.finite r
    have hsub : {i : ν.Site × (Fin 2 → ℤ) | ‖embed4 (offset i.1 + shift2 b₀ i.2) (ν.pos i.1)‖ < r} ⊆
        ⋃ p ∈ {p : ν.Site | ‖ν.pos p‖ < r},
          (fun n : Fin 2 → ℤ => (p, n)) '' {n : Fin 2 → ℤ | ‖offset p + shift2 b₀ n‖ < r} := by
      rintro ⟨p, n⟩ hlt
      change ‖embed4 (offset p + shift2 b₀ n) (ν.pos p)‖ < r at hlt
      have hsq : ‖embed4 (offset p + shift2 b₀ n) (ν.pos p)‖ ^ 2 =
          ‖offset p + shift2 b₀ n‖ ^ 2 + ‖ν.pos p‖ ^ 2 := by
        simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs]; ring
      have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hlt
      have h1 : ‖ν.pos p‖ < r := by
        nlinarith [hsq, hlt, norm_nonneg (offset p + shift2 b₀ n), norm_nonneg (ν.pos p),
          norm_nonneg (embed4 (offset p + shift2 b₀ n) (ν.pos p))]
      have h2 : ‖offset p + shift2 b₀ n‖ < r := by
        nlinarith [hsq, hlt, norm_nonneg (offset p + shift2 b₀ n), norm_nonneg (ν.pos p),
          norm_nonneg (embed4 (offset p + shift2 b₀ n) (ν.pos p))]
      exact Set.mem_biUnion h1 ⟨n, h2, rfl⟩
    refine (hp_fin.biUnion fun p _ => ?_).subset hsub
    refine Set.Finite.image _ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (r + ‖offset p‖)
    let box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ)
    refine box.finite_toSet.subset fun n hn => ?_
    change ‖offset p + shift2 b₀ n‖ < r at hn
    refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_)
    have hshift : ‖shift2 b₀ n‖ < r + ‖offset p‖ := by
      have := norm_sub_le (offset p + shift2 b₀ n) (offset p)
      simp only [add_sub_cancel_left] at this; linarith
    have hj : |(n j : ℝ)| ≤ (M : ℝ) := by
      have hle := PiLp.norm_apply_le (shift2 b₀ n) j
      have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : Real.sqrt 2 * |(n j : ℝ)| = ‖(shift2 b₀ n) j‖ := by
        fin_cases j <;> simp [shift2, b₀, Real.norm_eq_abs, abs_mul, abs_of_pos hpos2, mul_comm]
      have hrt : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [hsq2, Real.sqrt_nonneg 2]
      nlinarith [hle, h1, hrt, hshift, hM, abs_nonneg (n j : ℝ)]
    exact ⟨by exact_mod_cast (abs_le.mp hj).1, by exact_mod_cast (abs_le.mp hj).2⟩
  let X : Config :=
    { Site := ν.Site × (Fin 2 → ℤ)
      pos := fun i => embed4 (offset i.1 + shift2 b₀ i.2) (ν.pos i.1)
      finite := hX_fin }
  let D : PlanarLayerDecomp X :=
    { orient := LinearIsometryEquiv.refl ℝ E4
      Layer := ν.Site
      transverse := ν.pos
      offset := offset
      basis := fun _ => b₀
      indep := fun _ => hb0_indep
      label := Equiv.refl _
      sites := fun _ _ => rfl }
  have hXrot : RotatedCopies X 2 :=
    ⟨D, b₀, hb0_indep, harea_b0.le, fun _ => ⟨0, by
      have h0 : ∀ x : E2, rot2 0 x = x := fun x => by ext i; fin_cases i <;> simp [rot2, rot2Map]
      ext x; simp [h0, D]⟩⟩
  -- Step 2: `X.TranslationBounded` from `ν.TranslationBounded2`!
  have hXb : X.TranslationBounded := by
    obtain ⟨N, hN⟩ := hb
    refine ⟨N * 9, fun t => ?_⟩
    set th := projH t
    set tt := projT t
    -- For any fixed `p`, at most 9 integer pairs `n : Fin 2 → ℤ` satisfy `‖offset p + shift2 b₀ n + th‖ < 1`!
    have hlat_card : ∀ p : ν.Site,
        ∃ S : Finset (Fin 2 → ℤ), S.card ≤ 9 ∧
          ∀ n : Fin 2 → ℤ, ‖offset p + shift2 b₀ n + th‖ < 1 → n ∈ S := by
      intro p
      let k0 : ℤ := ⌊-(offset p 0 + th 0) / Real.sqrt 2⌋
      let k1 : ℤ := ⌊-(offset p 1 + th 1) / Real.sqrt 2⌋
      let S : Finset (Fin 2 → ℤ) :=
        Fintype.piFinset (fun j : Fin 2 => if j = 0 then Finset.Icc (k0 - 1) (k0 + 1)
          else Finset.Icc (k1 - 1) (k1 + 1))
      refine ⟨S, ?_, fun n hn => ?_⟩
      · simp only [S, Fintype.card_piFinset, Fin.prod_univ_two, ↓reduceIte, Fin.isValue,
          one_ne_zero, Int.card_Icc]
        have hk0 : k0 + 1 + 1 - (k0 - 1) = 3 := by omega
        have hk1 : k1 + 1 + 1 - (k1 - 1) = 3 := by omega
        rw [hk0, hk1]; decide
      · refine Fintype.mem_piFinset.mpr fun j => ?_
        have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by nlinarith [hsq2, hpos2]
        fin_cases j
        · simp only [Fin.zero_eta, ↓reduceIte, Finset.mem_Icc]
          have h0 : |offset p 0 + (n 0 : ℝ) * Real.sqrt 2 + th 0| < 1 := by
            have := lt_of_le_of_lt (PiLp.norm_apply_le (offset p + shift2 b₀ n + th) 0) hn
            simpa [shift2, b₀, Real.norm_eq_abs] using this
          have habs := abs_lt.mp h0
          have hfl1 : (k0 : ℝ) ≤ -(offset p 0 + th 0) / Real.sqrt 2 := Int.floor_le _
          have hfl2 : -(offset p 0 + th 0) / Real.sqrt 2 < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
          have hlo : ((k0 - 1 : ℤ) : ℝ) < (n 0 : ℝ) := by
            push_cast
            have : -(offset p 0 + th 0) / Real.sqrt 2 - 1 / Real.sqrt 2 < (n 0 : ℝ) := by
              rw [← sub_div, div_lt_iff₀ hpos2]; linarith [habs.1]
            have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hpos2]; exact hrt_gt1
            linarith
          have hhi : (n 0 : ℝ) < ((k0 + 1 : ℤ) : ℝ) + 1 := by
            push_cast
            have : (n 0 : ℝ) < -(offset p 0 + th 0) / Real.sqrt 2 + 1 / Real.sqrt 2 := by
              rw [← add_div, lt_div_iff₀ hpos2]; linarith [habs.2]
            have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hpos2]; exact hrt_gt1
            linarith
          exact ⟨Int.le_of_lt (by exact_mod_cast hlo), Int.lt_add_one_iff.mp (by exact_mod_cast hhi)⟩
        · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Finset.mem_Icc]
          have h1 : |offset p 1 + (n 1 : ℝ) * Real.sqrt 2 + th 1| < 1 := by
            have := lt_of_le_of_lt (PiLp.norm_apply_le (offset p + shift2 b₀ n + th) 1) hn
            simpa [shift2, b₀, Real.norm_eq_abs] using this
          have habs := abs_lt.mp h1
          have hfl1 : (k1 : ℝ) ≤ -(offset p 1 + th 1) / Real.sqrt 2 := Int.floor_le _
          have hfl2 : -(offset p 1 + th 1) / Real.sqrt 2 < (k1 : ℝ) + 1 := Int.lt_floor_add_one _
          have hlo : ((k1 - 1 : ℤ) : ℝ) < (n 1 : ℝ) := by
            push_cast
            have : -(offset p 1 + th 1) / Real.sqrt 2 - 1 / Real.sqrt 2 < (n 1 : ℝ) := by
              rw [← sub_div, div_lt_iff₀ hpos2]; linarith [habs.1]
            have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hpos2]; exact hrt_gt1
            linarith
          have hhi : (n 1 : ℝ) < ((k1 + 1 : ℤ) : ℝ) + 1 := by
            push_cast
            have : (n 1 : ℝ) < -(offset p 1 + th 1) / Real.sqrt 2 + 1 / Real.sqrt 2 := by
              rw [← add_div, lt_div_iff₀ hpos2]; linarith [habs.2]
            have : 1 / Real.sqrt 2 < 1 := by rw [div_lt_one hpos2]; exact hrt_gt1
            linarith
          exact ⟨Int.le_of_lt (by exact_mod_cast hlo), Int.lt_add_one_iff.mp (by exact_mod_cast hhi)⟩
    choose Sp hSp_card hSp_mem using hlat_card
    let Wν : Finset ν.Site := (ν.translate tt).window 1
    let fSp : ν.Site → Finset (ν.Site × (Fin 2 → ℤ)) := fun p =>
      (Sp p).map ⟨fun n => (p, n), fun _ _ h => (Prod.mk.inj h).2⟩
    have hfSp_disj : Set.PairwiseDisjoint (↑Wν : Set ν.Site) fSp := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, h2⟩ := Finset.mem_map.mp hx2
      exact hne (Prod.mk.inj h2).1.symm
    let U : Finset (ν.Site × (Fin 2 → ℤ)) := Wν.disjiUnion fSp hfSp_disj
    have hsub : (X.translate t).window 1 ⊆ U := by
      rintro ⟨p, n⟩ hmem
      have hmem' : ‖embed4 (offset p + shift2 b₀ n) (ν.pos p) + t‖ < 1 :=
        (Set.Finite.mem_toFinset _).mp hmem
      have hsq : ‖embed4 (offset p + shift2 b₀ n) (ν.pos p) + t‖ ^ 2 =
          ‖offset p + shift2 b₀ n + th‖ ^ 2 + ‖ν.pos p + tt‖ ^ 2 := by
        simp [embed4, th, tt, projH, projT, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
          Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
      have hp_lt : ‖ν.pos p + tt‖ < 1 := by
        nlinarith [hsq, hmem', norm_nonneg (offset p + shift2 b₀ n + th), norm_nonneg (ν.pos p + tt),
          norm_nonneg (embed4 (offset p + shift2 b₀ n) (ν.pos p) + t)]
      have hn_lt : ‖offset p + shift2 b₀ n + th‖ < 1 := by
        nlinarith [hsq, hmem', norm_nonneg (offset p + shift2 b₀ n + th), norm_nonneg (ν.pos p + tt),
          norm_nonneg (embed4 (offset p + shift2 b₀ n) (ν.pos p) + t)]
      have hp_mem : p ∈ Wν := (Set.Finite.mem_toFinset _).mpr hp_lt
      exact Finset.mem_disjiUnion.mpr ⟨p, hp_mem, Finset.mem_map.mpr ⟨n, hSp_mem p n hn_lt, rfl⟩⟩
    calc ((X.translate t).window 1).card
        ≤ U.card := Finset.card_le_card hsub
      _ = ∑ p ∈ Wν, (fSp p).card := Finset.card_disjiUnion _ _ _
      _ ≤ ∑ p ∈ Wν, 9 := Finset.sum_le_sum fun p _ => by
          dsimp only [fSp]; rw [Finset.card_map]; exact hSp_card p
      _ = Wν.card * 9 := by simp
      _ ≤ N * 9 := Nat.mul_le_mul_right 9 (hN tt)
  -- Step 3: `X.UnitGap` via 5-term horizontal Poisson summation on `√2 ℤ²`!
  have hXg : X.UnitGap := by
    intro f hf_supp hf_ball
    -- For each `m : Fin 2 → ℤ`, `a_m = shift2 (Poisson2D.dualFrame2 b₀) m = (m 0 / √2, m 1 / √2)`
    let aM : (Fin 2 → ℤ) → E2 := shift2 (Poisson2D.dualFrame2 b₀)
    have haM_apply : ∀ m : Fin 2 → ℤ,
        aM m = WithLp.toLp 2 ![(m 0 : ℝ) / Real.sqrt 2, (m 1 : ℝ) / Real.sqrt 2] := fun m => by
      have hpos2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hdiv2 : ∀ r : ℝ, r * (Real.sqrt 2 / 2) = r / Real.sqrt 2 := fun r => by
        field_simp [hpos2]; rw [hsq2]
      ext i; fin_cases i <;>
        (simp only [aM, shift2, Poisson2D.dualFrame2, b₀, hdet_b0, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
          neg_zero, zero_div, mul_zero, add_zero, zero_add]; exact hdiv2 _)
    have haM_norm_sq : ∀ m : Fin 2 → ℤ, ‖aM m‖ ^ 2 = ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) / 2 := fun m => by
      rw [haM_apply]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, div_pow, hsq2]
      ring
    -- Define the 5 active dual indices
    let M5 : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
    have hslice_zero_outside : ∀ m : Fin 2 → ℤ, m ∉ M5 → sliceT f (aM m) = 0 := by
      intro m hm
      have hge1 : 1 ≤ ‖aM m‖ := by
        have hsq : 1 ≤ ‖aM m‖ ^ 2 := by
          rw [haM_norm_sq]
          have hge2 : (2 : ℤ) ≤ m 0 ^ 2 + m 1 ^ 2 := by
            by_contra hlt; push Not at hlt
            have h0 : m 0 = -1 ∨ m 0 = 0 ∨ m 0 = 1 := by
              by_contra h; push Not at h
              have hge : m 0 ≤ -2 ∨ 2 ≤ m 0 := by omega
              rcases hge with h1 | h1 <;> nlinarith [sq_nonneg (m 1)]
            have h1 : m 1 = -1 ∨ m 1 = 0 ∨ m 1 = 1 := by
              by_contra h; push Not at h
              have hge : m 1 ≤ -2 ∨ 2 ≤ m 1 := by omega
              rcases hge with h2 | h2 <;> nlinarith [sq_nonneg (m 0)]
            apply hm
            rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
            all_goals first
              | (exfalso; simp only [h0, h1] at hlt; norm_num at hlt; done)
              | (have hm_eq : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
                 rw [hm_eq, h0, h1]; simp [M5])
          have hge2r : (2 : ℝ) ≤ (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := by exact_mod_cast hge2
          linarith
        nlinarith [hsq, norm_nonneg (aM m)]
      ext y; change f (embed4 (aM m) y) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hlt : ‖embed4 (aM m) y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hf_ball hmem
      have hsq : ‖embed4 (aM m) y‖ ^ 2 = ‖aM m‖ ^ 2 + ‖y‖ ^ 2 := by
        simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs]; ring
      nlinarith [hsq, hlt, hge1, norm_nonneg (embed4 (aM m) y), norm_nonneg (aM m), sq_nonneg ‖y‖]
    -- Horizontal Poisson sum for each site `p : ν.Site`
    have hfiber : ∀ p : ν.Site,
        HasSum (fun n : Fin 2 → ℤ => (𝓕 f) (X.pos (p, n)))
          ((1 / 2 : ℂ) * ∑ m ∈ M5,
            Complex.exp (-2 * Real.pi * Complex.I * (⟪aM m, offset p⟫_ℝ : ℂ)) *
              (𝓕 (sliceT f (aM m))) (ν.pos p)) := by
      intro p
      let g_p : 𝓢(E2, ℂ) := 𝓕⁻ (sliceH (𝓕 f) (ν.pos p))
      have hdet_ne : det2 b₀ ≠ 0 := by rw [hdet_b0]; norm_num
      have hpois := Poisson2D.poisson_lattice2_fourier b₀ hdet_ne g_p (offset p)
      have harea_c : (((area2 b₀)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by rw [harea_b0]; push_cast; norm_num
      rw [harea_c] at hpois
      have hL : ∀ n : Fin 2 → ℤ, (𝓕 g_p) (offset p + shift2 b₀ n) = (𝓕 f) (X.pos (p, n)) := fun n => by
        dsimp [g_p]; rw [FourierTransform.fourier_fourierInv_eq]; rfl
      have hR : (∑' m : Fin 2 → ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * (⟪aM m, offset p⟫_ℝ : ℂ)) * g_p (aM m)) =
          ∑ m ∈ M5, Complex.exp (-2 * Real.pi * Complex.I * (⟪aM m, offset p⟫_ℝ : ℂ)) *
            (𝓕 (sliceT f (aM m))) (ν.pos p) := by
        have hgp_eq : ∀ m : Fin 2 → ℤ, g_p (aM m) = (𝓕 (sliceT f (aM m))) (ν.pos p) := fun m =>
          fourierInv_sliceH_eq f hf_supp (ν.pos p) (aM m)
        simp_rw [hgp_eq]
        rw [tsum_eq_sum (s := M5)]
        intro m hm
        have hF0 : (𝓕 (sliceT f (aM m))) (ν.pos p) = 0 := by
          rw [hslice_zero_outside m hm, SchwartzMap.fourier_coe, Real.fourier_eq']; simp
        rw [hF0, mul_zero]
      rw [hR] at hpois
      exact hpois.congr_fun fun n => (hL n).symm
    -- Each of the 5 terms `m ∈ M5` has a known sum over `p : ν.Site`!
    have hslice_supp : ∀ a : E2, HasCompactSupport (sliceT f a) := fun a => by
      obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : E4)
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (max 0 R)) fun y hy => ?_
      change f (embed4 a y) = 0
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have hnorm := Metric.mem_closedBall.mp (hR hm)
      rw [dist_zero_right] at hnorm
      have hgt : max 0 R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hsq : ‖embed4 a y‖ ^ 2 = ‖a‖ ^ 2 + ‖y‖ ^ 2 := by
        simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs]; ring
      nlinarith [hsq, hnorm, hgt, le_max_left (0 : ℝ) R, le_max_right (0 : ℝ) R,
        norm_nonneg (embed4 a y), sq_nonneg ‖a‖]
    have hslice_ball : ∀ (a : E2) (r : ℝ), 0 ≤ r → ‖a‖ ^ 2 + r ^ 2 = 1 →
        tsupport (sliceT f a) ⊆ Metric.ball (0 : E2) r := by
      intro a r hr hsum_sq y hy
      have hmem : embed4 a y ∈ tsupport f := by
        have hcont : Continuous (fun y : E2 => embed4 a y) := by unfold embed4; fun_prop
        have := tsupport_comp_subset_preimage (f : E4 → ℂ) hcont hy
        exact this
      have hlt : ‖embed4 a y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hf_ball hmem
      have hsq : ‖embed4 a y‖ ^ 2 = ‖a‖ ^ 2 + ‖y‖ ^ 2 := by
        simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs]; ring
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [hsq, hlt, hsum_sq, hr, norm_nonneg (embed4 a y), norm_nonneg y]
    -- Helper: conjugate marked gap (`conj (w p)`) also sums to 0!
    have hm_conj : ∀ h : 𝓢(E2, ℂ), HasCompactSupport h →
        tsupport h ⊆ Metric.ball (0 : E2) (1 / Real.sqrt 2) →
        HasSum (fun p : ν.Site => starRingEnd ℂ (w p) * (𝓕 h) (ν.pos p)) 0 := by
      intro h hh_supp hh_ball
      let h' : 𝓢(E2, ℂ) :=
        SchwartzMap.mk (fun y => starRingEnd ℂ (h (-y)))
          (by
            have h1 : ContDiff ℝ ∞ (fun y : E2 => h (-y)) := h.smooth'.comp contDiff_neg
            exact Complex.conjCLE.contDiff.comp h1)
          (by
            intro k n
            let hneg : 𝓢(E2, ℂ) :=
              SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) h
            obtain ⟨C, hC⟩ := hneg.decay' k n
            refine ⟨C, fun y => ?_⟩
            have hcomp : (fun z : E2 => starRingEnd ℂ (h (-z))) =
                Complex.conjCLE.toContinuousLinearMap ∘ (hneg : E2 → ℂ) := rfl
            have hsm_neg : ContDiff ℝ ∞ (hneg : E2 → ℂ) := hneg.smooth'
            rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_left Complex.conjCLE.toContinuousLinearMap
              hsm_neg.contDiffAt (by exact_mod_cast le_top)]
            have h1 := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
              Complex.conjCLE.toContinuousLinearMap (iteratedFDeriv ℝ n (hneg : E2 → ℂ) y)
            have hcn : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 := by
              refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
              simp [Complex.conjCLE]
            have h2 := hC y
            calc ‖y‖ ^ k * ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
                    (iteratedFDeriv ℝ n (hneg : E2 → ℂ) y)‖
                ≤ ‖y‖ ^ k * (‖Complex.conjCLE.toContinuousLinearMap‖ *
                    ‖iteratedFDeriv ℝ n (hneg : E2 → ℂ) y‖) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ ≤ ‖y‖ ^ k * (1 * ‖iteratedFDeriv ℝ n (hneg : E2 → ℂ) y‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcn (norm_nonneg _)) (by positivity)
              _ = ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (hneg : E2 → ℂ) y‖ := by ring
              _ ≤ C := h2)
      have hh'_supp : HasCompactSupport h' := by
        have h1 : (h' : E2 → ℂ) = (starRingEnd ℂ) ∘ (fun y => h (-y)) := rfl
        rw [HasCompactSupport, h1]
        exact (hh_supp.comp_homeomorph (Homeomorph.neg E2)).comp_left (map_zero _)
      have hh'_ball : tsupport h' ⊆ Metric.ball (0 : E2) (1 / Real.sqrt 2) := by
        intro y hy
        have h1 : (h' : E2 → ℂ) = (starRingEnd ℂ) ∘ (fun z => h (-z)) := rfl
        rw [h1] at hy
        have h2 : y ∈ tsupport (fun z : E2 => h (-z)) :=
          tsupport_comp_subset (g := (starRingEnd ℂ)) (map_zero _) _ hy
        have h3 : -y ∈ tsupport h := by
          have hcomp : (fun z : E2 => h (-z)) = (h : E2 → ℂ) ∘ Homeomorph.neg E2 := rfl
          rw [hcomp, tsupport_comp_eq_preimage] at h2; exact h2
        have h4 := hh_ball h3
        simpa [Metric.mem_ball, dist_zero_right, norm_neg] using h4
      have hFh' : ∀ x : E2, (𝓕 h') x = starRingEnd ℂ ((𝓕 h) x) := fun x => by
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
        rw [← integral_conj]
        have hneg := integral_neg_eq_self (fun y : E2 =>
          (starRingEnd ℂ) (Complex.exp (((-2 * Real.pi * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • h y))
          (μ := (volume : Measure E2))
        rw [← hneg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        change Complex.exp (((-2 * Real.pi * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • starRingEnd ℂ (h (-y)) =
          starRingEnd ℂ (Complex.exp (((-2 * Real.pi * ⟪-y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • h (-y))
        rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
        congr 2; rw [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]; push_cast; ring
      have hsum := hm.2 h' hh'_supp hh'_ball
      have hconj := Complex.conjCLE.toContinuousLinearMap.hasSum hsum
      rw [map_zero] at hconj
      refine hconj.congr_fun fun p => ?_
      symm
      change starRingEnd ℂ (w p * (𝓕 h') (ν.pos p)) = _
      rw [map_mul, hFh', starRingEnd_self_apply]
    -- Compute each of the 5 `HasSum`s over `p : ν.Site`
    have hM5_sum : ∀ m ∈ M5,
        HasSum (fun p : ν.Site =>
          Complex.exp (-2 * Real.pi * Complex.I * (⟪aM m, offset p⟫_ℝ : ℂ)) *
            (𝓕 (sliceT f (aM m))) (ν.pos p))
          (if m = ![0, 0] then f 0 else 0) := by
      intro m hm5
      have hip_m : ∀ p : ν.Site, ⟪aM m, offset p⟫_ℝ = ((m 0 + m 1 : ℤ) : ℝ) * θ p := fun p => by
        rw [haM_apply]
        have hpos2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        simp only [offset, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; field_simp [hpos2]
      simp only [M5, Finset.mem_insert, Finset.mem_singleton] at hm5
      rcases hm5 with rfl | rfl | rfl | rfl | rfl
      · -- `m = ![0, 0]`
        rw [if_pos rfl]
        have ha0 : aM ![0, 0] = 0 := by
          rw [haM_apply]; ext i; fin_cases i <;> simp
        have hball : tsupport (sliceT f (aM ![0, 0])) ⊆ Metric.ball (0 : E2) 1 :=
          hslice_ball _ 1 zero_le_one (by rw [ha0]; norm_num)
        have h0 := hg (sliceT f (aM ![0, 0])) (hslice_supp _) hball
        have hval0 : (sliceT f (aM ![0, 0])) 0 = f 0 := by
          rw [ha0]; change f (embed4 0 0) = f 0; congr 1; ext i; fin_cases i <;> rfl
        rw [hval0, Complex.ofReal_one, one_mul] at h0
        refine h0.congr_fun fun p => ?_
        rw [hip_m]; simp
      · -- `m = ![1, 0]` (phase `conj(w p)`)
        rw [if_neg (by intro h; have := congrFun h 0; simp at this)]
        have hball : tsupport (sliceT f (aM ![1, 0])) ⊆ Metric.ball (0 : E2) (1 / Real.sqrt 2) :=
          hslice_ball _ (1 / Real.sqrt 2) (by positivity)
            (by rw [haM_norm_sq, div_pow, one_pow, hsq2]; norm_num)
        refine (hm_conj (sliceT f (aM ![1, 0])) (hslice_supp _) hball).congr_fun fun p => ?_
        rw [hip_m]
        have hphase : Complex.exp (-2 * Real.pi * Complex.I * (((1 + 0 : ℤ) : ℝ) * θ p : ℝ)) =
            starRingEnd ℂ (w p) := by
          rw [← hexp_θ p, ← Complex.exp_conj]
          congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          push_cast; ring
        have hphase' : Complex.exp (-2 * Real.pi * Complex.I * ((((![1, 0] : Fin 2 → ℤ) 0 + (![1, 0] : Fin 2 → ℤ) 1 : ℤ) : ℝ) * θ p : ℝ)) =
            starRingEnd ℂ (w p) := hphase
        rw [hphase']
      · -- `m = ![-1, 0]` (phase `w p`)
        rw [if_neg (by intro h; have := congrFun h 0; simp at this)]
        have hball : tsupport (sliceT f (aM ![-1, 0])) ⊆ Metric.ball (0 : E2) (1 / Real.sqrt 2) :=
          hslice_ball _ (1 / Real.sqrt 2) (by positivity)
            (by rw [haM_norm_sq, div_pow, one_pow, hsq2]; norm_num)
        refine (hm.2 (sliceT f (aM ![-1, 0])) (hslice_supp _) hball).congr_fun fun p => ?_
        rw [hip_m]
        have hphase : Complex.exp (-2 * Real.pi * Complex.I * (((-1 + 0 : ℤ) : ℝ) * θ p : ℝ)) = w p := by
          rw [← hexp_θ p]; congr 1; push_cast; ring
        have hphase' : Complex.exp (-2 * Real.pi * Complex.I * ((((![-1, 0] : Fin 2 → ℤ) 0 + (![-1, 0] : Fin 2 → ℤ) 1 : ℤ) : ℝ) * θ p : ℝ)) = w p :=
          hphase
        rw [hphase']
      · -- `m = ![0, 1]` (phase `conj(w p)`)
        rw [if_neg (by intro h; have := congrFun h 1; simp at this)]
        have hball : tsupport (sliceT f (aM ![0, 1])) ⊆ Metric.ball (0 : E2) (1 / Real.sqrt 2) :=
          hslice_ball _ (1 / Real.sqrt 2) (by positivity)
            (by rw [haM_norm_sq, div_pow, one_pow, hsq2]; norm_num)
        refine (hm_conj (sliceT f (aM ![0, 1])) (hslice_supp _) hball).congr_fun fun p => ?_
        rw [hip_m]
        have hphase : Complex.exp (-2 * Real.pi * Complex.I * (((0 + 1 : ℤ) : ℝ) * θ p : ℝ)) =
            starRingEnd ℂ (w p) := by
          rw [← hexp_θ p, ← Complex.exp_conj]
          congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
          push_cast; ring
        have hphase' : Complex.exp (-2 * Real.pi * Complex.I * ((((![0, 1] : Fin 2 → ℤ) 0 + (![0, 1] : Fin 2 → ℤ) 1 : ℤ) : ℝ) * θ p : ℝ)) =
            starRingEnd ℂ (w p) := hphase
        rw [hphase']
      · -- `m = ![0, -1]` (phase `w p`)
        rw [if_neg (by intro h; have := congrFun h 1; simp at this)]
        have hball : tsupport (sliceT f (aM ![0, -1])) ⊆ Metric.ball (0 : E2) (1 / Real.sqrt 2) :=
          hslice_ball _ (1 / Real.sqrt 2) (by positivity)
            (by rw [haM_norm_sq, div_pow, one_pow, hsq2]; norm_num)
        refine (hm.2 (sliceT f (aM ![0, -1])) (hslice_supp _) hball).congr_fun fun p => ?_
        rw [hip_m]
        have hphase : Complex.exp (-2 * Real.pi * Complex.I * (((0 + -1 : ℤ) : ℝ) * θ p : ℝ)) = w p := by
          rw [← hexp_θ p]; congr 1; push_cast; ring
        have hphase' : Complex.exp (-2 * Real.pi * Complex.I * ((((![0, -1] : Fin 2 → ℤ) 0 + (![0, -1] : Fin 2 → ℤ) 1 : ℤ) : ℝ) * θ p : ℝ)) =
            w p := hphase
        rw [hphase']
    -- Combine the 5 sums over `p : ν.Site` and combine with `hfiber` into a single `HasSum` over `X.Site`!
    have houter : HasSum (fun p : ν.Site =>
        (1 / 2 : ℂ) * ∑ m ∈ M5,
          Complex.exp (-2 * Real.pi * Complex.I * (⟪aM m, offset p⟫_ℝ : ℂ)) *
            (𝓕 (sliceT f (aM m))) (ν.pos p))
        ((1 / 2 : ℂ) * f 0) := by
      have hfin := hasSum_sum hM5_sum
      have htot : (∑ m ∈ M5, if m = ![0, 0] then f 0 else 0) = f 0 := by
        rw [Finset.sum_ite_eq' M5 ![0, 0]]
        simp [M5]
      rw [htot] at hfin
      exact hfin.mul_left (1 / 2 : ℂ)
    -- Absolute summability of `X.Site ↦ (𝓕 f) (X.pos i)` from `hXb` (`TranslationBounded`) + Schwartz decay!
    have hX_summable : Summable fun i : X.Site => (𝓕 f) (X.pos i) := by
      obtain ⟨N4, hN4⟩ := hXb
      have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (8, 0)) le_rfl le_rfl (𝓕 f)
      set B : ℝ := 2 ^ 8 * ((Finset.Iic (8, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) (𝓕 f)
      have hB : 0 ≤ B := by positivity
      have hle_B : ∀ x : E4, ‖(𝓕 f) x‖ ≤ B * (1 + ‖x‖) ^ (-8 : ℝ) := fun x => by
        have hx := hdec x
        simp only [norm_iteratedFDeriv_zero] at hx
        have hpos : 0 < (1 + ‖x‖) ^ 8 := by positivity
        have hinv : (1 + ‖x‖) ^ (-8 : ℝ) = ((1 + ‖x‖) ^ 8)⁻¹ := by
          rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
      let cell : X.Site → (Fin 4 → ℤ) := fun i j => ⌊2 * (X.pos i) j⌋
      have hcell_dist : ∀ i : X.Site, ‖(2 : ℝ) • X.pos i - intVec4 (cell i)‖ ≤ 2 := by
        intro i
        have hsq : ‖(2 : ℝ) • X.pos i - intVec4 (cell i)‖ ^ 2 ≤ 4 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, intVec4, Real.norm_eq_abs, sq_abs]
          have hcoord : ∀ j : Fin 4, (2 * (X.pos i) j - (cell i j : ℝ)) ^ 2 ≤ 1 := fun j => by
            have h1 : (cell i j : ℝ) ≤ 2 * (X.pos i) j := Int.floor_le _
            have h2 : 2 * (X.pos i) j < (cell i j : ℝ) + 1 := Int.lt_floor_add_one _
            nlinarith
          linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
        nlinarith [hsq, norm_nonneg ((2 : ℝ) • X.pos i - intVec4 (cell i))]
      have hcell_card : ∀ z : Fin 4 → ℤ,
          ∃ hfin : ({i : X.Site | cell i = z}).Finite, hfin.toFinset.card ≤ N4 := by
        intro z
        let c : E4 := WithLp.toLp 2 (fun j : Fin 4 => ((z j : ℝ) + 1 / 2) / 2)
        let Wc : Finset X.Site := (X.translate (-c)).window 1
        have hsub : {i : X.Site | cell i = z} ⊆ (Wc : Set X.Site) := by
          intro i hi
          refine Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr ?_)
          change ‖X.pos i + (-c)‖ < 1
          have hsq : ‖X.pos i + (-c)‖ ^ 2 ≤ 1 / 4 := by
            simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, PiLp.add_apply,
              PiLp.neg_apply, c, Real.norm_eq_abs, sq_abs]
            have hcoord : ∀ j : Fin 4, ((X.pos i) j + -(((z j : ℝ) + 1 / 2) / 2)) ^ 2 ≤ 1 / 16 := fun j => by
              have h1 : (z j : ℝ) ≤ 2 * (X.pos i) j := by rw [← hi]; exact Int.floor_le _
              have h2 : 2 * (X.pos i) j < (z j : ℝ) + 1 := by rw [← hi]; exact Int.lt_floor_add_one _
              nlinarith
            linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
          nlinarith [hsq, norm_nonneg (X.pos i + (-c))]
        have hfin : ({i : X.Site | cell i = z}).Finite := Wc.finite_toSet.subset hsub
        refine ⟨hfin, ?_⟩
        exact (Finset.card_le_card fun i hi => hsub ((Set.Finite.mem_toFinset hfin).mp hi)).trans (hN4 (-c))
      have hsum_z4 : Summable fun z : Fin 4 → ℤ => ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) := by
        have h2 := Poisson2D.summable_int2_prod_rpow
        have h4 := h2.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
        let e4 : (Fin 4 → ℤ) ≃ (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
          { toFun := fun z => (![z 0, z 1], ![z 2, z 3])
            invFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
            left_inv := fun z => by ext i; fin_cases i <;> rfl
            right_inv := fun ⟨a, b⟩ => by ext i <;> fin_cases i <;> rfl }
        refine (e4.summable_iff.mpr h4).congr fun z => ?_
        simp [e4, Fin.prod_univ_four, Fin.prod_univ_two]; ring
      have hfiber_sum : Summable fun z : Fin 4 → ℤ =>
          ∑' i : {i : X.Site // cell i = z}, ‖(𝓕 f) (X.pos i.1)‖ := by
        refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun z => ?_)
          ((hsum_z4.mul_left (B * 6 ^ 8)).mul_left (N4 : ℝ))
        obtain ⟨hfin_z, hcard_z⟩ := hcell_card z
        letI : Fintype {i : X.Site // cell i = z} := hfin_z.fintype
        rw [tsum_fintype]
        have hterm : ∀ i : {i : X.Site // cell i = z},
            ‖(𝓕 f) (X.pos i.1)‖ ≤ B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) := by
          intro i
          refine le_trans (hle_B (X.pos i.1)) ?_
          have htri : ‖intVec4 z‖ ≤ 2 * ‖X.pos i.1‖ + 2 := by
            have h1 := norm_sub_le ((2 : ℝ) • X.pos i.1) ((2 : ℝ) • X.pos i.1 - intVec4 z)
            simp only [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
            have h2 := hcell_dist i.1; rw [i.2] at h2; linarith
          have hmul : 1 + ‖intVec4 z‖ ≤ 6 * (1 + ‖X.pos i.1‖) := by linarith [norm_nonneg (X.pos i.1)]
          have hj : ∀ j : Fin 4, |(z j : ℝ)| ≤ ‖intVec4 z‖ := fun j => by
            have := PiLp.norm_apply_le (intVec4 z) j; simpa [intVec4, Real.norm_eq_abs] using this
          have hprod : ∏ j : Fin 4, (1 + |(z j : ℝ)|) ≤ (1 + ‖intVec4 z‖) ^ 4 := by
            rw [Fin.prod_univ_four]
            have h0 : 1 + |(z 0 : ℝ)| ≤ 1 + ‖intVec4 z‖ := by linarith [hj 0]
            have h1 : 1 + |(z 1 : ℝ)| ≤ 1 + ‖intVec4 z‖ := by linarith [hj 1]
            have h2 : 1 + |(z 2 : ℝ)| ≤ 1 + ‖intVec4 z‖ := by linarith [hj 2]
            have h3 : 1 + |(z 3 : ℝ)| ≤ 1 + ‖intVec4 z‖ := by linarith [hj 3]
            have ha : (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) ≤ (1 + ‖intVec4 z‖) ^ 2 := by
              nlinarith [h0, h1, abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ), norm_nonneg (intVec4 z)]
            have hb : (1 + |(z 2 : ℝ)|) * (1 + |(z 3 : ℝ)|) ≤ (1 + ‖intVec4 z‖) ^ 2 := by
              nlinarith [h2, h3, abs_nonneg (z 2 : ℝ), abs_nonneg (z 3 : ℝ), norm_nonneg (intVec4 z)]
            nlinarith [ha, hb, show (0 : ℝ) ≤ (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) by positivity,
              show (0 : ℝ) ≤ (1 + |(z 2 : ℝ)|) * (1 + |(z 3 : ℝ)|) by positivity]
          have hpow : (∏ j : Fin 4, (1 + |(z j : ℝ)|)) ^ 2 ≤ (6 * (1 + ‖X.pos i.1‖)) ^ 8 := by
            calc (∏ j : Fin 4, (1 + |(z j : ℝ)|)) ^ 2
                ≤ ((1 + ‖intVec4 z‖) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) hprod 2
              _ = (1 + ‖intVec4 z‖) ^ 8 := by ring
              _ ≤ (6 * (1 + ‖X.pos i.1‖)) ^ 8 := pow_le_pow_left₀ (by positivity) hmul 8
          have hstep : (1 + ‖X.pos i.1‖) ^ (-8 : ℝ) ≤
              6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) := by
            have hp8 : (1 + ‖X.pos i.1‖) ^ (-8 : ℝ) = ((1 + ‖X.pos i.1‖) ^ 8)⁻¹ := by
              rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
            have hp2 : ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) =
                ((∏ j : Fin 4, (1 + |(z j : ℝ)|)) ^ 2)⁻¹ := by
              have hp2_j : ∀ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ) = ((1 + |(z j : ℝ)|) ^ 2)⁻¹ := fun j => by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
              simp_rw [hp2_j]
              rw [Finset.prod_inv_distrib, Finset.prod_pow]
            rw [hp8, hp2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            rw [mul_pow] at hpow; linarith
          have := mul_le_mul_of_nonneg_left hstep hB; linarith
        calc ∑ i : {i : X.Site // cell i = z}, ‖(𝓕 f) (X.pos i.1)‖
            ≤ ∑ _i : {i : X.Site // cell i = z}, (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = (Fintype.card {i : X.Site // cell i = z} : ℝ) *
                (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (N4 : ℝ) * (B * 6 ^ 8 * ∏ j : Fin 4, (1 + |(z j : ℝ)|) ^ (-2 : ℝ)) := by
              have hcard : Fintype.card {i : X.Site // cell i = z} ≤ N4 := by
                have h1 : Fintype.card {i : X.Site // cell i = z} = hfin_z.toFinset.card :=
                  Set.Finite.card_toFinset hfin_z |>.symm
                rw [h1]; exact hcard_z
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      let es : (Σ z : Fin 4 → ℤ, {i : X.Site // cell i = z}) ≃ X.Site := Equiv.sigmaFiberEquiv cell
      refine Summable.of_norm ?_
      rw [← es.summable_iff]
      refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun z => ?_, hfiber_sum⟩
      obtain ⟨hfin_z, _⟩ := hcell_card z
      letI : Fintype {i : X.Site // cell i = z} := hfin_z.fintype
      exact (hasSum_fintype _).summable
    have hts : (∑' i : ν.Site × (Fin 2 → ℤ), (𝓕 f) (X.pos i)) = (1 / 2 : ℂ) * f 0 := by
      rw [hX_summable.tsum_prod' (fun p => (hfiber p).summable)]
      have h1 : (fun p : ν.Site => ∑' n : Fin 2 → ℤ, (𝓕 f) (X.pos (p, n))) =
          fun p : ν.Site => (1 / 2 : ℂ) * ∑ m ∈ M5,
            Complex.exp (-2 * Real.pi * Complex.I * (⟪aM m, offset p⟫_ℝ : ℂ)) *
              (𝓕 (sliceT f (aM m))) (ν.pos p) :=
        funext fun p => (hfiber p).tsum_eq
      rw [h1, houter.tsum_eq]
    rw [← hts]
    exact hX_summable.hasSum
  -- Step 4: Apply Theorem 1 (`PartVSlots.theorem_1_proof`) to get `X.Rigid`!
  have hXrigid : X.Rigid := PartVSlots.theorem_1_proof hY hJ hK hH X hXb hXg hXrot
  obtain ⟨g₄, e₄, he₄⟩ := hXrigid
  obtain ⟨O, hO⟩ := isometryEquiv_linearPart g₄
  -- `ν.Site` is nonempty (from `hg` on a smooth bump at `0`)
  have hν_nonempty : Nonempty ν.Site := by
    by_contra hemp
    haveI : IsEmpty ν.Site := not_nonempty_iff.mp hemp
    obtain ⟨ψ, hψ_supp, hψ_ball, hψ0, _, _⟩ := Poisson2D.exists_smooth_bump_E2 zero_lt_one
    have h1 := hg ψ hψ_supp hψ_ball
    have h0 : HasSum (fun p : ν.Site => (𝓕 ψ) (ν.pos p)) 0 := by
      convert hasSum_zero (α := ℂ) (β := ν.Site)
    have heq := h1.unique h0
    rw [hψ0, Complex.ofReal_one, one_mul] at heq
    exact one_ne_zero heq
  obtain ⟨p₀⟩ := hν_nonempty
  -- Shift `D₄` by `-e₄ (p₀, 0)` so `(p₀, 0)` maps to `0 ∈ D₄`!
  obtain ⟨z₀, hz₀_eq, hz₀_ev⟩ := (e₄ (p₀, 0)).property
  have hD4_sub : ∀ x y : E4, x ∈ D4 → y ∈ D4 → x - y ∈ D4 := by
    rintro x y ⟨zx, hzx, hxe⟩ ⟨zy, hzy, hye⟩
    refine ⟨zx - zy, fun i => by simp [hzx i, hzy i], ?_⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact hxe.sub hye
  have hD4_add : ∀ x y : E4, x ∈ D4 → y ∈ D4 → x + y ∈ D4 := by
    rintro x y ⟨zx, hzx, hxe⟩ ⟨zy, hzy, hye⟩
    refine ⟨zx + zy, fun i => by simp [hzx i, hzy i], ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact hxe.add hye
  let zSite : ν.Site → (Fin 2 → ℤ) → E4 := fun p n => (e₄ (p, n) : E4) - (e₄ (p₀, 0) : E4)
  have hzSite_mem : ∀ p n, zSite p n ∈ D4 := fun p n =>
    hD4_sub _ _ (e₄ (p, n)).property (e₄ (p₀, 0)).property
  have hOz : ∀ p n, O (zSite p n) =
      embed4 (offset p - offset p₀ + shift2 b₀ n) (ν.pos p - ν.pos p₀) := fun p n => by
    have h1 := he₄ (p, n)
    have h2 := he₄ (p₀, 0)
    rw [hO, hO] at h1 h2
    have hsub : X.pos (p, n) - X.pos (p₀, 0) = O (zSite p n) := by
      rw [h1, h2, add_sub_add_right_eq_sub, ← map_sub]
    rw [← hsub]
    change embed4 (offset p + shift2 b₀ n) (ν.pos p) - embed4 (offset p₀ + shift2 b₀ 0) (ν.pos p₀) = _
    ext i; fin_cases i <;> simp [embed4, shift2] <;> ring
  -- Extract `z₁, z₂ : Fin 4 → ℤ` for `e₁ = zSite p₀ ![1, 0]` and `e₂ = zSite p₀ ![0, 1]`!
  obtain ⟨z₁, hz₁_eq, _⟩ := hzSite_mem p₀ ![1, 0]
  obtain ⟨z₂, hz₂_eq, _⟩ := hzSite_mem p₀ ![0, 1]
  have he1_vec : zSite p₀ ![1, 0] = intVec4 z₁ := by ext i; exact hz₁_eq i
  have he2_vec : zSite p₀ ![0, 1] = intVec4 z₂ := by ext i; exact hz₂_eq i
  have hOe1 : O (intVec4 z₁) = embed4 (WithLp.toLp 2 ![Real.sqrt 2, 0]) 0 := by
    rw [← he1_vec, hOz]; ext i; fin_cases i <;> simp [embed4, shift2, b₀]
  have hOe2 : O (intVec4 z₂) = embed4 (WithLp.toLp 2 ![0, Real.sqrt 2]) 0 := by
    rw [← he2_vec, hOz]; ext i; fin_cases i <;> simp [embed4, shift2, b₀]
  have hz1_sq : ∑ i : Fin 4, z₁ i ^ 2 = 2 := by
    have hnorm : ‖intVec4 z₁‖ ^ 2 = 2 := by
      rw [← O.norm_map, hOe1]
      simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hsq2]
    have h1 : ((∑ i : Fin 4, z₁ i ^ 2 : ℤ) : ℝ) = 2 := by
      push_cast
      simpa [intVec4, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hnorm
    exact_mod_cast h1
  have hz2_sq : ∑ i : Fin 4, z₂ i ^ 2 = 2 := by
    have hnorm : ‖intVec4 z₂‖ ^ 2 = 2 := by
      rw [← O.norm_map, hOe2]
      simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, hsq2]
    have h1 : ((∑ i : Fin 4, z₂ i ^ 2 : ℤ) : ℝ) = 2 := by
      push_cast
      simpa [intVec4, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hnorm
    exact_mod_cast h1
  have hz12_orth : ∑ i : Fin 4, z₁ i * z₂ i = 0 := by
    have hip : ⟪intVec4 z₁, intVec4 z₂⟫_ℝ = 0 := by
      rw [← O.inner_map_map, hOe1, hOe2]
      simp [embed4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    have h1 : ((∑ i : Fin 4, z₁ i * z₂ i : ℤ) : ℝ) = 0 := by
      push_cast
      simpa [intVec4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hip
    exact_mod_cast h1
  -- Step 5: Apply `d4_perp_square_basis` to get `(u₁, u₂)` and build the planar isometry `g : E2 ≃ᵢ E2`!
  obtain ⟨u₁, u₂, hu1_norm, hu2_norm, hu12_orth, hu1_z1, hu1_z2, hu2_z1, hu2_z2, hproj_D4, hsurj_D4⟩ :=
    d4_perp_square_basis z₁ z₂ hz1_sq hz2_sq hz12_orth
  have hOu1_H : projH (O u₁) = 0 := by
    have h0 : ⟪O u₁, embed4 (WithLp.toLp 2 ![Real.sqrt 2, 0]) 0⟫_ℝ = 0 := by
      rw [← hOe1, O.inner_map_map]; exact hu1_z1
    have h1 : ⟪O u₁, embed4 (WithLp.toLp 2 ![0, Real.sqrt 2]) 0⟫_ℝ = 0 := by
      rw [← hOe2, O.inner_map_map]; exact hu1_z2
    have hpos2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i
    · simp only [embed4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, PiLp.zero_apply, mul_zero, zero_mul, add_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left hpos2
    · simp only [embed4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, PiLp.zero_apply, mul_zero, zero_mul, add_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left hpos2
  have hOu2_H : projH (O u₂) = 0 := by
    have h0 : ⟪O u₂, embed4 (WithLp.toLp 2 ![Real.sqrt 2, 0]) 0⟫_ℝ = 0 := by
      rw [← hOe1, O.inner_map_map]; exact hu2_z1
    have h1 : ⟪O u₂, embed4 (WithLp.toLp 2 ![0, Real.sqrt 2]) 0⟫_ℝ = 0 := by
      rw [← hOe2, O.inner_map_map]; exact hu2_z2
    have hpos2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i; fin_cases i
    · simp only [embed4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, PiLp.zero_apply, mul_zero, zero_mul, add_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left hpos2
    · simp only [embed4, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, PiLp.zero_apply, mul_zero, zero_mul, add_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left hpos2
  let v₁ : E2 := projT (O u₁)
  let v₂ : E2 := projT (O u₂)
  have hOu1_eq : O u₁ = embed4 0 v₁ := by
    have h0 := congrArg (fun x : E2 => x 0) hOu1_H
    have h1 := congrArg (fun x : E2 => x 1) hOu1_H
    ext i; fin_cases i <;> simp [embed4, v₁, projT, projH] at h0 h1 ⊢ <;> first | exact h0 | exact h1 | rfl
  have hOu2_eq : O u₂ = embed4 0 v₂ := by
    have h0 := congrArg (fun x : E2 => x 0) hOu2_H
    have h1 := congrArg (fun x : E2 => x 1) hOu2_H
    ext i; fin_cases i <;> simp [embed4, v₂, projT, projH] at h0 h1 ⊢ <;> first | exact h0 | exact h1 | rfl
  have hv1_norm : ‖v₁‖ = 1 := by
    have hsq : ‖v₁‖ ^ 2 = ‖O u₁‖ ^ 2 := by
      rw [hOu1_eq]; simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]
    rw [O.norm_map, hu1_norm] at hsq; nlinarith [hsq, norm_nonneg v₁]
  have hv2_norm : ‖v₂‖ = 1 := by
    have hsq : ‖v₂‖ ^ 2 = ‖O u₂‖ ^ 2 := by
      rw [hOu2_eq]; simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]
    rw [O.norm_map, hu2_norm] at hsq; nlinarith [hsq, norm_nonneg v₂]
  have hv12_orth : ⟪v₁, v₂⟫_ℝ = 0 := by
    have h := O.inner_map_map u₁ u₂
    rw [hOu1_eq, hOu2_eq, hu12_orth] at h
    simpa [embed4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
      Fin.sum_univ_two] using h
  -- Orthonormal expansion in `E2`: every `y : E2` equals `⟪y, v₁⟫ • v₁ + ⟪y, v₂⟫ • v₂`!
  have hparseval : ∀ y : E2, y = ⟪y, v₁⟫_ℝ • v₁ + ⟪y, v₂⟫_ℝ • v₂ := fun y => by
    have hdet_sq : (det2 ![v₁, v₂]) ^ 2 = 1 := by
      have h1 : (det2 ![v₁, v₂]) ^ 2 = ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁, v₂⟫_ℝ ^ 2 := by
        simp [det2, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
      rw [h1, hv1_norm, hv2_norm, hv12_orth]; norm_num
    have hdet_ne : det2 ![v₁, v₂] ≠ 0 := fun h => by rw [h] at hdet_sq; norm_num at hdet_sq
    set d := y - (⟪y, v₁⟫_ℝ • v₁ + ⟪y, v₂⟫_ℝ • v₂)
    have hd1 : ⟪d, v₁⟫_ℝ = 0 := by
      simp only [d, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, hv1_norm, real_inner_comm v₁ v₂, hv12_orth]; ring
    have hd2 : ⟪d, v₂⟫_ℝ = 0 := by
      simp only [d, inner_sub_left, inner_add_left, inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, hv2_norm, hv12_orth]; ring
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two] at hd1 hd2
    have h0 : d 0 * det2 ![v₁, v₂] = 0 := by dsimp [det2]; linear_combination v₂ 1 * hd1 - v₁ 1 * hd2
    have h1 : d 1 * det2 ![v₁, v₂] = 0 := by dsimp [det2]; linear_combination -v₂ 0 * hd1 + v₁ 0 * hd2
    exact sub_eq_zero.mp (by
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right hdet_ne
      · exact (mul_eq_zero.mp h1).resolve_right hdet_ne)
  -- Build `g : E2 ≃ᵢ E2` sending `(x, y) ↦ x • v₁ + y • v₂ + ν.pos p₀`!
  let O2 : E2 ≃ₗᵢ[ℝ] E2 :=
    { toLinearEquiv :=
        { toFun := fun x => x 0 • v₁ + x 1 • v₂
          invFun := fun y => WithLp.toLp 2 ![⟪y, v₁⟫_ℝ, ⟪y, v₂⟫_ℝ]
          map_add' := fun a b => by simp [add_smul]; abel
          map_smul' := fun c a => by simp [mul_smul, smul_add]
          left_inv := fun x => by
            ext i; fin_cases i <;>
              simp [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
                hv1_norm, hv2_norm, hv12_orth, real_inner_comm v₁ v₂]
          right_inv := fun y => (hparseval y).symm }
      norm_map' := fun x => by
        change ‖x 0 • v₁ + x 1 • v₂‖ = ‖x‖
        have hsq : ‖x 0 • v₁ + x 1 • v₂‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            conj_trivial, real_inner_self_eq_norm_sq, hv1_norm, hv2_norm, hv12_orth,
            real_inner_comm v₁ v₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Real.norm_eq_abs, sq_abs]
          ring
        nlinarith [hsq, norm_nonneg (x 0 • v₁ + x 1 • v₂), norm_nonneg x] }
  let g : E2 ≃ᵢ E2 := O2.toIsometryEquiv.trans (IsometryEquiv.vaddConst (ν.pos p₀))
  -- Step 6: Extract coordinates `eFun : ν.Site → ℤ × ℤ`, verify bijectivity and parity marks!
  have hsite_coords : ∀ p : ν.Site,
      ∃ a b : ℤ, ν.pos p = g (intVec2 a b) ∧ w p = w p₀ * (-1 : ℂ) ^ (a + b) := by
    intro p
    obtain ⟨zp, hzp_eq, hzp_ev⟩ := hzSite_mem p 0
    have hzp_vec : zSite p 0 = intVec4 zp := by ext i; exact hzp_eq i
    obtain ⟨a, b, ha, hb, hev⟩ := hproj_D4 zp hzp_ev
    have hip1 : ⟪ν.pos p - ν.pos p₀, v₁⟫_ℝ = (a : ℝ) := by
      have h1 : ⟪O (intVec4 zp), O u₁⟫_ℝ = (a : ℝ) := by rw [O.inner_map_map]; exact ha
      rw [← hzp_vec, hOz, hOu1_eq] at h1
      simpa [embed4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
        Fin.sum_univ_two] using h1
    have hip2 : ⟪ν.pos p - ν.pos p₀, v₂⟫_ℝ = (b : ℝ) := by
      have h1 : ⟪O (intVec4 zp), O u₂⟫_ℝ = (b : ℝ) := by rw [O.inner_map_map]; exact hb
      rw [← hzp_vec, hOz, hOu2_eq] at h1
      simpa [embed4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
        Fin.sum_univ_two] using h1
    refine ⟨a, b, ?_, ?_⟩
    · have hpos := hparseval (ν.pos p - ν.pos p₀)
      rw [hip1, hip2] at hpos
      change ν.pos p = ((a : ℝ) • v₁ + (b : ℝ) • v₂) + ν.pos p₀
      rw [← hpos]; abel
    · -- Parity mark from `⟪O (intVec4 zp), O (intVec4 z₁)⟫ = 2 * (θ p - θ p₀)`!
      have hip_z1 : ((∑ i : Fin 4, zp i * z₁ i : ℤ) : ℝ) = 2 * (θ p - θ p₀) := by
        have h1 : ⟪intVec4 zp, intVec4 z₁⟫_ℝ = ⟪O (intVec4 zp), O (intVec4 z₁)⟫_ℝ :=
          (O.inner_map_map _ _).symm
        rw [← hzp_vec, hOz, hOe1] at h1
        have hL : ⟪intVec4 zp, intVec4 z₁⟫_ℝ = ((∑ i : Fin 4, zp i * z₁ i : ℤ) : ℝ) := by
          push_cast; simp [intVec4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
        have hR : ⟪embed4 (offset p - offset p₀ + shift2 b₀ 0) (ν.pos p - ν.pos p₀),
            embed4 (WithLp.toLp 2 ![Real.sqrt 2, 0]) 0⟫_ℝ = 2 * (θ p - θ p₀) := by
          simp [embed4, offset, shift2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            Fin.sum_univ_four]
          calc Real.sqrt 2 * (Real.sqrt 2 * θ p - Real.sqrt 2 * θ p₀)
              = Real.sqrt 2 ^ 2 * (θ p - θ p₀) := by ring
            _ = 2 * (θ p - θ p₀) := by rw [hsq2]
        rw [← hL, ← hzp_vec, h1, hR]
      obtain ⟨k, hk⟩ := hev
      have hdiff_θ : θ p - θ p₀ = ((a + b : ℤ) : ℝ) / 2 + (k : ℝ) := by
        have h1 : ((∑ i : Fin 4, zp i * z₁ i : ℤ) : ℝ) = ((a + b : ℤ) : ℝ) + 2 * (k : ℝ) := by
          have : ∑ i : Fin 4, zp i * z₁ i = (a + b) + (k + k) := by linarith
          exact_mod_cast (by linarith : ∑ i : Fin 4, zp i * z₁ i = (a + b) + 2 * k)
        linarith
      have hwp : w p = w p₀ * Complex.exp (2 * Real.pi * Complex.I * ((θ p - θ p₀ : ℝ) : ℂ)) := by
        rw [← hexp_θ p, ← hexp_θ p₀, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hwp, hdiff_θ]
      congr 1
      have hexp_split : 2 * (Real.pi : ℂ) * Complex.I * (((((a + b : ℤ) : ℝ) / 2 + (k : ℝ) : ℝ)) : ℂ) =
          (((a + b : ℤ) : ℂ) * (Real.pi * Complex.I)) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hexp_split, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
  choose aOf bOf hpos_ab hw_ab using hsite_coords
  let eFun : ν.Site → ℤ × ℤ := fun p => (aOf p, bOf p)
  -- Injectivity of `eFun`: `ν.pos p = ν.pos q` implies `O (zSite p 0 - zSite q 0)` lies in `ℝ² × {0}`,
  -- so `zSite p 0 - zSite q 0 ∈ D₄ ∩ span(e₁, e₂) = ℤ e₁ + ℤ e₂`, forcing `X.pos (p, 0) = X.pos (q, m)` -> `p = q`!
  have heFun_inj : Function.Injective eFun := by
    intro p q hpq
    have hpos_eq : ν.pos p = ν.pos q := by
      rw [hpos_ab p, hpos_ab q]
      have ha : aOf p = aOf q := congrArg Prod.fst hpq
      have hb : bOf p = bOf q := congrArg Prod.snd hpq
      rw [ha, hb]
    have hdiff_mem : zSite p 0 - zSite q 0 ∈ D4 := hD4_sub _ _ (hzSite_mem p 0) (hzSite_mem q 0)
    have hOdiff : O (zSite p 0 - zSite q 0) = embed4 (offset p - offset q) 0 := by
      rw [map_sub, hOz, hOz, hpos_eq]
      ext i; fin_cases i <;> simp [embed4, shift2] <;> ring
    -- Subtract nearest `√2 ℤ²` lattice vector `shift2 b₀ m`: remainder in `D₄` has `‖·‖² ≤ 1 < 2`, hence `= 0`!
    let m0 : ℤ := round ((offset p 0 - offset q 0) / Real.sqrt 2)
    let m1 : ℤ := round ((offset p 1 - offset q 1) / Real.sqrt 2)
    let rem : E4 := (zSite p 0 - zSite q 0) - (m0 : ℝ) • intVec4 z₁ - (m1 : ℝ) • intVec4 z₂
    have hrem_mem : rem ∈ D4 := by
      obtain ⟨zd, hzd, hzd_ev⟩ := hdiff_mem
      refine ⟨fun i => zd i - m0 * z₁ i - m1 * z₂ i, fun i => by
        simp [rem, hzd i, intVec4], ?_⟩
      have hsum : ∑ i : Fin 4, (zd i - m0 * z₁ i - m1 * z₂ i) =
          (∑ i : Fin 4, zd i) - m0 * (∑ i : Fin 4, z₁ i) - m1 * (∑ i : Fin 4, z₂ i) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum]
      have hev1 : Even (∑ i : Fin 4, z₁ i) := by
        obtain ⟨z1', hz1', hev⟩ := hzSite_mem p₀ ![1, 0]
        have : z1' = z₁ := funext fun i => by
          have := (hz1' i).symm.trans (hz₁_eq i); exact_mod_cast this
        rwa [← this]
      have hev2 : Even (∑ i : Fin 4, z₂ i) := by
        obtain ⟨z2', hz2', hev⟩ := hzSite_mem p₀ ![0, 1]
        have : z2' = z₂ := funext fun i => by
          have := (hz2' i).symm.trans (hz₂_eq i); exact_mod_cast this
        rwa [← this]
      exact (hzd_ev.sub (hev1.mul_left m0)).sub (hev2.mul_left m1)
    have hOrem_sq : ‖O rem‖ ^ 2 ≤ 1 := by
      have hOrem : O rem = embed4 (WithLp.toLp 2
          ![(offset p 0 - offset q 0) - (m0 : ℝ) * Real.sqrt 2,
            (offset p 1 - offset q 1) - (m1 : ℝ) * Real.sqrt 2]) 0 := by
        dsimp [rem]; rw [map_sub, map_sub, map_smul, map_smul, hOdiff, hOe1, hOe2]
        ext i; fin_cases i <;> simp [embed4] <;> ring
      rw [hOrem]
      simp only [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Real.norm_eq_abs, sq_abs,
        PiLp.zero_apply, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hr0 : |(offset p 0 - offset q 0) / Real.sqrt 2 - (m0 : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have hr1 : |(offset p 1 - offset q 1) / Real.sqrt 2 - (m1 : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have hs0 : ((offset p 0 - offset q 0) - (m0 : ℝ) * Real.sqrt 2) ^ 2 ≤ 1 / 2 := by
        have h1 : (offset p 0 - offset q 0) - (m0 : ℝ) * Real.sqrt 2 =
            ((offset p 0 - offset q 0) / Real.sqrt 2 - (m0 : ℝ)) * Real.sqrt 2 := by
          field_simp [hpos2.ne']
        rw [h1, mul_pow, hsq2]
        have h2 : ((offset p 0 - offset q 0) / Real.sqrt 2 - (m0 : ℝ)) ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith [hr0, abs_nonneg ((offset p 0 - offset q 0) / Real.sqrt 2 - (m0 : ℝ))]
        linarith
      have hs1 : ((offset p 1 - offset q 1) - (m1 : ℝ) * Real.sqrt 2) ^ 2 ≤ 1 / 2 := by
        have h1 : (offset p 1 - offset q 1) - (m1 : ℝ) * Real.sqrt 2 =
            ((offset p 1 - offset q 1) / Real.sqrt 2 - (m1 : ℝ)) * Real.sqrt 2 := by
          field_simp [hpos2.ne']
        rw [h1, mul_pow, hsq2]
        have h2 : ((offset p 1 - offset q 1) / Real.sqrt 2 - (m1 : ℝ)) ^ 2 ≤ 1 / 4 := by
          rw [← sq_abs]; nlinarith [hr1, abs_nonneg ((offset p 1 - offset q 1) / Real.sqrt 2 - (m1 : ℝ))]
        linarith
      linarith
    have hrem0 : rem = 0 := by
      obtain ⟨zr, hzr, hzr_ev⟩ := hrem_mem
      have hsq_le : ((∑ i : Fin 4, zr i ^ 2 : ℤ) : ℝ) ≤ 1 := by
        rw [← O.norm_map] at hOrem_sq
        push_cast
        simpa [hzr, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hOrem_sq
      have hsq_int : ∑ i : Fin 4, zr i ^ 2 ≤ 1 := by exact_mod_cast hsq_le
      have hsq_ev : Even (∑ i : Fin 4, zr i ^ 2) := by
        have h1 : Even (∑ i : Fin 4, (zr i ^ 2 - zr i)) := by
          refine Finset.even_sum _ fun i _ => ?_
          rcases Int.even_or_odd (zr i) with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact ⟨2 * k ^ 2 - k, by rw [hk]; ring⟩
          · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
        have h2 : ∑ i : Fin 4, zr i ^ 2 = (∑ i : Fin 4, (zr i ^ 2 - zr i)) + ∑ i : Fin 4, zr i := by
          rw [← Finset.sum_add_distrib]; congr 1; ext i; ring
        rw [h2]; exact h1.add hzr_ev
      have hsq_zero : ∑ i : Fin 4, zr i ^ 2 = 0 := by
        obtain ⟨k, hk⟩ := hsq_ev
        have hnn : 0 ≤ ∑ i : Fin 4, zr i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        omega
      ext i
      rw [hzr i]
      have hi0 : zr i ^ 2 = 0 := by
        have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (zr j)) |>.mp hsq_zero i (Finset.mem_univ i)
        exact this
      have : zr i = 0 := sq_eq_zero_iff.mp hi0
      simp [this]
    -- Therefore `X.pos (p, 0) = X.pos (q, ![m0, m1])`, so `(p, 0) = (q, ![m0, m1])` by `e₄` + `g₄`!
    have hXeq : X.pos (p, 0) = X.pos (q, ![m0, m1]) := by
      have hOeq : O (zSite p 0 - zSite q 0) = embed4 (shift2 b₀ ![m0, m1]) 0 := by
        have hsub0 : zSite p 0 - zSite q 0 = (m0 : ℝ) • intVec4 z₁ + (m1 : ℝ) • intVec4 z₂ := by
          have := sub_eq_zero.mp (show (zSite p 0 - zSite q 0) - ((m0 : ℝ) • intVec4 z₁ + (m1 : ℝ) • intVec4 z₂) = 0 by
            rw [← hrem0]; dsimp [rem]; abel)
          exact this
        rw [hsub0, map_add, map_smul, map_smul, hOe1, hOe2]
        ext i; fin_cases i <;> simp [embed4, shift2, b₀]
      rw [hOdiff] at hOeq
      have hoff_eq : offset p = offset q + shift2 b₀ ![m0, m1] := by
        ext i; fin_cases i
        · have hi := congrArg (fun x : E4 => x 0) hOeq
          simp [embed4] at hi
          change offset p 0 = offset q 0 + (shift2 b₀ ![m0, m1]) 0; linarith
        · have hi := congrArg (fun x : E4 => x 1) hOeq
          simp [embed4] at hi
          change offset p 1 = offset q 1 + (shift2 b₀ ![m0, m1]) 1; linarith
      change embed4 (offset p + shift2 b₀ 0) (ν.pos p) = embed4 (offset q + shift2 b₀ ![m0, m1]) (ν.pos q)
      rw [hpos_eq, hoff_eq]; simp [shift2]
    have hpair_eq : (p, (0 : Fin 2 → ℤ)) = (q, ![m0, m1]) :=
      e₄.injective (Subtype.ext (g₄.injective (by rw [← he₄, ← he₄, hXeq])))
    exact (Prod.mk.inj hpair_eq).1
  -- Surjectivity of `eFun`: for any `(a, b) ∈ ℤ × ℤ`, `hsurj_D4` gives `z ∈ D₄`, so `z + e₄ (p₀, 0) ∈ D₄`
  -- equals `e₄ (p, n)` for some `(p, n)`, and `eFun p = (a, b)`!
  have heFun_surj : Function.Surjective eFun := by
    rintro ⟨a, b⟩
    obtain ⟨z, hz_ev, hz_u1, hz_u2⟩ := hsurj_D4 a b
    have hz_mem : intVec4 z + (e₄ (p₀, 0) : E4) ∈ D4 :=
      hD4_add _ _ ⟨z, fun _ => rfl, hz_ev⟩ (e₄ (p₀, 0)).property
    obtain ⟨⟨p, n⟩, hpn⟩ := e₄.surjective ⟨intVec4 z + (e₄ (p₀, 0) : E4), hz_mem⟩
    have hzSite_eq : zSite p n = intVec4 z := by
      dsimp [zSite]; rw [hpn]; simp
    have hpos_p : ν.pos p = g (intVec2 a b) := by
      have hip1 : ⟪ν.pos p - ν.pos p₀, v₁⟫_ℝ = (a : ℝ) := by
        have h1 : ⟪O (intVec4 z), O u₁⟫_ℝ = (a : ℝ) := by rw [O.inner_map_map]; exact hz_u1
        rw [← hzSite_eq, hOz, hOu1_eq] at h1
        simpa [embed4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two] using h1
      have hip2 : ⟪ν.pos p - ν.pos p₀, v₂⟫_ℝ = (b : ℝ) := by
        have h1 : ⟪O (intVec4 z), O u₂⟫_ℝ = (b : ℝ) := by rw [O.inner_map_map]; exact hz_u2
        rw [← hzSite_eq, hOz, hOu2_eq] at h1
        simpa [embed4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
          Fin.sum_univ_two] using h1
      have hpos := hparseval (ν.pos p - ν.pos p₀)
      rw [hip1, hip2] at hpos
      change ν.pos p = ((a : ℝ) • v₁ + (b : ℝ) • v₂) + ν.pos p₀
      rw [← hpos]; abel
    refine ⟨p, ?_⟩
    have hvec_eq : intVec2 (aOf p) (bOf p) = intVec2 a b :=
      g.injective (by rw [← hpos_ab p, hpos_p])
    have ha : aOf p = a := by
      have := congrArg (fun x : E2 => x 0) hvec_eq
      simp only [intVec2, Matrix.cons_val_zero] at this; exact_mod_cast this
    have hb : bOf p = b := by
      have := congrArg (fun x : E2 => x 1) hvec_eq
      simp [intVec2] at this; exact_mod_cast this
    exact Prod.ext ha hb
  let e : ν.Site ≃ ℤ × ℤ := Equiv.ofBijective eFun ⟨heFun_inj, heFun_surj⟩
  exact ⟨g, w p₀, e, hm.1 p₀, fun p => hpos_ab p, fun p => hw_ab p⟩

end RotationsPlanar.PartVICorollary
