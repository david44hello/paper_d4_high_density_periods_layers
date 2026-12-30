-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.Poisson2D
public import Rotations.PartII_Horizontal
public import Rotations.LayerCompact
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Spectral and diffraction toolkit for Parts II, IV, and V
Version 1.00. Reusable Følner disk selection, half-disk sampling isometry and Bessel
bound, finite Hermitian contraction trace inequalities, subsequential Radon vague
limits via Riesz-Markov-Kakutani, and angular averaging of `movingFrac` / `diskOverlap`.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.SpectralTools

open Real MeasureTheory Filter FourierTransform RotationsPlanar.PartIIHorizontal
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical ComplexOrder

private lemma integral_sum_finset {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  have hpair : Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      have hx' : Integrable (f x) μ := hf x (Finset.mem_cons_self x s)
      have hs' := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
      simp_rw [Finset.sum_cons]
      exact ⟨hx'.add hs'.1, by rw [integral_add hx' hs'.1, hs'.2]⟩
  exact hpair.2

private lemma continuous_sum_finset {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons x s hx ih =>
    simp_rw [Finset.sum_cons]
    exact (hf x (Finset.mem_cons_self x s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-! ## 1. Finite Hermitian contraction trace inequalities -/

/-- For any two positive semidefinite complex matrices `A, B`, `0 ≤ (A * B).trace.re`. -/
theorem posSemidef_trace_mul_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let U : Matrix n n ℂ := hA.1.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues)
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.1.spectral_theorem
  have htr : (A * B).trace = (D * (star U * B * U)).trace := by
    rw [hspec]
    calc (U * D * star U * B).trace
        = (U * (D * star U * B)).trace := by simp [Matrix.mul_assoc]
      _ = (D * star U * B * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * (star U * B * U)).trace := by simp [Matrix.mul_assoc]
  have hrew : (D * (star U * B * U)).trace =
      ∑ i : n, ((hA.1.eigenvalues i : ℝ) : ℂ) * ((Uᴴ * B * U) i i) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.star_eq_conjTranspose]
  rw [htr, hrew, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hP : (Uᴴ * B * U).PosSemidef := hB.conjTranspose_mul_mul_same U
  have h1 := hP.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
  simpa [Matrix.mulVec_single, dotProduct_single] using h1

/-- Two-contraction trace lower bound: if `0 ≤ P ≤ I` and `0 ≤ Q ≤ I`, then
`Re(tr(P Q)) ≥ Re(tr(P)) + Re(tr(Q)) - Fintype.card n`. -/
theorem contraction_two_trace {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ}
    (hP : (1 - P).PosSemidef) (hQ : (1 - Q).PosSemidef) :
    P.trace.re + Q.trace.re - (Fintype.card n : ℝ) ≤ (P * Q).trace.re := by
  have hnn := posSemidef_trace_mul_re_nonneg hP hQ
  have hexp : ((1 - P) * (1 - Q)).trace =
      ((Fintype.card n : ℂ) - P.trace - Q.trace + (P * Q).trace) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_one]
    ring
  rw [hexp] at hnn
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hnn
  linarith

/-- Three-contraction trace lower bound: if `P₁ + P₂ ≤ I` and `Q ≤ I`, then
`Re(tr(P₁ Q)) + Re(tr(P₂ Q)) ≥ Re(tr(P₁)) + Re(tr(P₂)) + Re(tr(Q)) - Fintype.card n`. -/
theorem contraction_three_trace {n : Type*} [Fintype n] [DecidableEq n]
    {P₁ P₂ Q : Matrix n n ℂ}
    (hP12 : (1 - P₁ - P₂).PosSemidef) (hQ : (1 - Q).PosSemidef) :
    P₁.trace.re + P₂.trace.re + Q.trace.re - (Fintype.card n : ℝ) ≤
      (P₁ * Q).trace.re + (P₂ * Q).trace.re := by
  have hnn := posSemidef_trace_mul_re_nonneg hP12 hQ
  have hexp : ((1 - P₁ - P₂) * (1 - Q)).trace =
      ((Fintype.card n : ℂ) - P₁.trace - P₂.trace - Q.trace + (P₁ * Q).trace + (P₂ * Q).trace) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.trace_sub, Matrix.trace_one]
    ring
  rw [hexp] at hnn
  simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re] at hnn
  linarith

/-! ## 2. Complex autocorrelation & half-disk sampling isometry / Bessel bound -/

/-- Complex autocorrelation of any compactly supported 2D Schwartz function `φ`:
builds `h : 𝓢(E2, ℂ)` with `tsupport h ⊆ closedBall 0 (2 * r)` (when `tsupport φ ⊆ closedBall c r`),
`(𝓕 h) y = ‖(𝓕 φ) y‖²`, and `h 0 = ∫ ξ, ‖φ ξ‖²`. -/
theorem exists_complex_autocorr_E2 (φ : 𝓢(E2, ℂ)) (hφ_supp : HasCompactSupport φ)
    {c : E2} {r : ℝ} (hr : 0 < r) (hφ_ball : tsupport φ ⊆ Metric.closedBall c r) :
    ∃ h : 𝓢(E2, ℂ),
      HasCompactSupport h ∧
      tsupport h ⊆ Metric.closedBall (0 : E2) (2 * r) ∧
      (∀ y : E2, (𝓕 h) y = ((‖(𝓕 φ) y‖ ^ 2 : ℝ) : ℂ)) ∧
      h 0 = ((∫ ξ : E2, ‖φ ξ‖ ^ 2 : ℝ) : ℂ) := by
  -- Build `φ_conj_neg : 𝓢(E2, ℂ)` with `φ_conj_neg y = star ((𝓕 φ) y)`!
  let Fφ : 𝓢(E2, ℂ) := 𝓕 φ
  let Fφ_conj : 𝓢(E2, ℂ) :=
    SchwartzMap.mk (fun y => starRingEnd ℂ (Fφ y))
      (Complex.conjCLE.contDiff.comp Fφ.smooth')
      (by
        intro k n
        obtain ⟨C, hC⟩ := Fφ.decay' k n
        refine ⟨C, fun y => ?_⟩
        have hcomp : (fun z : E2 => starRingEnd ℂ (Fφ z)) =
            Complex.conjCLE.toContinuousLinearMap ∘ (Fφ : E2 → ℂ) := rfl
        have hsm : ContDiff ℝ ∞ (Fφ : E2 → ℂ) := Fφ.smooth'
        rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_left Complex.conjCLE.toContinuousLinearMap
          hsm.contDiffAt (by exact_mod_cast le_top)]
        have h1 := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
          Complex.conjCLE.toContinuousLinearMap (iteratedFDeriv ℝ n (Fφ : E2 → ℂ) y)
        have hcn : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Complex.conjCLE]
        calc ‖y‖ ^ k * ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
                (iteratedFDeriv ℝ n (Fφ : E2 → ℂ) y)‖
            ≤ ‖y‖ ^ k * (1 * ‖iteratedFDeriv ℝ n (Fφ : E2 → ℂ) y‖) :=
              mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_right hcn (norm_nonneg _))) (by positivity)
          _ = ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (Fφ : E2 → ℂ) y‖ := by ring
          _ ≤ C := hC y)
  let q : 𝓢(E2, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) Fφ Fφ_conj
  have hq_apply : ∀ y : E2, q y = ((‖(𝓕 φ) y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    change (𝓕 φ) y * starRingEnd ℂ ((𝓕 φ) y) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let h : 𝓢(E2, ℂ) := 𝓕⁻ q
  have hFh : ∀ y : E2, (𝓕 h) y = ((‖(𝓕 φ) y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    dsimp [h]; rw [FourierTransform.fourier_fourierInv_eq]; exact hq_apply y
  -- Identify `h ξ = ∫ η, φ (ξ + η) * star (φ η)` via Fourier inversion!
  let convφ : E2 → ℂ := fun ξ => ∫ η : E2, φ (ξ + η) * starRingEnd ℂ (φ η)
  have hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E2, ‖φ x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn φ.continuous.continuousOn
    refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport φ
    · exact le_trans (hM x hx) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_left _ _
  obtain ⟨M, hM0, hM⟩ := hφ_bdd
  have hconv_cont : Continuous convφ := by
    have hint_dom : Integrable (fun η : E2 => M * ‖φ η‖) volume :=
      (φ.continuous.integrable_of_hasCompactSupport hφ_supp).norm.const_mul M
    refine continuous_of_dominated (bound := fun η : E2 => M * ‖φ η‖)
      (fun ξ => ((φ.continuous.comp (continuous_const.add continuous_id)).mul
        (Complex.continuous_conj.comp φ.continuous)).aestronglyMeasurable)
      (fun ξ => Filter.Eventually.of_forall fun η => ?_) hint_dom
      (Filter.Eventually.of_forall fun η =>
        (φ.continuous.comp (continuous_id.add continuous_const)).mul continuous_const)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hconv_supp : ∀ ξ : E2, 2 * r < ‖ξ‖ → convφ ξ = 0 := by
    intro ξ hξ
    dsimp [convφ]
    have hzero : ∀ η : E2, φ (ξ + η) * starRingEnd ℂ (φ η) = 0 := by
      intro η
      by_cases hη : r < ‖η - c‖
      · have hnot : η ∉ tsupport φ := fun hm => by
          have := Metric.mem_closedBall.mp (hφ_ball hm); rw [dist_eq_norm] at this; linarith
        rw [image_eq_zero_of_notMem_tsupport hnot, map_zero, mul_zero]
      · push Not at hη
        have hsum : r < ‖(ξ + η) - c‖ := by
          have htri := norm_sub_le (ξ + η - c) (η - c)
          have heq : (ξ + η - c) - (η - c) = ξ := by abel
          rw [heq] at htri; linarith
        have hnot : ξ + η ∉ tsupport φ := fun hm => by
          have := Metric.mem_closedBall.mp (hφ_ball hm); rw [dist_eq_norm] at this; linarith
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    simp_rw [hzero]; exact integral_zero _ _
  have hconv_cs : HasCompactSupport convφ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E2) (2 * r)) fun ξ hξ =>
      hconv_supp ξ (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)
  have hconv_int : Integrable convφ volume := hconv_cont.integrable_of_hasCompactSupport hconv_cs
  have hF_conv : 𝓕 convφ = (q : E2 → ℂ) := by
    funext y
    rw [Real.fourier_eq']
    have h1 : (∫ ξ : E2, Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • convφ ξ) =
        ∫ ξ : E2, ∫ η : E2,
          Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            φ (ξ + η) * starRingEnd ℂ (φ η) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp [convφ]; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)
    rw [h1]
    let K : E2 × E2 → ℂ := fun p =>
      Complex.exp (((-2 * Real.pi * ⟪p.1, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        φ (p.1 + p.2) * starRingEnd ℂ (φ p.2)
    have hK_int : Integrable K (volume.prod volume) := by
      have hK_cont : Continuous K :=
        ((Continuous.cexp (by fun_prop)).mul
          (φ.continuous.comp (continuous_fst.add continuous_snd))).mul
          (Complex.continuous_conj.comp (φ.continuous.comp continuous_snd))
      have hK_supp : HasCompactSupport K := by
        refine HasCompactSupport.intro
          ((isCompact_closedBall (0 : E2) (2 * r)).prod (isCompact_closedBall c r)) ?_
        rintro ⟨ξ, η⟩ hmem; dsimp [K]
        by_cases hη : r < ‖η - c‖
        · have hnot : η ∉ tsupport φ := fun hm => by
            have := Metric.mem_closedBall.mp (hφ_ball hm); rw [dist_eq_norm] at this; linarith
          rw [image_eq_zero_of_notMem_tsupport hnot, map_zero, mul_zero]
        · push Not at hη
          have hξ : 2 * r < ‖ξ‖ := by
            by_contra hle; push Not at hle
            exact hmem ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
              by simpa [Metric.mem_closedBall, dist_eq_norm] using hη⟩
          have hsum : r < ‖(ξ + η) - c‖ := by
            have htri := norm_sub_le (ξ + η - c) (η - c)
            have heq : (ξ + η - c) - (η - c) = ξ := by abel
            rw [heq] at htri; linarith
          have hnot : ξ + η ∉ tsupport φ := fun hm => by
            have := Metric.mem_closedBall.mp (hφ_ball hm); rw [dist_eq_norm] at this; linarith
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]
      exact hK_cont.integrable_of_hasCompactSupport hK_supp
    rw [integral_integral_swap hK_int]
    have hinner : ∀ η : E2,
        (∫ ξ : E2, Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ (ξ + η) * starRingEnd ℂ (φ η)) =
        (starRingEnd ℂ (Complex.exp (((-2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ η)) *
          (𝓕 φ) y := by
      intro η
      have hshift := integral_add_right_eq_self (μ := (volume : Measure E2))
        (fun u : E2 => Complex.exp (((-2 * Real.pi * ⟪u - η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ u * starRingEnd ℂ (φ η)) η
      have hrew : (fun ξ : E2 => Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ (ξ + η) * starRingEnd ℂ (φ η)) =
          fun ξ : E2 => Complex.exp (((-2 * Real.pi * ⟪ξ + η - η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ (ξ + η) * starRingEnd ℂ (φ η) := by
        funext ξ; rw [add_sub_cancel_right]
      rw [hrew, hshift, SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, inner_sub_left]
      have hcexp : (starRingEnd ℂ) (((-2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hcexp]
      have hexp : ((-2 * Real.pi * (⟪u, y⟫_ℝ - ⟪η, y⟫_ℝ) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I +
          ((-2 * Real.pi * ⟪u, y⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_add]; ring
    simp_rw [hinner]
    rw [integral_mul_const, integral_conj, ← Real.fourier_eq', ← SchwartzMap.fourier_coe,
      hq_apply y, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hh_eq : ∀ ξ : E2, h ξ = convφ ξ := fun ξ => by
    have h1 := congrFun (hconv_cont.fourierInv_fourier_eq hconv_int (by rw [hF_conv]; exact q.integrable)) ξ
    rw [hF_conv] at h1; dsimp [h]; rw [SchwartzMap.fourierInv_coe]; exact h1
  refine ⟨h, HasCompactSupport.intro (isCompact_closedBall (0 : E2) (2 * r)) fun ξ hξ => by
      rw [hh_eq ξ]; exact hconv_supp ξ (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ),
    ?_, hFh, ?_⟩
  · refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hξ (by rw [hh_eq ξ]; exact hconv_supp ξ hgt)
  · rw [hh_eq 0]; dsimp [convφ]; simp only [zero_add]
    have hrew : (fun η : E2 => φ η * starRingEnd ℂ (φ η)) = fun η : E2 => ((‖φ η‖ ^ 2 : ℝ) : ℂ) := by
      funext η; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hrew]
    have hcs2 : HasCompactSupport (fun η : E2 => ‖φ η‖ ^ 2) :=
      hφ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
    have hint : Integrable (fun η : E2 => ‖φ η‖ ^ 2) volume :=
      (φ.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs2
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint

/-- Half-disk sampling isometry: for any `φ : 𝓢(E2, ℂ)` supported in an open ball `B_{1/2}(c)`,
`∑' l, ω_l * ‖(𝓕 φ)(p_l)‖² = ∫ ‖φ‖²`. -/
theorem half_disk_sampling_isometry {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    (φ : 𝓢(E2, ℂ)) (hφ_supp : HasCompactSupport φ) {c : E2}
    (hφ_ball : tsupport φ ⊆ Metric.ball c (1 / 2)) :
    HasSum (fun l : D.Layer => layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2)
      (∫ ξ : E2, ‖φ ξ‖ ^ 2) := by
  -- Find `r ∈ (0, 1/2)` with `tsupport φ ⊆ closedBall c r`!
  have hr_ex : ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ tsupport φ ⊆ Metric.closedBall c r := by
    by_cases hemp : (tsupport φ).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hφ_supp.isCompact.exists_isMaxOn hemp
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
      have hlt : ‖x₀ - c‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hφ_ball hx₀
      refine ⟨(‖x₀ - c‖ + 1 / 2) / 2, by linarith [norm_nonneg (x₀ - c)], by linarith, fun x hx => ?_⟩
      have h1 : ‖x - c‖ ≤ ‖x₀ - c‖ := hmax hx
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact ⟨1 / 4, by norm_num, by norm_num, by rw [hemp]; exact Set.empty_subset _⟩
  obtain ⟨r, hr_pos, hr_lt, hr_sub⟩ := hr_ex
  obtain ⟨h, hh_supp, hh_ball, hh_F, hh_0⟩ := exists_complex_autocorr_E2 φ hφ_supp hr_pos hr_sub
  have hh_ball1 : tsupport h ⊆ Metric.ball (0 : E2) 1 := fun x hx => by
    have hle := Metric.mem_closedBall.mp (hh_ball hx); rw [dist_zero_right] at hle
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hsum := td.unweighted_gap h hh_supp hh_ball1
  have hre := Complex.reCLM.hasSum hsum
  rw [hh_0, Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun l => ?_
  rw [hh_F, Complex.reCLM_apply]
  have : ((layerWeight D l : ℂ) * ((‖(𝓕 φ) (D.transverse l)‖ ^ 2 : ℝ) : ℂ)) =
      ((layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

/-- Half-disk Bessel bound: for any finite set `F : Finset D.Layer`, vector `v : D.Layer → ℂ`,
and any smooth real bump `0 ≤ χ ≤ 1` supported in `Metric.ball c (1/2)`:
`∫ ξ, χ ξ * ‖∑ l ∈ F, √(ω_l) * v l * e^{-2πi ⟪p_l, ξ⟫}‖² ≤ ∑ l ∈ F, ‖v l‖²`. -/
theorem half_disk_bessel_smooth {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    (F : Finset D.Layer) (v : D.Layer → ℂ) {c : E2}
    (χ : E2 → ℝ) (hχ_supp : HasCompactSupport χ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_ball : tsupport χ ⊆ Metric.ball c (1 / 2))
    (hχ_bd : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) :
    (∫ ξ : E2, χ ξ * ‖∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      ∑ l ∈ F, ‖v l‖ ^ 2 := by
  let g : E2 → ℂ := fun ξ => ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
    Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hg_smooth : ContDiff ℝ ∞ g := by
    refine ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.cexp ?_)
    have hlin : ContDiff ℝ ∞ (fun ξ : E2 => -2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ) :=
      contDiff_const.mul ((innerSL ℝ (D.transverse l)).contDiff)
    exact (Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const
  let φ : 𝓢(E2, ℂ) :=
    (HasCompactSupport.mul_right (hχ_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp hχ_smooth).mul (Complex.conjCLE.contDiff.comp hg_smooth))
  have hφ_apply : ∀ ξ : E2, φ ξ = ((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ) := fun _ => rfl
  have hφ_supp : HasCompactSupport φ := HasCompactSupport.mul_right (hχ_supp.comp_left Complex.ofReal_zero)
  have hφ_ball : tsupport φ ⊆ Metric.ball c (1 / 2) := fun ξ hξ => by
    have h1 : ξ ∈ tsupport (fun x : E2 => ((χ x : ℝ) : ℂ)) := tsupport_mul_subset_left hξ
    exact hχ_ball (tsupport_comp_subset Complex.ofReal_zero χ h1)
  -- Key identity: `((∫ ξ, χ ξ * ‖g ξ‖² : ℝ) : ℂ) = ∑ l ∈ F, √ω_l * v l * (𝓕 φ) (p_l)`!
  have hI_eq : ((∫ ξ : E2, χ ξ * ‖g ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l * (𝓕 φ) (D.transverse l) := by
    have hterm : ∀ l ∈ F,
        ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l * (𝓕 φ) (D.transverse l) =
          ∫ ξ : E2, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ξ := by
      intro l _
      rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [smul_eq_mul, real_inner_comm]; ring
    rw [Finset.sum_congr rfl hterm, ← integral_sum_finset]
    · have hint_eq : (fun ξ : E2 => ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ξ) =
          fun ξ : E2 => ((χ ξ * ‖g ξ‖ ^ 2 : ℝ) : ℂ) := by
        funext ξ
        rw [← Finset.sum_mul, hφ_apply]
        have h1 : g ξ * (((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)) =
            ((χ ξ : ℝ) : ℂ) * (g ξ * starRingEnd ℂ (g ξ)) := by ring
        change g ξ * (((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)) = _
        rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hint_eq]
      have hint_r : Integrable (fun ξ : E2 => χ ξ * ‖g ξ‖ ^ 2) volume :=
        ((hχ_smooth.continuous.mul (hg_smooth.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          hχ_supp.mul_right)
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_r).symm
    · intro l _
      exact (((continuous_const.mul (Continuous.cexp (by fun_prop))).mul φ.continuous).integrable_of_hasCompactSupport
        hφ_supp.mul_left)
  -- Cauchy-Schwarz on `F` + `half_disk_sampling_isometry`!
  set I : ℝ := ∫ ξ : E2, χ ξ * ‖g ξ‖ ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun ξ => mul_nonneg (hχ_bd ξ).1 (sq_nonneg _)
  have hisom := half_disk_sampling_isometry td φ hφ_supp hφ_ball
  obtain ⟨W, hW⟩ := td.weight_bounds
  have hF_le_int : ∑ l ∈ F, layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2 ≤ ∫ ξ : E2, ‖φ ξ‖ ^ 2 :=
    sum_le_hasSum F (fun l _ => mul_nonneg (by linarith [(hW l).1]) (sq_nonneg _)) hisom
  have hint_φ_le : (∫ ξ : E2, ‖φ ξ‖ ^ 2) ≤ I := by
    have hcs2 : HasCompactSupport (fun ξ : E2 => ‖φ ξ‖ ^ 2) :=
      hφ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
    refine integral_mono
      ((φ.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs2)
      ((hχ_smooth.continuous.mul (hg_smooth.continuous.norm.pow 2)).integrable_of_hasCompactSupport hχ_supp.mul_right)
      fun ξ => ?_
    rw [hφ_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bd ξ).1, Complex.norm_conj, mul_pow]
    have h0 := (hχ_bd ξ).1; have h1 := (hχ_bd ξ).2
    exact mul_le_mul_of_nonneg_right (by nlinarith [h0, h1]) (sq_nonneg ‖g ξ‖)
  have hcs : I ^ 2 ≤ (∑ l ∈ F, ‖v l‖ ^ 2) * (∑ l ∈ F, layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2) := by
    have hnorm_I : I = ‖((I : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
    rw [hnorm_I, hI_eq]
    have htri : ‖∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l * (𝓕 φ) (D.transverse l)‖ ≤
        ∑ l ∈ F, ‖v l‖ * (Real.sqrt (layerWeight D l) * ‖(𝓕 φ) (D.transverse l)‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact le_of_eq (by ring)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    refine le_trans hsq ?_
    have hfin_cs := Finset.sum_mul_sq_le_sq_mul_sq F (fun l => ‖v l‖)
      (fun l => Real.sqrt (layerWeight D l) * ‖(𝓕 φ) (D.transverse l)‖)
    refine le_trans hfin_cs (le_of_eq ?_)
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, Real.sq_sqrt (by linarith [(hW l).1])]
  have hI_sq : I ^ 2 ≤ (∑ l ∈ F, ‖v l‖ ^ 2) * I :=
    le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hF_le_int hint_φ_le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hI0 : I = 0
  · rw [hI0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hI_sq) (lt_of_le_of_ne hI_nn (Ne.symm hI0))

/-! ## 3. Infinitude of nonempty marked-gap subfamilies and Følner disks -/

/-- A nonempty subset of layers carrying a nonzero marked gap of positive radius `h > 0`
must be infinite (by Vandermonde evaluation on a short ray inside `B_h`). -/
theorem infinite_of_nonempty_marked_gap {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {S : Set D.Layer} (hne : S.Nonempty) {m : D.Layer → ℂ} (hm1 : ∀ l ∈ S, ‖m l‖ = 1)
    {h : ℝ} (hh : 0 < h)
    (hgap : ∀ f : 𝓢(E2, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E2) h →
      HasSum (fun l : D.Layer => if l ∈ S then (layerWeight D l : ℂ) * m l * (𝓕 f) (D.transverse l) else 0) 0) :
    S.Infinite := by
  intro hfin
  let F : Finset D.Layer := hfin.toFinset
  have hF_ne : F.Nonempty := by obtain ⟨l₀, hl₀⟩ := hne; exact ⟨l₀, (Set.Finite.mem_toFinset hfin).mpr hl₀⟩
  let c : D.Layer → ℂ := fun l => (layerWeight D l : ℂ) * m l
  let G : E2 → ℂ := fun ξ => ∑ l ∈ F, c l * Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hG_cont : Continuous G := continuous_sum_finset F fun l _ => continuous_const.mul (Continuous.cexp (by fun_prop))
  -- Step 1: `G ξ = 0` for all `ξ ∈ Metric.ball 0 h`!
  have hG_zero : ∀ ξ ∈ Metric.ball (0 : E2) h, G ξ = 0 := by
    intro ξ₀ hξ₀
    by_contra hne0
    have hnorm0 : 0 < ‖G ξ₀‖ := norm_pos_iff.mpr hne0
    set d : ℝ := min (h - ‖ξ₀‖) 1
    have hd_pos : 0 < d := lt_min (by simpa [Metric.mem_ball, dist_zero_right] using hξ₀) zero_lt_one
    -- By continuity of `ξ ↦ (G ξ * star (G ξ₀)).re`, pick `r ∈ (0, d)` where it stays `> ‖G ξ₀‖² / 2` on `ball ξ₀ r`!
    have hcont_re : Continuous (fun ξ : E2 => (G ξ * starRingEnd ℂ (G ξ₀)).re) :=
      Complex.continuous_re.comp (hG_cont.mul continuous_const)
    have hval0 : (G ξ₀ * starRingEnd ℂ (G ξ₀)).re = ‖G ξ₀‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hnhds : {ξ : E2 | ‖G ξ₀‖ ^ 2 / 2 < (G ξ * starRingEnd ℂ (G ξ₀)).re} ∈ 𝓝 ξ₀ :=
      hcont_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by nlinarith [hval0, hnorm0]))
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hnhds
    set r : ℝ := min r₀ d
    have hr_pos : 0 < r := lt_min hr₀_pos hd_pos
    obtain ⟨ψ0, hψ0_supp, hψ0_ball, hψ0_0, hψ0_half, hψ0_val⟩ := Poisson2D.exists_smooth_bump_E2 hr_pos
    let f : 𝓢(E2, ℂ) := SchwartzMap.compSubConstCLM ℂ ξ₀ ψ0
    have hf_apply : ∀ ξ, f ξ = ψ0 (ξ - ξ₀) := fun _ => rfl
    have hf_supp : HasCompactSupport f := by
      have : (f : E2 → ℂ) = fun ξ => ψ0 (ξ - ξ₀) := rfl
      rw [HasCompactSupport, this]; exact hψ0_supp.comp_homeomorph (Homeomorph.subRight ξ₀)
    have hf_ball : tsupport f ⊆ Metric.ball (0 : E2) h := fun ξ hξ => by
      have h1 : ξ - ξ₀ ∈ tsupport ψ0 := by
        have hcomp : (f : E2 → ℂ) = (ψ0 : E2 → ℂ) ∘ Homeomorph.subRight ξ₀ := rfl
        rw [hcomp, tsupport_comp_eq_preimage] at hξ; exact hξ
      have hlt : ‖ξ - ξ₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hψ0_ball h1
      have htri := norm_add_le (ξ - ξ₀) ξ₀; simp only [sub_add_cancel] at htri
      have hr_le : r ≤ h - ‖ξ₀‖ := le_trans (min_le_right _ _) (min_le_left _ _)
      rw [Metric.mem_ball, dist_zero_right]; linarith
    -- Evaluate `hgap f`: `0 = ∑ l ∈ F, c l * (𝓕 f)(p_l) = ∫ ξ, f ξ * G ξ`!
    have hsum0 := (hgap f hf_supp hf_ball).tsum_eq
    have htsum_F : (∑' l : D.Layer, if l ∈ S then c l * (𝓕 f) (D.transverse l) else 0) =
        ∑ l ∈ F, c l * (𝓕 f) (D.transverse l) := by
      rw [tsum_eq_sum (s := F)]
      · refine Finset.sum_congr rfl fun l hl => by rw [if_pos ((Set.Finite.mem_toFinset hfin).mp hl)]
      · intro l hl; rw [if_neg (fun h => hl ((Set.Finite.mem_toFinset hfin).mpr h))]
    rw [htsum_F] at hsum0
    have hint_eq : ∑ l ∈ F, c l * (𝓕 f) (D.transverse l) = ∫ ξ : E2, f ξ * G ξ := by
      have hterm : ∀ l ∈ F, c l * (𝓕 f) (D.transverse l) =
          ∫ ξ : E2, f ξ * (c l * Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
        intro l _
        rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [smul_eq_mul, real_inner_comm]; ring
      rw [Finset.sum_congr rfl hterm, ← integral_sum_finset]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp [G]; rw [Finset.mul_sum])
      · intro l _
        exact (f.continuous.mul (continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
          hf_supp.mul_right
    rw [hint_eq] at hsum0
    -- Multiply by `star (G ξ₀)` and take real part: strictly positive on `closedBall ξ₀ (r/2)`!
    have hre0 : (∫ ξ : E2, (f ξ).re * (G ξ * starRingEnd ℂ (G ξ₀)).re) = 0 := by
      have h1 : ∫ ξ : E2, f ξ * G ξ * starRingEnd ℂ (G ξ₀) = 0 := by
        rw [integral_mul_const, hsum0, zero_mul]
      have h2 := congrArg Complex.re h1
      rw [Complex.zero_re] at h2
      have hint_fG : Integrable (fun ξ : E2 => f ξ * G ξ * starRingEnd ℂ (G ξ₀)) volume :=
        ((f.continuous.mul hG_cont).mul continuous_const).integrable_of_hasCompactSupport
          (hf_supp.mul_right.mul_right)
      have hre_comm := Complex.reCLM.integral_comp_comm hint_fG
      rw [Complex.reCLM_apply, h2] at hre_comm
      rw [← hre_comm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have him : (f ξ).im = 0 := (hψ0_val (ξ - ξ₀)).1
      dsimp only
      symm
      rw [Complex.reCLM_apply, mul_assoc, Complex.mul_re, him, zero_mul, sub_zero]
    have hpos_int : 0 < ∫ ξ : E2, (f ξ).re * (G ξ * starRingEnd ℂ (G ξ₀)).re := by
      have hlow : ∀ ξ : E2,
          (Metric.closedBall ξ₀ (r / 2)).indicator (fun _ => ‖G ξ₀‖ ^ 2 / 2) ξ ≤
            (f ξ).re * (G ξ * starRingEnd ℂ (G ξ₀)).re := by
        intro ξ
        by_cases hξ : ξ ∈ Metric.closedBall ξ₀ (r / 2)
        · rw [Set.indicator_of_mem hξ]
          have hle : ‖ξ - ξ₀‖ ≤ r / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
          have hf1 : f ξ = 1 := by rw [hf_apply]; exact hψ0_half _ hle
          rw [hf1, Complex.one_re, one_mul]
          have hmem_r0 : ξ ∈ Metric.ball ξ₀ r₀ := by
            rw [Metric.mem_ball, dist_eq_norm]
            have : r ≤ r₀ := min_le_left _ _; linarith
          exact (hr₀_ball hmem_r0).le
        · rw [Set.indicator_of_notMem hξ]
          by_cases hsupp : ξ ∈ tsupport f
          · have h1 : ξ - ξ₀ ∈ tsupport ψ0 := by
              have hcomp : (f : E2 → ℂ) = (ψ0 : E2 → ℂ) ∘ Homeomorph.subRight ξ₀ := rfl
              rw [hcomp, tsupport_comp_eq_preimage] at hsupp; exact hsupp
            have hlt : ‖ξ - ξ₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hψ0_ball h1
            have hmem_r0 : ξ ∈ Metric.ball ξ₀ r₀ := by
              rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hlt (min_le_left _ _)
            exact mul_nonneg (hψ0_val (ξ - ξ₀)).2.1 (le_trans (by positivity) (hr₀_ball hmem_r0).le)
          · rw [image_eq_zero_of_notMem_tsupport hsupp, Complex.zero_re, zero_mul]
      have hvol_pos : 0 < volume.real (Metric.closedBall ξ₀ (r / 2)) := by
        rw [Measure.real_def, EuclideanSpace.volume_closedBall, Fintype.card_fin]
        have hG2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
          rw [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
        simp only [Nat.cast_ofNat, hG2, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ r / 2), ENNReal.toReal_ofReal Real.pi_pos.le]
        have : Real.pi > 0 := Real.pi_pos
        positivity
      have hint_ind : ∫ ξ : E2, (Metric.closedBall ξ₀ (r / 2)).indicator (fun _ => ‖G ξ₀‖ ^ 2 / 2) ξ =
          volume.real (Metric.closedBall ξ₀ (r / 2)) * (‖G ξ₀‖ ^ 2 / 2) := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
      have hle_int := integral_mono
        ((integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (μ := (volume : Measure E2)) (hs := measure_closedBall_lt_top.ne)))
        (((Complex.continuous_re.comp f.continuous).mul hcont_re).integrable_of_hasCompactSupport
          ((hf_supp.comp_left Complex.zero_re).mul_right))
        hlow
      rw [hint_ind] at hle_int
      dsimp only [Function.comp_apply, Pi.mul_apply] at hle_int
      have hprod_pos : 0 < volume.real (Metric.closedBall ξ₀ (r / 2)) * (‖G ξ₀‖ ^ 2 / 2) :=
        mul_pos hvol_pos (by positivity)
      linarith
    linarith
  -- Step 2: Pick a tiny vector `u : E2` separating all `⟪p_l, u⟫` on `F` with `|⟪p_l, u⟫| < 1/4` and `|F| * ‖u‖ < h`!
  -- Choose a real slope `t` avoiding the finitely many ratios `-(p_{l₁} 0 - p_{l₂} 0) / (p_{l₁} 1 - p_{l₂} 1)`!
  have hu_dir : ∃ v : E2, ∀ l₁ ∈ F, ∀ l₂ ∈ F, l₁ ≠ l₂ → ⟪D.transverse l₁, v⟫_ℝ ≠ ⟪D.transverse l₂, v⟫_ℝ := by
    let bad : Finset ℝ := (F.product F).image fun pq =>
      if (D.transverse pq.1 1 - D.transverse pq.2 1) = 0 then 0
      else -(D.transverse pq.1 0 - D.transverse pq.2 0) / (D.transverse pq.1 1 - D.transverse pq.2 1)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨WithLp.toLp 2 ![1, t], fun l₁ hl₁ l₂ hl₂ hne heq => ?_⟩
    have hdiff : (D.transverse l₁ 0 - D.transverse l₂ 0) + (D.transverse l₁ 1 - D.transverse l₂ 1) * t = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      linarith
    by_cases h1 : D.transverse l₁ 1 - D.transverse l₂ 1 = 0
    · have h0 : D.transverse l₁ 0 - D.transverse l₂ 0 = 0 := by
        rw [h1, zero_mul, add_zero] at hdiff; exact hdiff
      apply hne; apply td.inj
      ext i; fin_cases i
      · change D.transverse l₁ 0 = D.transverse l₂ 0; linarith
      · change D.transverse l₁ 1 = D.transverse l₂ 1; linarith
    · apply ht
      refine Finset.mem_image.mpr ⟨(l₁, l₂), Finset.mem_product.mpr ⟨hl₁, hl₂⟩, ?_⟩
      rw [ite_eq_right h1]
      field_simp [h1]; linarith
  obtain ⟨v, hv_sep⟩ := hu_dir
  let M_p : ℝ := (F.image fun l => ‖D.transverse l‖).max' (hF_ne.image _)
  have hMp_nn : 0 ≤ M_p := by
    obtain ⟨l₀, hl₀⟩ := hF_ne
    exact le_trans (norm_nonneg (D.transverse l₀))
      (Finset.le_max' (F.image fun l => ‖D.transverse l‖) ‖D.transverse l₀‖
        (Finset.mem_image.mpr ⟨l₀, hl₀, rfl⟩))
  set scale : ℝ := (1 / 2) * min (h / ((F.card : ℝ) * ‖v‖ + 1)) (1 / (4 * (M_p * ‖v‖ + 1)))
  have hscale_pos : 0 < scale := by
    dsimp [scale]; apply mul_pos (by norm_num)
    exact lt_min (div_pos hh (by positivity)) (div_pos zero_lt_one (by positivity))
  let u : E2 := scale • v
  have hu_k : ∀ k : Fin F.card, ((k.1 : ℝ) • u) ∈ Metric.ball (0 : E2) h := fun k => by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg hscale_pos.le]
    have hk_lt : (k.1 : ℝ) < (F.card : ℝ) := by exact_mod_cast k.2
    have hsc_le : scale ≤ (1 / 2) * (h / ((F.card : ℝ) * ‖v‖ + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hden_pos : 0 < (F.card : ℝ) * ‖v‖ + 1 := by positivity
    have h1 : (k.1 : ℝ) * ‖v‖ < (F.card : ℝ) * ‖v‖ + 1 := by nlinarith [norm_nonneg v]
    calc (k.1 : ℝ) * (scale * ‖v‖) = scale * ((k.1 : ℝ) * ‖v‖) := by ring
      _ ≤ ((1 / 2) * (h / ((F.card : ℝ) * ‖v‖ + 1))) * ((F.card : ℝ) * ‖v‖ + 1) := by
          apply mul_le_mul hsc_le h1.le (by positivity) (by positivity)
      _ = h / 2 := by field_simp [hden_pos.ne']
      _ < h := by linarith
  have hu_small : ∀ l ∈ F, |⟪D.transverse l, u⟫_ℝ| < 1 / 4 := fun l hl => by
    rw [inner_smul_right, abs_mul, abs_of_pos hscale_pos]
    have hcs : |⟪D.transverse l, v⟫_ℝ| ≤ M_p * ‖v‖ := by
      have h1 := abs_real_inner_le_norm (D.transverse l) v
      have h2 : ‖D.transverse l‖ ≤ M_p :=
        Finset.le_max' (F.image fun l => ‖D.transverse l‖) ‖D.transverse l‖
          (Finset.mem_image.mpr ⟨l, hl, rfl⟩)
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
    have hsc_le : scale ≤ (1 / 2) * (1 / (4 * (M_p * ‖v‖ + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have hden_pos : 0 < M_p * ‖v‖ + 1 := by positivity
    calc scale * |⟪D.transverse l, v⟫_ℝ|
        ≤ ((1 / 2) * (1 / (4 * (M_p * ‖v‖ + 1)))) * (M_p * ‖v‖ + 1) := by
          apply mul_le_mul hsc_le (by linarith) (abs_nonneg _) (by positivity)
      _ = 1 / 8 := by field_simp [hden_pos.ne']; ring
      _ < 1 / 4 := by norm_num
  -- Vandermonde linear system on `eF : Fin F.card ≃ F`: `∑ j, z_j^k * c_j = 0` for all `k : Fin F.card`!
  let eF : Fin F.card ≃ F := ((Fintype.equivFin F).trans (finCongr (Fintype.card_coe F))).symm
  let z : Fin F.card → ℂ := fun j =>
    Complex.exp (((-2 * Real.pi * ⟪D.transverse (eF j).1, u⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hz_inj : Function.Injective z := by
    intro j₁ j₂ hzj
    have heq := Complex.exp_eq_exp_iff_exists_int.mp hzj
    obtain ⟨n, hn⟩ := heq
    have hreal : -2 * Real.pi * ⟪D.transverse (eF j₁).1, u⟫_ℝ =
        -2 * Real.pi * ⟪D.transverse (eF j₂).1, u⟫_ℝ + (n : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, add_zero, zero_add] at him
      linarith
    have hdiff : ⟪D.transverse (eF j₁).1, u⟫_ℝ - ⟪D.transverse (eF j₂).1, u⟫_ℝ = -(n : ℝ) := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have : -2 * Real.pi * (⟪D.transverse (eF j₁).1, u⟫_ℝ - ⟪D.transverse (eF j₂).1, u⟫_ℝ) =
          (n : ℝ) * (2 * Real.pi) := by linarith
      nlinarith
    have habs : |(n : ℝ)| < 1 / 2 := by
      have h1 := hu_small _ (eF j₁).2
      have h2 := hu_small _ (eF j₂).2
      have h3 : |-(n : ℝ)| = |(n : ℝ)| := abs_neg _
      rw [← h3, ← hdiff]
      exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
    have hn0 : n = 0 := by
      have hlt1 : |(n : ℝ)| < 1 := by linarith
      have hlt_int : |n| < 1 := by exact_mod_cast hlt1
      exact Int.abs_lt_one_iff.mp hlt_int
    rw [hn0, Int.cast_zero, neg_zero, sub_eq_zero] at hdiff
    have hv_eq : ⟪D.transverse (eF j₁).1, v⟫_ℝ = ⟪D.transverse (eF j₂).1, v⟫_ℝ := by
      rw [inner_smul_right, inner_smul_right] at hdiff
      exact mul_left_cancel₀ hscale_pos.ne' hdiff
    by_contra hne_j
    have hne_l : (eF j₁).1 ≠ (eF j₂).1 := fun h => hne_j (eF.injective (Subtype.ext h))
    exact hv_sep _ (eF j₁).2 _ (eF j₂).2 hne_l hv_eq
  have hmul_zero : (Matrix.vandermonde z)ᵀ *ᵥ (fun j => c (eF j).1) = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, Pi.zero_apply]
    have hGk := hG_zero ((k.1 : ℝ) • u) (hu_k k)
    rw [← hGk]
    dsimp [G]
    rw [← Finset.sum_coe_sort F, ← Equiv.sum_comp eF]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]; congr 1
    dsimp [z]
    rw [← Complex.exp_natCast_mul]
    congr 1
    rw [inner_smul_right (r := (k.1 : ℝ))]
    push_cast; ring
  have hdet_ne : ((Matrix.vandermonde z)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (hz_inj.ne (ne_of_gt (Finset.mem_Ioi.mp hj)))
  have hc_zero : (fun j : Fin F.card => c (eF j).1) = 0 := by
    have h := congrArg (fun w => ((Matrix.vandermonde z)ᵀ)⁻¹ *ᵥ w) hmul_zero
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  obtain ⟨l₀, hl₀⟩ := hF_ne
  have hc0 : c l₀ = 0 := by
    have := congrFun hc_zero (eF.symm ⟨l₀, hl₀⟩)
    simpa using this
  obtain ⟨W, hW⟩ := td.weight_bounds
  have hw_ne : (layerWeight D l₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [(hW l₀).1])
  have hm_ne : m l₀ ≠ 0 := fun h => by
    have := hm1 l₀ ((Set.Finite.mem_toFinset hfin).mp hl₀); rw [h, norm_zero] at this; norm_num at this
  exact mul_ne_zero hw_ne hm_ne hc0

/-- Elementary cubic lower bound `(1 + t)^m ≥ m*(m-1)*(m-2)/6 * t^3` for `t ≥ 0` and `m ≥ 3`. -/
private lemma one_add_pow_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    ∀ m : ℕ, ((m * (m - 1) * (m - 2) : ℕ) : ℝ) / 6 * t ^ 3 ≤ (1 + t) ^ m := by
  have hquad : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℝ) / 2 * t ^ 2 ≤ (1 + t) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      have hlin : 1 + (k : ℝ) * t ≤ (1 + t) ^ k := one_add_mul_le_pow (by linarith) k
      have hpow : (1 + t) ^ (k + 1) = (1 + t) ^ k + t * (1 + t) ^ k := by ring
      rw [hpow]
      cases k with
      | zero => simp; positivity
      | succ j =>
        have h1 : (((j + 1 + 1) * (j + 1) : ℕ) : ℝ) / 2 * t ^ 2 =
            (((j + 1) * j : ℕ) : ℝ) / 2 * t ^ 2 + ((j + 1 : ℕ) : ℝ) * t ^ 2 := by push_cast; ring
        have h2 : ((j + 1 : ℕ) : ℝ) * t ^ 2 ≤ t * (1 + t) ^ (j + 1) := by
          have := mul_le_mul_of_nonneg_left hlin ht; nlinarith [ht, sq_nonneg t]
        have h3 : (((j + 1 + 1) * (j + 1 + 1 - 1) : ℕ) : ℝ) = (((j + 1 + 1) * (j + 1) : ℕ) : ℝ) := by simp
        rw [h3, h1]
        have ih' : (((j + 1) * j : ℕ) : ℝ) / 2 * t ^ 2 ≤ (1 + t) ^ (j + 1) := by simpa using ih
        linarith
  intro m; induction m with
  | zero => simp
  | succ k ih =>
    have hpow : (1 + t) ^ (k + 1) = (1 + t) ^ k + t * (1 + t) ^ k := by ring
    rw [hpow]
    rcases k with _ | _ | j
    · simp; positivity
    · simp; positivity
    · have h1 : (((j + 3) * (j + 2) * (j + 1) : ℕ) : ℝ) / 6 * t ^ 3 =
          (((j + 2) * (j + 1) * j : ℕ) : ℝ) / 6 * t ^ 3 + (((j + 2) * (j + 1) : ℕ) : ℝ) / 2 * t ^ 3 := by
        push_cast; ring
      have hq : (((j + 2) * (j + 1) : ℕ) : ℝ) / 2 * t ^ 2 ≤ (1 + t) ^ (j + 2) := by
        simpa using hquad (j + 2)
      have h2 : (((j + 2) * (j + 1) : ℕ) : ℝ) / 2 * t ^ 3 ≤ t * (1 + t) ^ (j + 2) := by
        have := mul_le_mul_of_nonneg_left hq ht; nlinarith
      have h3 : ((j + 2 + 1) * (j + 2 + 1 - 1) * (j + 2 + 1 - 2) : ℕ) =
          (j + 3) * (j + 2) * (j + 1) := by
        have ha : j + 2 + 1 = j + 3 := by omega
        have hb : j + 2 + 1 - 1 = j + 2 := by omega
        have hc : j + 2 + 1 - 2 = j + 1 := by omega
        rw [ha, hb, hc]
      rw [h3, h1]
      have ih' : (((j + 2) * (j + 1) * j : ℕ) : ℝ) / 6 * t ^ 3 ≤ (1 + t) ^ (j + 2) := by
        have ha : j + 1 + 1 = j + 2 := by omega
        have hb : j + 1 + 1 - 1 = j + 1 := by omega
        have hc : j + 1 + 1 - 2 = j := by omega
        have h4 : (j + 1 + 1) * (j + 1 + 1 - 1) * (j + 1 + 1 - 2) = (j + 2) * (j + 1) * j := by
          rw [ha, hb, hc]
        rw [h4] at ih; exact ih
      linarith

/-- Følner disk selection for any infinite subset `S ⊆ D.Layer`: produces radii `R n → ∞`
with positive selected weight `Z n > 0` and vanishing relative boundary weight `(Z(R_n + w) - Z(R_n - w)) / Z_n → 0`. -/
theorem exists_folner_radii {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) {S : Set D.Layer} (hS_inf : S.Infinite) :
    ∃ R : ℕ → ℝ,
      Tendsto R atTop atTop ∧
      (∀ n, 0 < ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l) ∧
      (∀ w : ℝ, 0 < w →
        Tendsto (fun n =>
          (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
            (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) /
          (∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l))
          atTop (𝓝 0)) := by
  obtain ⟨W_max, hW⟩ := td.weight_bounds
  obtain ⟨M_cnt, hM⟩ := td.local_count
  let Wt : ℝ → ℝ := fun r => ∑ l ∈ (td.local_finite r).toFinset.filter (· ∈ S), layerWeight D l
  have hWt_nn : ∀ r, 0 ≤ Wt r := fun r =>
    Finset.sum_nonneg fun l _ => by linarith [(hW l).1]
  have hWt_mono : Monotone Wt := fun r₁ r₂ hle => by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun l _ _ => by linarith [(hW l).1])
    rcases Finset.mem_filter.mp hl with ⟨h1, h2⟩
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (lt_of_lt_of_le ((Set.Finite.mem_toFinset _).mp h1) hle), h2⟩
  -- Quadratic upper bound `Wt r ≤ C_quad * (r + 1)^2` for `r ≥ 0`!
  have hW_pos : 0 ≤ W_max := by
    obtain ⟨l₀, _⟩ := hS_inf.nonempty; linarith [(hW l₀).1, (hW l₀).2]
  have hquad : ∀ r : ℝ, 0 ≤ r → Wt r ≤ (16 * (M_cnt : ℝ) * W_max + 1) * (r + 2) ^ 2 := by
    intro r hr
    let N : ℕ := Nat.ceil r + 1
    let box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hcov : (td.local_finite r).toFinset.filter (· ∈ S) ⊆
        box.biUnion fun z => (td.local_finite (1 + ‖-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2])‖)).toFinset.filter
          (fun l => ‖D.transverse l + (-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2]))‖ < 1) := by
      intro l hl
      have hnorm : ‖D.transverse l‖ < r := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hl).1
      let z : Fin 2 → ℤ := fun j => ⌊D.transverse l j⌋
      refine Finset.mem_biUnion.mpr ⟨z, Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, ?_⟩
      · have hj : |D.transverse l j| ≤ r := by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ j).trans hnorm.le
        have hN : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
        constructor
        · have : -((N : ℤ) : ℝ) ≤ (z j : ℝ) := by
            dsimp [N]; push_cast; linarith [(abs_le.mp hj).1, Int.lt_floor_add_one (D.transverse l j), hN]
          exact_mod_cast this
        · have : (z j : ℝ) ≤ ((N : ℤ) : ℝ) := by
            dsimp [N]; push_cast; linarith [(abs_le.mp hj).2, Int.floor_le (D.transverse l j), hN]
          exact_mod_cast this
      · have hball : ‖D.transverse l + (-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2]))‖ < 1 := by
          have hsq : ‖D.transverse l + (-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2]))‖ ^ 2 < 1 := by
            simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, PiLp.neg_apply,
              intVec2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have h0 : 0 ≤ D.transverse l 0 - (z 0 : ℝ) ∧ D.transverse l 0 - (z 0 : ℝ) < 1 :=
              ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (D.transverse l 0)]⟩
            have h1 : 0 ≤ D.transverse l 1 - (z 1 : ℝ) ∧ D.transverse l 1 - (z 1 : ℝ) < 1 :=
              ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (D.transverse l 1)]⟩
            nlinarith [h0.1, h0.2, h1.1, h1.2]
          nlinarith [norm_nonneg (D.transverse l + (-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2])))]
        refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, hball⟩
        change ‖D.transverse l‖ < 1 + ‖-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2])‖
        have htri := norm_sub_le (D.transverse l + (-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2])))
          (-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2]))
        rw [add_sub_cancel_right] at htri; linarith
    have hcard_le : ((td.local_finite r).toFinset.filter (· ∈ S)).card ≤ box.card * M_cnt := by
      refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
      calc ∑ z ∈ box, ((td.local_finite (1 + ‖-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2])‖)).toFinset.filter
              (fun l => ‖D.transverse l + (-(intVec2 (z 0) (z 1) + WithLp.toLp 2 ![1 / 2, 1 / 2]))‖ < 1)).card
          ≤ ∑ _z ∈ box, M_cnt := Finset.sum_le_sum fun z _ => hM _
        _ = box.card * M_cnt := by rw [Finset.sum_const, smul_eq_mul]
    have hbox_card : (box.card : ℝ) ≤ 16 * (r + 2) ^ 2 := by
      have hcard_eq : box.card = (2 * N + 1) ^ 2 := by
        dsimp [box]
        rw [Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc]
        have : (N : ℤ) + 1 - -(N : ℤ) = (2 * N + 1 : ℕ) := by push_cast; ring
        rw [this, Int.toNat_natCast, sq]
      rw [hcard_eq]; push_cast
      have hN_le : (N : ℝ) ≤ r + 2 := by
        dsimp [N]; push_cast; linarith [Nat.ceil_lt_add_one hr]
      nlinarith [hr, hN_le]
    calc Wt r
        ≤ ∑ _l ∈ (td.local_finite r).toFinset.filter (· ∈ S), W_max :=
          Finset.sum_le_sum fun l _ => (hW l).2
      _ = (((td.local_finite r).toFinset.filter (· ∈ S)).card : ℝ) * W_max := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((box.card * M_cnt : ℕ) : ℝ) * W_max :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hW_pos
      _ = (box.card : ℝ) * (M_cnt : ℝ) * W_max := by push_cast; ring
      _ ≤ (16 * (r + 2) ^ 2) * (M_cnt : ℝ) * W_max := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbox_card (Nat.cast_nonneg _)) hW_pos
      _ ≤ (16 * (M_cnt : ℝ) * W_max + 1) * (r + 2) ^ 2 := by nlinarith [sq_nonneg (r + 2)]
  -- Pick `r₀ > 0` with `0 < Wt r₀` (from `S.Nonempty`)!
  obtain ⟨l₀, hl₀⟩ := hS_inf.nonempty
  set r₀ : ℝ := ‖D.transverse l₀‖ + 1
  have hWt_r0 : 1 ≤ Wt r₀ := by
    have hmem : l₀ ∈ (td.local_finite r₀).toFinset.filter (· ∈ S) :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (by dsimp [r₀]; linarith), hl₀⟩
    have hle := Finset.single_le_sum (f := layerWeight D) (fun l _ => by linarith [(hW l).1]) hmem
    linarith [(hW l₀).1]
  -- For each `n : ℕ`, put `w_n := (n : ℝ) + 1`, find `R_n ≥ w_n` with `0 < Wt R_n` and `Wt (R_n + w_n) ≤ (1 + 1 / w_n) * Wt (R_n - w_n)`!
  have hex_R : ∀ n : ℕ, ∃ R : ℝ, ((n : ℝ) + 1) ≤ R ∧ 0 < Wt R ∧
      Wt (R + ((n : ℝ) + 1)) ≤ (1 + 1 / ((n : ℝ) + 1)) * Wt (R - ((n : ℝ) + 1)) := by
    intro n
    set w : ℝ := (n : ℝ) + 1
    have hw_pos : 0 < w := by positivity
    set k₀ : ℕ := Nat.ceil (r₀ / (2 * w)) + 1
    have hk0_ge : r₀ ≤ (k₀ : ℝ) * (2 * w) - w := by
      have h1 : r₀ / (2 * w) ≤ (Nat.ceil (r₀ / (2 * w)) : ℝ) := Nat.le_ceil _
      have h2 : r₀ ≤ (Nat.ceil (r₀ / (2 * w)) : ℝ) * (2 * w) := (div_le_iff₀ (by positivity)).mp h1
      dsimp [k₀]; push_cast; linarith
    have hWt_base : 1 ≤ Wt ((k₀ : ℝ) * (2 * w) - w) := le_trans hWt_r0 (hWt_mono hk0_ge)
    by_contra hnone; push Not at hnone
    have hstep : ∀ m : ℕ, (1 + 1 / w) ^ m ≤ Wt (((k₀ + m : ℕ) : ℝ) * (2 * w) - w) := by
      intro m; induction m with
      | zero => simpa using hWt_base
      | succ j ih =>
        set Rj : ℝ := ((k₀ + j : ℕ) : ℝ) * (2 * w)
        have hRj_ge : w ≤ Rj := by
          have : (1 : ℝ) ≤ (k₀ + j : ℕ) := by dsimp [k₀]; exact_mod_cast (by omega : 1 ≤ k₀ + j)
          dsimp [Rj]; nlinarith
        have hWt_Rj_pos : 0 < Wt Rj := lt_of_lt_of_le (by positivity)
          (le_trans ih (hWt_mono (by dsimp [Rj]; linarith)))
        have hgt := hnone Rj hRj_ge hWt_Rj_pos
        have hnext_eq : Rj + w = (((k₀ + (j + 1) : ℕ) : ℝ) * (2 * w) - w) := by
          dsimp [Rj]; push_cast; ring
        have hprev_eq : Rj - w = (((k₀ + j : ℕ) : ℝ) * (2 * w) - w) := rfl
        rw [hnext_eq, hprev_eq] at hgt
        rw [pow_succ']
        have hmul := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 1 + 1 / w)
        linarith
    -- Compare `(1 + 1/w)^m ≥ m(m-1)(m-2)/6 * (1/w)^3` with `C_quad * (A*m + B)^2`!
    set Cq : ℝ := 16 * (M_cnt : ℝ) * W_max + 1
    have hCq_pos : 0 < Cq := by positivity
    set A : ℝ := 2 * w
    set B : ℝ := (k₀ : ℝ) * (2 * w) + 2
    have hB_pos : 0 < B := by positivity
    -- Pick `m ≥ 3` large enough that `m^3 / (12 * w^3) > Cq * (A + B)^2 * m^2`!
    let M0 : ℕ := Nat.ceil (12 * w ^ 3 * Cq * (A + B) ^ 2) + 10
    have hM0_ge10 : 10 ≤ M0 := by dsimp [M0]; omega
    have hlow := one_add_pow_ge_cubic (by positivity : (0 : ℝ) ≤ 1 / w) M0
    have hhi := hquad (((k₀ + M0 : ℕ) : ℝ) * (2 * w) - w) (by
      have : (1 : ℝ) ≤ (k₀ + M0 : ℕ) := by dsimp [k₀]; exact_mod_cast (by omega : 1 ≤ k₀ + M0)
      nlinarith)
    have hchain := le_trans hlow (le_trans (hstep M0) hhi)
    have hr_le : (((k₀ + M0 : ℕ) : ℝ) * (2 * w) - w) + 2 ≤ (A + B) * (M0 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ M0)
      dsimp [A, B]; push_cast; nlinarith
    have hhi2 : Cq * ((((k₀ + M0 : ℕ) : ℝ) * (2 * w) - w) + 2) ^ 2 ≤ Cq * ((A + B) ^ 2 * (M0 : ℝ) ^ 2) := by
      have hnn : 0 ≤ (((k₀ + M0 : ℕ) : ℝ) * (2 * w) - w) + 2 := by
        have : (1 : ℝ) ≤ (k₀ + M0 : ℕ) := by dsimp [k₀]; exact_mod_cast (by omega : 1 ≤ k₀ + M0)
        nlinarith
      have hsq : ((((k₀ + M0 : ℕ) : ℝ) * (2 * w) - w) + 2) ^ 2 ≤ ((A + B) * (M0 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hnn hr_le 2
      nlinarith [hCq_pos, hsq]
    have hprod_ge : ((M0 : ℝ) ^ 3 / 2) ≤ ((M0 * (M0 - 1) * (M0 - 2) : ℕ) : ℝ) := by
      have h10 : (10 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast hM0_ge10
      have hsub1 : ((M0 - 1 : ℕ) : ℝ) = (M0 : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ M0)
      have hsub2 : ((M0 - 2 : ℕ) : ℝ) = (M0 : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 2 ≤ M0)
      push_cast; rw [hsub1, hsub2]; nlinarith
    have hM0_big : 12 * w ^ 3 * Cq * (A + B) ^ 2 < (M0 : ℝ) := by
      have hceil : 12 * w ^ 3 * Cq * (A + B) ^ 2 ≤ (Nat.ceil (12 * w ^ 3 * Cq * (A + B) ^ 2) : ℝ) :=
        Nat.le_ceil _
      dsimp [M0]; push_cast; linarith
    have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast (by omega : 0 < M0)
    have hM0_sq_pos : (0 : ℝ) < (M0 : ℝ) ^ 2 := sq_pos_of_pos hM0_pos
    have h1w3 : (1 / w) ^ 3 = (w ^ 3)⁻¹ := by rw [one_div, inv_pow]
    have hw3_pos : 0 < w ^ 3 := pow_pos hw_pos 3
    have hlow_gt : Cq * ((A + B) ^ 2 * (M0 : ℝ) ^ 2) <
        ((M0 * (M0 - 1) * (M0 - 2) : ℕ) : ℝ) / 6 * (1 / w) ^ 3 := by
      have h1 : (M0 : ℝ) ^ 3 / 12 * (1 / w) ^ 3 ≤ ((M0 * (M0 - 1) * (M0 - 2) : ℕ) : ℝ) / 6 * (1 / w) ^ 3 := by
        have hnn : 0 ≤ (1 / w) ^ 3 := by positivity
        nlinarith [hprod_ge, hnn]
      have h2 : Cq * ((A + B) ^ 2 * (M0 : ℝ) ^ 2) < (M0 : ℝ) ^ 3 / 12 * (1 / w) ^ 3 := by
        rw [h1w3, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, lt_div_iff₀ (by positivity)]
        have := mul_lt_mul_of_pos_right hM0_big hM0_sq_pos
        linarith
      linarith
    linarith
  choose R hR_ge hR_pos hR_fol using hex_R
  refine ⟨R, ?_, hR_pos, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max 0 b), fun n hn => ?_⟩
    have h1 : max 0 b ≤ (Nat.ceil (max 0 b) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max 0 b) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hR_ge n, le_max_right (0 : ℝ) b]
  · intro w hw
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    refine Filter.eventually_atTop.mpr ⟨max (Nat.ceil w) (Nat.ceil (1 / ε) + 1), fun n hn => ?_⟩
    have hn1 : w ≤ (n : ℝ) := le_trans (Nat.le_ceil w) (by exact_mod_cast le_trans (le_max_left _ _) hn)
    have hn2 : 1 / ε < (n : ℝ) + 1 := by
      have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε) + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
      have h3 : ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      push_cast at h3; linarith
    have hnum_eq :
        (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖),
          layerWeight D l) = Wt (R n + w) - Wt (R n - w) := by
      have hdisj : Disjoint
          ((td.local_finite (R n - w)).toFinset.filter (· ∈ S))
          ((td.local_finite (R n + w)).toFinset.filter (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖)) := by
        rw [Finset.disjoint_left]; intro l h1 h2
        have hlt : ‖D.transverse l‖ < R n - w := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp h1).1
        have hge : R n - w ≤ ‖D.transverse l‖ := (Finset.mem_filter.mp h2).2.2
        linarith
      have hunion :
          ((td.local_finite (R n - w)).toFinset.filter (· ∈ S)) ∪
          ((td.local_finite (R n + w)).toFinset.filter (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖)) =
          (td.local_finite (R n + w)).toFinset.filter (· ∈ S) := by
        ext l; simp only [Finset.mem_union, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
          · exact ⟨by linarith, h2⟩
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hlt : ‖D.transverse l‖ < R n - w
          · exact Or.inl ⟨hlt, h2⟩
          · exact Or.inr ⟨h1, h2, le_of_not_gt hlt⟩
      have hsum_add := Finset.sum_union hdisj (f := layerWeight D)
      rw [hunion] at hsum_add
      dsimp only [Wt]; linarith
    have hdiff_le : Wt (R n + w) - Wt (R n - w) ≤ (1 / ((n : ℝ) + 1)) * Wt (R n) := by
      have h1 : Wt (R n + w) ≤ Wt (R n + ((n : ℝ) + 1)) := hWt_mono (by linarith)
      have h2 : Wt (R n - ((n : ℝ) + 1)) ≤ Wt (R n - w) := hWt_mono (by linarith)
      have h3 : Wt (R n - ((n : ℝ) + 1)) ≤ Wt (R n) := hWt_mono (by linarith)
      have h4 := hR_fol n
      have hinv_nn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    have hnn_num : 0 ≤ Wt (R n + w) - Wt (R n - w) :=
      sub_nonneg.mpr (hWt_mono (by linarith))
    rw [Real.dist_eq, sub_zero, hnum_eq, abs_of_nonneg (div_nonneg hnn_num (hR_pos n).le)]
    have hdiv_le : (Wt (R n + w) - Wt (R n - w)) / Wt (R n) ≤ 1 / ((n : ℝ) + 1) := by
      rw [div_le_iff₀ (hR_pos n)]; exact hdiff_le
    have hlt_eps : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hn2; linarith
    linarith

/-! ## 4. Subsequential Radon vague limits via Riesz-Markov-Kakutani & open-set bounds -/

/-- Extract a single subsequence along which `m` sequences of continuous nonnegative densities
on `E2` (with uniform local `L¹` bounds) converge vaguely to Radon measures `η : Fin m → Measure E2`. -/
theorem exists_radon_vague_limit_fin {m : ℕ} (ρ : Fin m → ℕ → E2 → ℝ)
    (hcont : ∀ j n, Continuous (ρ j n))
    (hnn : ∀ j n ξ, 0 ≤ ρ j n ξ)
    (hbdd : ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j n, ∫ ξ in Metric.closedBall (0 : E2) (R : ℝ), ρ j n ξ ≤ C) :
    ∃ (φ : ℕ → ℕ) (η : Fin m → Measure E2), StrictMono φ ∧
      (∀ j, IsFiniteMeasureOnCompacts (η j)) ∧
      ∀ j (f : E2 → ℝ), Continuous f → HasCompactSupport f →
        Tendsto (fun k => ∫ ξ : E2, f ξ * ρ j (φ k) ξ) atTop (𝓝 (∫ ξ : E2, f ξ ∂(η j))) := by
  choose C_R hC_R_nn hC_R using hbdd
  -- For each `R : ℕ`, `K_R := closedBall 0 (R + 1)` is compact & metric, so `C(K_R, ℝ)` is separable!
  let K : ℕ → Set E2 := fun R => Metric.closedBall (0 : E2) ((R + 1 : ℕ) : ℝ)
  have hK_comp : ∀ R, IsCompact (K R) := fun R => isCompact_closedBall _ _
  have hsep : ∀ R, ∃ d : ℕ → C(K R, ℝ), DenseRange d := fun R => by
    haveI : CompactSpace (K R) := isCompact_iff_compactSpace.mp (hK_comp R)
    haveI : TopologicalSpace.SeparableSpace C(K R, ℝ) := inferInstance
    exact TopologicalSpace.exists_dense_seq C(K R, ℝ)
  choose dR hdR using hsep
  let χ : ℕ → E2 → ℝ := fun R ξ => max 0 (min 1 (((R + 1 : ℕ) : ℝ) - ‖ξ‖))
  have hχ_cont : ∀ R, Continuous (χ R) := fun R =>
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ_bd : ∀ R ξ, 0 ≤ χ R ξ ∧ χ R ξ ≤ 1 := fun R ξ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_zero : ∀ R ξ, ((R + 1 : ℕ) : ℝ) ≤ ‖ξ‖ → χ R ξ = 0 := fun R ξ hξ =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχ_one : ∀ (R : ℕ) (ξ : E2), ‖ξ‖ ≤ (R : ℝ) → χ R ξ = 1 := fun R ξ hξ => by
    dsimp [χ]; push_cast; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  -- Continuous radial projection `projK R : E2 → K R` equal to `id` on `K R`!
  let projK : ∀ R : ℕ, E2 → K R := fun R ξ =>
    ⟨(min 1 (((R + 1 : ℕ) : ℝ) / max 1 ‖ξ‖)) • ξ, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
      by_cases h1 : ‖ξ‖ ≤ ((R + 1 : ℕ) : ℝ)
      · exact le_trans (mul_le_of_le_one_left (norm_nonneg ξ) (min_le_left _ _)) h1
      · push Not at h1
        have hmax : max (1 : ℝ) ‖ξ‖ = ‖ξ‖ := max_eq_right (by
          have : (1 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos R
          linarith)
        have hpos : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) h1.le
        have hle : min 1 (((R + 1 : ℕ) : ℝ) / max 1 ‖ξ‖) ≤ ((R + 1 : ℕ) : ℝ) / ‖ξ‖ := by
          rw [hmax]; exact min_le_right _ _
        calc min 1 (((R + 1 : ℕ) : ℝ) / max 1 ‖ξ‖) * ‖ξ‖
            ≤ (((R + 1 : ℕ) : ℝ) / ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg ξ)
          _ = ((R + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hpos.ne'⟩
  have hprojK_cont : ∀ R, Continuous (projK R) := fun R => by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.min (continuous_const.div (continuous_const.max continuous_norm)
      fun ξ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖ξ‖)).ne')).smul continuous_id
  have hprojK_id : ∀ R (ξ : E2) (h : ξ ∈ K R), (projK R ξ : E2) = ξ := fun R ξ h => by
    have hnorm : ‖ξ‖ ≤ ((R + 1 : ℕ) : ℝ) := by simpa [K, Metric.mem_closedBall, dist_zero_right] using h
    have hdiv : 1 ≤ ((R + 1 : ℕ) : ℝ) / max 1 ‖ξ‖ := by
      rw [one_le_div (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖ξ‖))]
      exact max_le (by exact_mod_cast Nat.succ_pos R) hnorm
    change (min 1 (((R + 1 : ℕ) : ℝ) / max 1 ‖ξ‖)) • ξ = ξ
    rw [min_eq_left hdiv, one_smul]
  -- Countable test family `g (R, idx) ξ = χ R ξ * dR R idx (projK R ξ)` supported in `K R`!
  let g : ℕ × ℕ → E2 → ℝ := fun p ξ => χ p.1 ξ * dR p.1 p.2 (projK p.1 ξ)
  have hg_cont : ∀ p, Continuous (g p) := fun p =>
    (hχ_cont p.1).mul ((dR p.1 p.2).continuous.comp (hprojK_cont p.1))
  have hg_supp : ∀ p, HasCompactSupport (g p) := fun p =>
    HasCompactSupport.intro (hK_comp p.1) fun ξ hξ => by
      have hgt : ((p.1 + 1 : ℕ) : ℝ) < ‖ξ‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hξ
      dsimp [g]; rw [hχ_zero p.1 ξ hgt.le, zero_mul]
  -- Helper: bound `|∫ f * ρ j n| ≤ M * C_R` for continuous `f` vanishing outside `closedBall 0 R` with `|f| ≤ M`!
  have hint_bound : ∀ (j : Fin m) (n : ℕ) (R : ℕ) (f : E2 → ℝ) (M : ℝ),
      Continuous f → 0 ≤ M → (∀ ξ, ‖ξ‖ ≤ (R : ℝ) → |f ξ| ≤ M) →
      (∀ ξ, (R : ℝ) < ‖ξ‖ → f ξ = 0) →
      |∫ ξ : E2, f ξ * ρ j n ξ| ≤ M * C_R R := by
    intro j n R f M hf_cont hM0 hf_bd hf_out
    have hfsupp : HasCompactSupport f :=
      HasCompactSupport.intro (isCompact_closedBall (0 : E2) (R : ℝ)) fun ξ hξ =>
        hf_out ξ (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)
    have hint1 : Integrable (fun ξ : E2 => f ξ * ρ j n ξ) volume :=
      (hf_cont.mul (hcont j n)).integrable_of_hasCompactSupport hfsupp.mul_right
    have hint_dom : Integrable (fun ξ : E2 => (Metric.closedBall (0 : E2) (R : ℝ)).indicator (fun x => M * ρ j n x) ξ) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (((hcont j n).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).const_mul M)
    have hpt : ∀ ξ : E2, |f ξ * ρ j n ξ| ≤
        (Metric.closedBall (0 : E2) (R : ℝ)).indicator (fun x => M * ρ j n x) ξ := fun ξ => by
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E2) (R : ℝ)
      · rw [Set.indicator_of_mem hξ, abs_mul, abs_of_nonneg (hnn j n ξ)]
        exact mul_le_mul_of_nonneg_right (hf_bd ξ (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)) (hnn j n ξ)
      · rw [Set.indicator_of_notMem hξ]
        have hgt : (R : ℝ) < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
        rw [hf_out ξ hgt, zero_mul, abs_zero]
    calc |∫ ξ : E2, f ξ * ρ j n ξ|
        = ‖∫ ξ : E2, f ξ * ρ j n ξ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ξ : E2, ‖f ξ * ρ j n ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : E2, (Metric.closedBall (0 : E2) (R : ℝ)).indicator (fun x => M * ρ j n x) ξ :=
          integral_mono hint1.norm hint_dom fun ξ => by rw [Real.norm_eq_abs]; exact hpt ξ
      _ = M * ∫ ξ in Metric.closedBall (0 : E2) (R : ℝ), ρ j n ξ := by
          rw [integral_indicator measurableSet_closedBall, integral_const_mul]
      _ ≤ M * C_R R := mul_le_mul_of_nonneg_left (hC_R R j n) hM0
  -- Diagonalize over `Idx := Fin m × ℕ × ℕ` using `LayerCompact.cantor_diagonal`!
  let Idx := Fin m × ℕ × ℕ
  obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat Idx
  let dec : ℕ → Option Idx := fun n => if h : ∃ q : Idx, enc q = n then some h.choose else none
  let P : ℕ → (ℕ → ℕ) → Prop := fun q ψ =>
    match dec q with
    | none => True
    | some idx => ∃ L : ℝ, Tendsto (fun k => ∫ ξ : E2, g idx.2 ξ * ρ idx.1 (ψ k) ξ) atTop (𝓝 L)
  have hP_mono : ∀ q ψ τ, StrictMono τ → P q ψ → P q (ψ ∘ τ) := by
    intro q ψ τ hτ hP; dsimp [P] at hP ⊢
    cases h : dec q with
    | none => trivial
    | some idx =>
      rw [h] at hP; obtain ⟨L, hL⟩ := hP
      exact ⟨L, hL.comp hτ.tendsto_atTop⟩
  have hP_step : ∀ q ψ, StrictMono ψ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P q (ψ ∘ σ) := by
    intro q ψ _; dsimp [P]
    cases h : dec q with
    | none => exact ⟨id, strictMono_id, trivial⟩
    | some idx =>
      obtain ⟨M, hM⟩ := (hK_comp idx.2.1).exists_bound_of_continuousOn (hg_cont idx.2).continuousOn
      set M' : ℝ := max 0 M
      have hbd_seq : ∀ k, (∫ ξ : E2, g idx.2 ξ * ρ idx.1 (ψ k) ξ) ∈
          Metric.closedBall (0 : ℝ) (M' * C_R (idx.2.1 + 1)) := fun k => by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        refine hint_bound idx.1 (ψ k) (idx.2.1 + 1) (g idx.2) M' (hg_cont idx.2) (le_max_left 0 M)
          (fun ξ hξ => ?_) (fun ξ hξ => ?_)
        · exact le_trans (by simpa [Real.norm_eq_abs] using hM ξ (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hξ))
            (le_max_right 0 M)
        · dsimp [g]; rw [hχ_zero idx.2.1 ξ hξ.le, zero_mul]
      obtain ⟨L, _, σ, hσ_mono, hσ_tend⟩ := (isCompact_closedBall (0 : ℝ) (M' * C_R (idx.2.1 + 1))).tendsto_subseq hbd_seq
      exact ⟨σ, hσ_mono, ⟨L, hσ_tend⟩⟩
  obtain ⟨φ, hφ_mono, hφ_P⟩ := LayerCompact.cantor_diagonal hP_mono hP_step
  have hconv_g : ∀ (j : Fin m) (p : ℕ × ℕ),
      ∃ L : ℝ, Tendsto (fun k => ∫ ξ : E2, g p ξ * ρ j (φ k) ξ) atTop (𝓝 L) := by
    intro j p
    have hP := hφ_P (enc (j, p))
    dsimp only [P] at hP
    have hdec : dec (enc (j, p)) = some (j, p) := by
      dsimp [dec]; rw [dite_eq_left ⟨(j, p), rfl⟩]
      congr 1; exact henc_inj (Exists.choose_spec (⟨(j, p), rfl⟩ : ∃ q, enc q = enc (j, p)))
    rw [hdec] at hP
    obtain ⟨L, hL⟩ := hP
    exact ⟨L, (tendsto_add_atTop_iff_nat (enc (j, p) + 1)).mp hL⟩
  -- Every `f : C_c(E2, ℝ)` has Cauchy sequence `k ↦ ∫ f * ρ j (φ k)` -> converges to a limit `Λ j f`!
  have hconv_all : ∀ (j : Fin m) (f : E2 → ℝ), Continuous f → HasCompactSupport f →
      ∃ L : ℝ, Tendsto (fun k => ∫ ξ : E2, f ξ * ρ j (φ k) ξ) atTop (𝓝 L) := by
    intro j f hf_cont hf_supp
    obtain ⟨r₀, hr₀⟩ := hf_supp.isCompact.isBounded.subset_ball (0 : E2)
    let R : ℕ := Nat.ceil (max 0 r₀)
    have hf_out : ∀ ξ : E2, (R : ℝ) < ‖ξ‖ → f ξ = 0 := fun ξ hξ =>
      image_eq_zero_of_notMem_tsupport fun hm => by
        have hlt : ‖ξ‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hr₀ hm
        have hR : r₀ ≤ (R : ℝ) := le_trans (le_max_right 0 r₀) (Nat.le_ceil _)
        linarith
    -- Show Cauchy sequence in `ℝ`!
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C1 : ℝ := C_R (R + 1) + 1
    have hC1_pos : 0 < C1 := by linarith [hC_R_nn (R + 1)]
    let fK : C(K R, ℝ) := ⟨fun x => f x.1, hf_cont.comp continuous_subtypeVal⟩
    obtain ⟨_, ⟨idx, rfl⟩, hidx⟩ := Metric.mem_closure_iff.mp (hdR R fK) (ε / (3 * C1)) (by positivity)
    have hsup_diff : ∀ ξ : E2, |f ξ - g (R, idx) ξ| ≤ ε / (3 * C1) := by
      intro ξ
      by_cases hξ : ξ ∈ K R
      · have hdist : dist (fK ⟨ξ, hξ⟩) (dR R idx ⟨ξ, hξ⟩) < ε / (3 * C1) :=
          lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := fK) (g := dR R idx) ⟨ξ, hξ⟩) hidx
        have hχf : f ξ = χ R ξ * f ξ := by
          by_cases hle : ‖ξ‖ ≤ (R : ℝ)
          · rw [hχ_one R ξ hle, one_mul]
          · push Not at hle; rw [hf_out ξ hle, mul_zero]
        have hg_eq : g (R, idx) ξ = χ R ξ * dR R idx ⟨ξ, hξ⟩ := by
          dsimp [g]; congr 2; exact Subtype.ext (hprojK_id R ξ hξ)
        rw [hχf, hg_eq, ← mul_sub, abs_mul, abs_of_nonneg (hχ_bd R ξ).1]
        have h1 : |f ξ - dR R idx ⟨ξ, hξ⟩| < ε / (3 * C1) := by simpa [fK, Real.dist_eq] using hdist
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hχ_bd R ξ).2) h1.le
      · have hgt : ((R + 1 : ℕ) : ℝ) < ‖ξ‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hξ
        have hf0 : f ξ = 0 := hf_out ξ (by push_cast at hgt; linarith)
        have hg0 : g (R, idx) ξ = 0 := by dsimp [g]; rw [hχ_zero R ξ hgt.le, zero_mul]
        rw [hf0, hg0, sub_zero, abs_zero]; positivity
    have hdiff_int : ∀ k : ℕ, |∫ ξ : E2, (f ξ - g (R, idx) ξ) * ρ j (φ k) ξ| ≤ ε / 3 := fun k => by
      have hbd := hint_bound j (φ k) (R + 1) (fun ξ => f ξ - g (R, idx) ξ) (ε / (3 * C1))
        (hf_cont.sub (hg_cont (R, idx))) (by positivity) (fun ξ _ => hsup_diff ξ) (fun ξ hξ => by
          have hf0 : f ξ = 0 := hf_out ξ (by push_cast at hξ; linarith)
          have hg0 : g (R, idx) ξ = 0 := by dsimp [g]; rw [hχ_zero R ξ hξ.le, zero_mul]
          rw [hf0, hg0, sub_zero])
      refine le_trans hbd ?_
      have h1 : C_R (R + 1) ≤ C1 := by dsimp [C1]; linarith
      calc ε / (3 * C1) * C_R (R + 1) ≤ ε / (3 * C1) * C1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε / 3 := by field_simp [hC1_pos.ne']
    obtain ⟨Lg, hLg⟩ := hconv_g j (R, idx)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hLg.cauchySeq (ε / 3) (by linarith)
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    have hsub_eq : ∀ k, (∫ ξ : E2, f ξ * ρ j (φ k) ξ) - (∫ ξ : E2, g (R, idx) ξ * ρ j (φ k) ξ) =
        ∫ ξ : E2, (f ξ - g (R, idx) ξ) * ρ j (φ k) ξ := fun k => by
      have hint1 : Integrable (fun ξ : E2 => f ξ * ρ j (φ k) ξ) volume :=
        (hf_cont.mul (hcont j (φ k))).integrable_of_hasCompactSupport hf_supp.mul_right
      have hint2 : Integrable (fun ξ : E2 => g (R, idx) ξ * ρ j (φ k) ξ) volume :=
        ((hg_cont (R, idx)).mul (hcont j (φ k))).integrable_of_hasCompactSupport (hg_supp (R, idx)).mul_right
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    have h1 := hdiff_int k₁; rw [← hsub_eq k₁] at h1
    have h2 := hdiff_int k₂; rw [← hsub_eq k₂] at h2
    have h3 : |(∫ ξ : E2, g (R, idx) ξ * ρ j (φ k₁) ξ) - (∫ ξ : E2, g (R, idx) ξ * ρ j (φ k₂) ξ)| < ε / 3 := by
      simpa [Real.dist_eq] using hN k₁ hk₁ k₂ hk₂
    rw [Real.dist_eq]
    have htri := abs_sub_le (∫ ξ : E2, f ξ * ρ j (φ k₁) ξ) (∫ ξ : E2, g (R, idx) ξ * ρ j (φ k₁) ξ)
      (∫ ξ : E2, f ξ * ρ j (φ k₂) ξ)
    have htri2 := abs_sub_le (∫ ξ : E2, g (R, idx) ξ * ρ j (φ k₁) ξ) (∫ ξ : E2, g (R, idx) ξ * ρ j (φ k₂) ξ)
      (∫ ξ : E2, f ξ * ρ j (φ k₂) ξ)
    rw [abs_sub_comm (∫ ξ : E2, g (R, idx) ξ * ρ j (φ k₂) ξ)] at htri2
    linarith
  -- Package each limit functional as `Λ j : C_c(E2, ℝ) →ₚ[ℝ] ℝ` and apply `RealRMK.rieszMeasure`!
  let Λ : Fin m → (CompactlySupportedContinuousMap E2 ℝ →ₚ[ℝ] ℝ) := fun j =>
    { toFun := fun f => (hconv_all j f f.continuous f.hasCompactSupport).choose
      map_add' := fun f₁ f₂ => by
        have h1 := (hconv_all j f₁ f₁.continuous f₁.hasCompactSupport).choose_spec
        have h2 := (hconv_all j f₂ f₂.continuous f₂.hasCompactSupport).choose_spec
        have h12 := (hconv_all j (f₁ + f₂) (f₁ + f₂).continuous (f₁ + f₂).hasCompactSupport).choose_spec
        have hsum : Tendsto (fun k => ∫ ξ : E2, (f₁ + f₂) ξ * ρ j (φ k) ξ) atTop
            (𝓝 ((hconv_all j f₁ f₁.continuous f₁.hasCompactSupport).choose +
                (hconv_all j f₂ f₂.continuous f₂.hasCompactSupport).choose)) := by
          refine (h1.add h2).congr fun k => ?_
          have hint1 : Integrable (fun ξ : E2 => f₁ ξ * ρ j (φ k) ξ) volume :=
            (f₁.continuous.mul (hcont j (φ k))).integrable_of_hasCompactSupport f₁.hasCompactSupport.mul_right
          have hint2 : Integrable (fun ξ : E2 => f₂ ξ * ρ j (φ k) ξ) volume :=
            (f₂.continuous.mul (hcont j (φ k))).integrable_of_hasCompactSupport f₂.hasCompactSupport.mul_right
          rw [← integral_add hint1 hint2]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
            change f₁ ξ * ρ j (φ k) ξ + f₂ ξ * ρ j (φ k) ξ = (f₁ ξ + f₂ ξ) * ρ j (φ k) ξ; ring)
        exact tendsto_nhds_unique h12 hsum
      map_smul' := fun c f => by
        have h1 := (hconv_all j f f.continuous f.hasCompactSupport).choose_spec
        have hc := (hconv_all j (c • f) (c • f).continuous (c • f).hasCompactSupport).choose_spec
        have hmul : Tendsto (fun k => ∫ ξ : E2, (c • f) ξ * ρ j (φ k) ξ) atTop
            (𝓝 (c * (hconv_all j f f.continuous f.hasCompactSupport).choose)) := by
          refine (h1.const_mul c).congr fun k => ?_
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
            change c * (f ξ * ρ j (φ k) ξ) = (c * f ξ) * ρ j (φ k) ξ; ring)
        exact tendsto_nhds_unique hc hmul
      monotone' := fun f₁ f₂ hle => by
        have h1 := (hconv_all j f₁ f₁.continuous f₁.hasCompactSupport).choose_spec
        have h2 := (hconv_all j f₂ f₂.continuous f₂.hasCompactSupport).choose_spec
        exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k =>
          integral_mono
            ((f₁.continuous.mul (hcont j (φ k))).integrable_of_hasCompactSupport f₁.hasCompactSupport.mul_right)
            ((f₂.continuous.mul (hcont j (φ k))).integrable_of_hasCompactSupport f₂.hasCompactSupport.mul_right)
            fun ξ => mul_le_mul_of_nonneg_right (hle ξ) (hnn j (φ k) ξ)) }
  let η : Fin m → Measure E2 := fun j => RealRMK.rieszMeasure (Λ j)
  refine ⟨φ, η, hφ_mono, fun j => inferInstance, fun j f hf_cont hf_supp => ?_⟩
  let fc : CompactlySupportedContinuousMap E2 ℝ := ⟨⟨f, hf_cont⟩, hf_supp⟩
  have hrmk := RealRMK.integral_rieszMeasure (Λ j) fc
  have hspec := (hconv_all j f hf_cont hf_supp).choose_spec
  change Tendsto (fun k => ∫ ξ : E2, f ξ * ρ j (φ k) ξ) atTop (𝓝 (∫ ξ : E2, fc ξ ∂(η j)))
  rw [hrmk]
  exact hspec

/-- Monotone compactly supported continuous exhaustion `fn U n ↑ 1_U` of any open set `U ⊆ E2`. -/
private def openExhaust (U : Set E2) (n : ℕ) (ξ : E2) : ℝ :=
  (if U = Set.univ then (1 : ℝ) else min 1 (max 0 (((n + 1 : ℕ) : ℝ) * Metric.infDist ξ Uᶜ - 1))) *
    max 0 (min 1 (((n + 1 : ℕ) : ℝ) - ‖ξ‖))

private lemma openExhaust_props {U : Set E2} (hU : IsOpen U) :
    (∀ n, Continuous (openExhaust U n)) ∧
    (∀ n, HasCompactSupport (openExhaust U n)) ∧
    (∀ n, tsupport (openExhaust U n) ⊆ U) ∧
    (∀ n ξ, 0 ≤ openExhaust U n ξ ∧ openExhaust U n ξ ≤ 1) ∧
    (∀ n₁ n₂, n₁ ≤ n₂ → ∀ ξ, openExhaust U n₁ ξ ≤ openExhaust U n₂ ξ) ∧
    (∀ ξ, U.indicator (fun _ => (1 : ℝ≥0∞)) ξ ≤ ⨆ n : ℕ, ENNReal.ofReal (openExhaust U n ξ)) := by
  have hcont : ∀ n, Continuous (openExhaust U n) := fun n => by
    unfold openExhaust; split_ifs
    · exact continuous_const.mul (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm)))
    · exact (continuous_const.min (continuous_const.max ((continuous_const.mul
        (Metric.continuous_infDist_pt Uᶜ)).sub continuous_const))).mul
        (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm)))
  have hbd : ∀ n ξ, 0 ≤ openExhaust U n ξ ∧ openExhaust U n ξ ≤ 1 := fun n ξ => by
    have h2_0 : 0 ≤ max 0 (min 1 (((n + 1 : ℕ) : ℝ) - ‖ξ‖)) := le_max_left _ _
    have h2_1 : max 0 (min 1 (((n + 1 : ℕ) : ℝ) - ‖ξ‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    unfold openExhaust; split_ifs
    · exact ⟨by linarith, by linarith⟩
    · have h1_0 : 0 ≤ min 1 (max 0 (((n + 1 : ℕ) : ℝ) * Metric.infDist ξ Uᶜ - 1)) :=
        le_min zero_le_one (le_max_left _ _)
      have h1_1 : min 1 (max 0 (((n + 1 : ℕ) : ℝ) * Metric.infDist ξ Uᶜ - 1)) ≤ 1 := min_le_left _ _
      exact ⟨mul_nonneg h1_0 h2_0, mul_le_one₀ h1_1 h2_0 h2_1⟩
  have hsupp : ∀ n, HasCompactSupport (openExhaust U n) := fun n =>
    HasCompactSupport.intro (isCompact_closedBall (0 : E2) ((n + 1 : ℕ) : ℝ)) fun ξ hξ => by
      have hgt : ((n + 1 : ℕ) : ℝ) < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
      unfold openExhaust
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  have hsub : ∀ n, tsupport (openExhaust U n) ⊆ U := fun n ξ hξ => by
    by_cases hUn : U = Set.univ
    · rw [hUn]; trivial
    · by_contra hnot
      have hmem_c : ξ ∈ Uᶜ := hnot
      have hzero_ball : ∀ y ∈ Metric.ball ξ (1 / (2 * ((n + 1 : ℕ) : ℝ))), openExhaust U n y = 0 := fun y hy => by
        have hdist_le : Metric.infDist y Uᶜ ≤ dist y ξ := Metric.infDist_le_dist_of_mem hmem_c
        have hlt : dist y ξ < 1 / (2 * ((n + 1 : ℕ) : ℝ)) := Metric.mem_ball.mp hy
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have hprod : ((n + 1 : ℕ) : ℝ) * Metric.infDist y Uᶜ < 1 := by
          have := mul_lt_mul_of_pos_left (lt_of_le_of_lt hdist_le hlt) hpos
          rw [show ((n + 1 : ℕ) : ℝ) * (1 / (2 * ((n + 1 : ℕ) : ℝ))) = 1 / 2 by field_simp [hpos.ne']] at this
          linarith
        unfold openExhaust; rw [ite_eq_right hUn, max_eq_left (by linarith), min_eq_right zero_le_one, zero_mul]
      have hnot_ts : ξ ∉ tsupport (openExhaust U n) := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [Metric.ball_mem_nhds ξ (by positivity : (0 : ℝ) < 1 / (2 * ((n + 1 : ℕ) : ℝ)))] with y hy
        exact hzero_ball y hy
      exact hnot_ts hξ
  have hmono : ∀ n₁ n₂, n₁ ≤ n₂ → ∀ ξ, openExhaust U n₁ ξ ≤ openExhaust U n₂ ξ := fun n₁ n₂ hle ξ => by
    have hcast : ((n₁ + 1 : ℕ) : ℝ) ≤ ((n₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hle 1
    have h2 : max 0 (min 1 (((n₁ + 1 : ℕ) : ℝ) - ‖ξ‖)) ≤ max 0 (min 1 (((n₂ + 1 : ℕ) : ℝ) - ‖ξ‖)) :=
      max_le_max le_rfl (min_le_min le_rfl (by linarith))
    unfold openExhaust; split_ifs
    · linarith
    · have h1 : min 1 (max 0 (((n₁ + 1 : ℕ) : ℝ) * Metric.infDist ξ Uᶜ - 1)) ≤
          min 1 (max 0 (((n₂ + 1 : ℕ) : ℝ) * Metric.infDist ξ Uᶜ - 1)) :=
        min_le_min le_rfl (max_le_max le_rfl (by
          have := mul_le_mul_of_nonneg_right hcast (Metric.infDist_nonneg (x := ξ) (s := Uᶜ)); linarith))
      exact mul_le_mul h1 h2 (le_max_left _ _) (le_min zero_le_one (le_max_left _ _))
  have hsup : ∀ ξ, U.indicator (fun _ => (1 : ℝ≥0∞)) ξ ≤ ⨆ n : ℕ, ENNReal.ofReal (openExhaust U n ξ) := by
    intro ξ
    by_cases hξ : ξ ∈ U
    · rw [Set.indicator_of_mem hξ]
      by_cases hUn : U = Set.univ
      · let n : ℕ := Nat.ceil ‖ξ‖ + 1
        refine le_iSup_of_le n ?_
        have h1 : ‖ξ‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by dsimp [n]; push_cast; linarith)
        have hval : openExhaust U n ξ = 1 := by
          unfold openExhaust; rw [ite_eq_left hUn, one_mul, min_eq_left (by push_cast; linarith), max_eq_right zero_le_one]
        rw [hval, ENNReal.ofReal_one]
      · have hne : Uᶜ.Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp; exact hUn hemp
        have hd_pos : 0 < Metric.infDist ξ Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hξ)
        let n : ℕ := max (Nat.ceil ‖ξ‖ + 1) (Nat.ceil (2 / Metric.infDist ξ Uᶜ) + 1)
        refine le_iSup_of_le n ?_
        have h1_nat : Nat.ceil ‖ξ‖ ≤ n := le_trans (Nat.le_succ _) (le_max_left _ _)
        have h1 : ‖ξ‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1_nat)
        have h2_nat : Nat.ceil (2 / Metric.infDist ξ Uᶜ) ≤ n := le_trans (Nat.le_succ _) (le_max_right _ _)
        have h2 : 2 / Metric.infDist ξ Uᶜ ≤ ((n + 1 : ℕ) : ℝ) := by
          have hc : 2 / Metric.infDist ξ Uᶜ ≤ (Nat.ceil (2 / Metric.infDist ξ Uᶜ) : ℝ) := Nat.le_ceil _
          have hr : (Nat.ceil (2 / Metric.infDist ξ Uᶜ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2_nat
          push_cast; linarith
        have hprod : 2 ≤ ((n + 1 : ℕ) : ℝ) * Metric.infDist ξ Uᶜ := by
          have := (div_le_iff₀ hd_pos).mp h2; linarith
        have hval : openExhaust U n ξ = 1 := by
          unfold openExhaust
          rw [ite_eq_right hUn, max_eq_right (by linarith), min_eq_left (by linarith), one_mul,
            min_eq_left (by push_cast; linarith), max_eq_right zero_le_one]
        rw [hval, ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hξ]; exact bot_le
  exact ⟨hcont, hsupp, hsub, hbd, hmono, hsup⟩

/-- Open-set upper bound for a Radon measure from compactly supported test bounds `∫ f dη ≤ B`. -/
theorem radon_open_bound {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    {U : Set E2} (hU : IsOpen U) {B : ℝ}
    (htest : ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
      (∀ ξ, 0 ≤ f ξ ∧ f ξ ≤ 1) → ∫ ξ : E2, f ξ ∂η ≤ B) :
    η U ≤ ENNReal.ofReal B := by
  obtain ⟨hcont, hsupp, hsub, hbd, hmono, hsup⟩ := openExhaust_props hU
  calc η U
      = ∫⁻ ξ : E2, U.indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂η := by
        rw [lintegral_indicator hU.measurableSet, lintegral_one, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ ξ : E2, (⨆ n : ℕ, ENNReal.ofReal (openExhaust U n ξ)) ∂η := lintegral_mono hsup
    _ = ⨆ n : ℕ, ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U n ξ) ∂η :=
        lintegral_iSup (fun n => (ENNReal.continuous_ofReal.comp (hcont n)).measurable)
          (fun n₁ n₂ hle ξ => ENNReal.ofReal_le_ofReal (hmono n₁ n₂ hle ξ))
    _ ≤ ENNReal.ofReal B := iSup_le fun n => by
        have hint : Integrable (openExhaust U n) η := (hcont n).integrable_of_hasCompactSupport (hsupp n)
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun ξ => (hbd n ξ).1)]
        exact ENNReal.ofReal_le_ofReal (htest (openExhaust U n) (hcont n) (hsupp n) (hsub n) (hbd n))

/-- Joint open-set upper bound for two Radon measures from compactly supported test bounds
`∫ f₁ dη₁ + ∫ f₂ dη₂ ≤ B`. -/
theorem radon_joint_open_bound {η₁ η₂ : Measure E2}
    [IsFiniteMeasureOnCompacts η₁] [IsFiniteMeasureOnCompacts η₂]
    {U₁ U₂ : Set E2} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {B : ℝ}
    (htest : ∀ f₁ f₂ : E2 → ℝ,
      Continuous f₁ → HasCompactSupport f₁ → tsupport f₁ ⊆ U₁ → (∀ ξ, 0 ≤ f₁ ξ ∧ f₁ ξ ≤ 1) →
      Continuous f₂ → HasCompactSupport f₂ → tsupport f₂ ⊆ U₂ → (∀ ξ, 0 ≤ f₂ ξ ∧ f₂ ξ ≤ 1) →
      (∫ ξ : E2, f₁ ξ ∂η₁) + (∫ ξ : E2, f₂ ξ ∂η₂) ≤ B) :
    η₁ U₁ + η₂ U₂ ≤ ENNReal.ofReal B := by
  obtain ⟨hc1, hs1, hsub1, hbd1, hmo1, hsup1⟩ := openExhaust_props hU₁
  obtain ⟨hc2, hs2, hsub2, hbd2, hmo2, hsup2⟩ := openExhaust_props hU₂
  have h1 : η₁ U₁ ≤ ⨆ n : ℕ, ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₁ n ξ) ∂η₁ := by
    calc η₁ U₁ = ∫⁻ ξ : E2, U₁.indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂η₁ := by
          rw [lintegral_indicator hU₁.measurableSet, lintegral_one, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ξ : E2, (⨆ n : ℕ, ENNReal.ofReal (openExhaust U₁ n ξ)) ∂η₁ := lintegral_mono hsup1
      _ = ⨆ n : ℕ, ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₁ n ξ) ∂η₁ :=
          lintegral_iSup (fun n => (ENNReal.continuous_ofReal.comp (hc1 n)).measurable)
            (fun n₁ n₂ hle ξ => ENNReal.ofReal_le_ofReal (hmo1 n₁ n₂ hle ξ))
  have h2 : η₂ U₂ ≤ ⨆ n : ℕ, ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₂ n ξ) ∂η₂ := by
    calc η₂ U₂ = ∫⁻ ξ : E2, U₂.indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂η₂ := by
          rw [lintegral_indicator hU₂.measurableSet, lintegral_one, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ξ : E2, (⨆ n : ℕ, ENNReal.ofReal (openExhaust U₂ n ξ)) ∂η₂ := lintegral_mono hsup2
      _ = ⨆ n : ℕ, ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₂ n ξ) ∂η₂ :=
          lintegral_iSup (fun n => (ENNReal.continuous_ofReal.comp (hc2 n)).measurable)
            (fun n₁ n₂ hle ξ => ENNReal.ofReal_le_ofReal (hmo2 n₁ n₂ hle ξ))
  calc η₁ U₁ + η₂ U₂
      ≤ (⨆ n : ℕ, ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₁ n ξ) ∂η₁) +
        (⨆ n : ℕ, ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₂ n ξ) ∂η₂) := add_le_add h1 h2
    _ = ⨆ n : ℕ, ((∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₁ n ξ) ∂η₁) +
          (∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₂ n ξ) ∂η₂)) := by
        refine le_antisymm ?_ (iSup_le fun n => add_le_add
          (le_iSup (fun k => ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₁ k ξ) ∂η₁) n)
          (le_iSup (fun k => ∫⁻ ξ : E2, ENNReal.ofReal (openExhaust U₂ k ξ) ∂η₂) n))
        rw [ENNReal.iSup_add]; refine iSup_le fun n₁ => ?_
        rw [ENNReal.add_iSup]; refine iSup_le fun n₂ => ?_
        refine le_iSup_of_le (max n₁ n₂) (add_le_add ?_ ?_)
        · exact lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hmo1 _ _ (le_max_left _ _) ξ)
        · exact lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hmo2 _ _ (le_max_right _ _) ξ)
    _ ≤ ENNReal.ofReal B := iSup_le fun n => by
        have hint1 : Integrable (openExhaust U₁ n) η₁ := (hc1 n).integrable_of_hasCompactSupport (hs1 n)
        have hint2 : Integrable (openExhaust U₂ n) η₂ := (hc2 n).integrable_of_hasCompactSupport (hs2 n)
        have hnn1 : 0 ≤ ∫ ξ : E2, openExhaust U₁ n ξ ∂η₁ := integral_nonneg fun ξ => (hbd1 n ξ).1
        have hnn2 : 0 ≤ ∫ ξ : E2, openExhaust U₂ n ξ ∂η₂ := integral_nonneg fun ξ => (hbd2 n ξ).1
        rw [← ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall fun ξ => (hbd1 n ξ).1),
          ← ofReal_integral_eq_lintegral_ofReal hint2 (Filter.Eventually.of_forall fun ξ => (hbd2 n ξ).1),
          ← ENNReal.ofReal_add hnn1 hnn2]
        exact ENNReal.ofReal_le_ofReal (htest _ _ (hc1 n) (hs1 n) (hsub1 n) (hbd1 n)
          (hc2 n) (hs2 n) (hsub2 n) (hbd2 n))

/-! ## 5. Finite sampling Gram matrices & modulated trace identity -/

/-- Finite sampling Gram matrix `(T_χ)_{i,j} = √(ω_i ω_j) ∫ χ(ξ) e^{2πi ⟪p_i - p_j, ξ⟫} dξ`
on a finite subset `F : Finset D.Layer`. -/
def samplingGram {X : Config} (D : PlanarLayerDecomp X) (F : Finset D.Layer) (χ : E2 → ℝ) :
    Matrix F F ℂ :=
  fun i j =>
    ((Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) *
      ∫ ξ : E2, ((χ ξ : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)

lemma samplingGram_isHermitian {X : Config} (D : PlanarLayerDecomp X) (F : Finset D.Layer)
    (χ : E2 → ℝ) : (samplingGram D F χ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, samplingGram, star_mul, Complex.star_def,
    Complex.conj_ofReal, ← integral_conj]
  rw [mul_comm]
  congr 1
  · push_cast; ring
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_sub_left, inner_sub_left]
    push_cast; ring

lemma samplingGram_quadForm {X : Config} (D : PlanarLayerDecomp X) (F : Finset D.Layer)
    (χ : E2 → ℝ) (hχ_cont : Continuous χ) (hχ_supp : HasCompactSupport χ) (v : F → ℂ) :
    star v ⬝ᵥ (samplingGram D F χ) *ᵥ v =
      ((∫ ξ : E2, χ ξ * ‖∑ i : F, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  have hLHS : star v ⬝ᵥ (samplingGram D F χ) *ᵥ v =
      ∑ i : F, ∑ j : F, ∫ ξ : E2,
        ((χ ξ : ℝ) : ℂ) *
          (starRingEnd ℂ (((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) *
          (((Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) * v j *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hfac : star v i * (samplingGram D F χ i j * v j) =
        (star v i * ((Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) * v j) *
          ∫ ξ : E2, ((χ ξ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [samplingGram]; ring
    rw [hfac, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
      Pi.star_apply, Complex.star_def, inner_sub_left]
    have hexp : Complex.exp (((2 * Real.pi * (⟪D.transverse i.1, ξ⟫_ℝ - ⟪D.transverse j.1, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * -Complex.I) *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, Complex.ofReal_mul]; ring
  have hint_ij : ∀ (i j : F), Integrable (fun ξ : E2 =>
      ((χ ξ : ℝ) : ℂ) *
        (starRingEnd ℂ (((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) *
        (((Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) * v j *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) volume := fun i j =>
    (((Complex.continuous_ofReal.comp hχ_cont).mul
        (Complex.continuous_conj.comp (continuous_const.mul (Continuous.cexp (by fun_prop))))).mul
      (continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
      (((hχ_supp.comp_left Complex.ofReal_zero).mul_right).mul_right)
  rw [hLHS]
  have hswap1 : ∀ i : F, (∑ j : F, ∫ ξ : E2,
      ((χ ξ : ℝ) : ℂ) *
        (starRingEnd ℂ (((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) *
        (((Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) * v j *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) =
      ∫ ξ : E2, ∑ j : F, ((χ ξ : ℝ) : ℂ) *
        (starRingEnd ℂ (((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) *
        (((Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) * v j *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := fun i =>
    (integral_sum_finset Finset.univ fun j _ => hint_ij i j).symm
  simp_rw [hswap1]
  have hint_i : ∀ i : F, Integrable (fun ξ : E2 => ∑ j : F, ((χ ξ : ℝ) : ℂ) *
      (starRingEnd ℂ (((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) *
      (((Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) * v j *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) volume := fun i =>
    (continuous_sum_finset Finset.univ fun j _ =>
      ((Complex.continuous_ofReal.comp hχ_cont).mul
          (Complex.continuous_conj.comp (continuous_const.mul (Continuous.cexp (by fun_prop))))).mul
        (continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hχ_supp.isCompact fun ξ hξ => by
        have h0 : χ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
        simp [h0])
  rw [← integral_sum_finset Finset.univ fun i _ => hint_i i]
  have hint_rew : (fun ξ : E2 => ∑ i : F, ∑ j : F, ((χ ξ : ℝ) : ℂ) *
      (starRingEnd ℂ (((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) *
      (((Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) * v j *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) =
      fun ξ : E2 => ((χ ξ * ‖∑ i : F, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    funext ξ
    set S : ℂ := ∑ i : F, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
    have hprod : ((χ ξ : ℝ) : ℂ) * (starRingEnd ℂ S * S) =
        ∑ i : F, ∑ j : F, ((χ ξ : ℝ) : ℂ) *
          (starRingEnd ℂ (((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) *
          (((Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) * v j *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
      dsimp only [S]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [← hprod, mul_comm (starRingEnd ℂ S) S, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hint_rew]
  have hint_r : Integrable (fun ξ : E2 => χ ξ * ‖∑ i : F, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) volume :=
    (hχ_cont.mul ((continuous_sum_finset Finset.univ fun i _ =>
      continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
      hχ_supp.mul_right
  simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_r

/-- `samplingGram D F χ` is positive semidefinite for any nonnegative compactly supported `χ`. -/
theorem samplingGram_posSemidef {X : Config} (D : PlanarLayerDecomp X) (F : Finset D.Layer)
    (χ : E2 → ℝ) (hχ_cont : Continuous χ) (hχ_supp : HasCompactSupport χ) (hχ_nn : ∀ ξ, 0 ≤ χ ξ) :
    (samplingGram D F χ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨samplingGram_isHermitian D F χ, fun v => ?_⟩
  rw [samplingGram_quadForm D F χ hχ_cont hχ_supp v]
  exact Complex.le_def.mpr ⟨by simp [integral_nonneg fun ξ => mul_nonneg (hχ_nn ξ) (sq_nonneg _)], by simp⟩

/-- `1 - samplingGram D F χ` is positive semidefinite for any smooth `0 ≤ χ ≤ 1` supported in
an open ball `B_{1/2}(c)` (by `half_disk_bessel_smooth`). -/
theorem one_sub_samplingGram_posSemidef {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (F : Finset D.Layer) {c : E2}
    (χ : E2 → ℝ) (hχ_supp : HasCompactSupport χ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_ball : tsupport χ ⊆ Metric.ball c (1 / 2))
    (hχ_bd : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) :
    (1 - samplingGram D F χ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (samplingGram_isHermitian D F χ), fun v => ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    samplingGram_quadForm D F χ hχ_smooth.continuous hχ_supp v]
  have h1 : star v ⬝ᵥ v = ((∑ i : F, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [h1, ← Complex.ofReal_sub]
  refine Complex.le_def.mpr ⟨?_, by simp [← Complex.ofReal_pow]⟩
  simp only [Complex.zero_re, Complex.ofReal_re, sub_nonneg]
  let vExt : D.Layer → ℂ := fun l => if h : l ∈ F then v ⟨l, h⟩ else 0
  have hbes := half_disk_bessel_smooth td F vExt χ hχ_supp hχ_smooth hχ_ball hχ_bd
  have hsum_v : ∑ l ∈ F, ‖vExt l‖ ^ 2 = ∑ i : F, ‖v i‖ ^ 2 := by
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun i _ => by simp [vExt, i.2]
  have hsum_g : ∀ ξ : E2,
      (∑ i : F, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * v i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
      ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * vExt l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := fun ξ => by
    rw [← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun i _ => by simp [vExt, i.2]
  simp_rw [hsum_g, ← hsum_v]
  exact hbes

/-- Real trace of `samplingGram D F χ` equals `(∑ l ∈ F, layerWeight D l) * ∫ χ`. -/
theorem samplingGram_trace_re {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (F : Finset D.Layer)
    (χ : E2 → ℝ) (hχ_cont : Continuous χ) (hχ_supp : HasCompactSupport χ) :
    (samplingGram D F χ).trace.re = (∑ l ∈ F, layerWeight D l) * ∫ ξ : E2, χ ξ := by
  obtain ⟨W, hW⟩ := td.weight_bounds
  rw [Matrix.trace, Complex.re_sum, Finset.sum_mul, ← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, samplingGram, sub_self, inner_zero_left, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have hint : Integrable χ volume := hχ_cont.integrable_of_hasCompactSupport hχ_supp
  have hI : (∫ ξ : E2, ((χ ξ : ℝ) : ℂ)) = ((∫ ξ : E2, χ ξ : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint
  rw [hI, ← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (by linarith [(hW i.1).1])]

/-- Modulated two-Gram trace identity:
`Re(tr(T_{χ₁} * (W_m * T_{χ₂} * W_mᴴ))) = ∫ (χ₁ ⋆ χ₂̃)(ξ) * ‖∑_{l ∈ F} ω_l m_l e^{-2πi ⟪p_l, ξ⟫}‖² dξ`. -/
theorem samplingGram_mod_mul_trace_re {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (F : Finset D.Layer)
    (χ₁ χ₂ : E2 → ℝ)
    (hχ₁_cont : Continuous χ₁) (hχ₁_supp : HasCompactSupport χ₁)
    (hχ₂_cont : Continuous χ₂) (hχ₂_supp : HasCompactSupport χ₂)
    (m : D.Layer → ℂ) :
    let W : Matrix F F ℂ := Matrix.diagonal (fun i : F => m i.1)
    ((samplingGram D F χ₁) * (W * samplingGram D F χ₂ * Wᴴ)).trace.re =
      ∫ ξ : E2, (∫ u : E2, χ₁ u * χ₂ (u - ξ)) *
        ‖∑ l ∈ F, (layerWeight D l : ℂ) * m l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  intro W
  obtain ⟨W_max, hW⟩ := td.weight_bounds
  -- Compute the complex trace first!
  have htr_c : ((samplingGram D F χ₁) * (W * samplingGram D F χ₂ * Wᴴ)).trace =
      ((∫ ξ : E2, (∫ u : E2, χ₁ u * χ₂ (u - ξ)) *
        ‖∑ l ∈ F, (layerWeight D l : ℂ) * m l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
    have hEntry : ∀ i j : F,
        (samplingGram D F χ₁ i j) * ((W * samplingGram D F χ₂ * Wᴴ) j i) =
        ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) * (starRingEnd ℂ (m i.1) * m j.1) *
          ∫ ξ : E2, (((∫ u : E2, χ₁ u * χ₂ (u - ξ)) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
      intro i j
      have hW_ij : (W * samplingGram D F χ₂ * Wᴴ) j i =
          m j.1 * samplingGram D F χ₂ j i * starRingEnd ℂ (m i.1) := by
        simp [W, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.star_def]
      rw [hW_ij]
      dsimp only [samplingGram]
      have hsq_w : ((Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) *
          ((Real.sqrt (layerWeight D j.1) * Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) =
          ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        have h1 : Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D i.1) = layerWeight D i.1 :=
          Real.mul_self_sqrt (by linarith [(hW i.1).1])
        have h2 : Real.sqrt (layerWeight D j.1) * Real.sqrt (layerWeight D j.1) = layerWeight D j.1 :=
          Real.mul_self_sqrt (by linarith [(hW j.1).1])
        calc (Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D j.1)) *
              (Real.sqrt (layerWeight D j.1) * Real.sqrt (layerWeight D i.1))
            = (Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D i.1)) *
              (Real.sqrt (layerWeight D j.1) * Real.sqrt (layerWeight D j.1)) := by ring
          _ = layerWeight D i.1 * layerWeight D j.1 := by rw [h1, h2]
      -- Product of 2D integrals = ∫_ξ (∫_u χ₁ u χ₂ (u - ξ)) e^{2πi ⟪p_i - p_j, ξ⟫} dξ!
      set d : E2 := D.transverse i.1 - D.transverse j.1
      have hprod_int :
          (∫ u : E2, ((χ₁ u : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪d, u⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
          (∫ v : E2, ((χ₂ v : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪-d, v⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
          ∫ ξ : E2, (((∫ u : E2, χ₁ u * χ₂ (u - ξ)) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ⟪d, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
        have h1 : (∫ u : E2, ((χ₁ u : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪d, u⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
            (∫ v : E2, ((χ₂ v : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪-d, v⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
            ∫ u : E2, ∫ ξ : E2, ((χ₁ u * χ₂ (u - ξ) : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ⟪d, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
          rw [← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          have hsh := integral_sub_left_eq_self (μ := (volume : Measure E2))
            (fun v : E2 => ((χ₂ v : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪-d, v⟫_ℝ : ℝ) : ℂ) * Complex.I)) u
          dsimp only
          rw [← hsh, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [inner_neg_left, inner_sub_right]
          have hexp : Complex.exp (((2 * Real.pi * ⟪d, u⟫_ℝ : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * Real.pi * -(⟪d, u⟫_ℝ - ⟪d, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((2 * Real.pi * ⟪d, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [← hexp, Complex.ofReal_mul (χ₁ u)]; ring
        rw [h1]
        -- Swap `u` and `ξ` by Fubini (compactly supported continuous integrand on `E2 × E2`)!
        let H : E2 × E2 → ℂ := fun p =>
          ((χ₁ p.1 * χ₂ (p.1 - p.2) : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ⟪d, p.2⟫_ℝ : ℝ) : ℂ) * Complex.I)
        have hH_int : Integrable H (volume.prod volume) := by
          obtain ⟨R₁, hR₁⟩ := hχ₁_supp.isCompact.isBounded.subset_closedBall (0 : E2)
          obtain ⟨R₂, hR₂⟩ := hχ₂_supp.isCompact.isBounded.subset_closedBall (0 : E2)
          have hH_cont : Continuous H :=
            (Complex.continuous_ofReal.comp ((hχ₁_cont.comp continuous_fst).mul
              (hχ₂_cont.comp (continuous_fst.sub continuous_snd)))).mul (Continuous.cexp (by fun_prop))
          have hH_supp : HasCompactSupport H :=
            HasCompactSupport.intro
              ((isCompact_closedBall (0 : E2) (max 0 R₁)).prod
                (isCompact_closedBall (0 : E2) (max 0 R₁ + max 0 R₂))) fun ⟨u, ξ⟩ hmem => by
              dsimp [H]
              by_cases hu : max 0 R₁ < ‖u‖
              · have hnot : u ∉ tsupport χ₁ := fun hm => by
                  have := Metric.mem_closedBall.mp (hR₁ hm); rw [dist_zero_right] at this
                  linarith [le_max_right (0 : ℝ) R₁]
                rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, Complex.ofReal_zero, zero_mul]
              · push Not at hu
                have hξ : max 0 R₁ + max 0 R₂ < ‖ξ‖ := by
                  by_contra hle; push Not at hle
                  exact hmem ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu,
                    by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
                have hsub_gt : max 0 R₂ < ‖u - ξ‖ := by
                  have htri := norm_add_le (u - ξ) (-u)
                  have heq : (u - ξ) + (-u) = -ξ := by abel
                  rw [heq, norm_neg, norm_neg] at htri; linarith
                have hnot : u - ξ ∉ tsupport χ₂ := fun hm => by
                  have := Metric.mem_closedBall.mp (hR₂ hm); rw [dist_zero_right] at this
                  linarith [le_max_right (0 : ℝ) R₂]
                rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, Complex.ofReal_zero, zero_mul]
          exact hH_cont.integrable_of_hasCompactSupport hH_supp
        rw [integral_integral_swap hH_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [integral_mul_const]
        congr 1
        have hint_u : Integrable (fun u : E2 => χ₁ u * χ₂ (u - ξ)) volume :=
          (hχ₁_cont.mul (hχ₂_cont.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
            hχ₁_supp.mul_right
        simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_u
      have hd_neg : D.transverse j.1 - D.transverse i.1 = -d := by dsimp [d]; abel
      rw [hd_neg]
      calc ((Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) *
              (∫ ξ : E2, ((χ₁ ξ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪d, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
              (m j.1 * (((Real.sqrt (layerWeight D j.1) * Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) *
                (∫ ξ : E2, ((χ₂ ξ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪-d, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) *
                starRingEnd ℂ (m i.1))
          = (((Real.sqrt (layerWeight D i.1) * Real.sqrt (layerWeight D j.1) : ℝ) : ℂ) *
              ((Real.sqrt (layerWeight D j.1) * Real.sqrt (layerWeight D i.1) : ℝ) : ℂ)) *
              (starRingEnd ℂ (m i.1) * m j.1) *
              ((∫ u : E2, ((χ₁ u : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪d, u⟫_ℝ : ℝ) : ℂ) * Complex.I)) *
               (∫ v : E2, ((χ₂ v : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * ⟪-d, v⟫_ℝ : ℝ) : ℂ) * Complex.I))) := by ring
        _ = _ := by rw [hsq_w, hprod_int]
    -- Show `conv(ξ) := ∫ u, χ₁ u * χ₂ (u - ξ)` is continuous with compact support!
    let conv : E2 → ℝ := fun ξ => ∫ u : E2, χ₁ u * χ₂ (u - ξ)
    have hconv_cont : Continuous conv := by
      obtain ⟨M₂, hM₂⟩ := hχ₂_supp.isCompact.exists_bound_of_continuousOn hχ₂_cont.continuousOn
      have hdom : Integrable (fun u : E2 => ‖χ₁ u‖ * max 0 M₂) volume :=
        (hχ₁_cont.norm.integrable_of_hasCompactSupport (hχ₁_supp.comp_left norm_zero)).mul_const _
      refine continuous_of_dominated (bound := fun u => ‖χ₁ u‖ * max 0 M₂)
        (fun ξ => (hχ₁_cont.mul (hχ₂_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
        (fun ξ => Filter.Eventually.of_forall fun u => ?_) hdom
        (Filter.Eventually.of_forall fun u => continuous_const.mul (hχ₂_cont.comp (continuous_const.sub continuous_id)))
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hm : u - ξ ∈ tsupport χ₂
      · exact le_trans (hM₂ _ hm) (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_left _ _
    have hconv_supp : HasCompactSupport conv := by
      obtain ⟨R₁, hR₁⟩ := hχ₁_supp.isCompact.isBounded.subset_closedBall (0 : E2)
      obtain ⟨R₂, hR₂⟩ := hχ₂_supp.isCompact.isBounded.subset_closedBall (0 : E2)
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (max 0 R₁ + max 0 R₂)) fun ξ hξ => ?_
      have hgt : max 0 R₁ + max 0 R₂ < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
      dsimp [conv]
      have h0 : ∀ u : E2, χ₁ u * χ₂ (u - ξ) = 0 := fun u => by
        by_cases hu : max 0 R₁ < ‖u‖
        · have hnot : u ∉ tsupport χ₁ := fun hm => by
            have := Metric.mem_closedBall.mp (hR₁ hm); rw [dist_zero_right] at this
            linarith [le_max_right (0 : ℝ) R₁]
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
        · push Not at hu
          have hsub_gt : max 0 R₂ < ‖u - ξ‖ := by
            have htri := norm_add_le (u - ξ) (-u)
            have heq : (u - ξ) + (-u) = -ξ := by abel
            rw [heq, norm_neg, norm_neg] at htri; linarith
          have hnot : u - ξ ∉ tsupport χ₂ := fun hm => by
            have := Metric.mem_closedBall.mp (hR₂ hm); rw [dist_zero_right] at this
            linarith [le_max_right (0 : ℝ) R₂]
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      simp_rw [h0]; exact integral_zero _ _
    rw [Matrix.trace]
    have htr_expand : (∑ i : F, ((samplingGram D F χ₁) * (W * samplingGram D F χ₂ * Wᴴ)).diag i) =
        ∑ i : F, ∑ j : F, samplingGram D F χ₁ i j * (W * samplingGram D F χ₂ * Wᴴ) j i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
    rw [htr_expand]
    have hrew1 : (∑ i : F, ∑ j : F, samplingGram D F χ₁ i j * (W * samplingGram D F χ₂ * Wᴴ) j i) =
        ∑ i : F, ∑ j : F, ∫ ξ : E2,
          ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) * (starRingEnd ℂ (m i.1) * m j.1) *
            (((conv ξ : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hEntry i j, ← integral_const_mul]
    rw [hrew1]
    have hint_ij : ∀ (i j : F), Integrable (fun ξ : E2 =>
        ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) * (starRingEnd ℂ (m i.1) * m j.1) *
          (((conv ξ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) volume :=
      fun i j =>
        (continuous_const.mul ((Complex.continuous_ofReal.comp hconv_cont).mul
          (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
          (((hconv_supp.comp_left Complex.ofReal_zero).mul_right).mul_left)
    have hsw : ∀ i : F, (∑ j : F, ∫ ξ : E2,
        ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) * (starRingEnd ℂ (m i.1) * m j.1) *
          (((conv ξ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) =
        ∫ ξ : E2, ∑ j : F,
          ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) * (starRingEnd ℂ (m i.1) * m j.1) *
            (((conv ξ : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
      fun i => (integral_sum_finset Finset.univ fun j _ => hint_ij i j).symm
    simp_rw [hsw]
    have hint_i : ∀ i : F, Integrable (fun ξ : E2 => ∑ j : F,
        ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) * (starRingEnd ℂ (m i.1) * m j.1) *
          (((conv ξ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) volume :=
      fun i =>
        (continuous_sum_finset Finset.univ fun j _ =>
          continuous_const.mul ((Complex.continuous_ofReal.comp hconv_cont).mul
            (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hconv_supp.isCompact fun ξ hξ => by
            have h0 : conv ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
            simp [h0])
    rw [← integral_sum_finset Finset.univ fun i _ => hint_i i]
    have hrew2 : (fun ξ : E2 => ∑ i : F, ∑ j : F,
        ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) * (starRingEnd ℂ (m i.1) * m j.1) *
          (((conv ξ : ℝ) : ℂ) *
            Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) =
        fun ξ : E2 => ((conv ξ * ‖∑ l ∈ F, (layerWeight D l : ℂ) * m l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      funext ξ
      set S : ℂ := ∑ i : F, (layerWeight D i.1 : ℂ) * m i.1 *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
      have hS_eq : S = ∑ l ∈ F, (layerWeight D l : ℂ) * m l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) :=
        Finset.sum_coe_sort F fun l => (layerWeight D l : ℂ) * m l *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
      rw [← hS_eq]
      have hprod : ((conv ξ : ℝ) : ℂ) * (starRingEnd ℂ S * S) =
          ∑ i : F, ∑ j : F, ((layerWeight D i.1 * layerWeight D j.1 : ℝ) : ℂ) * (starRingEnd ℂ (m i.1) * m j.1) *
            (((conv ξ : ℝ) : ℂ) *
              Complex.exp (((2 * Real.pi * ⟪D.transverse i.1 - D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
        dsimp only [S]
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, inner_sub_left]
        have hexp : Complex.exp (((2 * Real.pi * (⟪D.transverse i.1, ξ⟫_ℝ - ⟪D.transverse j.1, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * -Complex.I) *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse j.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, Complex.ofReal_mul (layerWeight D i.1)]; ring
      rw [← hprod, mul_comm (starRingEnd ℂ S) S, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hrew2]
    have hint_r : Integrable (fun ξ : E2 => conv ξ * ‖∑ l ∈ F, (layerWeight D l : ℂ) * m l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) volume :=
      (hconv_cont.mul ((continuous_sum_finset F fun l _ =>
        continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
        hconv_supp.mul_right
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_r
  rw [htr_c, Complex.ofReal_re]

/-! ## 6. Smooth disk bump approximation and `diskOverlap` upper bound -/

/-- For any `s > 0` and `ε > 0`, there is a smooth compactly supported radial bump `0 ≤ χ ≤ 1`
supported inside `Metric.ball 0 s` with `π s² - ε ≤ ∫ χ`. -/
theorem exists_radial_bump_int_ge {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ χ : E2 → ℝ,
      HasCompactSupport χ ∧
      ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ Metric.ball (0 : E2) s ∧
      (∀ ξ : E2, 0 ≤ χ ξ ∧ χ ξ ≤ 1) ∧
      Real.pi * s ^ 2 - ε ≤ ∫ ξ : E2, χ ξ := by
  set r_in : ℝ := max (s / 2) (s - ε / (2 * Real.pi * s + 1)) with hr_in_def
  have hr_in_pos : 0 < r_in := lt_of_lt_of_le (half_pos hs) (le_max_left _ _)
  have hr_in_lt : r_in < s := by
    rw [hr_in_def, max_lt_iff]
    exact ⟨by linarith, by linarith [div_pos hε (by positivity : (0 : ℝ) < 2 * Real.pi * s + 1)]⟩
  set r_out : ℝ := (r_in + s) / 2
  have hr_lt : r_in < r_out := by dsimp [r_out]; linarith
  have hr_out_lt : r_out < s := by dsimp [r_out]; linarith
  let B : ContDiffBump (0 : E2) := ⟨r_in, r_out, hr_in_pos, hr_lt⟩
  refine ⟨B, B.hasCompactSupport, B.contDiff, ?_, fun ξ => ⟨B.nonneg, B.le_one⟩, ?_⟩
  · rw [B.tsupport_eq]
    intro ξ hξ
    have hle : ‖ξ‖ ≤ r_out := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hξ
    rw [Metric.mem_ball, dist_zero_right]; linarith
  · have hvol : volume.real (Metric.closedBall (0 : E2) r_in) = Real.pi * r_in ^ 2 := by
      rw [Measure.real_def, EuclideanSpace.volume_closedBall, Fintype.card_fin]
      have hG2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
        rw [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
      rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hG2, div_one, Real.sq_sqrt Real.pi_pos.le,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_in_pos.le,
        ENNReal.toReal_ofReal Real.pi_pos.le]; ring
    have hle_int : volume.real (Metric.closedBall (0 : E2) r_in) ≤ ∫ ξ : E2, B ξ := by
      have h1 : volume.real (Metric.closedBall (0 : E2) r_in) =
          ∫ ξ : E2, (Metric.closedBall (0 : E2) r_in).indicator (fun _ => (1 : ℝ)) ξ := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
      rw [h1]
      refine integral_mono
        ((integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (μ := (volume : Measure E2)) (hs := measure_closedBall_lt_top.ne)))
        (B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport) fun ξ => ?_
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E2) r_in
      · rw [Set.indicator_of_mem hξ, B.one_of_mem_closedBall hξ]
      · rw [Set.indicator_of_notMem hξ]; exact B.nonneg
    have hdiff_le : s - r_in ≤ ε / (2 * Real.pi * s + 1) := by
      have := le_max_right (s / 2) (s - ε / (2 * Real.pi * s + 1)); linarith
    have hsq_diff : Real.pi * s ^ 2 - Real.pi * r_in ^ 2 ≤ ε := by
      have hfac : Real.pi * s ^ 2 - Real.pi * r_in ^ 2 = Real.pi * (s + r_in) * (s - r_in) := by ring
      rw [hfac]
      have hden_pos : 0 < 2 * Real.pi * s + 1 := by positivity
      have h1 : Real.pi * (s + r_in) ≤ 2 * Real.pi * s + 1 := by nlinarith [Real.pi_pos, hr_in_lt]
      calc Real.pi * (s + r_in) * (s - r_in)
          ≤ (2 * Real.pi * s + 1) * (ε / (2 * Real.pi * s + 1)) :=
            mul_le_mul h1 hdiff_le (by linarith) (by positivity)
        _ = ε := mul_div_cancel₀ ε hden_pos.ne'
    linarith [hvol, hle_int, hsq_diff]

private lemma integral_two_sqrt_sub_sq {r a : ℝ} (hr : 0 < r) (ha_lo : -r ≤ a) (ha_hi : a ≤ r) :
    ∫ x in a..r, 2 * Real.sqrt (r ^ 2 - x ^ 2) =
      r ^ 2 * Real.arccos (a / r) - a * Real.sqrt (r ^ 2 - a ^ 2) := by
  let F : ℝ → ℝ := fun x => x * Real.sqrt (r ^ 2 - x ^ 2) - r ^ 2 * Real.arccos (x / r)
  have hF_cont : ContinuousOn F (Set.Icc a r) := by
    refine Continuous.continuousOn ?_
    unfold F; fun_prop
  have hF_deriv : ∀ x ∈ Set.Ioo a r, HasDerivAt F (2 * Real.sqrt (r ^ 2 - x ^ 2)) x := by
    intro x hx
    have hx_lo : -r < x := lt_of_le_of_lt ha_lo hx.1
    have hx_hi : x < r := hx.2
    have hq_pos : 0 < r ^ 2 - x ^ 2 := by nlinarith
    have hrt_pos : 0 < Real.sqrt (r ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hq_pos
    have hd_q : HasDerivAt (fun y : ℝ => r ^ 2 - y ^ 2) (-2 * x) x := by
      have h1 : HasDerivAt (fun y : ℝ => r ^ 2) 0 x := hasDerivAt_const x _
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x ^ 1) x := hasDerivAt_pow 2 x
      convert h1.sub h2 using 1; ring
    have hd_sqrt : HasDerivAt (fun y : ℝ => Real.sqrt (r ^ 2 - y ^ 2)) (-x / Real.sqrt (r ^ 2 - x ^ 2)) x := by
      have hrp := hd_q.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hq_pos.ne')
      convert hrp using 1
      · funext y; exact Real.sqrt_eq_rpow _
      · have hneg : (r ^ 2 - x ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (r ^ 2 - x ^ 2))⁻¹ := by
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hq_pos.le, ← Real.sqrt_eq_rpow]
        rw [hneg]; ring
    have hd_term1 : HasDerivAt (fun y : ℝ => y * Real.sqrt (r ^ 2 - y ^ 2))
        (1 * Real.sqrt (r ^ 2 - x ^ 2) + x * (-x / Real.sqrt (r ^ 2 - x ^ 2))) x :=
      (hasDerivAt_id x).mul hd_sqrt
    have hxr_ne1 : x / r ≠ 1 := by intro h; rw [div_eq_one_iff_eq hr.ne'] at h; linarith
    have hxr_nem1 : x / r ≠ -1 := by
      intro h; have : x = -r := by rw [div_eq_iff hr.ne'] at h; linarith
      linarith
    have hd_div : HasDerivAt (fun y : ℝ => y / r) (1 / r) x := (hasDerivAt_id x).div_const r
    have hd_arccos := (Real.hasDerivAt_arccos hxr_nem1 hxr_ne1).comp x hd_div
    have hd_term2 := hd_arccos.const_mul (r ^ 2)
    have hrt_div : Real.sqrt (1 - (x / r) ^ 2) = Real.sqrt (r ^ 2 - x ^ 2) / r := by
      rw [div_pow, show 1 - x ^ 2 / r ^ 2 = (r ^ 2 - x ^ 2) / r ^ 2 by field_simp [hr.ne'],
        Real.sqrt_div (by positivity : (0 : ℝ) ≤ r ^ 2 - x ^ 2), Real.sqrt_sq hr.le]
    have hd_sub := hd_term1.sub hd_term2
    have hF_eq : F = (fun y => y * Real.sqrt (r ^ 2 - y ^ 2)) - (fun y => r ^ 2 * (Real.arccos ∘ fun y => y / r) y) := rfl
    rw [hF_eq]
    convert hd_sub using 1
    rw [hrt_div]
    have hsq_rt : Real.sqrt (r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hq_pos.le
    field_simp [hrt_pos.ne', hr.ne']
    nlinarith [hsq_rt]
  have hint : IntervalIntegrable (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - x ^ 2)) volume a r :=
    (by fun_prop : Continuous fun x : ℝ => 2 * Real.sqrt (r ^ 2 - x ^ 2)).intervalIntegrable a r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha_hi hF_cont hF_deriv hint]
  dsimp only [F]
  rw [sub_self, Real.sqrt_zero, mul_zero, div_self hr.ne', Real.arccos_one, mul_zero, sub_self, zero_sub]
  ring

set_option maxHeartbeats 600000 in
/-- The 2D area of intersection of two open disks `B_s(0)` and `B_t(ξ)` equals `diskOverlap s t ‖ξ‖`. -/
theorem volume_ball_inter_ball_eq_diskOverlap {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ξ : E2) :
    volume.real (Metric.ball (0 : E2) s ∩ Metric.ball ξ t) = diskOverlap s t ‖ξ‖ := by
  set d : ℝ := ‖ξ‖ with hd_def
  have hd_nn : 0 ≤ d := norm_nonneg ξ
  have hvol_disk : ∀ (c : E2) (r : ℝ), 0 < r → volume.real (Metric.ball c r) = Real.pi * r ^ 2 := by
    intro c r hr
    rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin]
    have hG2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      rw [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hG2, div_one, Real.sq_sqrt Real.pi_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]; ring
  by_cases hfar : s + t ≤ d
  · have hemp : Metric.ball (0 : E2) s ∩ Metric.ball ξ t = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hu1 hu2
      have htri := norm_add_le u (ξ - u)
      have heq : u + (ξ - u) = ξ := by abel
      rw [heq, norm_sub_rev] at htri
      linarith
    rw [hemp, Measure.real_def, measure_empty, ENNReal.toReal_zero]
    unfold diskOverlap; rw [ite_eq_left (Or.inr (Or.inr hfar))]
  · push Not at hfar
    have hnot1 : ¬ (s ≤ 0 ∨ t ≤ 0 ∨ s + t ≤ d) := by push Not; exact ⟨hs, ht, hfar⟩
    by_cases hclose : d ≤ |s - t|
    · unfold diskOverlap; rw [ite_eq_right hnot1, ite_eq_left hclose]
      by_cases hst : s ≤ t
      · have hsub : Metric.ball (0 : E2) s ⊆ Metric.ball ξ t := fun u hu => by
          rw [Metric.mem_ball, dist_zero_right] at hu
          rw [Metric.mem_ball, dist_eq_norm]
          have htri := norm_sub_le u ξ
          have habs : |s - t| = t - s := by rw [abs_of_nonpos (by linarith)]; ring
          rw [habs] at hclose; linarith
        rw [Set.inter_eq_left.mpr hsub, min_eq_left hst, hvol_disk 0 s hs]
      · push Not at hst
        have hsub : Metric.ball ξ t ⊆ Metric.ball (0 : E2) s := fun u hu => by
          rw [Metric.mem_ball, dist_eq_norm] at hu
          rw [Metric.mem_ball, dist_zero_right]
          have htri := norm_add_le (u - ξ) ξ; rw [sub_add_cancel] at htri
          have habs : |s - t| = s - t := abs_of_nonneg (by linarith)
          rw [habs] at hclose; linarith
        rw [Set.inter_eq_right.mpr hsub, min_eq_right hst.le, hvol_disk ξ t ht]
    · push Not at hclose
      have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hclose
      unfold diskOverlap; rw [ite_eq_right hnot1, ite_eq_right (not_le.mpr hclose)]
      dsimp only
      -- Rotate `ξ` to `ξ_d := (d, 0)` using `rot2 (-arg ⟨ξ 0, ξ 1⟩)` (measure-preserving isometry)!
      let z : ℂ := ⟨ξ 0, ξ 1⟩
      have hz_norm : ‖z‖ = d := by
        rw [Complex.norm_def, Complex.normSq_apply, hd_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [z, Real.norm_eq_abs, sq_abs, sq]
      have hz_ne : z ≠ 0 := fun h => by rw [h, norm_zero] at hz_norm; linarith
      let α : ℝ := Complex.arg z
      have hcos : Real.cos α = ξ 0 / d := by rw [← hz_norm]; exact Complex.cos_arg hz_ne
      have hsin : Real.sin α = ξ 1 / d := by rw [← hz_norm]; exact Complex.sin_arg z
      let ξ_d : E2 := WithLp.toLp 2 ![d, 0]
      have hrot_ξ : rot2 (-α) ξ = ξ_d := by
        ext i; fin_cases i
        · simp [rot2, rot2Map, Real.cos_neg, Real.sin_neg, hcos, hsin, ξ_d]
          have hsq : ξ 0 ^ 2 + ξ 1 ^ 2 = d ^ 2 := by
            rw [hd_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          field_simp [hd_pos.ne']; linarith
        · simp [rot2, rot2Map, Real.cos_neg, Real.sin_neg, hcos, hsin, ξ_d]
          field_simp [hd_pos.ne']; ring
      have hvol_rot : volume.real (Metric.ball (0 : E2) s ∩ Metric.ball ξ t) =
          volume.real (Metric.ball (0 : E2) s ∩ Metric.ball ξ_d t) := by
        have hmp := (rot2 (-α)).measurePreserving
        have him : (rot2 (-α)) ⁻¹' (Metric.ball (0 : E2) s ∩ Metric.ball ξ_d t) =
            Metric.ball (0 : E2) s ∩ Metric.ball ξ t := by
          ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm,
            sub_zero, ← hrot_ξ, ← map_sub, LinearIsometryEquiv.norm_map]
        rw [Measure.real_def, Measure.real_def, ← him, hmp.measure_preimage
          ((Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet.nullMeasurableSet)]
      rw [hvol_rot]
      -- Push to `ℝ × ℝ` via measure-preserving `E2 ≃ᵐ ℝ × ℝ`!
      let e2 : E2 ≃ᵐ ℝ × ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
      have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
        (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
      set a : ℝ := (d ^ 2 + s ^ 2 - t ^ 2) / (2 * d) with ha_def
      set b : ℝ := (d ^ 2 + t ^ 2 - s ^ 2) / (2 * d) with hb_def
      have hab_sum : a + b = d := by rw [ha_def, hb_def]; field_simp [hd_pos.ne']; ring
      have ha_bounds : -s < a ∧ a < s := by
        have h1 : |s - t| < d := hclose
        have h2 := abs_lt.mp h1
        rw [ha_def]
        constructor
        · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)]; nlinarith [h2.1, h2.2, hfar]
        · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * d)]; nlinarith [h2.1, h2.2, hfar]
      have hb_bounds : -t < b ∧ b < t := by
        have h1 : |s - t| < d := hclose
        have h2 := abs_lt.mp h1
        rw [hb_def]
        constructor
        · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * d)]; nlinarith [h2.1, h2.2, hfar]
        · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * d)]; nlinarith [h2.1, h2.2, hfar]
      have hsq_ab : s ^ 2 - a ^ 2 = t ^ 2 - b ^ 2 := by
        rw [ha_def, hb_def]; field_simp [hd_pos.ne']; ring
      let S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < s ^ 2 ∧ (p.1 - d) ^ 2 + p.2 ^ 2 < t ^ 2}
      have hS2_pre : e2 ⁻¹' S2 = Metric.ball (0 : E2) s ∩ Metric.ball ξ_d t := by
        ext u
        have he2u : e2 u = (u 0, u 1) := rfl
        simp only [Set.mem_preimage, S2, Set.mem_ofPred_eq, he2u, Set.mem_inter_iff, Metric.mem_ball,
          dist_eq_norm, sub_zero]
        have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have h2 : ‖u - ξ_d‖ ^ 2 = (u 0 - d) ^ 2 + u 1 ^ 2 := by
          simp [ξ_d, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        constructor
        · rintro ⟨hu1, hu2⟩
          exact ⟨by nlinarith [h1, norm_nonneg u, hs], by nlinarith [h2, norm_nonneg (u - ξ_d), ht]⟩
        · rintro ⟨hu1, hu2⟩
          exact ⟨by nlinarith [h1, norm_nonneg u, hs], by nlinarith [h2, norm_nonneg (u - ξ_d), ht]⟩
      have hS2_meas : MeasurableSet S2 := by
        have hopen : IsOpen S2 :=
          (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) continuous_const).inter
            (isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - d) ^ 2 + p.2 ^ 2) continuous_const)
        exact hopen.measurableSet
      have hvol_S2 : volume.real (Metric.ball (0 : E2) s ∩ Metric.ball ξ_d t) =
          ∫ x : ℝ, volume.real {y : ℝ | (x, y) ∈ S2} := by
        rw [Measure.real_def, ← hS2_pre, hmp2.measure_preimage hS2_meas.nullMeasurableSet]
        rw [Measure.prod_apply hS2_meas]
        have hfin : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S2) ≤ ENNReal.ofReal (2 * s) := fun x => by
          have hsub : Prod.mk x ⁻¹' S2 ⊆ Set.Ioo (-s) s := fun y hy => by
            have hy1 : x ^ 2 + y ^ 2 < s ^ 2 := hy.1
            exact ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x]⟩
          exact le_trans (measure_mono hsub) (by rw [Real.volume_Ioo]; exact le_of_eq (by congr 1; ring))
        have hzero : ∀ x : ℝ, x ∉ Set.Icc (-s) s → volume (Prod.mk x ⁻¹' S2) = 0 := fun x hx => by
          have hemp : Prod.mk x ⁻¹' S2 = ∅ := by
            ext y; simp only [Set.mem_preimage, S2, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
            intro h
            have h1 : x ^ 2 < s ^ 2 := by linarith [h.1, sq_nonneg y]
            exact hx ⟨by nlinarith, by nlinarith⟩
          rw [hemp, measure_empty]
        have hInt : Integrable (fun x : ℝ => (volume (Prod.mk x ⁻¹' S2)).toReal) volume := by
          have hmeas : AEStronglyMeasurable (fun x : ℝ => (volume (Prod.mk x ⁻¹' S2)).toReal) volume :=
            (Measurable.ennreal_toReal (measurable_measure_prodMk_left hS2_meas)).aestronglyMeasurable
          refine ((integrable_indicator_iff (measurableSet_Icc (a := -s) (b := s))).mpr
            (integrableOn_const (μ := (volume : Measure ℝ))
              (hs := (isCompact_Icc (a := -s) (b := s)).measure_lt_top.ne) (C := 2 * s))).mono' hmeas
            (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          by_cases hx : x ∈ Set.Icc (-s) s
          · rw [Set.indicator_of_mem hx]
            exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hfin x))
          · rw [Set.indicator_of_notMem hx, hzero x hx, ENNReal.toReal_zero]
        have hlt_top : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S2) ≠ ⊤ := fun x =>
          lt_of_le_of_lt (hfin x) ENNReal.ofReal_lt_top |>.ne
        have hl_eq : (∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' S2) ∂volume) =
            ∫⁻ x : ℝ, ENNReal.ofReal (volume (Prod.mk x ⁻¹' S2)).toReal ∂volume :=
          lintegral_congr fun x => (ENNReal.ofReal_toReal (hlt_top x)).symm
        rw [hl_eq, ← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
        rfl
      rw [hvol_S2]
      -- Identify the slice length `volume.real {y | (x, y) ∈ S2}` on `Ioo (d - t) a` and `Ioo a s`!
      have hslice : ∀ x : ℝ,
          volume.real {y : ℝ | (x, y) ∈ S2} =
            (Set.Ioc (d - t) a).indicator (fun x => 2 * Real.sqrt (t ^ 2 - (x - d) ^ 2)) x +
            (Set.Ioc a s).indicator (fun x => 2 * Real.sqrt (s ^ 2 - x ^ 2)) x := fun x => by
        by_cases hx1 : d - t < x ∧ x ≤ a
        · rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem (by rintro ⟨h, _⟩; linarith), add_zero]
          have hset : {y : ℝ | (x, y) ∈ S2} =
              Set.Ioo (-Real.sqrt (t ^ 2 - (x - d) ^ 2)) (Real.sqrt (t ^ 2 - (x - d) ^ 2)) := by
            ext y; simp only [S2, Set.mem_setOf_eq, Set.mem_Ioo]
            have hcomp : t ^ 2 - (x - d) ^ 2 ≤ s ^ 2 - x ^ 2 := by
              have : (s ^ 2 - x ^ 2) - (t ^ 2 - (x - d) ^ 2) = 2 * d * (a - x) := by
                rw [ha_def]; field_simp [hd_pos.ne']; ring
              nlinarith [hx1.2, hd_pos]
            have hq : 0 ≤ t ^ 2 - (x - d) ^ 2 := by
              have hx_lt : x < d + t := by linarith [hb_bounds.1, hab_sum, hx1.2]
              nlinarith [hx1.1, hx_lt]
            constructor
            · rintro ⟨_, h2⟩
              have hy2 : y ^ 2 < (Real.sqrt (t ^ 2 - (x - d) ^ 2)) ^ 2 := by rw [Real.sq_sqrt hq]; linarith
              exact ⟨by nlinarith [Real.sqrt_nonneg (t ^ 2 - (x - d) ^ 2)],
                     by nlinarith [Real.sqrt_nonneg (t ^ 2 - (x - d) ^ 2)]⟩
            · rintro ⟨hlo, hhi⟩
              have hy2 : y ^ 2 < t ^ 2 - (x - d) ^ 2 := by
                have : y ^ 2 < (Real.sqrt (t ^ 2 - (x - d) ^ 2)) ^ 2 := by nlinarith
                rwa [Real.sq_sqrt hq] at this
              exact ⟨by linarith, by linarith⟩
          rw [hset, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (t ^ 2 - (x - d) ^ 2)])]
          ring
        · by_cases hx2 : a < x ∧ x ≤ s
          · rw [Set.indicator_of_notMem (by rintro ⟨_, h⟩; linarith), Set.indicator_of_mem hx2, zero_add]
            have hset : {y : ℝ | (x, y) ∈ S2} =
                Set.Ioo (-Real.sqrt (s ^ 2 - x ^ 2)) (Real.sqrt (s ^ 2 - x ^ 2)) := by
              ext y; simp only [S2, Set.mem_setOf_eq, Set.mem_Ioo]
              have hcomp : s ^ 2 - x ^ 2 ≤ t ^ 2 - (x - d) ^ 2 := by
                have : (t ^ 2 - (x - d) ^ 2) - (s ^ 2 - x ^ 2) = 2 * d * (x - a) := by
                  rw [ha_def]; field_simp [hd_pos.ne']; ring
                nlinarith [hx2.1, hd_pos]
              have hq : 0 ≤ s ^ 2 - x ^ 2 := by
                have hx_lo : -s < x := lt_trans ha_bounds.1 hx2.1
                nlinarith [hx_lo, hx2.2]
              constructor
              · rintro ⟨h1, _⟩
                have hy2 : y ^ 2 < (Real.sqrt (s ^ 2 - x ^ 2)) ^ 2 := by rw [Real.sq_sqrt hq]; linarith
                exact ⟨by nlinarith [Real.sqrt_nonneg (s ^ 2 - x ^ 2)],
                       by nlinarith [Real.sqrt_nonneg (s ^ 2 - x ^ 2)]⟩
              · rintro ⟨hlo, hhi⟩
                have hy2 : y ^ 2 < s ^ 2 - x ^ 2 := by
                  have : y ^ 2 < (Real.sqrt (s ^ 2 - x ^ 2)) ^ 2 := by nlinarith
                  rwa [Real.sq_sqrt hq] at this
                exact ⟨by linarith, by linarith⟩
            rw [hset, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg (s ^ 2 - x ^ 2)])]
            ring
          · rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx2, add_zero]
            have hemp : {y : ℝ | (x, y) ∈ S2} = ∅ := by
              ext y; simp only [S2, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
              rintro ⟨h1, h2⟩
              have hx_s : x < s := by nlinarith [sq_nonneg y, hs]
              have hx_dt : d - t < x := by nlinarith [sq_nonneg y, ht]
              by_cases hle : x ≤ a
              · exact hx1 ⟨hx_dt, hle⟩
              · exact hx2 ⟨lt_of_not_ge hle, hx_s.le⟩
            rw [hemp, Measure.real_def, measure_empty, ENNReal.toReal_zero]
      simp_rw [hslice]
      have hint1 : Integrable ((Set.Ioc (d - t) a).indicator (fun x => 2 * Real.sqrt (t ^ 2 - (x - d) ^ 2))) volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr
          ((by fun_prop : Continuous fun x : ℝ => 2 * Real.sqrt (t ^ 2 - (x - d) ^ 2)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      have hint2 : Integrable ((Set.Ioc a s).indicator (fun x => 2 * Real.sqrt (s ^ 2 - x ^ 2))) volume :=
        (integrable_indicator_iff measurableSet_Ioc).mpr
          ((by fun_prop : Continuous fun x : ℝ => 2 * Real.sqrt (s ^ 2 - x ^ 2)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      rw [integral_add hint1 hint2, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hb_bounds.2, hab_sum] : d - t ≤ a),
        ← intervalIntegral.integral_of_le ha_bounds.2.le]
      have hI2 : ∫ x in a..s, 2 * Real.sqrt (s ^ 2 - x ^ 2) =
          s ^ 2 * Real.arccos (a / s) - a * Real.sqrt (s ^ 2 - a ^ 2) :=
        integral_two_sqrt_sub_sq hs ha_bounds.1.le ha_bounds.2.le
      have hI1 : ∫ x in (d - t)..a, 2 * Real.sqrt (t ^ 2 - (x - d) ^ 2) =
          t ^ 2 * Real.arccos (b / t) - b * Real.sqrt (t ^ 2 - b ^ 2) := by
        have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ => 2 * Real.sqrt (t ^ 2 - u ^ 2)) d
          (a := d - t) (b := a)
        have hrew : (fun x : ℝ => 2 * Real.sqrt (t ^ 2 - (x - d) ^ 2)) =
            fun x : ℝ => 2 * Real.sqrt (t ^ 2 - (d - x) ^ 2) := funext fun x => by congr 2; ring
        rw [hrew, hcomp, show d - a = b by linarith, show d - (d - t) = t by ring]
        exact integral_two_sqrt_sub_sq ht hb_bounds.1.le hb_bounds.2.le
      rw [hI1, hI2, ← hsq_ab]
      calc (t ^ 2 * Real.arccos (b / t) - b * Real.sqrt (s ^ 2 - a ^ 2)) +
            (s ^ 2 * Real.arccos (a / s) - a * Real.sqrt (s ^ 2 - a ^ 2))
          = s ^ 2 * Real.arccos (a / s) + t ^ 2 * Real.arccos (b / t) - (a + b) * Real.sqrt (s ^ 2 - a ^ 2) := by ring
        _ = s ^ 2 * Real.arccos (a / s) + t ^ 2 * Real.arccos (b / t) - d * Real.sqrt (s ^ 2 - a ^ 2) := by rw [hab_sum]

/-- Upper bound for smooth convolution by `diskOverlap`:
if `0 ≤ χ₁ ≤ 1` is supported in `B_s(0)` and `0 ≤ χ₂ ≤ 1` is supported in `B_t(0)`, then
`∫ u, χ₁ u * χ₂ (u - ξ) ≤ diskOverlap s t ‖ξ‖`. -/
theorem conv_le_diskOverlap {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {χ₁ χ₂ : E2 → ℝ}
    (hχ₁_cont : Continuous χ₁) (hχ₁_supp : HasCompactSupport χ₁)
    (hχ₁_ball : tsupport χ₁ ⊆ Metric.ball (0 : E2) s) (hχ₁_bd : ∀ u, 0 ≤ χ₁ u ∧ χ₁ u ≤ 1)
    (hχ₂_cont : Continuous χ₂) (hχ₂_supp : HasCompactSupport χ₂)
    (hχ₂_ball : tsupport χ₂ ⊆ Metric.ball (0 : E2) t) (hχ₂_bd : ∀ u, 0 ≤ χ₂ u ∧ χ₂ u ≤ 1)
    (ξ : E2) :
    (∫ u : E2, χ₁ u * χ₂ (u - ξ)) ≤ diskOverlap s t ‖ξ‖ := by
  rw [← volume_ball_inter_ball_eq_diskOverlap hs ht ξ]
  have hmeas : MeasurableSet (Metric.ball (0 : E2) s ∩ Metric.ball ξ t) :=
    (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet
  have hfin : volume (Metric.ball (0 : E2) s ∩ Metric.ball ξ t) ≠ ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_ball_lt_top |>.ne
  have hvol_eq : volume.real (Metric.ball (0 : E2) s ∩ Metric.ball ξ t) =
      ∫ u : E2, (Metric.ball (0 : E2) s ∩ Metric.ball ξ t).indicator (fun _ => (1 : ℝ)) u := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [hvol_eq]
  refine integral_mono
    ((hχ₁_cont.mul (hχ₂_cont.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      hχ₁_supp.mul_right)
    ((integrable_indicator_iff hmeas).mpr (integrableOn_const (μ := (volume : Measure E2)) (hs := hfin)))
    fun u => ?_
  by_cases hu : u ∈ Metric.ball (0 : E2) s ∩ Metric.ball ξ t
  · rw [Set.indicator_of_mem hu]
    nlinarith [(hχ₁_bd u).1, (hχ₁_bd u).2, (hχ₂_bd (u - ξ)).1, (hχ₂_bd (u - ξ)).2]
  · rw [Set.indicator_of_notMem hu]
    by_cases h1 : u ∈ Metric.ball (0 : E2) s
    · have h2 : u ∉ Metric.ball ξ t := fun hm => hu ⟨h1, hm⟩
      have hnot : u - ξ ∉ tsupport χ₂ := fun hm =>
        h2 (by simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right] using hχ₂_ball hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    · have hnot : u ∉ tsupport χ₁ := fun hm => h1 (hχ₁_ball hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

/-- `ξ ↦ diskOverlap s t ‖ξ‖` is nonnegative, bounded, supported in `closedBall 0 (s + t)`,
and integrable for any Radon measure (`IsFiniteMeasureOnCompacts η`). -/
theorem diskOverlap_nonneg (s t d : ℝ) : 0 ≤ diskOverlap s t d := by
  by_cases hst : 0 < s ∧ 0 < t
  · by_cases hd : 0 ≤ d
    · let ξ : E2 := WithLp.toLp 2 ![d, 0]
      have hξ : ‖ξ‖ = d := by
        have hsq : ‖ξ‖ ^ 2 = d ^ 2 := by
          simp [ξ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg ξ, hd]
      rw [← hξ, ← volume_ball_inter_ball_eq_diskOverlap hst.1 hst.2 ξ]
      exact ENNReal.toReal_nonneg
    · push Not at hd
      unfold diskOverlap
      split_ifs with h1 h2
      · exact le_rfl
      · positivity
      · exfalso
        have : |s - t| ≥ 0 := abs_nonneg _
        linarith
  · unfold diskOverlap
    have h1 : s ≤ 0 ∨ t ≤ 0 ∨ s + t ≤ d := by
      by_cases hs : s ≤ 0
      · exact Or.inl hs
      · push Not at hs
        have ht : t ≤ 0 := by
          by_contra h; push Not at h; exact hst ⟨hs, h⟩
        exact Or.inr (Or.inl ht)
    rw [if_pos h1]

theorem integrable_diskOverlap {s t : ℝ} (η : Measure E2) [IsFiniteMeasureOnCompacts η] :
    Integrable (fun ξ : E2 => diskOverlap s t ‖ξ‖) η := by
  by_cases hst : 0 < s ∧ 0 < t
  · have hmeas : Measurable (fun ξ : E2 => diskOverlap s t ‖ξ‖) := by
      have h1 : Measurable (fun d : ℝ => diskOverlap s t d) := by
        have hrew : (fun d : ℝ => diskOverlap s t d) = fun d =>
            if s + t ≤ d then (0 : ℝ)
            else if d ≤ |s - t| then Real.pi * (min s t) ^ 2
            else
              let a := (d ^ 2 + s ^ 2 - t ^ 2) / (2 * d)
              let b := (d ^ 2 + t ^ 2 - s ^ 2) / (2 * d)
              let c := Real.sqrt (s ^ 2 - a ^ 2)
              s ^ 2 * Real.arccos (a / s) + t ^ 2 * Real.arccos (b / t) - d * c := by
          funext d; unfold diskOverlap
          have hs0 : ¬ s ≤ 0 := not_le.mpr hst.1
          have ht0 : ¬ t ≤ 0 := not_le.mpr hst.2
          simp [hs0, ht0]
        rw [hrew]
        refine Measurable.ite (measurableSet_Ici (a := s + t)) measurable_const
          (Measurable.ite (measurableSet_Iic (a := |s - t|)) measurable_const (by fun_prop))
      exact h1.comp continuous_norm.measurable
    set B : ℝ := Real.pi * s ^ 2
    have hbd : ∀ ξ : E2, ‖diskOverlap s t ‖ξ‖‖ ≤ (Metric.closedBall (0 : E2) (s + t)).indicator (fun _ => B) ξ := fun ξ => by
      rw [Real.norm_of_nonneg (diskOverlap_nonneg s t ‖ξ‖)]
      by_cases hmem : ξ ∈ Metric.closedBall (0 : E2) (s + t)
      · rw [Set.indicator_of_mem hmem, ← volume_ball_inter_ball_eq_diskOverlap hst.1 hst.2 ξ]
        have hvol_s : volume.real (Metric.ball (0 : E2) s) = B := by
          rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin]
          have hG2 : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
          rw [hG2, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hst.1.le, ENNReal.toReal_ofReal Real.pi_pos.le]
          simp [B]; ring
        rw [← hvol_s]
        exact measureReal_mono Set.inter_subset_left (measure_ball_lt_top.ne)
      · rw [Set.indicator_of_notMem hmem]
        have hgt : s + t < ‖ξ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
        unfold diskOverlap
        rw [if_pos (Or.inr (Or.inr hgt.le))]
    exact ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (integrableOn_const (μ := η) (hs := (isCompact_closedBall (0 : E2) (s + t)).measure_lt_top.ne) (C := B))).mono'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  · have hzero : (fun ξ : E2 => diskOverlap s t ‖ξ‖) = fun _ => (0 : ℝ) := by
      funext ξ; unfold diskOverlap
      have h1 : s ≤ 0 ∨ t ≤ 0 ∨ s + t ≤ ‖ξ‖ := by
        by_cases hs : s ≤ 0
        · exact Or.inl hs
        · push Not at hs
          have ht : t ≤ 0 := by by_contra h; push Not at h; exact hst ⟨hs, h⟩
          exact Or.inr (Or.inl ht)
      rw [if_pos h1]
    rw [hzero]; exact integrable_zero _ _ _

/-! ## 8. Smooth Urysohn bump, cross-correlation, joint Bessel & marked gap persistence -/

/-- Smooth Urysohn bump: for any compact `K` contained in an open set `U ⊆ E2`, there exists
a smooth `χ : E2 → ℝ` with `0 ≤ χ ≤ 1`, `HasCompactSupport χ`, `tsupport χ ⊆ U`, and
`∀ x ∈ K, χ x = 1`. -/
theorem exists_smooth_bump_of_compact_subset_open {K U : Set E2}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E2 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ K, χ x = 1) := by
  have hcov : ∀ x : E2, ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.closedBall x (2 * r) ⊆ U) := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      refine ⟨δ / 3, by linarith, fun _ y hy => hsub ?_⟩
      rw [Metric.mem_closedBall] at hy; rw [Metric.mem_ball]; linarith
    · exact ⟨1, zero_lt_one, fun h => (hx h).elim⟩
  choose r hr_pos hr_sub using hcov
  -- Open cover `{ball x (r x) | x ∈ K}` of compact `K`:
  obtain ⟨t, htK, ht_fin, hK_sub⟩ := hK.elim_finite_subcover_image
    (fun (x : E2) (_ : x ∈ K) => Metric.isOpen_ball (x := x) (ε := r x))
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (hr_pos x)))
  let F : Finset E2 := ht_fin.toFinset
  let ψB : ∀ x : E2, ContDiffBump x := fun x =>
    ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let ψ : E2 → E2 → ℝ := fun x => ψB x
  let χ : E2 → ℝ := fun y => 1 - ∏ x ∈ F, (1 - ψ x y)
  have hψ_smooth : ∀ x, ContDiff ℝ ∞ (ψ x) := fun x => (ψB x).contDiff
  have hψ_bd : ∀ x y, 0 ≤ ψ x y ∧ ψ x y ≤ 1 := fun x y => ⟨(ψB x).nonneg, (ψB x).le_one⟩
  have hψ_one : ∀ x y, y ∈ Metric.ball x (r x) → ψ x y = 1 :=
    fun x y hy => (ψB x).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hψ_zero : ∀ x y, y ∉ Metric.closedBall x (2 * r x) → ψ x y = 0 :=
    fun x y hy => (ψB x).zero_of_le_dist (by
      rw [Metric.mem_closedBall] at hy; push Not at hy; exact hy.le)
  let K' : Set E2 := ⋃ x ∈ F, Metric.closedBall x (2 * r x)
  have hK'_comp : IsCompact K' :=
    F.finite_toSet.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hK'_sub : K' ⊆ U := Set.iUnion₂_subset fun x hx =>
    hr_sub x (htK ((Set.Finite.mem_toFinset ht_fin).mp hx))
  have hχ_zero : ∀ y ∉ K', χ y = 0 := fun y hy => by
    dsimp [χ]
    have hprod : ∏ x ∈ F, (1 - ψ x y) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hnot : y ∉ Metric.closedBall x (2 * r x) := fun hm =>
        hy (Set.mem_biUnion hx hm)
      rw [hψ_zero x y hnot, sub_zero]
    rw [hprod, sub_self]
  refine ⟨χ, ?_, HasCompactSupport.intro hK'_comp hχ_zero,
    (closure_minimal (fun y hy => by by_contra hnot; exact hy (hχ_zero y hnot)) hK'_comp.isClosed).trans hK'_sub,
    fun y => ?_, fun y hy => ?_⟩
  · refine contDiff_const.sub ?_
    induction F using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
        have hrew : (fun y : E2 => ∏ x ∈ insert a s, (1 - ψ x y)) =
            fun y : E2 => (1 - ψ a y) * ∏ x ∈ s, (1 - ψ x y) := by
          funext y; exact Finset.prod_insert ha
        rw [hrew]; exact (contDiff_const.sub (hψ_smooth a)).mul ih
  · have hprod_bd : 0 ≤ ∏ x ∈ F, (1 - ψ x y) ∧ ∏ x ∈ F, (1 - ψ x y) ≤ 1 := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have h0 : 0 ≤ 1 - ψ a y := by linarith [(hψ_bd a y).2]
          have h1 : 1 - ψ a y ≤ 1 := by linarith [(hψ_bd a y).1]
          exact ⟨mul_nonneg h0 ih.1, by nlinarith [ih.1, ih.2]⟩
    exact ⟨by linarith [hprod_bd.2], by linarith [hprod_bd.1]⟩
  · have hmem := hK_sub hy
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨x, hxt, hyx⟩ := hmem
    dsimp [χ]
    have hprod0 : ∏ z ∈ F, (1 - ψ z y) = 0 :=
      Finset.prod_eq_zero ((Set.Finite.mem_toFinset ht_fin).mpr hxt) (by rw [hψ_one x y hyx, sub_self])
    rw [hprod0, sub_zero]

/-- If `E ⊆ E2` is open and every pair of points in `E` has distance `≤ 1`, then every pair
in `E` has strict distance `< 1`. -/
theorem open_diam_le_one_lt {E : Set E2} (hE : IsOpen E)
    (hdiam : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1)
    {x y : E2} (hx : x ∈ E) (hy : y ∈ E) : ‖x - y‖ < 1 := by
  by_contra hge
  push Not at hge
  have hnorm1 : ‖x - y‖ = 1 := le_antisymm (hdiam x hx y hy) hge
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hE x hx
  let x' : E2 := x + (δ / 2) • (x - y)
  have hx' : x' ∈ E := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have : x' - x = (δ / 2) • (x - y) := by dsimp [x']; abel
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), hnorm1, mul_one]
    linarith)
  have hgt : 1 < ‖x' - y‖ := by
    have : x' - y = (1 + δ / 2) • (x - y) := by dsimp [x']; module
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), hnorm1, mul_one]
    linarith
  linarith [hdiam x' hx' y hy]

/-- Cross-correlation of two compactly supported Schwartz functions `φ₁, φ₂ : 𝓢(E2, ℂ)`:
if `∀ x ∈ tsupport φ₁, ∀ y ∈ tsupport φ₂, ‖x - y‖ < R` (`R > 0`), there exists `h : 𝓢(E2, ℂ)` with
`HasCompactSupport h`, `tsupport h ⊆ Metric.ball 0 R`, and `∀ y, (𝓕 h) y = (𝓕 φ₁) y * star ((𝓕 φ₂) y)`. -/
theorem exists_complex_crosscorr_E2 (φ₁ φ₂ : 𝓢(E2, ℂ))
    (hφ₁_supp : HasCompactSupport φ₁) (hφ₂_supp : HasCompactSupport φ₂)
    {R : ℝ} (hR : 0 < R)
    (hdist : ∀ x ∈ tsupport φ₁, ∀ y ∈ tsupport φ₂, ‖x - y‖ < R) :
    ∃ h : 𝓢(E2, ℂ),
      HasCompactSupport h ∧
      tsupport h ⊆ Metric.ball (0 : E2) R ∧
      (∀ y : E2, (𝓕 h) y = (𝓕 φ₁) y * starRingEnd ℂ ((𝓕 φ₂) y)) ∧
      h 0 = ∫ ξ : E2, φ₁ ξ * starRingEnd ℂ (φ₂ ξ) := by
  let Fφ₁ : 𝓢(E2, ℂ) := 𝓕 φ₁
  let Fφ₂ : 𝓢(E2, ℂ) := 𝓕 φ₂
  let Fφ₂_conj : 𝓢(E2, ℂ) :=
    SchwartzMap.mk (fun y => starRingEnd ℂ (Fφ₂ y))
      (Complex.conjCLE.contDiff.comp Fφ₂.smooth')
      (by
        intro k n
        obtain ⟨C, hC⟩ := Fφ₂.decay' k n
        refine ⟨C, fun y => ?_⟩
        have hcomp : (fun z : E2 => starRingEnd ℂ (Fφ₂ z)) =
            Complex.conjCLE.toContinuousLinearMap ∘ (Fφ₂ : E2 → ℂ) := rfl
        have hsm : ContDiff ℝ ∞ (Fφ₂ : E2 → ℂ) := Fφ₂.smooth'
        rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_left Complex.conjCLE.toContinuousLinearMap
          hsm.contDiffAt (by exact_mod_cast le_top)]
        have h1 := ContinuousLinearMap.norm_compContinuousMultilinearMap_le
          Complex.conjCLE.toContinuousLinearMap (iteratedFDeriv ℝ n (Fφ₂ : E2 → ℂ) y)
        have hcn : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [Complex.conjCLE]
        calc ‖y‖ ^ k * ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
                (iteratedFDeriv ℝ n (Fφ₂ : E2 → ℂ) y)‖
            ≤ ‖y‖ ^ k * (1 * ‖iteratedFDeriv ℝ n (Fφ₂ : E2 → ℂ) y‖) :=
              mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_right hcn (norm_nonneg _))) (by positivity)
          _ = ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (Fφ₂ : E2 → ℂ) y‖ := by ring
          _ ≤ C := hC y)
  let q : 𝓢(E2, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) Fφ₁ Fφ₂_conj
  have hq_apply : ∀ y : E2, q y = (𝓕 φ₁) y * starRingEnd ℂ ((𝓕 φ₂) y) := fun _ => rfl
  let h : 𝓢(E2, ℂ) := 𝓕⁻ q
  have hFh : ∀ y : E2, (𝓕 h) y = (𝓕 φ₁) y * starRingEnd ℂ ((𝓕 φ₂) y) := fun y => by
    dsimp [h]; rw [FourierTransform.fourier_fourierInv_eq]; exact hq_apply y
  let conv : E2 → ℂ := fun ξ => ∫ η : E2, φ₁ (ξ + η) * starRingEnd ℂ (φ₂ η)
  -- Compact set `K := {x - y | x ∈ tsupport φ₁, y ∈ tsupport φ₂} ⊆ Metric.ball 0 R`
  let K : Set E2 := (fun p : E2 × E2 => p.1 - p.2) '' (tsupport φ₁ ×ˢ tsupport φ₂)
  have hK_comp : IsCompact K :=
    (hφ₁_supp.isCompact.prod hφ₂_supp.isCompact).image (continuous_fst.sub continuous_snd)
  have hK_sub : K ⊆ Metric.ball (0 : E2) R := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right] using hdist x hx y hy
  have hconv_zero : ∀ ξ : E2, ξ ∉ K → conv ξ = 0 := fun ξ hξ => by
    dsimp [conv]
    have h0 : ∀ η : E2, φ₁ (ξ + η) * starRingEnd ℂ (φ₂ η) = 0 := fun η => by
      by_cases hη : η ∈ tsupport φ₂
      · by_cases h1 : ξ + η ∈ tsupport φ₁
        · exfalso; exact hξ ⟨(ξ + η, η), ⟨h1, hη⟩, add_sub_cancel_right ξ η⟩
        · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hη, map_zero, mul_zero]
    simp_rw [h0]; exact integral_zero _ _
  have hconv_cont : Continuous conv := by
    obtain ⟨M₁, hM₁⟩ := hφ₁_supp.isCompact.exists_bound_of_continuousOn φ₁.continuous.continuousOn
    have hdom : Integrable (fun η : E2 => max 0 M₁ * ‖φ₂ η‖) volume :=
      (φ₂.continuous.norm.integrable_of_hasCompactSupport (hφ₂_supp.comp_left norm_zero)).const_mul _
    refine continuous_of_dominated (bound := fun η => max 0 M₁ * ‖φ₂ η‖)
      (fun ξ => ((φ₁.continuous.comp (continuous_const.add continuous_id)).mul
        (Complex.continuous_conj.comp φ₂.continuous)).aestronglyMeasurable)
      (fun ξ => Filter.Eventually.of_forall fun η => ?_) hdom
      (Filter.Eventually.of_forall fun η =>
        (φ₁.continuous.comp (continuous_id.add continuous_const)).mul continuous_const)
    rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hm : ξ + η ∈ tsupport φ₁
    · exact le_trans (hM₁ _ hm) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_left _ _
  have hconv_cs : HasCompactSupport conv := HasCompactSupport.intro hK_comp hconv_zero
  have hconv_int : Integrable conv volume := hconv_cont.integrable_of_hasCompactSupport hconv_cs
  have hF_conv : 𝓕 conv = (q : E2 → ℂ) := by
    funext y
    rw [Real.fourier_eq']
    have hmul : ∀ ξ : E2, Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • conv ξ =
        ∫ η : E2, Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ₁ (ξ + η) * starRingEnd ℂ (φ₂ η) := fun ξ => by
      dsimp [conv]; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)
    simp_rw [hmul]
    let H : E2 × E2 → ℂ := fun p =>
      Complex.exp (((-2 * Real.pi * ⟪p.1, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        φ₁ (p.1 + p.2) * starRingEnd ℂ (φ₂ p.2)
    have hH_int : Integrable H (volume.prod volume) := by
      have hH_cont : Continuous H :=
        ((Continuous.cexp (by fun_prop)).mul
          (φ₁.continuous.comp (continuous_fst.add continuous_snd))).mul
          (Complex.continuous_conj.comp (φ₂.continuous.comp continuous_snd))
      have hH_supp : HasCompactSupport H :=
        HasCompactSupport.intro (hK_comp.prod hφ₂_supp.isCompact) fun ⟨ξ, η⟩ hmem => by
          dsimp [H]
          by_cases hη : η ∈ tsupport φ₂
          · have hξ : ξ ∉ K := fun hm => hmem ⟨hm, hη⟩
            have h1 : ξ + η ∉ tsupport φ₁ := fun hm => hξ ⟨(ξ + η, η), ⟨hm, hη⟩, add_sub_cancel_right ξ η⟩
            rw [image_eq_zero_of_notMem_tsupport h1, mul_zero, zero_mul]
          · rw [image_eq_zero_of_notMem_tsupport hη, map_zero, mul_zero]
      exact hH_cont.integrable_of_hasCompactSupport hH_supp
    rw [integral_integral_swap hH_int]
    have hinner : ∀ η : E2,
        (∫ ξ : E2, Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ₁ (ξ + η) * starRingEnd ℂ (φ₂ η)) =
        (starRingEnd ℂ (Complex.exp (((-2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ₂ η)) *
          (𝓕 φ₁) y := by
      intro η
      have hshift := integral_add_right_eq_self (μ := (volume : Measure E2))
        (fun u : E2 => Complex.exp (((-2 * Real.pi * ⟪u - η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ₁ u * starRingEnd ℂ (φ₂ η)) η
      have hrew : (fun ξ : E2 => Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ₁ (ξ + η) * starRingEnd ℂ (φ₂ η)) =
          fun ξ : E2 => Complex.exp (((-2 * Real.pi * ⟪ξ + η - η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          φ₁ (ξ + η) * starRingEnd ℂ (φ₂ η) := by
        funext ξ; rw [add_sub_cancel_right]
      rw [hrew, hshift, SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, inner_sub_left]
      have hcexp : (starRingEnd ℂ) (((-2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hcexp]
      have hexp : ((-2 * Real.pi * (⟪u, y⟫_ℝ - ⟪η, y⟫_ℝ) : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I +
          ((-2 * Real.pi * ⟪u, y⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_add]; ring
    simp_rw [hinner]
    rw [integral_mul_const, integral_conj, ← Real.fourier_eq', ← SchwartzMap.fourier_coe,
      hq_apply y, mul_comm]
  have hh_eq : ∀ ξ : E2, h ξ = conv ξ := fun ξ => by
    have h1 := congrFun (hconv_cont.fourierInv_fourier_eq hconv_int (by rw [hF_conv]; exact q.integrable)) ξ
    rw [hF_conv] at h1; dsimp [h]; rw [SchwartzMap.fourierInv_coe]; exact h1
  refine ⟨h, HasCompactSupport.intro hK_comp fun ξ hξ => by rw [hh_eq ξ]; exact hconv_zero ξ hξ,
    (closure_minimal (fun ξ hξ => by by_contra hnot; exact hξ (by rw [hh_eq ξ]; exact hconv_zero ξ hnot))
      hK_comp.isClosed).trans hK_sub, hFh, ?_⟩
  rw [hh_eq 0]; dsimp [conv]; simp only [zero_add]

/-- Sampling isometry on any open set `E` of diameter `≤ 1`: for `φ : 𝓢(E2, ℂ)` with compact
support in `E`, `∑' l, ω_l * ‖(𝓕 φ)(p_l)‖² = ∫ ‖φ‖²`. -/
theorem half_disk_sampling_isometry_diam {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    (φ : 𝓢(E2, ℂ)) (hφ_supp : HasCompactSupport φ)
    {E : Set E2} (hE : IsOpen E) (hdiam : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1)
    (hφ_E : tsupport φ ⊆ E) :
    HasSum (fun l : D.Layer => layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2)
      (∫ ξ : E2, ‖φ ξ‖ ^ 2) := by
  obtain ⟨h, hh_supp, hh_ball, hh_F, hh_0⟩ := exists_complex_crosscorr_E2 φ φ hφ_supp hφ_supp
    zero_lt_one (fun x hx y hy => open_diam_le_one_lt hE hdiam (hφ_E hx) (hφ_E hy))
  have hsum := td.unweighted_gap h hh_supp hh_ball
  have hre := Complex.reCLM.hasSum hsum
  have h0_eq : h 0 = ((∫ ξ : E2, ‖φ ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hh_0]
    have hrew : (fun ξ : E2 => φ ξ * starRingEnd ℂ (φ ξ)) = fun ξ : E2 => ((‖φ ξ‖ ^ 2 : ℝ) : ℂ) := by
      funext ξ; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hrew]
    have hcs2 : HasCompactSupport (fun ξ : E2 => ‖φ ξ‖ ^ 2) :=
      hφ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
    exact (Complex.ofRealCLM.integral_comp_comm ((φ.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs2))
  rw [h0_eq, Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun l => ?_
  rw [hh_F, Complex.reCLM_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : ((layerWeight D l : ℂ) * ((‖(𝓕 φ) (D.transverse l)‖ ^ 2 : ℝ) : ℂ)) =
      ((layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

/-- Single-set Bessel bound on any open set `E` of diameter `≤ 1`. -/
theorem half_disk_bessel_smooth_diam {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    (F : Finset D.Layer) (v : D.Layer → ℂ)
    {E : Set E2} (hE : IsOpen E) (hdiam : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1)
    (χ : E2 → ℝ) (hχ_supp : HasCompactSupport χ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_E : tsupport χ ⊆ E) (hχ_bd : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) :
    (∫ ξ : E2, χ ξ * ‖∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      ∑ l ∈ F, ‖v l‖ ^ 2 := by
  let g : E2 → ℂ := fun ξ => ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
    Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hg_smooth : ContDiff ℝ ∞ g := by
    refine ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.cexp ?_)
    have hlin : ContDiff ℝ ∞ (fun ξ : E2 => -2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ) :=
      contDiff_const.mul ((innerSL ℝ (D.transverse l)).contDiff)
    exact (Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const
  let φ : 𝓢(E2, ℂ) :=
    (HasCompactSupport.mul_right (hχ_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp hχ_smooth).mul (Complex.conjCLE.contDiff.comp hg_smooth))
  have hφ_apply : ∀ ξ : E2, φ ξ = ((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ) := fun _ => rfl
  have hφ_supp : HasCompactSupport φ := HasCompactSupport.mul_right (hχ_supp.comp_left Complex.ofReal_zero)
  have hφ_E : tsupport φ ⊆ E := fun ξ hξ =>
    hχ_E (tsupport_comp_subset Complex.ofReal_zero χ (tsupport_mul_subset_left hξ))
  have hI_eq : ((∫ ξ : E2, χ ξ * ‖g ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l * (𝓕 φ) (D.transverse l) := by
    have hterm : ∀ l ∈ F,
        ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l * (𝓕 φ) (D.transverse l) =
          ∫ ξ : E2, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ξ := by
      intro l _
      rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [smul_eq_mul, real_inner_comm]; ring
    rw [Finset.sum_congr rfl hterm, ← integral_sum_finset]
    · have hint_eq : (fun ξ : E2 => ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ξ) =
          fun ξ : E2 => ((χ ξ * ‖g ξ‖ ^ 2 : ℝ) : ℂ) := by
        funext ξ
        rw [← Finset.sum_mul, hφ_apply]
        have h1 : g ξ * (((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)) =
            ((χ ξ : ℝ) : ℂ) * (g ξ * starRingEnd ℂ (g ξ)) := by ring
        change g ξ * (((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)) = _
        rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hint_eq]
      have hint_r : Integrable (fun ξ : E2 => χ ξ * ‖g ξ‖ ^ 2) volume :=
        ((hχ_smooth.continuous.mul (hg_smooth.continuous.norm.pow 2)).integrable_of_hasCompactSupport
          hχ_supp.mul_right)
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_r).symm
    · intro l _
      exact (((continuous_const.mul (Continuous.cexp (by fun_prop))).mul φ.continuous).integrable_of_hasCompactSupport
        hφ_supp.mul_left)
  set I : ℝ := ∫ ξ : E2, χ ξ * ‖g ξ‖ ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun ξ => mul_nonneg (hχ_bd ξ).1 (sq_nonneg _)
  have hisom := half_disk_sampling_isometry_diam td φ hφ_supp hE hdiam hφ_E
  obtain ⟨W, hW⟩ := td.weight_bounds
  have hF_le_int : ∑ l ∈ F, layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2 ≤ ∫ ξ : E2, ‖φ ξ‖ ^ 2 :=
    sum_le_hasSum F (fun l _ => mul_nonneg (by linarith [(hW l).1]) (sq_nonneg _)) hisom
  have hint_φ_le : (∫ ξ : E2, ‖φ ξ‖ ^ 2) ≤ I := by
    have hcs2 : HasCompactSupport (fun ξ : E2 => ‖φ ξ‖ ^ 2) :=
      hφ_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
    refine integral_mono
      ((φ.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs2)
      ((hχ_smooth.continuous.mul (hg_smooth.continuous.norm.pow 2)).integrable_of_hasCompactSupport hχ_supp.mul_right)
      fun ξ => ?_
    rw [hφ_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bd ξ).1, Complex.norm_conj, mul_pow]
    have h0 := (hχ_bd ξ).1; have h1 := (hχ_bd ξ).2
    exact mul_le_mul_of_nonneg_right (by nlinarith [h0, h1]) (sq_nonneg ‖g ξ‖)
  have hcs : I ^ 2 ≤ (∑ l ∈ F, ‖v l‖ ^ 2) * (∑ l ∈ F, layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2) := by
    have hnorm_I : I = ‖((I : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
    rw [hnorm_I, hI_eq]
    have htri : ‖∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l * (𝓕 φ) (D.transverse l)‖ ≤
        ∑ l ∈ F, ‖v l‖ * (Real.sqrt (layerWeight D l) * ‖(𝓕 φ) (D.transverse l)‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact le_of_eq (by ring)
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) ?_
    have hsq_eq : (∑ l ∈ F, (Real.sqrt (layerWeight D l) * ‖(𝓕 φ) (D.transverse l)‖) ^ 2) =
        ∑ l ∈ F, layerWeight D l * ‖(𝓕 φ) (D.transverse l)‖ ^ 2 :=
      Finset.sum_congr rfl fun l _ => by rw [mul_pow, Real.sq_sqrt (by linarith [(hW l).1])]
    rw [← hsq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq F (fun l => ‖v l‖)
      (fun l => Real.sqrt (layerWeight D l) * ‖(𝓕 φ) (D.transverse l)‖)
  have hI_sq : I ^ 2 ≤ (∑ l ∈ F, ‖v l‖ ^ 2) * I :=
    le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hF_le_int hint_φ_le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hI0 : I = 0
  · rw [hI0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hI_sq) (lt_of_le_of_ne hI_nn (Ne.symm hI0))

/-- Indicator-masked layer mark `1_{a ∈ DualLattice2 (D.basis l)} * layerMark D a l`. -/
def indMark {X : Config} (D : PlanarLayerDecomp X) (a : E2) (l : D.Layer) : ℂ :=
  if a ∈ DualLattice2 (D.basis l) then layerMark D a l else 0

lemma norm_layerMark {X : Config} (D : PlanarLayerDecomp X) (a : E2) (l : D.Layer) :
    ‖layerMark D a l‖ = 1 := by
  dsimp [layerMark]
  have : (2 * Real.pi * Complex.I * (⟪a, D.offset l⟫_ℝ : ℂ)) =
      (((2 * Real.pi * ⟪a, D.offset l⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_indMark_le_one {X : Config} (D : PlanarLayerDecomp X) (a : E2) (l : D.Layer) :
    ‖indMark D a l‖ ≤ 1 := by
  dsimp [indMark]; split_ifs
  · rw [norm_layerMark]
  · simp

lemma layerMark_mul_conj {X : Config} (D : PlanarLayerDecomp X) (a b : E2) (l : D.Layer) :
    layerMark D a l * starRingEnd ℂ (layerMark D b l) = layerMark D (a - b) l := by
  dsimp [layerMark]
  rw [← Complex.exp_conj, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat, ← Complex.exp_add, inner_sub_left]
  congr 1; push_cast; ring

lemma layerMark_conj {X : Config} (D : PlanarLayerDecomp X) (a : E2) (l : D.Layer) :
    starRingEnd ℂ (layerMark D a l) = layerMark D (-a) l := by
  dsimp [layerMark]
  rw [← Complex.exp_conj, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat, inner_neg_left]
  congr 1; push_cast; ring

lemma diskOverlap_comm (s t d : ℝ) : diskOverlap s t d = diskOverlap t s d := by
  unfold diskOverlap
  have h1 : (s ≤ 0 ∨ t ≤ 0 ∨ s + t ≤ d) ↔ (t ≤ 0 ∨ s ≤ 0 ∨ t + s ≤ d) := by
    rw [add_comm s t]; tauto
  have h2 : (d ≤ |s - t|) ↔ (d ≤ |t - s|) := by rw [abs_sub_comm]
  by_cases hc1 : s ≤ 0 ∨ t ≤ 0 ∨ s + t ≤ d
  · rw [if_pos hc1, if_pos (h1.mp hc1)]
  · rw [if_neg hc1, if_neg (mt h1.mpr hc1)]
    by_cases hc2 : d ≤ |s - t|
    · rw [if_pos hc2, if_pos (h2.mp hc2), min_comm]
    · rw [if_neg hc2, if_neg (mt h2.mpr hc2)]
      push Not at hc1 hc2
      have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) hc2
      have hsq : s ^ 2 - ((d ^ 2 + s ^ 2 - t ^ 2) / (2 * d)) ^ 2 =
          t ^ 2 - ((d ^ 2 + t ^ 2 - s ^ 2) / (2 * d)) ^ 2 := by
        field_simp [hd_pos.ne']; ring
      dsimp only
      rw [hsq]; ring

set_option maxHeartbeats 600000 in
/-- Joint Bessel bound for two open sets `E₁, E₂` of diameter `≤ 1` separated by `< h_a`:
if `‖m₁ l‖ ≤ 1`, `‖m₂ l‖ ≤ 1`, and `m₁ l * star (m₂ l) = indMark D a l` for all `l : D.Layer`,
then for any finite set `F` and `v : D.Layer → ℂ`:
`∫ χ₁ |∑_F √ω_l conj(m₁ l) v_l e^{-2πi ⟨p_l, ξ⟩}|² + ∫ χ₂ |∑_F √ω_l conj(m₂ l) v_l e^{-2πi ⟨p_l, ξ⟩}|² ≤ ∑_F ‖v_l‖²`. -/
theorem joint_bessel_smooth_diam {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    (F : Finset D.Layer) (v : D.Layer → ℂ)
    {m₁ m₂ : D.Layer → ℂ} (hm₁ : ∀ l, ‖m₁ l‖ ≤ 1) (hm₂ : ∀ l, ‖m₂ l‖ ≤ 1)
    {a : E2} (ha : a ≠ 0)
    (hm_prod : ∀ l : D.Layer, m₁ l * starRingEnd ℂ (m₂ l) = indMark D a l)
    {E₁ E₂ : Set E2} (hE₁ : IsOpen E₁) (hE₂ : IsOpen E₂)
    (hd₁ : ∀ x ∈ E₁, ∀ y ∈ E₁, ‖x - y‖ ≤ 1) (hd₂ : ∀ x ∈ E₂, ∀ y ∈ E₂, ‖x - y‖ ≤ 1)
    (hdist : ∀ ξ ∈ E₁, ∀ s ∈ E₂, ‖ξ - s‖ < Real.sqrt (max 0 (1 - ‖a‖ ^ 2)))
    {χ₁ χ₂ : E2 → ℝ}
    (hχ₁_supp : HasCompactSupport χ₁) (hχ₁_smooth : ContDiff ℝ ∞ χ₁)
    (hχ₁_E : tsupport χ₁ ⊆ E₁) (hχ₁_bd : ∀ ξ, 0 ≤ χ₁ ξ ∧ χ₁ ξ ≤ 1)
    (hχ₂_supp : HasCompactSupport χ₂) (hχ₂_smooth : ContDiff ℝ ∞ χ₂)
    (hχ₂_E : tsupport χ₂ ⊆ E₂) (hχ₂_bd : ∀ ξ, 0 ≤ χ₂ ξ ∧ χ₂ ξ ≤ 1) :
    (∫ ξ : E2, χ₁ ξ * ‖∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m₁ l) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) +
    (∫ ξ : E2, χ₂ ξ * ‖∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m₂ l) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) ≤
      ∑ l ∈ F, ‖v l‖ ^ 2 := by
  -- Handle empty `E₁` or empty `E₂` via 1-term Bessel:
  by_cases hE₁_ne : E₁.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hE₁_ne
    have hχ₁_0 : ∀ ξ, χ₁ ξ = 0 := fun ξ => by
      by_contra hne
      have hmem := hχ₁_E (subset_tsupport χ₁ hne)
      rw [hE₁_ne] at hmem; exact hmem
    simp_rw [hχ₁_0, zero_mul, integral_zero, zero_add]
    have h := half_disk_bessel_smooth_diam td F (fun l => starRingEnd ℂ (m₂ l) * v l) hE₂ hd₂
      χ₂ hχ₂_supp hχ₂_smooth hχ₂_E hχ₂_bd
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)))
      (le_trans h (Finset.sum_le_sum fun l _ => ?_))
    · dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by ring
    · rw [norm_mul, Complex.norm_conj, mul_pow]
      have h1 : ‖m₂ l‖ ^ 2 ≤ 1 := by nlinarith [hm₂ l, norm_nonneg (m₂ l)]
      nlinarith [sq_nonneg ‖v l‖]
  by_cases hE₂_ne : E₂.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hE₂_ne
    have hχ₂_0 : ∀ ξ, χ₂ ξ = 0 := fun ξ => by
      by_contra hne
      have hmem := hχ₂_E (subset_tsupport χ₂ hne)
      rw [hE₂_ne] at hmem; exact hmem
    simp_rw [hχ₂_0, zero_mul, integral_zero, add_zero]
    have h := half_disk_bessel_smooth_diam td F (fun l => starRingEnd ℂ (m₁ l) * v l) hE₁ hd₁
      χ₁ hχ₁_supp hχ₁_smooth hχ₁_E hχ₁_bd
    refine le_trans (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)))
      (le_trans h (Finset.sum_le_sum fun l _ => ?_))
    · dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by ring
    · rw [norm_mul, Complex.norm_conj, mul_pow]
      have h1 : ‖m₁ l‖ ^ 2 ≤ 1 := by nlinarith [hm₁ l, norm_nonneg (m₁ l)]
      nlinarith [sq_nonneg ‖v l‖]
  -- Both `E₁, E₂` nonempty, hence `h_a > 0`!
  obtain ⟨ξ₀, hξ₀⟩ := hE₁_ne
  obtain ⟨s₀, hs₀⟩ := hE₂_ne
  set ha_rad : ℝ := Real.sqrt (max 0 (1 - ‖a‖ ^ 2))
  have hha_pos : 0 < ha_rad := lt_of_le_of_lt (norm_nonneg _) (hdist ξ₀ hξ₀ s₀ hs₀)
  let g₁ : E2 → ℂ := fun ξ => ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m₁ l) * v l *
    Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  let g₂ : E2 → ℂ := fun ξ => ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m₂ l) * v l *
    Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hg₁_smooth : ContDiff ℝ ∞ g₁ := by
    refine ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.cexp ?_)
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse l)).contDiff)).mul contDiff_const
  have hg₂_smooth : ContDiff ℝ ∞ g₂ := by
    refine ContDiff.sum fun l _ => contDiff_const.mul (ContDiff.cexp ?_)
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse l)).contDiff)).mul contDiff_const
  let φ₁ : 𝓢(E2, ℂ) :=
    (HasCompactSupport.mul_right (hχ₁_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp hχ₁_smooth).mul (Complex.conjCLE.contDiff.comp hg₁_smooth))
  let φ₂ : 𝓢(E2, ℂ) :=
    (HasCompactSupport.mul_right (hχ₂_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp hχ₂_smooth).mul (Complex.conjCLE.contDiff.comp hg₂_smooth))
  have hφ₁_supp : HasCompactSupport φ₁ := HasCompactSupport.mul_right (hχ₁_supp.comp_left Complex.ofReal_zero)
  have hφ₂_supp : HasCompactSupport φ₂ := HasCompactSupport.mul_right (hχ₂_supp.comp_left Complex.ofReal_zero)
  have hφ₁_E : tsupport φ₁ ⊆ E₁ := fun ξ hξ =>
    hχ₁_E (tsupport_comp_subset Complex.ofReal_zero χ₁ (tsupport_mul_subset_left hξ))
  have hφ₂_E : tsupport φ₂ ⊆ E₂ := fun ξ hξ =>
    hχ₂_E (tsupport_comp_subset Complex.ofReal_zero χ₂ (tsupport_mul_subset_left hξ))
  have hI_eq_one : ∀ (χ : E2 → ℝ) (m : D.Layer → ℂ) (g : E2 → ℂ) (φ : 𝓢(E2, ℂ)),
      HasCompactSupport χ → ContDiff ℝ ∞ χ → ContDiff ℝ ∞ g → HasCompactSupport φ →
      (∀ ξ, g ξ = ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m l) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) →
      (∀ ξ, φ ξ = ((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)) →
      ((∫ ξ : E2, χ ξ * ‖g ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m l) * v l * (𝓕 φ) (D.transverse l) := by
    intro χ m g φ hχs hχsm hgsm hφs hgdef hφdef
    have hterm : ∀ l ∈ F,
        ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m l) * v l * (𝓕 φ) (D.transverse l) =
          ∫ ξ : E2, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m l) * v l *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ξ := by
      intro l _
      rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [smul_eq_mul, real_inner_comm]; ring
    rw [Finset.sum_congr rfl hterm, ← integral_sum_finset]
    · have hint_eq : (fun ξ : E2 => ∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m l) * v l *
            Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ ξ) =
          fun ξ : E2 => ((χ ξ * ‖g ξ‖ ^ 2 : ℝ) : ℂ) := by
        funext ξ
        rw [← Finset.sum_mul, ← hgdef ξ, hφdef ξ]
        have h1 : g ξ * (((χ ξ : ℝ) : ℂ) * starRingEnd ℂ (g ξ)) =
            ((χ ξ : ℝ) : ℂ) * (g ξ * starRingEnd ℂ (g ξ)) := by ring
        rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [hint_eq]
      have hint_r : Integrable (fun ξ : E2 => χ ξ * ‖g ξ‖ ^ 2) volume :=
        (hχsm.continuous.mul (hgsm.continuous.norm.pow 2)).integrable_of_hasCompactSupport hχs.mul_right
      simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_r).symm
    · intro l _
      exact (((continuous_const.mul (Continuous.cexp (by fun_prop))).mul φ.continuous).integrable_of_hasCompactSupport
        hφs.mul_left)
  have hI1_eq := hI_eq_one χ₁ m₁ g₁ φ₁ hχ₁_supp hχ₁_smooth hg₁_smooth hφ₁_supp (fun _ => rfl) (fun _ => rfl)
  have hI2_eq := hI_eq_one χ₂ m₂ g₂ φ₂ hχ₂_supp hχ₂_smooth hg₂_smooth hφ₂_supp (fun _ => rfl) (fun _ => rfl)
  set I₁ : ℝ := ∫ ξ : E2, χ₁ ξ * ‖g₁ ξ‖ ^ 2
  set I₂ : ℝ := ∫ ξ : E2, χ₂ ξ * ‖g₂ ξ‖ ^ 2
  have hI1_nn : 0 ≤ I₁ := integral_nonneg fun ξ => mul_nonneg (hχ₁_bd ξ).1 (sq_nonneg _)
  have hI2_nn : 0 ≤ I₂ := integral_nonneg fun ξ => mul_nonneg (hχ₂_bd ξ).1 (sq_nonneg _)
  -- Sampling isometry for `φ₁` and `φ₂`, plus marked-gap orthogonality of cross term!
  have hisom₁ := half_disk_sampling_isometry_diam td φ₁ hφ₁_supp hE₁ hd₁ hφ₁_E
  have hisom₂ := half_disk_sampling_isometry_diam td φ₂ hφ₂_supp hE₂ hd₂ hφ₂_E
  obtain ⟨hcross, hcross_supp, hcross_ball, hcross_F, _⟩ :=
    exists_complex_crosscorr_E2 φ₂ φ₁ hφ₂_supp hφ₁_supp hha_pos
      (fun x hx y hy => by rw [norm_sub_rev]; exact hdist y (hφ₁_E hy) x (hφ₂_E hx))
  have hgap_cross := Complex.reCLM.hasSum (td.marked_gap a ha hcross hcross_supp hcross_ball)
  rw [Complex.reCLM_apply, Complex.zero_re] at hgap_cross
  obtain ⟨W, hW⟩ := td.weight_bounds
  -- Combine `∑_{l ∈ F} ω_l ‖conj(m₁ l) (𝓕 φ₁)(p_l) + conj(m₂ l) (𝓕 φ₂)(p_l)‖² ≤ ∫ ‖φ₁‖² + ∫ ‖φ₂‖²`:
  have hsum_orth : ∑ l ∈ F, layerWeight D l *
        ‖starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
         starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)‖ ^ 2 ≤
      (∫ ξ : E2, ‖φ₁ ξ‖ ^ 2) + (∫ ξ : E2, ‖φ₂ ξ‖ ^ 2) := by
    let f : D.Layer → ℝ := fun l =>
      layerWeight D l * ‖(𝓕 φ₁) (D.transverse l)‖ ^ 2 +
      layerWeight D l * ‖(𝓕 φ₂) (D.transverse l)‖ ^ 2 +
      2 * ((layerWeight D l : ℂ) * indMark D a l * (𝓕 hcross) (D.transverse l)).re
    have hf_hasSum : HasSum f ((∫ ξ : E2, ‖φ₁ ξ‖ ^ 2) + (∫ ξ : E2, ‖φ₂ ξ‖ ^ 2)) := by
      have h12 := hisom₁.add hisom₂
      have hgap_cross' : HasSum (fun l : D.Layer =>
          ((layerWeight D l : ℂ) * indMark D a l * (𝓕 hcross) (D.transverse l)).re) 0 := by
        refine hgap_cross.congr_fun fun l => ?_
        dsimp [indMark]; split_ifs <;> simp
      have h3 := hgap_cross'.mul_left 2
      rw [mul_zero] at h3
      simpa [f, add_zero] using h12.add h3
    have hf_ge : ∀ l : D.Layer,
        layerWeight D l * ‖starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
          starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)‖ ^ 2 ≤ f l := fun l => by
      dsimp [f]
      set z₁ : ℂ := starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l)
      set z₂ : ℂ := starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)
      have hexp : ∀ u₁ u₂ : ℂ, ‖u₁ + u₂‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + 2 * (u₂ * starRingEnd ℂ u₁).re := fun u₁ u₂ => by
        have h1 : ((‖u₁ + u₂‖ ^ 2 : ℝ) : ℂ) = (u₁ + u₂) * starRingEnd ℂ (u₁ + u₂) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hc1 : u₁ * starRingEnd ℂ u₁ = ((‖u₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hc2 : u₂ * starRingEnd ℂ u₂ = ((‖u₂‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : (u₁ + u₂) * starRingEnd ℂ (u₁ + u₂) =
            ((‖u₁‖ ^ 2 : ℝ) : ℂ) + ((‖u₂‖ ^ 2 : ℝ) : ℂ) +
              (u₂ * starRingEnd ℂ u₁ + starRingEnd ℂ (u₂ * starRingEnd ℂ u₁)) := by
          rw [map_add, map_mul, Complex.conj_conj]
          linear_combination hc1 + hc2
        have hre := congrArg Complex.re (h1.trans h2)
        simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at hre
        linarith
      have hcross_eq : (z₂ * starRingEnd ℂ z₁).re = (indMark D a l * (𝓕 hcross) (D.transverse l)).re := by
        congr 1
        dsimp [z₁, z₂]
        rw [map_mul, Complex.conj_conj, hcross_F, ← hm_prod l]
        ring
      have hcross_w : ((layerWeight D l : ℂ) * indMark D a l * (𝓕 hcross) (D.transverse l)).re =
          layerWeight D l * (indMark D a l * (𝓕 hcross) (D.transverse l)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      have hz1_le : ‖z₁‖ ^ 2 ≤ ‖(𝓕 φ₁) (D.transverse l)‖ ^ 2 := by
        dsimp [z₁]; rw [norm_mul, Complex.norm_conj, mul_pow]
        have h1 : ‖m₁ l‖ ^ 2 ≤ 1 := by nlinarith [hm₁ l, norm_nonneg (m₁ l)]
        nlinarith [sq_nonneg ‖(𝓕 φ₁) (D.transverse l)‖]
      have hz2_le : ‖z₂‖ ^ 2 ≤ ‖(𝓕 φ₂) (D.transverse l)‖ ^ 2 := by
        dsimp [z₂]; rw [norm_mul, Complex.norm_conj, mul_pow]
        have h2 : ‖m₂ l‖ ^ 2 ≤ 1 := by nlinarith [hm₂ l, norm_nonneg (m₂ l)]
        nlinarith [sq_nonneg ‖(𝓕 φ₂) (D.transverse l)‖]
      have hw_nn : 0 ≤ layerWeight D l := by linarith [(hW l).1]
      rw [hexp z₁ z₂, hcross_eq, hcross_w]
      nlinarith [hz1_le, hz2_le, hw_nn]
    have hf_nn : ∀ l : D.Layer, 0 ≤ f l := fun l =>
      le_trans (mul_nonneg (by linarith [(hW l).1]) (sq_nonneg _)) (hf_ge l)
    exact le_trans (Finset.sum_le_sum fun l _ => hf_ge l) (sum_le_hasSum F (fun l _ => hf_nn l) hf_hasSum)
  have hint_φ₁_le : (∫ ξ : E2, ‖φ₁ ξ‖ ^ 2) ≤ I₁ := by
    have hcs1 : HasCompactSupport (fun ξ : E2 => ‖φ₁ ξ‖ ^ 2) :=
      hφ₁_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
    refine integral_mono
      ((φ₁.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs1)
      ((hχ₁_smooth.continuous.mul (hg₁_smooth.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        hχ₁_supp.mul_right) fun ξ => ?_
    change ‖((χ₁ ξ : ℝ) : ℂ) * starRingEnd ℂ (g₁ ξ)‖ ^ 2 ≤ χ₁ ξ * ‖g₁ ξ‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₁_bd ξ).1, Complex.norm_conj, mul_pow]
    have h0 := (hχ₁_bd ξ).1; have h1 := (hχ₁_bd ξ).2
    exact mul_le_mul_of_nonneg_right (by nlinarith [h0, h1]) (sq_nonneg _)
  have hint_φ₂_le : (∫ ξ : E2, ‖φ₂ ξ‖ ^ 2) ≤ I₂ := by
    have hcs2 : HasCompactSupport (fun ξ : E2 => ‖φ₂ ξ‖ ^ 2) :=
      hφ₂_supp.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
    refine integral_mono
      ((φ₂.continuous.norm.pow 2).integrable_of_hasCompactSupport hcs2)
      ((hχ₂_smooth.continuous.mul (hg₂_smooth.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        hχ₂_supp.mul_right) fun ξ => ?_
    change ‖((χ₂ ξ : ℝ) : ℂ) * starRingEnd ℂ (g₂ ξ)‖ ^ 2 ≤ χ₂ ξ * ‖g₂ ξ‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ₂_bd ξ).1, Complex.norm_conj, mul_pow]
    have h0 := (hχ₂_bd ξ).1; have h1 := (hχ₂_bd ξ).2
    exact mul_le_mul_of_nonneg_right (by nlinarith [h0, h1]) (sq_nonneg _)
  -- Finite Cauchy-Schwarz on `F`:
  have hsum_I : (((I₁ + I₂ : ℝ) : ℂ)) =
      ∑ l ∈ F, v l * (((Real.sqrt (layerWeight D l) : ℝ) : ℂ) *
        (starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
         starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l))) := by
    rw [Complex.ofReal_add, hI1_eq, hI2_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hcs : (I₁ + I₂) ^ 2 ≤ (∑ l ∈ F, ‖v l‖ ^ 2) *
      (∑ l ∈ F, layerWeight D l *
        ‖starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
         starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)‖ ^ 2) := by
    have hnorm_I : I₁ + I₂ = ‖((I₁ + I₂ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (add_nonneg hI1_nn hI2_nn)]
    rw [hnorm_I, hsum_I]
    have htri : ‖∑ l ∈ F, v l * (((Real.sqrt (layerWeight D l) : ℝ) : ℂ) *
          (starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
           starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)))‖ ≤
        ∑ l ∈ F, ‖v l‖ * (Real.sqrt (layerWeight D l) *
          ‖starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
           starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) ?_
    have hsq_eq : (∑ l ∈ F, (Real.sqrt (layerWeight D l) *
          ‖starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
           starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)‖) ^ 2) =
        ∑ l ∈ F, layerWeight D l *
          ‖starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
           starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)‖ ^ 2 :=
      Finset.sum_congr rfl fun l _ => by rw [mul_pow, Real.sq_sqrt (by linarith [(hW l).1])]
    rw [← hsq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq F (fun l => ‖v l‖)
      (fun l => Real.sqrt (layerWeight D l) *
        ‖starRingEnd ℂ (m₁ l) * (𝓕 φ₁) (D.transverse l) +
         starRingEnd ℂ (m₂ l) * (𝓕 φ₂) (D.transverse l)‖)
  have hI_sq : (I₁ + I₂) ^ 2 ≤ (∑ l ∈ F, ‖v l‖ ^ 2) * (I₁ + I₂) :=
    le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hsum_orth (add_le_add hint_φ₁_le hint_φ₂_le))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hI0 : I₁ + I₂ = 0
  · rw [hI0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hI_sq) (lt_of_le_of_ne (add_nonneg hI1_nn hI2_nn) (Ne.symm hI0))

/-- Matrix form of `joint_bessel_smooth_diam`:
`1 - W₁ * T_{χ₁} * W₁ᴴ - W₂ * T_{χ₂} * W₂ᴴ` is positive semidefinite on `ℂ^F`. -/
theorem joint_bessel_gram_orth {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (F : Finset D.Layer)
    {m₁ m₂ : D.Layer → ℂ} (hm₁ : ∀ l, ‖m₁ l‖ ≤ 1) (hm₂ : ∀ l, ‖m₂ l‖ ≤ 1)
    {a : E2} (ha : a ≠ 0)
    (hm_prod : ∀ l : D.Layer, m₁ l * starRingEnd ℂ (m₂ l) = indMark D a l)
    {E₁ E₂ : Set E2} (hE₁ : IsOpen E₁) (hE₂ : IsOpen E₂)
    (hd₁ : ∀ x ∈ E₁, ∀ y ∈ E₁, ‖x - y‖ ≤ 1) (hd₂ : ∀ x ∈ E₂, ∀ y ∈ E₂, ‖x - y‖ ≤ 1)
    (hdist : ∀ ξ ∈ E₁, ∀ s ∈ E₂, ‖ξ - s‖ < Real.sqrt (max 0 (1 - ‖a‖ ^ 2)))
    {χ₁ χ₂ : E2 → ℝ}
    (hχ₁_supp : HasCompactSupport χ₁) (hχ₁_smooth : ContDiff ℝ ∞ χ₁)
    (hχ₁_E : tsupport χ₁ ⊆ E₁) (hχ₁_bd : ∀ ξ, 0 ≤ χ₁ ξ ∧ χ₁ ξ ≤ 1)
    (hχ₂_supp : HasCompactSupport χ₂) (hχ₂_smooth : ContDiff ℝ ∞ χ₂)
    (hχ₂_E : tsupport χ₂ ⊆ E₂) (hχ₂_bd : ∀ ξ, 0 ≤ χ₂ ξ ∧ χ₂ ξ ≤ 1) :
    (1 - Matrix.diagonal (fun i : F => m₁ i.1) * samplingGram D F χ₁ * (Matrix.diagonal (fun i : F => m₁ i.1))ᴴ -
         Matrix.diagonal (fun i : F => m₂ i.1) * samplingGram D F χ₂ * (Matrix.diagonal (fun i : F => m₂ i.1))ᴴ).PosSemidef := by
  let W₁ : Matrix F F ℂ := Matrix.diagonal (fun i : F => m₁ i.1)
  let W₂ : Matrix F F ℂ := Matrix.diagonal (fun i : F => m₂ i.1)
  let T₁ := samplingGram D F χ₁
  let T₂ := samplingGram D F χ₂
  have hH1 : (W₁ * T₁ * W₁ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (samplingGram_isHermitian D F χ₁).eq,
      Matrix.mul_assoc]
  have hH2 : (W₂ * T₂ * W₂ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (samplingGram_isHermitian D F χ₂).eq,
      Matrix.mul_assoc]
  have hH : (1 - W₁ * T₁ * W₁ᴴ - W₂ * T₂ * W₂ᴴ).IsHermitian :=
    (Matrix.isHermitian_one.sub hH1).sub hH2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  have hsub : star x ⬝ᵥ (1 - W₁ * T₁ * W₁ᴴ - W₂ * T₂ * W₂ᴴ).mulVec x =
      (star x ⬝ᵥ x) - (star (W₁ᴴ.mulVec x) ⬝ᵥ T₁.mulVec (W₁ᴴ.mulVec x)) -
        (star (W₂ᴴ.mulVec x) ⬝ᵥ T₂.mulVec (W₂ᴴ.mulVec x)) := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hq : ∀ (W T : Matrix F F ℂ),
        star x ⬝ᵥ (W * T * Wᴴ).mulVec x = star (Wᴴ.mulVec x) ⬝ᵥ T.mulVec (Wᴴ.mulVec x) := fun W T => by
      calc star x ⬝ᵥ (W * T * Wᴴ).mulVec x
          = star x ⬝ᵥ W.mulVec (T.mulVec (Wᴴ.mulVec x)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star x ᵥ* W) ⬝ᵥ T.mulVec (Wᴴ.mulVec x) := by rw [Matrix.dotProduct_mulVec]
        _ = star (Wᴴ.mulVec x) ⬝ᵥ T.mulVec (Wᴴ.mulVec x) := by rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hq W₁ T₁, hq W₂ T₂]
  rw [hsub]
  have hx1 : star x ⬝ᵥ x = ((∑ i : F, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq1 := samplingGram_quadForm D F χ₁ hχ₁_smooth.continuous hχ₁_supp (W₁ᴴ.mulVec x)
  have hq2 := samplingGram_quadForm D F χ₂ hχ₂_smooth.continuous hχ₂_supp (W₂ᴴ.mulVec x)
  rw [hx1, hq1, hq2, ← Complex.ofReal_sub, ← Complex.ofReal_sub]
  rw [Complex.le_def]
  refine ⟨?_, by simp [← Complex.ofReal_pow, Complex.ofReal_im]⟩
  simp only [Complex.zero_re, Complex.ofReal_re, sub_nonneg]
  let v : D.Layer → ℂ := fun l => if h : l ∈ F then x ⟨l, h⟩ else 0
  have hJb := joint_bessel_smooth_diam td F v hm₁ hm₂ ha hm_prod hE₁ hE₂ hd₁ hd₂ hdist
    hχ₁_supp hχ₁_smooth hχ₁_E hχ₁_bd hχ₂_supp hχ₂_smooth hχ₂_E hχ₂_bd
  have hsum_v : ∑ l ∈ F, ‖v l‖ ^ 2 = ∑ i : F, ‖x i‖ ^ 2 := by
    rw [← Finset.sum_coe_sort F (fun l => ‖v l‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => by simp [v, i.2]
  have hmul_W : ∀ (m : D.Layer → ℂ) (i : F),
      (Matrix.diagonal (fun j : F => m j.1))ᴴ.mulVec x i = starRingEnd ℂ (m i.1) * x i := fun m i => by
    rw [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]; rfl
  have hI1_eq : (∫ ξ : E2, χ₁ ξ * ‖∑ i : F, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * (W₁ᴴ.mulVec x i) *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      ∫ ξ : E2, χ₁ ξ * ‖∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m₁ l) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3
    symm
    rw [← Finset.sum_coe_sort F (fun l => ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m₁ l) * v l *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp [W₁]; rw [hmul_W m₁ i]; simp [v, i.2]; ring
  have hI2_eq : (∫ ξ : E2, χ₂ ξ * ‖∑ i : F, ((Real.sqrt (layerWeight D i.1) : ℝ) : ℂ) * (W₂ᴴ.mulVec x i) *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      ∫ ξ : E2, χ₂ ξ * ‖∑ l ∈ F, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m₂ l) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3
    symm
    rw [← Finset.sum_coe_sort F (fun l => ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (m₂ l) * v l *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp [W₂]; rw [hmul_W m₂ i]; simp [v, i.2]; ring
  rw [hI1_eq, hI2_eq, ← hsum_v]
  linarith [hJb]

/-- Uniform quartic decay bound over all transverse positions `D.transverse l`:
there exists `C ≥ 0` such that for every `t : E2`,
`∑' l : D.Layer, layerWeight D l * (1 + ‖D.transverse l - t‖) ^ (-4 : ℝ) ≤ C`. -/
theorem transverse_rpow_summable_bound {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : E2,
      Summable (fun l : D.Layer => layerWeight D l * (1 + ‖D.transverse l - t‖) ^ (-4 : ℝ)) ∧
      (∑' l : D.Layer, layerWeight D l * (1 + ‖D.transverse l - t‖) ^ (-4 : ℝ)) ≤ C := by
  obtain ⟨W, hW⟩ := td.weight_bounds
  obtain ⟨N, hN⟩ := td.local_count
  set W' : ℝ := max 0 W
  have hW'_nn : 0 ≤ W' := le_max_left 0 W
  have hW'_ge : ∀ l : D.Layer, layerWeight D l ≤ W' := fun l => (hW l).2.trans (le_max_right 0 W)
  have hsum_inv2 : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h1.comp_injective Nat.succ_injective
  refine ⟨W' * (N : ℝ) * 25 * (∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹), by positivity, fun t => ?_⟩
  -- For each `k : ℕ`, count layers in `{l | k ≤ ‖p_l - t‖ < k + 1}` via integer grid `Icc (-(k+2)) (k+2)²`:
  have hfin_ball : ∀ r : ℝ, {l : D.Layer | ‖D.transverse l - t‖ < r}.Finite := fun r =>
    (td.local_finite (r + ‖t‖)).subset fun l hl => by
      change ‖D.transverse l‖ < r + ‖t‖
      calc ‖D.transverse l‖ = ‖(D.transverse l - t) + t‖ := by rw [sub_add_cancel]
        _ ≤ ‖D.transverse l - t‖ + ‖t‖ := norm_add_le _ _
        _ < r + ‖t‖ := by linarith [show ‖D.transverse l - t‖ < r from hl]
  let ann : ℕ → Finset D.Layer := fun k =>
    (hfin_ball (k + 1 : ℝ)).toFinset.filter (fun l => (k : ℝ) ≤ ‖D.transverse l - t‖)
  have hann_disj : Set.PairwiseDisjoint (Set.univ : Set ℕ) ann := fun k₁ _ k₂ _ hne => by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro l hl1 hl2
    have h1 := Finset.mem_filter.mp hl1
    have h2 := Finset.mem_filter.mp hl2
    have hlt1 : ‖D.transverse l - t‖ < (k₁ : ℝ) + 1 := (Set.Finite.mem_toFinset _).mp h1.1
    have hlt2 : ‖D.transverse l - t‖ < (k₂ : ℝ) + 1 := (Set.Finite.mem_toFinset _).mp h2.1
    have hk12 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := lt_of_le_of_lt h1.2 hlt2
    have hk21 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := lt_of_le_of_lt h2.2 hlt1
    have h1' : k₁ < k₂ + 1 := by exact_mod_cast hk12
    have h2' : k₂ < k₁ + 1 := by exact_mod_cast hk21
    omega
  have hann_card : ∀ k : ℕ, (ann k).card ≤ N * (2 * k + 5) ^ 2 := fun k => by
    let grid : Finset (ℤ × ℤ) := Finset.Icc (-(k + 2 : ℤ)) (k + 2) ×ˢ Finset.Icc (-(k + 2 : ℤ)) (k + 2)
    have hcov : ann k ⊆ grid.biUnion fun p =>
        (td.local_finite (1 + ‖-(t + intVec2 p.1 p.2)‖)).toFinset.filter
          (fun l => ‖D.transverse l + (-(t + intVec2 p.1 p.2))‖ < 1) := by
      intro l hl
      have hl_mem := Finset.mem_filter.mp hl
      have hlt : ‖D.transverse l - t‖ < (k + 1 : ℝ) := (Set.Finite.mem_toFinset _).mp hl_mem.1
      let i0 : ℤ := round ((D.transverse l - t) 0)
      let i1 : ℤ := round ((D.transverse l - t) 1)
      have hcoord0 : |(D.transverse l - t) 0| < (k + 1 : ℝ) :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (D.transverse l - t) 0) hlt
      have hcoord1 : |(D.transverse l - t) 1| < (k + 1 : ℝ) :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (D.transverse l - t) 1) hlt
      have hr0 := abs_sub_round ((D.transverse l - t) 0)
      have hr1 := abs_sub_round ((D.transverse l - t) 1)
      have hp_mem : (i0, i1) ∈ grid := by
        simp only [grid, Finset.mem_product, Finset.mem_Icc]
        have hi0_abs : |(i0 : ℝ)| < (k + 2 : ℝ) := by
          have := abs_sub_abs_le_abs_sub (i0 : ℝ) ((D.transverse l - t) 0)
          rw [abs_sub_comm] at this; linarith
        have hi1_abs : |(i1 : ℝ)| < (k + 2 : ℝ) := by
          have := abs_sub_abs_le_abs_sub (i1 : ℝ) ((D.transverse l - t) 1)
          rw [abs_sub_comm] at this; linarith
        have hi0_b := abs_lt.mp hi0_abs
        have hi1_b := abs_lt.mp hi1_abs
        have h1 : (-(k + 2 : ℤ) : ℝ) ≤ (i0 : ℝ) := by push_cast; linarith
        have h2 : (i0 : ℝ) ≤ ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
        have h3 : (-(k + 2 : ℤ) : ℝ) ≤ (i1 : ℝ) := by push_cast; linarith
        have h4 : (i1 : ℝ) ≤ ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩
      refine Finset.mem_biUnion.mpr ⟨(i0, i1), hp_mem, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rw [Set.Finite.mem_toFinset]
        change ‖D.transverse l‖ < 1 + ‖-(t + intVec2 i0 i1)‖
        have hdiff_lt1 : ‖D.transverse l + -(t + intVec2 i0 i1)‖ < 1 := by
          have hsq : ‖D.transverse l + -(t + intVec2 i0 i1)‖ ^ 2 ≤ 1 / 2 := by
            simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, PiLp.neg_apply,
              intVec2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have h0 : ((D.transverse l - t) 0 - (i0 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr0 2
            have h1 : ((D.transverse l - t) 1 - (i1 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr1 2
            simp only [PiLp.sub_apply] at h0 h1
            nlinarith
          nlinarith [norm_nonneg (D.transverse l + -(t + intVec2 i0 i1))]
        calc ‖D.transverse l‖ = ‖(D.transverse l + -(t + intVec2 i0 i1)) - -(t + intVec2 i0 i1)‖ := by
              rw [add_sub_cancel_right]
          _ ≤ ‖D.transverse l + -(t + intVec2 i0 i1)‖ + ‖-(t + intVec2 i0 i1)‖ := norm_sub_le _ _
          _ < 1 + ‖-(t + intVec2 i0 i1)‖ := by linarith
      · have hsq : ‖D.transverse l + -(t + intVec2 i0 i1)‖ ^ 2 ≤ 1 / 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, PiLp.neg_apply,
            intVec2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have h0 : ((D.transverse l - t) 0 - (i0 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr0 2
          have h1 : ((D.transverse l - t) 1 - (i1 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hr1 2
          simp only [PiLp.sub_apply] at h0 h1
          nlinarith
        nlinarith [norm_nonneg (D.transverse l + -(t + intVec2 i0 i1))]
    calc (ann k).card
        ≤ (grid.biUnion fun p => (td.local_finite (1 + ‖-(t + intVec2 p.1 p.2)‖)).toFinset.filter
            (fun l => ‖D.transverse l + (-(t + intVec2 p.1 p.2))‖ < 1)).card := Finset.card_le_card hcov
      _ ≤ ∑ p ∈ grid, ((td.local_finite (1 + ‖-(t + intVec2 p.1 p.2)‖)).toFinset.filter
            (fun l => ‖D.transverse l + (-(t + intVec2 p.1 p.2))‖ < 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ grid, N := Finset.sum_le_sum fun p _ => hN _
      _ = grid.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ = N * (2 * k + 5) ^ 2 := by
          have hgc : grid.card = (2 * k + 5) ^ 2 := by
            simp only [grid, Finset.card_product, Int.card_Icc]
            have : ((k + 2 : ℤ) + 1 - -(k + 2 : ℤ)).toNat = 2 * k + 5 := by omega
            rw [this, sq]
          rw [hgc, mul_comm]
  -- Partition `D.Layer` by `Nat.floor ‖D.transverse l - t‖`:
  let g : D.Layer → ℝ := fun l => layerWeight D l * (1 + ‖D.transverse l - t‖) ^ (-4 : ℝ)
  have hg_nn : ∀ l, 0 ≤ g l := fun l =>
    mul_nonneg (by linarith [(hW l).1]) (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l - t)]) _)
  have hann_sum_le : ∀ k : ℕ, ∑ l ∈ ann k, g l ≤ W' * (N : ℝ) * 25 * ((k + 1 : ℝ) ^ 2)⁻¹ := fun k => by
    have hterm : ∀ l ∈ ann k, g l ≤ W' * ((k + 1 : ℝ) ^ 4)⁻¹ := fun l hl => by
      have hk_le : (k : ℝ) ≤ ‖D.transverse l - t‖ := (Finset.mem_filter.mp hl).2
      have h1 : (k + 1 : ℝ) ≤ 1 + ‖D.transverse l - t‖ := by linarith
      have hpow : (1 + ‖D.transverse l - t‖) ^ (-4 : ℝ) ≤ ((k + 1 : ℝ) ^ 4)⁻¹ := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [norm_nonneg (D.transverse l - t)]),
          Real.rpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 4)
      exact mul_le_mul (hW'_ge l) hpow (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l - t)]) _) hW'_nn
    calc ∑ l ∈ ann k, g l
        ≤ ∑ _l ∈ ann k, W' * ((k + 1 : ℝ) ^ 4)⁻¹ := Finset.sum_le_sum hterm
      _ = ((ann k).card : ℝ) * (W' * ((k + 1 : ℝ) ^ 4)⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N * (2 * k + 5) ^ 2 : ℕ) : ℝ) * (W' * ((k + 1 : ℝ) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hann_card k)) (by positivity)
      _ ≤ W' * (N : ℝ) * 25 * ((k + 1 : ℝ) ^ 2)⁻¹ := by
          push_cast
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h25 : (2 * (k : ℝ) + 5) ^ 2 ≤ 25 * (k + 1 : ℝ) ^ 2 := by nlinarith
          have hpos : (0 : ℝ) < (k + 1 : ℝ) ^ 4 := by positivity
          have hrel : (2 * (k : ℝ) + 5) ^ 2 * ((k + 1 : ℝ) ^ 4)⁻¹ ≤ 25 * ((k + 1 : ℝ) ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ 2)]
            nlinarith [h25, sq_nonneg (k + 1 : ℝ)]
          calc (N : ℝ) * (2 * (k : ℝ) + 5) ^ 2 * (W' * ((k + 1 : ℝ) ^ 4)⁻¹)
              = W' * (N : ℝ) * ((2 * (k : ℝ) + 5) ^ 2 * ((k + 1 : ℝ) ^ 4)⁻¹) := by ring
            _ ≤ W' * (N : ℝ) * (25 * ((k + 1 : ℝ) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left hrel (by positivity)
            _ = W' * (N : ℝ) * 25 * ((k + 1 : ℝ) ^ 2)⁻¹ := by ring
  have hF_bd : ∀ F : Finset D.Layer,
      ∑ l ∈ F, g l ≤ W' * (N : ℝ) * 25 * (∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹) := fun F => by
    let M : ℕ := F.sup (fun l => Nat.floor ‖D.transverse l - t‖ + 1)
    have hF_sub : F ⊆ (Finset.range M).biUnion ann := fun l hl => by
      refine Finset.mem_biUnion.mpr ⟨Nat.floor ‖D.transverse l - t‖,
        Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _)
          (Finset.le_sup (f := fun l => Nat.floor ‖D.transverse l - t‖ + 1) hl)), ?_⟩
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, Nat.floor_le (norm_nonneg _)⟩
      change ‖D.transverse l - t‖ < (Nat.floor ‖D.transverse l - t‖ : ℝ) + 1
      exact Nat.lt_floor_add_one ‖D.transverse l - t‖
    calc ∑ l ∈ F, g l
        ≤ ∑ l ∈ (Finset.range M).biUnion ann, g l := Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ => hg_nn _
      _ = ∑ k ∈ Finset.range M, ∑ l ∈ ann k, g l :=
          Finset.sum_biUnion (fun k₁ _ k₂ _ hne => hann_disj (Set.mem_univ k₁) (Set.mem_univ k₂) hne)
      _ ≤ ∑ k ∈ Finset.range M, W' * (N : ℝ) * 25 * ((k + 1 : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun k _ => hann_sum_le k
      _ = W' * (N : ℝ) * 25 * ∑ k ∈ Finset.range M, ((k + 1 : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ W' * (N : ℝ) * 25 * ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (hsum_inv2.sum_le_tsum (Finset.range M) fun _ _ => by positivity) (by positivity)
  have hg_summable : Summable g :=
    summable_of_sum_le (c := W' * (N : ℝ) * 25 * (∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹)) hg_nn hF_bd
  exact ⟨hg_summable, hg_summable.tsum_le_of_sum_le hF_bd⟩

set_option maxHeartbeats 600000 in
/-- Marked-gap persistence in the Følner vague limit:
if `a ∈ DualLattice2 (D.basis l) ↔ l ∈ S` for every layer `l`, and `η` is a Følner vague limit
of the normalized `a`-marked diffraction densities on `S`, then `η (ball 0 √(max 0 (1 - ‖a‖²))) = 0`. -/
theorem marked_gap_vague_zero {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {S : Set D.Layer} {a : E2} (ha : a ≠ 0)
    (hS_iff : ∀ l : D.Layer, a ∈ DualLattice2 (D.basis l) ↔ l ∈ S)
    {R Z : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l)
    (hFolner : ∀ w : ℝ, 0 < w →
      Tendsto (fun n =>
        (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
          (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) / Z n)
        atTop (𝓝 0))
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η))) :
    η (Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖a‖ ^ 2)))) = 0 := by
  set h_a : ℝ := Real.sqrt (max 0 (1 - ‖a‖ ^ 2))
  have hle0 : η (Metric.ball (0 : E2) h_a) ≤ ENNReal.ofReal 0 := by
    refine radon_open_bound (η := η) Metric.isOpen_ball (B := 0) fun φ hφ_cont hφ_supp hφ_ball hφ_bd => ?_
    -- Dominate continuous `0 ≤ φ ≤ 1` supported in `ball 0 h_a` by a smooth bump `χ` supported in `ball 0 h_a`!
    obtain ⟨χ, hχ_smooth, hχ_supp, hχ_ball, hχ_bd, hχ_one⟩ :=
      exists_smooth_bump_of_compact_subset_open hφ_supp.isCompact Metric.isOpen_ball hφ_ball
    have hle_χ : ∫ ξ : E2, φ ξ ∂η ≤ ∫ ξ : E2, χ ξ ∂η := by
      refine integral_mono (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
        (hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_supp) fun ξ => ?_
      by_cases hm : ξ ∈ tsupport φ
      · rw [hχ_one ξ hm]; exact (hφ_bd ξ).2
      · rw [image_eq_zero_of_notMem_tsupport hm]; exact (hχ_bd ξ).1
    refine le_trans hle_χ ?_
    -- Show `∫ χ ∂η ≤ 0` using `td.marked_gap`, Schwartz decay of `𝓕 χ`, and `hFolner`!
    let f : 𝓢(E2, ℂ) :=
      (hχ_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχ_smooth)
    have hf_apply : ∀ ξ : E2, f ξ = ((χ ξ : ℝ) : ℂ) := fun _ => rfl
    have hf_supp : HasCompactSupport f := hχ_supp.comp_left Complex.ofReal_zero
    have hf_ball : tsupport f ⊆ Metric.ball (0 : E2) h_a := fun ξ hξ =>
      hχ_ball (tsupport_comp_subset Complex.ofReal_zero χ hξ)
    -- Quintic decay of `𝓕 f` (since `𝓕 f` is Schwartz!):
    have hFf_decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : E2, ‖(𝓕 f) y‖ ≤ K * (1 + ‖y‖) ^ (-5 : ℝ) := by
      obtain ⟨C0, hC0⟩ := (𝓕 f).decay' 0 0
      obtain ⟨C5, hC5⟩ := (𝓕 f).decay' 5 0
      refine ⟨32 * (max 0 C0 + max 0 C5), by positivity, fun y => ?_⟩
      have h0 : ‖(𝓕 f) y‖ ≤ max 0 C0 := by
        have := hC0 y; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_right _ _)
      have h5 : ‖y‖ ^ 5 * ‖(𝓕 f) y‖ ≤ max 0 C5 := by
        have := hC5 y; simp only [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_right _ _)
      have hpos : (0 : ℝ) < (1 + ‖y‖) ^ 5 := by positivity
      have hpow_le : (1 + ‖y‖) ^ 5 ≤ 32 * (1 + ‖y‖ ^ 5) := by
        have hny : 0 ≤ ‖y‖ := norm_nonneg y
        by_cases h1 : ‖y‖ ≤ 1
        · calc (1 + ‖y‖) ^ 5 ≤ (1 + 1 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
            _ = 32 := by norm_num
            _ ≤ 32 * (1 + ‖y‖ ^ 5) := by nlinarith [pow_nonneg hny 5]
        · push Not at h1
          calc (1 + ‖y‖) ^ 5 ≤ (‖y‖ + ‖y‖) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
            _ = 32 * ‖y‖ ^ 5 := by ring
            _ ≤ 32 * (1 + ‖y‖ ^ 5) := by linarith
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [norm_nonneg y]),
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖(𝓕 f) y‖ * (1 + ‖y‖) ^ 5
          ≤ ‖(𝓕 f) y‖ * (32 * (1 + ‖y‖ ^ 5)) := mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = 32 * (‖(𝓕 f) y‖ + ‖y‖ ^ 5 * ‖(𝓕 f) y‖) := by ring
        _ ≤ 32 * (max 0 C0 + max 0 C5) := by linarith
    obtain ⟨K, hK_nn, hK⟩ := hFf_decay
    have hK4 : ∀ y : E2, ‖(𝓕 f) y‖ ≤ K * (1 + ‖y‖) ^ (-4 : ℝ) := fun y => by
      refine le_trans (hK y) (mul_le_mul_of_nonneg_left ?_ hK_nn)
      have h1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    obtain ⟨C, hC_nn, hC⟩ := transverse_rpow_summable_bound td
    obtain ⟨W, hW⟩ := td.weight_bounds
    -- `indMark D a l` has norm `≤ 1`, equals `layerMark D a l` on `S`, and vanishes outside `S`:
    have hm_le1 : ∀ l : D.Layer, ‖indMark D a l‖ ≤ 1 := norm_indMark_le_one D a
    have hm_in : ∀ l : D.Layer, l ∈ S → indMark D a l = layerMark D a l := fun l hl => by
      dsimp [indMark]; rw [if_pos ((hS_iff l).mpr hl)]
    have hm_out : ∀ l : D.Layer, l ∉ S → indMark D a l = 0 := fun l hl => by
      dsimp [indMark]; rw [if_neg (fun hm => hl ((hS_iff l).mp hm))]
    -- Show `∫ χ ∂η ≤ K * C / (1 + w)` for every `w > 0`, then send `w → ∞`!
    have hle_w : ∀ w : ℝ, 0 < w → ∫ ξ : E2, χ ξ ∂η ≤ K * C / (1 + w) := fun w hw => by
      have hSn_def : ∀ n,
          let Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
          (Z n)⁻¹ * ∫ ξ : E2, χ ξ *
            ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 ≤
          K * C * ((∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
              (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) / Z n) +
          K * C / (1 + w) := fun n => by
        dsimp only
        set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
        -- Expand `∫ χ |∑_{l ∈ Sn} ...|² = Re (∑_{l ∈ Sn} w_l conj(m_a l) ∑_{l' ∈ Sn} w_{l'} m_a l' (𝓕 f)(p_{l'} - p_l))`:
        have hexpand : ((∫ ξ : E2, χ ξ *
              ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
            ∑ l ∈ Sn, (layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
              (∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)) := by
          have hinner : ∀ l ∈ Sn,
              (layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
                (∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)) =
              ∫ ξ : E2, ((χ ξ : ℝ) : ℂ) *
                ((layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
                  Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
                (∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ))) := by
            intro l _
            rw [Finset.mul_sum]
            have hterm : ∀ l' ∈ Sn,
                (layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
                  ((layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)) =
                ∫ ξ : E2, ((χ ξ : ℝ) : ℂ) *
                  ((layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
                    Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
                  ((layerWeight D l' : ℂ) * layerMark D a l' *
                    Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ))) := by
              intro l' _
              rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul, ← integral_const_mul]
              refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
              dsimp only; rw [smul_eq_mul, hf_apply, real_inner_comm, inner_sub_left]
              have hexp : Complex.exp (((-2 * Real.pi * (⟪D.transverse l', ξ⟫_ℝ - ⟪D.transverse l, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
                  Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ)) := by
                rw [← Complex.exp_add]; congr 1; push_cast; ring
              rw [hexp]; ring
            rw [Finset.sum_congr rfl hterm, ← integral_sum_finset]
            · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only; rw [← Finset.mul_sum])
            · intro l' _
              exact (((Complex.continuous_ofReal.comp hχ_smooth.continuous).mul
                (continuous_const.mul (Continuous.cexp (by fun_prop)))).mul
                (continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
                (((hχ_supp.comp_left Complex.ofReal_zero).mul_right).mul_right)
          rw [Finset.sum_congr rfl hinner, ← integral_sum_finset]
          · have hrew : (fun ξ : E2 => ∑ l ∈ Sn, ((χ ξ : ℝ) : ℂ) *
                ((layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
                  Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
                (∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ)))) =
              fun ξ : E2 => ((χ ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
              funext ξ
              set T : ℂ := ∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))
              have hT_conj : starRingEnd ℂ T = ∑ l ∈ Sn, (layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
                  Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) := by
                dsimp [T]; rw [map_sum]
                refine Finset.sum_congr rfl fun l _ => ?_
                simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_neg, map_ofNat]
                congr 1; congr 1; ring
              have hfact : (∑ l ∈ Sn, ((χ ξ : ℝ) : ℂ) *
                  ((layerWeight D l : ℂ) * starRingEnd ℂ (layerMark D a l) *
                    Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) * T) =
                  ((χ ξ : ℝ) : ℂ) * (starRingEnd ℂ T * T) := by
                rw [hT_conj, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by ring
              rw [hfact, mul_comm (starRingEnd ℂ T) T, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              push_cast; ring
            rw [hrew]
            have hint_r : Integrable (fun ξ : E2 => χ ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume :=
              (hχ_smooth.continuous.mul ((continuous_sum_finset Sn fun l _ =>
                continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
                hχ_supp.mul_right
            simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_r).symm
          · intro l _
            exact (((Complex.continuous_ofReal.comp hχ_smooth.continuous).mul
              (continuous_const.mul (Continuous.cexp (by fun_prop)))).mul
              (continuous_sum_finset Sn fun l' _ =>
                continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
              (((hχ_supp.comp_left Complex.ofReal_zero).mul_right).mul_right)
        -- For each `l ∈ Sn`, `∑_{l' ∈ Sn} = - ∑'_{l' ∉ Sn}` by `td.marked_gap` on modulated `f`!
        have htail_bound : ∀ l ∈ Sn,
            ‖∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)‖ ≤
              if R n - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w) := by
          intro l hl
          -- Modulate `f` by `e^{2πi ⟨p_l, ξ⟩}`:
          let modl : E2 → ℂ := fun ξ => Complex.exp (((2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
          have hmod_smooth : ContDiff ℝ ∞ modl :=
            ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse l)).contDiff)).mul contDiff_const)
          let fl : 𝓢(E2, ℂ) :=
            (hf_supp.mul_left (f := modl)).toSchwartzMap (hmod_smooth.mul (f.smooth ⊤))
          have hfl_supp : HasCompactSupport fl := hf_supp.mul_left
          have hfl_ball : tsupport fl ⊆ Metric.ball (0 : E2) h_a := fun ξ hξ =>
            hf_ball (tsupport_mul_subset_right hξ)
          have hfl_F : ∀ y : E2, (𝓕 fl) y = (𝓕 f) (y - D.transverse l) := fun y => by
            rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            change Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • (modl ξ * f ξ) =
              Complex.exp (((-2 * Real.pi * ⟪ξ, y - D.transverse l⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ξ
            simp only [smul_eq_mul, modl, inner_sub_right, real_inner_comm (D.transverse l) ξ]
            rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          have hgap_l := td.marked_gap a ha fl hfl_supp hfl_ball
          simp_rw [hfl_F] at hgap_l
          -- Split `∑' l' = ∑_{l' ∈ Sn} + ∑'_{l' : {l' // l' ∉ Sn}}`:
          let term : D.Layer → ℂ := fun l' =>
            (layerWeight D l' : ℂ) * indMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l)
          have hterm_summable : Summable (fun l' => ‖term l'‖) := by
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l' => ?_)
              ((hC (D.transverse l)).1.mul_left K)
            dsimp [term]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
            calc layerWeight D l' * ‖indMark D a l'‖ * ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
                ≤ layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (hm_le1 l') (by linarith [(hW l').1]))
                    (hK4 _) (norm_nonneg _) (by linarith [(hW l').1])
              _ = K * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by ring
          have hgap_l' : HasSum term 0 := hgap_l.congr_fun fun l' => by
            dsimp [term, indMark]; split_ifs <;> simp
          have hsum_eq : ∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l) =
              - ∑' l' : D.Layer, if l' ∈ Sn then 0 else term l' := by
            have h1 : Summable (fun l' : D.Layer => if l' ∈ Sn then term l' else 0) :=
              summable_of_ne_finset_zero (s := Sn) (fun l' hl' => by simp [hl'])
            have h2 : Summable (fun l' : D.Layer => if l' ∈ Sn then 0 else term l') := by
              have hsplit : (fun l' => if l' ∈ Sn then (0 : ℂ) else term l') =
                  fun l' => term l' - if l' ∈ Sn then term l' else 0 := by
                funext l'; split_ifs <;> simp
              rw [hsplit]; exact hgap_l'.summable.sub h1
            have hadd := h1.tsum_add h2
            have hsum_eq' : (∑' l', ((if l' ∈ Sn then term l' else 0) + (if l' ∈ Sn then 0 else term l'))) = 0 := by
              convert hgap_l'.tsum_eq using 1
              congr 1; funext l'; split_ifs <;> simp
            rw [hsum_eq', tsum_eq_sum (s := Sn) (fun l' hl' => by simp [hl'])] at hadd
            have hSn_sum : ∑ l' ∈ Sn, (if l' ∈ Sn then term l' else 0) =
                ∑ l' ∈ Sn, (layerWeight D l' : ℂ) * layerMark D a l' * (𝓕 f) (D.transverse l' - D.transverse l) :=
              Finset.sum_congr rfl fun l' hl' => by
                rw [if_pos hl']; dsimp [term]; rw [hm_in l' (Finset.mem_filter.mp hl').2]
            rw [hSn_sum] at hadd
            exact eq_neg_of_add_eq_zero_left hadd.symm
          rw [hsum_eq, norm_neg]
          have htail_norm : ‖∑' l' : D.Layer, if l' ∈ Sn then 0 else term l'‖ ≤
              ∑' l' : D.Layer, if l' ∈ Sn then 0 else ‖term l'‖ := by
            refine le_trans (norm_tsum_le_tsum_norm ?_) (le_of_eq (tsum_congr fun l' => by split_ifs <;> simp))
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l' => ?_) hterm_summable
            split_ifs <;> simp [norm_nonneg]
          refine le_trans htail_norm ?_
          split_ifs with hbd
          · -- Boundary case: bound by `K * C`!
            have hle : ∑' l' : D.Layer, (if l' ∈ Sn then (0 : ℝ) else ‖term l'‖) ≤
                ∑' l' : D.Layer, K * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by
              refine Summable.tsum_le_tsum (fun l' => ?_)
                (Summable.of_nonneg_of_le (fun l' => by split_ifs <;> simp [norm_nonneg])
                  (fun l' => by split_ifs <;> simp [norm_nonneg]) hterm_summable)
                ((hC (D.transverse l)).1.mul_left K)
              split_ifs
              · exact mul_nonneg hK_nn (mul_nonneg (by linarith [(hW l').1])
                  (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
              · dsimp [term]
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
                calc layerWeight D l' * ‖indMark D a l'‖ * ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
                    ≤ layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (hm_le1 l') (by linarith [(hW l').1]))
                        (hK4 _) (norm_nonneg _) (by linarith [(hW l').1])
                  _ = K * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by ring
            exact le_trans hle (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hC (D.transverse l)).2 hK_nn)
          · -- Interior case (`‖p_l‖ < R n - w`): any `l' ∉ Sn` with `indMark ≠ 0` has `l' ∈ S`, hence `‖p_{l'}‖ ≥ R n`, so `‖p_{l'} - p_l‖ ≥ w`!
            push Not at hbd
            have hle : ∑' l' : D.Layer, (if l' ∈ Sn then (0 : ℝ) else ‖term l'‖) ≤
                ∑' l' : D.Layer, (K / (1 + w)) * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by
              refine Summable.tsum_le_tsum (fun l' => ?_)
                (Summable.of_nonneg_of_le (fun l' => by split_ifs <;> simp [norm_nonneg])
                  (fun l' => by split_ifs <;> simp [norm_nonneg]) hterm_summable)
                ((hC (D.transverse l)).1.mul_left (K / (1 + w)))
              split_ifs with hl'
              · exact mul_nonneg (by positivity) (mul_nonneg (by linarith [(hW l').1])
                  (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
              · by_cases hl'S : l' ∈ S
                · have hge_R : R n ≤ ‖D.transverse l'‖ := by
                    by_contra hlt; push Not at hlt
                    exact hl' (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hlt, hl'S⟩)
                  have hdist_ge : w ≤ ‖D.transverse l' - D.transverse l‖ := by
                    have htri := norm_add_le (D.transverse l' - D.transverse l) (D.transverse l)
                    rw [sub_add_cancel] at htri; linarith
                  have h1p : 0 < 1 + ‖D.transverse l' - D.transverse l‖ := by
                    linarith [norm_nonneg (D.transverse l' - D.transverse l)]
                  have hrpow_split : (1 + ‖D.transverse l' - D.transverse l‖) ^ (-5 : ℝ) ≤
                      (1 + w)⁻¹ * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ) := by
                    rw [show (-5 : ℝ) = (-1 : ℝ) + (-4 : ℝ) by norm_num, Real.rpow_add h1p, Real.rpow_neg_one]
                    exact mul_le_mul_of_nonneg_right
                      (inv_anti₀ (by linarith) (by linarith))
                      (Real.rpow_nonneg h1p.le _)
                  dsimp [term]
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
                  calc layerWeight D l' * ‖indMark D a l'‖ * ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
                      ≤ layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-5 : ℝ)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left (hm_le1 l') (by linarith [(hW l').1]))
                          (hK _) (norm_nonneg _) (by linarith [(hW l').1])
                    _ ≤ layerWeight D l' * 1 * (K * ((1 + w)⁻¹ * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ))) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_split hK_nn)
                          (by linarith [(hW l').1])
                    _ = (K / (1 + w)) * (layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by
                        rw [div_eq_mul_inv]; ring
                · dsimp [term]
                  rw [hm_out l' hl'S, mul_zero, zero_mul, norm_zero]
                  exact mul_nonneg (div_nonneg hK_nn (by linarith)) (mul_nonneg (by linarith [(hW l').1])
                    (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
            exact le_trans hle (by
              rw [tsum_mul_left, ← div_mul_eq_mul_div]
              exact mul_le_mul_of_nonneg_left (hC (D.transverse l)).2
                (div_nonneg hK_nn (show (0 : ℝ) ≤ 1 + w by linarith)))
        -- Now combine boundary + interior sums!
        have hI_nn : 0 ≤ ∫ ξ : E2, χ ξ *
            ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 :=
          integral_nonneg fun ξ => mul_nonneg (hχ_bd ξ).1 (sq_nonneg _)
        have hI_le : (∫ ξ : E2, χ ξ *
            ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤
            ∑ l ∈ Sn, layerWeight D l * (if R n - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w)) := by
          have hnorm_I : (∫ ξ : E2, χ ξ *
              ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
              ‖((∫ ξ : E2, χ ξ *
                ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
          rw [hnorm_I, hexpand]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l hl => ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l).1]), Complex.norm_conj,
            norm_layerMark, mul_one]
          exact mul_le_mul_of_nonneg_left (htail_bound l hl) (by linarith [(hW l).1])
        have hsum_split : (∑ l ∈ Sn, layerWeight D l * (if R n - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w))) ≤
            K * C * (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
              (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) +
            (K * C / (1 + w)) * Z n := by
          have hpt : ∀ l ∈ Sn,
              layerWeight D l * (if R n - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w)) ≤
              (if R n - w ≤ ‖D.transverse l‖ then K * C * layerWeight D l else 0) +
                (K * C / (1 + w)) * layerWeight D l := fun l _ => by
            split_ifs
            · have : 0 ≤ (K * C / (1 + w)) * layerWeight D l :=
                mul_nonneg (div_nonneg (mul_nonneg hK_nn hC_nn) (by linarith)) (by linarith [(hW l).1])
              linarith
            · linarith
          refine le_trans (Finset.sum_le_sum hpt) ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hZ_def n]
          refine add_le_add ?_ le_rfl
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK_nn hC_nn)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun l _ _ => by linarith [(hW l).1])
          have h1 := Finset.mem_filter.mp hl
          have h2 := Finset.mem_filter.mp h1.1
          have hlt : ‖D.transverse l‖ < R n := (Set.Finite.mem_toFinset _).mp h2.1
          exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (show ‖D.transverse l‖ < R n + w by linarith),
            h2.2, h1.2⟩
        have hdiv := mul_le_mul_of_nonneg_left (le_trans hI_le hsum_split) (inv_nonneg.mpr (hZ_pos n).le)
        refine le_trans hdiv (le_of_eq ?_)
        have hZn_ne : Z n ≠ 0 := (hZ_pos n).ne'
        field_simp [hZn_ne]
      have hlim_rhs : Tendsto (fun n =>
          K * C * ((∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
              (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) / Z n) +
          K * C / (1 + w)) atTop (𝓝 (K * C / (1 + w))) := by
        simpa using ((hFolner w hw).const_mul (K * C)).add_const (K * C / (1 + w))
      exact le_of_tendsto_of_tendsto (hη_vague χ hχ_smooth.continuous hχ_supp) hlim_rhs
        (Filter.Eventually.of_forall hSn_def)
    -- Send `w → ∞`:
    by_contra hpos
    push Not at hpos
    have hw_pos : 0 < K * C / (∫ ξ : E2, χ ξ ∂η) + 1 := by positivity
    have h1 := hle_w (K * C / (∫ ξ : E2, χ ξ ∂η) + 1) hw_pos
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (K * C / (∫ ξ : E2, χ ξ ∂η) + 1))] at h1
    have h2 : (∫ ξ : E2, χ ξ ∂η) * (1 + (K * C / (∫ ξ : E2, χ ξ ∂η) + 1)) =
        K * C + 2 * (∫ ξ : E2, χ ξ ∂η) := by field_simp [hpos.ne']; ring
    linarith
  rw [ENNReal.ofReal_zero] at hle0
  exact le_antisymm hle0 bot_le

/-- Single-ball Bessel bound in the vague limit: `η (ball c (1/2)) ≤ 1`. -/
theorem bessel_ball_of_vague {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {S : Set D.Layer} {m : D.Layer → ℂ} (hm : ∀ l, ‖m l‖ ≤ 1)
    {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l)
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * m l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η)))
    (c : E2) :
    η (Metric.ball c (1 / 2)) ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine radon_open_bound (η := η) Metric.isOpen_ball (B := 1) fun φ hφ_cont hφ_supp hφ_ball hφ_bd => ?_
  obtain ⟨χ, hχ_smooth, hχ_supp, hχ_ball, hχ_bd, hχ_one⟩ :=
    exists_smooth_bump_of_compact_subset_open hφ_supp.isCompact Metric.isOpen_ball hφ_ball
  have hle_χ : ∫ ξ : E2, φ ξ ∂η ≤ ∫ ξ : E2, χ ξ ∂η := by
    refine integral_mono (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
      (hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_supp) fun ξ => ?_
    by_cases hm' : ξ ∈ tsupport φ
    · rw [hχ_one ξ hm']; exact (hφ_bd ξ).2
    · rw [image_eq_zero_of_notMem_tsupport hm']; exact (hχ_bd ξ).1
  refine le_trans hle_χ ?_
  obtain ⟨W, hW⟩ := td.weight_bounds
  refine le_of_tendsto (hη_vague χ hχ_smooth.continuous hχ_supp) (Filter.Eventually.of_forall fun n => ?_)
  set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
  let v : D.Layer → ℂ := fun l => ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m l
  have hb := half_disk_bessel_smooth td Sn v χ hχ_supp hχ_smooth hχ_ball hχ_bd
  have hrew : (∫ ξ : E2, χ ξ *
      ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * m l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
      ∫ ξ : E2, χ ξ * ‖∑ l ∈ Sn, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [v]
    have hsq : ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) =
        (layerWeight D l : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
    have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
        (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, ← hsq]; ring
  have hsum_v : ∑ l ∈ Sn, ‖v l‖ ^ 2 ≤ Z n := by
    rw [hZ_def n]; refine Finset.sum_le_sum fun l _ => ?_
    dsimp [v]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith [(hW l).1])]
    have hm2 : ‖m l‖ ^ 2 ≤ 1 := by nlinarith [hm l, norm_nonneg (m l)]
    nlinarith [show (0 : ℝ) ≤ layerWeight D l by linarith [(hW l).1]]
  rw [hrew, inv_mul_le_iff₀ (hZ_pos n), mul_one]
  exact le_trans hb hsum_v

/-- Joint Bessel bound on open diameter-`≤ 1` sets in the vague limit: `η₁ E₁ + η₂ E₂ ≤ 1`. -/
theorem joint_bessel_open_of_vague {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {S : Set D.Layer} {m₁ m₂ : D.Layer → ℂ} (hm₁ : ∀ l, ‖m₁ l‖ ≤ 1) (hm₂ : ∀ l, ‖m₂ l‖ ≤ 1)
    {a : E2} (ha : a ≠ 0)
    (hm_prod : ∀ l : D.Layer, starRingEnd ℂ (m₁ l) * m₂ l = indMark D a l)
    {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l)
    {η₁ η₂ : Measure E2} [IsFiniteMeasureOnCompacts η₁] [IsFiniteMeasureOnCompacts η₂]
    (hη₁_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * m₁ l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η₁)))
    (hη₂_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * m₂ l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η₂)))
    {E₁ E₂ : Set E2} (hE₁ : IsOpen E₁) (hE₂ : IsOpen E₂)
    (hd₁ : ∀ x ∈ E₁, ∀ y ∈ E₁, ‖x - y‖ ≤ 1) (hd₂ : ∀ x ∈ E₂, ∀ y ∈ E₂, ‖x - y‖ ≤ 1)
    (hdist : ∀ ξ ∈ E₁, ∀ s ∈ E₂, ‖ξ - s‖ < Real.sqrt (max 0 (1 - ‖a‖ ^ 2))) :
    η₁ E₁ + η₂ E₂ ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine radon_joint_open_bound (η₁ := η₁) (η₂ := η₂) hE₁ hE₂ (B := 1)
    fun φ₁ φ₂ hφ₁_cont hφ₁_supp hφ₁_E hφ₁_bd hφ₂_cont hφ₂_supp hφ₂_E hφ₂_bd => ?_
  obtain ⟨χ₁, hχ₁_smooth, hχ₁_supp, hχ₁_E, hχ₁_bd, hχ₁_one⟩ :=
    exists_smooth_bump_of_compact_subset_open hφ₁_supp.isCompact hE₁ hφ₁_E
  obtain ⟨χ₂, hχ₂_smooth, hχ₂_supp, hχ₂_E, hχ₂_bd, hχ₂_one⟩ :=
    exists_smooth_bump_of_compact_subset_open hφ₂_supp.isCompact hE₂ hφ₂_E
  have hle₁ : ∫ ξ : E2, φ₁ ξ ∂η₁ ≤ ∫ ξ : E2, χ₁ ξ ∂η₁ := by
    refine integral_mono (hφ₁_cont.integrable_of_hasCompactSupport hφ₁_supp)
      (hχ₁_smooth.continuous.integrable_of_hasCompactSupport hχ₁_supp) fun ξ => ?_
    by_cases hm' : ξ ∈ tsupport φ₁
    · rw [hχ₁_one ξ hm']; exact (hφ₁_bd ξ).2
    · rw [image_eq_zero_of_notMem_tsupport hm']; exact (hχ₁_bd ξ).1
  have hle₂ : ∫ ξ : E2, φ₂ ξ ∂η₂ ≤ ∫ ξ : E2, χ₂ ξ ∂η₂ := by
    refine integral_mono (hφ₂_cont.integrable_of_hasCompactSupport hφ₂_supp)
      (hχ₂_smooth.continuous.integrable_of_hasCompactSupport hχ₂_supp) fun ξ => ?_
    by_cases hm' : ξ ∈ tsupport φ₂
    · rw [hχ₂_one ξ hm']; exact (hφ₂_bd ξ).2
    · rw [image_eq_zero_of_notMem_tsupport hm']; exact (hχ₂_bd ξ).1
  refine le_trans (add_le_add hle₁ hle₂) ?_
  obtain ⟨W, hW⟩ := td.weight_bounds
  have htend := (hη₁_vague χ₁ hχ₁_smooth.continuous hχ₁_supp).add (hη₂_vague χ₂ hχ₂_smooth.continuous hχ₂_supp)
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
  let v : D.Layer → ℂ := fun l => ((Real.sqrt (layerWeight D l) : ℝ) : ℂ)
  have hJb := joint_bessel_smooth_diam td Sn v
    (m₁ := fun l => starRingEnd ℂ (m₁ l)) (m₂ := fun l => starRingEnd ℂ (m₂ l))
    (fun l => by rw [Complex.norm_conj]; exact hm₁ l)
    (fun l => by rw [Complex.norm_conj]; exact hm₂ l)
    ha (fun l => by rw [Complex.conj_conj]; exact hm_prod l)
    hE₁ hE₂ hd₁ hd₂ hdist
    hχ₁_supp hχ₁_smooth hχ₁_E hχ₁_bd hχ₂_supp hχ₂_smooth hχ₂_E hχ₂_bd
  have hrew₁ : (∫ ξ : E2, χ₁ ξ *
      ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * m₁ l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
      ∫ ξ : E2, χ₁ ξ * ‖∑ l ∈ Sn, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ (m₁ l)) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [v]; rw [Complex.conj_conj]
    have hsq : ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) =
        (layerWeight D l : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
    have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
        (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, ← hsq]; ring
  have hrew₂ : (∫ ξ : E2, χ₂ ξ *
      ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * m₂ l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
      ∫ ξ : E2, χ₂ ξ * ‖∑ l ∈ Sn, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ (m₂ l)) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [v]; rw [Complex.conj_conj]
    have hsq : ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) =
        (layerWeight D l : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
    have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
        (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, ← hsq]; ring
  have hsum_v : ∑ l ∈ Sn, ‖v l‖ ^ 2 = Z n := by
    rw [hZ_def n]; refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [v]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith [(hW l).1])]
  rw [← mul_add, hrew₁, hrew₂, inv_mul_le_iff₀ (hZ_pos n), mul_one, ← hsum_v]
  exact hJb

/-- Uniform local `L¹` bound on `closedBall 0 R` for normalized marked diffraction densities,
derived from `half_disk_bessel_smooth` via a finite open cover of `closedBall 0 R` by `1/4`-balls. -/
theorem local_L1_bound_of_bessel {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {S : Set D.Layer} {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : D.Layer → ℂ), (∀ l, ‖m l‖ ≤ 1) → ∀ n : ℕ,
      ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ),
        (Z n)⁻¹ * ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
          (layerWeight D l : ℂ) * m l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 ≤ C := by
  obtain ⟨W, hW⟩ := td.weight_bounds
  -- Cover `closedBall 0 r` by finitely many balls `ball c (1/4)`:
  obtain ⟨t, _, ht_fin, hcov⟩ := (isCompact_closedBall (0 : E2) (r : ℝ)).elim_finite_subcover_image
    (fun (c : E2) (_ : c ∈ Metric.closedBall (0 : E2) (r : ℝ)) => Metric.isOpen_ball (x := c) (ε := (1 / 4 : ℝ)))
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
  let F : Finset E2 := ht_fin.toFinset
  let χB : ∀ c : E2, ContDiffBump c := fun c => ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  let χ : E2 → E2 → ℝ := fun c => χB c
  refine ⟨(F.card : ℝ), Nat.cast_nonneg _, fun m hm n => ?_⟩
  set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
  let ρ : E2 → ℝ := fun ξ =>
    (Z n)⁻¹ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * m l *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hρ_cont : Continuous ρ :=
    continuous_const.mul ((continuous_sum_finset Sn fun l _ =>
      continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)
  have hρ_nn : ∀ ξ, 0 ≤ ρ ξ := fun ξ => mul_nonneg (inv_nonneg.mpr (hZ_pos n).le) (sq_nonneg _)
  have hpt : ∀ ξ : E2, (Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ ξ ≤ ∑ c ∈ F, χ c ξ * ρ ξ := fun ξ => by
    by_cases hmem : ξ ∈ Metric.closedBall (0 : E2) (r : ℝ)
    · rw [Set.indicator_of_mem hmem]
      have hcov_ξ := hcov hmem
      simp only [Set.mem_iUnion] at hcov_ξ
      obtain ⟨c₀, hc₀t, hξ_ball⟩ := hcov_ξ
      have h1 : χ c₀ ξ = 1 := (χB c₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hξ_ball)
      calc ρ ξ = χ c₀ ξ * ρ ξ := by rw [h1, one_mul]
        _ ≤ ∑ c ∈ F, χ c ξ * ρ ξ :=
            Finset.single_le_sum (fun c _ => mul_nonneg (χB c).nonneg (hρ_nn ξ))
              ((Set.Finite.mem_toFinset ht_fin).mpr hc₀t)
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (χB c).nonneg (hρ_nn ξ)
  have hint_ind : Integrable ((Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (hρ_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hint_c : ∀ c : E2, Integrable (fun ξ : E2 => χ c ξ * ρ ξ) volume := fun c =>
    ((χB c).continuous.mul hρ_cont).integrable_of_hasCompactSupport (χB c).hasCompactSupport.mul_right
  have hint_sum : Integrable (fun ξ : E2 => ∑ c ∈ F, χ c ξ * ρ ξ) volume := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hrew : (fun ξ : E2 => ∑ c ∈ insert a s, χ c ξ * ρ ξ) =
            fun ξ : E2 => χ a ξ * ρ ξ + ∑ c ∈ s, χ c ξ * ρ ξ := by
          funext ξ; exact Finset.sum_insert ha
        rw [hrew]
        exact (hint_c a).add ih
  calc ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), ρ ξ
      = ∫ ξ : E2, (Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ ξ :=
          (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
    _ ≤ ∫ ξ : E2, ∑ c ∈ F, χ c ξ * ρ ξ :=
          integral_mono hint_ind hint_sum hpt
    _ = ∑ c ∈ F, ∫ ξ : E2, χ c ξ * ρ ξ := integral_sum_finset F fun c _ => hint_c c
    _ ≤ ∑ _c ∈ F, (1 : ℝ) := Finset.sum_le_sum fun c _ => by
          let v : D.Layer → ℂ := fun l => ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m l
          have hsupp_sub : tsupport (χ c) ⊆ Metric.ball c (1 / 2) := by
            change tsupport (χB c) ⊆ _
            rw [(χB c).tsupport_eq]
            exact Metric.closedBall_subset_ball (by norm_num : (3 / 8 : ℝ) < 1 / 2)
          have hb := half_disk_bessel_smooth td Sn v (χ c)
            (χB c).hasCompactSupport (χB c).contDiff hsupp_sub
            (fun ξ => ⟨(χB c).nonneg, (χB c).le_one⟩)
          have hrew : (∫ ξ : E2, χ c ξ * ρ ξ) =
              (Z n)⁻¹ * ∫ ξ : E2, χ c ξ * ‖∑ l ∈ Sn, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
                Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp [ρ]; rw [mul_left_comm]; congr 4
            refine Finset.sum_congr rfl fun l _ => ?_
            dsimp [v]
            have hsq : ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) =
                (layerWeight D l : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
            have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
                (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [hexp, ← hsq]; ring
          have hsum_v : ∑ l ∈ Sn, ‖v l‖ ^ 2 ≤ Z n := by
            rw [hZ_def n]; refine Finset.sum_le_sum fun l _ => ?_
            dsimp [v]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
              Real.sq_sqrt (by linarith [(hW l).1])]
            have hm2 : ‖m l‖ ^ 2 ≤ 1 := by nlinarith [hm l, norm_nonneg (m l)]
            nlinarith [show (0 : ℝ) ≤ layerWeight D l by linarith [(hW l).1]]
          rw [hrew, inv_mul_le_iff₀ (hZ_pos n), mul_one]
          exact le_trans hb hsum_v
    _ = (F.card : ℝ) := by simp

end RotationsPlanar.SpectralTools
