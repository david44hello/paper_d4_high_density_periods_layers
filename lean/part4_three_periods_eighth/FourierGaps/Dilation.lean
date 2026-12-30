-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Normalization

@[expose] public section
noncomputable section
namespace FourierGaps

open D4GaussianOptimality MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap

set_option autoImplicit false

/-- The real Fourier transform of the Gaussian on `E4`. -/
def gaussianFourierWeight (a : ℝ) (ξ : E4) : ℝ :=
  (Real.pi / a) ^ 2 * gaussian (Real.pi ^ 2 / a) ξ

/-- The positive exponential character used in Fourier inversion. -/
def motifPhase (x ξ : E4) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)

private lemma gaussian_le_of_parameter_le {a b : ℝ} (h : a ≤ b) (x : E4) :
    gaussian b x ≤ gaussian a x := by
  unfold gaussian
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))

theorem gaussian_dilation (a d : ℝ) (x : E4) :
    gaussian a (d • x) = gaussian (a * d ^ 2) x := by
  unfold gaussian
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc, neg_mul]

/-- The Fourier weight under contraction is bounded by the inverse
fourth power of the contraction factor times the original weight. -/
theorem gaussianFourierWeight_dilation {a d : ℝ} (ha : 0 < a)
    (hd : 0 < d) (hd' : d ≤ 1) (ξ : E4) :
    gaussianFourierWeight (a * d ^ 2) ξ ≤
      (d ^ 4)⁻¹ * gaussianFourierWeight a ξ := by
  have hd2 : d ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hd.le hd' 2
  have had : a * d ^ 2 ≤ a :=
    mul_le_of_le_one_right ha.le hd2
  have hfreq : Real.pi ^ 2 / a ≤ Real.pi ^ 2 / (a * d ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) had
  have hcoeff : (Real.pi / (a * d ^ 2)) ^ 2 =
      (d ^ 4)⁻¹ * (Real.pi / a) ^ 2 := by
    field_simp
  unfold gaussianFourierWeight
  rw [← mul_assoc ((d ^ 4)⁻¹) ((Real.pi / a) ^ 2), ← hcoeff]
  exact mul_le_mul_of_nonneg_left
    (gaussian_le_of_parameter_le hfreq ξ) (sq_nonneg _)

/-- The sum over ordered pairs of labels is the squared modulus
of the exponential sum, with all multiplicities retained. -/
private lemma motifPhase_sum {I : Type} [Fintype I] (p : I → E4) (ξ : E4) :
    (∑ i, ∑ j, motifPhase (p i - p j) ξ) =
      ((‖∑ i, motifPhase (p i) ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold motifPhase
  rw [inner_sub_left, ← Complex.exp_conj, ← Complex.exp_add,
    map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma integrable_motif_sum {I : Type} (s : Finset I)
    (f : I → E4 → ℂ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun ξ : E4 => ∑ i ∈ s, f i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have heq : (fun ξ : E4 => ∑ j ∈ insert i s, f j ξ) =
        fun ξ : E4 => f i ξ + ∑ j ∈ s, f j ξ := by
      funext ξ
      exact Finset.sum_insert hi
    rw [heq]
    exact (hf i).add ih

/-- Fourier inversion for the Gaussian energy of a finite labelled motif.
The spectral integrand is integrable, including for motifs with coincident
points and for the empty motif. -/
theorem finite_gaussian_fourier {I : Type} [Fintype I] (p : I → E4)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : E4 =>
      gaussianFourierWeight a ξ * ‖∑ i, motifPhase (p i) ξ‖ ^ 2) ∧
    (∑ i, ∑ j, gaussian a (p i - p j)) =
      ∫ ξ : E4, gaussianFourierWeight a ξ *
        ‖∑ i, motifPhase (p i) ξ‖ ^ 2 := by
  let G : 𝓢(E4, ℂ) := 𝓕 (gaussianSchwartz a ha)
  have hG : ∀ ξ : E4, G ξ = (gaussianFourierWeight a ξ : ℂ) :=
    fourier_gaussianSchwartz a ha
  have hGinv : 𝓕⁻ G = gaussianSchwartz a ha :=
    FourierTransform.fourierInv_fourier_eq (gaussianSchwartz a ha)
  let F (z ξ : E4) : ℂ := motifPhase z ξ * G ξ
  have hF (z : E4) : Integrable (F z) := by
    dsimp only [F, motifPhase]
    refine G.integrable.norm.mono'
      (((Continuous.cexp (by fun_prop)).mul G.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hinv (z : E4) :
      (gaussian a z : ℂ) = ∫ ξ : E4, F z ξ := by
    have he : (𝓕⁻ G) z = (gaussian a z : ℂ) := by
      rw [hGinv, gaussianSchwartz_apply, gaussian]
    rw [← he, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [F, motifPhase]
    rw [smul_eq_mul, real_inner_comm]
  have hrow (i : I) :
      Integrable (fun ξ : E4 => ∑ j, F (p i - p j) ξ) :=
    integrable_motif_sum (Finset.univ : Finset I)
      (fun j => F (p i - p j)) (fun j => hF (p i - p j))
  have htotal :
      Integrable (fun ξ : E4 => ∑ i, ∑ j, F (p i - p j) ξ) :=
    integrable_motif_sum (Finset.univ : Finset I)
      (fun i ξ => ∑ j, F (p i - p j) ξ) hrow
  have hsum (ξ : E4) :
      (∑ i, ∑ j, F (p i - p j) ξ) =
        ((gaussianFourierWeight a ξ *
          ‖∑ i, motifPhase (p i) ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [F, ← Finset.sum_mul]
    rw [motifPhase_sum p ξ, hG ξ, mul_comm, ← Complex.ofReal_mul]
  constructor
  · refine htotal.norm.congr (Filter.Eventually.of_forall fun ξ => ?_)
    have hnn : 0 ≤ gaussianFourierWeight a ξ *
        ‖∑ i, motifPhase (p i) ξ‖ ^ 2 := by
      unfold gaussianFourierWeight gaussian
      positivity
    change ‖∑ i, ∑ j, F (p i - p j) ξ‖ =
      gaussianFourierWeight a ξ * ‖∑ i, motifPhase (p i) ξ‖ ^ 2
    rw [hsum ξ, Complex.norm_real, Real.norm_of_nonneg hnn]
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_sum]
    simp_rw [hinv, ← hsum]
    rw [integral_finsetSum (Finset.univ : Finset I) fun i _ => hrow i]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_finsetSum (Finset.univ : Finset I)
      fun j _ => hF (p i - p j)).symm

/-- Contraction of any finite labelled motif increases its Gaussian
energy by at most the inverse fourth power of the contraction factor. -/
theorem finite_dilation {I : Type} [Fintype I] (p : I → E4)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1) :
    (∑ i, ∑ j, gaussian a (d • (p i - p j))) ≤
      (d ^ 4)⁻¹ * ∑ i, ∑ j, gaussian a (p i - p j) := by
  have had : 0 < a * d ^ 2 := mul_pos ha (pow_pos hd 2)
  obtain ⟨hintd, heqd⟩ := finite_gaussian_fourier p had
  obtain ⟨hinta, heqa⟩ := finite_gaussian_fourier p ha
  simp_rw [gaussian_dilation a d]
  rw [heqd, heqa, ← integral_const_mul]
  refine integral_mono hintd (hinta.const_mul ((d ^ 4)⁻¹)) fun ξ => ?_
  rw [← mul_assoc ((d ^ 4)⁻¹) (gaussianFourierWeight a ξ)]
  exact mul_le_mul_of_nonneg_right
    (gaussianFourierWeight_dilation ha hd hd' ξ) (sq_nonneg _)

/-- Expansion decreases the Gaussian energy term by term. -/
theorem finite_dilation_of_one_le {I : Type} [Fintype I] (p : I → E4)
    {a d : ℝ} (ha : 0 < a) (hd : 1 ≤ d) :
    (∑ i, ∑ j, gaussian a (d • (p i - p j))) ≤
      ∑ i, ∑ j, gaussian a (p i - p j) := by
  have had : a ≤ a * d ^ 2 :=
    le_mul_of_one_le_right ha.le (one_le_pow₀ hd)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [gaussian_dilation]
  exact gaussian_le_of_parameter_le had (p i - p j)

/-- The uniform Gaussian energy bound for every positive dilation. -/
theorem finite_dilation_max {I : Type} [Fintype I] (p : I → E4)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    (∑ i, ∑ j, gaussian a (d • (p i - p j))) ≤
      max 1 (d ^ 4)⁻¹ * ∑ i, ∑ j, gaussian a (p i - p j) := by
  have hnn : 0 ≤ ∑ i, ∑ j, gaussian a (p i - p j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold gaussian
    exact Real.exp_nonneg _
  rcases le_total d 1 with hd' | hd'
  · exact (finite_dilation p ha hd hd').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)
  · exact (finite_dilation_of_one_le p ha hd').trans
      (le_mul_of_one_le_left hnn (le_max_left _ _))

end FourierGaps
