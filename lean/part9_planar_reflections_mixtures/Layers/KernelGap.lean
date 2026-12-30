-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.ShortPair
public import Mathlib.Analysis.Fourier.Convolution

@[expose] public section
noncomputable section

namespace Layers
open Real FourierTransform MeasureTheory
open scoped InnerProductSpace InnerProduct Classical SchwartzMap ComplexConjugate ContDiff
  Pointwise Convolution

namespace ShortPair

/-! ## Pairing smooth disk kernels across a scalar gap

Modulation realizes a finite linear combination of kernel columns as a
single Fourier sample. Convolving its multiplier with the reflected
conjugate of a second multiplier gives a test for the scalar gap.
-/

variable {P : Type} {pos : P → E2} {s t z : ℝ} {m : P → ℂ}

private theorem fourier_as_integral (f : 𝓢(E2, ℂ)) (p : E2) :
    (𝓕 f) p = ∫ ξ, conj (Marks.chi p ξ) * f ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [Marks.chi, ← Marks.phase_neg]
  simp only [Marks.phase, neg_mul, smul_eq_mul]

private theorem chi_smooth (q : E2) : ContDiff ℝ ∞ (Marks.chi q) := by
  have hi : ContDiff ℝ ∞ (fun ξ => ⟪ξ, q⟫_ℝ) := by
    simp_rw [real_inner_comm q _]
    exact (innerSL ℝ q).contDiff
  have hr := (contDiff_const (c := 2 * π)).mul hi
  exact ((Complex.ofRealCLM.contDiff.comp hr).mul contDiff_const).cexp

private theorem compact_in_ball {f : E2 → ℂ}
    (hf : tsupport f ⊆ Metric.ball (0 : E2) s) : HasCompactSupport f :=
  (isCompact_closedBall (0 : E2) s).of_isClosed_subset (isClosed_tsupport _)
    (hf.trans Metric.ball_subset_closedBall)

/-- Multiplication by each character preserves the multiplier's support.
Multiplication by their weighted sum cannot enlarge it. The positive
character compensates for the minus sign in the Fourier kernel. -/
theorem liftDisk_fourier (pos : P → E2) (u : ℝ) (d : Disk s) (S : Finset P) (v : S → ℂ) :
    ∃ f : 𝓢(E2, ℂ), tsupport f ⊆ tsupport d.φ ∧
      ∀ p, (𝓕 f) (pos p) = liftDisk pos u d S v p := by
  let a := fun ξ : E2 => ∑ q : S, Marks.chi (pos q) ξ * (v q / (u : ℂ))
  have ha : ContDiff ℝ ∞ a := by
    apply ContDiff.sum
    intro q _
    exact (chi_smooth _).mul contDiff_const
  let f := fun ξ => a ξ * d.φ ξ
  have hd : ContDiff ℝ ∞ f := ha.mul d.φ.smooth'
  have hsub : tsupport f ⊆ tsupport d.φ := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro ξ hξ
    exact subset_tsupport _ (show d.φ ξ ≠ 0 from fun h => hξ (by simp [f, h]))
  have hc := compact_in_ball d.support
  have hfc : HasCompactSupport f := hc.mul_left
  refine ⟨hfc.toSchwartzMap hd, hsub, fun p => ?_⟩
  simp only [fourier_as_integral, HasCompactSupport.toSchwartzMap_toFun, f, a, Finset.sum_mul,
    Finset.mul_sum, liftDisk, kernel, Matrix.of_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro q _
    rw [← integral_div, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [Marks.chi, inner_sub_right, mul_sub, Marks.phase_sub, map_mul,
      starRingEnd_self_apply]
    ring
  · intro q _
    have hp : Continuous (fun ξ => conj (Marks.chi (pos p) ξ)) :=
      Complex.conjCLE.continuous.comp (chi_smooth _).continuous
    exact (hp.mul (((chi_smooth _).continuous.mul continuous_const).mul
      d.φ.continuous)).integrable_of_hasCompactSupport hc.mul_left.mul_left

private theorem reflect_multiplier (g : 𝓢(E2, ℂ))
    (hg : tsupport g ⊆ Metric.ball (0 : E2) t) :
    ∃ k : 𝓢(E2, ℂ), tsupport k ⊆ Metric.ball (0 : E2) t ∧
      ∀ p, (𝓕 k) p = conj ((𝓕 g) p) := by
  let k := fun ξ => conj (g (-ξ))
  have hd : ContDiff ℝ ∞ k :=
    Complex.conjCLE.contDiff.comp (g.smooth'.comp contDiff_neg)
  have hs : tsupport k ⊆ -tsupport g := by
    refine closure_minimal ?_ (isClosed_tsupport g).neg
    intro ξ hξ
    change -ξ ∈ tsupport g
    exact subset_tsupport _ (show g (-ξ) ≠ 0 from fun h => hξ (by simp [k, h]))
  have hkt : tsupport k ⊆ Metric.ball (0 : E2) t := by
    intro ξ hξ
    simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hg (show -ξ ∈ tsupport g
      from hs hξ)
  have hk := compact_in_ball hkt
  refine ⟨hk.toSchwartzMap hd, hkt, fun p => ?_⟩
  rw [fourier_as_integral, fourier_as_integral, ← integral_conj, ← integral_neg_eq_self
    (fun ξ => conj (Marks.chi p ξ) * (hk.toSchwartzMap hd) ξ) volume]
  simp only [HasCompactSupport.toSchwartzMap_toFun, k, Marks.chi_neg, neg_neg, map_mul]

/-- The two topological supports have compact sum after reflection.
Its points satisfy the strict disk inequality even when the radii
sum to exactly the gap radius. -/
theorem Gap.disk_pairing (hm : Gap pos z m) (hsep : s + t ≤ √(max 0 (1-z)))
    (f g : 𝓢(E2, ℂ)) (hf : tsupport f ⊆ Metric.ball (0 : E2) s)
    (hg : tsupport g ⊆ Metric.ball (0 : E2) t) :
    HasSum (fun p => m p * (𝓕 f) (pos p) * conj ((𝓕 g) (pos p))) 0 := by
  obtain ⟨k, hk, hkf⟩ := reflect_multiplier g hg
  let B := ContinuousLinearMap.mul ℂ ℂ
  let φ := SchwartzMap.convolution B f k
  have hc : IsCompact (tsupport f + tsupport k) :=
    IsCompact.add (compact_in_ball hf) (compact_in_ball hk)
  have hs : tsupport φ ⊆ tsupport f + tsupport k := by
    refine closure_minimal ?_ hc.isClosed
    have he : (φ : E2 → ℂ) = (f ⋆[B] k) := funext (SchwartzMap.convolution_apply B f k)
    rw [he]
    exact (support_convolution_subset B).trans
      (Set.add_subset_add (subset_tsupport _) (subset_tsupport _))
  have ht : Test z φ := by
    refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
    rintro _ ⟨ξ, hξ, η, hη, rfl⟩
    have h₁ := hf hξ
    have h₂ := hk hη
    simp only [Metric.mem_ball, dist_zero_right] at h₁ h₂ ⊢
    exact ((norm_add_le ξ η).trans_lt (add_lt_add h₁ h₂)).trans_le hsep
  refine (hm φ ht).congr_fun fun p => ?_
  simp only [φ, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    B, ContinuousLinearMap.mul_apply', hkf]
  ring

/-- The full complex pairing works for different windows and disk radii,
using only the marked gap and the radius bound. -/
theorem Gap.liftDisk_pairing (hm : Gap pos z m) (hsep : s + t ≤ √(max 0 (1-z)))
    (u : ℝ) (d : Disk s) (e : Disk t) (S T : Finset P) (v : S → ℂ) (w : T → ℂ) :
    HasSum (fun p => m p * liftDisk pos u d S v p * conj (liftDisk pos u e T w p)) 0 := by
  obtain ⟨f, hf, hv⟩ := liftDisk_fourier pos u d S v
  obtain ⟨g, hg, hw⟩ := liftDisk_fourier pos u e T w
  simpa only [hv, hw] using hm.disk_pairing hsep f g (hf.trans d.support) (hg.trans e.support)

/-- The scalar gap pairing used in the grouped row estimate of §8.2. -/
theorem zScalarPairing : ZScalarPairing := by
  intro P pos u _ _ s _ _ d S z hsep m _ hm v w
  rw [two_mul] at hsep
  have h := hm.liftDisk_pairing hsep u d d S S v w
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.zero_re] using
    h.map Complex.reCLM Complex.reCLM.continuous

end ShortPair
end Layers
