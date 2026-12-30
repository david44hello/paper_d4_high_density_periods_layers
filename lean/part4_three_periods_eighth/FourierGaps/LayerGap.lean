-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LayerPoisson
public import FourierGaps.ModeLimit
public import FourierGaps.BeamTest
public import FourierGaps.HeightCount
public import FourierGaps.BoundedLayers
public import FourierGaps.GapWitness

/-!
# Fourier gaps of the height measures
Version 1.00. Test a shrinking disk around one horizontal frequency and
pass to the limit at fixed vertical test. Repetitions are kept throughout.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter FourierTransform
open scoped InnerProductSpace Classical SchwartzMap Topology

variable {I : Type} {X : Config} {v y : E4} {p : I → E4} {b : I → Frame} {M u r : ℝ}

private theorem aggregate_layers (hu : 0 < u) (h : ∀ i, NormalFrame v (b i))
    (hc : ∀ i, covol (b i) = 2 * u) (e : I × (Fin 3 → ℤ) ≃ X.Site)
    (he : ∀ i n, X.pos (e (i,n)) = p i + shift (b i) n)
    (hg : X.UnitGap) {χ : E4 → ℂ} {φ : 𝓢(ℝ, ℂ)} (hs : tsupport φ ⊆ Set.Ioo (-1) 1)
    (hχ : ∀ i, ∀ w ∈ spectrum3 v (b i), ∀ z ∈ spectrum3 v (b i),
      χ w ≠ 0 → χ z ≠ 0 → w = z)
    (f : 𝓢(E4, ℂ)) (hf : ∀ x, f x = beam v χ φ x)
    (hk : HasCompactSupport f) (hsub : tsupport f ⊆ Metric.ball (0:E4) 1) :
    (∑' i, modePick v (b i) (p i) χ * (𝓕 φ) ⟪v,p i⟫_ℝ) =
      (u : ℂ) * χ 0 * φ 0 := by
  have hw := hg f hk hsub
  let F (a : I × (Fin 3 → ℤ)) := (𝓕 f) (X.pos (e a))
  have ht : Summable F := hw.summable.comp_injective e.injective
  have ht' : (∑' i, ∑' n : Fin 3 → ℤ, F (i,n)) = (1/2:ℂ) * f 0 := by
    rw [← ht.tsum_prod]
    exact (e.tsum_eq (fun j => (𝓕 f) (X.pos j))).trans hw.tsum_eq
  have hl (i : I) : (∑' n, F (i,n)) = ((2:ℂ)*u)⁻¹ *
      (modePick v (b i) (p i) χ * (𝓕 φ) ⟪v,p i⟫_ℝ) := by
    simp only [F, he]
    rw [layer_poisson (h i) (p i) hs (hχ i) f hf, hc, mul_assoc]
    push_cast
    rfl
  simp_rw [hl] at ht'
  rw [tsum_mul_left, hf 0, beam, horizontal, inner_zero_right, zero_smul,
    sub_zero, neg_zero] at ht'
  have hu' : (2:ℂ)*u ≠ 0 := by exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne')
  have hz := congrArg (fun z : ℂ => (2*u:ℂ) * z) ht'
  rw [mul_inv_cancel_left₀ hu'] at hz
  rw [hz]
  ring

/-- The phase is zero on each layer whose reciprocal lattice omits the label. -/
theorem layer_gap (hu : 0 < u) (hv : ‖v‖ = 1) (hm : 0 < M)
    (h : ∀ i, NormalFrame v (b i)) (hc : ∀ i, covol (b i) = 2 * u)
    (hb : ∀ i, ‖b i‖ ≤ M) (e : I × (Fin 3 → ℤ) ≃ X.Site)
    (he : ∀ i n, X.pos (e (i,n)) = p i + shift (b i) n)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hy : ⟪v,y⟫_ℝ = 0) (hr : 0 < r) (hry : ‖y‖ ^ 2 + r ^ 2 = 1) :
    heightGap (fun i => ⟪v,p i⟫_ℝ) (fun i => modeAt v (b i) (p i) y)
      (if y = 0 then u else 0) r := by
  intro φ hk hs
  have hs' : tsupport φ ⊆ Set.Ioo (-1) 1 := by
    have hle : r ≤ 1 := by nlinarith only [hry,sq_nonneg ‖y‖]
    exact hs.trans (Set.Ioo_subset_Ioo (neg_le_neg hle) hle)
  obtain ⟨δ,hd,hf⟩ := beam_test hv hy hr hry φ hk hs
  obtain ⟨ε,hε,hlim⟩ := narrow_tests hd hm y
  choose χ f heq hcompact hsub h0 h1 hsmall using
    fun n => hf (ε n) (hε n).1 (hε n).2.1
  have hlim' (a : ℝ) (ha : 0 < a) :
      ∀ᶠ n in atTop, ∀ x, χ n x ≠ 0 → dist x y < a := by
    filter_upwards [hlim.eventually (gt_mem_nhds ha)] with n hn x hx
    exact (hsmall n x hx).trans hn
  refine mode_limit h hm hb p y χ h0 h1 hlim' (fun i => (𝓕 φ) ⟪v,p i⟫_ℝ)
    ((heights_tb e he ht h hb).test (𝓕 φ)) _ ?_
  intro n
  have hχ (i) (w : E4) (hw : w ∈ spectrum3 v (b i)) (z : E4)
      (hz : z ∈ spectrum3 v (b i)) (hw' : χ n w ≠ 0) (hz' : χ n z ≠ 0) : w = z := by
    apply (h i).isolate (hb i) hw hz
    have hlt : dist w z ≤ 2 * ε n := by
      linarith only [dist_triangle_right w z y,hsmall n w hw',hsmall n z hz']
    exact (mul_le_mul_of_nonneg_right hlt hm.le).trans_lt (hε n).2.2.1
  rw [aggregate_layers hu h hc e he hg hs' hχ (f n) (heq n) (hcompact n) (hsub n)]
  by_cases hz : y = 0
  · subst y
    simp [h0]
  · have hzero : χ n 0 = 0 := by
      by_contra hne
      have hd' := hsmall n 0 hne
      rw [dist_zero_left] at hd'
      exact (hε n).2.2.2 hz |>.not_gt hd'
    simp [hzero,hz]

end FourierGaps
