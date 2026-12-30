-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Stack
public import FourierGaps.LowerLabel
public import FourierGaps.DoubleSign
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Section 2: Variable-width sampling inequality (2)
Version 1.00. Proves that for a three-period unit-gap stack `D` of covolume `2u`,
any finite list of distinct horizontal reciprocal labels `y_i ∈ P` with positive
interval widths `ℓ_i ∈ (0, 1]` satisfying `ℓ_i + ℓ_j ≤ 2√(1 - |y_i - y_j|²)` (for `i ≠ j`)
obeys `∑_i ℓ_i ≤ u`.
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps Line Real MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap ComplexConjugate Classical ContDiff

/-- Even real smooth bump on `ℝ` equal to `1` on `[-rIn, rIn]` and `0` outside `(-rOut, rOut)`,
bundled as a complex-valued Schwartz function. -/
private def realBumpSchwartz (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) : 𝓢(ℝ, ℂ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, h1, h2⟩
  let f : ℝ → ℂ := fun s => ((b s : ℝ) : ℂ)
  have hf_sub : tsupport f ⊆ Set.Icc (-rOut) rOut := by
    refine closure_minimal (fun s hs => ?_) isClosed_Icc
    change f s ≠ 0 at hs
    have hlt : |s| < rOut := lt_of_not_ge fun hge => hs <| by
      change ((b s : ℝ) : ℂ) = 0
      rw [b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hge), Complex.ofReal_zero]
    exact abs_le.mp hlt.le
  have hf_compact : HasCompactSupport f :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f) hf_sub
  have hf_smooth : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  HasCompactSupport.toSchwartzMap (f := f) hf_compact hf_smooth

/-- Pointwise product of two complex Schwartz functions on `ℝ`. -/
private def mulSchwartz (f g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) g.hasTemperateGrowth f

private lemma mulSchwartz_apply (f g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    mulSchwartz f g x = f x * g x := rfl

/-- Convolution of two Schwartz functions `φ, ψ : 𝓢(ℝ, ℂ)` defined via
Fourier inversion `𝓕⁻ (𝓕 φ * 𝓕 ψ)`. Its Fourier transform is `(𝓕 φ) * (𝓕 ψ)` and its
pointwise value is `∫ τ, φ τ * ψ (s - τ)`. -/
private def convSchwartz (φ ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (mulSchwartz (𝓕 φ) (𝓕 ψ))

private lemma fourier_convSchwartz (φ ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (𝓕 (convSchwartz φ ψ)) t = (𝓕 φ) t * (𝓕 ψ) t := by
  unfold convSchwartz
  rw [FourierTransform.fourier_fourierInv_eq]
  exact mulSchwartz_apply (𝓕 φ) (𝓕 ψ) t

private lemma convSchwartz_apply (φ ψ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    convSchwartz φ ψ s = ∫ τ : ℝ, φ τ * ψ (s - τ) := by
  unfold convSchwartz
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  have h1 : ∀ ξ : ℝ,
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ s) * Complex.I) • mulSchwartz (𝓕 φ) (𝓕 ψ) ξ =
      ∫ τ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ (s - τ)) * Complex.I) • (φ τ * (𝓕 ψ) ξ) := by
    intro ξ
    rw [mulSchwartz_apply, SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul,
      ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only
    simp only [smul_eq_mul, Real.inner_apply]
    have hexp : Complex.exp (↑(2 * Real.pi * (ξ * s)) * Complex.I) *
        Complex.exp (↑(-2 * Real.pi * (τ * ξ)) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * (ξ * (s - τ))) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (φ τ * (𝓕 ψ) ξ) * hexp
  simp_rw [h1]
  have hint : Integrable (Function.uncurry fun (ξ τ : ℝ) =>
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ (s - τ)) * Complex.I) • (φ τ * (𝓕 ψ) ξ))
      (volume.prod volume) := by
    have hnorm : ∀ p : ℝ × ℝ,
        ‖Complex.exp (↑(2 * Real.pi * inner ℝ p.1 (s - p.2)) * Complex.I) • (φ p.2 * (𝓕 ψ) p.1)‖ =
        ‖(𝓕 ψ) p.1‖ * ‖φ p.2‖ := fun p => by
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, mul_comm]
    have hprod : Integrable (fun p : ℝ × ℝ => ‖(𝓕 ψ) p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
      (𝓕 ψ).integrable.norm.mul_prod φ.integrable.norm
    refine hprod.mono ?_ (Filter.Eventually.of_forall fun p => by
      dsimp only [Function.uncurry]
      rw [hnorm p, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
    refine Continuous.aestronglyMeasurable ?_
    change Continuous fun p : ℝ × ℝ =>
      Complex.exp (↑(2 * Real.pi * inner ℝ p.1 (s - p.2)) * Complex.I) * (φ p.2 * (𝓕 ψ) p.1)
    refine Continuous.mul ?_ ?_
    · refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
      exact continuous_const.mul
        (continuous_inner.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)))
    · exact (φ.continuous.comp continuous_snd).mul ((𝓕 ψ).continuous.comp continuous_fst)
  rw [MeasureTheory.integral_integral_swap hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  dsimp only
  have h2 : (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ (s - τ)) * Complex.I) •
      (φ τ * (𝓕 ψ) ξ)) =
      φ τ * ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ ξ (s - τ)) * Complex.I) • (𝓕 ψ) ξ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [smul_eq_mul]; ring
  rw [h2]
  congr 1
  rw [← Real.fourierInv_eq', ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

private lemma convSchwartz_tsupport_subset (φ ψ : 𝓢(ℝ, ℂ)) {a b : ℝ}
    (hφ : tsupport (φ : ℝ → ℂ) ⊆ Set.Icc (-a) a)
    (hψ : tsupport (ψ : ℝ → ℂ) ⊆ Set.Icc (-b) b) :
    tsupport (convSchwartz φ ψ : ℝ → ℂ) ⊆ Set.Icc (-(a + b)) (a + b) := by
  refine closure_minimal (fun s hs => ?_) isClosed_Icc
  change convSchwartz φ ψ s ≠ 0 at hs
  by_contra hnot
  apply hs
  rw [convSchwartz_apply]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun τ => ?_)
  change φ τ * ψ (s - τ) = 0
  by_cases hτ : τ ∈ Set.Icc (-a) a
  · have hsub : s - τ ∉ Set.Icc (-b) b := by
      intro hm
      apply hnot
      exact ⟨by linarith [hτ.1, hm.1], by linarith [hτ.2, hm.2]⟩
    have hz : ψ (s - τ) = 0 := image_eq_zero_of_notMem_tsupport fun h => hsub (hψ h)
    rw [hz, mul_zero]
  · have hz : φ τ = 0 := image_eq_zero_of_notMem_tsupport fun h => hτ (hφ h)
    rw [hz, zero_mul]

private lemma realBump_fourier_real (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) (t : ℝ) :
    conj ((𝓕 (realBumpSchwartz rIn rOut h1 h2)) t) = (𝓕 (realBumpSchwartz rIn rOut h1 h2)) t := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  have hchange := MeasureTheory.integral_neg_eq_self
    (fun x : ℝ => conj (Complex.exp (↑(-2 * Real.pi * inner ℝ x t) * Complex.I) • (realBumpSchwartz rIn rOut h1 h2) x))
    volume
  rw [← hchange]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have heven : (realBumpSchwartz rIn rOut h1 h2) (-x) = (realBumpSchwartz rIn rOut h1 h2) x := by
    change (((⟨rIn, rOut, h1, h2⟩ : ContDiffBump (0 : ℝ)) (-x) : ℝ) : ℂ) = _
    congr 1
    exact ContDiffBump.neg _ x
  have hreal : conj ((realBumpSchwartz rIn rOut h1 h2) x) = (realBumpSchwartz rIn rOut h1 h2) x := by
    change conj (((⟨rIn, rOut, h1, h2⟩ : ContDiffBump (0 : ℝ)) x : ℝ) : ℂ) = _
    exact Complex.conj_ofReal _
  simp only [heven, smul_eq_mul, map_mul, hreal, Real.inner_apply]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private lemma realBump_fourier_zero (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) :
    ((𝓕 (realBumpSchwartz rIn rOut h1 h2)) 0).re ≥ 2 * rIn := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, h1, h2⟩
  have hval : (∫ x : ℝ, (realBumpSchwartz rIn rOut h1 h2) x) = ((∫ x : ℝ, b x : ℝ) : ℂ) :=
    integral_ofReal
  rw [hval, Complex.ofReal_re]
  have hint : Integrable (fun x : ℝ => b x) volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hnonneg : ∀ x : ℝ, 0 ≤ b x := fun x => b.nonneg' x
  have hind : Integrable ((Set.Icc (-rIn) rIn).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hle : ∀ x : ℝ, (Set.Icc (-rIn) rIn).indicator (fun _ : ℝ => (1 : ℝ)) x ≤ b x := by
    intro x
    by_cases hx : x ∈ Set.Icc (-rIn) rIn
    · rw [Set.indicator_of_mem hx]
      have h1' : b x = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact hx)
      linarith
    · rw [Set.indicator_of_notMem hx]
      exact hnonneg x
  have hi := MeasureTheory.integral_mono hind hint hle
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one] at hi
  linarith

private lemma realBump_sq_integral_le (rIn rOut : ℝ) (h1 : 0 < rIn) (h2 : rIn < rOut) :
    (convSchwartz (realBumpSchwartz rIn rOut h1 h2) (realBumpSchwartz rIn rOut h1 h2) 0).re ≤ 2 * rOut := by
  rw [convSchwartz_apply]
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, h1, h2⟩
  have hval : (∫ τ : ℝ, (realBumpSchwartz rIn rOut h1 h2) τ * (realBumpSchwartz rIn rOut h1 h2) (0 - τ)) =
      ((∫ τ : ℝ, (b τ) ^ 2 : ℝ) : ℂ) := by
    have hfun : (fun τ : ℝ => (realBumpSchwartz rIn rOut h1 h2) τ * (realBumpSchwartz rIn rOut h1 h2) (0 - τ)) =
        fun τ : ℝ => (((b τ) ^ 2 : ℝ) : ℂ) := by
      funext τ
      have hev : b (0 - τ) = b τ := by rw [zero_sub]; exact b.neg τ
      change ((b τ : ℝ) : ℂ) * ((b (0 - τ) : ℝ) : ℂ) = _
      rw [hev, sq, Complex.ofReal_mul]
    rw [hfun]
    exact integral_ofReal
  rw [hval, Complex.ofReal_re]
  have hcsq : HasCompactSupport (fun τ : ℝ => (b τ) ^ 2) := by
    have : (fun τ : ℝ => (b τ) ^ 2) = fun τ => b τ * b τ := by funext τ; ring
    rw [this]; exact b.hasCompactSupport.mul_left
  have hint : Integrable (fun τ : ℝ => (b τ) ^ 2) volume :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport hcsq
  have hind : Integrable ((Set.Icc (-rOut) rOut).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hle : ∀ τ : ℝ, (b τ) ^ 2 ≤ (Set.Icc (-rOut) rOut).indicator (fun _ : ℝ => (1 : ℝ)) τ := by
    intro τ
    by_cases hτ : τ ∈ Set.Icc (-rOut) rOut
    · rw [Set.indicator_of_mem hτ]
      have h0 : 0 ≤ b τ := b.nonneg' τ
      have h1' : b τ ≤ 1 := b.le_one
      nlinarith
    · rw [Set.indicator_of_notMem hτ]
      have hge : rOut ≤ |τ| := by
        by_contra! hlt
        exact hτ (abs_le.mp hlt.le)
      rw [b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hge)]
      norm_num
  have hi := MeasureTheory.integral_mono hint hind hle
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, mul_one] at hi
  linarith

/-- Modulate a compactly supported Schwartz function `ψ` by `freq t₀ x = exp(2π i t₀ x)` so
`(𝓕 ψ_mod) ξ = (𝓕 ψ) (ξ - t₀)` and `ψ_mod 0 = ψ 0`. -/
private theorem modulate_schwartz (ψ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport (ψ : ℝ → ℂ)) (t₀ : ℝ) :
    ∃ ψm : 𝓢(ℝ, ℂ), HasCompactSupport (ψm : ℝ → ℂ) ∧
      tsupport (ψm : ℝ → ℂ) ⊆ tsupport (ψ : ℝ → ℂ) ∧
      ψm 0 = ψ 0 ∧
      ∀ ξ : ℝ, (𝓕 ψm) ξ = (𝓕 ψ) (ξ - t₀) := by
  let m (x : ℝ) := freq t₀ (x : ℂ)
  have hm : ContDiff ℝ ∞ m := by
    have hx : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold m freq
    exact (contDiff_const.mul hx).cexp
  have hk : HasCompactSupport (m * (ψ : ℝ → ℂ)) := hc.mul_left
  let ψm : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hk (hm.mul (ψ.smooth ⊤))
  have he (x : ℝ) : ψm x = freq t₀ (x : ℂ) * ψ x := rfl
  refine ⟨ψm, hk, ?_, ?_, fun ξ => ?_⟩
  · refine closure_minimal (fun x hx => subset_closure ?_) (isClosed_tsupport _)
    change freq t₀ (x : ℂ) * ψ x ≠ 0 at hx
    exact right_ne_zero_of_mul hx
  · rw [he 0, freq]; simp
  · rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [he, freq, smul_eq_mul, Real.inner_apply]
    rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 1; congr 1
    push_cast; ring

private lemma list_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] (l : List α) :
    l.sum = ∑ k : Fin l.length, l.get k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]
    rfl

/-- Section 2, Equation (2): Variable-width sampling inequality `∑_i ℓ_i ≤ u` for any finite
list of distinct horizontal reciprocal labels `y_i ∈ spectrum3 D.v b` and positive interval
lengths `ℓ_i ∈ (0, 1]` satisfying `(ℓ_i + ℓ_j)² ≤ 4(1 - ‖y_i - y_j‖²)` and `‖y_i - y_j‖ < 1`
for all distinct pairs. -/
theorem variable_width_sampling {X : Config} {u : ℝ} (D : Stack X u) (b : Frame)
    (hfix : ∀ i, D.b i = b) (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (ps : List (E4 × ℝ))
    (hmem : ∀ p ∈ ps, p.1 ∈ spectrum3 D.v b ∧ 0 < p.2 ∧ p.2 ≤ 1)
    (hnodup : (ps.map Prod.fst).Nodup)
    (hpair : ps.Pairwise (fun p q => ‖p.1 - q.1‖ < 1 ∧ (p.2 + q.2) ^ 2 ≤ 4 * (1 - ‖p.1 - q.1‖ ^ 2))) :
    (ps.map Prod.snd).sum ≤ u := by
  by_cases hnil : ps = []
  · subst hnil; simp [hu.le]
  have hlen_pos_nat : 0 < ps.length := List.length_pos_of_ne_nil hnil
  have hneI : Nonempty D.I := by
    obtain ⟨site⟩ := gap_site hg
    exact ⟨(D.e.symm site).1⟩
  obtain ⟨i₀⟩ := hneI
  set S := (ps.map Prod.snd).sum
  have hS_pos : 0 < S := by
    rcases List.exists_cons_of_ne_nil hnil with ⟨p0, ps', hps⟩
    have h0 : 0 < p0.2 := (hmem p0 (by rw [hps]; simp)).2.1
    have hrest : 0 ≤ (ps'.map Prod.snd).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hx
        exact (hmem q (by rw [hps]; exact List.mem_cons_of_mem _ hqm)).2.1.le
    change 0 < (ps.map Prod.snd).sum
    rw [hps, List.map_cons, List.sum_cons]
    linarith
  suffices happrox : ∀ δ : ℝ, 0 < δ → (∀ p ∈ ps, 4 * δ < p.2) →
      (S - 2 * (ps.length : ℝ) * δ) ^ 2 ≤ u * S by
    by_contra! hgt
    have hmin_pos : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ ps, m ≤ p.2 := by
      have hpos_list : ∀ x ∈ ps.map Prod.snd, (0 : ℝ) < x := fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hmem p hp).2.1
      have hne : (ps.map Prod.snd).toFinset.Nonempty := by
        rcases List.exists_cons_of_ne_nil hnil with ⟨p0, ps', hps⟩
        rw [hps]; simp
      obtain ⟨m, hm, hle⟩ := Finset.exists_min_image _ id hne
      refine ⟨m, hpos_list m (List.mem_toFinset.mp hm), fun p hp => ?_⟩
      exact hle p.2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    obtain ⟨m, hm, hmp⟩ := hmin_pos
    have hlen_pos : (0 : ℝ) < (ps.length : ℝ) := by exact_mod_cast hlen_pos_nat
    let δ : ℝ := min (m / 5) ((S - u) / (4 * (ps.length : ℝ)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
    have hδ1 : ∀ p ∈ ps, 4 * δ < p.2 := fun p hp => by
      have h1 : δ ≤ m / 5 := min_le_left _ _
      have h2 := hmp p hp
      linarith
    have hδ2 : 2 * (ps.length : ℝ) * δ ≤ (S - u) / 2 := by
      have h1 : δ ≤ (S - u) / (4 * (ps.length : ℝ)) := min_le_right _ _
      have h2 : δ * (4 * (ps.length : ℝ)) ≤ S - u := (le_div_iff₀ (by positivity)).mp h1
      linarith
    have hsq := happrox δ hδ_pos hδ1
    have hmid : (S + u) / 2 ≤ S - 2 * (ps.length : ℝ) * δ := by linarith
    have hbad : u * S < ((S + u) / 2) ^ 2 := by nlinarith [sq_nonneg (S - u)]
    have hbad2 : ((S + u) / 2) ^ 2 ≤ (S - 2 * (ps.length : ℝ) * δ) ^ 2 := by
      have : 0 ≤ (S + u) / 2 := by linarith
      nlinarith
    linarith
  intro δ hδ hδ_small
  let n := ps.length
  let y : Fin n → E4 := fun k => (ps.get k).1
  let len : Fin n → ℝ := fun k => (ps.get k).2
  have hy_mem : ∀ k : Fin n, y k ∈ spectrum3 D.v b := fun k => (hmem _ (List.get_mem ps k)).1
  have hlen_pos : ∀ k : Fin n, 0 < len k := fun k => (hmem _ (List.get_mem ps k)).2.1
  have hlen_le1 : ∀ k : Fin n, len k ≤ 1 := fun k => (hmem _ (List.get_mem ps k)).2.2
  have hδk : ∀ k : Fin n, 4 * δ < len k := fun k => hδ_small _ (List.get_mem ps k)
  let φ : Fin n → 𝓢(ℝ, ℂ) := fun k =>
    realBumpSchwartz (len k / 2 - δ) (len k / 2 - δ / 2) (by linarith [hδk k]) (by linarith)
  let c : Fin n → ℂ := fun k => conj (phase4 (D.p i₀) (y k))
  have hφ_sub : ∀ k : Fin n, tsupport ((φ k : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ⊆
      Set.Icc (-(len k / 2 - δ / 2)) (len k / 2 - δ / 2) := fun k => by
    refine closure_minimal (fun s hs => ?_) isClosed_Icc
    change (φ k) s ≠ 0 at hs
    have hlt : |s| < len k / 2 - δ / 2 := lt_of_not_ge fun hge => hs <| by
      let b' : ContDiffBump (0 : ℝ) := ⟨len k / 2 - δ, len k / 2 - δ / 2, by linarith [hδk k], by linarith⟩
      change ((b' s : ℝ) : ℂ) = 0
      have hd : b'.rOut ≤ dist s 0 := by rw [Real.dist_eq, sub_zero]; exact hge
      rw [b'.zero_of_le_dist hd, Complex.ofReal_zero]
    exact abs_le.mp hlt.le
  have hψ_ex : ∀ k l : Fin n, ∃ ψ : 𝓢(ℝ, ℂ),
      HasCompactSupport (ψ : ℝ → ℂ) ∧
      tsupport (ψ : ℝ → ℂ) ⊆ Set.Icc (-((len k + len l) / 2 - δ)) ((len k + len l) / 2 - δ) ∧
      ψ 0 = convSchwartz (φ k) (φ l) 0 ∧
      ∀ ξ : ℝ, (𝓕 ψ) ξ = (𝓕 (φ k)) (ξ - D.height i₀) * (𝓕 (φ l)) (ξ - D.height i₀) := by
    intro k l
    have hsub := convSchwartz_tsupport_subset (φ k) (φ l) (hφ_sub k) (hφ_sub l)
    have heq_r : (len k / 2 - δ / 2) + (len l / 2 - δ / 2) = (len k + len l) / 2 - δ := by ring
    rw [heq_r] at hsub
    have hc : HasCompactSupport (convSchwartz (φ k) (φ l) : ℝ → ℂ) :=
      IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hsub
    obtain ⟨ψ, hψc, hψsub, hψ0, hψF⟩ := modulate_schwartz (convSchwartz (φ k) (φ l)) hc (D.height i₀)
    refine ⟨ψ, hψc, hψsub.trans hsub, hψ0, fun ξ => ?_⟩
    rw [hψF, fourier_convSchwartz]
  choose ψ hψc hψsub hψ0 hψF using hψ_ex
  have hy_inj : Function.Injective y := by
    intro k l heq
    by_contra hne
    have hnd := List.nodup_iff_injective_get.mp hnodup
    have hkl : (⟨k.1, by simp [n]⟩ : Fin (ps.map Prod.fst).length) = ⟨l.1, by simp [n]⟩ :=
      hnd (by simpa [y] using heq)
    have hval : k.1 = l.1 := congrArg (fun z : Fin (ps.map Prod.fst).length => z.1) hkl
    exact hne (Fin.ext hval)
  have hpair_kl : ∀ k l : Fin n, k ≠ l →
      ‖y k - y l‖ < 1 ∧ (len k + len l) ^ 2 ≤ 4 * (1 - ‖y k - y l‖ ^ 2) := by
    intro k l hne
    have hpw := List.pairwise_iff_get.mp hpair
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw k l hlt
    · have h := hpw l k hgt
      rw [norm_sub_rev, add_comm] at h
      exact h
  have hterm : ∀ k l : Fin n,
      HasSum (fun i : D.I =>
        (c k * D.mode (y k) i * (𝓕 (φ k)) (D.height i - D.height i₀)) *
        conj (c l * D.mode (y l) i * (𝓕 (φ l)) (D.height i - D.height i₀)))
        (if k = l then (u : ℂ) * convSchwartz (φ k) (φ k) 0 else 0) := by
    intro k l
    have hmode_eq : ∀ (r : Fin n) (i : D.I), D.mode (y r) i = phase4 (D.p i) (y r) := fun r i => by
      simp [Stack.mode, hfix, modeAt, hy_mem r]
    have hconj_eq : ∀ i : D.I,
        (c k * D.mode (y k) i * (𝓕 (φ k)) (D.height i - D.height i₀)) *
        conj (c l * D.mode (y l) i * (𝓕 (φ l)) (D.height i - D.height i₀)) =
        (c k * conj (c l)) * (D.mode (y k - y l) i * (𝓕 (ψ k l)) (D.height i)) := by
      intro i
      have hykl : y k - y l ∈ spectrum3 D.v b := by
        refine ⟨by rw [inner_sub_right, (hy_mem k).1, (hy_mem l).1, sub_zero], fun j => ?_⟩
        obtain ⟨mk, hmk⟩ := (hy_mem k).2 j
        obtain ⟨ml, hml⟩ := (hy_mem l).2 j
        exact ⟨mk - ml, by rw [inner_sub_left, hmk, hml]; push_cast; ring⟩
      have hdm : D.mode (y k - y l) i = phase4 (D.p i) (y k) * conj (phase4 (D.p i) (y l)) := by
        simp only [Stack.mode, hfix, modeAt, hykl, ↓reduceIte, phase4, inner_sub_right]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp [Complex.conj_ofReal, map_ofNat]
        ring
      rw [hmode_eq k i, hmode_eq l i, hdm, hψF k l, map_mul, map_mul, realBump_fourier_real]
      ring
    simp_rw [hconj_eq]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl]
      have hc1 : c k * conj (c k) = 1 := by
        simp only [c, Complex.conj_conj, mul_comm, Complex.mul_conj', phase_norm, Complex.ofReal_one, one_pow]
      have hd0 : ∀ i : D.I, D.mode (y k - y k) i = 1 := fun i => by
        rw [sub_self]
        have hz : (0 : E4) ∈ spectrum3 D.v b := ⟨by simp, fun _ => ⟨0, by simp⟩⟩
        simp [Stack.mode, hfix, modeAt, hz, phase4]
      simp_rw [hc1, hd0, one_mul]
      have hsub1 : tsupport (ψ k k : ℝ → ℂ) ⊆ Set.Ioo (-1) 1 := by
        refine (hψsub k k).trans (Set.Icc_subset_Ioo ?_ ?_)
        · linarith [hlen_le1 k, hδ]
        · linarith [hlen_le1 k, hδ]
      have hu_gap := D.unweighted hu ht hg (ψ k k) (hψc k k) hsub1
      rw [hψ0 k k] at hu_gap
      simpa only [one_mul] using hu_gap
    · rw [ite_eq_right hkl]
      have hyne : y k - y l ≠ 0 := sub_ne_zero.mpr fun h => hkl (hy_inj h)
      obtain ⟨hnorm, hsq⟩ := hpair_kl k l hkl
      have hrad : (len k + len l) / 2 - δ < Real.sqrt (1 - ‖y k - y l‖ ^ 2) := by
        have hle : (len k + len l) / 2 ≤ Real.sqrt (1 - ‖y k - y l‖ ^ 2) := by
          apply Real.le_sqrt_of_sq_le
          linarith
        linarith
      have hsub_w : tsupport (ψ k l : ℝ → ℂ) ⊆
          Set.Ioo (-Real.sqrt (1 - ‖y k - y l‖ ^ 2)) (Real.sqrt (1 - ‖y k - y l‖ ^ 2)) :=
        (hψsub k l).trans (Set.Icc_subset_Ioo (by linarith) hrad)
      have horth : ⟪D.v, y k - y l⟫_ℝ = 0 := by
        rw [inner_sub_right, (hy_mem k).1, (hy_mem l).1, sub_zero]
      have hw_gap := D.weighted hu ht hg horth hyne hnorm (ψ k l) (hψc k l) hsub_w
      have hscaled := hw_gap.mul_left (c k * conj (c l))
      simpa only [Complex.ofReal_zero, zero_mul, mul_zero] using hscaled
  have hsum_all :
      HasSum (fun i : D.I =>
        ∑ k : Fin n, ∑ l : Fin n,
          (c k * D.mode (y k) i * (𝓕 (φ k)) (D.height i - D.height i₀)) *
          conj (c l * D.mode (y l) i * (𝓕 (φ l)) (D.height i - D.height i₀)))
        (∑ k : Fin n, (u : ℂ) * convSchwartz (φ k) (φ k) 0) := by
    have h1 := hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun k _ =>
      hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun l _ => hterm k l
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h1
  have hlhs_sq : ∀ i : D.I,
      (∑ k : Fin n, ∑ l : Fin n,
        (c k * D.mode (y k) i * (𝓕 (φ k)) (D.height i - D.height i₀)) *
        conj (c l * D.mode (y l) i * (𝓕 (φ l)) (D.height i - D.height i₀))) =
      ((‖∑ k : Fin n, c k * D.mode (y k) i * (𝓕 (φ k)) (D.height i - D.height i₀)‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hlhs_sq] at hsum_all
  have hreal_sum :
      HasSum (fun i : D.I =>
        ‖∑ k : Fin n, c k * D.mode (y k) i * (𝓕 (φ k)) (D.height i - D.height i₀)‖ ^ 2)
        (∑ k : Fin n, u * (convSchwartz (φ k) (φ k) 0).re) := by
    have hre := Complex.reCLM.hasSum hsum_all
    simpa only [Complex.reCLM_apply, Complex.ofReal_re, map_sum, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hre
  have hi0_le :
      ‖∑ k : Fin n, c k * D.mode (y k) i₀ * (𝓕 (φ k)) (D.height i₀ - D.height i₀)‖ ^ 2 ≤
      ∑ k : Fin n, u * (convSchwartz (φ k) (φ k) 0).re := by
    have hsingle := hreal_sum.summable.le_tsum i₀ (fun i _ => sq_nonneg _)
    rwa [hreal_sum.tsum_eq] at hsingle
  have hS_eq : S = ∑ k : Fin n, len k := by
    change (ps.map Prod.snd).sum = ∑ k : Fin ps.length, (ps.get k).2
    rw [list_sum_eq_fin_sum]
    refine Finset.sum_bij (fun k _ => ⟨k.1, by simpa [n] using k.2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ => ⟨⟨k.1, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => by simp)
  have hrhs_le : ∑ k : Fin n, u * (convSchwartz (φ k) (φ k) 0).re ≤ u * S := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    rw [hS_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := realBump_sq_integral_le (len k / 2 - δ) (len k / 2 - δ / 2)
      (by linarith [hδk k]) (by linarith)
    linarith
  have hlhs_ge : S - 2 * (n : ℝ) * δ ≤
      (∑ k : Fin n, c k * D.mode (y k) i₀ * (𝓕 (φ k)) (D.height i₀ - D.height i₀)).re := by
    rw [Complex.re_sum]
    have hsub_eq : S - 2 * (n : ℝ) * δ = ∑ k : Fin n, (len k - 2 * δ) := by
      rw [hS_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    rw [hsub_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    have hck : c k * D.mode (y k) i₀ = 1 := by
      simp only [c, Stack.mode, hfix, modeAt, hy_mem k, ↓reduceIte,
        mul_comm, Complex.mul_conj', phase_norm, Complex.ofReal_one, one_pow]
    rw [hck, one_mul, sub_self]
    have h0 := realBump_fourier_zero (len k / 2 - δ) (len k / 2 - δ / 2)
      (by linarith [hδk k]) (by linarith)
    linarith
  have hre_le_norm :
      (∑ k : Fin n, c k * D.mode (y k) i₀ * (𝓕 (φ k)) (D.height i₀ - D.height i₀)).re ≤
      ‖∑ k : Fin n, c k * D.mode (y k) i₀ * (𝓕 (φ k)) (D.height i₀ - D.height i₀)‖ :=
    Complex.re_le_norm _
  have hS_sub_nn : 0 ≤ S - 2 * (n : ℝ) * δ := by
    have hsub_eq : S - 2 * (n : ℝ) * δ = ∑ k : Fin n, (len k - 2 * δ) := by
      rw [hS_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; ring
    rw [hsub_eq]
    exact Finset.sum_nonneg fun k _ => by linarith [hδk k]
  have hsq_le : (S - 2 * (n : ℝ) * δ) ^ 2 ≤
      ‖∑ k : Fin n, c k * D.mode (y k) i₀ * (𝓕 (φ k)) (D.height i₀ - D.height i₀)‖ ^ 2 := by
    have := hlhs_ge.trans hre_le_norm
    nlinarith
  exact (hsq_le.trans hi0_le).trans hrhs_le

end ThreePeriodsSeven
