-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Tactic
public import MarkedGaps.Foundation

@[expose] public section
noncomputable section

namespace MarkedGaps.DiscTrace

set_option autoImplicit false

open Filter FourierTransform MeasureTheory
open scoped ComplexConjugate InnerProductSpace SchwartzMap Topology

/-- Complex conjugation as a continuous real-linear map. -/
def conjugateCLM : ℂ →L[ℝ] ℂ where
  toFun := fun z => conj z
  map_add' := fun z w => map_add (starRingEnd ℂ) z w
  map_smul' := by
    intro r z
    change conj (r • z) = r • conj z
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  cont := Complex.continuous_conj

/-- The reflected conjugate of a Schwartz function. -/
def reflectedConj (g : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  SchwartzMap.postcompCLM conjugateCLM
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (LinearIsometryEquiv.neg ℝ (E := Plane)) g)

@[simp]
theorem reflectedConj_apply (g : 𝓢(Plane, ℂ)) (x : Plane) :
    reflectedConj g x = conj (g (-x)) := rfl

/-- Reflection cancels the change of Fourier sign under conjugation. -/
theorem fourier_reflectedConj (g : 𝓢(Plane, ℂ)) (ξ : Plane) :
    (𝓕 (reflectedConj g)) ξ = conj ((𝓕 g) ξ) := by
  rw [SchwartzMap.fourier_coe (reflectedConj g), SchwartzMap.fourier_coe g,
    Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  conv_lhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, reflectedConj_apply, neg_neg, inner_neg_left,
    map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  simp only [mul_neg, neg_mul, Complex.ofReal_neg, neg_neg]

/-- The convolution of the first test with the reflected conjugate
of the second test. -/
def correlation (f g : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f (reflectedConj g)

theorem correlation_apply (f g : 𝓢(Plane, ℂ)) (x : Plane) :
    correlation f g x = ∫ t : Plane, f t * conj (g (t - x)) := by
  unfold correlation
  rw [SchwartzMap.convolution_apply]
  change (∫ t : Plane, f t * reflectedConj g (x - t)) = _
  simp only [reflectedConj_apply, neg_sub]

theorem correlation_zero (f g : 𝓢(Plane, ℂ)) :
    correlation f g 0 = ∫ t : Plane, f t * conj (g t) := by
  simp only [correlation_apply, sub_zero]

theorem fourier_correlation (f g : 𝓢(Plane, ℂ)) (ξ : Plane) :
    (𝓕 (correlation f g)) ξ = (𝓕 f) ξ * conj ((𝓕 g) ξ) := by
  unfold correlation
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change (𝓕 f) ξ * (𝓕 (reflectedConj g)) ξ = _
  rw [fourier_reflectedConj]

/-- The compact image of the product of the supports under subtraction
contains the entire topological support of the correlation. -/
theorem tsupport_correlation {f g : 𝓢(Plane, ℂ)}
    (hk : IsCompact (tsupport f ×ˢ tsupport g)) :
    tsupport (correlation f g) ⊆
      (fun p : Plane × Plane => p.1 - p.2) '' (tsupport f ×ˢ tsupport g) := by
  have hd : Continuous (fun p : Plane × Plane => p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  refine closure_minimal (fun x hx => ?_) (hk.image hd).isClosed
  change correlation f g x ≠ 0 at hx
  by_contra h
  apply hx
  rw [correlation_apply]
  have hz (t : Plane) : f t * conj (g (t - x)) = 0 := by
    by_cases ht : f t = 0
    · rw [ht, zero_mul]
    have hft : t ∈ tsupport f := subset_tsupport f ht
    have hgt : g (t - x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro ht'
      exact h ⟨(t, t - x), ⟨hft, ht'⟩, sub_sub_cancel t x⟩
    rw [hgt, map_zero, mul_zero]
  simp only [hz, integral_zero]

/-- A planar Schwartz test supported inside a bounded open disc
has compact support. -/
theorem compact_of_disc {f : 𝓢(Plane, ℂ)} {c : Plane} {r : ℝ}
    (hf : tsupport f ⊆ Metric.ball c r) :
    HasCompactSupport f :=
  IsCompact.of_isClosed_subset (isCompact_closedBall c r)
    (isClosed_tsupport f)
    (fun _ hx => Metric.mem_closedBall.mpr (Metric.mem_ball.mp (hf hx)).le)

/-- A uniform bound on all cross distances makes the product of the
two supports compact, including the case of an empty support. -/
theorem compact_prod_of_dist_lt {f g : 𝓢(Plane, ℂ)} {h : ℝ}
    (hd : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, dist x y < h) :
    IsCompact (tsupport f ×ˢ tsupport g) := by
  rcases Set.eq_empty_or_nonempty (tsupport f ×ˢ tsupport g) with he | ⟨p, hp⟩
  · rw [he]
    exact isCompact_empty
  · have hf : tsupport f ⊆ Metric.ball p.2 h := by
      intro x hx
      exact Metric.mem_ball.mpr (hd x hx p.2 hp.2)
    have hg : tsupport g ⊆ Metric.ball p.1 h := by
      intro y hy
      rw [Metric.mem_ball, dist_comm]
      exact hd p.1 hp.1 y hy
    exact (compact_of_disc hf).isCompact.prod (compact_of_disc hg).isCompact

/-- The correlation is an admissible gap test whenever every difference
between the two topological supports lies in the open gap. -/
theorem correlation_support {f g : 𝓢(Plane, ℂ)} {h : ℝ}
    (hd : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, dist x y < h) :
    HasCompactSupport (correlation f g) ∧
      tsupport (correlation f g) ⊆ Metric.ball (0 : Plane) h := by
  have hk := compact_prod_of_dist_lt hd
  have hs : tsupport (correlation f g) ⊆ Metric.ball (0 : Plane) h := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := tsupport_correlation hk hz
    rw [Metric.mem_ball, dist_zero_right]
    simpa only [dist_eq_norm] using hd p.1 hp.1 p.2 hp.2
  exact ⟨compact_of_disc hs, hs⟩

variable {X : Marked} {f g : 𝓢(Plane, ℂ)}
variable {c : Plane} {r s h : ℝ}

/-- The sesquilinear sampling identity for arbitrary occurrence weights.
The gap itself supplies convergence of the series. -/
theorem hasSum_of_gap {weights : X.Site → ℂ} {mass : ℂ}
    (hgap : X.Gap weights h mass)
    (hd : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, dist x y < h) :
    HasSum
      (fun i : X.Site =>
        weights i * (𝓕 f) (X.pos i) * conj ((𝓕 g) (X.pos i)))
      (mass * ∫ t : Plane, f t * conj (g t)) := by
  obtain ⟨hk, hs⟩ := correlation_support hd
  have hsum := hgap (correlation f g) hk hs
  rw [correlation_zero] at hsum
  refine hsum.congr_fun ?_
  intro i
  simp only [fourier_correlation, mul_assoc]

/-- Two open discs with a common centre may have radii summing exactly
to the gap radius. Compactness of the difference set preserves the
strict support condition required by the gap. -/
theorem hasSum_discs {weights : X.Site → ℂ} {mass : ℂ}
    (hgap : X.Gap weights h mass)
    (hf : tsupport f ⊆ Metric.ball c r)
    (hg : tsupport g ⊆ Metric.ball c s)
    (hrs : r + s ≤ h) :
    HasSum
      (fun i : X.Site =>
        weights i * (𝓕 f) (X.pos i) * conj ((𝓕 g) (X.pos i)))
      (mass * ∫ t : Plane, f t * conj (g t)) := by
  refine hasSum_of_gap hgap ?_
  intro x hx y hy
  have hxc : dist x c < r := Metric.mem_ball.mp (hf hx)
  have hcy : dist c y < s := by
    rw [dist_comm]
    exact Metric.mem_ball.mp (hg hy)
  exact lt_of_lt_of_le
    ((dist_triangle x c y).trans_lt (add_lt_add hxc hcy)) hrs

/-- The marked gap gives orthogonality over occurrences. -/
theorem hasSum_marked
    (hgap : X.Gap X.mark h 0)
    (hf : tsupport f ⊆ Metric.ball c r)
    (hg : tsupport g ⊆ Metric.ball c s)
    (hrs : r + s ≤ h) :
    HasSum
      (fun i : X.Site =>
        X.mark i * (𝓕 f) (X.pos i) * conj ((𝓕 g) (X.pos i)))
      0 := by
  simpa only [zero_mul] using hasSum_discs hgap hf hg hrs

/-- The unmarked unit gap gives the polarized sampling identity. -/
theorem hasSum_unmarked {u : ℂ}
    (hgap : X.Gap (fun _ => 1) 1 u)
    (hf : tsupport f ⊆ Metric.ball c r)
    (hg : tsupport g ⊆ Metric.ball c s)
    (hrs : r + s ≤ 1) :
    HasSum
      (fun i : X.Site =>
        (𝓕 f) (X.pos i) * conj ((𝓕 g) (X.pos i)))
      (u * ∫ t : Plane, f t * conj (g t)) := by
  simpa only [one_mul] using hasSum_discs hgap hf hg hrs

/-- The diagonal marked identity. -/
theorem hasSum_marked_norm_sq
    (hgap : X.Gap X.mark h 0)
    (hf : tsupport f ⊆ Metric.ball c r)
    (hr : r + r ≤ h) :
    HasSum
      (fun i : X.Site =>
        X.mark i * ((‖(𝓕 f) (X.pos i)‖ ^ 2 : ℝ) : ℂ))
      0 := by
  simpa only [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
    hasSum_marked hgap hf hf hr

private theorem hasSum_real_of_complex {ι : Type} {a : ι → ℝ} {b : ℝ}
    (ha : HasSum (fun i => (a i : ℂ)) (b : ℂ)) :
    HasSum a b := by
  have ht : Tendsto (fun S : Finset ι => ∑ i ∈ S, (a i : ℂ))
      atTop (nhds (b : ℂ)) := ha
  have hr := (Complex.continuous_re.tendsto (b : ℂ)).comp ht
  change Tendsto (fun S : Finset ι => ∑ i ∈ S, a i) atTop (nhds b)
  simpa only [Function.comp_def, ← Complex.ofReal_sum, Complex.ofReal_re] using hr

/-- The real squared-norm sampling identity on a disc of radius at
most one half, with every occurrence counted separately. -/
theorem hasSum_unmarked_norm_sq {u : ℝ}
    (hgap : X.Gap (fun _ => 1) 1 (u : ℂ))
    (hf : tsupport f ⊆ Metric.ball c r)
    (hr : r + r ≤ 1) :
    HasSum
      (fun i : X.Site => ‖(𝓕 f) (X.pos i)‖ ^ 2)
      (u * ∫ t : Plane, ‖f t‖ ^ 2) := by
  apply hasSum_real_of_complex
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using
    hasSum_unmarked hgap hf hf hr

end MarkedGaps.DiscTrace
