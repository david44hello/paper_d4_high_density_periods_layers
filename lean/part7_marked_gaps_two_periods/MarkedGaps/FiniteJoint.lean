-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Window
public import MarkedGaps.FiniteJointSampling
public import MarkedGaps.FiniteJointTest

/-!
# Deterministic finite sampling contractions

Version 1.00. Test the finite pairing on smooth cutoffs of the conjugated
polynomials. Exhaust the open sets by compact subsets so that the strict
distance bounds are used only in the interiors.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.FiniteJoint

open Filter FourierTransform MeasureTheory Window
open scoped ComplexConjugate SchwartzMap Topology

variable {X : Marked} {u k : ℝ} {w v : X.Site → ℂ} {E F : Set Plane}

/-- Approximate each window integral from within, with no condition on
the measure of the boundary. -/
private theorem exhaust (hE : Narrow E) (w c : X.Site → ℂ) (I : Finset X.Site) :
    ∃ K : ℕ → Set Plane, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ E) ∧
      Tendsto (fun n => ∫ ξ in K n, ‖poly X w c I ξ‖ ^ 2) atTop
        (𝓝 (∫ ξ in E, ‖poly X w c I ξ‖ ^ 2)) := by
  let : LocallyCompactSpace E := hE.1.locallyCompactSpace
  obtain ⟨L, hL, hLE⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := E)).2 inferInstance
  let K := Set.accumulate L
  have hK : ∀ n, IsCompact (K n) := isCompact_accumulate hL
  have hKE : ⋃ n, K n = E := by simp only [K, Set.iUnion_accumulate, hLE]
  refine ⟨K, hK, fun n => (Set.subset_iUnion K n).trans hKE.subset, ?_⟩
  have hi : IntegrableOn (fun ξ => ‖poly X w c I ξ‖ ^ 2) (⋃ n, K n) := by
    rw [hKE]
    exact (((contDiff_poly w c I).continuous.norm.pow 2).continuousOn.integrableOn_compact
      hE.2.1.isCompact_closure).mono_set subset_closure
  have h := tendsto_setIntegral_of_monotone (fun n => (hK n).measurableSet)
    (show Monotone K from Set.monotone_accumulate) hi
  rwa [hKE] at h

/-- Twice the real pairing dominates the sum of the compact-set integral
and the energy term on the right of the finite pairing estimate. -/
private theorem exists_sample_test {K : Set Plane} (hE : Narrow E)
    (hK : IsCompact K) (hKE : K ⊆ E) (w c : X.Site → ℂ) (I : Finset X.Site) :
    ∃ f : 𝓢(Plane, ℂ), tsupport f ⊆ E ∧
      (∫ ξ in K, ‖poly X w c I ξ‖ ^ 2) + (∫ ξ, ‖f ξ‖ ^ 2) ≤
        2 * (∑ i ∈ I, c i * (w i * (𝓕 f) (X.pos i))).re := by
  obtain ⟨f, hc, hf, hl, hr⟩ := exists_test hE.1 hK hKE (contDiff_poly w c I)
  refine ⟨f, hf, ?_⟩
  rw [pairing_eq_integral w c I f hc, two_mul]
  exact add_le_add hl hr

/-- The joint finite contraction for two unimodular markings with a gap
for their quotient. -/
theorem joint (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hcross : X.Gap (fun i => w i * conj (v i)) k 0)
    (hE : Narrow E) (hF : Narrow F) (hEF : Cross E F k) :
    Window.Joint X u w v E F := by
  intro c I
  obtain ⟨K, hK, hKE, hlimE⟩ := exhaust hE w c I
  obtain ⟨L, hL, hLF, hlimF⟩ := exhaust hF v c I
  refine le_of_tendsto (hlimE.add hlimF) (Eventually.of_forall fun n => ?_)
  obtain ⟨f, hf, hpf⟩ := exists_sample_test hE (hK n) (hKE n) w c I
  obtain ⟨g, hg, hpg⟩ := exists_sample_test hF (hL n) (hLF n) v c I
  have hsum := hasSum_joint_sq hgap hw hv hcross hE hF hEF hf hg
  have hp := finite_pairing_le hu c I hsum
  simp only [mul_add, Finset.sum_add_distrib, Complex.add_re] at hp
  linarith only [hpf, hpg, hp]

/-- The ordinary finite contraction holds for every unimodular marking. -/
theorem single (hu : 0 < u) (hgap : X.Gap (fun _ => 1) 1 u)
    (hw : ∀ i, ‖w i‖ = 1) (hE : Narrow E) :
    Window.Single X u w E := by
  intro c I
  obtain ⟨K, hK, hKE, hlim⟩ := exhaust hE w c I
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  obtain ⟨f, hf, hpf⟩ := exists_sample_test hE (hK n) (hKE n) w c I
  have hp := finite_pairing_le hu c I (hasSum_sample_sq hgap hw hE hf)
  linarith only [hpf, hp]

end MarkedGaps.FiniteJoint
