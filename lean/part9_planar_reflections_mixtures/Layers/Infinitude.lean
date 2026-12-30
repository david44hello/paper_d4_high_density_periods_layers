-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Shared
import Layers.ImportedZ.PartIIHorizontal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Vandermonde

/-!
Adapted from Z, Rotations/SpectralTools.lean, infinite_of_nonempty_marked_gap.
Index directly by P. The Fourier coefficients are the marks themselves, so the
only geometric input needed from Part II is injectivity of transverse positions.
-/

noncomputable section
namespace Layers
namespace ImportedZ.SpectralTools
open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology Classical

private def exponent (p ξ : E2) : ℂ := ((-2 * π * ⟪p, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I

variable {P : Type} {pos : P → E2} {m : P → ℂ} {d : ℝ}

/-- The test identity kills the finite exponential sum throughout the open gap. -/
private lemma sum_zero [Fintype P] (gap : LongPair.Gap pos d m) :
    ∀ ξ ∈ Metric.ball (0 : E2) (LongPair.radius d),
      ∑ j, m j * Complex.exp (exponent (pos j) ξ) = 0 := by
  let G (ξ : E2) := ∑ j, m j * Complex.exp (exponent (pos j) ξ)
  have hG : Continuous G := by unfold G exponent; fun_prop
  let U := Metric.ball (0 : E2) (LongPair.radius d)
  suffices H : Set.EqOn G (fun _ => 0) U from fun _ h => H h
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ Metric.isOpen_ball
    hG.continuousOn continuousOn_const
  apply (ae_restrict_iff' measurableSet_ball).mpr
  apply Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hG.locallyIntegrable.locallyIntegrableOn _)
  intro g hg hc hs
  let f : 𝓢(E2, ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hf : Test d f := ⟨hc.comp_left Complex.ofReal_zero,
    (tsupport_comp_subset Complex.ofReal_zero g).trans hs⟩
  have hsum := (gap f hf).tsum_eq
  rw [tsum_fintype] at hsum
  have hterm : ∀ j ∈ (Finset.univ : Finset P), (𝓕 f) (pos j) * m j =
      ∫ ξ : E2, f ξ * (m j * Complex.exp (exponent (pos j) ξ)) := by
    intro j _
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [exponent]
    rw [smul_eq_mul, real_inner_comm]
    ring
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum] at hsum
  · simpa only [G, Complex.real_smul, Finset.mul_sum, show (f : E2 → ℂ) = Complex.ofReal ∘ g
      from rfl, Function.comp_apply] using hsum
  · intro j _
    exact (f.continuous.mul (continuous_const.mul (Continuous.cexp (by
      unfold exponent; fun_prop)))).integrable_of_hasCompactSupport hf.1.mul_right

/-- Avoid the finitely many slopes that identify distinct projected points. -/
private lemma direction [Fintype P] (hinj : Function.Injective pos) :
    ∃ v : E2, Function.Injective (fun j => ⟪pos j, v⟫_ℝ) := by
  let bad := (Finset.univ : Finset (P × P)).image fun pq =>
    -(pos pq.1 0 - pos pq.2 0) / (pos pq.1 1 - pos pq.2 1)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨WithLp.toLp 2 ![1, t], fun i j heq => ?_⟩
  have hdiff : (pos i 0 - pos j 0) + (pos i 1 - pos j 1) * t = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at heq
    linarith
  by_cases h1 : pos i 1 - pos j 1 = 0
  · rw [h1, zero_mul, add_zero] at hdiff
    apply hinj
    ext k
    fin_cases k
    · exact sub_eq_zero.mp hdiff
    · exact sub_eq_zero.mp h1
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
    exact (div_eq_iff h1).mpr (by linarith)

/-- A short ray keeps every sample inside the gap and every phase in the principal strip. -/
private lemma short_ray [Fintype P] (hinj : Function.Injective pos) {h : ℝ} (hh : 0 < h) :
    ∃ u : E2, Function.Injective (fun j => Complex.exp (exponent (pos j) u)) ∧
      ∀ k : Fin (Fintype.card P), (k.val : ℝ) • u ∈ Metric.ball (0 : E2) h := by
  obtain ⟨v, hv⟩ := direction hinj
  have phases : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, (exponent (pos j) (t • v)).im ∈ Set.Ioo (-π) π := by
    apply eventually_all.mpr
    intro j
    have H : Continuous (fun t : ℝ => (exponent (pos j) (t • v)).im) := by
      unfold exponent; fun_prop
    exact H.continuousAt.eventually (isOpen_Ioo.eventually_mem (by simp [exponent, pi_pos]))
  have samples : ∀ᶠ t : ℝ in 𝓝 0, ∀ k : Fin (Fintype.card P),
      (k.val : ℝ) • (t • v) ∈ Metric.ball (0 : E2) h := by
    apply eventually_all.mpr
    intro k
    have H : Continuous (fun t : ℝ => (k.val : ℝ) • (t • v)) := by fun_prop
    exact H.continuousAt.eventually (Metric.isOpen_ball.eventually_mem (by simpa using hh))
  obtain ⟨t, ⟨hp, hs⟩, ht⟩ :=
    ((phases.and samples).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.and
      self_mem_nhdsWithin).exists
  refine ⟨t • v, ?_, hs⟩
  intro i j heq
  have he := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (hp i).1 (hp i).2.le (hp j).1 (hp j).2.le heq
  have ht' : 0 < t := ht
  simp only [exponent, inner_smul_right, mul_left_inj' Complex.I_ne_zero, Complex.ofReal_inj] at he
  exact hv (mul_left_cancel₀ ht'.ne' (mul_left_cancel₀ (by positivity : -2 * π ≠ 0) he))

/-- The unweighted, embedding-independent form of the Z marked-gap lemma. -/
private theorem infinite_of_nonempty_marked_gap (hinj : Function.Injective pos)
    (hne : Nonempty P) (hd : d < 1) (hm : ∀ j, ‖m j‖ = 1)
    (gap : LongPair.Gap pos d m) : Infinite P := by
  constructor
  intro hfin
  let := Fintype.ofFinite P
  have hr : 0 < LongPair.radius d := Real.sqrt_pos.2 (lt_max_of_lt_right (sub_pos.mpr hd))
  obtain ⟨u, hu, hs⟩ := short_ray hinj hr
  let e := (Fintype.equivFin P).symm
  have hz : (fun j => m (e j)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hu.comp e.injective)
    intro k
    have hk := sum_zero gap _ (hs k)
    rw [← Equiv.sum_comp e] at hk
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hk
    dsimp only [Function.comp_apply, exponent]
    rw [← Complex.exp_natCast_mul, inner_smul_right]
    push_cast
    ring_nf
  obtain ⟨j⟩ := hne
  have hj : m j = 0 := by simpa using congrFun hz (e.symm j)
  simpa [hj] using hm j

end ImportedZ.SpectralTools

/-- Every nonempty embedded family with a positive-radius unit-mark gap is infinite. -/
public theorem zInfinite : LongPair.ZIIInfinite := by
  intro X hx D hA P e hne d hd m hm gap
  have td := ImportedZ.PartIIHorizontal.transverse_data_of_unit_gap X hx.1 hx.2 D hA
  exact ImportedZ.SpectralTools.infinite_of_nonempty_marked_gap
    (td.inj.comp e.injective) hne hd hm gap

end Layers
