-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.ShortPair
public import Layers.LossTests

@[expose] public section
noncomputable section

namespace Layers
open FourierGaps Real Filter FourierTransform MeasureTheory Metric
open scoped InnerProductSpace Topology Classical Matrix ComplexConjugate ENNReal ContDiff
open Sampling

namespace ShortPair

/-!
# Selected trace limits for the repeated shorter pair

The trace test in §8.2 uses two energies from Z IV.1, normalized by
four times the squared area parameter times the selected window weight.
We identify each sharp disk test on each finite window. Vague convergence
then gives the sharp limits for the supplied subsequence. Approximating
the two finite matrices together gives the smooth tests of `TraceData`.
-/

namespace Trace

variable {P : Type} {u x z s t : ℝ}

/-! The measures specified on diameter-one open regions determine all
compactly supported tests. A countable cover suffices even for window
measures of infinite total mass. -/

private theorem region_integrable {g : E2 → ℝ} (hg : Continuous g)
    {E : Set E2} (hE : Region E) : IntegrableOn g E := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  refine (hg.continuousOn.integrableOn_compact (isCompact_closedBall a 1)).mono_set ?_
  exact fun b hb => mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hE.2 b hb a ha).le)

theorem region_density {μ : Measure E2} {g : E2 → ℝ}
    (hg : Continuous g) (hn : ∀ ξ, 0 ≤ g ξ)
    (hμ : ∀ E, Region E → μ E = ENNReal.ofReal (∫ ξ in E, g ξ)) :
    μ = volume.withDensity (fun ξ => ENNReal.ofReal (g ξ)) := by
  have he (E) (hE : Region E) : μ E =
      volume.withDensity (fun ξ => ENNReal.ofReal (g ξ)) E := by
    rw [hμ E hE, withDensity_apply _ hE.1.measurableSet]
    exact ofReal_integral_eq_lintegral_ofReal (region_integrable hg hE)
      (Eventually.of_forall hn)
  let B (n : ℕ) := ball (TopologicalSpace.denseSeq E2 n) (1/2)
  have hb (n) : Region (B n) := ball_region _
  refine Measure.ext_of_generateFrom_of_cover (S := {E | IsOpen E})
    BorelSpace.measurable_eq (Set.countable_range B) isPiSystem_isOpen ?_ ?_ ?_ ?_
  · apply Set.eq_univ_of_forall
    intro ξ
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq E2).exists_dist_lt ξ
      (show (0:ℝ) < 1/2 by norm_num)
    exact Set.mem_sUnion.mpr ⟨B n, ⟨n,rfl⟩, mem_ball.mpr hn⟩
  · rintro _ ⟨n,rfl⟩
    rw [hμ _ (hb n)]
    exact ENNReal.ofReal_ne_top
  · rintro _ ⟨n,rfl⟩ E (hE : IsOpen E)
    exact he _ ⟨hE.inter (hb n).1, fun a ha b hc => (hb n).2 a ha.2 b hc.2⟩
  · rintro _ ⟨n,rfl⟩
    exact he _ (hb n)

def area (s t : ℝ) (ξ : E2) : ℝ := overlapArea s t ‖ξ‖

theorem area_center (s t : ℝ) (ξ : E2) :
    area s t ξ = volume.real (ball (0 : E2) s ∩ ball ξ t) :=
  LossTests.overlap_center s t ξ

theorem area_compact (s t : ℝ) : HasCompactSupport (area s t) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E2) (s+t))
  intro ξ hξ
  rw [mem_closedBall, dist_zero_right, not_le] at hξ
  have he : ball (0 : E2) s ∩ ball ξ t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro a ⟨ha,hb⟩
    rw [mem_ball,dist_zero_right] at ha
    rw [mem_ball,dist_comm,dist_eq_norm] at hb
    linarith [norm_sub_norm_le ξ a]
  rw [area_center,he]
  simp

theorem area_continuous (s t : ℝ) : Continuous (area s t) := by
  let D := ball (0 : E2) s
  let F (ξ : E2) := (ball ξ t).indicator (1 : E2 → ℝ)
  have he : area s t = fun ξ => ∫ a in D, F ξ a := by
    ext ξ
    unfold F
    rw [area_center, integral_indicator_one measurableSet_ball,
      Measure.real_def,Measure.real_def,Measure.restrict_apply measurableSet_ball, Set.inter_comm]
  rw [he, continuous_iff_continuousAt]
  intro ξ
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := F ξ)
    (fun _ => 1) (Eventually.of_forall fun b =>
      (stronglyMeasurable_const.indicator measurableSet_ball).aestronglyMeasurable)
    (Eventually.of_forall fun b => Eventually.of_forall fun a => ?_) (integrable_const _) ?_
  · by_cases h : a ∈ ball b t <;> simp [F,h]
  · have hn : ∀ᵐ a ∂volume, a ∉ sphere ξ t := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using
        Measure.addHaar_sphere (volume : Measure E2) ξ t
    filter_upwards [ae_restrict_of_ae hn] with a ha
    have h := (continuous_const.dist continuous_id : Continuous (fun b : E2 => dist a b)).tendsto ξ
    refine tendsto_const_nhds.congr' ?_
    rw [mem_sphere] at ha
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · filter_upwards [h.eventually (gt_mem_nhds hlt)] with b hb
      simp [F, mem_ball, hlt, show dist a b < t from hb]
    · filter_upwards [h.eventually (lt_mem_nhds hgt)] with b hb
      simp [F, mem_ball, hgt.not_gt, (show t < dist a b from hb).not_gt]

/-- Every disk overlap is a valid test for vague convergence, including
when the limiting measure has atoms at the tangency distance. -/
theorem lens_vague {m : ℕ → Measure E2} {μ : Measure E2}
    (h : VagueLimit atTop m μ) (s t : ℝ) :
    Tendsto (fun n => lens s t (m n)) atTop (𝓝 (lens s t μ)) :=
  h (area s t) (area_continuous s t) (area_compact s t)

/-! Fourier expansion of the sharp disk. Modulate both indicator functions
by the same character before applying the convolution integral formula. -/

theorem chi_continuous (v : E2) : Continuous (Marks.chi v) := by
  unfold Marks.chi Marks.phase
  fun_prop

def pulse (s : ℝ) (v : E2) :=
  (ball (0 : E2) s).indicator (fun a => conj (Marks.chi v a))

def coeff (s : ℝ) (v : E2) : ℝ := (∫ a, pulse s v a).re

theorem pulse_integrable (s : ℝ) (v : E2) : Integrable (pulse s v) := by
  rw [pulse, integrable_indicator_iff measurableSet_ball]
  have h : Continuous (fun a => conj (Marks.chi v a)) := by
    have hc := chi_continuous v
    fun_prop
  exact (h.continuousOn.integrableOn_compact (isCompact_closedBall 0 s)).mono_set
    ball_subset_closedBall

theorem pulse_neg (s : ℝ) (v a : E2) : pulse s v (-a) = conj (pulse s v a) := by
  by_cases ha : ‖a‖ < s <;> simp [pulse, mem_ball, ha, Marks.chi_neg]

theorem integral_pulse (s : ℝ) (v : E2) : (∫ a, pulse s v a) = (coeff s v : ℂ) := by
  have h : conj (∫ a, pulse s v a) = ∫ a, pulse s v a := by
    rw [← integral_conj]
    simpa only [pulse_neg] using integral_neg_eq_self (pulse s v) volume
  unfold coeff
  have hh := Complex.add_conj (∫ a, pulse s v a)
  rw [h,Complex.ofReal_mul,Complex.ofReal_ofNat] at hh
  linear_combination hh / 2

theorem coeff_neg (s : ℝ) (v : E2) : coeff s (-v) = coeff s v := by
  have h : pulse s (-v) = fun a => pulse s v (-a) := by
    ext a
    by_cases ha : ‖a‖ < s <;>
      simp [pulse, mem_ball, ha, Marks.chi,inner_neg_right,inner_neg_left]
  unfold coeff
  rw [h,integral_neg_eq_self]

theorem coeff_zero (hs : 0 < s) : coeff s 0 = π * s ^ 2 := by
  have h : pulse s 0 = (ball (0 : E2) s).indicator (fun _ => (1 : ℂ)) := by
    simp [pulse, Marks.chi]
  rw [coeff,h,integral_indicator measurableSet_ball,setIntegral_const]
  rw [Complex.real_smul,mul_one,Complex.ofReal_re,LossTests.disk_area _ hs.le]

theorem modulated_area (s t : ℝ) (v ξ : E2) :
    convolution (pulse s v) (pulse t v) (ContinuousLinearMap.mul ℂ ℂ) volume ξ =
      (area s t ξ : ℂ) * conj (Marks.chi v ξ) := by
  let D := ball (0 : E2) s ∩ ball ξ t
  have he : (fun a => pulse s v a * pulse t v (ξ-a)) =
      D.indicator (fun _ => conj (Marks.chi v ξ)) := by
    funext a
    have hb : ξ - a ∈ ball (0 : E2) t ↔ a ∈ ball ξ t := by
      rw [mem_ball,dist_zero_right,mem_ball,dist_comm,dist_eq_norm]
    by_cases ha : a ∈ ball (0 : E2) s
    · by_cases hc : a ∈ ball ξ t
      · simp only [pulse,D, Set.indicator_of_mem ha, Set.indicator_of_mem (hb.mpr hc),
          Set.indicator_of_mem (Set.mem_inter ha hc), ← map_mul]
        congr 1
        unfold Marks.chi
        rw [← Marks.phase_add,← mul_add,← inner_add_left,add_sub_cancel]
      · simp [pulse,D,ha,hb,hc]
    · simp [pulse,D,ha]
  rw [convolution_mul,he, integral_indicator (measurableSet_ball.inter measurableSet_ball),
    setIntegral_const,area_center,Complex.real_smul]

theorem scalar_overlap (s t : ℝ) (v : E2) (c : ℂ) :
    (∫ ξ, area s t ξ * (c * conj (Marks.chi v ξ)).re) =
      (coeff s v * coeff t v) * c.re := by
  have h : (∫ ξ, (area s t ξ : ℂ) * conj (Marks.chi v ξ)) =
      (coeff s v : ℂ) * coeff t v := by
    simp_rw [← modulated_area]
    rw [integral_convolution _ (pulse_integrable s v) (pulse_integrable t v),
      integral_pulse,integral_pulse]
    rfl
  let g := fun ξ => (area s t ξ : ℂ) * conj (Marks.chi v ξ) * c
  have hc : Continuous g := by
    have h₁ := area_continuous s t
    have h₂ := chi_continuous v
    unfold g
    fun_prop
  have hk : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (area_compact s t)
    exact fun ξ hξ => subset_closure (show area s t ξ ≠ 0 from
      fun hh => hξ (by simp [g, hh]))
  have he : (fun ξ => area s t ξ * (c * conj (Marks.chi v ξ)).re) =
      fun ξ => RCLike.re (g ξ) := by
    funext ξ
    change _ = (g ξ).re
    rw [show g ξ = (area s t ξ : ℂ) * (c * conj (Marks.chi v ξ)) by unfold g; ring,
      Complex.re_ofReal_mul]
  rw [he, integral_re (hc.integrable_of_hasCompactSupport hk)]
  unfold g
  rw [integral_mul_const, h, ← Complex.ofReal_mul]
  exact Complex.re_ofReal_mul _ _

/-! Expand an arbitrary finite family of Fourier energies. The energy
definition sums over a finset. The matrix formulas use its subtype. -/

def power (pos : P → E2) (S : Finset P) (m : P → ℂ) (ξ : E2) : ℝ :=
  ‖∑ p ∈ S, m p * conj (Marks.chi (pos p) ξ)‖ ^ 2

theorem power_continuous (pos : P → E2) (S : Finset P) (m : P → ℂ) :
    Continuous (power pos S m) := by
  unfold power
  refine (continuous_finsetSum S fun p _ => ?_).norm.pow _
  have h := chi_continuous (pos p)
  fun_prop

def crossTerm (pos : P → E2) (m : P → ℂ) (p q : P) (ξ : E2) : ℝ :=
  (m p * conj (m q) * conj (Marks.chi (pos p - pos q) ξ)).re

theorem cross_continuous (pos : P → E2) (m : P → ℂ) (p q : P) :
    Continuous (crossTerm pos m p q) := by
  have h := chi_continuous (pos p - pos q)
  unfold crossTerm
  fun_prop

theorem expand_power (pos : P → E2) (S : Finset P) (m : P → ℂ) (ξ : E2) :
    power pos S m ξ = ∑ p : S, ∑ q : S, crossTerm pos m p q ξ := by
  let a (p : P) := m p * conj (Marks.chi (pos p) ξ)
  have he : power pos S m ξ =
      ((∑ p : S, a p) * conj (∑ p : S, a p)).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    unfold power
    rw [Finset.sum_subtype S (p := fun p => p ∈ S) (by simp)]
  rw [he, map_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hχ : Marks.chi (pos p - pos q) ξ =
      Marks.chi (pos p) ξ * conj (Marks.chi (pos q) ξ) := by
    rw [Marks.chi,inner_sub_right,mul_sub,Marks.phase_sub]
    rfl
  simp only [a,crossTerm,hχ,map_mul]
  congr 1
  ring

def test (s t : ℝ) (g : E2 → ℝ) : ℝ := ∫ ξ, area s t ξ * g ξ

theorem test_sum {ι : Type} (s t : ℝ) (A : Finset ι) (g : ι → E2 → ℝ)
    (hg : ∀ i, Continuous (g i)) :
    test s t (fun ξ => ∑ i ∈ A, g i ξ) = ∑ i ∈ A, test s t (g i) := by
  unfold test
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum A fun i _ =>
    ((area_continuous s t).mul (hg i)).integrable_of_hasCompactSupport
      ((area_compact s t).mul_right (f' := g i))

def weight (s t : ℝ) (v : E2) := coeff s v * coeff t v

theorem test_power (pos : P → E2) (S : Finset P) (m : P → ℂ) (s t : ℝ) :
    test s t (power pos S m) = ∑ p : S, ∑ q : S,
      weight s t (pos p - pos q) * (m p * conj (m q)).re := by
  rw [show power pos S m = _ from funext (expand_power pos S m)]
  rw [test_sum s t Finset.univ (fun p : S => fun ξ => ∑ q : S, crossTerm pos m p q ξ)
    (fun p => continuous_finsetSum _ fun q _ => cross_continuous pos m p q)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [test_sum s t Finset.univ (fun q : S => crossTerm pos m p q)
    (fun q => cross_continuous pos m p q)]
  exact Finset.sum_congr rfl fun q _ => scalar_overlap s t (pos p - pos q) _

theorem aggregate {ι : Type} (pos : P → E2) (S : Finset P) (A : Finset ι)
    (m : ι → P → ℂ) (d : ℝ) (hd : 0 ≤ d) (μ : Measure E2)
    (hμ : ∀ E, Region E → μ E = ENNReal.ofReal ((∑ i ∈ A, energy pos S (m i) E) / d))
    (s t : ℝ) :
    lens s t μ = (∑ p : S, ∑ q : S, weight s t (pos p - pos q) *
      ∑ i ∈ A, (m i p * conj (m i q)).re) / d := by
  let g := fun ξ => (∑ i ∈ A, power pos S (m i) ξ) / d
  have hg : Continuous g :=
    (continuous_finsetSum A fun i _ => power_continuous pos S (m i)).div_const _
  have hn : ∀ ξ, 0 ≤ g ξ := fun ξ => div_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd
  have he : μ = volume.withDensity (fun ξ => ENNReal.ofReal (g ξ)) := by
    apply region_density hg hn
    intro E hE
    rw [hμ E hE]
    unfold g
    rw [integral_div,integral_finsetSum A (fun i _ =>
      region_integrable (power_continuous pos S (m i)) hE)]
    rfl
  have htest : lens s t μ = test s t g := by
    rw [lens, he, integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [ENNReal.toReal_ofReal (hn ξ),smul_eq_mul,area,mul_comm]
  rw [htest]
  have ht : test s t g = (test s t fun ξ => ∑ i ∈ A, power pos S (m i) ξ) / d := by
    unfold test g
    simp_rw [← mul_div_assoc]
    rw [integral_div]
  rw [ht, test_sum s t A (fun i => power pos S (m i)) (fun i => power_continuous _ _ _)]
  simp_rw [test_power]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-! The two families in Z IV.1. The second energy sum is indexed by
global partners with both ends present in the window. For each matrix
entry it reduces exactly to the intersection of the two local pair sets. -/

theorem first_sum (r : P → E2) (f : P → Frame x z) (S : Finset P) (p q : S) :
    (∑ a ∈ labelsOn f S, (mark f r a p * conj (mark f r a q)).re) =
      4 * (f p).first (f q) (r p - r q) := by
  have h := congrArg Complex.re (first_product r f S p q)
  rw [Complex.ofReal_re, Complex.div_ofNat_re, Complex.re_sum] at h
  linarith only [h]

theorem edge_sum (f : P → Frame x z) (S : Finset P) (g : E2 × E2 → ℝ) :
    ∑ ab ∈ edges f (labelsOn f S), g ab =
      ∑ a ∈ labelsOn f S, ∑ b ∈ partnersOn f S a, g (a,b) := by
  simp only [edges,partnersOn,Finset.sum_filter,Finset.sum_product]

theorem second_sum (r : P → E2) (f : P → Frame x z) (S : Finset P) (p q : S) :
    (∑ ab ∈ edges f (labelsOn f S), (difference f r ab p * conj (difference f r ab q)).re) =
      4 * (f p).second (f q) (r p - r q) := by
  let I := (f p).pairs ∩ (f q).pairs
  have hi : I ⊆ edges f (labelsOn f S) := by
    rintro ⟨a,b⟩ hab
    have hp := (Finset.mem_inter.mp hab).1
    obtain ⟨ha,hb,_⟩ := (f p).acute.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨p,p.property,ha⟩,
        Finset.mem_biUnion.mpr ⟨p,p.property,hb⟩⟩,
      ⟨p,hp⟩⟩
  have hz (ab) (_ : ab ∈ edges f (labelsOn f S)) (hn : ab ∉ I) :
      (difference f r ab p * conj (difference f r ab q)).re = 0 := by
    by_cases hp : ab ∈ (f p).pairs
    · have hq : ab ∉ (f q).pairs := fun h => hn (Finset.mem_inter.mpr ⟨hp,h⟩)
      simp [difference,hq]
    · simp [difference,hp]
  rw [← Finset.sum_subset hi hz,Frame.second,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun ab hab => ?_
  obtain ⟨hp,hq⟩ := Finset.mem_inter.mp hab
  simp only [difference,hp,hq,ite_true,Marks.chi,inner_sub_right,mul_sub,Marks.phase_sub]

/-- The sharp comparison matrix. Its entries have the selected-site weight 1/u. -/
def sharp (pos : P → E2) (u : ℝ) (S : Finset P) (s : ℝ) : Matrix S S ℂ :=
  Matrix.of fun p q => ((coeff s (pos p - pos q) / u : ℝ) : ℂ)

private theorem normalizer_nonneg (hu : 0 < u) (S : Finset P) :
    0 ≤ 4 * u ^ 2 * Z u S := by
  unfold Z
  positivity

theorem ordinary_window (pos r : P → E2) (f : P → Frame x z) (hu : 0 < u)
    (S : Finset P) (μ : Measure E2)
    (hμ : ∀ E, Region E → μ E = ENNReal.ofReal (ordinaryMass pos r f u S E)) (s t : ℝ) :
    tau (Z u S) (sharp pos u S s * avg r f S (sharp pos u S t)) = lens s t μ := by
  rw [aggregate pos S (labelsOn f S) (mark f r) _ (normalizer_nonneg hu S) μ hμ,
    tau, Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [first_sum, avg, Matrix.of_apply, sharp, sharp, Matrix.of_apply, Matrix.of_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Frame.first_symm,
    ← neg_sub (pos p) (pos q),coeff_neg]
  unfold weight
  ring

theorem difference_window (pos r : P → E2) (f : P → Frame x z) (hu : 0 < u)
    (S : Finset P) (μ : Measure E2)
    (hμ : ∀ E, Region E → μ E = ENNReal.ofReal (pairMass pos r f u S E)) (s : ℝ) :
    (∑ p, ∑ q, correction r f S (sharp pos u S s) p q) / Z u S = lens s s μ := by
  have he (E) (hE : Region E) : μ E = ENNReal.ofReal
      ((∑ ab ∈ edges f (labelsOn f S), energy pos S (difference f r ab) E) /
        (4 * u ^ 2 * Z u S)) := by
    rw [edge_sum, hμ E hE]
    rfl
  rw [aggregate pos S (edges f (labelsOn f S)) (difference f r) _ (normalizer_nonneg hu S) μ he]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [second_sum,correction,sharp,Matrix.of_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold weight
  ring

/-! Interior radial cutoffs. Subtracting one before the smooth transition
leaves a closed support strictly inside the open disk at each finite stage. -/

def cutoff (s : ℝ) (n : ℕ) (a : E2) : ℂ :=
  ↑(smoothTransition ((n : ℝ) * (s ^ 2 - ‖a‖ ^ 2) - 1))

theorem cutoff_smooth (s : ℝ) (n : ℕ) : ContDiff ℝ ∞ (cutoff s n) := by
  have h : ContDiff ℝ ∞ (fun a : E2 => (n : ℝ) * (s ^ 2 - ‖a‖ ^ 2) - 1) :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).sub contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (smoothTransition.contDiff.comp h)

theorem cutoff_support (hs : 0 < s) (n : ℕ) :
    tsupport (cutoff s n) ⊆ ball (0 : E2) s := by
  let H := fun a : E2 => (n : ℝ) * (s ^ 2 - ‖a‖ ^ 2) - 1
  have hc : Continuous H := by unfold H; fun_prop
  have hsub : Function.support (cutoff s n) ⊆ {a | 0 ≤ H a} := by
    intro a ha
    change 0 ≤ H a
    by_contra! h
    apply ha
    change (smoothTransition (H a) : ℂ) = 0
    rw [smoothTransition.zero_of_nonpos h.le, Complex.ofReal_zero]
  intro a ha
  have h : 0 ≤ H a := closure_minimal hsub (isClosed_le continuous_const hc) ha
  rw [mem_ball,dist_zero_right]
  by_contra! hn
  have hsq : s ^ 2 ≤ ‖a‖ ^ 2 := by gcongr
  unfold H at h
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
    (sub_nonpos.mpr hsq)]

theorem cutoff_compact (hs : 0 < s) (n : ℕ) : HasCompactSupport (cutoff s n) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 s)
    ((subset_tsupport _).trans ((cutoff_support hs n).trans ball_subset_closedBall))

def smoothDisk (hs : 0 < s) (n : ℕ) : Disk s where
  φ := (cutoff_compact hs n).toSchwartzMap (cutoff_smooth s n)
  support := cutoff_support hs n
  radial a b h := by change cutoff s n a = cutoff s n b; rw [cutoff,cutoff,h]
  bounds a := by
    change (cutoff s n a).im = 0 ∧ (cutoff s n a).re ∈ Set.Icc (0:ℝ) 1
    exact ⟨rfl,smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem cutoff_outside (hs : 0 < s) (n : ℕ) {a : E2} (ha : a ∉ ball (0 : E2) s) :
    cutoff s n a = 0 := by
  by_contra h
  exact ha (cutoff_support hs n (subset_tsupport _ h))

theorem cutoff_inside {a : E2} (ha : a ∈ ball (0 : E2) s) :
    ∀ᶠ n : ℕ in atTop, cutoff s n a = 1 := by
  rw [mem_ball,dist_zero_right] at ha
  have h : 0 < s ^ 2 - ‖a‖ ^ 2 := sub_pos.mpr (by gcongr)
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually
    (eventually_ge_atTop 2)] with n hn
  change 2 ≤ (n : ℝ) * (s ^ 2 - ‖a‖ ^ 2) at hn
  rw [cutoff,smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one]

theorem smooth_coeff (hs : 0 < s) (v : E2) :
    Tendsto (fun n => (𝓕 (smoothDisk hs n).φ) v) atTop (𝓝 (coeff s v : ℂ)) := by
  let F (n : ℕ) (a : E2) := conj (Marks.chi v a) * cutoff s n a
  have hf (n : ℕ) : (𝓕 (smoothDisk hs n).φ) v = ∫ a, F n a := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    change Marks.phase (-2 * π * ⟪a,v⟫_ℝ) * cutoff s n a =
      conj (Marks.phase (2 * π * ⟪a,v⟫_ℝ)) * cutoff s n a
    rw [neg_mul,neg_mul,Marks.phase_neg]
  simp_rw [hf]
  rw [← integral_pulse]
  let D := ball (0 : E2) s
  refine tendsto_integral_of_dominated_convergence (F := F) (D.indicator (fun _ => (1:ℝ)))
    (fun n => ?_) ?_ (fun n => Eventually.of_forall fun a => ?_)
    (Eventually.of_forall fun a => ?_)
  · have hc := (cutoff_smooth s n).continuous
    have hv := chi_continuous v
    exact (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable
  · exact (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  · by_cases ha : a ∈ D
    · rw [Set.indicator_of_mem ha]
      simp only [F,norm_mul, RCLike.norm_conj, Marks.norm_chi,one_mul,cutoff,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg _)]
      exact smoothTransition.le_one _
    · rw [Set.indicator_of_notMem ha]
      simp [F,cutoff_outside hs n ha]
  · refine tendsto_const_nhds.congr' ?_
    by_cases ha : a ∈ D
    · filter_upwards [cutoff_inside ha] with n hn
      change a ∈ ball (0 : E2) s at ha
      simp only [F,hn,pulse,Set.indicator_of_mem ha,mul_one]
    · exact Eventually.of_forall fun n => by
        change a ∉ ball (0 : E2) s at ha
        simp only [pulse,Set.indicator_of_notMem ha,F,cutoff_outside hs n ha,mul_zero]

theorem smooth_diag (hs : 0 < s) :
    Tendsto (fun n => ((𝓕 (smoothDisk hs n).φ) 0).re) atTop (𝓝 (π * s ^ 2)) := by
  simpa only [Function.comp_def,Complex.ofReal_re,coeff_zero hs] using
    (Complex.continuous_re.tendsto _).comp (smooth_coeff hs 0)

theorem smooth_entry (pos : P → E2) (u : ℝ) (S : Finset P) (hs : 0 < s) (p q : S) :
    Tendsto (fun n => T pos u S (smoothDisk hs n) p q) atTop (𝓝 (sharp pos u S s p q)) := by
  simp only [T,Matrix.submatrix_apply,kernel,Matrix.of_apply,sharp,Complex.ofReal_div]
  exact (smooth_coeff hs (pos p - pos q)).div_const _

theorem smooth_ordinary (pos r : P → E2) (f : P → Frame x z) (hu : 0 < u)
    (S : Finset P) (μ : Measure E2)
    (hμ : ∀ E, Region E → μ E = ENNReal.ofReal (ordinaryMass pos r f u S E))
    (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun n => tau (Z u S)
      (T pos u S (smoothDisk hs n) * avg r f S (T pos u S (smoothDisk ht n))))
      atTop (𝓝 (lens s t μ)) := by
  rw [← ordinary_window pos r f hu S μ hμ]
  simp only [tau,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,avg,Matrix.of_apply]
  refine Tendsto.div_const ((Complex.continuous_re.tendsto _).comp ?_) _
  refine tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_
  exact (smooth_entry pos u S hs p q).mul
    (tendsto_const_nhds.mul (smooth_entry pos u S ht q p))

theorem smooth_difference (pos r : P → E2) (f : P → Frame x z) (hu : 0 < u)
    (S : Finset P) (μ : Measure E2)
    (hμ : ∀ E, Region E → μ E = ENNReal.ofReal (pairMass pos r f u S E))
    (hs : 0 < s) :
    Tendsto (fun n => (∑ p, ∑ q, correction r f S (T pos u S (smoothDisk hs n)) p q) /
      Z u S) atTop (𝓝 (lens s s μ)) := by
  rw [← difference_window pos r f hu S μ hμ]
  unfold correction
  refine Tendsto.div_const (tendsto_finsetSum _ fun p _ =>
    tendsto_finsetSum _ fun q _ => ?_) _
  exact ((smooth_entry pos u S hs p q).norm.pow 2).mul tendsto_const_nhds

/-- Choose a common approximation index in each window for a convergent
sequence of targets. We use this for the pair of trace tests. -/
theorem diagonal {X : Type} [PseudoMetricSpace X] {a : ℕ → ℕ → X} {b : ℕ → X} {c : X}
    (ha : ∀ n, Tendsto (a n) atTop (𝓝 (b n))) (hb : Tendsto b atTop (𝓝 c)) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ Tendsto (fun n => a n (d n)) atTop (𝓝 c) := by
  obtain ⟨ε, _, hpos, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h (n : ℕ) : ∃ m, n ≤ m ∧ dist (b n) (a n m) ≤ ε n := by
    obtain ⟨m,hm,hc⟩ := ((eventually_ge_atTop n).and
      (Metric.tendsto_nhds.mp (ha n) _ (hpos n))).exists
    exact ⟨m,hm,(dist_comm _ _).trans_le hc.le⟩
  choose d hd he using h
  exact ⟨d, tendsto_atTop_mono hd tendsto_id, hb.congr_dist
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => dist_nonneg) he)⟩

end Trace

open Trace

variable {P : Type} {pos r : P → E2} {u x z s : ℝ} {f : P → Frame x z}

/-- Apply the sharp overlap tests to the two given vague limits. On
each finite window, approximate both sharp tests by the same stage of
the smooth cutoffs. This keeps the entire subsequence supplied by L. -/
theorem traceData_of_limits (hu : 0 < u) {W : Windows pos} (L : Limits pos r f u W)
    (hs : 0 < s) : ∃ A : TraceData L s, A.j = id := by
  have hh : (0 : ℝ) < 1/2 := by norm_num
  let S (n : ℕ) := W.S (L.k n)
  let a (n m : ℕ) : ℝ × ℝ :=
    (tau (Z u (S n)) (T pos u (S n) (smoothDisk hh m) *
        avg r f (S n) (T pos u (S n) (smoothDisk hs m))),
      (∑ p, ∑ q, correction r f (S n) (T pos u (S n) (smoothDisk hs m)) p q) / Z u (S n))
  let b (n : ℕ) := (lens (1/2) s (L.m n), lens s s (L.n n))
  have ha (n : ℕ) : Tendsto (a n) atTop (𝓝 (b n)) :=
    (smooth_ordinary pos r f hu (S n) (L.m n) (L.ordinary n) hh hs).prodMk_nhds
      (smooth_difference pos r f hu (S n) (L.n n) (L.pairs n) hs)
  have hb : Tendsto b atTop (𝓝 (lens (1/2) s L.η, lens s s L.ζ)) :=
    (lens_vague L.limitη (1/2) s).prodMk_nhds (lens_vague L.limitζ s s)
  obtain ⟨d,hd,hdg⟩ := diagonal ha hb
  have hbig := (smooth_diag hh).comp hd
  rw [show π * (1/2) ^ 2 = π / 4 by ring] at hbig
  exact ⟨⟨id,strictMono_id,fun n => smoothDisk hh (d n),fun n => smoothDisk hs (d n),
    hbig,(smooth_diag hs).comp hd, (continuous_fst.tendsto _).comp hdg,
    (continuous_snd.tendsto _).comp hdg⟩,rfl⟩

/-- §8.2, the selected aggregate trace and correction limits in Z IV.
The sampling bound is needed elsewhere for contraction, and is unused here. -/
theorem zPairData : ZPairData := by
  intro P pos r u x z f hu _ W L s hs _
  exact ⟨(traceData_of_limits hu L hs).choose⟩

end ShortPair
end Layers
