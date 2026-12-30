-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Support
public import MarkedGaps.Foundation

/-!
# Local weak limits of planar measures
Version 1.00. Extract one subsequence at a time, preserving open-set bounds
and allowing a vanishing error in the excluded radius.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.WeakLimit

open MeasureTheory Filter Metric Set
open scoped Topology NNReal

/-- The first clause tests the inner closed disk. The second keeps the
open-set lower bound throughout the larger open disk. -/
def LocalLimit (η : ℕ → Measure Plane) (μ : Measure Plane) : Prop :=
  (∀ f : Plane → ℝ, Continuous f → tsupport f ⊆ closedBall 0 1 →
    Tendsto (fun n => ∫ x, f x ∂η n) atTop (𝓝 (∫ x, f x ∂μ))) ∧
  (∀ U : Set Plane, IsOpen U → U ⊆ ball 0 2 →
    ∀ a : ℝ, a < μ.real U → ∀ᶠ n in atTop, a < (η n).real U)

variable {η ν : ℕ → Measure Plane} {μ ρ : Measure Plane}

/-- Reindex the local finiteness assumption when refining a subsequence. -/
theorem locallyFinite_comp (η : ℕ → Measure Plane) [hη : ∀ n, IsLocallyFiniteMeasure (η n)]
    (φ : ℕ → ℕ) : ∀ n, IsLocallyFiniteMeasure ((η ∘ φ) n) :=
  fun n => hη (φ n)

/-- Refining a subsequence keeps all tests and open-set inequalities. -/
theorem LocalLimit.comp (h : LocalLimit η μ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LocalLimit (η ∘ φ) μ := by
  exact ⟨fun f hf hs => (h.1 f hf hs).comp hφ.tendsto_atTop,
    fun U hU hs a ha => hφ.tendsto_atTop.eventually (h.2 U hU hs a ha)⟩

/-- An eventual upper bound on an open set survives extraction. -/
theorem LocalLimit.le (h : LocalLimit η μ) {U : Set Plane} (hU : IsOpen U)
    (hs : U ⊆ ball 0 2) {b : ℝ} (hb : ∀ᶠ n in atTop, (η n).real U ≤ b) :
    μ.real U ≤ b := by
  by_contra! hlt
  obtain ⟨n, hn, hn'⟩ := ((h.2 U hU hs b hlt).and hb).exists
  exact hn.not_ge hn'

/-- No integral tested by a local limit sees the boundary of the outer disk. -/
theorem LocalLimit.restrict (h : LocalLimit η μ) :
    LocalLimit η (μ.restrict (ball 0 2)) := by
  constructor
  · intro f hf hs
    have hsub : tsupport f ⊆ ball 0 2 :=
      hs.trans (closedBall_subset_ball (by norm_num))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hsub x) hx))]
    exact h.1 f hf hs
  · intro U hU hs a ha
    rw [measureReal_restrict_apply hU.measurableSet, inter_eq_self_of_subset_left hs] at ha
    exact h.2 U hU hs a ha

/-- The moving half-disks all lie in the region tested by the open-set bound. -/
theorem LocalLimit.halfDisks (h : LocalLimit η μ)
    (hb : ∀ n z, (η n).real (ball z (1/2)) ≤ 1) :
    ∀ z : Plane, ‖z‖ ≤ 1/2 → μ.real (ball z (1/2)) ≤ 1 := by
  intro z hz
  apply h.le isOpen_ball _ (Eventually.of_forall fun n => hb n z)
  apply ball_subset_ball'
  rw [dist_zero_right]
  linarith

/-- The two open-set lower bounds hold simultaneously on the same tail. -/
theorem LocalLimit.joint_le (h : LocalLimit η μ) (h' : LocalLimit ν ρ)
    {E F : Set Plane} (hE : IsOpen E) (hF : IsOpen F)
    (hE' : E ⊆ ball 0 2) (hF' : F ⊆ ball 0 2)
    (hb : ∀ᶠ n in atTop, (η n).real E + (ν n).real F ≤ 1) :
    μ.real E + ρ.real F ≤ 1 := by
  by_contra! hlt
  obtain ⟨a, ha, ha'⟩ := exists_between (show 1 - ρ.real F < μ.real E by linarith)
  obtain ⟨n, hn, hn', hn''⟩ :=
    ((h.2 E hE hE' a ha').and ((h'.2 F hF hF' (1-a) (by linarith)).and hb)).exists
  linarith

/-- Restricting the two limits to the open disk permits arbitrary bounded open sets. -/
theorem LocalLimit.joint_le_restrict (h : LocalLimit η μ) (h' : LocalLimit ν ρ)
    [∀ n, IsLocallyFiniteMeasure (η n)] [∀ n, IsLocallyFiniteMeasure (ν n)]
    {E F : Set Plane} (hE : IsOpen E) (hF : IsOpen F)
    (bE : Bornology.IsBounded E) (bF : Bornology.IsBounded F)
    (hb : ∀ᶠ n in atTop, (η n).real E + (ν n).real F ≤ 1) :
    (μ.restrict (ball 0 2)).real E + (ρ.restrict (ball 0 2)).real F ≤ 1 := by
  rw [measureReal_restrict_apply hE.measurableSet, measureReal_restrict_apply hF.measurableSet]
  apply h.joint_le h' (hE.inter isOpen_ball) (hF.inter isOpen_ball)
    inter_subset_right inter_subset_right
  filter_upwards [hb] with n hn
  exact le_trans (add_le_add (measureReal_mono inter_subset_left bE.measure_lt_top.ne)
    (measureReal_mono inter_subset_left bF.measure_lt_top.ne)) hn

/-- The limits with no outer boundary mass retain joint bounds on all
bounded open sets, even when those sets reach beyond the outer disk. -/
theorem LocalLimit.joint_le_bounded (h : LocalLimit η μ) (h' : LocalLimit ν ρ)
    [∀ n, IsLocallyFiniteMeasure (η n)] [∀ n, IsLocallyFiniteMeasure (ν n)]
    (hμ : μ (ball 0 2)ᶜ = 0) (hρ : ρ (ball 0 2)ᶜ = 0)
    {E F : Set Plane} (hE : IsOpen E) (hF : IsOpen F)
    (bE : Bornology.IsBounded E) (bF : Bornology.IsBounded F)
    (hb : ∀ᶠ n in atTop, (η n).real E + (ν n).real F ≤ 1) :
    μ.real E + ρ.real F ≤ 1 := by
  have hj := h.joint_le_restrict h' hE hF bE bF hb
  rwa [Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := ball 0 2) hμ,
    Measure.restrict_eq_self_of_ae_mem (μ := ρ) (s := ball 0 2) hρ] at hj

/-- The excluded radii may approach the target from either side. -/
theorem LocalLimit.ae_gap_of_tendsto (h : LocalLimit η μ) [IsFiniteMeasure μ]
    {r : ℝ} (hr : r ≤ 2) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 r))
    (hg : ∀ᶠ n in atTop, ∀ᵐ x ∂η n, s n ≤ ‖x‖) :
    ∀ᵐ x ∂μ, r ≤ ‖x‖ := by
  obtain ⟨t, _, ht, htlim⟩ := exists_seq_strictMono_tendsto r
  have hall : ∀ᵐ x ∂μ, ∀ i, t i ≤ ‖x‖ := by
    rw [ae_all_iff]
    intro i
    have hzero : μ.real (ball 0 (t i)) ≤ 0 := by
      apply h.le isOpen_ball (ball_subset_ball ((ht i).le.trans hr))
      filter_upwards [hs.eventually_const_lt (ht i), hg] with n hn hgn
      have hz : η n (ball 0 (t i)) = 0 := by
        apply measure_mono_null _ (ae_iff.mp hgn)
        intro x hx
        exact not_le.mpr ((mem_ball_zero_iff.mp hx).trans hn)
      simp [Measure.real, hz]
    have hz := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      (le_antisymm hzero measureReal_nonneg)
    apply ae_iff.mpr
    exact measure_mono_null (fun x hx => mem_ball_zero_iff.mpr (lt_of_not_ge hx)) hz
  filter_upwards [hall] with x hx
  exact le_of_tendsto htlim (Eventually.of_forall hx)

/-- Recover the exact gap from a sequence of shrinking errors. -/
theorem LocalLimit.ae_gap (h : LocalLimit η μ) [IsFiniteMeasure μ]
    {r : ℝ} (hr : r ≤ 2) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ n, ∀ᵐ x ∂η n, r - ε n ≤ ‖x‖) :
    ∀ᵐ x ∂μ, r ≤ ‖x‖ := by
  apply h.ae_gap_of_tendsto hr (s := fun n => r - ε n) _ (Eventually.of_forall hg)
  simpa using (tendsto_const_nhds (x := r)).sub hε

/-- After removing the outer boundary, the target radius need not be bounded. -/
theorem LocalLimit.ae_gap_restrict (h : LocalLimit η μ) [IsFiniteMeasure μ]
    {r : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hg : ∀ n, ∀ᵐ x ∂η n, r - ε n ≤ ‖x‖) :
    ∀ᵐ x ∂μ.restrict (ball 0 2), r ≤ ‖x‖ := by
  have hmin := h.ae_gap (min_le_right r 2) hε fun n =>
    (hg n).mono fun _ hx => (sub_le_sub (min_le_left r 2) (le_refl (ε n))).trans hx
  filter_upwards [ae_restrict_of_ae hmin, ae_restrict_mem measurableSet_ball] with x hx hball
  exact (min_le_iff.mp hx).resolve_right (mem_ball_zero_iff.mp hball).not_ge

/-- A single finite subcover controls the mass on a compact set for every index. -/
theorem uniform_mass_bound (η : ℕ → Measure Plane) [∀ n, IsLocallyFiniteMeasure (η n)]
    (hb : ∀ n z, (η n).real (ball z (1/2)) ≤ 1) {K : Set Plane} (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ n, (η n).real K ≤ C := by
  obtain ⟨t, _, ht, hcover⟩ := hK.finite_cover_balls (show (0 : ℝ) < 1/2 by norm_num)
  let I := ht.toFinset
  have hsub : K ⊆ ⋃ z ∈ I, ball z (1/2) := by simpa [I] using hcover
  have hbounded : Bornology.IsBounded (⋃ z ∈ I, ball z (1/2)) :=
    (Bornology.isBounded_biUnion_finset I).mpr fun _ _ => isBounded_ball
  refine ⟨I.card, fun n => ?_⟩
  calc
    (η n).real K ≤ (η n).real (⋃ z ∈ I, ball z (1/2)) :=
      measureReal_mono hsub hbounded.measure_lt_top.ne
    _ ≤ ∑ z ∈ I, (η n).real (ball z (1/2)) :=
      measureReal_biUnion_finset_le I (fun z => ball z (1/2))
    _ ≤ ∑ _z ∈ I, (1 : ℝ) := Finset.sum_le_sum fun z _ => hb n z
    _ = ((I.card : ℝ≥0) : ℝ) := by simp

/-- On a compact metric space use Prokhorov compactness of probability measures
jointly with compactness of the mass interval. The reconstruction identity also
holds for measures of mass zero. -/
private theorem finite_subseq {K : Set Plane} [CompactSpace K] [Nonempty K]
    (m : ℕ → FiniteMeasure K) {C : ℝ≥0} (hm : ∀ n, (m n).mass ≤ C) :
    ∃ (φ : ℕ → ℕ) (p : FiniteMeasure K), StrictMono φ ∧ Tendsto (m ∘ φ) atTop (𝓝 p) := by
  let u (n : ℕ) := ((m n).mass, (m n).normalize)
  have hc : IsCompact (Icc 0 C ×ˢ (univ : Set (ProbabilityMeasure K))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨⟨c, q⟩, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := u)
    (fun n => ⟨⟨bot_le, hm n⟩, mem_univ _⟩)
  refine ⟨φ, c • q.toFiniteMeasure, hφ, ?_⟩
  have hmass : Tendsto (fun n => (m (φ n)).mass) atTop (𝓝 c) := hlim.fst_nhds
  have hprob : Tendsto (fun n => (m (φ n)).normalize.toFiniteMeasure) atTop
      (𝓝 q.toFiniteMeasure) :=
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto q).comp hlim.snd_nhds
  exact (hmass.smul hprob).congr (fun n => (m (φ n)).self_eq_mass_smul_normalize.symm)

/-- A locally finite measure restricted to a compact set, bundled for weak convergence. -/
def compactRestrict (μ : Measure Plane) [IsLocallyFiniteMeasure μ]
    {K : Set Plane} (hK : IsCompact K) : FiniteMeasure Plane :=
  ⟨μ.restrict K, isFiniteMeasure_restrict.mpr hK.measure_ne_top⟩

/-- Weak convergence of the restrictions on a fixed compact set.
The limit is a finite measure on the plane carried by that compact set. -/
theorem exists_weakLimit_restrict (η : ℕ → Measure Plane) [∀ n, IsLocallyFiniteMeasure (η n)]
    (hb : ∀ n z, (η n).real (ball z (1/2)) ≤ 1) {K : Set Plane} (hK : IsCompact K) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure Plane), StrictMono φ ∧ (μ : Measure Plane) Kᶜ = 0 ∧
      Tendsto (fun n => compactRestrict (η (φ n)) hK) atTop (𝓝 μ) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨id, 0, strictMono_id, by simp, tendsto_const_nhds.congr fun n => ?_⟩
    apply FiniteMeasure.toMeasure_injective
    exact (Measure.restrict_empty (μ := η n)).symm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  let m (n : ℕ) : FiniteMeasure K :=
    ⟨(η n).comap Subtype.val, ⟨by
      rw [comap_subtypeVal_apply hK.measurableSet, image_univ, Subtype.range_val]
      exact hK.measure_lt_top⟩⟩
  obtain ⟨C, hC⟩ := uniform_mass_bound η hb hK
  have hm (n : ℕ) : (m n).mass ≤ C := by
    change ((η n).comap (Subtype.val : K → Plane) univ).toNNReal ≤ C
    rw [comap_subtypeVal_apply hK.measurableSet, image_univ, Subtype.range_val]
    exact hC n
  obtain ⟨φ, p, hφ, hp⟩ := finite_subseq m hm
  refine ⟨φ, p.map Subtype.val, hφ, ?_, ?_⟩
  · rw [FiniteMeasure.toMeasure_map,
      Measure.map_apply measurable_subtypeVal hK.measurableSet.compl]
    simp
  · apply ((FiniteMeasure.continuous_map continuous_subtypeVal).tendsto p |>.comp hp).congr
    intro n
    exact FiniteMeasure.toMeasure_injective (map_comap_subtypeVal hK.measurableSet (η (φ n)))

/-- Portmanteau for finite measures, in the eventual real-valued form.
Use the closed complement and convergence of the total masses. -/
theorem eventually_lt_measureReal_open {m : ℕ → FiniteMeasure Plane} {p : FiniteMeasure Plane}
    (ht : Tendsto m atTop (𝓝 p)) {U : Set Plane} (hU : IsOpen U)
    {a : ℝ} (ha : a < (p : Measure Plane).real U) :
    ∀ᶠ n in atTop, a < (m n : Measure Plane).real U := by
  obtain ⟨b, hb, hb'⟩ := exists_between
    (show (p : Measure Plane).real Uᶜ < (p : Measure Plane).real univ - a by
      rw [measureReal_compl hU.measurableSet]
      linarith)
  have hlim := FiniteMeasure.limsup_measure_closed_le_of_tendsto ht hU.isClosed_compl
  have hupper := eventually_lt_of_limsup_lt
    (hlim.trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr hb))
  have hmass : Tendsto (fun n => (m n : Measure Plane).real univ) atTop
      (𝓝 ((p : Measure Plane).real univ)) :=
    (NNReal.continuous_coe.tendsto p.mass).comp ht.mass
  filter_upwards [hupper, hmass.eventually_const_lt
    (show a + b < (p : Measure Plane).real univ by linarith)] with n hn hn'
  have hc : (m n : Measure Plane).real Uᶜ < b :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hn
  rw [measureReal_compl hU.measurableSet] at hc
  linarith

/-- Weak convergence on a compact set controls the original integrals of
continuous tests supported there, including complex and vector-valued tests. -/
theorem tendsto_integral_of_tendsto_restrict [∀ n, IsLocallyFiniteMeasure (η n)]
    {K : Set Plane} {hK : IsCompact K} {p : FiniteMeasure Plane}
    (ht : Tendsto (fun n => compactRestrict (η n) hK) atTop (𝓝 p))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : Continuous f) (hs : tsupport f ⊆ K) :
    Tendsto (fun n => ∫ x, f x ∂η n) atTop (𝓝 (∫ x, f x ∂(p : Measure Plane))) := by
  have hz : ∀ x, x ∉ K → f x = 0 :=
    fun _ hx => image_eq_zero_of_notMem_tsupport (mt (@hs _) hx)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hb : ∀ x, ‖f x‖ ≤ max 0 C := by
    intro x
    by_cases hx : x ∈ K
    · exact (hC x hx).trans (le_max_right _ _)
    · rw [hz x hx, norm_zero]
      exact le_max_left _ _
  apply (FiniteMeasure.tendsto_integral_of_continuous_of_norm_le _ hf hb ht).congr
  exact fun n => setIntegral_eq_integral_of_forall_compl_eq_zero (μ := η n) hz

/-- No containment in the compact set is needed here. Restriction only
decreases the original mass on a bounded open set. -/
theorem eventually_lt_of_tendsto_restrict [∀ n, IsLocallyFiniteMeasure (η n)]
    {K : Set Plane} {hK : IsCompact K} {p : FiniteMeasure Plane}
    (ht : Tendsto (fun n => compactRestrict (η n) hK) atTop (𝓝 p))
    {U : Set Plane} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    {a : ℝ} (ha : a < (p : Measure Plane).real U) :
    ∀ᶠ n in atTop, a < (η n).real U := by
  filter_upwards [eventually_lt_measureReal_open ht hU ha] with n hn
  change a < ((η n).restrict K).real U at hn
  rw [measureReal_restrict_apply hU.measurableSet] at hn
  exact hn.trans_le (measureReal_mono inter_subset_left hbounded.measure_lt_top.ne)

/-- Restriction to any compact set containing the closed unit disk suffices. -/
theorem localLimit_of_tendsto_restrict [∀ n, IsLocallyFiniteMeasure (η n)]
    {K : Set Plane} {hK : IsCompact K} {p : FiniteMeasure Plane}
    (ht : Tendsto (fun n => compactRestrict (η n) hK) atTop (𝓝 p))
    (hsub : closedBall 0 1 ⊆ K) : LocalLimit η (p : Measure Plane) := by
  refine ⟨fun _ hf hs => tendsto_integral_of_tendsto_restrict ht hf (hs.trans hsub), ?_⟩
  exact fun _ hU hs _ ha => eventually_lt_of_tendsto_restrict ht hU
    (isBounded_ball.subset hs) ha

/-- Extract a finite local limit for all continuous real tests on the plane
supported in the closed unit disk. The open-set lower bound holds in the open
disk of radius two. -/
theorem exists_localLimit (η : ℕ → Measure Plane) [∀ n, IsLocallyFiniteMeasure (η n)]
    (hb : ∀ n z, (η n).real (ball z (1/2)) ≤ 1) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Plane), StrictMono φ ∧ IsFiniteMeasure μ ∧
      μ (closedBall 0 2)ᶜ = 0 ∧ LocalLimit (η ∘ φ) μ := by
  obtain ⟨φ, p, hφ, hp, ht⟩ := exists_weakLimit_restrict η hb
    (isCompact_closedBall (0 : Plane) 2)
  refine ⟨φ, p, hφ, p.prop, hp, ?_⟩
  have := locallyFinite_comp η φ
  exact localLimit_of_tendsto_restrict (η := η ∘ φ) ht (closedBall_subset_closedBall (by norm_num))

/-- A version with topological support and no mass on the outer boundary.
This permits joint estimates on arbitrary bounded open sets by intersecting
them with the outer disk. -/
theorem exists_localLimit_supported (η : ℕ → Measure Plane) [∀ n, IsLocallyFiniteMeasure (η n)]
    (hb : ∀ n z, (η n).real (ball z (1/2)) ≤ 1) :
    ∃ (φ : ℕ → ℕ) (μ : Measure Plane), StrictMono φ ∧ IsFiniteMeasure μ ∧
      μ.support ⊆ closedBall 0 2 ∧ μ (ball 0 2)ᶜ = 0 ∧ LocalLimit (η ∘ φ) μ := by
  obtain ⟨φ, μ, hφ, hfin, _, hlim⟩ := exists_localLimit η hb
  have hmem : ball 0 2 ∈ ae (μ.restrict (ball 0 2)) :=
    ae_restrict_mem measurableSet_ball
  exact ⟨φ, μ.restrict (ball 0 2), hφ, inferInstance,
    Measure.support_subset_of_isClosed isClosed_closedBall
      (mem_of_superset hmem ball_subset_closedBall), hmem, hlim.restrict⟩

end MarkedGaps.WeakLimit
