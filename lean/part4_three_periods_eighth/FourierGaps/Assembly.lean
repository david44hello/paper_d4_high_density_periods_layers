-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PeriodLimit
public import FourierGaps.LayerLimit
public import FourierGaps.LayerSeries
public import FourierGaps.CompactFrame
public import FourierGaps.Extraction
public import FourierGaps.Detecting
public import FourierGaps.ProbeCount
public import FourierGaps.Packing
public import FourierGaps.PeriodicEnergy
public import FourierGaps.Rigidity
public import FourierGaps.Matching
public import FourierGaps.ChartReduction
public import FourierGaps.SampleMoments
public import FourierGaps.SampleRows
public import FourierGaps.SampleVolume
public import FourierGaps.FinalDirection

/-!
# The gap reduction and its applications
Version 2.00. Both exact classifications give the two high-density stability results.
-/
@[expose] public section
noncomputable section
namespace FourierGaps

/-- Deducing (4) from the rough estimate, chart rigidity and the positive lower limit of signed excess per unit strain. -/
theorem signed_from_bounds (pre : PreliminaryBound)
    (lim : PositiveStrainLimit) : SignedEstimate :=
  estimate_from_strain_limit (fun P θ => P.badMass_nonneg θ) pre chartRigidity lim

/-- The positive probe controls the local population. The remaining countably
many cutoffs test every compact subset of the open frequency ball. -/
theorem detectingProbes : ∃ (φ : ℕ → Probe) (K : ℝ), 0 < K ∧ Detecting φ K := by
  obtain ⟨ψ, c, hc, hp, hb⟩ := positive_probe
  obtain ⟨K, hk, hcontrol⟩ := probe_count ψ c hc hp hb
  apply detecting_of_control (ψ := ψ) hk
  intro X hper hd
  obtain ⟨P⟩ := (periodic_iff X).mp hper
  exact hcontrol X P (P.size_pos hd) (P.density_eq hd)

/-- The periodic branch has the exact row formula even with multiplicities. -/
theorem periodicEnergy : PeriodicEnergy :=
  fun P hd a ha => ⟨periodic_energy P hd a ha, periodic_row_ge_one P hd a ha⟩

/-- The periodic and nonperiodic alternatives, with quantitative control of the exceptional set. -/
theorem collar : Collar := collar_from_packing periodicEnergy packing

/-- Section 5, using the signed-energy lemma of Sections 3 and 4. -/
theorem reduction_from_signed (h : SignedEstimate) : GapReduction :=
  reduction_iff_extraction.mpr
    (extraction_from_estimates h collar periodicFourier detectingProbes (@good_of_rigid_limit))

/-- The two bounds suffice since the equality assertion is proved. -/
theorem reduction_from_bounds (pre : PreliminaryBound)
    (lim : PositiveStrainLimit) : GapReduction :=
  reduction_from_signed (signed_from_bounds pre lim)

/-- For half-density configurations with three periods and shrinking
covolume margins, translation-bounded unit-gap limits of translates have
three periods of covolume at most twice the square root of six. -/
theorem periodClosure : PeriodClosure :=
  periodClosure_of_compactness compactFrames

/-- The layer closure used in Theorem 1 assumes half-density in every
approximant. The limiting common covolume remains positive and bounded by
the given upper bound, even for independently varying shapes and offsets. -/
theorem layerClosure : LayerClosure :=
  Layers.closure_from_series (fun p _ hi r => layer_finite p hi r) (@layer_series_limit)

/-- The perturbed comparison given the reduction estimates and the two classifications. -/
theorem comparison_from_bounds (pre : PreliminaryBound)
    (lim : PositiveStrainLimit)
    (p3 : Proposition3) (p4 : Proposition4) :
    HighDensity :=
  highDensity_of_classification (reduction_from_bounds pre lim)
    p3 p4 layerClosure periodClosure

/-- The signed lemma conditional on the finite estimates only. -/
theorem signed_from_charts {F : ChartFamily} (hm : MomentConstruction F) (hr : RowComparison F) :
    SignedEstimate :=
  signed_from_bounds (rough_from_charts hm hr) (positive_from_charts hm hr)

/-- Theorem 2 given the finite estimates in Sections 3 and 4.1. -/
theorem reduction_from_charts {F : ChartFamily} (hm : MomentConstruction F) (hr : RowComparison F) :
    GapReduction := reduction_from_signed (signed_from_charts hm hr)

/-- Theorem 1 given those estimates and the two classifications. -/
theorem comparison_from_charts {F : ChartFamily} (hm : MomentConstruction F) (hr : RowComparison F)
    (p3 : Proposition3) (p4 : Proposition4) :
    HighDensity :=
  highDensity_of_classification (reduction_from_charts hm hr)
    p3 p4 layerClosure periodClosure

theorem signed_from_rows (hr : RowComparison sampledCharts) : SignedEstimate :=
  signed_from_charts sample_moments hr

theorem reduction_from_rows (hr : RowComparison sampledCharts) : GapReduction :=
  reduction_from_charts sample_moments hr

theorem comparison_from_rows (hr : RowComparison sampledCharts)
    (p3 : Proposition3) (p4 : Proposition4) : HighDensity :=
  comparison_from_charts sample_moments hr p3 p4

/-- It suffices to prove the volume bound for the sampled atlas. -/
theorem signed_from_volume (hv : SampleVolume) : SignedEstimate :=
  signed_from_rows (rows_from_volume hv)

theorem reduction_from_volume (hv : SampleVolume) : GapReduction :=
  reduction_from_signed (signed_from_volume hv)

theorem comparison_from_volume (hv : SampleVolume)
    (p3 : Proposition3) (p4 : Proposition4) : HighDensity :=
  comparison_from_rows (rows_from_volume hv) p3 p4

/-- The signed-energy lemma (4) and its rigidity assertion. -/
theorem signed_estimate : SignedEstimate := signed_from_rows sample_rows

/-- Theorem 2. For classes of half-density configurations satisfying the limiting
gap hypothesis, Gaussian comparison and periodic equality rigidity hold uniformly
for all large indices and sufficiently small positive parameters. -/
theorem gap_reduction : GapReduction := reduction_from_signed signed_estimate

/-- Theorem 1, conditional only on the two exact classifications. -/
theorem comparison_from_classifications (p3 : Proposition3) (p4 : Proposition4) : HighDensity :=
  highDensity_of_classification gap_reduction p3 p4 layerClosure periodClosure

theorem comparison_from_generators (h : CommonGenerators) (p4 : Proposition4) : HighDensity :=
  comparison_from_classifications (layers_from_generators h) p4

/-- Theorem 1 given the fixed-period classification at larger covolume. -/
theorem comparison_from_periods (p4 : Proposition4) : HighDensity :=
  comparison_from_classifications varying_classification p4

/-- Theorem 1, part 1, with the perturbation radius and temperature threshold
allowed to depend on the prescribed upper bound for layer covolumes. -/
theorem high_density_layers (U : ℝ) (hU : 0 < U) (hU' : U < 2) :
    Stable (layerClass U) :=
  layer_application gap_reduction varying_classification layerClosure U hU hU'

theorem comparison_from_last (h : LastDirection) : HighDensity :=
  comparison_from_periods (periods_from_last h)

/-- Theorem 1, part 2. A positive absolute margin beyond the exact gap endpoint. -/
theorem high_density_periods : ∃ σ : ℝ, 0 < σ ∧ Stable (periods σ) :=
  period_application gap_reduction varying_classification period_classification periodClosure

/-- Theorem 1. Both classes have uniform Gaussian comparison at sufficiently
high density and rigidity in the periodic equality case. -/
theorem high_density : HighDensity := ⟨high_density_layers,high_density_periods⟩

end FourierGaps
