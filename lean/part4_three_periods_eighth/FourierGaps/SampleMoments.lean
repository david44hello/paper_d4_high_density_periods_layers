-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SampleCovariance
public import FourierGaps.RootStrain
public import FourierGaps.SampleSymmetry

/-!
# A single sampled family satisfies the moment conditions
Version 1.00. The label and site weights are uniform and the constants are independent of the period.
-/

@[expose] public section
noncomputable section
namespace FourierGaps

theorem sample_moments : MomentConstruction sampledCharts := by
  obtain ⟨K,hK⟩ := sample_covariance
  refine ⟨10 ^ 90, 1 / 1000000000, 5, K, by norm_num, by norm_num, ?_⟩
  intro θ hθ hs X P hd
  obtain ⟨A,ha,h⟩ := sampledCharts_eq P hd hθ hs
  rw [h]
  exact ⟨A.field_zero P, A.field_growth P hd (by norm_num), A.trace_symmetry P,
    A.root_strain P hd, hK ha hd⟩

end FourierGaps
