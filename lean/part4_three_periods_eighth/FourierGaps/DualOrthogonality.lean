-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LatticePoisson

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory Filter
open scoped InnerProductSpace Classical ENNReal

/-! ## Normalized Lebesgue measure on the period cell -/

private def coordinateCube : Set (Fin 4 → ℝ) :=
  Set.univ.pi (fun _ : Fin 4 => Set.Ico (0 : ℝ) 1)

private theorem measurableSet_coordinateCube :
    MeasurableSet coordinateCube := by
  unfold coordinateCube
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

private def cellMap {X : Config} (P : Presentation X) (u : Fin 4 → ℝ) : E4 :=
  latticeLinearEquiv P.basis P.independent (WithLp.toLp 2 u)

private theorem measurable_cellMap {X : Config} (P : Presentation X) :
    Measurable (cellMap P) :=
  (latticeLinearEquiv P.basis P.independent).continuous.measurable.comp
    (PiLp.volume_preserving_toLp (Fin 4)).measurable

set_option maxHeartbeats 600000 in
/-- The normalized period law is the image of Lebesgue measure on the
half-open unit cube under the period matrix. -/
private theorem law_eq_map_cube {X : Config} (P : Presentation X) :
    P.law = Measure.map (cellMap P) (volume.restrict coordinateCube) := by
  let A : E4 ≃L[ℝ] E4 := latticeLinearEquiv P.basis P.independent
  let D : Set E4 := latticeFundDomain P.basis
  have hD : D =
      (fun t : E4 => WithLp.ofLp (A.symm t)) ⁻¹' coordinateCube := by
    ext t
    change (∃ u : Fin 4 → ℝ, (∀ i : Fin 4, 0 ≤ u i ∧ u i < 1) ∧
      t = ∑ i : Fin 4, u i • P.basis i) ↔
        WithLp.ofLp (A.symm t) ∈ coordinateCube
    constructor
    · rintro ⟨u, hu, htu⟩
      have ht : t = A (WithLp.toLp 2 u) :=
        htu.trans
          (latticeLinearEquiv_apply P.basis P.independent (WithLp.toLp 2 u)).symm
      rw [ht, A.symm_apply_apply, WithLp.ofLp_toLp]
      exact fun i _ => hu i
    · intro ht
      refine ⟨WithLp.ofLp (A.symm t), fun i => ht i (Set.mem_univ i), ?_⟩
      exact (A.apply_symm_apply t).symm.trans
        (latticeLinearEquiv_apply P.basis P.independent (A.symm t))
  have hDm : MeasurableSet D := by
    rw [hD]
    exact ((PiLp.volume_preserving_ofLp (Fin 4)).measurable.comp
      A.symm.continuous.measurable) measurableSet_coordinateCube
  have hpre : cellMap P ⁻¹' D = coordinateCube := by
    ext u
    change A (WithLp.toLp 2 u) ∈ D ↔ u ∈ coordinateCube
    rw [hD]
    change WithLp.ofLp (A.symm (A (WithLp.toLp 2 u))) ∈ coordinateCube ↔
      u ∈ coordinateCube
    rw [A.symm_apply_apply, WithLp.ofLp_toLp]
  have hscale : Measure.map A volume =
      (volume D)⁻¹ • (volume : Measure E4) := by
    have hpos : 0 < ((volume D)⁻¹).toReal := by
      rw [ENNReal.toReal_inv]
      exact inv_pos.mpr
        (volume_real_latticeFundDomain_pos P.basis P.independent)
    have hfinite : (volume D)⁻¹ ≠ ⊤ := by
      intro h
      rw [h, ENNReal.toReal_top] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    refine (latticeLinearEquiv_map_volume P.basis P.independent).trans ?_
    change ENNReal.ofReal ((volume.real D)⁻¹) • (volume : Measure E4) = _
    rw [Measure.real_def, ← ENNReal.toReal_inv, ENNReal.ofReal_toReal hfinite]
  ext s hs
  change ((volume D)⁻¹ • volume.restrict D : Measure E4) s =
    Measure.map (cellMap P) (volume.restrict coordinateCube) s
  have hvol :
      volume ((cellMap P ⁻¹' s) ∩ (cellMap P ⁻¹' D)) =
        (Measure.map A volume) (s ∩ D) := by
    rw [← Set.preimage_inter,
      Measure.map_apply A.continuous.measurable (hs.inter hDm)]
    exact (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
      (A.continuous.measurable (hs.inter hDm)).nullMeasurableSet
  rw [Measure.map_apply (measurable_cellMap P) hs,
    Measure.restrict_apply (measurable_cellMap P hs), ← hpre, hvol, hscale]
  simp only [smul_apply, Measure.restrict_apply hs]

/-- The normalized period cell has total mass one. -/
theorem law_univ {X : Config} (P : Presentation X) :
    P.law Set.univ = 1 := by
  rw [law_eq_map_cube P,
    Measure.map_apply (measurable_cellMap P) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, coordinateCube, Real.volume_pi_Ico]
  simp

instance presentationLaw_isProbabilityMeasure {X : Config} (P : Presentation X) :
    IsProbabilityMeasure P.law where
  measure_univ := law_univ P

/-! ## Integer characters on the half-open unit cube -/

private def intervalPhase (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t * (k : ℝ) : ℝ) : ℂ))

/-- Changing the endpoint convention does not affect Lebesgue integration. -/
private theorem unitInterval_ae_eq :
    Set.Ico (0 : ℝ) 1 =ᵐ[volume] Set.Ioc (0 : ℝ) 1 := by
  have hne (a : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [hne 0, hne 1] with t ht0 ht1
  change (0 ≤ t ∧ t < 1) ↔ (0 < t ∧ t ≤ 1)
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne h.1 ht0.symm, h.2.le⟩
  · intro h
    exact ⟨h.1.le, lt_of_le_of_ne h.2 ht1⟩

set_option maxHeartbeats 600000 in
/-- The integral of an integer character over one period. -/
private theorem integral_intervalPhase (k : ℤ) :
    (∫ t : ℝ in Set.Ico (0 : ℝ) 1, intervalPhase k t) =
      if k = 0 then 1 else 0 := by
  unfold intervalPhase
  rw [Measure.restrict_congr_set unitInterval_ae_eq,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst k
    simp
  rw [ite_eq_right hk]
  let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hk)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (2 * Real.pi * Complex.I *
          ((t * (k : ℝ) : ℝ) : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 := (h1.cexp).div_const c
    convert h2 using 1
    rw [mul_div_cancel_right₀ _ hc]
    congr 1
    dsimp [c]
    push_cast
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I *
        ((t * (k : ℝ) : ℝ) : ℂ))) volume 0 1 :=
    (Continuous.cexp (by fun_prop)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  have hexp : Complex.exp c = 1 := by
    have heq : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]
      ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, sub_self]

set_option maxHeartbeats 600000 in
/-- Four-dimensional integer character orthogonality, with the same
half-open endpoint convention as the lattice fundamental domain. -/
private theorem integral_coordinateCube_exp_int (m : Fin 4 → ℤ) :
    (∫ u : Fin 4 → ℝ in coordinateCube,
      Complex.exp (2 * Real.pi * Complex.I *
        ((∑ i : Fin 4, u i * (m i : ℝ) : ℝ) : ℂ))) =
      if m = 0 then 1 else 0 := by
  have hprod :
      (fun u : Fin 4 → ℝ =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin 4, u i * (m i : ℝ) : ℝ) : ℂ))) =
      fun u => ∏ i : Fin 4, intervalPhase (m i) (u i) := by
    funext u
    unfold intervalPhase
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  have hind :
      coordinateCube.indicator
        (fun u : Fin 4 → ℝ => ∏ i : Fin 4, intervalPhase (m i) (u i)) =
      fun u => ∏ i : Fin 4,
        (Set.Ico (0 : ℝ) 1).indicator (intervalPhase (m i)) (u i) := by
    funext u
    by_cases hu : u ∈ coordinateCube
    · rw [Set.indicator_of_mem hu]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (hu i (Set.mem_univ i))
        (intervalPhase (m i))).symm
    · rw [Set.indicator_of_notMem hu]
      simp only [coordinateCube, Set.mem_pi, Set.mem_univ,
        forall_true_left, not_forall] at hu
      obtain ⟨i, hi⟩ := hu
      symm
      have hi0 :
          (Set.Ico (0 : ℝ) 1).indicator (intervalPhase (m i)) (u i) =
            (0 : ℂ) :=
        Set.indicator_of_notMem hi (intervalPhase (m i))
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi0
  rw [hprod, ← integral_indicator measurableSet_coordinateCube, hind,
    MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have hfactor (i : Fin 4) :
      (∫ t : ℝ, (Set.Ico (0 : ℝ) 1).indicator (intervalPhase (m i)) t) =
        if m i = 0 then (1 : ℂ) else (0 : ℂ) := by
    rw [integral_indicator (μ := (volume : Measure ℝ)) measurableSet_Ico]
    exact integral_intervalPhase (m i)
  simp_rw [hfactor]
  by_cases hm : m = 0
  · subst m
    simp
  rw [ite_eq_right hm]
  have hne : ∃ i : Fin 4, m i ≠ 0 := by
    by_contra h
    apply hm
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hne
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ## Orthogonality of the dual period characters -/

private theorem dual_phase_product (t ξ η : E4) :
    Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ξ⟫_ℝ : ℂ)) *
      star (Complex.exp (-2 * Real.pi * Complex.I * (⟪t, η⟫_ℝ : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * (⟪t, η - ξ⟫_ℝ : ℂ)) := by
  have hstar (z : ℂ) : star z = starRingEnd ℂ z := rfl
  rw [hstar, ← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_sub]
  ring

set_option maxHeartbeats 600000 in
/-- The dual period characters are orthonormal for the normalized
Lebesgue law of the presentation. -/
theorem dual_orthogonality {X : Config} (P : Presentation X) (ξ η : P.modes) :
    (∫ t : E4,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪t, ξ.val⟫_ℝ : ℂ)) *
        star (Complex.exp (-2 * Real.pi * Complex.I *
          (⟪t, η.val⟫_ℝ : ℂ))) ∂P.law) =
      if ξ = η then 1 else 0 := by
  let m : Fin 4 → ℤ :=
    fun i => (η.property.2 i).choose - (ξ.property.2 i).choose
  have hm : latticeTransposeEquiv P.basis P.independent (η.val - ξ.val) =
      intVec m := by
    ext i
    change (latticeTransposeEquiv P.basis P.independent (η.val - ξ.val)) i =
      (m i : ℝ)
    rw [latticeTransposeEquiv_apply, inner_sub_left,
      (η.property.2 i).choose_spec, (ξ.property.2 i).choose_spec]
    dsimp only [m]
    rw [Int.cast_sub]
  have hz : intVec 0 = 0 := by
    ext i
    simp [intVec]
  have hm0 : m = 0 ↔ ξ = η := by
    constructor
    · intro he
      have hv :
          latticeTransposeEquiv P.basis P.independent (η.val - ξ.val) =
            latticeTransposeEquiv P.basis P.independent 0 := by
        rw [hm, he, hz, map_zero]
      have hsub : η.val - ξ.val = 0 :=
        (latticeTransposeEquiv P.basis P.independent).injective hv
      exact Subtype.ext (sub_eq_zero.mp hsub).symm
    · intro he
      apply intVec_injective
      rw [← hm, he, sub_self, map_zero, hz]
  have hinner (u : Fin 4 → ℝ) :
      ⟪cellMap P u, η.val - ξ.val⟫_ℝ =
        ∑ i : Fin 4, u i * (m i : ℝ) := by
    unfold cellMap
    rw [latticeLinearEquiv_inner, hm,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [intVec, dotProduct, mul_comm]
  have hcont : Continuous (fun t : E4 =>
      Complex.exp (2 * Real.pi * Complex.I *
        (⟪t, η.val - ξ.val⟫_ℝ : ℂ))) :=
    Continuous.cexp (by fun_prop)
  simp_rw [dual_phase_product]
  rw [law_eq_map_cube P,
    integral_map (μ := volume.restrict coordinateCube)
      (measurable_cellMap P).aemeasurable hcont.aestronglyMeasurable]
  simp_rw [hinner]
  rw [integral_coordinateCube_exp_int m]
  by_cases he : ξ = η
  · rw [ite_eq_left (hm0.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt hm0.mp he), ite_eq_right he]

end FourierGaps
