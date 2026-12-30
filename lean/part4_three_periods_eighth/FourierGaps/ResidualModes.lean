-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LatticePoisson

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory FourierTransform Filter
open scoped InnerProductSpace SchwartzMap Topology

/-! ## Finite sums of convergent complex series -/

private theorem residual_hasSum_finite {ι κ : Type} [Fintype ι]
    (f : ι → κ → ℂ) (a : ι → ℂ) (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun k => ∑ i, f i k) (∑ i, a i) := by
  classical
  have hs (s : Finset ι) :
      HasSum (fun k => ∑ i ∈ s, f i k) (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact hasSum_zero
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (h i).add ih
  exact hs Finset.univ

private theorem residual_hasSum_real {ι : Type} (f : ι → ℝ) (a : ℝ)
    (h : HasSum (fun i => (f i : ℂ)) (a : ℂ)) :
    HasSum f a := by
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, (f i : ℂ))
      atTop (nhds (a : ℂ)) := h
  have hr := (Complex.continuous_re.tendsto (a : ℂ)).comp ht
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, f i) atTop (nhds a)
  simpa only [Function.comp_def, ← Complex.ofReal_sum, Complex.ofReal_re] using hr

/-! ## Spatial rows and the labelled motif -/

private def residualPairSum {X : Config} (P : Presentation X) (T : ℝ)
    (i j : Fin P.size) : ℝ :=
  ∑' n : Fin 4 → ℤ,
    residualKernel T (P.motif j - P.motif i + latticeShift P.basis n)

/-- Absolute summability on every translate of the period lattice permits
grouping the occurrences in a row by their motif labels. -/
private theorem residual_row_eq {X : Config} (P : Presentation X)
    (T : ℝ) (hT : 0 < T) (i : Fin P.size) :
    (∑' k : X.Site, residualKernel T (X.pos k - P.motif i)) =
      ∑ j : Fin P.size, residualPairSum P T i j := by
  let f : Fin P.size × (Fin 4 → ℤ) → ℝ := fun p =>
    residualKernel T (P.motif p.1 - P.motif i + latticeShift P.basis p.2)
  have hinner (j : Fin P.size) :
      Summable (fun n : Fin 4 → ℤ => ‖f (j, n)‖) := by
    have h := summable_lattice_norm_schwartz P.basis P.independent
      (residualSchwartz T hT) (P.motif j - P.motif i)
    simpa only [f, residualSchwartz_apply, Complex.norm_real] using h
  have hf : Summable f := by
    refine Summable.of_norm ?_
    change Summable (fun p : Fin P.size × (Fin 4 → ℤ) => ‖f p‖)
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨hinner, (hasSum_fintype _).summable⟩
  calc
    (∑' k : X.Site, residualKernel T (X.pos k - P.motif i)) =
        ∑' p : Fin P.size × (Fin 4 → ℤ),
          residualKernel T (X.pos (P.label p) - P.motif i) :=
      (P.label.tsum_eq
        (fun k : X.Site => residualKernel T (X.pos k - P.motif i))).symm
    _ = ∑' p : Fin P.size × (Fin 4 → ℤ), f p := by
      refine tsum_congr ?_
      rintro ⟨j, n⟩
      change residualKernel T (X.pos (P.label (j, n)) - P.motif i) =
        residualKernel T (P.motif j - P.motif i + latticeShift P.basis n)
      rw [P.sites]
      apply congrArg (residualKernel T)
      abel
    _ = ∑' j : Fin P.size, ∑' n : Fin 4 → ℤ, f (j, n) :=
      hf.tsum_prod
    _ = ∑ j : Fin P.size, residualPairSum P T i j :=
      tsum_fintype (residualPairSum P T i)

/-! ## Poisson summation for a pair of motif labels -/

private def residualOffsetPhase (x ξ : E4) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))

private def residualMotifPhase (x ξ : E4) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ⟫_ℝ : ℂ))

private def residualPairTerm {X : Config} (P : Presentation X) (T : ℝ)
    (i j : Fin P.size) (ξ : LatticeDual P.basis) : ℂ :=
  (((2 * (P.size : ℝ))⁻¹ : ℝ) : ℂ) *
    (residualOffsetPhase (P.motif j - P.motif i) ξ.val *
      (residual T (‖ξ.val‖ ^ 2) : ℂ))

/-- The phased dual series converges to the spatial interaction of one
ordered pair of motif labels, summed over all period translates. -/
private theorem residual_pair_hasSum {X : Config} (P : Presentation X)
    (hv : volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ))
    (T : ℝ) (hT : 0 < T) (i j : Fin P.size) :
    HasSum (residualPairTerm P T i j) (residualPairSum P T i j : ℂ) := by
  let x : E4 := P.motif j - P.motif i
  have hp := poisson_lattice_schwartz P.basis P.independent
    (residualSchwartz T hT) x
  have hs := summable_dual_lattice_schwartz P.basis P.independent
    (residualSchwartz T hT) x
  have h := hs.hasSum.mul_left
    (((volume.real (latticeFundDomain P.basis))⁻¹ : ℝ) : ℂ)
  rw [Complex.real_smul] at hp
  rw [← hp] at h
  simp only [hv, residualSchwartz_apply, fourier_residualSchwartz,
    ← Complex.ofReal_tsum] at h
  exact h

/-! ## The finite phase calculation -/

private theorem residual_offset_phase_sub (x y ξ : E4) :
    residualOffsetPhase (y - x) ξ =
      residualMotifPhase x ξ * starRingEnd ℂ (residualMotifPhase y ξ) := by
  unfold residualOffsetPhase residualMotifPhase
  rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
  congr 1
  simp [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- The two labelled sums include repeated positions with their multiplicities. -/
private theorem residual_phase_sum {X : Config} (P : Presentation X) (ξ : E4) :
    (∑ i : Fin P.size, ∑ j : Fin P.size,
      residualOffsetPhase (P.motif j - P.motif i) ξ) =
      ((‖∑ i : Fin P.size, residualMotifPhase (P.motif i) ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hmul :
      (∑ i : Fin P.size, residualMotifPhase (P.motif i) ξ) *
          starRingEnd ℂ (∑ j : Fin P.size, residualMotifPhase (P.motif j) ξ) =
        ∑ i : Fin P.size, ∑ j : Fin P.size,
          residualOffsetPhase (P.motif j - P.motif i) ξ := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (residual_offset_phase_sub (P.motif i) (P.motif j) ξ).symm
  rw [← hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem residual_amplitude_norm {X : Config} (P : Presentation X)
    (ξ : E4) :
    ‖P.amplitude ξ‖ =
      (P.size : ℝ)⁻¹ *
        ‖∑ i : Fin P.size, residualMotifPhase (P.motif i) ξ‖ := by
  have hc : (P.size : ℂ) = ((P.size : ℝ) : ℂ) := by simp
  have hn : ‖(P.size : ℂ)‖ = (P.size : ℝ) := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  change ‖(P.size : ℂ)⁻¹ *
    (∑ i : Fin P.size, residualMotifPhase (P.motif i) ξ)‖ = _
  rw [norm_mul, norm_inv, hn]

set_option maxHeartbeats 600000 in
/-- The inverse covolume and the row average supply the two factors of
the inverse motif size in the squared amplitude. -/
private theorem residual_averaged_term {X : Config} (P : Presentation X)
    (hm : 0 < P.size) (T : ℝ) (ξ : LatticeDual P.basis) :
    (((P.size : ℝ)⁻¹ : ℝ) : ℂ) *
        (∑ i : Fin P.size, ∑ j : Fin P.size, residualPairTerm P T i j ξ) =
      (((1 / 2 : ℝ) * residual T (‖ξ.val‖ ^ 2) *
        ‖P.amplitude ξ.val‖ ^ 2 : ℝ) : ℂ) := by
  have hpull :
      (∑ i : Fin P.size, ∑ j : Fin P.size, residualPairTerm P T i j ξ) =
        (((2 * (P.size : ℝ))⁻¹ : ℝ) : ℂ) *
          ((∑ i : Fin P.size, ∑ j : Fin P.size,
            residualOffsetPhase (P.motif j - P.motif i) ξ.val) *
            (residual T (‖ξ.val‖ ^ 2) : ℂ)) := by
    simp only [residualPairTerm, Finset.sum_mul, Finset.mul_sum]
  rw [hpull, residual_phase_sum P ξ.val, residual_amplitude_norm P ξ.val]
  simp only [← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hm' : (P.size : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm']

/-! ## The full dual series -/

set_option maxHeartbeats 800000 in
/-- The residual row average is the sum over the entire dual lattice,
including the zero frequency. -/
private theorem residual_dual_hasSum {X : Config} (P : Presentation X)
    (hm : 0 < P.size)
    (hv : volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ))
    (T : ℝ) (hT : 0 < T) :
    HasSum (fun ξ : LatticeDual P.basis =>
      (1 / 2 : ℝ) * residual T (‖ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2)
      (P.rows (residualKernel T)) := by
  have hi (i : Fin P.size) :
      HasSum (fun ξ : LatticeDual P.basis =>
        ∑ j : Fin P.size, residualPairTerm P T i j ξ)
        ((∑' k : X.Site,
          residualKernel T (X.pos k - P.motif i) : ℝ) : ℂ) := by
    rw [residual_row_eq P T hT i, Complex.ofReal_sum]
    exact residual_hasSum_finite (residualPairTerm P T i)
      (fun j : Fin P.size => (residualPairSum P T i j : ℂ))
      (residual_pair_hasSum P hv T hT i)
  have hc :
      HasSum (fun ξ : LatticeDual P.basis =>
        (((P.size : ℝ)⁻¹ : ℝ) : ℂ) *
          (∑ i : Fin P.size, ∑ j : Fin P.size, residualPairTerm P T i j ξ))
        (P.rows (residualKernel T) : ℂ) := by
    unfold Presentation.rows
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    have hsum := residual_hasSum_finite
      (fun (i : Fin P.size) (ξ : LatticeDual P.basis) =>
        ∑ j : Fin P.size, residualPairTerm P T i j ξ)
      (fun i : Fin P.size =>
        ((∑' k : X.Site, residualKernel T (X.pos k - P.motif i) : ℝ) : ℂ))
      hi
    exact hsum.mul_left (((P.size : ℝ)⁻¹ : ℝ) : ℂ)
  simp only [residual_averaged_term P hm T] at hc
  exact residual_hasSum_real
    (fun ξ : LatticeDual P.basis =>
      (1 / 2 : ℝ) * residual T (‖ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2)
    (P.rows (residualKernel T)) hc

/-! ## Removal of one frequency -/

private theorem residual_hasSum_omit {ι κ : Type} (f : ι → ℝ)
    (a : ℝ) (z : ι) (e : κ ≃ {i : ι // i ≠ z}) (h : HasSum f a) :
    HasSum (fun k : κ => f (e k).val) (a - f z) := by
  classical
  have hinj : Function.Injective (fun k : κ => (e k).val) := by
    intro k l hkl
    exact e.injective (Subtype.ext hkl)
  have hs : Summable (fun k : κ => f (e k).val) :=
    h.summable.comp_injective hinj
  have he :
      (∑' k : κ, f (e k).val) = ∑' i : {i : ι // i ≠ z}, f i.val :=
    e.tsum_eq (fun i => f i.val)
  have ha : a = f z + ∑' k : κ, f (e k).val := by
    rw [← h.tsum_eq, h.summable.tsum_eq_add_tsum_ite z, he]
    apply congrArg (fun t : ℝ => f z + t)
    refine Eq.trans ?_ (tsum_subtype {i : ι | i ≠ z} f).symm
    refine tsum_congr fun i => ?_
    by_cases hi : i = z
    · simp [Set.indicator, hi]
    · simp [Set.indicator, hi]
  rw [ha, add_sub_cancel_left]
  exact hs.hasSum

private theorem residual_amplitude_zero {X : Config} (P : Presentation X)
    (hm : 0 < P.size) : P.amplitude 0 = 1 := by
  have hm' : (P.size : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold Presentation.amplitude
  calc
    _ = (P.size : ℂ)⁻¹ * (P.size : ℂ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := inv_mul_cancel₀ hm'

set_option maxHeartbeats 600000 in
/-- The first exact series in `PeriodicExpansions`. -/
theorem residual_modes {X : Config} (P : Presentation X) (hm : 0 < P.size)
    (hv : volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ))
    (T : ℝ) (hT : T₀ ≤ T) :
    HasSum (fun ξ : P.modes =>
      (1 / 2 : ℝ) * residual T (‖ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2)
      (P.remainder T) := by
  have hTpos : 0 < T := lt_of_lt_of_le T0_pos hT
  let z : LatticeDual P.basis :=
    ⟨0, fun i => ⟨0, by simp⟩⟩
  let e : P.modes ≃ {ξ : LatticeDual P.basis // ξ ≠ z} :=
    { toFun := fun ξ =>
        ⟨⟨ξ.val, ξ.property.2⟩, fun he =>
          ξ.property.1 (congrArg (fun η : LatticeDual P.basis => η.val) he)⟩
      invFun := fun η =>
        ⟨η.val.val, ⟨fun he => η.property (Subtype.ext he), η.val.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : LatticeDual P.basis → ℝ := fun ξ =>
    (1 / 2 : ℝ) * residual T (‖ξ.val‖ ^ 2) * ‖P.amplitude ξ.val‖ ^ 2
  have hf : HasSum f (P.rows (residualKernel T)) :=
    residual_dual_hasSum P hm hv T hTpos
  have hz : f z = (1 / 2 : ℝ) * (Real.exp T / T - hAux T 0) := by
    simp [f, z, residual_amplitude_zero P hm, residual]
  have h := residual_hasSum_omit f (P.rows (residualKernel T)) z e hf
  rw [hz] at h
  exact h

end FourierGaps
