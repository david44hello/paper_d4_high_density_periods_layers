-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Reference

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality Filter
open scoped Topology Classical

set_option autoImplicit false

private def rowWindow (r : ℝ) : Finset D4 :=
  checkerboard.window r

private theorem mem_rowWindow (r : ℝ) (i : D4) :
    i ∈ rowWindow r ↔ ‖i.val‖ < r :=
  Config.mem_window (X := checkerboard) (r := r) (i := i)

private def rowWeight (a : ℝ) (v : D4Nonzero) : ℝ :=
  Real.exp (-a * ‖v.val‖ ^ 2)

private theorem rowWeight_nonneg (a : ℝ) (v : D4Nonzero) :
    0 ≤ rowWeight a v :=
  Real.exp_nonneg _

private def rowShift (i : D4) (v : D4Nonzero) : D4 :=
  ⟨v.val + i.val, d4_add_mem v.property.1 i.property⟩

private theorem rowShift_injective (i : D4) :
    Function.Injective (rowShift i) := by
  intro v w h
  have he : v.val + i.val = w.val + i.val :=
    congrArg (fun j : D4 => j.val) h
  exact Subtype.ext (add_right_cancel he)

/-- The nonzero displacements from `i` whose endpoints belong to `s`. -/
private def rowSteps (s : Finset D4) (i : D4) : Finset D4Nonzero :=
  (s.finite_toSet.preimage (f := rowShift i)
    (rowShift_injective i).injOn).toFinset

private theorem mem_rowSteps (s : Finset D4) (i : D4) (v : D4Nonzero) :
    v ∈ rowSteps s i ↔ rowShift i v ∈ s :=
  Set.Finite.mem_toFinset _

/-- Reindex each row of the ordered pair sum by its nonzero displacements. -/
private theorem checkerboard_finiteEnergy_rows (a r : ℝ) :
    checkerboard.finiteEnergy a r =
      ((rowWindow r).card : ℝ)⁻¹ *
        ∑ i ∈ rowWindow r,
          ∑ v ∈ rowSteps (rowWindow r) i, rowWeight a v := by
  let _ : DecidableEq D4 := fun x y => Classical.propDecidable (x = y)
  let s : Finset D4 := rowWindow r
  change (s.card : ℝ)⁻¹ *
      (∑ i ∈ s, ∑ j ∈ s.erase i,
        Real.exp (-a * ‖j.val - i.val‖ ^ 2)) =
    (s.card : ℝ)⁻¹ *
      (∑ i ∈ s, ∑ v ∈ rowSteps s i, rowWeight a v)
  refine congrArg (fun x : ℝ => (s.card : ℝ)⁻¹ * x) ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  symm
  refine Finset.sum_bij (fun v _ => rowShift i v) ?_ ?_ ?_ ?_
  · intro v hv
    refine Finset.mem_erase.mpr ⟨?_, (mem_rowSteps s i v).mp hv⟩
    intro he
    have he' : v.val + i.val = i.val :=
      congrArg (fun j : D4 => j.val) he
    exact v.property.2 (add_right_cancel (he'.trans (zero_add i.val).symm))
  · intro v _ w _ he
    exact rowShift_injective i he
  · intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    have hzero : j.val - i.val ≠ 0 := by
      intro he
      exact hne (Subtype.ext (sub_eq_zero.mp he))
    let v : D4Nonzero :=
      ⟨j.val - i.val, ⟨d4_sub_mem j.property i.property, hzero⟩⟩
    have he : rowShift i v = j := by
      apply Subtype.ext
      change j.val - i.val + i.val = j.val
      exact sub_add_cancel _ _
    refine ⟨v, (mem_rowSteps s i v).mpr ?_, he⟩
    rw [he]
    exact hmem
  · intro v _
    change Real.exp (-a * ‖v.val‖ ^ 2) =
      Real.exp (-a * ‖v.val + i.val - i.val‖ ^ 2)
    rw [add_sub_cancel_right]

/-- Every row is bounded above by the full Gaussian series. -/
private theorem checkerboard_finiteEnergy_upper
    (a : ℝ) (ha : 0 < a) (r : ℝ) (hr : 0 < r) :
    checkerboard.finiteEnergy a r ≤ energyD4 a := by
  let s : Finset D4 := rowWindow r
  have hz : (⟨0, d4_zero_mem⟩ : D4) ∈ s := by
    apply (mem_rowWindow r ⟨0, d4_zero_mem⟩).mpr
    change ‖(0 : E4)‖ < r
    rwa [norm_zero]
  have hn : 0 < s.card :=
    Finset.card_pos.mpr ⟨⟨0, d4_zero_mem⟩, hz⟩
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hn
  have hsum : Summable (rowWeight a) :=
    summable_D4Nonzero_exp a ha
  rw [checkerboard_finiteEnergy_rows]
  calc
    (s.card : ℝ)⁻¹ * (∑ i ∈ s, ∑ v ∈ rowSteps s i, rowWeight a v)
        ≤ (s.card : ℝ)⁻¹ * (∑ _i ∈ s, energyD4 a) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc.le)
          refine Finset.sum_le_sum ?_
          intro i _
          exact hsum.sum_le_tsum (rowSteps s i)
            (fun v _ => rowWeight_nonneg a v)
    _ = energyD4 a := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hc.ne', one_mul]

/-- Every row in the smaller window contains all displacements in `t`. -/
private theorem checkerboard_finiteEnergy_lower
    (a r : ℝ) (t : Finset D4Nonzero) (R : ℝ) (hR : 0 ≤ R)
    (ht : ∀ v ∈ t, ‖v.val‖ ≤ R) :
    ((rowWindow (r - R)).card : ℝ) / (rowWindow r).card *
        (∑ v ∈ t, rowWeight a v) ≤
      checkerboard.finiteEnergy a r := by
  let s : Finset D4 := rowWindow r
  let u : Finset D4 := rowWindow (r - R)
  have hus : u ⊆ s := by
    intro i hi
    apply (mem_rowWindow r i).mpr
    exact lt_of_lt_of_le ((mem_rowWindow (r - R) i).mp hi)
      (sub_le_self r hR)
  have hsteps (i : D4) (hi : i ∈ u) : t ⊆ rowSteps s i := by
    intro v hv
    apply (mem_rowSteps s i v).mpr
    apply (mem_rowWindow r (rowShift i v)).mpr
    have hi' : ‖i.val‖ < r - R :=
      (mem_rowWindow (r - R) i).mp hi
    change ‖v.val + i.val‖ < r
    refine lt_of_le_of_lt (norm_add_le v.val i.val) ?_
    linarith only [hi', ht v hv]
  have hrows :
      (∑ _i ∈ u, ∑ v ∈ t, rowWeight a v) ≤
        ∑ i ∈ s, ∑ v ∈ rowSteps s i, rowWeight a v := by
    calc
      (∑ _i ∈ u, ∑ v ∈ t, rowWeight a v)
          ≤ ∑ i ∈ u, ∑ v ∈ rowSteps s i, rowWeight a v := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact Finset.sum_le_sum_of_subset_of_nonneg (hsteps i hi)
              (fun v _ _ => rowWeight_nonneg a v)
      _ ≤ ∑ i ∈ s, ∑ v ∈ rowSteps s i, rowWeight a v :=
        Finset.sum_le_sum_of_subset_of_nonneg hus
          (fun i _ _ => Finset.sum_nonneg
            (fun v _ => rowWeight_nonneg a v))
  rw [checkerboard_finiteEnergy_rows]
  calc
    (u.card : ℝ) / (s.card : ℝ) * (∑ v ∈ t, rowWeight a v)
        = (s.card : ℝ)⁻¹ *
            (∑ _i ∈ u, ∑ v ∈ t, rowWeight a v) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
            mul_comm (u.card : ℝ) (s.card : ℝ)⁻¹, mul_assoc]
    _ ≤ (s.card : ℝ)⁻¹ *
          (∑ i ∈ s, ∑ v ∈ rowSteps s i, rowWeight a v) :=
      mul_le_mul_of_nonneg_left hrows (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The shifted count ratios give convergence of the finite energies.
The lower bound uses arbitrary finite partial sums of the Gaussian series. -/
private theorem checkerboard_finiteEnergy_tendsto
    (a : ℝ) (ha : 0 < a)
    (h : ∀ R : ℝ, Tendsto (fun r : ℝ =>
      ((checkerboard.window (r - R)).card : ℝ) /
        (checkerboard.window r).card) atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => checkerboard.finiteEnergy a r)
      atTop (𝓝 (energyD4 a)) := by
  have hsum : Tendsto
      (fun t : Finset D4Nonzero => ∑ v ∈ t, rowWeight a v)
      atTop (𝓝 (energyD4 a)) :=
    (summable_D4Nonzero_exp a ha).hasSum
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨t, ht⟩ := ((tendsto_order.mp hsum).1 b hb).exists
    have hbt : b < ∑ v ∈ t, rowWeight a v := ht
    let R : ℝ := ∑ v ∈ t, ‖v.val‖
    have hR : 0 ≤ R := by
      unfold R
      exact Finset.sum_nonneg (fun v _ => norm_nonneg v.val)
    have htR (v : D4Nonzero) (hv : v ∈ t) : ‖v.val‖ ≤ R := by
      unfold R
      exact Finset.single_le_sum (f := fun w : D4Nonzero => ‖w.val‖)
        (fun w _ => norm_nonneg w.val) hv
    have hratio : Tendsto (fun r : ℝ =>
        ((rowWindow (r - R)).card : ℝ) / (rowWindow r).card)
        atTop (𝓝 1) :=
      h R
    have hmul : Tendsto (fun r : ℝ =>
        ((rowWindow (r - R)).card : ℝ) / (rowWindow r).card *
          (∑ v ∈ t, rowWeight a v))
        atTop (𝓝 (1 * (∑ v ∈ t, rowWeight a v))) :=
      hratio.mul tendsto_const_nhds
    rw [one_mul] at hmul
    filter_upwards [(tendsto_order.mp hmul).1 b hbt] with r hr
    exact lt_of_lt_of_le hr
      (checkerboard_finiteEnergy_lower a r t R hR htR)
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact lt_of_le_of_lt (checkerboard_finiteEnergy_upper a ha r hr) hb

/-- The checkerboard energy equals the reference Gaussian series whenever
all fixed inward shifts have asymptotically unchanged window counts. -/
theorem checkerboard_energy_of_ratio (a : ℝ) (ha : 0 < a)
    (h : ∀ R : ℝ, Tendsto (fun r : ℝ =>
      ((checkerboard.window (r - R)).card : ℝ) /
        (checkerboard.window r).card) atTop (𝓝 1)) :
    checkerboard.energy a = reference a := by
  have hreal := checkerboard_finiteEnergy_tendsto a ha h
  have hlim : Tendsto
      (fun r : ℝ => ENNReal.ofReal (checkerboard.finiteEnergy a r))
      atTop (𝓝 (ENNReal.ofReal (energyD4 a))) :=
    (ENNReal.continuous_ofReal.tendsto (energyD4 a)).comp hreal
  unfold Config.energy reference
  exact hlim.liminf_eq

end FourierGaps
