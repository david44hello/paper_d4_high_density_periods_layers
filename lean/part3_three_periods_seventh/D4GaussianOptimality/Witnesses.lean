-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Defs
public import Mathlib.Tactic

/-!
# Non-Vacuity Witnesses and Agreement Theorems for `Defs.lean`

Verifies that all core definitions in `D4GaussianOptimality.Defs` are non-vacuous and agree
with the ordinary mathematical notions:
- `d4Shell 1` has cardinality 24 and equals `D4Roots`.
- `d4Shell 2` has cardinality 24.
- `D4` itself is periodic with `d4BasisVec` and `{0}`.
- `DLMK_Kissing24` has a non-trivial witness `(1 / √2) R`.
- `CDM_CubicRigidity` has a non-trivial witness `u = id`, `G = 1`, `Q = 1`.
-/

@[expose] public section
noncomputable section

namespace D4GaussianOptimality

open Real MeasureTheory Filter
open scoped InnerProductSpace Matrix

/-- Zero lies in `D₄`. -/
theorem zero_mem_D4 : (0 : E4) ∈ D4 :=
  ⟨0, fun _ => by simp, ⟨0, by simp⟩⟩

/-- `intVec` is injective. -/
theorem intVec_injective : Function.Injective intVec := by
  intro a b h
  ext i
  have hi := congrFun (congrArg WithLp.ofLp h) i
  simp only [intVec, WithLp.ofLp_toLp] at hi
  exact_mod_cast hi

/-- `(1, 1, 0, 0)` lies in `D₄` and in `D4Roots`. -/
theorem e01_mem_D4Roots : d4BasisVec 0 ∈ D4Roots := by
  refine ⟨⟨![1, 1, 0, 0], fun i => by fin_cases i <;> simp [d4BasisVec], ⟨1, by decide⟩⟩, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp [d4BasisVec, Fin.sum_univ_four]
  norm_num

/-- `d4Shell 1` has exactly 24 elements (the `D₄` roots). -/
theorem card_d4Shell_one : (d4Shell 1).card = 24 := by
  rw [d4Shell, Finset.card_image_of_injective _ intVec_injective]
  decide

/-- `d4Shell 2` has exactly 24 elements (8 of form `±2 e_i` and 16 of form `(±1,±1,±1,±1)`). -/
theorem card_d4Shell_two : (d4Shell 2).card = 24 := by
  rw [d4Shell, Finset.card_image_of_injective _ intVec_injective]
  decide

/-- `d4Shell 1` coincides with `D4Roots`. -/
theorem coe_d4Shell_one_eq_D4Roots : (d4Shell 1 : Set E4) = D4Roots := by
  ext v
  simp only [Finset.mem_coe, d4Shell, Finset.mem_image, Finset.mem_filter, d4IntBox,
    Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨z, ⟨⟨_, hev⟩, hsq⟩, rfl⟩
    refine ⟨⟨z, fun _ => rfl, Int.even_iff.mpr hev⟩, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    have hcast : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = (2 : ℝ) := by exact_mod_cast hsq
    simpa [intVec, Real.norm_eq_abs, sq_abs] using hcast
  · rintro ⟨⟨z, hz, hev⟩, hnorm⟩
    have hv : v = intVec z := by
      ext i; exact hz i
    refine ⟨z, ⟨⟨fun i => ?_, Int.even_iff.mp hev⟩, ?_⟩, hv.symm⟩
    · have hsq_r : ∑ j : Fin 4, (z j : ℝ) ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq] at hnorm
        simpa [hz, Real.norm_eq_abs, sq_abs] using hnorm
      have hi_le : (z i : ℝ) ^ 2 ≤ 2 := by
        have h1 : (z i : ℝ) ^ 2 ≤ ∑ j : Fin 4, (z j : ℝ) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (z j : ℝ)) (Finset.mem_univ i)
        linarith
      have hzi_sq : z i ^ 2 ≤ 2 := by exact_mod_cast hi_le
      push_cast
      constructor
      · by_contra h
        have h1 : z i ≤ -2 := by omega
        nlinarith
      · by_contra h
        have h1 : 2 ≤ z i := by omega
        nlinarith
    · rw [EuclideanSpace.norm_sq_eq] at hnorm
      have hsq_r : ((∑ j : Fin 4, z j ^ 2 : ℤ) : ℝ) = ((2 * 1 : ℕ) : ℤ) := by
        push_cast
        simpa [hz, Real.norm_eq_abs, sq_abs] using hnorm
      exact_mod_cast hsq_r

/-- `d4BasisVec` is linearly independent over `ℝ`. -/
theorem linearIndependent_d4BasisVec : LinearIndependent ℝ d4BasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c 0 + c 1 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hc) 0
    simpa [d4BasisVec, Fin.sum_univ_four] using this
  have h1 : c 0 + -c 1 + c 2 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hc) 1
    simpa [d4BasisVec, Fin.sum_univ_four] using this
  have h2 : c 2 + c 3 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hc) 2
    simpa [d4BasisVec, Fin.sum_univ_four] using this
  have h3 : c 3 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hc) 3
    simpa [d4BasisVec, Fin.sum_univ_four] using this
  intro i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith
  · change c 3 = 0; linarith

/-- Non-vacuity witness for `IsPeriodicWith`: `D₄` itself is periodic with basis `d4BasisVec` and
singleton motif `{0}`. -/
theorem isPeriodicWith_D4 : IsPeriodicWith D4 d4BasisVec {0} := by
  refine ⟨linearIndependent_d4BasisVec, Finset.singleton_nonempty 0, ?_, ?_⟩
  · intro x hx y hy n hn
    rw [Finset.mem_singleton] at hx hy
    subst hx hy
    refine ⟨rfl, ?_⟩
    rw [zero_add] at hn
    have h0 : (n 0 : ℝ) + n 1 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hn) 0
      simpa [latticeShift, d4BasisVec, Fin.sum_univ_four] using this
    have h1 : (n 0 : ℝ) + -(n 1 : ℝ) + n 2 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hn) 1
      simpa [latticeShift, d4BasisVec, Fin.sum_univ_four] using this
    have h2 : (n 2 : ℝ) + n 3 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hn) 2
      simpa [latticeShift, d4BasisVec, Fin.sum_univ_four] using this
    have h3 : (n 3 : ℝ) = 0 := by
      have := congrFun (congrArg WithLp.ofLp hn) 3
      simpa [latticeShift, d4BasisVec, Fin.sum_univ_four] using this
    ext i
    fin_cases i
    · have : (n 0 : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have : (n 1 : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have : (n 2 : ℝ) = 0 := by linarith
      exact_mod_cast this
    · exact_mod_cast h3
  · ext x
    constructor
    · rintro ⟨z, hz, ⟨k, hk⟩⟩
      refine ⟨0, Finset.mem_singleton_self 0,
        ![k - z 2, z 0 - (k - z 2), z 2 - z 3, z 3], ?_⟩
      rw [Fin.sum_univ_four] at hk
      have hk' : (z 0 : ℝ) + z 1 + z 2 + z 3 = k + k := by exact_mod_cast hk
      ext i
      fin_cases i <;> simp [latticeShift, d4BasisVec, Fin.sum_univ_four, hz]
      linarith
    · rintro ⟨f, hf, n, rfl⟩
      rw [Finset.mem_singleton] at hf
      subst hf
      refine ⟨![n 0 + n 1, n 0 - n 1 + n 2, n 2 + n 3, n 3], ?_, ⟨n 0 + n 2 + n 3, ?_⟩⟩
      · intro i
        fin_cases i <;> simp [latticeShift, d4BasisVec, Fin.sum_univ_four]
        ring
      · simp [Fin.sum_univ_four]
        ring

/-- Non-vacuity witness for `DLMK_Kissing24`: the normalized `D₄` root shell `(1 / √2) R` is a
24-point kissing configuration on the unit sphere in `ℝ⁴`. -/
theorem witness_DLMK_Kissing24 :
    let S : Finset E4 := (d4Shell 1).image (fun r => (1 / Real.sqrt 2 : ℝ) • r)
    S.card = 24 ∧ (∀ u ∈ S, ‖u‖ = 1) ∧ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ ‖u - v‖) := by
  intro S
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hscale_inj : Function.Injective (fun r : E4 => (1 / Real.sqrt 2 : ℝ) • r) :=
    smul_right_injective E4 (one_div_ne_zero hsqrt.ne')
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hscale_inj, card_d4Shell_one]
  · intro u hu
    rw [Finset.mem_image] at hu
    rcases hu with ⟨r, hr, rfl⟩
    have hr' : r ∈ D4Roots := coe_d4Shell_one_eq_D4Roots ▸ Finset.mem_coe.mpr hr
    have hnr : ‖r‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg r), hr'.2]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hnr, one_div, inv_mul_cancel₀ hsqrt.ne']
  · intro u hu v hv huv
    rw [Finset.mem_image] at hu hv
    rcases hu with ⟨r₁, hr₁, rfl⟩
    rcases hv with ⟨r₂, hr₂, rfl⟩
    have hne : r₁ ≠ r₂ := fun h => huv (by rw [h])
    have hr₁' : r₁ ∈ D4Roots := coe_d4Shell_one_eq_D4Roots ▸ Finset.mem_coe.mpr hr₁
    have hr₂' : r₂ ∈ D4Roots := coe_d4Shell_one_eq_D4Roots ▸ Finset.mem_coe.mpr hr₂
    rcases hr₁'.1 with ⟨z₁, hz₁, he₁⟩
    rcases hr₂'.1 with ⟨z₂, hz₂, he₂⟩
    have hdiff_mem : r₁ - r₂ ∈ D4 := by
      refine ⟨z₁ - z₂, fun i => by simp [hz₁, hz₂], ?_⟩
      simpa [Finset.sum_sub_distrib] using he₁.sub he₂
    have hdiff_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsq_ge : (2 : ℝ) ≤ ‖r₁ - r₂‖ ^ 2 := by
      rcases hdiff_mem with ⟨z, hz, ⟨k, hk⟩⟩
      have hnz : ∑ i : Fin 4, z i ^ 2 ≠ 0 := by
        intro h0
        apply hdiff_ne
        ext i
        have hi : z i ^ 2 = 0 := by
          have hle := Finset.single_le_sum (f := fun j => z j ^ 2) (fun j _ => sq_nonneg (z j))
            (Finset.mem_univ i)
          nlinarith [sq_nonneg (z i)]
        have : z i = 0 := sq_eq_zero_iff.mp hi
        simp [hz, this]
      have hpos : 0 < ∑ i : Fin 4, z i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) hnz.symm
      have hev_sq : Even (∑ i : Fin 4, z i ^ 2) := by
        have hpar : ∀ a : ℤ, Even (a ^ 2 - a) := fun a => by
          rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨2 * m ^ 2 - m, by ring⟩
          · exact ⟨2 * m ^ 2 + m, by ring⟩
        have hdiff_ev : Even (∑ i : Fin 4, (z i ^ 2 - z i)) :=
          Finset.even_sum _ fun i _ => hpar (z i)
        rw [Finset.sum_sub_distrib] at hdiff_ev
        have : (∑ i : Fin 4, z i ^ 2) = (∑ i : Fin 4, z i ^ 2 - ∑ i : Fin 4, z i) + ∑ i : Fin 4, z i := by ring
        rw [this]
        exact hdiff_ev.add ⟨k, hk⟩
      rcases hev_sq with ⟨m, hm⟩
      have hm1 : 1 ≤ m := by omega
      have hge2 : (2 : ℤ) ≤ ∑ i : Fin 4, z i ^ 2 := by omega
      rw [EuclideanSpace.norm_sq_eq]
      have hcast : (2 : ℝ) ≤ ∑ i : Fin 4, (z i : ℝ) ^ 2 := by exact_mod_cast hge2
      simpa [hz, Real.norm_eq_abs, sq_abs] using hcast
    have hnorm_ge : Real.sqrt 2 ≤ ‖r₁ - r₂‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (r₁ - r₂))]
      exact Real.sqrt_le_sqrt hsq_ge
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), one_div]
    calc (1 : ℝ) = (Real.sqrt 2)⁻¹ * Real.sqrt 2 := (inv_mul_cancel₀ hsqrt.ne').symm
      _ ≤ (Real.sqrt 2)⁻¹ * ‖r₁ - r₂‖ :=
          mul_le_mul_of_nonneg_left hnorm_ge (inv_nonneg.mpr hsqrt.le)

/-- Non-vacuity witness for `CDM_CubicRigidity`: the identity map `u = id` with constant gradient `I₄`
and rotation `Q = I₄` satisfies all hypotheses with both integrals equal to `0`. -/
theorem witness_CDM_id :
    (∃ K : NNReal, LipschitzWith K (id : E4 → E4)) ∧
    (∀ i j : Fin 4, Measurable (fun _ : E4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)) ∧
    (∀ᵐ x ∂(volume.restrict d4FundDomain),
      HasFDerivAt (id : E4 → E4) (Matrix.toEuclideanLin (1 : Matrix (Fin 4) (Fin 4) ℝ)).toContinuousLinearMap x) ∧
    (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  refine ⟨⟨1, LipschitzWith.id⟩, fun _ _ => measurable_const, Filter.Eventually.of_forall fun x => ?_,
    Submonoid.one_mem _⟩
  convert hasFDerivAt_id x using 1
  ext v i
  simp [Matrix.toEuclideanLin]

end D4GaussianOptimality
