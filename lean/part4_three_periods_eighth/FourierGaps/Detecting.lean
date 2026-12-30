-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PeriodicCounting
public import FourierGaps.PositiveProbe
public import FourierGaps.ProbeLimit
public import FourierGaps.Statistics

/-!
# Combining the periodic identities and extracting a gap limit
Version 1.00. Control local populations using one positive probe and all compact tests by cutoffs.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter MeasureTheory Real
open scoped Topology Classical

theorem cellNormalization : CellNormalization :=
  fun P hd => ⟨P.size_pos hd, P.density_eq hd⟩

theorem periodicExpansions : PeriodicExpansions := expansions_of_density (@cellNormalization)

theorem periodicFourier : PeriodicFourier := control_of_expansions periodicExpansions

theorem population_le_card (Y : Config) :
    Y.population ≤ ((Y.translate (-(0 : E4))).window 3).card := by
  let A : Finset Y.Site := (Y.translate (-(0 : E4))).window 3
  have h : {i | Y.pos i ∈ originCube} ⊆ (A : Set Y.Site) := by
    intro i hi
    apply (Config.mem_window (X := Y.translate (-(0 : E4))) (i := i) (r := 3)).mpr
    change ‖Y.pos i + -0‖ < 3
    simp only [neg_zero, add_zero]
    exact (originCube_norm hi).trans_lt (by norm_num)
  exact (Set.ncard_le_ncard h A.finite_toSet).trans_eq (Set.ncard_coe_finset A)

theorem first_error_le (φ : ℕ → Probe) (Y : Config) (m : ℕ) :
    (φ 0).error Y ≤ observed φ m Y :=
  Finset.single_le_sum (f := fun i => (φ i).error Y)
    (fun _ _ => error_nonneg _ _) (Finset.mem_range.mpr (Nat.succ_pos _))

theorem detecting_of_control {ψ : Probe} {K : ℝ} (hk : 0 < K) (hc : PopulationControl ψ K) :
    ∃ (φ : ℕ → Probe) (B : ℝ), 0 < B ∧ Detecting φ B := by
  obtain ⟨φ, rfl, ht⟩ := tests_inside ψ
  refine ⟨φ, 1 + 256*K, by positivity, ?_, ?_⟩
  · intro Y hp hd m
    have hN : (Y.population : ℝ) ^ 2 ≤
        (((Y.translate (-(0 : E4))).window 3).card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast population_le_card Y) _
    have h := hc Y hp hd 0
    rw [norm_zero, add_zero] at h
    have he := mul_le_mul_of_nonneg_left (first_error_le φ Y m) hk.le
    linarith [observed_nonneg φ m Y]
  · intro Y hp hd he
    obtain ⟨C, hC, hcount⟩ := window_growth hk
    have hpop (n : ℕ) (j : ℕ) :
        (((Y n).window j).card : ℝ) ≤ C * (1 + (j : ℝ)) ^ 12 := by
      apply hcount
      intro p
      have hb := (first_error_le φ (Y n) n).trans ((he n).le.trans (step_le_one n))
      exact (hc _ (hp n) (hd n) p).trans <|
        mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_of_le_one_right (by positivity) hb) _) hk.le
    have hN (j : ℕ) : ∃ N : ℕ, ∀ k, ((Y k).window (j : ℝ)).card ≤ N := by
      obtain ⟨M, hM⟩ := exists_nat_gt (C * (1 + (j : ℝ)) ^ 12)
      exact ⟨M, fun k => by exact_mod_cast ((hpop k j).trans hM.le)⟩
    obtain ⟨s, Z, hs, hz⟩ := vague_compact_counting hN
    have hlim (i : ℕ) := (probe_error_vanish he i).comp hs.tendsto_atTop
    refine ⟨s, Z, hs, hz, ?_, ?_⟩
    · exact bounded_limit_of_probe hz hk hc (fun n => hp (s n)) (fun n => hd (s n)) (hlim 0)
    · exact gap_of_probe cellNormalization hz ht (fun n => hp (s n)) (fun n => hd (s n))
        hlim hC (fun n => hpop (s n))

end FourierGaps
