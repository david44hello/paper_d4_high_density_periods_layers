-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

/-!
# The checkerboard and multiplicity checks
Version 1.00. The gap follows by Poisson summation and even squared norms.
-/

@[expose] public section
noncomputable section

namespace FourierGaps
open D4GaussianOptimality Real Filter MeasureTheory FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

theorem Config.countable (X : Config) : Countable X.Site := by
  have h : (Set.univ : Set X.Site) ⊆ ⋃ n : ℕ, {i | ‖X.pos i‖ < (n : ℝ)} := by
    intro i _
    obtain ⟨n, hn⟩ := exists_nat_gt ‖X.pos i‖
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  exact Set.countable_univ_iff.mp
    ((Set.countable_iUnion (fun n : ℕ => (X.finite (n : ℝ)).countable)).mono h)

theorem checkerboard_rigid : checkerboard.Rigid :=
  ⟨IsometryEquiv.refl E4, Equiv.refl D4, fun _ => rfl⟩

theorem checkerboard_periodic : checkerboard.Periodic := by
  have h := isPeriodicWith_D4.2.2.2
  have hmem (n : Fin 4 → ℤ) : latticeShift d4BasisVec n ∈ D4 := by
    rw [h]
    exact ⟨0, by simp, n, by simp⟩
  let f : Fin 1 × (Fin 4 → ℤ) → D4 := fun v => ⟨_, hmem v.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, n⟩ ⟨j, m⟩ he
      have eq : latticeShift d4BasisVec n = latticeShift d4BasisVec m :=
        congrArg Subtype.val he
      have hz : (0 : E4) + latticeShift d4BasisVec (n - m) = 0 := by
        simp [latticeShift, sub_smul, Finset.sum_sub_distrib,
          sub_eq_zero.mpr (show (∑ i, (n i : ℝ) • d4BasisVec i) =
            (∑ i, (m i : ℝ) • d4BasisVec i) from eq)]
      exact Prod.ext (Subsingleton.elim i j)
        (sub_eq_zero.mp (isPeriodicWith_D4.2.2.1 0 (by simp) 0 (by simp) _ hz).2)
    · intro v
      have hv := (Set.ext_iff.mp h (v : E4)).mp v.property
      obtain ⟨p, hp, n, hn⟩ := hv
      simp only [Finset.mem_singleton] at hp
      rw [hp, zero_add] at hn
      exact ⟨(0, n), Subtype.ext hn.symm⟩
  exact ⟨d4BasisVec, 1, fun _ => 0, Equiv.ofBijective f hf,
    linearIndependent_d4BasisVec, fun _ n => (zero_add (latticeShift d4BasisVec n)).symm⟩

theorem checkerboard_bounded : checkerboard.TranslationBounded := by
  refine ⟨(checkerboard.window 2).card, fun t => ?_⟩
  let A : Finset D4 := (checkerboard.translate t).window 1
  change A.card ≤ _
  by_cases h : A.Nonempty
  · obtain ⟨i, hi⟩ := h
    let f : D4 → D4 := fun j => ⟨(j : E4) - (i : D4).val, d4_sub_mem j.2 (i : D4).2⟩
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro j hj
      have hi' : ‖(i : D4).val + t‖ < 1 := (Config.mem_window (X := checkerboard.translate t) (i := i) (r := 1)).mp hi
      have hj' : ‖(j : D4).val + t‖ < 1 := (Config.mem_window (X := checkerboard.translate t) (i := j) (r := 1)).mp hj
      apply (Config.mem_window (X := checkerboard) (i := f j) (r := 2)).mpr
      change ‖(j : D4).val - (i : D4).val‖ < 2
      rw [← add_sub_add_right_eq_sub (j : D4).val (i : D4).val t]
      exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
    · intro x _ y _ he
      exact Subtype.ext (sub_left_inj.mp (show (x : D4).val - (i : D4).val = (y : D4).val - (i : D4).val from congrArg Subtype.val he))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem dual_minimum (v : D4) (hv : (v : E4) ≠ 0) :
    1 ≤ ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even _ v.property
  have hp : (0 : ℝ) < m := by nlinarith [norm_pos_iff.mpr hv]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
  have he : ‖(1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)‖ ^ 2 = (m : ℝ) := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), one_div, inv_pow,
      Real.sq_sqrt (by norm_num), Q0Mat_norm_sq_q, hm]
    ring
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  nlinarith [norm_nonneg ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4))]

/-- The distributional unit gap of the reference lattice. -/
theorem checkerboard_gap : checkerboard.UnitGap := by
  intro f _ hs
  have h := poisson_D4_schwartz (𝓕 f)
  have hff (x : E4) : 𝓕 (𝓕 f) x = f (-x) := by
    have he : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
    have hfi := congrArg (fun g : 𝓢(E4, ℂ) => g (-x)) he
    change (𝓕 (𝓕 f)) (- -x) = _ at hfi
    rwa [neg_neg] at hfi
  have hr (v : D4) (hv : v ≠ ⟨0, d4_zero_mem⟩) :
      (𝓕 (𝓕 f)) ((1 / Real.sqrt 2 : ℝ) • Q0Mat.toEuclideanLin (v : E4)) = 0 := by
    rw [hff]
    by_contra hn
    have hm := hs (subset_tsupport _ (show _ ∈ Function.support f from hn))
    rw [Metric.mem_ball, dist_zero_right, norm_neg] at hm
    exact (not_lt.mpr (dual_minimum v (fun h => hv (Subtype.ext h)))) hm
  rw [tsum_eq_single (⟨0, d4_zero_mem⟩ : D4) hr] at h
  simp only [map_zero, smul_zero, hff, neg_zero] at h
  rw [← h]
  exact (Summable.of_norm (summable_D4_norm_schwartz (𝓕 f))).hasSum

/-- Two distinct coincident occurrences contribute two ordered pairs of energy one. -/
def doubled : Config where
  Site := Fin 2
  pos _ := 0
  finite _ := Set.toFinite _

theorem doubled_energy (a r : ℝ) (hr : 0 < r) : doubled.finiteEnergy a r = 1 := by
  have hw : doubled.window r = ({0, 1} : Finset (Fin 2)) := by
    apply Finset.ext
    intro i
    have hi : i ∈ doubled.window r := (Config.mem_window (X := doubled)).mpr
      (show ‖(0 : E4)‖ < r by simpa)
    refine iff_of_true hi ?_
    change (i : Fin 2) ∈ ({0, 1} : Finset (Fin 2))
    have hall : ∀ j : Fin 2, j ∈ ({0, 1} : Finset (Fin 2)) := by decide
    exact hall i
  unfold Config.finiteEnergy
  rw [hw]
  have he : (fun a b : doubled.Site => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin 2)) := Subsingleton.elim _ _
  rw [he]
  change (({0, 1} : Finset (Fin 2)).card : ℝ)⁻¹ * (∑ i ∈ ({0, 1} : Finset (Fin 2)),
    ∑ _j ∈ ({0, 1} : Finset (Fin 2)).erase i, Real.exp (-a * ‖(0 : E4) - 0‖ ^ 2)) = 1
  norm_num [Finset.sum_insert]

end FourierGaps
