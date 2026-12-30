-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import FourierGaps.ObservationData

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

def openWeights : Set (Fin 4 → ℝ) :=
  {t | (∀ i, 0 < t i) ∧ ∑ i, t i < 1}

theorem openWeights_measurable : MeasurableSet openWeights := by
  have hcoord (i : Fin 4) : Measurable (fun t : Fin 4 → ℝ => t i) :=
    measurable_pi_apply i
  have hpos : MeasurableSet {t : Fin 4 → ℝ | ∀ i, 0 < t i} := by
    rw [Set.ofPred_forall (fun (i : Fin 4) (t : Fin 4 → ℝ) => 0 < t i)]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hcoord i)
  have hsum : Measurable (fun t : Fin 4 → ℝ => ∑ i, t i) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact hcoord i
  have hlt : MeasurableSet {t : Fin 4 → ℝ | ∑ i, t i < 1} :=
    measurableSet_lt hsum measurable_const
  exact hpos.inter hlt

private def weightBall : Set (Fin 4 → ℝ) :=
  {t | ∑ i, |t i| < 1}

private theorem weightBall_volume :
    volume weightBall = ENNReal.ofReal (2 / 3) := by
  have h := MeasureTheory.volume_sum_rpow_lt_one (Fin 4) (p := 1) le_rfl
  simp only [Real.rpow_one, Fintype.card_fin, div_one] at h
  unfold weightBall
  refine h.trans (congrArg ENNReal.ofReal ?_)
  rw [Real.Gamma_add_one (s := 1) one_ne_zero, Real.Gamma_one,
    Real.Gamma_nat_eq_factorial 4, show Nat.factorial 4 = 24 from rfl]
  norm_num

private theorem openWeights_subset_weightBall : openWeights ⊆ weightBall := by
  rintro t ⟨ht, hsum⟩
  change (∑ i, |t i|) < 1
  calc
    (∑ i, |t i|) = ∑ i, t i :=
      Finset.sum_congr rfl fun i _ => abs_of_pos (ht i)
    _ < 1 := hsum

private def weightSign : Bool → ℝ → ℝ
  | false, x => -x
  | true, x => x

private theorem weightSign_preserving (b : Bool) :
    MeasurePreserving (weightSign b) volume volume := by
  cases b with
  | false => exact Measure.measurePreserving_neg (volume : Measure ℝ)
  | true => exact MeasurePreserving.id (volume : Measure ℝ)

private def weightReflection (σ : Fin 4 → Bool) (t : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => weightSign (σ i) (t i)

private theorem weightReflection_preserving (σ : Fin 4 → Bool) :
    MeasurePreserving (weightReflection σ) volume volume :=
  measurePreserving_pi (α := fun _ : Fin 4 => ℝ) (β := fun _ : Fin 4 => ℝ)
    (fun _ => volume) (fun _ => volume) (f := fun i => weightSign (σ i))
    (fun i => weightSign_preserving (σ i))

private theorem weightBall_cover :
    volume weightBall ≤
      volume (⋃ σ : Fin 4 → Bool, weightReflection σ ⁻¹' openWeights) := by
  have hne : ∀ᵐ t ∂(volume : Measure (Fin 4 → ℝ)), ∀ i, t i ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact Measure.ae_eval_ne (α := fun _ : Fin 4 => ℝ)
      (fun _ => volume) i 0
  apply measure_mono_ae
  change ∀ᵐ t ∂(volume : Measure (Fin 4 → ℝ)), t ∈ weightBall →
    t ∈ ⋃ σ : Fin 4 → Bool, weightReflection σ ⁻¹' openWeights
  filter_upwards [hne] with t ht
  intro hball
  let σ : Fin 4 → Bool := fun i => if 0 ≤ t i then true else false
  have heq : weightReflection σ t = fun i => |t i| := by
    funext i
    by_cases hi : 0 ≤ t i
    · simp only [weightReflection, σ, ite_eq_left hi, weightSign, abs_of_nonneg hi]
    · simp only [weightReflection, σ, ite_eq_right hi, weightSign,
        abs_of_neg (lt_of_not_ge hi)]
  refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
  change weightReflection σ t ∈ openWeights
  rw [heq]
  exact ⟨fun i => abs_pos.mpr (ht i), hball⟩

theorem openWeights_volume : (1 : ℝ) / 24 ≤ volume.real openWeights := by
  have hfin : volume openWeights ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono openWeights_subset_weightBall)
    rw [weightBall_volume]
    exact ENNReal.ofReal_lt_top
  let piece : (Fin 4 → Bool) → Set (Fin 4 → ℝ) :=
    fun σ => weightReflection σ ⁻¹' openWeights
  have hpiece (σ : Fin 4 → Bool) : volume (piece σ) = volume openWeights :=
    (weightReflection_preserving σ).measure_preimage
      openWeights_measurable.nullMeasurableSet
  have hbound : volume weightBall ≤
      (Fintype.card (Fin 4 → Bool) : ℝ≥0∞) * volume openWeights := by
    calc
      volume weightBall ≤ volume (⋃ σ, piece σ) := weightBall_cover
      _ ≤ ∑ σ, volume (piece σ) := measure_iUnion_fintype_le volume piece
      _ = (Fintype.card (Fin 4 → Bool) : ℝ≥0∞) * volume openWeights := by
        simp only [hpiece, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card (Fin 4 → Bool))) hfin)
    hbound
  rw [weightBall_volume, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at hr
  norm_num at hr
  rw [Measure.real_def]
  linarith only [hr]

end FourierGaps
