-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.InvariantStrain
public import FourierGaps.StationaryKernel
public import FourierGaps.MeanShift
public import FourierGaps.ShiftExtension

/-!
# Separating stationary observations
Version 1.10. Symmetric ball averages replace the spectral partitions.
Only observations are averaged in the limit. The displacements need no uniform bound.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter
open scoped Topology InnerProductSpace Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Componentwise action of a bounded operator on the ambient Hilbert space. -/
def actField (P : H →L[ℝ] H) (V : Field4 checkerGroup H) : Field4 checkerGroup H :=
  fun x i => P (V x i)

def NaturalObservation (a : Field4 checkerGroup H →ₗ[ℝ] H) : Prop :=
  ∀ (P : H →L[ℝ] H) (V : Field4 checkerGroup H), a (actField P V) = P (a V)

/-- Splitting one field works for all observations. The same sequence of stationary
fields is used for all the limits, including mixed moments. -/
theorem observation_split [CompleteSpace H]
    (T : checkerGroup → H ≃ₗᵢ[ℝ] H)
    (ht : ∀ x y u, T (x + y) u = T x (T y u))
    (V : Field4 checkerGroup H) (h0 : V 0 = 0)
    (h₂ : SecondCovariant T V) (h₁ : LongCovariant T V) :
    ∃ (U : Field4 checkerGroup H) (W : ℕ → Field4 checkerGroup H),
      (∀ n, W n = stationarize (avgBall n) V) ∧
      (∀ x y, U (x + y) = U x + U y) ∧
      (∀ n, StationaryMoments checkerGroup H (W n)) ∧
      (∀ a, NaturalObservation a → Covariant T V a →
        Tendsto (fun n => a (W n)) atTop (𝓝 (a V - a U))) ∧
      ∀ a b, NaturalObservation a → NaturalObservation b →
        ⟪a U, b V - b U⟫_ℝ = 0 := by
  obtain ⟨P, _, hp, ho, hc⟩ := mean_shift T ht avgBall avgBall_nonempty avgBall_lost
  refine ⟨actField P V, fun n => stationarize (avgBall n) V, fun _ => rfl, ?_,
    stationary_averages T ht V h₂, ?_, ?_⟩
  · intro x y
    exact funext (invariant_additive T V h0 h₂ h₁ P hp x y)
  · intro a ha he
    rw [ha P V]
    exact he.stationarize_limit avgBall P hc
  · intro a b ha hb
    rw [ha P V, hb P V]
    exact ho (a V) (b V)

/-- One longitudinal displacement. -/
def longitudinal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : checkerGroup) : Field4 checkerGroup H →ₗ[ℝ] H where
  toFun V := ∑ i, v.val i • (V v i - V 0 i)
  map_add' V W := by
    simp only [Pi.add_apply, add_sub_add_comm, smul_add, Finset.sum_add_distrib]
  map_smul' c V := by
    simp only [Pi.smul_apply, ← smul_sub, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem longitudinal_natural (v : checkerGroup) :
    NaturalObservation (longitudinal H v) := by
  intro P V
  simp only [longitudinal, LinearMap.coe_mk, AddHom.coe_mk, actField, map_sum,
    map_smul, map_sub]

theorem LongCovariant.longitudinal_covariant {T : checkerGroup → H ≃ₗᵢ[ℝ] H}
    {V : Field4 checkerGroup H} (h : LongCovariant T V) (v : checkerGroup) :
    Covariant T V (longitudinal H v) := by
  intro z
  simp only [longitudinal, LinearMap.coe_mk, AddHom.coe_mk, movedField, zero_add, add_comm v z]
  exact h z v

/-- A second difference eliminates the entire affine part. -/
def mixedStep (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y z : checkerGroup) (i : Fin 4) : Field4 checkerGroup H →ₗ[ℝ] H where
  toFun V := V (y + z) i - V y i - (V z i - V 0 i)
  map_add' V W := by simp only [Pi.add_apply]; abel
  map_smul' c V := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sub]

theorem mixedStep_natural (y z : checkerGroup) (i : Fin 4) :
    NaturalObservation (mixedStep H y z i) := by
  intro P V
  simp only [mixedStep, LinearMap.coe_mk, AddHom.coe_mk, actField, map_sub]

theorem SecondCovariant.mixedStep_covariant {T : checkerGroup → H ≃ₗᵢ[ℝ] H}
    {V : Field4 checkerGroup H} (h : SecondCovariant T V) (y z : checkerGroup) (i : Fin 4) :
    Covariant T V (mixedStep H y z i) := by
  intro x
  simp only [mixedStep, LinearMap.coe_mk, AddHom.coe_mk, movedField, zero_add]
  rw [add_comm (y + z) x, add_comm y x, add_comm z x, ← add_assoc x]
  exact h x y z i

end FourierGaps
