-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CellQuadratic
public import FourierGaps.StrainForm

/-!
# The observed cell
Version 1.00. Use the diagonal and symmetric half-diagonal differences and the
differences of midpoints. These observations are insensitive to infinitesimal rotations.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open Filter
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def observeD (p q : Fin 4 → L) (V : Field4 L H) :=
  cellD (V ∘ p) (V ∘ q)

def coordAt (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : L) (i : Fin 4) :
    Field4 L H →ₗ[ℝ] H :=
  { toFun := fun V => V x i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def halfDiff (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : Fin 4 → L) (i j : Fin 4) :=
  (1 / 2 : ℝ) • (coordAt H (p j) i - coordAt H (q j) i)

def halfMean (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : Fin 4 → L) (j i : Fin 4) :=
  (1 / 2 : ℝ) • (coordAt H (p j) i + coordAt H (q j) i)

def CellCovariant (p q : Fin 4 → L) (T : L → H ≃ₗᵢ[ℝ] H) (V : Field4 L H) : Prop :=
  (∀ i, Covariant T V (halfDiff H p q i i)) ∧
  (∀ j k, Covariant T V (halfDiff H p q j k + halfDiff H p q k j)) ∧
  (∀ j k i, Covariant T V (halfMean H p q j i - halfMean H p q k i))

theorem halfDiff_natural (p q : Fin 4 → L) (i j : Fin 4) :
    NaturalObservation (halfDiff H p q i j) := by
  intro P V
  simp [halfDiff, coordAt, actField]

theorem halfMean_natural (p q : Fin 4 → L) (j i : Fin 4) :
    NaturalObservation (halfMean H p q j i) := by
  intro P V
  simp [halfMean, coordAt, actField]

theorem NaturalObservation.add {a b : Field4 L H →ₗ[ℝ] H}
    (ha : NaturalObservation a) (hb : NaturalObservation b) : NaturalObservation (a + b) := by
  intro P V
  simp only [LinearMap.add_apply, ha P V, hb P V, map_add]

theorem NaturalObservation.sub {a b : Field4 L H →ₗ[ℝ] H}
    (ha : NaturalObservation a) (hb : NaturalObservation b) : NaturalObservation (a - b) := by
  intro P V
  simp only [LinearMap.sub_apply, ha P V, hb P V, map_sub]

theorem observed_formula (p q : Fin 4 → L) (V : Field4 L H) :
    observeD p q V =
      12 * (∑ i : Fin 4, ‖halfDiff H p q i i V‖ ^ 2) +
      ∑ j : Fin 4, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => j < k),
        (12 * ‖(halfDiff H p q j k + halfDiff H p q k j) V‖ ^ 2 -
         24 * ⟪halfDiff H p q j j V, halfDiff H p q k k V⟫_ℝ +
         4 * ∑ i : Fin 4, ‖(halfMean H p q j i - halfMean H p q k i) V‖ ^ 2) :=
  cellD_observations _ _

end FourierGaps
