-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LimitEvaluation
public import FourierGaps.MomentCompact

/-!
# The finite measurements used for strain
Version 1.00. The same index records each linear measurement over any ambient Hilbert space.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter D4GaussianOptimality
open scoped Topology InnerProductSpace Classical

inductive Measurement where
  | second (u v : L) (i : Fin 4)
  | length (v : L)
  | diagonal (i : Fin 4)
  | symmetric (i j : Fin 4)
  | midpoint (j k i : Fin 4)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Measurement.read (a : Measurement) (V : Field4 L H) : H :=
  match a with
  | .second u v i => mixedStep H u v i V
  | .length v => longitudinal H v V
  | .diagonal i => halfDiff H plusEnd minusEnd i i V
  | .symmetric i j => (halfDiff H plusEnd minusEnd i j + halfDiff H plusEnd minusEnd j i) V
  | .midpoint j k i => (halfMean H plusEnd minusEnd j i - halfMean H plusEnd minusEnd k i) V

def JointStationarity (V : Field4 L H) : Prop :=
  ∀ (a b : Measurement) (x y z : L),
    ⟪a.read (movedField V (x + z)), b.read (movedField V (y + z))⟫_ℝ =
      ⟪a.read (movedField V x), b.read (movedField V y)⟫_ℝ

theorem JointStationarity.shifts [CompleteSpace H] {V : Field4 L H} (h : JointStationarity V) :
    ∃ S : L → H ≃ₗᵢ[ℝ] H, (∀ x y u, S (x + y) u = S x (S y u)) ∧
      SecondCovariant S V ∧ LongCovariant S V ∧ CellCovariant plusEnd minusEnd S V := by
  obtain ⟨S, hs, hshift⟩ := shift_extension (fun a : Measurement => fun x => a.read (movedField V x)) h
  have he (a : Measurement) (z : L) : a.read (movedField V z) = S z (a.read V) := by
    have h0 : movedField V 0 = V := by ext; simp [movedField]
    simpa only [h0, zero_add] using (hshift a 0 z).symm
  refine ⟨S, hs, ?_, ?_, fun i => he (.diagonal i), fun i j => he (.symmetric i j),
    fun i j k => he (.midpoint i j k)⟩
  · intro x y z i
    have h' := he (.second y z i) x
    simp only [Measurement.read, mixedStep, LinearMap.coe_mk, AddHom.coe_mk,
      movedField, zero_add] at h'
    rw [add_comm (y + z) x, add_comm y x, add_comm z x, ← add_assoc x] at h'
    exact h'
  · intro x v
    have h' := he (.length v) x
    simp only [Measurement.read, longitudinal, LinearMap.coe_mk, AddHom.coe_mk,
      movedField, zero_add, add_comm v x] at h'
    exact h'

variable {G : ℕ → Type} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℝ (G n)]

def GramConverges (U : ∀ n, Field4 L (G n)) (V : Field4 L H) : Prop :=
  ∀ x y i j, Tendsto (fun n => ⟪U n x i, U n y j⟫_ℝ) atTop (𝓝 ⟪V x i, V y j⟫_ℝ)

def AlmostStationary (U : ∀ n, Field4 L (G n)) : Prop :=
  ∀ (a b : Measurement) (x y z : L),
    Tendsto (fun n =>
      ⟪a.read (movedField (U n) (x + z)), b.read (movedField (U n) (y + z))⟫_ℝ -
      ⟪a.read (movedField (U n) x), b.read (movedField (U n) y)⟫_ℝ) atTop (𝓝 0)

end FourierGaps
