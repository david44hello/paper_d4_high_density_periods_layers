-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationSplit
public import FourierGaps.AffineKernel
public import FourierGaps.HilbertJets
public import FourierGaps.ReflectionError
public import FourierGaps.CoefficientDecay

/-!
# The quadratic expression after reflection
Version 1.00. Keep the cell statistic separate until the contributions of the two types
of fields have been evaluated.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

abbrev L := ↥checkerGroup

def latticePoint (v : E4) : L := if h : v ∈ D4 then ⟨v, h⟩ else 0

@[simp] theorem latticePoint_coe (v : L) : latticePoint v.val = v :=
  dite_eq_left v.property

def expansion (v : L) := (d4_reflection_recursion v.val v.property).choose

theorem expansion_spec (v : L) {m : ℕ} (hm : ‖v.val‖ ^ 2 = 2 * (m : ℝ)) :
    ReflectionFormula v.val m (expansion v) :=
  (d4_reflection_recursion v.val v.property).choose_spec m hm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def stepSq (V : Field4 L H) (v : L) := ∑ i, ‖displacement V 0 v i‖ ^ 2

def longSq (V : Field4 L H) (v : L) := ‖longitudinal H v V‖ ^ 2

def longRoots (V : Field4 L H) := ∑ v ∈ roots4, longSq V v

def doubleSq (V : Field4 L H) (u v : L) :=
  ∑ i, ‖mixedStep H u v i V‖ ^ 2

def reflected (V : Field4 L H) (v : L) :=
  reflectionSum (expansion v) (fun x y => doubleSq V (latticePoint x) (latticePoint y))

def strainTerm (T : ℝ) (V : Field4 L H) (v : L) :=
  -(slopeCoeff T v * reflected V v) + longCoeff T v * longSq V v

def strainForm (T : ℝ) (V : Field4 L H) (D : ℝ) :=
  (∑' v, strainTerm T V v) - pStar T * (D / 24)

def RootSymmetry (V : Field4 L H) : Prop :=
  D4SignedInvariant (fun v => stepSq V (latticePoint v)) ∧
    ∃ z : ℝ, ∀ v ∈ D4Roots, stepSq V (latticePoint v) = z

theorem kernel_eq {T : ℝ} (ht : T₀ ≤ T) (V : Field4 L H) (v : L) :
    quad4 (kernelForm T v) (displacement V 0 v) =
      slopeCoeff T v * stepSq V v + longCoeff T v * longSq V v := by
  by_cases hv : v = 0
  · simp [hv, displacement, quad4, stepSq, slopeCoeff, longCoeff]
  rw [lift_radial_jet _ _ _ _ (scalar_kernel_eq ht hv)]
  simp only [stepSq, longSq, longitudinal, displacement, zero_add, Pi.sub_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

end FourierGaps
