-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Measurements

/-!
# Limits of the finite linear measurements
Version 1.00. Expand one linear measurement at a time to avoid any choice of
embeddings between the Hilbert spaces in the sequence.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open Filter
open scoped Topology InnerProductSpace

variable {G : ℕ → Type} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℝ (G n)]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : ∀ n, Field4 L (G n)} {V : Field4 L H}

def Matched (u : ∀ n, G n) (v : H) (w : ∀ n, G n) (z : H) :=
  Tendsto (fun n => ⟪u n, w n⟫_ℝ) atTop (𝓝 ⟪v,z⟫_ℝ)

theorem Matched.symm {u w : ∀ n, G n} {v z : H}
    (h : Matched u v w z) : Matched w z u v := by
  unfold Matched at *
  rw [real_inner_comm]
  exact h.congr fun _ => real_inner_comm _ _

theorem matched_measurement (u : ∀ n, G n) (v : H)
    (h : ∀ x i, Matched u v (fun n => U n x i) (V x i)) (a : Measurement) (y : L) :
    Matched u v (fun n => a.read (movedField (U n) y)) (a.read (movedField V y)) := by
  unfold Matched at *
  cases a with
  | second w z i =>
    simp only [Measurement.read, mixedStep, LinearMap.coe_mk, AddHom.coe_mk, movedField,
      inner_sub_right]
    exact ((h _ _).sub (h _ _)).sub ((h _ _).sub (h _ _))
  | length w =>
    simp only [Measurement.read, longitudinal, LinearMap.coe_mk, AddHom.coe_mk, movedField,
      inner_sum, inner_smul_right, inner_sub_right]
    exact tendsto_finsetSum _ fun i _ => ((h _ _).sub (h _ _)).const_mul _
  | diagonal i =>
    simp only [Measurement.read, halfDiff, coordAt, LinearMap.coe_mk, AddHom.coe_mk, movedField,
      LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_right, inner_sub_right]
    exact ((h _ _).sub (h _ _)).const_mul _
  | symmetric i j =>
    simp only [Measurement.read, halfDiff, coordAt, LinearMap.coe_mk, AddHom.coe_mk, movedField,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, inner_add_right,
      inner_smul_right, inner_sub_right]
    exact (((h _ _).sub (h _ _)).const_mul _).add (((h _ _).sub (h _ _)).const_mul _)
  | midpoint j k i =>
    simp only [Measurement.read, halfMean, coordAt, LinearMap.coe_mk, AddHom.coe_mk, movedField,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, inner_add_right,
      inner_smul_right, inner_sub_right]
    exact (((h _ _).add (h _ _)).const_mul _).sub (((h _ _).add (h _ _)).const_mul _)

theorem GramConverges.measured (h : GramConverges U V) (a b : Measurement) (x y : L) :
    Tendsto (fun n => ⟪a.read (movedField (U n) x), b.read (movedField (U n) y)⟫_ℝ)
      atTop (𝓝 ⟪a.read (movedField V x), b.read (movedField V y)⟫_ℝ) := by
  apply matched_measurement (U := U) (V := V) _ _ _ b y
  intro z i
  apply Matched.symm
  exact matched_measurement (U := U) (V := V) _ _ (fun w j => h z w i j) a x

theorem GramConverges.stationary (h : GramConverges U V) (ha : AlmostStationary U) :
    JointStationarity V := by
  intro a b x y z
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((h.measured a b (x + z) (y + z)).sub (h.measured a b x y)) (ha a b x y z))

theorem GramConverges.base (h : GramConverges U V) (a b : Measurement) :
    Tendsto (fun n => ⟪a.read (U n), b.read (U n)⟫_ℝ) atTop
      (𝓝 ⟪a.read V, b.read V⟫_ℝ) := by
  have he {K : Type} (W : Field4 L K) : movedField W 0 = W := by funext x; simp [movedField]
  simpa only [he] using h.measured a b 0 0

theorem GramConverges.squares (h : GramConverges U V) (a : Measurement) :
    Tendsto (fun n => ‖a.read (U n)‖ ^ 2) atTop (𝓝 (‖a.read V‖ ^ 2)) := by
  simpa only [real_inner_self_eq_norm_sq] using h.base a a

theorem GramConverges.cell (h : GramConverges U V) :
    Tendsto (fun n => observeD plusEnd minusEnd (U n)) atTop
      (𝓝 (observeD plusEnd minusEnd V)) := by
  simp only [observed_formula]
  refine Tendsto.add ((tendsto_finsetSum _ fun i _ => h.squares (.diagonal i)).const_mul _) ?_
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
  exact (((h.squares (.symmetric j k)).const_mul _).sub
    ((h.base (.diagonal j) (.diagonal k)).const_mul _)).add
      ((tendsto_finsetSum _ fun i _ => h.squares (.midpoint j k i)).const_mul _)

theorem GramConverges.long (h : GramConverges U V) (v : L) :
    Tendsto (fun n => longSq (U n) v) atTop (𝓝 (longSq V v)) := h.squares (.length v)

theorem GramConverges.double (h : GramConverges U V) (x y : L) :
    Tendsto (fun n => doubleSq (U n) x y) atTop (𝓝 (doubleSq V x y)) :=
  tendsto_finsetSum _ fun i _ => h.squares (.second x y i)

theorem GramConverges.reflection (h : GramConverges U V) (v : L) :
    Tendsto (fun n => reflected (U n) v) atTop (𝓝 (reflected V v)) := by
  unfold reflected reflectionSum
  induction expansion v with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((h.double _ _).const_mul _).add ih

end FourierGaps
