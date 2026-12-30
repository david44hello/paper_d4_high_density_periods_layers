-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import FourierGaps.Measurements
public import FourierGaps.ObservationData
import all FourierGaps.SampleSymmetry

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open Filter D4GaussianOptimality
open scoped Classical Topology InnerProductSpace

/-- The standard coordinate matrix of an orthogonal lattice automorphism. -/
def autMatrix (s : latticeAut) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (realizeAut s (gridBasis j)) i

theorem autMatrix_apply (s : latticeAut) (i j : Fin 4) :
    autMatrix s i j = (realizeAut s (gridBasis j)) i :=
  rfl

private theorem coord_sum {ι : Type} [Fintype ι]
    (a : Fin 4 → ℝ) (u : Fin 4 → EuclideanSpace ℝ ι) (p : ι) :
    (∑ k : Fin 4, a k • u k) p = ∑ k : Fin 4, a k * u k p := by
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Coordinate expansion of the ambient orthogonal action. -/
theorem realizeAut_coord (s : latticeAut) (v : E4) (i : Fin 4) :
    (realizeAut s v) i = ∑ k : Fin 4, autMatrix s i k * v k := by
  have hv : (∑ k : Fin 4, v k • realizeAut s (gridBasis k)) =
      realizeAut s v := by
    simpa only [map_sum, map_smul] using
      congrArg (fun w : E4 => realizeAut s w) (gridBasis_sum v)
  rw [← hv, coord_sum (fun k : Fin 4 => v k)
    (fun k : Fin 4 => realizeAut s (gridBasis k)) i]
  exact Finset.sum_congr rfl fun k _ =>
    mul_comm (v k) (autMatrix s i k)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The range action on a four-component Hilbert-valued vector. -/
def rotateComponents (s : latticeAut) (u : Fin 4 → H) (i : Fin 4) : H :=
  ∑ k : Fin 4, autMatrix s i k • u k

/-- The two component indices transform independently in a joint moment. -/
theorem inner_rotateComponents (s : latticeAut) (u v : Fin 4 → H)
    (i j : Fin 4) :
    ⟪rotateComponents s u i, rotateComponents s v j⟫_ℝ =
      ∑ k : Fin 4, ∑ l : Fin 4,
        autMatrix s i k * autMatrix s j l * ⟪u k, v l⟫_ℝ := by
  unfold rotateComponents
  rw [sum_inner]
  simp only [inner_sum]
  simp only [real_inner_smul_left, inner_smul_right, ← mul_assoc]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm (autMatrix s j l) (autMatrix s i k)]

/-- Simultaneous domain and range symmetry of every joint second moment.
For each pair of lattice sites the covariance matrix transforms by
conjugation with the standard orthogonal matrix of the automorphism. -/
def FullSymmetry (V : Field4 L H) : Prop :=
  ∀ (s : latticeAut) (x y : L) (i j : Fin 4),
    ⟪V (s.val x) i, V (s.val y) j⟫_ℝ =
      ∑ k : Fin 4, ∑ l : Fin 4,
        autMatrix s i k * autMatrix s j l * ⟪V x k, V y l⟫_ℝ

/-- Equivalent covariance identity expressed using the range action. -/
theorem FullSymmetry.rotated {V : Field4 L H} (h : FullSymmetry V)
    (s : latticeAut) (x y : L) (i j : Fin 4) :
    ⟪V (s.val x) i, V (s.val y) j⟫_ℝ =
      ⟪rotateComponents s (V x) i, rotateComponents s (V y) j⟫_ℝ :=
  (h s x y i j).trans (inner_rotateComponents s (V x) (V y) i j).symm

section Sampling

variable {X : Config} {θ : ℝ} (A : Atlas X θ) (P : Presentation X)

private theorem sample_obs_component (s : latticeAut) (p : Sample P)
    (x : L) (i : Fin 4) :
    A.obs P p (s.val x) i =
      ∑ k : Fin 4, autMatrix s i k * A.obs P (samplePerm P s p) x k := by
  rw [sample_obs_aut A P s p x]
  exact realizeAut_coord s (A.obs P (samplePerm P s p) x) i

/-- Uniform sampling gives the simultaneous symmetry of the entire
observation law, hence of every finite joint moment. -/
theorem Atlas.obs_joint_symmetry (s : latticeAut) (F : Field4 L ℝ → ℝ) :
    expectation P (fun p => F (fun x i => A.obs P p (s.val x) i)) =
      expectation P (fun p => F (fun x i =>
        ∑ k : Fin 4, autMatrix s i k * A.obs P p x k)) := by
  unfold expectation
  apply congrArg (fun z : ℝ => (Fintype.card (Sample P) : ℝ)⁻¹ * z)
  refine Finset.sum_equiv (samplePerm P s) (fun _ => by simp) ?_
  intro p _
  apply congrArg F
  funext x i
  exact sample_obs_component A P s p x i

/-- The same sample permutation realizes the range action at every
site and in every component of the normalized field. -/
private theorem sample_field_component (s : latticeAut) (p : Sample P)
    (x : L) (i : Fin 4) :
    A.field P (s.val x) i p =
      rotateComponents s (A.field P x) i (samplePerm P s p) := by
  unfold rotateComponents
  rw [coord_sum (fun k : Fin 4 => autMatrix s i k)
    (A.field P x) (samplePerm P s p)]
  change Atlas.amplitude P θ * A.obs P p (s.val x) i =
    ∑ k : Fin 4, autMatrix s i k *
      (Atlas.amplitude P θ * A.obs P (samplePerm P s p) x k)
  rw [sample_obs_component A P s p x i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ =>
    mul_left_comm (Atlas.amplitude P θ) (autMatrix s i k)
      (A.obs P (samplePerm P s p) x k)

/-- Full componentwise symmetry of the sampled Gram kernel.
The two factors use one common relabeling of the sample space. -/
theorem Atlas.full_symmetry : FullSymmetry (A.field P) := by
  intro s x y i j
  rw [← inner_rotateComponents s (A.field P x) (A.field P y) i j]
  simp only [PiLp.inner_apply]
  refine Finset.sum_equiv (samplePerm P s) (fun _ => by simp) ?_
  intro p _
  rw [sample_field_component A P s p x i,
    sample_field_component A P s p y j]

theorem Atlas.data_full_symmetry : FullSymmetry (A.data P).V :=
  A.full_symmetry P

end Sampling

/-- The sampled chart family retains full symmetry also in the
zero-field branch of its definition. -/
theorem sampledCharts_full_symmetry (X : Config) (P : Presentation X) (θ : ℝ) :
    FullSymmetry (sampledCharts X P θ).V := by
  unfold sampledCharts
  by_cases h : ∃ A : Atlas X θ, A.Periodic P
  · rw [dite_eq_left h]
    exact Atlas.data_full_symmetry h.choose P
  · rw [dite_eq_right h]
    change FullSymmetry (0 : Field4 L ℝ)
    intro s x y i j
    simp

section Limits

variable {G : ℕ → Type} [∀ n, NormedAddCommGroup (G n)]
  [∀ n, InnerProductSpace ℝ (G n)]
  {U : ∀ n, Field4 L (G n)} {V : Field4 L H}

/-- Full simultaneous componentwise symmetry is closed under Gram
convergence, even when the ambient Hilbert spaces vary. -/
theorem GramConverges.full_symmetry (h : GramConverges U V)
    (hs : ∀ n : ℕ, FullSymmetry (U n)) :
    FullSymmetry V := by
  intro s x y i j
  have hsum :
      Tendsto (fun n : ℕ =>
        ∑ k : Fin 4, ∑ l : Fin 4,
          autMatrix s i k * autMatrix s j l * ⟪U n x k, U n y l⟫_ℝ)
        atTop (𝓝 (∑ k : Fin 4, ∑ l : Fin 4,
          autMatrix s i k * autMatrix s j l * ⟪V x k, V y l⟫_ℝ)) := by
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    refine tendsto_finsetSum Finset.univ fun l _ => ?_
    exact (h x y k l).const_mul (autMatrix s i k * autMatrix s j l)
  exact tendsto_nhds_unique
    ((h (s.val x) (s.val y) i j).congr fun n => hs n s x y i j) hsum

/-- Every Gram limit of normalized atlas samples has the full
componentwise covariance symmetry of §4.1. -/
theorem GramConverges.sample_full_symmetry
    {X : ℕ → Config} {θ : ℕ → ℝ}
    (A : ∀ n : ℕ, Atlas (X n) (θ n))
    (P : ∀ n : ℕ, Presentation (X n))
    (h : GramConverges (G := fun n => EuclideanSpace ℝ (Sample (P n)))
      (fun n => (A n).field (P n)) V) :
    FullSymmetry V :=
  h.full_symmetry (fun n => Atlas.full_symmetry (A n) (P n))

/-- The corresponding conclusion for the sampled chart family used
in the compactness argument. -/
theorem GramConverges.sampledCharts_full_symmetry
    (X : ℕ → Config) (P : ∀ n : ℕ, Presentation (X n)) (θ : ℕ → ℝ)
    (h : GramConverges
      (G := fun n => (sampledCharts (X n) (P n) (θ n)).H)
      (fun n => (sampledCharts (X n) (P n) (θ n)).V) V) :
    FullSymmetry V :=
  h.full_symmetry (fun n =>
    FourierGaps.sampledCharts_full_symmetry (X n) (P n) (θ n))

end Limits

end FourierGaps
