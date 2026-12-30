-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import FourierGaps.Measurements

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A translation plus a skew-symmetric linear field on the lattice.
The matrix entries may take values in the ambient Hilbert space. -/
def IsRigidField (W : Field4 L H) : Prop :=
  ∃ (b : Fin 4 → H) (K : Fin 4 → Fin 4 → H),
    (∀ i j : Fin 4, K i j + K j i = 0) ∧
    W = fun x i => b i + matrixField K x i

/-- Vanishing mixed differences give an affine field. Vanishing longitudinal
measurements force its linear part to be skew-symmetric. -/
theorem isRigidField_of_vanishing (W : Field4 L H)
    (h₂ : ∀ (x y : L) (i : Fin 4), mixedStep H x y i W = 0)
    (h₁ : ∀ v : L, longitudinal H v W = 0) :
    IsRigidField W := by
  let U : Field4 L H := fun x i => W x i - W 0 i
  have hadd (x y : L) : U (x + y) = U x + U y := by
    funext i
    have h := h₂ x y i
    change W (x + y) i - W x i - (W y i - W 0 i) = 0 at h
    change W (x + y) i - W 0 i =
      (W x i - W 0 i) + (W y i - W 0 i)
    rw [sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)]
    abel
  have hdiag (v : L) : (∑ i : Fin 4, v.val i • U v i) = 0 :=
    h₁ v
  -- Polarize the longitudinal identity on the lattice.
  have hcross (x y : L) :
      (∑ i : Fin 4, x.val i • U y i) +
        (∑ i : Fin 4, y.val i • U x i) = 0 := by
    have hval (i : Fin 4) :
        (x + y).val i = x.val i + y.val i := rfl
    have h := hdiag (x + y)
    simp only [hval, hadd x y, Pi.add_apply, add_smul] at h
    simpa only [smul_add, Finset.sum_add_distrib, hdiag x, hdiag y,
      zero_add, add_zero] using h
  obtain ⟨K, hK⟩ := additive_matrix U hadd
  refine ⟨W 0, K, ?_, ?_⟩
  · -- The differences of opposite cell vertices are the doubled axes.
    let e (i : Fin 4) : L := plusEnd i - minusEnd i
    have he (i j : Fin 4) :
        (e i).val j = if j = i then (2 : ℝ) else 0 :=
      end_diff i j
    have haxis (i : Fin 4) (w : Fin 4 → H) :
        (∑ k : Fin 4, (e i).val k • w k) = (2 : ℝ) • w i := by
      simp only [he, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have hentry (i j : Fin 4) :
        U (e j) i = (2 : ℝ) • K i j := by
      rw [hK]
      exact haxis j (K i)
    intro i j
    have h := hcross (e i) (e j)
    rw [haxis i (U (e j)), haxis j (U (e i)),
      hentry i j, hentry j i, ← smul_add, ← smul_add, smul_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  · funext x i
    rw [← hK]
    change W x i = W 0 i + (W x i - W 0 i)
    abel

/-- Every scalar component of a Hilbert-valued rigid field is rigid. -/
theorem IsRigidField.scalarize {W : Field4 L H}
    (hW : IsRigidField W) (u : H) :
    IsRigidField (fun x i => ⟪u, W x i⟫_ℝ) := by
  obtain ⟨b, K, hK, rfl⟩ := hW
  refine ⟨fun i => ⟪u, b i⟫_ℝ, fun i j => ⟪u, K i j⟫_ℝ, ?_, ?_⟩
  · intro i j
    rw [← inner_add_right, hK i j, inner_zero_right]
  · funext x i
    simp only [matrixField, inner_add_right, inner_sum,
      real_inner_smul_right, smul_eq_mul]

/-- A finite real linear observation of the four field coordinates. -/
structure FiniteObservation where
  labels : Finset (L × Fin 4)
  weight : L × Fin 4 → ℝ

/-- The same real coefficients define an observation in every ambient
real Hilbert space. -/
def FiniteObservation.read (a : FiniteObservation) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Field4 L H →ₗ[ℝ] H where
  toFun W := ∑ p ∈ a.labels, a.weight p • W p.1 p.2
  map_add' V W := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c W := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ =>
      smul_comm (a.weight p) c (W p.1 p.2)

theorem FiniteObservation.read_apply (a : FiniteObservation)
    (W : Field4 L H) :
    a.read H W = ∑ p ∈ a.labels, a.weight p • W p.1 p.2 :=
  rfl

theorem FiniteObservation.natural (a : FiniteObservation) :
    NaturalObservation (a.read H) := by
  intro P W
  simp only [FiniteObservation.read_apply, actField, map_sum, map_smul]

/-- The admissibility condition of §4.1 is imposed only on real fields. -/
def FiniteObservation.AnnihilatesRigid (a : FiniteObservation) : Prop :=
  ∀ W : Field4 L ℝ, IsRigidField W → a.read ℝ W = 0

/-- Scalar annihilation implies annihilation of every Hilbert-valued
translation plus infinitesimal rotation. -/
theorem FiniteObservation.vanishes (a : FiniteObservation)
    (ha : a.AnnihilatesRigid) (W : Field4 L H) (hW : IsRigidField W) :
    a.read H W = 0 := by
  have htest (u : H) : ⟪u, a.read H W⟫_ℝ = 0 := by
    simpa only [FiniteObservation.read_apply, inner_sum,
      real_inner_smul_right, smul_eq_mul] using
      ha (fun x i => ⟪u, W x i⟫_ℝ) (hW.scalarize u)
  exact inner_self_eq_zero.mp (htest (a.read H W))

/-- The difference between translating the field and applying the
ambient shift to each of its values. -/
def shiftDefect (S : L → H ≃ₗᵢ[ℝ] H) (V : Field4 L H) (z : L) :
    Field4 L H :=
  fun x i => V (x + z) i - S z (V x i)

/-- A natural linear observation is covariant precisely when it vanishes
on every shift defect. -/
theorem covariant_iff_shiftDefect (S : L → H ≃ₗᵢ[ℝ] H)
    (V : Field4 L H) (a : Field4 L H →ₗ[ℝ] H)
    (ha : NaturalObservation a) :
    Covariant S V a ↔ ∀ z : L, a (shiftDefect S V z) = 0 := by
  have he (z : L) :
      a (shiftDefect S V z) = a (movedField V z) - S z (a V) := by
    let P : H →L[ℝ] H :=
      (S z).toLinearIsometry.toContinuousLinearMap
    change a (movedField V z - actField P V) =
      a (movedField V z) - P (a V)
    rw [map_sub, ha P V]
  simp only [Covariant, he, sub_eq_zero]

/-- Covariance of second differences and longitudinal measurements
makes each shift defect an infinitesimal rigid motion. -/
theorem shiftDefect_isRigid (S : L → H ≃ₗᵢ[ℝ] H)
    (V : Field4 L H) (h₂ : SecondCovariant S V)
    (h₁ : LongCovariant S V) (z : L) :
    IsRigidField (shiftDefect S V z) := by
  refine isRigidField_of_vanishing (shiftDefect S V z) ?_ ?_
  · intro x y i
    exact (covariant_iff_shiftDefect S V (mixedStep H x y i)
      (mixedStep_natural x y i)).mp
        (h₂.mixedStep_covariant x y i) z
  · intro v
    exact (covariant_iff_shiftDefect S V (longitudinal H v)
      (longitudinal_natural v)).mp
        (h₁.longitudinal_covariant v) z

/-- Every admissible finite observation has the same shifts as the
second differences and longitudinal measurements. -/
theorem FiniteObservation.covariant (a : FiniteObservation)
    (ha : a.AnnihilatesRigid) (S : L → H ≃ₗᵢ[ℝ] H)
    (V : Field4 L H) (h₂ : SecondCovariant S V)
    (h₁ : LongCovariant S V) :
    Covariant S V (a.read H) := by
  apply (covariant_iff_shiftDefect S V (a.read H)
    (a.natural (H := H))).mpr
  intro z
  exact a.vanishes ha (shiftDefect S V z)
    (shiftDefect_isRigid S V h₂ h₁ z)

/-- One orthogonal shift representation works simultaneously for the
original measurements and every admissible finite observation at every
lattice basepoint. -/
theorem JointStationarity.observation_shifts [CompleteSpace H]
    {V : Field4 L H} (h : JointStationarity V) :
    ∃ S : L → H ≃ₗᵢ[ℝ] H,
      (∀ (x y : L) (u : H), S (x + y) u = S x (S y u)) ∧
      SecondCovariant S V ∧
      LongCovariant S V ∧
      CellCovariant plusEnd minusEnd S V ∧
      ∀ a : FiniteObservation, a.AnnihilatesRigid →
        ∀ x z : L,
          a.read H (movedField V (x + z)) =
            S z (a.read H (movedField V x)) := by
  obtain ⟨S, hS, h₂, h₁, hc⟩ := h.shifts
  refine ⟨S, hS, h₂, h₁, hc, ?_⟩
  intro a ha x z
  have hcov : Covariant S V (a.read H) :=
    a.covariant ha S V h₂ h₁
  rw [hcov (x + z), hcov x, add_comm x z, hS z x]

/-- Stationarity of all joint inner products of translated finite
observations annihilating translations and infinitesimal rotations. -/
def AllObservationsStationary (V : Field4 L H) : Prop :=
  ∀ (a b : FiniteObservation),
    a.AnnihilatesRigid → b.AnnihilatesRigid →
    ∀ x y z : L,
      ⟪a.read H (movedField V (x + z)),
        b.read H (movedField V (y + z))⟫_ℝ =
      ⟪a.read H (movedField V x),
        b.read H (movedField V y)⟫_ℝ

/-- Extension of joint stationarity to all observations of §4.1. -/
theorem JointStationarity.allObservations [CompleteSpace H]
    {V : Field4 L H} (h : JointStationarity V) :
    AllObservationsStationary V := by
  obtain ⟨S, _, _, _, _, hs⟩ := h.observation_shifts
  intro a b ha hb x y z
  rw [hs a ha x z, hs b hb y z, LinearIsometryEquiv.inner_map_map]

end FourierGaps
