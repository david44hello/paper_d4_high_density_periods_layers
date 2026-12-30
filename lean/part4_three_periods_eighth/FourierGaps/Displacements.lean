-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Moment
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Displacements and finite observations
Version 1.00. Average second differences to approximate the nonconstant part of every
stationary linear observation by observations of a stationary displacement.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter
open scoped Topology InnerProductSpace Classical

variable {E H : Type} [AddCommGroup E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Field4 (E H : Type) := E → Fin 4 → H

def movedField (V : Field4 E H) (z : E) : Field4 E H := fun x => V (x + z)

/-- Translation covariance for a single observation on this field. -/
def Covariant (T : E → H ≃ₗᵢ[ℝ] H) (V : Field4 E H)
    (a : Field4 E H →ₗ[ℝ] H) : Prop :=
  ∀ z, a (movedField V z) = T z (a V)

def stationarize (S : Finset E) (V : Field4 E H) : Field4 E H :=
  V - (S.card : ℝ)⁻¹ • ∑ y ∈ S, movedField V y

theorem Covariant.stationarize_eq {T : E → H ≃ₗᵢ[ℝ] H} {V : Field4 E H}
    {a : Field4 E H →ₗ[ℝ] H} (ha : Covariant T V a) (S : Finset E) :
    a (stationarize S V) = a V - (S.card : ℝ)⁻¹ • ∑ y ∈ S, T y (a V) := by
  simp only [stationarize, map_sub, map_smul, map_sum, ha _]

theorem Covariant.stationarize_limit {T : E → H ≃ₗᵢ[ℝ] H} {V : Field4 E H}
    {a : Field4 E H →ₗ[ℝ] H} (ha : Covariant T V a) (S : ℕ → Finset E)
    (P : H →L[ℝ] H)
    (hP : ∀ u, Tendsto (fun n => ((S n).card : ℝ)⁻¹ • ∑ x ∈ S n, T x u)
        atTop (𝓝 (P u))) :
    Tendsto (fun n => a (stationarize (S n) V)) atTop (𝓝 (a V - P (a V))) := by
  simp_rw [ha.stationarize_eq]
  exact tendsto_const_nhds.sub (hP _)

def SecondCovariant (T : E → H ≃ₗᵢ[ℝ] H) (V : Field4 E H) : Prop :=
  ∀ x y z i, V (x + y + z) i - V (x + y) i - (V (x + z) i - V x i) =
    T x (V (y + z) i - V y i - (V z i - V 0 i))

private theorem twice_stationarize (S : Finset E) (hs : S.Nonempty)
    (hsym : ∀ y, -y ∈ S ↔ y ∈ S) (V : Field4 E H) (x : E) (i : Fin 4) :
    (2 : ℝ) • stationarize S V x i =
      (S.card : ℝ)⁻¹ • ∑ y ∈ S, (V (x + y + -y) i - V (x + y) i -
        (V (x + -y) i - V x i)) := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have he : ∑ y ∈ S, V (x + -y) i = ∑ y ∈ S, V (x + y) i := by
    exact Finset.sum_nbij' (fun a => -a) (fun a => -a)
      (fun a ha => (hsym a).mpr ha) (fun a ha => (hsym a).mpr ha)
      (fun a _ => neg_neg a) (fun a _ => neg_neg a) (fun _ _ => rfl)
  simp only [stationarize, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, movedField,
    add_neg_cancel_right, Finset.sum_sub_distrib, he, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, inv_smul_smul₀ hn, two_smul]
  abel

theorem SecondCovariant.stationary {T : E → H ≃ₗᵢ[ℝ] H} {V : Field4 E H}
    (h : SecondCovariant T V) (S : Finset E) (hs : S.Nonempty)
    (hsym : ∀ y, -y ∈ S ↔ y ∈ S) (x : E) (i : Fin 4) :
    stationarize S V x i = T x (stationarize S V 0 i) := by
  apply (smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0))
  dsimp only
  rw [twice_stationarize S hs hsym, ← map_smul, twice_stationarize S hs hsym, map_smul, map_sum]
  simp only [zero_add]
  exact congrArg ((S.card : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun y _ => h x y (-y) i)

end FourierGaps
