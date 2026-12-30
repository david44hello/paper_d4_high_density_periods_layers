-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.AveragingBalls
public import FourierGaps.Displacements

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def LongCovariant (T : checkerGroup → H ≃ₗᵢ[ℝ] H) (V : Field4 checkerGroup H) : Prop :=
  ∀ x v : checkerGroup, (∑ i, v.val i • (V (x + v) i - V x i)) =
    T x (∑ i, v.val i • (V v i - V 0 i))

/-- The zero-character component of the displacement field is additive. -/
theorem invariant_additive (T : checkerGroup → H ≃ₗᵢ[ℝ] H)
    (V : Field4 checkerGroup H) (h0 : V 0 = 0) (h₂ : SecondCovariant T V)
    (h₁ : LongCovariant T V) (P : H →L[ℝ] H) (hp : ∀ x u, P (T x u) = P u) :
    ∀ x y i, P (V (x + y) i) = P (V x i) + P (V y i) := by
  let U (x : checkerGroup) (i : Fin 4) : H := P (V x i)
  let B (x y : checkerGroup) (i : Fin 4) : H :=
    U (x + y) i - U x i - U y i
  -- The projected second differences are independent of the basepoint.
  have htrans (x y z : checkerGroup) (i : Fin 4) :
      U (x + y + z) i - U (x + y) i - (U (x + z) i - U x i) =
        B y z i := by
    have h := congrArg P (h₂ x y z i)
    rw [hp] at h
    simpa only [B, U, h0, Pi.zero_apply, sub_zero, map_sub] using h
  have hBsym (x y : checkerGroup) : B x y = B y x := by
    funext i
    unfold B
    rw [add_comm x y]
    abel
  have hBadd (x a b : checkerGroup) (i : Fin 4) :
      B x (a + b) i = B x a i + B x b i := by
    rw [hBsym x (a + b), hBsym x a, hBsym x b, ← htrans a b x i]
    unfold B
    abel
  -- Contract the symmetric second difference against a lattice vector.
  let F (u x v : checkerGroup) : H :=
    ∑ i : Fin 4, u.val i • B x v i
  have hfirst (a b x v : checkerGroup) :
      F (a + b) x v = F a x v + F b x v := by
    have hadd (i : Fin 4) : (a + b).val i = a.val i + b.val i := rfl
    simp only [F, hadd, add_smul, Finset.sum_add_distrib]
  have hlast (u x a b : checkerGroup) :
      F u x (a + b) = F u x a + F u x b := by
    simp only [F, hBadd, smul_add, Finset.sum_add_distrib]
  have hsym (u x v : checkerGroup) : F u x v = F u v x := by
    unfold F
    rw [hBsym x v]
  have hdiag (v x : checkerGroup) : F v x v = 0 := by
    have h := congrArg P (h₁ x v)
    rw [hp] at h
    simpa only [F, B, U, h0, Pi.zero_apply, sub_zero, map_sum, map_smul,
      map_sub, smul_sub, Finset.sum_sub_distrib] using (sub_eq_zero.mpr h)
  have hzero (u x v : checkerGroup) : F u x v = 0 :=
    zero_character_polarization H checkerGroup F hfirst hlast hsym hdiag u x v
  -- Each doubled coordinate vector belongs to the checkerboard.
  intro x y i
  let z : Fin 4 → ℤ := fun j => if j = i then 2 else 0
  have hz : intVec z ∈ D4 := by
    refine ⟨z, fun _ => rfl, 1, ?_⟩
    norm_num [z]
  let e : checkerGroup := ⟨intVec z, hz⟩
  have he (j : Fin 4) : e.val j = (z j : ℝ) := rfl
  have htwo : (2 : ℝ) • B x y i = 0 := by
    calc
      (2 : ℝ) • B x y i = F e x y := by
        unfold F
        rw [Finset.sum_eq_single i]
        · simp [he, z]
        · intro j _ hji
          simp [he, z, hji]
        · simp
      _ = 0 := hzero e x y
  have hB : U (x + y) i - U x i - U y i = 0 :=
    (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hB)).trans (add_comm (U y i) (U x i))

end FourierGaps
