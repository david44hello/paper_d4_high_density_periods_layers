-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FullBasis

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

theorem d4_orbit : orbit4 d4BasisVec = D4 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨n, rfl⟩
    rw [isPeriodicWith_D4.2.2.2]
    exact ⟨0, by simp, n, by simp⟩
  · intro x hx
    obtain ⟨p, hp, n, hn⟩ :=
      (Set.ext_iff.mp isPeriodicWith_D4.2.2.2 x).mp hx
    rw [Finset.mem_singleton] at hp
    rw [hp, zero_add] at hn
    exact ⟨n, hn.symm⟩

theorem rigid_of_orbit {X : Config} (hinj : Function.Injective X.pos)
    (a : E4) (U : E4 ≃ₗᵢ[ℝ] E4)
    (h : Set.range X.pos = (fun y => a + U y) '' D4) : X.Rigid := by
  let g : E4 ≃ᵢ E4 :=
    U.toIsometryEquiv.trans (IsometryEquiv.addLeft a)
  change Set.range X.pos = g '' D4 at h
  have hpre (i : X.Site) : ∃ v : D4, X.pos i = g (v : E4) := by
    have hi : X.pos i ∈ g '' D4 := by
      rw [← h]
      exact Set.mem_range_self i
    obtain ⟨y, hy, he⟩ := hi
    exact ⟨⟨y, hy⟩, he.symm⟩
  choose f hf using hpre
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      apply hinj
      rw [hf i, hf j, hij]
    · intro v
      have hv : g (v : E4) ∈ Set.range X.pos := by
        rw [h]
        exact ⟨(v : E4), v.property, rfl⟩
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, Subtype.ext (g.injective ((hf i).symm.trans hi))⟩
  exact ⟨g, Equiv.ofBijective f hbij, hf⟩

theorem orbit4_congr (b : Basis4) (U : E4 ≃ₗᵢ[ℝ] E4) :
    orbit4 (U ∘ b) = U '' orbit4 b := by
  have hshift (n : Fin 4 → ℤ) :
      U (latticeShift b n) = latticeShift (U ∘ b) n := by
    simp only [latticeShift, map_sum, map_smul, Function.comp_apply]
  apply Set.Subset.antisymm
  · rintro _ ⟨n, rfl⟩
    exact ⟨latticeShift b n, ⟨n, rfl⟩, hshift n⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, (hshift n).symm⟩

theorem span4_trivial {b : Basis4} (hb : LinearIndependent ℝ b)
    {x : E4} (hx : ∀ i, ⟪x,b i⟫_ℝ = 0) : x = 0 := by
  apply (latticeTransposeEquiv b hb).injective
  rw [map_zero]
  ext i
  exact (latticeTransposeEquiv_apply b hb x i).trans (hx i)

end FourierGaps
