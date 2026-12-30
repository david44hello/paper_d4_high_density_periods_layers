-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

theorem odd_functional {S : Set Indices4} (hs : S.Nonempty)
    (h : ∀ (n : Indices4), n ∈ S →
      ∀ m ∈ Submodule.span ℤ {k : Indices4 | ∃ a ∈ S, ∃ b ∈ S, k = a - b},
        parity n ≠ parity m) :
    ∃ L : Parity4 →ₗ[ZMod 2] ZMod 2, ∀ n ∈ S, L (parity n) = 1 := by
  let D : Set Indices4 := {k | ∃ a ∈ S, ∃ b ∈ S, k = a - b}
  let W : Submodule (ZMod 2) Parity4 :=
    Submodule.span (ZMod 2) (parity '' D)
  have hzero : ∃ m ∈ Submodule.span ℤ D, parity m = 0 := by
    refine ⟨0, (Submodule.span ℤ D).zero_mem, ?_⟩
    funext i
    simp [parity]
  have hadd (a b : Indices4) : parity (a + b) = parity a + parity b := by
    funext i
    simp [parity]
  have hsub (a b : Indices4) : parity (a - b) = parity a - parity b := by
    funext i
    simp [parity]
  have hscalar : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by
    decide
  have hlift (x : Parity4) (hx : x ∈ W) :
      ∃ m ∈ Submodule.span ℤ D, parity m = x := by
    change x ∈ Submodule.span (ZMod 2) (parity '' D) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      exact ⟨m, Submodule.subset_span hm, rfl⟩
    | zero =>
      exact hzero
    | add x y _ _ ihx ihy =>
      obtain ⟨a, ha, hax⟩ := ihx
      obtain ⟨b, hb, hby⟩ := ihy
      refine ⟨a + b, (Submodule.span ℤ D).add_mem ha hb, ?_⟩
      rw [hadd, hax, hby]
    | smul c x _ ih =>
      rcases hscalar c with rfl | rfl
      · rw [zero_smul]
        exact hzero
      · rw [one_smul]
        exact ih
  obtain ⟨a, ha⟩ := hs
  have hne : W.mkQ (parity a) ≠ 0 := by
    intro heq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at heq
    obtain ⟨m, hm, hma⟩ := hlift (parity a) heq
    exact h a ha m hm hma.symm
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hne
  refine ⟨f.comp W.mkQ, ?_⟩
  intro n hn
  have hd : n - a ∈ D := ⟨n, hn, a, ha, rfl⟩
  have hp : parity (n - a) ∈ W :=
    Submodule.subset_span (Set.mem_image_of_mem parity hd)
  rw [hsub] at hp
  have heq : W.mkQ (parity n) = W.mkQ (parity a) :=
    (Submodule.Quotient.eq W).mpr hp
  change f (W.mkQ (parity n)) = 1
  rw [heq]
  exact hf

end FourierGaps
