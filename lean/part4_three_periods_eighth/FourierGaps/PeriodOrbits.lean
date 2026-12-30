-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

/-!
# Period permutations and labelled lattice orbits

A configuration admits a decomposition into labelled orbits of a rank-three
lattice precisely when every lattice shift preserves its occurrences.
-/

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality

set_option autoImplicit false

/-- Translation by a period permutes the occurrences of the configuration. -/
def IsPeriod (X : Config) (t : E4) : Prop :=
  ∃ e : Equiv.Perm X.Site, ∀ i : X.Site, X.pos (e i) = X.pos i + t

namespace PeriodOrbits

theorem shift_add (b : Frame) (m n : Fin 3 → ℤ) :
    shift b (m + n) = shift b m + shift b n := by
  simp only [shift, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

theorem shift_injective (b : Frame) (hb : LinearIndependent ℝ b) :
    Function.Injective (shift b) := by
  intro m n h
  have hz : ∑ i : Fin 3, ((m i : ℝ) - (n i : ℝ)) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext i
  have hi : (m i : ℝ) - (n i : ℝ) = 0 :=
    Fintype.linearIndependent_iff.mp hb
      (fun j : Fin 3 => (m j : ℝ) - (n j : ℝ)) hz i
  have he : (m i : ℝ) = (n i : ℝ) := sub_eq_zero.mp hi
  exact_mod_cast he

/-- Occupied positions are equivalent when they differ by a lattice shift. -/
def orbitSetoid (X : Config) (b : Frame) : Setoid (Set.range X.pos) where
  r x y := ∃ n : Fin 3 → ℤ, y.val = x.val + shift b n
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by simp [shift]⟩
    · intro x y hxy
      obtain ⟨n, hn⟩ := hxy
      refine ⟨-n, ?_⟩
      rw [hn, add_assoc, ← shift_add b n (-n), add_neg_cancel]
      simp [shift]
    · intro x y z hxy hyz
      obtain ⟨m, hm⟩ := hxy
      obtain ⟨n, hn⟩ := hyz
      refine ⟨m + n, ?_⟩
      rw [hn, hm, shift_add b m n, add_assoc]

/-- Choose one occupied position in each lattice orbit and retain a separate
label for every occurrence at that position. The permutations for different
shifts may be chosen independently. -/
theorem exists_parametrization (X : Config) (b : Frame)
    (hb : LinearIndependent ℝ b)
    (hper : ∀ n : Fin 3 → ℤ, IsPeriod X (shift b n)) :
    ∃ (I : Type) (p : I → E4) (e : I × (Fin 3 → ℤ) ≃ X.Site),
      ∀ i n, X.pos (e (i, n)) = p i + shift b n := by
  unfold IsPeriod at hper
  let σ : (Fin 3 → ℤ) → Equiv.Perm X.Site :=
    fun n => Classical.choose (hper n)
  have hσ (n : Fin 3 → ℤ) (i : X.Site) :
      X.pos (σ n i) = X.pos i + shift b n :=
    Classical.choose_spec (hper n) i

  let s : Setoid (Set.range X.pos) := orbitSetoid X b
  let c : X.Site → Quotient s :=
    fun i => Quotient.mk s ⟨X.pos i, i, rfl⟩
  let p : Quotient s → E4 := fun q => q.out.val

  have orbit (q : Quotient s) (i : X.Site) :
      c i = q ↔ ∃ n : Fin 3 → ℤ, X.pos i = p q + shift b n := by
    let x : Set.range X.pos := ⟨X.pos i, i, rfl⟩
    have hout : Quotient.mk s q.out = q := Quotient.out_eq q
    change Quotient.mk s x = q ↔ s.r q.out x
    constructor
    · intro h
      exact Quotient.exact (hout.trans h.symm)
    · intro h
      have he : Quotient.mk s q.out = Quotient.mk s x := Quotient.sound h
      exact he.symm.trans hout

  -- The second component records an occurrence at the representative.
  let I : Type := Σ q : Quotient s, {i : X.Site // X.pos i = p q}
  let f : I × (Fin 3 → ℤ) → X.Site :=
    fun z => σ z.2 z.1.2.val

  have hf (i : I) (n : Fin 3 → ℤ) :
      X.pos (f (i, n)) = p i.1 + shift b n := by
    change X.pos (σ n i.2.val) = p i.1 + shift b n
    rw [hσ n i.2.val, i.2.property]

  have hc (i : I) (n : Fin 3 → ℤ) :
      c (f (i, n)) = i.1 :=
    (orbit i.1 (f (i, n))).mpr ⟨n, hf i n⟩

  -- Recover the orbit, then the shift, then the original occurrence.
  have hinj : Function.Injective f := by
    rintro ⟨⟨q, i⟩, m⟩ ⟨⟨r, j⟩, n⟩ h
    have hqr : q = r := by
      calc
        q = c (f (⟨q, i⟩, m)) := (hc ⟨q, i⟩ m).symm
        _ = c (f (⟨r, j⟩, n)) := congrArg c h
        _ = r := hc ⟨r, j⟩ n
    subst r
    have hp : p q + shift b m = p q + shift b n := by
      calc
        p q + shift b m = X.pos (f (⟨q, i⟩, m)) := (hf ⟨q, i⟩ m).symm
        _ = X.pos (f (⟨q, j⟩, n)) := congrArg X.pos h
        _ = p q + shift b n := hf ⟨q, j⟩ n
    have hmn : m = n := shift_injective b hb (add_left_cancel hp)
    subst n
    change σ m i.val = σ m j.val at h
    have hij : i = j := Subtype.ext ((σ m).injective h)
    subst j
    rfl

  -- Pull an arbitrary occurrence back to its orbit representative.
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨n, hn⟩ := (orbit (c j) j).mp rfl
    obtain ⟨i, hi⟩ := (σ n).surjective j
    have hrep : X.pos i = p (c j) := by
      have he : X.pos i + shift b n = p (c j) + shift b n := by
        rw [← hσ n i, hi, hn]
      exact add_right_cancel he
    exact ⟨(⟨c j, ⟨i, hrep⟩⟩, n), hi⟩

  let e : I × (Fin 3 → ℤ) ≃ X.Site :=
    Equiv.ofBijective f ⟨hinj, hsurj⟩
  exact ⟨I, fun i => p i.1, e, hf⟩

end PeriodOrbits

/-- A labelled rank-three lattice decomposition is equivalent to the existence
of a frame of the prescribed covolume whose shifts are all periods. -/
theorem threePeriods_iff_isPeriod (X : Config) (u : ℝ) :
    ThreePeriods X u ↔
      ∃ b : Frame, LinearIndependent ℝ b ∧ covol b = 2 * u ∧
        ∀ n : Fin 3 → ℤ, IsPeriod X (shift b n) := by
  constructor
  · rintro ⟨I, p, b, e, hb, hvol, hpos⟩
    refine ⟨b, hb, hvol, ?_⟩
    intro n
    let τ : Equiv.Perm (I × (Fin 3 → ℤ)) :=
      { toFun := fun z => (z.1, z.2 + n)
        invFun := fun z => (z.1, z.2 - n)
        left_inv := by
          rintro ⟨i, m⟩
          change (i, m + n - n) = (i, m)
          rw [add_sub_cancel_right]
        right_inv := by
          rintro ⟨i, m⟩
          change (i, m - n + n) = (i, m)
          rw [sub_add_cancel] }
    refine ⟨(e.symm.trans τ).trans e, ?_⟩
    intro j
    obtain ⟨⟨i, m⟩, rfl⟩ := e.surjective j
    change X.pos (e (τ (e.symm (e (i, m))))) =
      X.pos (e (i, m)) + shift b n
    rw [e.symm_apply_apply]
    change X.pos (e (i, m + n)) = X.pos (e (i, m)) + shift b n
    rw [hpos i (m + n), hpos i m, PeriodOrbits.shift_add b m n, add_assoc]
  · rintro ⟨b, hb, hvol, hper⟩
    obtain ⟨I, p, e, he⟩ :=
      PeriodOrbits.exists_parametrization X b hb hper
    exact ⟨I, p, b, e, hb, hvol, he⟩

end FourierGaps
