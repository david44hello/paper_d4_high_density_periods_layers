-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

private theorem twinIndex_mem {I : Type} {p : I → ℝ} {x : ℝ} {S : Finset I}
    (hS : fiber p (x : ℂ) S) (i : I) :
    i ∈ S ↔ p i = x := by
  constructor
  · intro hi
    exact (Complex.ofReal_injective ((hS i).mp hi)).symm
  · intro hi
    exact (hS i).mpr (congrArg Complex.ofReal hi.symm)

private theorem twinIndex_separation {q τ : ℝ} (hq : 0 < q)
    (ht' : τ < 1 / q) {m n : ℤ} (hmn : m < n) :
    (m : ℝ) / q + τ < (n : ℝ) / q := by
  have hstep : (m : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast (show m + 1 ≤ n by omega)
  have hdiv := div_le_div_of_nonneg_right hstep hq.le
  rw [add_div] at hdiv
  linarith only [hdiv, ht']

theorem twin_index {I : Type} {p : I → ℝ} {t τ q : ℝ}
    (hq : 0 < q) (ht : 0 ≤ τ) (ht' : τ < 1/q)
    (hm : ∀ x : ℝ, (∃ i, x = p i) ↔ (∃ n : ℤ, x = t + (n:ℝ)/q) ∨
        (∃ n : ℤ, x = t + (n:ℝ)/q + τ))
    (hc : ∀ x : ℝ, (∃ i, x = p i) → ∃ S : Finset I, fiber p (x:ℂ) S ∧
      S.card = if τ = 0 then 2 else 1) :
    Twins q p := by
  classical
  have hpair (n : ℤ) :
      ∃ a b : I, p a = t + (n : ℝ) / q ∧
        p b = t + (n : ℝ) / q + τ ∧ a ≠ b ∧
        ∀ i : I, (p i = t + (n : ℝ) / q ∨
          p i = t + (n : ℝ) / q + τ) → i = a ∨ i = b := by
    let x : ℝ := t + (n : ℝ) / q
    have hx : ∃ i, x = p i := (hm x).mpr (Or.inl ⟨n, rfl⟩)
    obtain ⟨S, hS, hcardS⟩ := hc x hx
    by_cases hτ : τ = 0
    · rw [ite_eq_left hτ] at hcardS
      obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcardS
      have hmem (i : I) : p i = x ↔ i = a ∨ i = b := by
        rw [← twinIndex_mem hS i, hSab, Finset.mem_insert, Finset.mem_singleton]
      rw [hτ, add_zero]
      refine ⟨a, b, (hmem a).mpr (Or.inl rfl), (hmem b).mpr (Or.inr rfl),
        hab, ?_⟩
      intro i hi
      exact (hmem i).mp (hi.elim id id)
    · have hy : ∃ i, x + τ = p i :=
        (hm (x + τ)).mpr (Or.inr ⟨n, rfl⟩)
      obtain ⟨T, hT, hcardT⟩ := hc (x + τ) hy
      rw [ite_eq_right hτ] at hcardS hcardT
      obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp hcardS
      obtain ⟨b, hTb⟩ := Finset.card_eq_one.mp hcardT
      have hmemS (i : I) : p i = x ↔ i = a := by
        rw [← twinIndex_mem hS i, hSa, Finset.mem_singleton]
      have hmemT (i : I) : p i = x + τ ↔ i = b := by
        rw [← twinIndex_mem hT i, hTb, Finset.mem_singleton]
      have ha : p a = x := (hmemS a).mpr rfl
      have hb : p b = x + τ := (hmemT b).mpr rfl
      refine ⟨a, b, ha, hb, ?_, ?_⟩
      · intro hab
        have heq : x = x + τ := ha.symm.trans ((congrArg p hab).trans hb)
        exact hτ (by linarith only [heq])
      · intro i hi
        exact hi.imp (hmemS i).mp (hmemT i).mp
  choose a b ha hb hab hcover using hpair
  let e : ℤ × Bool → I := fun z => if z.2 then b z.1 else a z.1
  have he (n : ℤ) (s : Bool) :
      p (e (n, s)) = t + (n : ℝ) / q + if s then τ else 0 := by
    cases s
    · simpa [e] using ha n
    · simpa [e] using hb n
  have hshift (s : Bool) :
      0 ≤ (if s then τ else 0) ∧ (if s then τ else 0) ≤ τ := by
    cases s
    · exact ⟨le_rfl, ht⟩
    · exact ⟨ht, le_rfl⟩
  have hlt (m n : ℤ) (u v : Bool) (hmn : m < n) :
      p (e (m, u)) < p (e (n, v)) := by
    rw [he m u, he n v]
    linarith only [twinIndex_separation hq ht' hmn, (hshift u).2, (hshift v).1]
  have hinj : Function.Injective e := by
    rintro ⟨m, u⟩ ⟨n, v⟩ h
    have hmn : m = n := by
      rcases lt_trichotomy m n with hlt' | heq | hgt
      · exact False.elim ((hlt m n u v hlt').ne (congrArg p h))
      · exact heq
      · exact False.elim ((hlt n m v u hgt).ne (congrArg p h.symm))
    subst n
    cases u <;> cases v
    · rfl
    · exact False.elim (hab m h)
    · exact False.elim (hab m h.symm)
    · rfl
  have hsurj : Function.Surjective e := by
    intro i
    have hi : ∃ n : ℤ, i = a n ∨ i = b n := by
      rcases (hm (p i)).mp ⟨i, rfl⟩ with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact ⟨n, hcover n i (Or.inl hn)⟩
      · exact ⟨n, hcover n i (Or.inr hn)⟩
    obtain ⟨n, hn⟩ := hi
    rcases hn with h | h
    · exact ⟨(n, false), h.symm⟩
    · exact ⟨(n, true), h.symm⟩
  exact ⟨t, τ, ht, ht', Equiv.ofBijective e ⟨hinj, hsurj⟩, he⟩

end FourierGaps.Line
