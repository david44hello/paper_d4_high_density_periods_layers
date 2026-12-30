-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm
public import D4GaussianOptimality.Proofs.LatticeD4

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

theorem signed_aut (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∃ e : L ≃+ L, (∀ v, ‖(e v).val‖ = ‖v.val‖) ∧
      (∀ v i, (e v).val i = s i * v.val (σ i)) := by
  let signedMap (τ : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ)
      (ht : ∀ i, t i = 1 ∨ t i = -1) (v : L) : L :=
    ⟨WithLp.toLp 2 (fun i => t i * v.val (τ i)),
      signedPerm_mem_D4 τ t ht v.val v.property⟩
  have hmul (i : Fin 4) (r : ℝ) : s i * (s i * r) = r := by
    rcases hs i with h | h <;> simp [h]
  let e : L ≃+ L :=
    { toFun := signedMap σ s hs
      invFun := signedMap σ.symm (fun i => s (σ.symm i)) (fun i => hs (σ.symm i))
      left_inv := by
        intro v
        apply Subtype.ext
        ext i
        change s (σ.symm i) * (s (σ.symm i) * v.val (σ (σ.symm i))) = v.val i
        rw [σ.apply_symm_apply, hmul]
      right_inv := by
        intro v
        apply Subtype.ext
        ext i
        change s i * (s (σ.symm (σ i)) * v.val (σ.symm (σ i))) = v.val i
        rw [σ.symm_apply_apply, hmul]
      map_add' := by
        intro v w
        apply Subtype.ext
        ext i
        exact mul_add (s i) (v.val (σ i)) (w.val (σ i)) }
  have hcoord (v : L) (i : Fin 4) : (e v).val i = s i * v.val (σ i) := rfl
  refine ⟨e, ?_, hcoord⟩
  intro v
  have hsq (i : Fin 4) : ‖(e v).val i‖ ^ 2 = ‖v.val (σ i)‖ ^ 2 := by
    rw [hcoord]
    rcases hs i with h | h <;> simp [h]
  have hnorm : ‖(e v).val‖ ^ 2 = ‖v.val‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [hsq]
    exact Equiv.sum_comp σ (fun i => ‖v.val i‖ ^ 2)
  rw [← Real.sqrt_sq (norm_nonneg (e v).val), hnorm,
    Real.sqrt_sq (norm_nonneg v.val)]

theorem root_coord_sq (v : E4) (hv : v ∈ D4Roots) (i : Fin 4) :
    v i ^ 2 = if v i ≠ 0 then 1 else 0 := by
  rw [← coe_d4Shell_one_eq_D4Roots] at hv
  simp only [Finset.mem_coe, d4Shell, Finset.mem_image, Finset.mem_filter,
    d4IntBox, Fintype.mem_piFinset, Finset.mem_Icc] at hv
  obtain ⟨z, ⟨⟨hz, _⟩, _⟩, rfl⟩ := hv
  have hi : -1 ≤ z i ∧ z i ≤ 1 := by simpa using hz i
  have hcases : z i = -1 ∨ z i = 0 ∨ z i = 1 := by omega
  change (z i : ℝ) ^ 2 = if (z i : ℝ) ≠ 0 then 1 else 0
  rcases hcases with h | h | h <;> norm_num [h]

theorem root_sq_pair (v : E4) (hv : v ∈ D4Roots) :
    ∃ a b : Fin 4, a ≠ b ∧ ∀ i : Fin 4,
      v i ^ 2 = if i = a ∨ i = b then 1 else 0 := by
  let S : Finset (Fin 4) := Finset.univ.filter fun i => v i ≠ 0
  have hcard : S.card = 2 := by
    have hnorm : ‖v‖ ^ 2 = 2 := hv.2
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp only [Real.norm_eq_abs, sq_abs, root_coord_sq v hv] at hnorm
    rw [Finset.sum_boole] at hnorm
    have hc : (S.card : ℝ) = 2 := hnorm
    exact_mod_cast hc
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hcard
  refine ⟨a, b, hab, ?_⟩
  intro i
  have hmem : i ∈ S ↔ i = a ∨ i = b := by
    rw [hS, Finset.mem_insert, Finset.mem_singleton]
  have hi : v i ≠ 0 ↔ i = a ∨ i = b := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  simp only [root_coord_sq v hv i, hi]

private theorem pair_perm (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin 4), σ a = c ∧ σ b = d := by
  let τ : Equiv.Perm (Fin 4) := Equiv.swap a c
  have ha : τ a = c := by simp [τ]
  have hne : c ≠ τ b := fun h => hab (τ.injective (ha.trans h))
  refine ⟨τ.trans (Equiv.swap (τ b) d), ?_, ?_⟩
  · change Equiv.swap (τ b) d (τ a) = c
    rw [ha, Equiv.swap_apply_of_ne_of_ne hne hcd]
  · change Equiv.swap (τ b) d (τ b) = d
    rw [Equiv.swap_apply_left]

theorem root_transitive (x y : L) (hx : x.val ∈ D4Roots) (hy : y.val ∈ D4Roots) :
    ∃ e : L ≃+ L, (∀ v, ‖(e v).val‖ = ‖v.val‖) ∧ e x = y := by
  obtain ⟨a, b, hab, hx2⟩ := root_sq_pair x.val hx
  obtain ⟨c, d, hcd, hy2⟩ := root_sq_pair y.val hy
  obtain ⟨σ, hca, hdb⟩ := pair_perm c d a b hcd hab
  have hsq (i : Fin 4) : x.val (σ i) ^ 2 = y.val i ^ 2 := by
    rw [hx2 (σ i), hy2 i, ← hca, ← hdb]
    simp only [σ.injective.eq_iff]
  have hsign (i : Fin 4) :
      ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ t * x.val (σ i) = y.val i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i) with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, h, neg_neg]⟩
  choose s hs using hsign
  obtain ⟨e, he, hcoord⟩ := signed_aut σ s (fun i => (hs i).1)
  refine ⟨e, he, ?_⟩
  apply Subtype.ext
  ext i
  exact (hcoord x i).trans (hs i).2

end FourierGaps
