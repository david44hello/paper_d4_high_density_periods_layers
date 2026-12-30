-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CrossTail
public import FourierGaps.Dilation
public import FourierGaps.Rectangular

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

/-- For a fixed pair of labels, only the zero shift can contribute
the prescribed displacement outside the Gaussian tail. -/
private theorem packed_pair_le (a g B : ℝ) (x y z : E4)
    (v : (Fin 4 → ℤ) → E4) (hv : v 0 = 0)
    (hs : Summable (fun m : Fin 4 → ℤ => gaussian a (x - y + v m)))
    (hsep : ∀ m : Fin 4 → ℤ,
      g ≤ ‖x - y + v m‖ ∨ (m = 0 ∧ x - y = z))
    (htail : ∀ A : Set (Fin 4 → ℤ),
      (∀ m ∈ A, g ≤ ‖x - y + v m‖) →
      (∑' m : A, gaussian a (x - y + v m.val)) ≤ B) :
    (∑' m : Fin 4 → ℤ, gaussian a (x - y + v m)) ≤
      gaussian a z + B := by
  let f : (Fin 4 → ℤ) → ℝ := fun m => gaussian a (x - y + v m)
  change Summable f at hs
  change (∑' m, f m) ≤ gaussian a z + B
  by_cases hxy : x - y = z
  · let A : Set (Fin 4 → ℤ) := {m | m ≠ 0}
    have hA (m : Fin 4 → ℤ) (hm : m ∈ A) :
        g ≤ ‖x - y + v m‖ := by
      change m ≠ 0 at hm
      exact (hsep m).resolve_right (fun h => hm h.1)
    have ht : (∑' m : A, f m.val) ≤ B := htail A hA
    have hf0 : f 0 = gaussian a z := by
      dsimp only [f]
      rw [hv, add_zero, hxy]
    have hsplit : (∑' m, f m) = f 0 + ∑' m : A, f m.val := by
      rw [hs.tsum_eq_add_tsum_ite 0, tsum_subtype A f]
      apply congrArg (fun t : ℝ => f 0 + t)
      refine tsum_congr fun m => ?_
      by_cases hm : m = 0
      · subst m
        simp [A, Set.indicator]
      · simp [A, Set.indicator, hm]
    rw [hsplit, hf0]
    exact add_le_add le_rfl ht
  · have ht :
        (∑' m : (Set.univ : Set (Fin 4 → ℤ)), f m.val) ≤ B := by
      refine htail Set.univ ?_
      intro m _
      exact (hsep m).resolve_right (fun h => hxy h.2)
    rw [tsum_subtype Set.univ f, Set.indicator_univ] at ht
    have hz : 0 ≤ gaussian a z := Real.exp_nonneg _
    exact ht.trans (le_add_of_nonneg_left hz)

/-- Expand a complete Gaussian row by motif labels and period shifts.
Each individual sum over shifts is summable. -/
private theorem packed_row_expand {I : Type} [Fintype I]
    (Y : Config) (P : Presentation Y) (e : I ≃ Fin P.size)
    (a : ℝ) (ha : 0 < a) (y : E4) :
    (∑' u : Y.Site, gaussian a (Y.pos u - y)) =
      (∑ i : I, ∑' m : Fin 4 → ℤ,
        gaussian a (P.motif (e i) - y + latticeShift P.basis m)) ∧
    (∀ i : I, Summable (fun m : Fin 4 → ℤ =>
      gaussian a (P.motif (e i) - y + latticeShift P.basis m))) := by
  let F : Y.Site → ℝ := fun u => gaussian a (Y.pos u - y)
  let f : Fin P.size × (Fin 4 → ℤ) → ℝ :=
    fun q => gaussian a (P.motif q.1 - y + latticeShift P.basis q.2)
  have hF : Summable F :=
    summable_row P (gaussianSchwartz a ha) (g := gaussian a)
      (gaussianSchwartz_apply a ha) y
  have he (q : Fin P.size × (Fin 4 → ℤ)) : F (P.label q) = f q := by
    rcases q with ⟨i, m⟩
    change gaussian a (Y.pos (P.label (i, m)) - y) =
      gaussian a (P.motif i - y + latticeShift P.basis m)
    rw [P.sites i m, sub_add_eq_add_sub]
  have hf : Summable f := by
    rw [← P.label.summable_iff] at hF
    exact hF.congr he
  have hnn (q : Fin P.size × (Fin 4 → ℤ)) : 0 ≤ f q :=
    Real.exp_nonneg _
  have hs := ((summable_prod_of_nonneg hnn).mp hf).1
  refine ⟨?_, fun i => hs (e i)⟩
  calc
    (∑' u : Y.Site, F u) =
        ∑' q : Fin P.size × (Fin 4 → ℤ), F (P.label q) :=
      (P.label.tsum_eq F).symm
    _ = ∑' q, f q := tsum_congr he
    _ = ∑' k : Fin P.size, ∑' m : Fin 4 → ℤ, f (k, m) :=
      hf.tsum_prod
    _ = ∑ k : Fin P.size, ∑' m : Fin 4 → ℤ, f (k, m) := by
      rw [tsum_fintype]
    _ = ∑ i : I, ∑' m : Fin 4 → ℤ, f (e i, m) :=
      (e.sum_comp (fun k : Fin P.size =>
        ∑' m : Fin 4 → ℤ, f (k, m))).symm

/-- Including the diagonal in the finite labelled pair sum adds
exactly one to the normalized energy of a nonempty window. -/
private theorem packed_diagonal (X : Config) (a r : ℝ)
    (hn : 0 < (X.window r).card) :
    ((X.window r).card : ℝ)⁻¹ *
        (∑ i : ↥(X.window r), ∑ j : ↥(X.window r),
          gaussian a (X.pos i.val - X.pos j.val)) =
      X.finiteEnergy a r + 1 := by
  let s : Finset X.Site := X.window r
  let F : X.Site → X.Site → ℝ :=
    fun v w => gaussian a (X.pos w - X.pos v)
  have hc : 0 < (s.card : ℝ) := by
    exact_mod_cast hn
  have hdouble : (∑ i : ↥s, ∑ j : ↥s, F j.val i.val) =
      ∑ v ∈ s, ∑ w ∈ s, F v w := by
    rw [Finset.sum_comm]
    calc
      (∑ v : ↥s, ∑ w : ↥s, F v.val w.val) =
          ∑ v : ↥s, ∑ w ∈ s, F v.val w := by
        refine Finset.sum_congr rfl fun v _ => ?_
        exact Finset.sum_attach s (F v.val)
      _ = ∑ v ∈ s, ∑ w ∈ s, F v w :=
        Finset.sum_attach s (fun v => ∑ w ∈ s, F v w)
  have heq : (∑ v ∈ s, ∑ w ∈ s, F v w) =
      ∑ v ∈ s, ((∑ w ∈ s.erase v, F v w) + 1) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hone : F v v = 1 := by
      simp [F, gaussian]
    rw [← Finset.add_sum_erase s (F v) hv, hone, add_comm]
  change (s.card : ℝ)⁻¹ *
      (∑ i : ↥s, ∑ j : ↥s, F j.val i.val) =
    (s.card : ℝ)⁻¹ *
      (∑ v ∈ s, ∑ w ∈ s.erase v, F v w) + 1
  rw [hdouble, heq, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hc.ne']

theorem packed_rows (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : Config) (P : Presentation Y) (r d g : ℝ)
      (L : Fin 4 → ℝ) (e : ↥(X.window r) ≃ Fin P.size),
      0 < (X.window r).card → 0 < d → 0 ≤ g →
      P.basis = rectBasis L → (∀ k, 1 ≤ L k) →
      (∀ i k, 0 ≤ P.motif i k ∧ P.motif i k ≤ L k) →
      (∀ i j : ↥(X.window r), ∀ m : Fin 4 → ℤ,
        g ≤ ‖P.motif (e i) - P.motif (e j) + latticeShift (rectBasis L) m‖ ∨
        (m = 0 ∧ P.motif (e i) - P.motif (e j) = d • (X.pos i.val - X.pos j.val))) →
      P.rows (gaussian a) ≤ max 1 (d ^ 4)⁻¹ * (X.finiteEnergy a r + 1) +
        ((X.window r).card : ℝ) * (C * Real.exp (-a * g ^ 2 / 2)) := by
  obtain ⟨C, hC, htail⟩ := image_tail a ha
  refine ⟨C, hC, ?_⟩
  intro X Y P r d g L e hn hd hg hb hL hm hsep
  let p : ↥(X.window r) → E4 := fun i => X.pos i.val
  let T : ℝ := C * Real.exp (-a * g ^ 2 / 2)
  let N : ℝ := ((X.window r).card : ℝ)
  let F : Fin P.size → ℝ :=
    fun k => ∑' u : Y.Site, gaussian a (Y.pos u - P.motif k)
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast hn
  have hsize : P.size = (X.window r).card := by
    simpa using Fintype.card_congr e.symm
  have hsizeN : (P.size : ℝ) = N := by
    dsimp only [N]
    rw [hsize]
  have hcard : (Finset.univ : Finset ↥(X.window r)).card =
      (X.window r).card := by
    simp
  have hv0 : latticeShift (rectBasis L) 0 = 0 := by
    simp [latticeShift]
  have hrow (j : ↥(X.window r)) :
      F (e j) ≤ ∑ i : ↥(X.window r),
        (gaussian a (d • (p i - p j)) + T) := by
    obtain ⟨he, hs⟩ := packed_row_expand Y P e a ha (P.motif (e j))
    rw [hb] at he hs
    refine le_trans (le_of_eq he) ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine packed_pair_le a g T (P.motif (e i)) (P.motif (e j))
      (d • (p i - p j)) (latticeShift (rectBasis L)) hv0
      (hs i) (hsep i j) ?_
    intro A hA
    exact htail L (latticeShift (rectBasis L)) g
      (P.motif (e i)) (P.motif (e j)) A (rect_shift L) hL hg
      (hm (e i)) (hm (e j)) hA
  have hsum : (∑ j : ↥(X.window r), F (e j)) ≤
      max 1 (d ^ 4)⁻¹ * (∑ i, ∑ j, gaussian a (p i - p j)) +
        N * (N * T) := by
    calc
      (∑ j : ↥(X.window r), F (e j)) ≤
          ∑ j : ↥(X.window r), ∑ i : ↥(X.window r),
            (gaussian a (d • (p i - p j)) + T) :=
        Finset.sum_le_sum fun j _ => hrow j
      _ = (∑ i, ∑ j, gaussian a (d • (p i - p j))) +
          N * (N * T) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, hcard, N]
      _ ≤ max 1 (d ^ 4)⁻¹ * (∑ i, ∑ j, gaussian a (p i - p j)) +
          N * (N * T) :=
        add_le_add (finite_dilation_max p ha hd) le_rfl
  have hdiag : N⁻¹ * (∑ i, ∑ j, gaussian a (p i - p j)) =
      X.finiteEnergy a r + 1 :=
    packed_diagonal X a r hn
  change (P.size : ℝ)⁻¹ * (∑ k : Fin P.size, F k) ≤
    max 1 (d ^ 4)⁻¹ * (X.finiteEnergy a r + 1) + N * T
  rw [hsizeN, ← e.sum_comp F]
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)).trans ?_
  rw [mul_add, mul_left_comm N⁻¹ (max 1 (d ^ 4)⁻¹), hdiag,
    ← mul_assoc N⁻¹ N, inv_mul_cancel₀ hN.ne', one_mul]

end FourierGaps
