-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical Matrix

private theorem parity_basis_weights
    (L : Parity4 →ₗ[ZMod 2] ZMod 2) (h : ∃ m, L (parity m) = 1) :
    ∃ (a : Indices4) (j : Fin 4), a j = 1 ∧
      ∀ m : Indices4, L (parity m) = 0 ↔ (2 : ℤ) ∣ ∑ i, m i * a i := by
  let e : Fin 4 → Parity4 := fun i k => if i = k then 1 else 0
  let a : Indices4 := fun i => ((L (e i)).val : ℤ)
  have ha (i : Fin 4) : (a i : ZMod 2) = L (e i) := by
    simp [a]
  have hL (m : Indices4) :
      L (parity m) = 0 ↔ (2 : ℤ) ∣ ∑ i, m i * a i := by
    have hm : parity m = ∑ i, (m i : ZMod 2) • e i := by
      funext k
      simp [parity, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
    have he : L (parity m) = ((∑ i, m i * a i : ℤ) : ZMod 2) := by
      rw [hm, map_sum]
      simp only [map_smul, smul_eq_mul, Int.cast_sum, Int.cast_mul, ha]
    simp only [he, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat]
  have hj : ∃ j : Fin 4, a j = 1 := by
    by_contra! hn
    have hz (i : Fin 4) : a i = 0 := by
      have hi := hn i
      have hlt := ZMod.val_lt (L (e i))
      dsimp only [a] at hi ⊢
      omega
    obtain ⟨m, hm⟩ := h
    have hzero : L (parity m) = 0 := (hL m).2 (by simp [hz])
    exact one_ne_zero (hm.symm.trans hzero)
  obtain ⟨j, hj⟩ := hj
  exact ⟨a, j, hj, hL⟩

private theorem parity_basis_volume (b : Basis4) (a : Indices4)
    (j : Fin 4) (hj : a j = 1) :
    vol4 (fun i => b i + (a i : ℝ) • b j) = 2 * vol4 b := by
  let d : Basis4 := fun i => b i + (a i : ℝ) • b j
  let c (s : Finset (Fin 4)) : Basis4 :=
    fun i => if i ∈ s then d i else b i
  -- Modify the columns other than j by integral shears.
  have hc (s : Finset (Fin 4)) : j ∉ s → vol4 (c s) = vol4 b := by
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [c]
    | @insert i s hi ih =>
      intro h
      have hji : j ≠ i ∧ j ∉ s := by
        simpa only [Finset.mem_insert, not_or] using h
      have he : c (insert i s) = move4 (c s) i j (a i) := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [move4, c, d, hi, hji.2]
        · simp [move4, c, hk]
      rw [he, (move4_same (c s) hji.1.symm (a i)).1, ih hji.2]
  -- The remaining column is twice its original value.
  let s : Finset (Fin 4) := Finset.univ.erase j
  have hjs : j ∉ s := by simp [s]
  have hdj : d j = (2 : ℝ) • c s j := by
    simp [d, c, hjs, hj, two_smul]
  let A := latticeMatrix (c s)
  let v : Fin 4 → ℝ := fun k => c s j k
  have ha : A.updateCol j v = A := by
    ext k i
    by_cases hi : i = j
    · subst i
      simp only [Matrix.updateCol_self, v, A, latticeMatrix, Matrix.of_apply]
    · rw [Matrix.updateCol_ne hi]
  have he : latticeMatrix d = A.updateCol j ((2 : ℝ) • v) := by
    ext k i
    by_cases hi : i = j
    · subst i
      rw [Matrix.updateCol_self]
      simp only [latticeMatrix, Matrix.of_apply, hdj, PiLp.smul_apply,
        Pi.smul_apply, v]
    · rw [Matrix.updateCol_ne hi]
      simp [A, latticeMatrix, c, s, hi]
  have hdet : (latticeMatrix d).det = 2 * (A.updateCol j v).det := by
    rw [he]
    exact Matrix.det_updateCol_smul A j (2 : ℝ) v
  change |(latticeMatrix d).det| = 2 * vol4 b
  rw [hdet, ha, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact congrArg (fun t : ℝ => 2 * t) (hc s hjs)

theorem parity_basis {b : Basis4} (hi : LinearIndependent ℝ b)
    (L : Parity4 →ₗ[ZMod 2] ZMod 2) (h : ∃ m, L (parity m) = 1) :
    ∃ d : Basis4, LinearIndependent ℝ d ∧ vol4 d = 2 * vol4 b ∧
      ∀ x, x ∈ orbit4 d ↔ ∃ m, L (parity m) = 0 ∧ latticeShift b m = x := by
  obtain ⟨a, j, hj, hL⟩ := parity_basis_weights L h
  let d : Basis4 := fun i => b i + (a i : ℝ) • b j
  have hv : vol4 d = 2 * vol4 b := parity_basis_volume b a j hj
  have hind : LinearIndependent ℝ d := by
    have hd : (latticeMatrix d).det ≠ 0 := by
      apply abs_pos.mp
      change 0 < vol4 d
      rw [hv]
      exact mul_pos (by norm_num) (abs_pos.mpr (latticeMatrix_det_ne_zero b hi))
    let T : E4 ≃L[ℝ] E4 := latticeMatrixEquiv (latticeMatrix d) hd.isUnit
    apply Fintype.linearIndependent_iff.mpr
    intro u hu i
    have hz : WithLp.toLp 2 u = (0 : E4) := by
      apply T.injective
      rw [map_zero]
      change (latticeMatrix d).toEuclideanLin (WithLp.toLp 2 u) = 0
      rw [latticeMatrix_apply d (WithLp.toLp 2 u)]
      exact hu
    exact congrArg (fun x : E4 => x i) hz
  let w (n : Indices4) : ℤ := ∑ i, n i * a i
  let bump (n : Indices4) (z : ℤ) : Indices4 :=
    fun i => n i + (if i = j then z else 0)
  have hw (n : Indices4) (z : ℤ) : w (bump n z) = w n + z := by
    have hterm (i : Fin 4) :
        bump n z i * a i = n i * a i + (if i = j then z else 0) := by
      by_cases hij : i = j <;> simp [bump, hij, hj]
    simp only [w, hterm, Finset.sum_add_distrib]
    simp
  have hshift (n : Indices4) (z : ℤ) :
      latticeShift b (bump n z) = latticeShift b n + (z : ℝ) • b j := by
    have hterm (i : Fin 4) :
        (bump n z i : ℝ) • b i =
          (n i : ℝ) • b i + (if i = j then (z : ℝ) • b j else 0) := by
      by_cases hij : i = j <;> simp [bump, hij, add_smul]
    simp only [latticeShift, hterm, Finset.sum_add_distrib]
    simp
  have hd (n : Indices4) :
      latticeShift d n = latticeShift b (bump n (w n)) := by
    rw [hshift]
    simp only [latticeShift, d, smul_add, Finset.sum_add_distrib, w,
      Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  refine ⟨d, hind, hv, fun x => ?_⟩
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨bump n (w n), (hL (bump n (w n))).2 ?_, (hd n).symm⟩
    change (2 : ℤ) ∣ w (bump n (w n))
    exact ⟨w n, by rw [hw, two_mul]⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨k, hk⟩ := (hL m).1 hm
    change w m = 2 * k at hk
    refine ⟨bump m (-k), ?_⟩
    rw [hd, hw, hk, show 2 * k + -k = k by ring]
    apply congrArg (latticeShift b)
    funext i
    by_cases hij : i = j <;> simp [bump, hij, add_assoc]

end FourierGaps
