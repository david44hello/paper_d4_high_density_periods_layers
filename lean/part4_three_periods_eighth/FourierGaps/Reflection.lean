-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4GaussianOptimality.Proofs.LatticeD4

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

/-- One weighted evaluation of the parallelogram defect. -/
structure ReflectionTerm where
  w : E4
  u : E4
  weight : ℝ

/-- Both arguments belong to the lattice and lie in the prescribed ball. -/
def ReflectionTerm.Valid (t : ReflectionTerm) (R : ℝ) : Prop :=
  t.w ∈ D4 ∧ t.u ∈ D4 ∧
  ‖t.w‖ ≤ R ∧ ‖t.u‖ ≤ R ∧ 0 < t.weight

/-- The weighted sum of the parallelogram defects. -/
def reflectionSum (L : List ReflectionTerm) (P : E4 → E4 → ℝ) : ℝ :=
  (L.map (fun t => t.weight * P t.w t.u)).sum

/-- Total weight of a reflection expansion. -/
def reflectionWeight (L : List ReflectionTerm) : ℝ :=
  (L.map ReflectionTerm.weight).sum

/-- Invariance under signed coordinate permutations on the lattice. -/
def D4SignedInvariant (z : E4 → ℝ) : Prop :=
  ∀ (v : E4), v ∈ D4 →
    ∀ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ),
      (∀ i : Fin 4, s i = 1 ∨ s i = -1) →
      z (WithLp.toLp 2 (fun i => s i * v (σ i))) = z v

/-- The exact parallelogram identity with defect P. -/
def D4Parallelogram (z : E4 → ℝ) (P : E4 → E4 → ℝ) : Prop :=
  ∀ (w u : E4), w ∈ D4 → u ∈ D4 →
    z (w + u) + z (w - u) = 2 * z w + 2 * z u - P w u

/-- The geometric bounds and universal identity of the reflection expansion.
The same list works for every admissible function and defect. -/
structure ReflectionFormula (v : E4) (m : ℕ) (L : List ReflectionTerm) : Prop where
  valid : ∀ t ∈ L, t.Valid ‖v‖
  length_le : L.length ≤ m
  weight_le : reflectionWeight L ≤ (m : ℝ) / 2
  small : m ≤ 1 → L = []
  identity :
    ∀ (z : E4 → ℝ) (P : E4 → E4 → ℝ) (zRoot : ℝ),
      z 0 = 0 →
      (∀ r ∈ D4Roots, z r = zRoot) →
      D4SignedInvariant z →
      D4Parallelogram z P →
      z v = (m : ℝ) * zRoot - reflectionSum L P

private theorem reflection_valid_mono (t : ReflectionTerm) (R S : ℝ)
    (ht : t.Valid R) (hRS : R ≤ S) : t.Valid S := by
  rcases ht with ⟨hw, hu, hwR, huR, ha⟩
  exact ⟨hw, hu, hwR.trans hRS, huR.trans hRS, ha⟩

private theorem reflection_norm_le (x y : E4) (h : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2) :
    ‖x‖ ≤ ‖y‖ := by
  simpa only [Real.sqrt_sq (norm_nonneg y)] using Real.le_sqrt_of_sq_le h

private def rayPoint (r : E4) (n : ℕ) : E4 :=
  (n : ℝ) • r

private theorem rayPoint_mem (r : E4) (hr : r ∈ D4) (n : ℕ) :
    rayPoint r n ∈ D4 := by
  rcases hr with ⟨x, hx, he⟩
  refine ⟨fun i => (n : ℤ) * x i, ?_, ?_⟩
  · intro i
    simp only [rayPoint, PiLp.smul_apply, smul_eq_mul, hx i,
      Int.cast_mul, Int.cast_natCast]
  · rw [← Finset.mul_sum]
    exact he.mul_left (n : ℤ)

private theorem rayPoint_succ (r : E4) (n : ℕ) :
    rayPoint r (n + 1) = rayPoint r n + r := by
  simp only [rayPoint, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

private theorem rayPoint_norm (r : E4) (n : ℕ) :
    ‖rayPoint r n‖ = (n : ℝ) * ‖r‖ := by
  rw [rayPoint, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)]

private theorem rayPoint_norm_mono (r : E4) (i j : ℕ) (hij : i ≤ j) :
    ‖rayPoint r i‖ ≤ ‖rayPoint r j‖ := by
  rw [rayPoint_norm, rayPoint_norm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (norm_nonneg r)

private theorem reflection_neg_root (r : E4) (hr : r ∈ D4Roots) :
    -r ∈ D4Roots := by
  refine ⟨?_, by rw [norm_neg, hr.2]⟩
  rcases hr.1 with ⟨x, hx, ⟨k, hk⟩⟩
  refine ⟨fun i => -x i, ?_, ⟨-k, ?_⟩⟩
  · intro i
    simp [hx i]
  · rw [Finset.sum_neg_distrib, hk]
    ring

/-- Absorb the sign of the nonzero integer into the root. -/
private theorem reflection_orient (r : E4) (hr : r ∈ D4Roots)
    (h : ℤ) (hh : h ≠ 0) :
    ∃ (q : E4) (k : ℕ), q ∈ D4Roots ∧
      (h : ℝ) • r = rayPoint q (k + 1) := by
  by_cases hp : 0 < h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, h = ((k + 1 : ℕ) : ℤ) :=
      ⟨h.toNat - 1, by omega⟩
    refine ⟨r, k, hr, ?_⟩
    simp [hk, rayPoint]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, h = -((k + 1 : ℕ) : ℤ) :=
      ⟨(-h).toNat - 1, by omega⟩
    refine ⟨-r, k, reflection_neg_root r hr, ?_⟩
    rw [hk, Int.cast_neg, Int.cast_natCast, neg_smul, rayPoint, smul_neg]

/-- For a = 1 the arguments are (jr,r), in descending order from j = k
to j = 1, with respective weights 1 through k. -/
private def rayTerms (r : E4) : ℕ → ℝ → List ReflectionTerm
  | 0, _ => []
  | k + 1, a =>
      ⟨rayPoint r (k + 1), r, a⟩ :: rayTerms r k (a + 1)

private theorem rayTerms_length (r : E4) (k : ℕ) (a : ℝ) :
    (rayTerms r k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp [rayTerms, ih]

private theorem rayTerms_weight (r : E4) (k : ℕ) (a : ℝ) :
    reflectionWeight (rayTerms r k a) =
      (k : ℝ) * a + (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k generalizing a with
  | zero =>
    simp [rayTerms, reflectionWeight]
  | succ k ih =>
    have hcons :
        reflectionWeight (rayTerms r (k + 1) a) =
          a + reflectionWeight (rayTerms r k (a + 1)) := by
      simp [rayTerms, reflectionWeight]
    rw [hcons, ih (a + 1)]
    push_cast
    ring

private theorem rayTerms_valid (r : E4) (hr : r ∈ D4)
    (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ∀ t ∈ rayTerms r k a, t.Valid ‖rayPoint r (k + 1)‖ := by
  induction k generalizing a with
  | zero =>
    simp [rayTerms]
  | succ k ih =>
    intro t ht
    have hle : ‖rayPoint r (k + 1)‖ ≤ ‖rayPoint r (k + 2)‖ :=
      rayPoint_norm_mono r (k + 1) (k + 2) (by omega)
    have hrle : ‖r‖ ≤ ‖rayPoint r (k + 2)‖ := by
      have h := rayPoint_norm_mono r 1 (k + 2) (by omega)
      rw [show rayPoint r 1 = r by simp [rayPoint]] at h
      exact h
    rw [rayTerms, List.mem_cons] at ht
    rcases ht with ht | ht
    · subst t
      exact ⟨rayPoint_mem r hr (k + 1), hr, hle, hrle, ha⟩
    · exact reflection_valid_mono t ‖rayPoint r (k + 1)‖
        ‖rayPoint r (k + 2)‖ (ih (a + 1) (by linarith) t ht) hle

/-- Telescoping form of the second-difference recurrence.
The parameter a carries the coefficient of the next defect. -/
private theorem rayTerms_identity (r : E4) (hr : r ∈ D4)
    (z : E4 → ℝ) (P : E4 → E4 → ℝ)
    (hz : z 0 = 0) (hp : D4Parallelogram z P)
    (k : ℕ) (a : ℝ) :
    a * z (rayPoint r (k + 1)) - (a - 1) * z (rayPoint r k) =
      (a * ((k : ℝ) + 1) ^ 2 - (a - 1) * (k : ℝ) ^ 2) * z r -
        reflectionSum (rayTerms r k a) P := by
  induction k generalizing a with
  | zero =>
    simp [rayPoint, rayTerms, reflectionSum, hz]
  | succ k ih =>
    have hstep := hp (rayPoint r (k + 1)) r
      (rayPoint_mem r hr (k + 1)) hr
    have hsub : rayPoint r (k + 1) - r = rayPoint r k := by
      rw [rayPoint_succ r k, add_sub_cancel_right]
    rw [← rayPoint_succ r (k + 1), hsub] at hstep
    have hcons :
        reflectionSum (rayTerms r (k + 1) a) P =
          a * P (rayPoint r (k + 1)) r +
            reflectionSum (rayTerms r k (a + 1)) P := by
      simp [rayTerms, reflectionSum]
    have hprev := ih (a + 1)
    rw [hcons]
    push_cast
    linear_combination hprev + a * hstep

/-- The exact expansion along a positive integral multiple of a root. -/
private theorem reflection_ray (r : E4) (hr : r ∈ D4)
    (z : E4 → ℝ) (P : E4 → E4 → ℝ)
    (hz : z 0 = 0) (hp : D4Parallelogram z P) (k : ℕ) :
    z (rayPoint r (k + 1)) =
      ((k : ℝ) + 1) ^ 2 * z r - reflectionSum (rayTerms r k 1) P := by
  simpa only [one_mul, sub_self, zero_mul, sub_zero] using
    rayTerms_identity r hr z P hz hp k 1

/-- A reflection splits off a positive integral multiple of a root.
The reflected point has the same value for every signed-permutation
invariant function. -/
private theorem reflection_step (v : E4) (hv : v ∈ D4) (hv0 : v ≠ 0) :
    ∃ (w r : E4) (k : ℕ),
      w ∈ D4 ∧ r ∈ D4Roots ∧
      w + rayPoint r (k + 1) = v ∧
      ‖v‖ ^ 2 = ‖w‖ ^ 2 + ‖rayPoint r (k + 1)‖ ^ 2 ∧
      ∀ z : E4 → ℝ, D4SignedInvariant z →
        z (w - rayPoint r (k + 1)) = z v := by
  obtain ⟨r, hr, h, hh, _, hw, horth, σ, s, hs, hcoord⟩ :=
    d4_root_reflection_step v hv hv0
  have hr' : r ∈ D4Roots := by
    have hmem := mem_d4Shell_iff.mp hr
    exact ⟨hmem.1, by simpa using hmem.2⟩
  obtain ⟨q, k, hq, hu⟩ := reflection_orient r hr' h hh
  let u : E4 := (h : ℝ) • r
  let w : E4 := v - u
  have hadd : w + u = v := sub_add_cancel v u
  have ho : ⟪w, u⟫_ℝ = 0 := by
    change ⟪v - (h : ℝ) • r, (h : ℝ) • r⟫_ℝ = 0
    rw [inner_smul_right, horth, mul_zero]
  have ho' : ⟪u, w⟫_ℝ = 0 := by
    rw [real_inner_comm, ho]
  refine ⟨w, q, k, hw, hq, ?_⟩
  rw [← hu]
  refine ⟨hadd, ?_, ?_⟩
  · calc
      ‖v‖ ^ 2 = ‖w + u‖ ^ 2 := by rw [hadd]
      _ = ‖w‖ ^ 2 + ‖u‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, inner_add_left,
          inner_add_right, ho, ho', add_zero, zero_add]
  · intro z hsym
    change z (w - u) = z v
    have hsub : w - u = v - (2 * h : ℝ) • r := by
      dsimp only [w, u]
      rw [two_mul, add_smul]
      abel
    have hperm :
        v - (2 * h : ℝ) • r =
          WithLp.toLp 2 (fun i => s i * v (σ i)) := by
      ext i
      exact hcoord i
    rw [hsub, hperm]
    exact hsym v hv σ s hs

/-- Section 3.3, equation (8), for the exact parallelogram identity.
For a reflection with root coefficient k + 1, the new terms have
total weight 1/2 + k(k+1)/2, at most (k+1)²/2. -/
theorem d4_reflection_on_shell (m : ℕ) :
    ∀ (v : E4), v ∈ D4 → ‖v‖ ^ 2 = 2 * (m : ℝ) →
      ∃ L : List ReflectionTerm, ReflectionFormula v m L := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v hv hnorm
    by_cases hsmall : m ≤ 1
    · refine ⟨[], ⟨?_, ?_, ?_, fun _ => rfl, ?_⟩⟩
      · simp
      · simp
      · simpa [reflectionWeight] using
          (show (0 : ℝ) ≤ (m : ℝ) / 2 by positivity)
      · intro z P zRoot hz hroot _ _
        rcases (show m = 0 ∨ m = 1 by omega) with hm | hm
        · subst m
          have hzero : ‖v‖ * ‖v‖ = 0 := by
            simpa only [sq, Nat.cast_zero, mul_zero] using hnorm
          have hv0 : v = 0 :=
            norm_eq_zero.mp ((mul_eq_zero.mp hzero).elim id id)
          simp [hv0, hz, reflectionSum]
        · subst m
          have hr : v ∈ D4Roots := ⟨hv, by simpa using hnorm⟩
          simp [hroot v hr, reflectionSum]
    have hv0 : v ≠ 0 := by
      intro he
      have hm : (1 : ℝ) < (m : ℝ) := by
        exact_mod_cast (show 1 < m by omega)
      rw [he, norm_zero] at hnorm
      linarith only [hm, hnorm]
    obtain ⟨w, r, k, hw, hr, hadd, hpyth, href⟩ :=
      reflection_step v hv hv0
    let u : E4 := rayPoint r (k + 1)
    have hu : u ∈ D4 := rayPoint_mem r hr.1 (k + 1)
    change w + u = v at hadd
    change ‖v‖ ^ 2 = ‖w‖ ^ 2 + ‖u‖ ^ 2 at hpyth
    have hu2 : ‖u‖ ^ 2 = 2 * ((k : ℝ) + 1) ^ 2 := by
      change ‖rayPoint r (k + 1)‖ ^ 2 = _
      rw [rayPoint_norm, mul_pow, hr.2]
      push_cast
      ring
    obtain ⟨d, hd⟩ := d4_norm_sq_even w hw
    have hsplit : (m : ℝ) = (d : ℝ) + ((k : ℝ) + 1) ^ 2 := by
      linarith only [hnorm, hpyth, hu2, hd]
    have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hdk : d + (k + 1) ≤ m := by
      have h : (d : ℝ) + ((k : ℝ) + 1) ≤ (m : ℝ) := by
        rw [hsplit]
        nlinarith only [hk, sq_nonneg (k : ℝ)]
      exact_mod_cast h
    have hlt : d < m := by omega
    have hwle : ‖w‖ ≤ ‖v‖ := by
      apply reflection_norm_le w v
      rw [hpyth]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hule : ‖u‖ ≤ ‖v‖ := by
      apply reflection_norm_le u v
      rw [hpyth]
      exact le_add_of_nonneg_left (sq_nonneg _)
    obtain ⟨L, hL⟩ := ih d hlt w hw hd
    let T : ReflectionTerm := ⟨w, u, 1 / 2⟩
    refine ⟨T :: (rayTerms r k 1 ++ L), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro t ht
      rw [List.mem_cons, List.mem_append] at ht
      rcases ht with ht | ht | ht
      · subst t
        exact ⟨hw, hu, hwle, hule, by norm_num [T]⟩
      · have ht' := rayTerms_valid r hr.1 k 1 (by norm_num) t ht
        exact reflection_valid_mono t ‖u‖ ‖v‖ ht' hule
      · exact reflection_valid_mono t ‖w‖ ‖v‖ (hL.valid t ht) hwle
    · rw [List.length_cons, List.length_append, rayTerms_length]
      have hlen := hL.length_le
      omega
    · have hweight :
          reflectionWeight (T :: (rayTerms r k 1 ++ L)) =
            1 / 2 + (reflectionWeight (rayTerms r k 1) +
              reflectionWeight L) := by
        simp [reflectionWeight, T, List.sum_append]
      rw [hweight, rayTerms_weight, hsplit]
      nlinarith only [hk, hL.weight_le]
    · exact fun h => (hsmall h).elim
    · intro z P zRoot hz hroot hsym hp
      have hpar := hp w u hw hu
      have hminus : z (w - u) = z v := href z hsym
      rw [hadd, hminus] at hpar
      have hzw := hL.identity z P zRoot hz hroot hsym hp
      have hzu :
          z u = ((k : ℝ) + 1) ^ 2 * zRoot -
            reflectionSum (rayTerms r k 1) P := by
        have h := reflection_ray r hr.1 z P hz hp k
        rw [hroot r hr] at h
        exact h
      have hsum :
          reflectionSum (T :: (rayTerms r k 1 ++ L)) P =
            (1 / 2) * P w u +
              (reflectionSum (rayTerms r k 1) P + reflectionSum L P) := by
        simp [reflectionSum, T, List.sum_append]
      rw [hsum, hsplit]
      linear_combination hpar / 2 + hzw + hzu

/-- A single finite list depending only on v gives the exact reflection
recursion for every admissible z, P and root value. Its length is at most
m, its total weight is at most m/2, and both arguments of every term have
norm at most ‖v‖. The list is empty for the origin and for roots. -/
theorem d4_reflection_recursion (v : E4) (hv : v ∈ D4) :
    ∃ L : List ReflectionTerm,
      ∀ m : ℕ, ‖v‖ ^ 2 = 2 * (m : ℝ) → ReflectionFormula v m L := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even v hv
  obtain ⟨L, hL⟩ := d4_reflection_on_shell m v hv hm
  refine ⟨L, ?_⟩
  intro n hn
  have he : (n : ℝ) = (m : ℝ) := by
    linarith only [hm, hn]
  have hnm : n = m := by exact_mod_cast he
  subst n
  exact hL

end FourierGaps
