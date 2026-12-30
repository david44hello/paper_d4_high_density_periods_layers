-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Defs
public import FourierGaps.Applications

/-!
# Non-vacuity witnesses for ThreePeriodsSeven
Version 1.00. Verifies that the checkerboard `D₄` simultaneously satisfies
`PlanarBravaisPlanes` (for **K** Part II), `ThreePeriods` at the exact endpoint
`u = √7` (for Theorem 1), `HalfDensity`, `TranslationBounded`, and `UnitGap`.
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps Real
open scoped InnerProductSpace Matrix Classical

private def eVec (k : Fin 4) : E4 :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = k then (1 : ℝ) else 0)

private lemma eVec_apply (k i : Fin 4) : (eVec k) i = if i = k then 1 else 0 := rfl

private lemma eVec_inner (j k : Fin 4) : ⟪eVec j, eVec k⟫_ℝ = if j = k then 1 else 0 := by
  rw [PiLp.inner_apply]
  simp only [eVec, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four]
  fin_cases j <;> fin_cases k <;> norm_num

private lemma intVec_inner (u v : Fin 4 → ℤ) :
    ⟪intVec u, intVec v⟫_ℝ = ∑ i : Fin 4, (u i : ℝ) * (v i : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [intVec, RCLike.inner_apply, conj_trivial, mul_comm]

/-- `checkerboard` (`D₄`) satisfies `PlanarBravaisPlanes` with indexing lattice `ℤ e₀ ⊕ ℤ e₁`
of covolume `1` and planar Bravais fibers `{(m₀, m₁, k₀, k₁) : k₀ + k₁ ≡ m₀ + m₁ (mod 2)}`. -/
theorem checkerboard_planarBravais : PlanarBravaisPlanes checkerboard := by
  let a : Frame2 := fun i => match i with | 0 => eVec 0 | 1 => eVec 1
  let f₀ : Frame2 := fun i => match i with | 0 => eVec 2 + eVec 3 | 1 => eVec 2 - eVec 3
  let S : Set (Fin 2 → ℤ) := Set.univ
  let par (m : Fin 2 → ℤ) : ℤ := if Even (m 0 + m 1) then 0 else 1
  let q : S → E4 := fun m => if Even (m.1 0 + m.1 1) then 0 else eVec 2
  let f : S → Frame2 := fun _ => f₀
  let toZ (m : S) (k : Fin 2 → ℤ) : Fin 4 → ℤ := fun i =>
    match i with
    | 0 => m.1 0
    | 1 => m.1 1
    | 2 => k 0 + k 1 + par m.1
    | 3 => k 0 - k 1
  have htoZ_even : ∀ (m : S) (k : Fin 2 → ℤ), Even (∑ i : Fin 4, toZ m k i) := by
    intro m k
    simp only [Fin.sum_univ_four, toZ, par]
    split_ifs with h
    · obtain ⟨t, ht⟩ := h
      exact ⟨t + k 0, by omega⟩
    · rw [Int.not_even_iff_odd] at h
      obtain ⟨t, ht⟩ := h
      exact ⟨t + 1 + k 0, by omega⟩
  let toD4 : (Σ _m : S, Fin 2 → ℤ) → D4 := fun ⟨m, k⟩ =>
    ⟨intVec (toZ m k), ⟨toZ m k, fun _ => rfl, htoZ_even m k⟩⟩
  let ofD4 : D4 → (Σ _m : S, Fin 2 → ℤ) := fun v =>
    let z : Fin 4 → ℤ := fun i => ⌊(v.1 i : ℝ)⌋
    let m : Fin 2 → ℤ := fun i => match i with | 0 => z 0 | 1 => z 1
    let r : ℤ := par m
    let k : Fin 2 → ℤ := fun i => match i with
      | 0 => (z 2 - r + z 3) / 2
      | 1 => (z 2 - r - z 3) / 2
    ⟨⟨m, trivial⟩, k⟩
  have h_left : Function.LeftInverse ofD4 toD4 := by
    rintro ⟨⟨m, hm⟩, k⟩
    have hz : ∀ i, ⌊(intVec (toZ ⟨m, hm⟩ k) i : ℝ)⌋ = toZ ⟨m, hm⟩ k i := fun i => by
      simp [intVec, Int.floor_intCast]
    have hm_eq : (fun i : Fin 2 => match i with | 0 => m 0 | 1 => m 1) = m := by
      funext l; fin_cases l <;> rfl
    apply Sigma.ext
    · apply Subtype.ext
      funext j
      fin_cases j <;> simp [ofD4, toD4, hz, toZ]
    · apply heq_of_eq
      funext j
      fin_cases j <;> simp [ofD4, toD4, hz, toZ, hm_eq] <;> omega
  have h_right : Function.RightInverse ofD4 toD4 := by
    rintro ⟨v, z, hzv, hze⟩
    apply Subtype.ext
    ext i
    have hsum : Even (z 0 + z 1 + z 2 + z 3) := by
      simpa [Fin.sum_univ_four, add_assoc] using hze
    let m0 : Fin 2 → ℤ := fun j => match j with | 0 => z 0 | 1 => z 1
    have hpar_eq : Even (z 2 - par m0 + z 3) := by
      simp only [par, m0]
      split_ifs with h
      · obtain ⟨t1, ht1⟩ := hsum; obtain ⟨t2, ht2⟩ := h
        exact ⟨t1 - t2, by omega⟩
      · rw [Int.not_even_iff_odd] at h
        obtain ⟨t1, ht1⟩ := hsum; obtain ⟨t2, ht2⟩ := h
        exact ⟨t1 - t2 - 1, by omega⟩
    obtain ⟨t, ht⟩ := hpar_eq
    have hdiv1 : (z 2 - par m0 + z 3) / 2 = t := by omega
    have hdiv2 : (z 2 - par m0 - z 3) / 2 = t - z 3 := by omega
    fin_cases i
    · simp [toD4, ofD4, intVec, toZ, hzv]
    · simp [toD4, ofD4, intVec, toZ, hzv]
    · simp only [toD4, ofD4, intVec, toZ, hzv, Int.floor_intCast]
      change (((z 2 - par m0 + z 3) / 2 + (z 2 - par m0 - z 3) / 2 + par m0 : ℤ) : ℝ) = (z 2 : ℝ)
      rw [hdiv1, hdiv2]; norm_cast; omega
    · simp only [toD4, ofD4, intVec, toZ, hzv, Int.floor_intCast]
      change (((z 2 - par m0 + z 3) / 2 - (z 2 - par m0 - z 3) / 2 : ℤ) : ℝ) = (z 3 : ℝ)
      rw [hdiv1, hdiv2]; norm_cast; omega
  let e : (Σ _m : S, Fin 2 → ℤ) ≃ checkerboard.Site :=
    ⟨toD4, ofD4, h_left, h_right⟩
  refine ⟨a, 0, S, q, f, e, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun (congrArg WithLp.ofLp hg) 0
    have h1 := congrFun (congrArg WithLp.ofLp hg) 1
    simp only [a, Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, eVec_apply] at h0 h1
    norm_num at h0 h1
    fin_cases i <;> dsimp <;> linarith
  · have hdet : Matrix.det (Matrix.of fun i j : Fin 2 => ⟪a i, a j⟫_ℝ) = 1 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, a, eVec_inner]
      norm_num
    rw [covol2, hdet, Real.sqrt_one]
  · intro m
    refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h2 := congrFun (congrArg WithLp.ofLp hg) 2
      have h3 := congrFun (congrArg WithLp.ofLp hg) 3
      simp only [f, f₀, Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
        Pi.zero_apply, eVec_apply] at h2 h3
      norm_num at h2 h3
      fin_cases i <;> dsimp <;> linarith
    · intro i
      dsimp only [q]
      split_ifs
      · simp
      · fin_cases i <;> simp [a, eVec_inner]
    · intro j i
      fin_cases j <;> fin_cases i <;>
        simp [f, f₀, a, inner_add_left, inner_sub_left, eVec_inner]
  · intro m k
    change (toD4 ⟨m, k⟩ : E4) = 0 + shift2 a m.1 + q m + shift2 (f m) k
    ext i
    simp only [toD4, intVec, toZ, par, shift2, a, q, f, f₀, Fin.sum_univ_two, zero_add,
      WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    split_ifs <;> fin_cases i <;>
      simp [eVec_apply] <;> ring

/-- `checkerboard` (`D₄`) has a primitive rank-3 sublattice orthogonal to `(2, 1, 1, 1) ∈ L*`
of exact covolume `2√7`, witnessing `ThreePeriods checkerboard (Real.sqrt 7)` at the closed
endpoint of Theorem 1. -/
theorem checkerboard_threePeriods_sqrt7 : ThreePeriods checkerboard (Real.sqrt 7) := by
  let bz : Fin 3 → Fin 4 → ℤ := fun i => match i with
    | 0 => fun j => match j with | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 0
    | 1 => fun j => match j with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1
    | 2 => fun j => match j with | 0 => 2 | 1 => -2 | 2 => -2 | 3 => 0
  let b : Frame := fun i => intVec (bz i)
  let p : ℤ → E4 := fun k => (k : ℝ) • intVec (fun j => match j with | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 0)
  let toZ (k : ℤ) (n : Fin 3 → ℤ) : Fin 4 → ℤ := fun i =>
    match i with
    | 0 => k + 2 * n 2
    | 1 => -k + n 0 - 2 * n 2
    | 2 => -n 0 + n 1 - 2 * n 2
    | 3 => -n 1
  have htoZ_even : ∀ (k : ℤ) (n : Fin 3 → ℤ), Even (∑ i : Fin 4, toZ k n i) := by
    intro k n
    simp only [Fin.sum_univ_four, toZ]
    exact ⟨-n 2, by ring⟩
  let toD4 : ℤ × (Fin 3 → ℤ) → D4 := fun ⟨k, n⟩ =>
    ⟨intVec (toZ k n), ⟨toZ k n, fun _ => rfl, htoZ_even k n⟩⟩
  let ofD4 : D4 → ℤ × (Fin 3 → ℤ) := fun v =>
    let z : Fin 4 → ℤ := fun i => ⌊(v.1 i : ℝ)⌋
    let k : ℤ := 2 * z 0 + z 1 + z 2 + z 3
    let n2 : ℤ := (z 0 - k) / 2
    let n1 : ℤ := -z 3
    let n0 : ℤ := z 1 + k + 2 * n2
    (k, fun j => match j with | 0 => n0 | 1 => n1 | 2 => n2)
  have h_left : Function.LeftInverse ofD4 toD4 := by
    rintro ⟨k, n⟩
    have hz : ∀ i, ⌊(intVec (toZ k n) i : ℝ)⌋ = toZ k n i := fun i => by
      simp [intVec, Int.floor_intCast]
    have hk : 2 * toZ k n 0 + toZ k n 1 + toZ k n 2 + toZ k n 3 = k := by
      simp [toZ]; ring
    apply Prod.ext
    · simp only [ofD4, toD4, hz]; exact hk
    · funext j
      fin_cases j
      · simp only [ofD4, toD4, hz, hk]
        change (-k + n 0 - 2 * n 2) + k + 2 * ((k + 2 * n 2 - k) / 2) = n 0; omega
      · simp only [ofD4, toD4, hz]
        change -(-n 1) = n 1; omega
      · simp only [ofD4, toD4, hz, hk]
        change (k + 2 * n 2 - k) / 2 = n 2; omega
  have h_right : Function.RightInverse ofD4 toD4 := by
    rintro ⟨v, z, hzv, hze⟩
    apply Subtype.ext
    ext i
    have hsum : Even (z 0 + z 1 + z 2 + z 3) := by
      simpa [Fin.sum_univ_four, add_assoc] using hze
    obtain ⟨t, ht⟩ := hsum
    have hdiv : (z 0 - (2 * z 0 + z 1 + z 2 + z 3)) / 2 = -t := by omega
    fin_cases i
    · simp only [toD4, ofD4, intVec, toZ, hzv, Int.floor_intCast]
      change ((2 * z 0 + z 1 + z 2 + z 3 + 2 * ((z 0 - (2 * z 0 + z 1 + z 2 + z 3)) / 2) : ℤ) : ℝ) = (z 0 : ℝ)
      rw [hdiv]; norm_cast; omega
    · simp only [toD4, ofD4, intVec, toZ, hzv, Int.floor_intCast]
      change ((-(2 * z 0 + z 1 + z 2 + z 3) + (z 1 + (2 * z 0 + z 1 + z 2 + z 3) + 2 * ((z 0 - (2 * z 0 + z 1 + z 2 + z 3)) / 2)) - 2 * ((z 0 - (2 * z 0 + z 1 + z 2 + z 3)) / 2) : ℤ) : ℝ) = (z 1 : ℝ)
      rw [hdiv]; norm_cast; omega
    · simp only [toD4, ofD4, intVec, toZ, hzv, Int.floor_intCast]
      change ((-(z 1 + (2 * z 0 + z 1 + z 2 + z 3) + 2 * ((z 0 - (2 * z 0 + z 1 + z 2 + z 3)) / 2)) + (-z 3) - 2 * ((z 0 - (2 * z 0 + z 1 + z 2 + z 3)) / 2) : ℤ) : ℝ) = (z 2 : ℝ)
      rw [hdiv]; norm_cast; omega
    · simp only [toD4, ofD4, intVec, toZ, hzv, Int.floor_intCast]
      change ((-(-z 3) : ℤ) : ℝ) = (z 3 : ℝ)
      norm_cast; omega
  let e : ℤ × (Fin 3 → ℤ) ≃ checkerboard.Site := ⟨toD4, ofD4, h_left, h_right⟩
  refine ⟨ℤ, p, b, e, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun (congrArg WithLp.ofLp hg) 0
    have h1 := congrFun (congrArg WithLp.ofLp hg) 1
    have h3 := congrFun (congrArg WithLp.ofLp hg) 3
    simp only [b, bz, intVec, Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at h0 h1 h3
    norm_num at h0 h1 h3
    fin_cases i <;> dsimp <;> linarith
  · have hdet : Matrix.det (Matrix.of fun i j : Fin 3 => ⟪b i, b j⟫_ℝ) = 28 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, b, intVec_inner, bz, Fin.sum_univ_four]
      norm_num
    rw [covol, hdet, show (28 : ℝ) = 2 ^ 2 * 7 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  · intro k n
    change (toD4 (k, n) : E4) = p k + shift b n
    ext i
    simp only [toD4, intVec, toZ, p, shift, b, bz, Fin.sum_univ_three,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp <;> ring

end ThreePeriodsSeven
