-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs

/-!
# Part V.1: Unit vector assignment on cycles of repeated longer directions
Version 1.00. Explicit construction of unit vectors `e_a ∈ ℝ⁶` for cycles of angle
`θ = mπ/n` (both even `m` and odd `m`, even/odd `n`), verifying orthonormality of
`(e_a, e_b, e_{-a}, e_{-b})`, neighbor inner product `2d - 1`, and `d ≥ d₀ = 1 - 2(1 - x/y)²`.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartVVectors

open Real RotationsPlanar
open scoped InnerProductSpace

/-- Six-dimensional real Euclidean space hosting the two orthogonal `ℝ³` subspaces
of Part V.1. -/
abbrev E6 := EuclideanSpace ℝ (Fin 6)

/-- Unit vector assignment on the `2n` directed vertices of a cycle of angle `θ = mπ/n`
in lowest terms (`gcd(m, n) = 1`).
Vertices are indexed by `ZMod (2 * n)` representing angles `k * (π / n) (mod 2π)`:
- negation (`-a`) is `k ↦ k + n` (rotation by `π`),
- step by `+θ` is `k ↦ k + m`,
- step by `-θ` is `k ↦ k - m`. -/
structure CycleVectorData (n m : ℕ) where
  d : ℝ
  e : ZMod (2 * n) → E6
  unit : ∀ k, ‖e k‖ = 1
  ortho_step : ∀ k, ⟪e k, e (k + m)⟫_ℝ = 0
  ortho_neg : ∀ k, ⟪e k, e (k + n)⟫_ℝ = 0
  ortho_neg_step : ∀ k, ⟪e k, e (k + n + m)⟫_ℝ = 0
  neighbor_inner : ∀ k, ⟪e (k + m), e (k - m)⟫_ℝ = 2 * d - 1
  d_ge_cos : Real.cos (Real.pi / n) ≤ d
  d_le_one : d ≤ 1

private def vecLeft (a b c : ℝ) : E6 :=
  WithLp.toLp 2 ![a, b, c, 0, 0, 0]

private def vecRight (a b c : ℝ) : E6 :=
  WithLp.toLp 2 ![0, 0, 0, a, b, c]

private lemma inner_vecLeft_vecLeft (a b c a' b' c' : ℝ) :
    ⟪vecLeft a b c, vecLeft a' b' c'⟫_ℝ = a * a' + b * b' + c * c' := by
  simp [vecLeft, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  ring

private lemma inner_vecRight_vecRight (a b c a' b' c' : ℝ) :
    ⟪vecRight a b c, vecRight a' b' c'⟫_ℝ = a * a' + b * b' + c * c' := by
  simp [vecRight, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
  ring

private lemma inner_vecLeft_vecRight (a b c a' b' c' : ℝ) :
    ⟪vecLeft a b c, vecRight a' b' c'⟫_ℝ = 0 := by
  simp [vecLeft, vecRight, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]

private lemma inner_vecRight_vecLeft (a b c a' b' c' : ℝ) :
    ⟪vecRight a b c, vecLeft a' b' c'⟫_ℝ = 0 := by
  simp [vecLeft, vecRight, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]

private lemma norm_vecLeft_sq (a b c : ℝ) :
    ‖vecLeft a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp [vecLeft, EuclideanSpace.norm_sq_eq, Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]

private lemma norm_vecRight_sq (a b c : ℝ) :
    ‖vecRight a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp [vecRight, EuclideanSpace.norm_sq_eq, Fin.sum_univ_six, Real.norm_eq_abs, sq_abs]

private lemma unit_vec_of_p_angle (p θ : ℝ) (hp : 0 ≤ p) :
    let s := Real.sqrt (1 + p)
    ‖vecLeft (Real.sqrt p / s) (Real.cos θ / s) (Real.sin θ / s)‖ = 1 ∧
    ‖vecRight (Real.sqrt p / s) (Real.cos θ / s) (Real.sin θ / s)‖ = 1 := by
  intro s
  have h1p : 0 < 1 + p := by linarith
  have hs_sq : s ^ 2 = 1 + p := Real.sq_sqrt h1p.le
  have hcs := Real.cos_sq_add_sin_sq θ
  have hsum : (Real.sqrt p / s) ^ 2 + (Real.cos θ / s) ^ 2 + (Real.sin θ / s) ^ 2 = 1 := by
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt hp, hs_sq]
    field_simp [h1p.ne']
    linarith [hcs]
  constructor
  · have hsq : ‖vecLeft (Real.sqrt p / s) (Real.cos θ / s) (Real.sin θ / s)‖ ^ 2 = 1 := by
      rw [norm_vecLeft_sq, hsum]
    nlinarith [norm_nonneg (vecLeft (Real.sqrt p / s) (Real.cos θ / s) (Real.sin θ / s))]
  · have hsq : ‖vecRight (Real.sqrt p / s) (Real.cos θ / s) (Real.sin θ / s)‖ ^ 2 = 1 := by
      rw [norm_vecRight_sq, hsum]
    nlinarith [norm_nonneg (vecRight (Real.sqrt p / s) (Real.cos θ / s) (Real.sin θ / s))]

private lemma inner_same_p_angle (p θ₁ θ₂ : ℝ) (hp : 0 ≤ p) :
    let s := Real.sqrt (1 + p)
    ⟪vecLeft (Real.sqrt p / s) (Real.cos θ₁ / s) (Real.sin θ₁ / s),
     vecLeft (Real.sqrt p / s) (Real.cos θ₂ / s) (Real.sin θ₂ / s)⟫_ℝ =
      (p + Real.cos (θ₁ - θ₂)) / (1 + p) ∧
    ⟪vecRight (Real.sqrt p / s) (Real.cos θ₁ / s) (Real.sin θ₁ / s),
     vecRight (Real.sqrt p / s) (Real.cos θ₂ / s) (Real.sin θ₂ / s)⟫_ℝ =
      (p + Real.cos (θ₁ - θ₂)) / (1 + p) := by
  intro s
  have h1p : 0 < 1 + p := by linarith
  have hs_sq : s ^ 2 = 1 + p := Real.sq_sqrt h1p.le
  have hsub : Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ = Real.cos (θ₁ - θ₂) :=
    (Real.cos_sub θ₁ θ₂).symm
  have hval :
      (Real.sqrt p / s) * (Real.sqrt p / s) +
      (Real.cos θ₁ / s) * (Real.cos θ₂ / s) +
      (Real.sin θ₁ / s) * (Real.sin θ₂ / s) =
      (p + Real.cos (θ₁ - θ₂)) / (1 + p) := by
    have h1 : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp
    have h2 : s * s = 1 + p := by rw [← sq, hs_sq]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, h1, h2]
    rw [← add_div, ← add_div]
    congr 1
    linarith [hsub]
  exact ⟨by rw [inner_vecLeft_vecLeft, hval], by rw [inner_vecRight_vecRight, hval]⟩

private lemma zmod_val_sub_eq_int {N : ℕ} [NeZero N] (a b : ZMod N) (s : ℕ)
    (h : a = b + (s : ZMod N)) :
    ∃ q : ℤ, (a.val : ℝ) - (b.val : ℝ) = (s : ℝ) + (q : ℝ) * (N : ℝ) := by
  have hmod : (a.val : ℤ) ≡ (b.val : ℤ) + (s : ℤ) [ZMOD (N : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simpa [ZMod.natCast_zmod_val] using h
  rw [Int.modEq_iff_dvd] at hmod
  rcases hmod with ⟨q, hq⟩
  refine ⟨-q, ?_⟩
  have hq' : (a.val : ℤ) - (b.val : ℤ) = (s : ℤ) + (-q) * (N : ℤ) := by linarith
  exact_mod_cast hq'

private lemma zmod2_cast_of_even {N : ℕ} (hN : 2 ∣ N) (a : ℕ) (ha : Even a) :
    ZMod.castHom hN (ZMod 2) (a : ZMod N) = 0 := by
  rw [map_natCast]
  rcases ha with ⟨k, rfl⟩
  have : ((k + k : ℕ) : ZMod 2) = 2 * (k : ZMod 2) := by push_cast; ring
  rw [this]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma zmod2_eq_zero_of_ne {a b : ZMod 2} (h : a ≠ b) (ha : a ≠ 0) : b = 0 := by
  revert a b; decide

private lemma zmod2_cast_of_odd {N : ℕ} (hN : 2 ∣ N) (a : ℕ) (ha : Odd a) :
    ZMod.castHom hN (ZMod 2) (a : ZMod N) = 1 := by
  rw [map_natCast]
  rcases ha with ⟨k, rfl⟩
  have : ((2 * k + 1 : ℕ) : ZMod 2) = 2 * (k : ZMod 2) + 1 := by push_cast; ring
  rw [this]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

/-- Existence of the Part V.1 unit vector assignment for any coprime `m, n > 0`
with `π/4 < mπ/n < π/3` (which implies `n ≥ 4`). -/
theorem cycle_vectors_exist (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hcop : Nat.Coprime m n)
    (hlo : Real.pi / 4 < (m : ℝ) * Real.pi / n)
    (hhi : (m : ℝ) * Real.pi / n < Real.pi / 3) :
    Nonempty (CycleVectorData n m) := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h3m_lt_n : 3 * m < n := by
    have h1 : (m : ℝ) * Real.pi < Real.pi / 3 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hhi
    have h2 : 3 * (m : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast h2
  have hn_ge4 : 4 ≤ n := by omega
  have hpi_n_pos : 0 < Real.pi / n := div_pos Real.pi_pos hn_pos
  have hpi_n_lt : Real.pi / n < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge4
    nlinarith [Real.pi_pos]
  set c : ℝ := Real.cos (Real.pi / n) with hc_def
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpi_n_lt⟩
  have hc_le1 : c ≤ 1 := Real.cos_le_one _
  have h1c_pos : 0 < 1 + c := by linarith
  let par : ZMod (2 * n) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)
  by_cases hme : Even m
  · -- Case 1: `Even m`, so `Odd n`, two disjoint directed cycles of length `n`
    have hno : Odd n := by
      rcases Nat.even_or_odd n with hne | hno
      · exfalso
        have h2m : 2 ∣ m := even_iff_two_dvd.mp hme
        have h2n : 2 ∣ n := even_iff_two_dvd.mp hne
        have h2g : 2 ∣ Nat.gcd m n := Nat.dvd_gcd h2m h2n
        rw [hcop.gcd_eq_one] at h2g
        omega
      · exact hno
    rcases hno with ⟨r, hr⟩
    let q : ZMod (2 * n) →+* ZMod n := ZMod.castHom (dvd_mul_left n 2) (ZMod n)
    let u : (ZMod n)ˣ := (ZMod.unitOfCoprime m hcop)⁻¹
    have hum : (u : ZMod n) * (m : ZMod n) = 1 := by
      have hval : ((ZMod.unitOfCoprime m hcop : (ZMod n)ˣ) : ZMod n) = (m : ZMod n) :=
        ZMod.coe_unitOfCoprime m hcop
      rw [← hval]
      exact Units.inv_mul (ZMod.unitOfCoprime m hcop)
    let idx : ZMod (2 * n) → ZMod n := fun k => (u : ZMod n) * q k
    have hidx_step : ∀ k, idx (k + m) = idx k + 1 := fun k => by
      dsimp only [idx]
      rw [map_add, map_natCast, mul_add, hum]
    have hidx_back : ∀ k, idx (k + m) = idx (k - m) + (2 : ℕ) := fun k => by
      have h1 := hidx_step (k - m)
      have h2 := hidx_step k
      have hk : k - m + m = k := sub_add_cancel k (m : ZMod (2 * n))
      rw [hk] at h1
      rw [h2, h1]
      push_cast; ring
    have hpar_step : ∀ k, par (k + m) = par k := fun k => by
      rw [map_add, zmod2_cast_of_even (dvd_mul_right 2 n) m hme, add_zero]
    have hpar_neg : ∀ k, par (k + n) ≠ par k := fun k => by
      rw [map_add, zmod2_cast_of_odd (dvd_mul_right 2 n) n ⟨r, hr⟩]
      intro h
      have h1 : (1 : ZMod 2) = 0 := by
        have := congrArg (fun z : ZMod 2 => z - par k) h
        simp at this
      exact one_ne_zero h1
    have hpar_neg_step : ∀ k, par (k + n + m) ≠ par k := fun k => by
      rw [hpar_step (k + n)]
      exact hpar_neg k
    have hpar_neighbors : ∀ k, par (k + m) = par (k - m) := fun k => by
      have h1 := hpar_step (k - m)
      rw [sub_add_cancel] at h1
      rw [hpar_step, h1]
    set γ : ℝ := Real.pi - Real.pi / n with hγ_def
    set s : ℝ := Real.sqrt (1 + c) with hs_def
    let e : ZMod (2 * n) → E6 := fun k =>
      let θ := ((idx k).val : ℝ) * γ
      if par k = 0 then
        vecLeft (Real.sqrt c / s) (Real.cos θ / s) (Real.sin θ / s)
      else
        vecRight (Real.sqrt c / s) (Real.cos θ / s) (Real.sin θ / s)
    have hcos_zmod : ∀ (a b : ZMod n) (t : ℕ), a = b + (t : ZMod n) →
        Real.cos (((a.val : ℝ) * γ) - ((b.val : ℝ) * γ)) = Real.cos ((t : ℝ) * γ) := by
      intro a b t ht
      obtain ⟨w, hw⟩ := zmod_val_sub_eq_int a b t ht
      have hnγ : (n : ℝ) * γ = (r : ℝ) * (2 * Real.pi) := by
        rw [hγ_def, mul_sub, mul_div_cancel₀ _ hn_pos.ne']
        have hr' : (n : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
        rw [hr']; ring
      have hdiff : ((a.val : ℝ) * γ) - ((b.val : ℝ) * γ) =
          (t : ℝ) * γ + ((w * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        have h1 : ((a.val : ℝ) * γ) - ((b.val : ℝ) * γ) = ((a.val : ℝ) - (b.val : ℝ)) * γ := by ring
        rw [h1, hw]
        push_cast
        calc ((t : ℝ) + (w : ℝ) * (n : ℝ)) * γ
            = (t : ℝ) * γ + (w : ℝ) * ((n : ℝ) * γ) := by ring
          _ = (t : ℝ) * γ + (w : ℝ) * ((r : ℝ) * (2 * Real.pi)) := by rw [hnγ]
          _ = (t : ℝ) * γ + (w : ℝ) * (r : ℝ) * (2 * Real.pi) := by ring
      rw [hdiff, Real.cos_add_int_mul_two_pi]
    have hinner_eq_par : ∀ k₁ k₂, par k₁ = par k₂ →
        ⟪e k₁, e k₂⟫_ℝ = (c + Real.cos (((idx k₁).val : ℝ) * γ - ((idx k₂).val : ℝ) * γ)) / (1 + c) := by
      intro k₁ k₂ hp
      dsimp only [e]
      by_cases h0 : par k₁ = 0
      · have h0' : par k₂ = 0 := hp.symm.trans h0
        simp only [h0, h0', ↓reduceIte]
        exact (inner_same_p_angle c _ _ hc_pos.le).1
      · have h0' : par k₂ ≠ 0 := fun h => h0 (hp.trans h)
        simp only [h0, h0', ↓reduceIte]
        exact (inner_same_p_angle c _ _ hc_pos.le).2
    have hinner_ne_par : ∀ k₁ k₂, par k₁ ≠ par k₂ → ⟪e k₁, e k₂⟫_ℝ = 0 := by
      intro k₁ k₂ hp
      dsimp only [e]
      by_cases h0 : par k₁ = 0
      · have h0' : par k₂ ≠ 0 := fun h => hp (h0.trans h.symm)
        simp only [h0, h0', ↓reduceIte]
        exact inner_vecLeft_vecRight _ _ _ _ _ _
      · have h0' : par k₂ = 0 := zmod2_eq_zero_of_ne hp h0
        simp only [h0, h0', ↓reduceIte]
        exact inner_vecRight_vecLeft _ _ _ _ _ _
    refine ⟨⟨c, e, ?_, ?_, ?_, ?_, ?_, le_rfl, hc_le1⟩⟩
    · intro k
      dsimp only [e]
      split_ifs
      · exact (unit_vec_of_p_angle c _ hc_pos.le).1
      · exact (unit_vec_of_p_angle c _ hc_pos.le).2
    · intro k
      rw [real_inner_comm, hinner_eq_par (k + m) k (hpar_step k)]
      rw [hcos_zmod (idx (k + m)) (idx k) 1 (by simpa using hidx_step k)]
      simp only [Nat.cast_one, one_mul, hγ_def, Real.cos_pi_sub, ← hc_def]
      ring
    · intro k
      exact hinner_ne_par k (k + n) (hpar_neg k).symm
    · intro k
      exact hinner_ne_par k (k + n + m) (hpar_neg_step k).symm
    · intro k
      rw [hinner_eq_par (k + m) (k - m) (hpar_neighbors k)]
      rw [hcos_zmod (idx (k + m)) (idx (k - m)) 2 (hidx_back k)]
      have h2γ : (2 : ℝ) * γ = 2 * Real.pi - 2 * (Real.pi / n) := by rw [hγ_def]; ring
      rw [Nat.cast_ofNat, h2γ, Real.cos_two_pi_sub, Real.cos_two_mul, ← hc_def]
      field_simp [h1c_pos.ne']
      ring
  · -- Case 2: `Odd m`, so `Nat.Coprime m (2 * n)`, one directed cycle of length `2 * n`
    have hmo : Odd m := Nat.not_even_iff_odd.mp hme
    have hcop2 : Nat.Coprime m 2 := by
      rcases hmo with ⟨t, rfl⟩
      exact (Nat.coprime_two_right).mpr ⟨t, rfl⟩
    have hcop2n : Nat.Coprime m (2 * n) := hcop2.mul_right hcop
    let u : (ZMod (2 * n))ˣ := (ZMod.unitOfCoprime m hcop2n)⁻¹
    have hum : (u : ZMod (2 * n)) * (m : ZMod (2 * n)) = 1 := by
      have hval : ((ZMod.unitOfCoprime m hcop2n : (ZMod (2 * n))ˣ) : ZMod (2 * n)) =
          (m : ZMod (2 * n)) :=
        ZMod.coe_unitOfCoprime m hcop2n
      rw [← hval]
      exact Units.inv_mul (ZMod.unitOfCoprime m hcop2n)
    have hmn : (m : ZMod (2 * n)) * (n : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
      rcases hmo with ⟨t, rfl⟩
      have hcast : ((2 * t + 1 : ℕ) : ZMod (2 * n)) * (n : ZMod (2 * n)) =
          ((t : ZMod (2 * n)) * ((2 * n : ℕ) : ZMod (2 * n))) + (n : ZMod (2 * n)) := by
        push_cast; ring
      rw [hcast, ZMod.natCast_self, mul_zero, zero_add]
    have hun : (u : ZMod (2 * n)) * (n : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
      calc (u : ZMod (2 * n)) * (n : ZMod (2 * n))
          = (u : ZMod (2 * n)) * ((m : ZMod (2 * n)) * (n : ZMod (2 * n))) := by rw [hmn]
        _ = ((u : ZMod (2 * n)) * (m : ZMod (2 * n))) * (n : ZMod (2 * n)) := by rw [mul_assoc]
        _ = (n : ZMod (2 * n)) := by rw [hum, one_mul]
    let j : ZMod (2 * n) → ZMod (2 * n) := fun k => (u : ZMod (2 * n)) * k
    have hj_step : ∀ k, j (k + m) = j k + 1 := fun k => by dsimp [j]; rw [mul_add, hum]
    have hj_neg : ∀ k, j (k + n) = j k + n := fun k => by dsimp [j]; rw [mul_add, hun]
    have hj_neg_step : ∀ k, j (k + n + m) = j k + (n + 1 : ℕ) := fun k => by
      dsimp [j]; rw [mul_add, mul_add, hun, hum]; push_cast; ring
    have hj_back : ∀ k, j (k + m) = j (k - m) + (2 : ℕ) := fun k => by
      have h1 := hj_step (k - m)
      rw [sub_add_cancel] at h1
      rw [hj_step, h1]; push_cast; ring
    set δ : ℝ := Real.pi / n with hδ_def
    have hcos_zmod2n : ∀ (a b : ZMod (2 * n)) (t : ℕ), a = b + (t : ZMod (2 * n)) →
        Real.cos (((a.val : ℝ) * δ) - ((b.val : ℝ) * δ)) = Real.cos ((t : ℝ) * δ) := by
      intro a b t ht
      obtain ⟨w, hw⟩ := zmod_val_sub_eq_int a b t ht
      have h2nδ : ((2 * n : ℕ) : ℝ) * δ = 2 * Real.pi := by
        rw [hδ_def]; push_cast; field_simp [hn_pos.ne']
      have hdiff : ((a.val : ℝ) * δ) - ((b.val : ℝ) * δ) =
          (t : ℝ) * δ + (w : ℝ) * (2 * Real.pi) := by
        have h1 : ((a.val : ℝ) * δ) - ((b.val : ℝ) * δ) = ((a.val : ℝ) - (b.val : ℝ)) * δ := by ring
        rw [h1, hw]
        calc ((t : ℝ) + (w : ℝ) * ((2 * n : ℕ) : ℝ)) * δ
            = (t : ℝ) * δ + (w : ℝ) * (((2 * n : ℕ) : ℝ) * δ) := by ring
          _ = (t : ℝ) * δ + (w : ℝ) * (2 * Real.pi) := by rw [h2nδ]
      rw [hdiff, Real.cos_add_int_mul_two_pi]
    have hpar_j_step : ∀ k, par (j (k + m)) ≠ par (j k) := fun k => by
      rw [hj_step, map_add, map_one]
      intro h
      have h1 : (1 : ZMod 2) = 0 := by
        have := congrArg (fun z : ZMod 2 => z - par (j k)) h
        simp at this
      exact one_ne_zero h1
    have hpar_j_neighbors : ∀ k, par (j (k + m)) = par (j (k - m)) := fun k => by
      rw [hj_back, map_add, zmod2_cast_of_even (dvd_mul_right 2 n) 2 ⟨1, rfl⟩, add_zero]
    rcases Nat.even_or_odd n with hne | hno
    · -- Subcase 2a: `Odd m, Even n`, `p = 1`, `d = (c^2 + 1) / 2`
      set s : ℝ := Real.sqrt (1 + 1) with hs_def
      let e : ZMod (2 * n) → E6 := fun k =>
        let θ := ((j k).val : ℝ) * δ
        if par (j k) = 0 then
          vecLeft (Real.sqrt 1 / s) (Real.cos θ / s) (Real.sin θ / s)
        else
          vecRight (Real.sqrt 1 / s) (Real.cos θ / s) (Real.sin θ / s)
      have hpar_j_neg : ∀ k, par (j (k + n)) = par (j k) := fun k => by
        rw [hj_neg, map_add, zmod2_cast_of_even (dvd_mul_right 2 n) n hne, add_zero]
      have hpar_j_neg_step : ∀ k, par (j (k + n + m)) ≠ par (j k) := fun k => by
        rw [hj_neg_step]
        have hodd : Odd (n + 1) := hne.add_one
        rw [map_add, zmod2_cast_of_odd (dvd_mul_right 2 n) (n + 1) hodd]
        intro h
        have h1 : (1 : ZMod 2) = 0 := by
          have := congrArg (fun z : ZMod 2 => z - par (j k)) h
          simpa using this
        exact one_ne_zero h1
      have hinner_eq : ∀ k₁ k₂, par (j k₁) = par (j k₂) →
          ⟪e k₁, e k₂⟫_ℝ = (1 + Real.cos (((j k₁).val : ℝ) * δ - ((j k₂).val : ℝ) * δ)) / (1 + 1) := by
        intro k₁ k₂ hp
        dsimp only [e]
        by_cases h0 : par (j k₁) = 0
        · have h0' : par (j k₂) = 0 := hp.symm.trans h0
          simp only [h0, h0', ↓reduceIte]
          exact (inner_same_p_angle 1 _ _ zero_le_one).1
        · have h0' : par (j k₂) ≠ 0 := fun h => h0 (hp.trans h)
          simp only [h0, h0', ↓reduceIte]
          exact (inner_same_p_angle 1 _ _ zero_le_one).2
      have hinner_ne : ∀ k₁ k₂, par (j k₁) ≠ par (j k₂) → ⟪e k₁, e k₂⟫_ℝ = 0 := by
        intro k₁ k₂ hp
        dsimp only [e]
        by_cases h0 : par (j k₁) = 0
        · have h0' : par (j k₂) ≠ 0 := fun h => hp (h0.trans h.symm)
          simp only [h0, h0', ↓reduceIte]
          exact inner_vecLeft_vecRight _ _ _ _ _ _
        · have h0' : par (j k₂) = 0 := zmod2_eq_zero_of_ne hp h0
          simp only [h0, h0', ↓reduceIte]
          exact inner_vecRight_vecLeft _ _ _ _ _ _
      refine ⟨⟨(c ^ 2 + 1) / 2, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro k; dsimp only [e]; split_ifs
        · exact (unit_vec_of_p_angle 1 _ zero_le_one).1
        · exact (unit_vec_of_p_angle 1 _ zero_le_one).2
      · intro k; exact hinner_ne k (k + m) (hpar_j_step k).symm
      · intro k
        rw [real_inner_comm, hinner_eq (k + n) k (hpar_j_neg k)]
        rw [hcos_zmod2n (j (k + n)) (j k) n (hj_neg k)]
        have hnδ : (n : ℝ) * δ = Real.pi := by rw [hδ_def]; field_simp [hn_pos.ne']
        rw [hnδ, Real.cos_pi]; norm_num
      · intro k; exact hinner_ne k (k + n + m) (hpar_j_neg_step k).symm
      · intro k
        rw [hinner_eq (k + m) (k - m) (hpar_j_neighbors k)]
        rw [hcos_zmod2n (j (k + m)) (j (k - m)) 2 (hj_back k)]
        rw [Nat.cast_ofNat, Real.cos_two_mul, hδ_def, ← hc_def]
        ring
      · nlinarith [sq_nonneg (c - 1)]
      · nlinarith [hc_pos, hc_le1]
    · -- Subcase 2b: `Odd m, Odd n`, `p = c`, `d = c`
      set s : ℝ := Real.sqrt (1 + c) with hs_def
      let e : ZMod (2 * n) → E6 := fun k =>
        let θ := ((j k).val : ℝ) * δ
        if par (j k) = 0 then
          vecLeft (Real.sqrt c / s) (Real.cos θ / s) (Real.sin θ / s)
        else
          vecRight (Real.sqrt c / s) (Real.cos θ / s) (Real.sin θ / s)
      have hpar_j_neg : ∀ k, par (j (k + n)) ≠ par (j k) := fun k => by
        rw [hj_neg, map_add, zmod2_cast_of_odd (dvd_mul_right 2 n) n hno]
        intro h
        have h1 : (1 : ZMod 2) = 0 := by
          have := congrArg (fun z : ZMod 2 => z - par (j k)) h
          simpa using this
        exact one_ne_zero h1
      have hpar_j_neg_step : ∀ k, par (j (k + n + m)) = par (j k) := fun k => by
        rw [hj_neg_step]
        have hev : Even (n + 1) := hno.add_one
        rw [map_add, zmod2_cast_of_even (dvd_mul_right 2 n) (n + 1) hev, add_zero]
      have hinner_eq : ∀ k₁ k₂, par (j k₁) = par (j k₂) →
          ⟪e k₁, e k₂⟫_ℝ = (c + Real.cos (((j k₁).val : ℝ) * δ - ((j k₂).val : ℝ) * δ)) / (1 + c) := by
        intro k₁ k₂ hp
        dsimp only [e]
        by_cases h0 : par (j k₁) = 0
        · have h0' : par (j k₂) = 0 := hp.symm.trans h0
          simp only [h0, h0', ↓reduceIte]
          exact (inner_same_p_angle c _ _ hc_pos.le).1
        · have h0' : par (j k₂) ≠ 0 := fun h => h0 (hp.trans h)
          simp only [h0, h0', ↓reduceIte]
          exact (inner_same_p_angle c _ _ hc_pos.le).2
      have hinner_ne : ∀ k₁ k₂, par (j k₁) ≠ par (j k₂) → ⟪e k₁, e k₂⟫_ℝ = 0 := by
        intro k₁ k₂ hp
        dsimp only [e]
        by_cases h0 : par (j k₁) = 0
        · have h0' : par (j k₂) ≠ 0 := fun h => hp (h0.trans h.symm)
          simp only [h0, h0', ↓reduceIte]
          exact inner_vecLeft_vecRight _ _ _ _ _ _
        · have h0' : par (j k₂) = 0 := zmod2_eq_zero_of_ne hp h0
          simp only [h0, h0', ↓reduceIte]
          exact inner_vecRight_vecLeft _ _ _ _ _ _
      refine ⟨⟨c, e, ?_, ?_, ?_, ?_, ?_, le_rfl, hc_le1⟩⟩
      · intro k; dsimp only [e]; split_ifs
        · exact (unit_vec_of_p_angle c _ hc_pos.le).1
        · exact (unit_vec_of_p_angle c _ hc_pos.le).2
      · intro k; exact hinner_ne k (k + m) (hpar_j_step k).symm
      · intro k; exact hinner_ne k (k + n) (hpar_j_neg k).symm
      · intro k
        rw [real_inner_comm, hinner_eq (k + n + m) k (hpar_j_neg_step k)]
        rw [hcos_zmod2n (j (k + n + m)) (j k) (n + 1) (hj_neg_step k)]
        have hn1δ : ((n + 1 : ℕ) : ℝ) * δ = Real.pi + Real.pi / n := by
          rw [hδ_def]; push_cast; field_simp [hn_pos.ne']
        rw [hn1δ, Real.cos_add, Real.cos_pi, Real.sin_pi, ← hc_def]; ring
      · intro k
        rw [hinner_eq (k + m) (k - m) (hpar_j_neighbors k)]
        rw [hcos_zmod2n (j (k + m)) (j (k - m)) 2 (hj_back k)]
        rw [Nat.cast_ofNat, Real.cos_two_mul, hδ_def, ← hc_def]
        field_simp [h1c_pos.ne']
        ring

/-- Trigonometric lower bound of Part V.1: if `θ = mπ/n ∈ (π/4, π/3)` with `cos θ = 1 - x / (2y)`
and `0 < x < y`, then `cos(π/n) ≥ 1 - 2 (1 - x / y)²`. -/
theorem cos_pi_div_n_ge_d0 (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (x y : ℝ) (hx : 0 < x) (hxy : x < y)
    (hlo : Real.pi / 4 < (m : ℝ) * Real.pi / n)
    (hhi : (m : ℝ) * Real.pi / n < Real.pi / 3)
    (hcos : Real.cos ((m : ℝ) * Real.pi / n) = 1 - x / (2 * y)) :
    1 - 2 * (1 - x / y) ^ 2 ≤ Real.cos (Real.pi / n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy_pos : 0 < y := lt_trans hx hxy
  set θ : ℝ := (m : ℝ) * Real.pi / n with hθ_def
  have h3m_lt_n : 3 * m < n := by
    have h1 : (m : ℝ) * Real.pi < Real.pi / 3 * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hhi
    have h2 : 3 * (m : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast h2
  have h1_le : (1 : ℝ) ≤ (n : ℝ) - 3 * (m : ℝ) := by
    have : 1 + 3 * m ≤ n := by omega
    have hcast : (1 : ℝ) + 3 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hle_ang : Real.pi / n ≤ Real.pi - 3 * θ := by
    have hrew : Real.pi - 3 * θ = ((n : ℝ) - 3 * (m : ℝ)) * Real.pi / n := by
      rw [hθ_def]; field_simp [hn_pos.ne']
    rw [hrew]
    apply div_le_div_of_nonneg_right _ hn_pos.le
    nlinarith [h1_le, Real.pi_pos]
  have hpin_mem : Real.pi / n ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨(div_pos Real.pi_pos hn_pos).le, by
      rw [div_le_iff₀ hn_pos]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.pi_pos]⟩
  have h3θ_mem : Real.pi - 3 * θ ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor <;> linarith [hlo, hhi, Real.pi_pos]
  have hcos_le : Real.cos (Real.pi - 3 * θ) ≤ Real.cos (Real.pi / n) :=
    Real.strictAntiOn_cos.antitoneOn hpin_mem h3θ_mem hle_ang
  have hcos_sub : Real.cos (Real.pi - 3 * θ) = -Real.cos (3 * θ) := Real.cos_pi_sub (3 * θ)
  have hcos3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  set t : ℝ := 1 - x / y with ht_def
  have ht_pos : 0 < t := by rw [ht_def, sub_pos, div_lt_one hy_pos]; exact hxy
  have ht_lt1 : t < 1 := by rw [ht_def]; linarith [div_pos hx hy_pos]
  have hcos_t : Real.cos θ = (1 + t) / 2 := by
    rw [hcos, ht_def]; field_simp [hy_pos.ne']; ring
  have halg : -Real.cos (3 * θ) = 1 - 3 / 2 * t ^ 2 - 1 / 2 * t ^ 3 := by
    rw [hcos3, hcos_t]; ring
  have hcub : 1 - 2 * t ^ 2 ≤ 1 - 3 / 2 * t ^ 2 - 1 / 2 * t ^ 3 := by
    nlinarith [sq_nonneg t, ht_pos, ht_lt1]
  linarith [hcos_le, hcos_sub, halg, hcub]

end RotationsPlanar.PartVVectors
