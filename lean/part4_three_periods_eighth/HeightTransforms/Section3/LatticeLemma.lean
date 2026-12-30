-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Section3.SmallVector
public import HeightTransforms.Section3.ObtuseSuperbase
public import HeightTransforms.Section3.Certs.CertR1
public import HeightTransforms.Section3.Certs.CertR2
public import HeightTransforms.Section3.Certs.CertR3

/-!
# Section 3: Complete proof of the geometric Lattice Triangle Lemma

Combines:
- Section 3.1 (`small_vector_criterion`, `b ≤ 0.53`),
- Section 3.2 (`large_vector_from_conorm`, `b ≥ 0.53`), and
- Section 3.3 (`verify_R1`, `verify_R2`, `verify_R3` + `verifyCert_sound`),
covering `[√6, √8] ⊆ [2.449, 2.600] ∪ [2.600, 2.750] ∪ [2.750, 2.829]` with
pure kernel reduction and no external computation hypotheses.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section3

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Real

private theorem band_J_bound {u : ℝ} {L0 : ℕ} {J : ℕ}
    (hL0 : (0 : ℝ) < (L0 : ℝ))
    (huL : (L0 : ℝ) / 1000 ≤ u)
    (hJ : (1000000 : ℕ) * M ^ 3 / (4 * L0 ^ 2) = J) :
    (M : ℝ) ^ 3 / (4 * u ^ 2) < (J : ℝ) + 1 := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) huL
  have hsq : ((L0 : ℝ) / 1000) ^ 2 ≤ u ^ 2 :=
    pow_le_pow_left₀ (by positivity) huL 2
  have h1 : (M : ℝ) ^ 3 / (4 * u ^ 2) ≤ (M : ℝ) ^ 3 / (4 * ((L0 : ℝ) / 1000) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : (M : ℝ) ^ 3 / (4 * ((L0 : ℝ) / 1000) ^ 2) =
      ((1000000 : ℝ) * (M : ℝ) ^ 3) / (4 * (L0 : ℝ) ^ 2) := by
    field_simp
    ring
  have h3 : ((1000000 : ℕ) * M ^ 3 : ℝ) < ((J + 1 : ℕ) : ℝ) * (4 * L0 ^ 2 : ℕ) := by
    have hnat : (1000000 : ℕ) * M ^ 3 < (J + 1) * (4 * L0 ^ 2) := by
      rw [mul_comm (J + 1), ← hJ]
      have hpos : 0 < 4 * L0 ^ 2 := by
        have : 0 < L0 := by exact_mod_cast hL0
        positivity
      exact Nat.lt_mul_div_succ _ hpos
    exact_mod_cast hnat
  have h4 : ((1000000 : ℝ) * (M : ℝ) ^ 3) / (4 * (L0 : ℝ) ^ 2) < (J : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    push_cast at h3 ⊢
    linarith
  linarith

/-- Covering `[√6, √8]` by the three verified integer ranges `[2.449, 2.600]`,
`[2.600, 2.750]`, `[2.750, 2.829]`. -/
theorem conorm_triangle_all {u : ℝ} (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (x : Fin 6 → ℝ) (hx : ValidConorm u x) : ConormTriangle u x := by
  have hbox : InBox rootBox x := by
    intro k
    refine ⟨?_, ?_⟩
    · fin_cases k <;> simp [Box.lo, rootBox] <;> exact mul_nonneg (by positivity) (hx.nonneg _)
    · have hk := hx.upper73 k
      fin_cases k <;> simp [Box.hi, rootBox, M] at hk ⊢ <;> linarith
  have hlo6 : (2449 : ℝ) / 1000 ≤ u := by
    have : ((2449 : ℝ) / 1000) ^ 2 ≤ 6 := by norm_num
    have hsqrt : (2449 : ℝ) / 1000 ≤ Real.sqrt 6 :=
      Real.le_sqrt_of_sq_le this
    linarith
  have hhi8 : u ≤ (2829 : ℝ) / 1000 := by
    have : (8 : ℝ) ≤ ((2829 : ℝ) / 1000) ^ 2 := by norm_num
    have hsqrt : Real.sqrt 8 ≤ (2829 : ℝ) / 1000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
    linarith
  rcases le_or_gt u (2600 / 1000) with h1 | h1
  · exact verifyCert_sound (U0 := 2600) (J := 41683333052665557)
      h1 (band_J_bound (L0 := 2449) (by norm_num) hlo6 (by decide)) hx hbox verify_R1
  · rcases le_or_gt u (2750 / 1000) with h2 | h2
    · exact verifyCert_sound (U0 := 2750) (J := 36982248520710059)
        h2 (band_J_bound (L0 := 2600) (by norm_num) h1.le (by decide)) hx hbox verify_R2
    · exact verifyCert_sound (U0 := 2829) (J := 33057851239669421)
        hhi8 (band_J_bound (L0 := 2750) (by norm_num) h2.le (by decide)) hx hbox verify_R3

/-- **Section 3 Lemma (geometric part)** (`HeightTransforms.LatticeTriangleLemma`). -/
theorem lattice_triangle_lemma_proof : LatticeTriangleLemma := by
  intro u hu1 hu2 v b hn hc v₁ hv₁ hv₁0 hmin
  rcases le_or_gt ‖v₁‖ ((53 : ℝ) / 100) with hb | hb
  · exact small_vector_criterion hu1 hu2 hn hc hv₁ hv₁0 hmin hb
  · exact large_vector_from_conorm hu1 hu2 hn hc hv₁ hv₁0 hmin hb.le
      (conorm_triangle_all hu1 hu2)

end HeightTransforms.Section3
