-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Defs
public import FourierGaps.SharpPhase
public import FourierGaps.LowerLabel
public import FourierGaps.Reciprocal
public import FourierGaps.FirstColumn
public import FourierGaps.ModeSigns

/-!
# Section 4: The small-`b` reduction (`b < R / 2`) to K, Part II

When `√6 ≤ u ≤ √8`, `q = u / 2`, `p = 1 - u² / 16`, `R = √p`, and the shortest
nonzero reciprocal vector `v₁ ∈ spectrum3 D.v b` satisfies `‖v₁‖ < R / 2`:
- `2 v₁` also has squared length `< p = 1 - u² / 16`.
- Repeated heights (`P.τ = 0`) are impossible (`short_cancel` at `v₁` and `2 v₁`).
- Distinct heights (`0 < P.τ`) force half stagger `P.τ = 1 / (2 q) = 1 / u`,
  with both `(0, 2q)` and `(v₁, β + q)` having constant phase on `X`.
- The projection of `X` onto their span lies in a translated planar lattice of
  density `u b < u R / 2 ≤ 1`, with each occupied fiber a single translated
  planar Bravais lattice of multiplicity one (`ParallelPlaneLattice X`).
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section4

set_option autoImplicit false

open D4GaussianOptimality FourierGaps FourierGaps.Line Real
open scoped InnerProductSpace Matrix Classical

private theorem exp_two_pi_I_eq_neg_one_iff (r : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) = -1 ↔ ∃ k : ℤ, r = k + 1 / 2 := by
  have hpi : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hsub : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) / Complex.exp (Real.pi * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * ((r - 1 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sub]
    congr 1; push_cast; ring
  calc Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) = -1
      ↔ Complex.exp (2 * Real.pi * Complex.I * ((r - 1 / 2 : ℝ) : ℂ)) = 1 := by
        rw [← hsub, div_eq_one_iff_eq (Complex.exp_ne_zero _), hpi]
    _ ↔ ∃ k : ℤ, r - 1 / 2 = (k : ℝ) := exp_two_pi_I_mul_real_eq_one_iff (r - 1 / 2)
    _ ↔ ∃ k : ℤ, r = (k : ℝ) + 1 / 2 := by
        apply exists_congr; intro k; constructor <;> intro h <;> linarith

/-- Part 1 of the small-`b` argument: `‖v₁‖ < √(1 - u²/16) / 2` forces half stagger
`P.τ = 1 / u` and a frequency `s₁` with `P.signal v₁ s₁` and
`phase4 P.offset (raiseMode D.v (u/2) v₁ s₁) = -1`. -/
private theorem half_stagger_of_small_b {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b)
    (hu : 2 ≤ u) (hu8_sq : u ^ 2 ≤ 8)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    {v₁ : E4} (hv₁ : v₁ ∈ spectrum3 D.v b) (hv₁0 : v₁ ≠ 0)
    (hb_sq : 4 * ‖v₁‖ ^ 2 < 1 - u ^ 2 / 16) :
    P.τ = 1 / u ∧ ∃ s₁ : ℝ, P.signal v₁ s₁ ∧
      phase4 P.offset (raiseMode D.v (u / 2) v₁ s₁) = -1 := by
  have hu0 : 0 < u := by linarith
  have hb_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁0
  have hv₁_short : ‖v₁‖ ^ 2 < 1 - u ^ 2 / 16 := by linarith only [hb_sq, sq_nonneg ‖v₁‖]
  have hv2_mem : v₁ + v₁ ∈ spectrum3 D.v b := spectrum3_add hv₁ hv₁
  have hv2_norm : ‖v₁ + v₁‖ = 2 * ‖v₁‖ := by
    rw [← two_smul ℝ v₁, norm_smul, Real.norm_ofNat]
  have hv2_nz : v₁ + v₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv2_norm; linarith
  have hv2_short : ‖v₁ + v₁‖ ^ 2 < 1 - u ^ 2 / 16 := by
    rw [hv2_norm]; nlinarith only [hb_sq]
  have hv₁_le1 : 0 ≤ 1 - ‖v₁‖ ^ 2 := by nlinarith only [hv₁_short, sq_nonneg u]
  have hv₂_le1 : 0 ≤ 1 - ‖v₁ + v₁‖ ^ 2 := by nlinarith only [hv2_short, sq_nonneg u]
  have hτ_pos : 0 < P.τ := by
    rcases P.lower.eq_or_lt with h0 | hpos
    · exfalso
      have h1 := P.short_cancel hu ht hg h0.symm hv₁ hv₁0 hv₁_short 0
      have h2 := P.short_cancel hu ht hg h0.symm hv2_mem hv2_nz hv2_short 0
      have ht1 : P.seq v₁ true 0 = -P.seq v₁ false 0 := eq_neg_of_add_eq_zero_right h1
      rw [DoubleStack.seq_add, DoubleStack.seq_add, ht1] at h2
      have h2' : 2 * (P.seq v₁ false 0 * P.seq v₁ false 0) = 0 := by linear_combination h2
      have hnz : P.seq v₁ false 0 ≠ 0 := phase4_nz _ _
      exact (mul_ne_zero two_ne_zero (mul_ne_zero hnz hnz)) h2'
    · exact hpos
  obtain ⟨β, hβ_le, hβ_seq⟩ := P.phase_bound hu ht hg hτ_pos hv₁ hv₁0 hv₁_short
  let s₁ : ℝ := -β / (u / 2)
  have hs₁_sig : P.signal v₁ s₁ := ⟨hv₁, fun n i => hβ_seq i n⟩
  have hq_pos : 0 < u / 2 := half_pos hu0
  have hs₁_abs : |s₁| ≤ 1 - DoubleStack.radius u v₁ := by
    unfold s₁ DoubleStack.radius
    rw [abs_div, abs_neg, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
    have : (1 - Real.sqrt (1 - ‖v₁‖ ^ 2) / (u / 2)) * (u / 2) =
        u / 2 - Real.sqrt (1 - ‖v₁‖ ^ 2) := by field_simp
    linarith
  have hrad1_gt : 1 / 2 < DoubleStack.radius u v₁ := (DoubleStack.cutoff hu hv₁_short).2.1
  have hrad2_gt : 1 / 2 < DoubleStack.radius u (v₁ + v₁) := (DoubleStack.cutoff hu hv2_short).2.1
  have hs₁_lt_half : |s₁| < 1 / 2 := by linarith
  have hrm_norm_lt : ∀ {w : E4} {s : ℝ}, ⟪D.v, w⟫_ℝ = 0 → 0 ≤ 1 - ‖w‖ ^ 2 →
      |s| < DoubleStack.radius u w → ‖raiseMode D.v (u / 2) w s‖ < 1 := by
    intro w s hw_orth hw1 hs_lt
    have horth : ⟪w, D.v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw_orth
    have hsq : ‖raiseMode D.v (u / 2) w s‖ ^ 2 = ‖w‖ ^ 2 + (u / 2 * s) ^ 2 := by
      unfold raiseMode
      rw [norm_sub_sq_real, norm_smul, D.unit, mul_one, Real.norm_eq_abs, sq_abs,
        inner_smul_right, horth, mul_zero, mul_zero, sub_zero]
    have habs : |u / 2 * s| < Real.sqrt (1 - ‖w‖ ^ 2) := by
      rw [abs_mul, abs_of_pos hq_pos]
      have hr : DoubleStack.radius u w * (u / 2) = Real.sqrt (1 - ‖w‖ ^ 2) := by
        unfold DoubleStack.radius; field_simp
      nlinarith only [hs_lt, hr, hq_pos]
    have hsq' := pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num : 2 ≠ 0)
    rw [sq_abs, Real.sq_sqrt hw1] at hsq'
    nlinarith [norm_nonneg (raiseMode D.v (u / 2) w s)]
  have hrm_nz : ∀ {w : E4} {s : ℝ}, ⟪D.v, w⟫_ℝ = 0 → w ≠ 0 → raiseMode D.v (u / 2) w s ≠ 0 := by
    intro w s hw_orth hw0 h0
    have := congrArg (fun x => ⟪x, w⟫_ℝ) h0
    simp only [raiseMode, inner_sub_left, real_inner_smul_left, hw_orth, mul_zero, sub_zero,
      inner_zero_left, real_inner_self_eq_norm_sq] at this
    have : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    nlinarith
  have hoff1 : phase4 P.offset (raiseMode D.v (u / 2) v₁ s₁) = -1 :=
    DoubleStack.short_signal hu ht hg hs₁_sig (hrm_nz hv₁.1 hv₁0)
      (hrm_norm_lt hv₁.1 hv₁_le1 (hs₁_lt_half.trans hrad1_gt))
  have hs2_sig : P.signal (v₁ + v₁) (s₁ + s₁) := DoubleStack.signal_add hs₁_sig hs₁_sig
  have hoff2 : phase4 P.offset (raiseMode D.v (u / 2) (v₁ + v₁) (s₁ + s₁)) = 1 := by
    have hadd : raiseMode D.v (u / 2) (v₁ + v₁) (s₁ + s₁) =
        raiseMode D.v (u / 2) v₁ s₁ + raiseMode D.v (u / 2) v₁ s₁ := by
      unfold raiseMode; rw [mul_add, add_smul]; abel
    rw [hadd, phase4_right_add, hoff1]; norm_num
  have h2s_ge : DoubleStack.radius u (v₁ + v₁) ≤ |s₁ + s₁| := by
    by_contra! hlt
    have hneg := DoubleStack.short_signal hu ht hg hs2_sig (hrm_nz hv2_mem.1 hv2_nz)
      (hrm_norm_lt hv2_mem.1 hv₂_le1 hlt)
    rw [hoff2] at hneg; norm_num at hneg
  let k_shift : ℤ := if 0 ≤ s₁ then 1 else -1
  have hk_abs : |s₁ + s₁ - (k_shift : ℝ)| < DoubleStack.radius u (v₁ + v₁) := by
    by_cases hs0 : 0 ≤ s₁
    · simp only [k_shift, ite_eq_left hs0, Int.cast_one]
      have h1 : s₁ + s₁ < 1 := by linarith [abs_lt.mp hs₁_lt_half]
      have h2 : DoubleStack.radius u (v₁ + v₁) ≤ s₁ + s₁ := by
        rwa [abs_of_nonneg (by linarith)] at h2s_ge
      rw [abs_of_nonpos (by linarith)]; linarith
    · simp only [k_shift, ite_eq_right hs0, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
      have h1 : -(1 : ℝ) < s₁ + s₁ := by linarith [abs_lt.mp hs₁_lt_half]
      have h2 : DoubleStack.radius u (v₁ + v₁) ≤ -(s₁ + s₁) := by
        rwa [abs_of_nonpos (by linarith)] at h2s_ge
      rw [abs_of_nonneg (by linarith)]; linarith
  have hs2_shift_sig : P.signal (v₁ + v₁) (s₁ + s₁ - (k_shift : ℝ)) := by
    have h := DoubleStack.signal_add hs2_sig (P.signal_int (-k_shift))
    simpa [add_zero, sub_eq_add_neg] using h
  have hoff2s : phase4 P.offset (raiseMode D.v (u / 2) (v₁ + v₁) (s₁ + s₁ - (k_shift : ℝ))) = -1 :=
    DoubleStack.short_signal hu ht hg hs2_shift_sig (hrm_nz hv2_mem.1 hv2_nz)
      (hrm_norm_lt hv2_mem.1 hv₂_le1 hk_abs)
  have hτ_eq : P.τ = 1 / u := by
    have hdecomp : raiseMode D.v (u / 2) (v₁ + v₁) (s₁ + s₁ - (k_shift : ℝ)) =
        raiseMode D.v (u / 2) (v₁ + v₁) (s₁ + s₁) + (u / 2 * (k_shift : ℝ)) • D.v := by
      unfold raiseMode; rw [mul_sub, sub_smul]; abel
    rw [hdecomp, phase4_right_add, hoff2, one_mul] at hoff2s
    have hinner : ⟪P.offset, (u / 2 * (k_shift : ℝ)) • D.v⟫_ℝ = (k_shift : ℝ) * (u / 2 * P.τ) := by
      rw [inner_smul_right, real_inner_comm D.v P.offset, P.offset_height]; ring
    unfold phase4 at hoff2s
    rw [hinner] at hoff2s
    obtain ⟨m, hm⟩ := (exp_two_pi_I_eq_neg_one_iff _).mp hoff2s
    have hdel_lo : 0 < u / 2 * P.τ := mul_pos hq_pos hτ_pos
    have hdel_hi : u / 2 * P.τ < 1 := P.delta_lt hu0
    have hhalf : u / 2 * P.τ = 1 / 2 := by
      by_cases hs0 : 0 ≤ s₁
      · simp only [k_shift, ite_eq_left hs0, Int.cast_one, one_mul] at hm
        have hm0 : m = 0 := by
          have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
          have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
          omega
        rw [hm0, Int.cast_zero, zero_add] at hm; exact hm
      · simp only [k_shift, ite_eq_right hs0, Int.cast_neg, Int.cast_one, neg_one_mul] at hm
        have hm1 : m = -1 := by
          have h1 : (-2 : ℤ) < m := by exact_mod_cast (by linarith : (-2 : ℝ) < m)
          have h2 : m < 0 := by exact_mod_cast (by linarith : (m : ℝ) < 0)
          omega
        rw [hm1, Int.cast_neg, Int.cast_one] at hm; linarith
    field_simp at hhalf ⊢
    linarith
  exact ⟨hτ_eq, s₁, hs₁_sig, hoff1⟩

/-- Part 2 of the small-`b` argument: given half stagger `P.τ = 1 / u`,
`P.signal v₁ s₁`, `phase4 P.offset (raiseMode D.v (u/2) v₁ s₁) = -1`, and
`u * ‖v₁‖ ≤ 1`, construct `ParallelPlaneLattice X`. -/
private theorem parallelPlaneLattice_of_half_stagger {X : Config} {u : ℝ}
    {D : Stack X u} {b : Frame} (P : DoubleStack D b)
    (hu0 : 0 < u) (hτ_eq : P.τ = 1 / u)
    {v₁ : E4} (hv₁ : v₁ ∈ spectrum3 D.v b) (hv₁0 : v₁ ≠ 0)
    (hmin : ∀ w ∈ spectrum3 D.v b, w ≠ 0 → ‖v₁‖ ≤ ‖w‖)
    (hub_le : u * ‖v₁‖ ≤ 1)
    {s₁ : ℝ} (hs₁_sig : P.signal v₁ s₁)
    (hoff1 : phase4 P.offset (raiseMode D.v (u / 2) v₁ s₁) = -1) :
    ParallelPlaneLattice X := by
  have hb_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁0
  let γ : ℝ := u / 2 * (1 - s₁)
  let w₁ : E4 := u • D.v
  let w₂ : E4 := v₁ + γ • D.v
  let a₀ : E4 := u⁻¹ • D.v - (γ / (u * ‖v₁‖ ^ 2)) • v₁
  let a₁ : E4 := (‖v₁‖ ^ 2)⁻¹ • v₁
  let a : Frame2 := ![a₀, a₁]
  have hv₁_orth : ⟪D.v, v₁⟫_ℝ = 0 := hv₁.1
  have hv₁_orth' : ⟪v₁, D.v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv₁_orth
  have hdv_sq : ⟪D.v, D.v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, D.unit, one_pow]
  have hv₁_sq : ⟪v₁, v₁⟫_ℝ = ‖v₁‖ ^ 2 := real_inner_self_eq_norm_sq v₁
  have ha_dual : ⟪a₀, w₁⟫_ℝ = 1 ∧ ⟪a₀, w₂⟫_ℝ = 0 ∧ ⟪a₁, w₁⟫_ℝ = 0 ∧ ⟪a₁, w₂⟫_ℝ = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [a₀, w₁, inner_sub_left, inner_smul_left, inner_smul_right, hdv_sq, hv₁_orth',
        RCLike.conj_to_real]
      field_simp; ring
    · simp only [a₀, w₂, inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
        hdv_sq, hv₁_sq, hv₁_orth, hv₁_orth', RCLike.conj_to_real]
      field_simp; ring
    · simp only [a₁, w₁, inner_smul_left, inner_smul_right, hv₁_orth', RCLike.conj_to_real]
      ring
    · simp only [a₁, w₂, inner_add_right, inner_smul_left, inner_smul_right, hv₁_sq, hv₁_orth',
        RCLike.conj_to_real]
      field_simp; ring
  have ha_indep : LinearIndependent ℝ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    have h1 := congrArg (fun x => ⟪x, w₁⟫_ℝ) hf
    have h2 := congrArg (fun x => ⟪x, w₂⟫_ℝ) hf
    simp only [Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_add_left, real_inner_smul_left, inner_zero_left, ha_dual.1, ha_dual.2.1,
      ha_dual.2.2.1, ha_dual.2.2.2] at h1 h2
    fin_cases i <;> dsimp <;> linarith
  have ha_covol : 1 ≤ covol2 a := by
    unfold covol2
    have hdet : (Matrix.of fun i j : Fin 2 => ⟪a i, a j⟫_ℝ).det = (1 / (u * ‖v₁‖)) ^ 2 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, a, Matrix.cons_val_zero, Matrix.cons_val_one,
        a₀, a₁, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hdv_sq, hv₁_sq, hv₁_orth, hv₁_orth', RCLike.conj_to_real]
      field_simp; ring
    rw [hdet, Real.sqrt_sq (by positivity)]
    exact (one_le_div (mul_pos hu0 hb_pos)).mpr hub_le
  -- Constant phase of `w₂` on all `(n, flag)`
  have hw₂_phase : ∀ (n : ℤ) (flag : Bool),
      phase4 (P.point n flag - P.point 0 false) w₂ = 1 := by
    have hstep_w₂ : ∀ (n : ℤ) (flag : Bool),
        phase4 (P.point n flag - P.point 0 flag) w₂ = 1 := by
      intro n flag
      have h1 : phase4 (P.point n flag - P.point 0 flag) v₁ = freq s₁ (n : ℂ) := by
        have hseq := hs₁_sig.2 n flag
        unfold DoubleStack.seq at hseq
        have hsub : phase4 (P.point n flag) v₁ =
            phase4 (P.point n flag - P.point 0 flag) v₁ * phase4 (P.point 0 flag) v₁ := by
          rw [← phase4_left_add, sub_add_cancel]
        rw [hsub] at hseq
        exact mul_right_cancel₀ (phase4_nz (P.point 0 flag) v₁)
          (hseq.trans (mul_comm _ _))
      have h2 : ⟪P.point n flag - P.point 0 flag, D.v⟫_ℝ = (n : ℝ) / (u / 2) := by
        rw [real_inner_comm, inner_sub_right, P.point_height, P.point_height]
        simp
      have h3 : phase4 (P.point n flag - P.point 0 flag) (γ • D.v) =
          Complex.exp (2 * Real.pi * Complex.I * (((1 - s₁) * (n : ℝ) : ℝ) : ℂ)) := by
        unfold phase4
        rw [inner_smul_right, h2]
        congr 1
        have hγ : γ * ((n : ℝ) / (u / 2)) = (1 - s₁) * (n : ℝ) := by
          unfold γ; field_simp
        rw [hγ]
      rw [show w₂ = v₁ + γ • D.v from rfl, phase4_right_add, h1, h3]
      unfold freq
      rw [← Complex.exp_add]
      have hexp : 2 * Real.pi * Complex.I * (s₁ : ℂ) * (n : ℂ) +
          2 * Real.pi * Complex.I * (((1 - s₁) * (n : ℝ) : ℝ) : ℂ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hoff_w₂ : phase4 P.offset w₂ = 1 := by
      have hw₂_eq : w₂ = raiseMode D.v (u / 2) v₁ s₁ + (u / 2) • D.v := by
        unfold w₂ γ raiseMode
        rw [mul_sub, mul_one, sub_smul]; abel
      rw [hw₂_eq, phase4_right_add, hoff1]
      have hq_off : phase4 P.offset ((u / 2) • D.v) = -1 := by
        unfold phase4
        rw [inner_smul_right, real_inner_comm D.v P.offset, P.offset_height, hτ_eq]
        have hval : u / 2 * (1 / u) = 1 / 2 := by field_simp
        rw [hval]
        rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
          push_cast; ring]
        exact Complex.exp_pi_mul_I
      rw [hq_off]; norm_num
    intro n flag
    cases flag
    · exact hstep_w₂ n false
    · have hsplit : P.point n true - P.point 0 false =
          (P.point n true - P.point 0 true) + P.offset := by
        unfold DoubleStack.offset; abel
      rw [hsplit, phase4_left_add, hstep_w₂ n true, hoff_w₂, one_mul]
  have hz_ex : ∀ (n : ℤ) (flag : Bool),
      ∃ k : ℤ, ⟪P.point n flag - P.point 0 false, w₂⟫_ℝ = (k : ℝ) :=
    fun n flag => (phase4_one _ _).mp (hw₂_phase n flag)
  choose zShift hzShift using hz_ex
  have hw₁_pair : ∀ (n : ℤ) (flag : Bool),
      ⟪P.point n flag - P.point 0 false, w₁⟫_ℝ = ((2 * n + if flag then 1 else 0 : ℤ) : ℝ) := by
    intro n flag
    unfold w₁
    rw [inner_smul_right, real_inner_comm, inner_sub_right, P.point_height, P.point_height, hτ_eq]
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_mul, Int.cast_ofNat]
      field_simp; ring
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_one]
      field_simp; ring
  -- Dual horizontal `ℤ`-basis `b'` with `⟪v₁, b' 0⟫ = 1`, `⟪v₁, b' 1⟫ = ⟪v₁, b' 2⟫ = 0`
  obtain ⟨hr, _, hspec_rec, hdual_rec⟩ := reciprocal_frame P.normal
  obtain ⟨y₂, y₃, hsame_rec⟩ := first_column hr.2.1 (hspec_rec.symm ▸ hv₁)
    ⟨hb_pos, fun w hw hw0 => hmin w (hspec_rec ▸ hw) hw0⟩
  let R : Frame := ![v₁, y₂, y₃]
  have hnR : NormalFrame D.v R := normal_same hr hsame_rec
  let b' : Frame := reciprocal D.v R
  obtain ⟨hb', _, hspec_b', _⟩ := reciprocal_frame hnR
  have hrange_eq : Set.range (shift b') = Set.range (shift b) := by
    rw [hspec_b', ← hdual_rec]
    ext ξ
    simp only [spectrum3, Set.mem_setOf_eq]
    apply and_congr_right
    intro _
    constructor
    · intro h i
      have hi : reciprocal D.v b i ∈ Set.range (shift R) := by
        change reciprocal D.v b i ∈ Set.range (shift ![v₁, y₂, y₃])
        rw [hsame_rec.2]; exact LayerFrame.mem _ i
      obtain ⟨m, hm⟩ := hi
      rw [← hm, shift, inner_sum]
      choose k hk using h
      refine ⟨∑ j : Fin 3, m j * k j, ?_⟩
      simp [real_inner_smul_right, hk]
    · intro h i
      have hi : R i ∈ Set.range (shift (reciprocal D.v b)) := by
        rw [← hsame_rec.2]; exact LayerFrame.mem _ i
      obtain ⟨m, hm⟩ := hi
      rw [← hm, shift, inner_sum]
      choose k hk using h
      refine ⟨∑ j : Fin 3, m j * k j, ?_⟩
      simp [real_inner_smul_right, hk]
  have hb'_inner : ∀ i j : Fin 3, ⟪R i, b' j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    have h := hnR.reciprocal_inner j i
    rw [real_inner_comm] at h
    simpa only [eq_comm] using h
  have hv₁_b'0 : ⟪v₁, b' 0⟫_ℝ = 1 := by simpa [R] using hb'_inner 0 0
  have hv₁_b'1 : ⟪v₁, b' 1⟫_ℝ = 0 := by simpa [R] using hb'_inner 0 1
  have hv₁_b'2 : ⟪v₁, b' 2⟫_ℝ = 0 := by simpa [R] using hb'_inner 0 2
  have hdv_b' : ∀ j : Fin 3, ⟪D.v, b' j⟫_ℝ = 0 := hb'.2.2
  have hφ_ex : ∀ m : Fin 3 → ℤ, ∃! m' : Fin 3 → ℤ, shift b m' = shift b' m := by
    intro m
    obtain ⟨m', hm'⟩ := hrange_eq ▸ Set.mem_range_self m
    exact ⟨m', hm', fun m'' hm'' => PeriodOrbits.shift_injective b P.normal.2.1 (hm''.trans hm'.symm)⟩
  have hφ_inv_ex : ∀ m' : Fin 3 → ℤ, ∃! m : Fin 3 → ℤ, shift b' m = shift b m' := by
    intro m'
    obtain ⟨m, hm⟩ := hrange_eq.symm ▸ Set.mem_range_self m'
    exact ⟨m, hm, fun m₁ hm₁ => PeriodOrbits.shift_injective b' hb'.2.1 (hm₁.trans hm.symm)⟩
  let φ : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun m => Classical.choose (hφ_ex m)
      invFun := fun m' => Classical.choose (hφ_inv_ex m')
      left_inv := fun m => PeriodOrbits.shift_injective b' hb'.2.1
        ((Classical.choose_spec (hφ_inv_ex (Classical.choose (hφ_ex m)))).1.trans
          (Classical.choose_spec (hφ_ex m)).1)
      right_inv := fun m' => PeriodOrbits.shift_injective b P.normal.2.1
        ((Classical.choose_spec (hφ_ex (Classical.choose (hφ_inv_ex m')))).1.trans
          (Classical.choose_spec (hφ_inv_ex m')).1) }
  have hφ_eq : ∀ m : Fin 3 → ℤ, shift b (φ m) = shift b' m :=
    fun m => (Classical.choose_spec (hφ_ex m)).1
  let J : Set (Fin 2 → ℤ) := Set.univ
  let c_ker : Frame2 := ![b' 1, b' 2]
  have hc_indep : LinearIndependent ℝ c_ker := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    have h0 : ∀ j : Fin 3, (![0, f 0, f 1] : Fin 3 → ℝ) j = 0 :=
      Fintype.linearIndependent_iff.mp hb'.2.1 ![0, f 0, f 1] (by
        simpa [c_ker, Fin.sum_univ_three, Fin.sum_univ_two] using hf)
    fin_cases i
    · simpa using h0 1
    · simpa using h0 2
  let toN (k : Fin 2 → ℤ) : ℤ := k 0 / 2
  let toFlag (k : Fin 2 → ℤ) : Bool := decide (k 0 % 2 ≠ 0)
  have hpar : ∀ k : Fin 2 → ℤ, 2 * toN k + (if toFlag k then 1 else 0) = k 0 := by
    intro k; dsimp [toN, toFlag]
    by_cases h : k 0 % 2 = 0 <;> simp [h] <;> omega
  let q : J → E4 := fun k =>
    (P.point (toN k.1) (toFlag k.1) - P.point 0 false +
      ((k.1 1 - zShift (toN k.1) (toFlag k.1) : ℤ) : ℝ) • b' 0) - shift2 a k.1
  let e_to : (Σ _ : J, Fin 2 → ℤ) → X.Site := fun ⟨k, m⟩ =>
    D.e (P.e (toN k.1, toFlag k.1),
      φ ![k.1 1 - zShift (toN k.1) (toFlag k.1), m 0, m 1])
  let e_inv : X.Site → (Σ _ : J, Fin 2 → ℤ) := fun s =>
    let idx := (D.e.symm s).1
    let m_old := (D.e.symm s).2
    let nf := P.e.symm idx
    let m' := φ.symm m_old
    ⟨⟨![2 * nf.1 + if nf.2 then 1 else 0, zShift nf.1 nf.2 + m' 0], trivial⟩, ![m' 1, m' 2]⟩
  have he_left : Function.LeftInverse e_inv e_to := by
    rintro ⟨⟨k, _⟩, m⟩
    dsimp [e_inv, e_to]
    simp only [Equiv.symm_apply_apply]
    have h1 : 2 * toN k + (if toFlag k then 1 else 0) = k 0 := hpar k
    have h2 : zShift (toN k) (toFlag k) + (k 1 - zShift (toN k) (toFlag k)) = k 1 := by omega
    have hk_eq : (![2 * toN k + if toFlag k then 1 else 0,
        zShift (toN k) (toFlag k) + (k 1 - zShift (toN k) (toFlag k))] : Fin 2 → ℤ) = k := by
      ext i; fin_cases i <;> simp [h1, h2]
    have hm_eq : (![m 0, m 1] : Fin 2 → ℤ) = m := by
      ext i; fin_cases i <;> rfl
    refine Sigma.ext (Subtype.ext hk_eq) ?_
    rw [heq_iff_eq]
    simpa [hk_eq] using hm_eq
  have he_right : Function.RightInverse e_inv e_to := by
    intro s
    dsimp [e_inv, e_to]
    set nf := P.e.symm (D.e.symm s).1
    set m' := φ.symm (D.e.symm s).2
    have hN : toN ![2 * nf.1 + if nf.2 then 1 else 0, zShift nf.1 nf.2 + m' 0] = nf.1 := by
      dsimp [toN]; cases nf.2 <;> simp <;> omega
    have hF : toFlag ![2 * nf.1 + if nf.2 then 1 else 0, zShift nf.1 nf.2 + m' 0] = nf.2 := by
      dsimp [toFlag]; cases nf.2 <;> simp <;> omega
    have hm_eq : (![zShift nf.1 nf.2 + m' 0 - zShift nf.1 nf.2, m' 1, m' 2] : Fin 3 → ℤ) = m' := by
      ext i; fin_cases i <;> simp
    rw [hN, hF, hm_eq]
    simp only [nf, m', Equiv.apply_symm_apply, Prod.mk.eta]
  let e : (Σ _ : J, Fin 2 → ℤ) ≃ X.Site := ⟨e_to, e_inv, he_left, he_right⟩
  have horth_a_of_w : ∀ x : E4, ⟪x, w₁⟫_ℝ = 0 → ⟪x, w₂⟫_ℝ = 0 → ∀ i : Fin 2, ⟪a i, x⟫_ℝ = 0 := by
    intro x h1 h2 i
    have hxdv : ⟪x, D.v⟫_ℝ = 0 := by
      unfold w₁ at h1
      rw [inner_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left hu0.ne'
    have hxv1 : ⟪x, v₁⟫_ℝ = 0 := by
      unfold w₂ at h2
      rw [inner_add_right, inner_smul_right, hxdv, mul_zero, add_zero] at h2
      exact h2
    rw [real_inner_comm]
    fin_cases i
    · change ⟪x, a₀⟫_ℝ = 0
      simp only [a₀, inner_sub_right, inner_smul_right, hxdv, hxv1, mul_zero, sub_self]
    · change ⟪x, a₁⟫_ℝ = 0
      simp only [a₁, inner_smul_right, hxv1, mul_zero]
  refine ⟨a, P.point 0 false, J, q, fun _ => c_ker, e, ha_indep, ha_covol,
    fun _ => hc_indep, ?_, ?_, ?_⟩
  · intro k i
    apply horth_a_of_w (q k)
    · unfold q
      rw [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        hw₁_pair (toN k.1) (toFlag k.1), hpar k.1]
      have hb'0_w1 : ⟪b' 0, w₁⟫_ℝ = 0 := by
        unfold w₁; rw [inner_smul_right, real_inner_comm, hdv_b' 0, mul_zero]
      have hsh_w1 : ⟪shift2 a k.1, w₁⟫_ℝ = (k.1 0 : ℝ) := by
        simp [shift2, Fin.sum_univ_two, a, inner_add_left, real_inner_smul_left,
          ha_dual.1, ha_dual.2.2.1]
      rw [hb'0_w1, mul_zero, add_zero, hsh_w1, sub_self]
    · unfold q
      rw [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        hzShift (toN k.1) (toFlag k.1)]
      have hb'0_w2 : ⟪b' 0, w₂⟫_ℝ = 1 := by
        unfold w₂
        rw [inner_add_right, inner_smul_right, real_inner_comm v₁ (b' 0), hv₁_b'0,
          real_inner_comm D.v (b' 0), hdv_b' 0, mul_zero, add_zero]
      have hsh_w2 : ⟪shift2 a k.1, w₂⟫_ℝ = (k.1 1 : ℝ) := by
        simp [shift2, Fin.sum_univ_two, a, inner_add_left, real_inner_smul_left,
          ha_dual.2.1, ha_dual.2.2.2]
      rw [hb'0_w2, mul_one, hsh_w2]
      push_cast; ring
  · intro _ i j
    apply horth_a_of_w (c_ker j)
    · unfold w₁; rw [inner_smul_right, real_inner_comm]
      fin_cases j <;> simp [c_ker, hdv_b' 1, hdv_b' 2]
    · unfold w₂; rw [inner_add_right, inner_smul_right, real_inner_comm v₁ _, real_inner_comm D.v _]
      fin_cases j <;> simp [c_ker, hv₁_b'1, hv₁_b'2, hdv_b' 1, hdv_b' 2]
  · intro k m
    change X.pos (e_to ⟨k, m⟩) = P.point 0 false + shift2 a k.1 + q k + shift2 c_ker m
    dsimp only [e_to]
    rw [D.pos, P.fixed, hφ_eq]
    change P.point (toN k.1) (toFlag k.1) +
        shift b' ![k.1 1 - zShift (toN k.1) (toFlag k.1), m 0, m 1] =
      P.point 0 false + shift2 a k.1 + q k + shift2 c_ker m
    simp only [shift, shift2, Fin.sum_univ_three, Fin.sum_univ_two, c_ker, q,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
    abel

/-- If `‖v₁‖ < √(1 - u²/16) / 2` for a shortest nonzero vector `v₁ ∈ spectrum3 D.v b`
and `√6 ≤ u ≤ √8`, then `X` satisfies `ParallelPlaneLattice X`. -/
theorem parallelPlaneLattice_of_small_b {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b)
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    {v₁ : E4} (hv₁ : v₁ ∈ spectrum3 D.v b) (hv₁0 : v₁ ≠ 0)
    (hmin : ∀ w ∈ spectrum3 D.v b, w ≠ 0 → ‖v₁‖ ≤ ‖w‖)
    (hb : ‖v₁‖ < Real.sqrt (1 - u ^ 2 / 16) / 2) :
    ParallelPlaneLattice X := by
  have hu : 2 ≤ u := by
    have : (2 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hu0 : 0 < u := by linarith
  have hu8_sq : u ^ 2 ≤ 8 := by
    have := pow_le_pow_left₀ hu0.le hu2 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at this
  have hp_pos : 0 < 1 - u ^ 2 / 16 := by linarith only [hu8_sq]
  have hb_sq : 4 * ‖v₁‖ ^ 2 < 1 - u ^ 2 / 16 := by
    have h1 := pow_lt_pow_left₀ hb (norm_nonneg v₁) (by norm_num : 2 ≠ 0)
    rw [div_pow, Real.sq_sqrt hp_pos.le] at h1
    linarith only [h1]
  have hub_le : u * ‖v₁‖ ≤ 1 := by
    have h1 : (u * ‖v₁‖) ^ 2 < u ^ 2 * (1 - u ^ 2 / 16) / 4 := by
      have hu2_pos : 0 < u ^ 2 := by positivity
      have := mul_lt_mul_of_pos_left hb_sq hu2_pos
      linarith only [this]
    have h2 : u ^ 2 * (1 - u ^ 2 / 16) / 4 ≤ 1 := by
      nlinarith [sq_nonneg (u ^ 2 / 4 - 2)]
    have h3 : (u * ‖v₁‖) ^ 2 ≤ 1 := by linarith
    nlinarith [mul_nonneg hu0.le (norm_nonneg v₁)]
  obtain ⟨hτ_eq, s₁, hs₁_sig, hoff1⟩ := half_stagger_of_small_b P hu hu8_sq ht hg hv₁ hv₁0 hb_sq
  exact parallelPlaneLattice_of_half_stagger P hu0 hτ_eq hv₁ hv₁0 hmin hub_le hs₁_sig hoff1

end HeightTransforms.Section4
