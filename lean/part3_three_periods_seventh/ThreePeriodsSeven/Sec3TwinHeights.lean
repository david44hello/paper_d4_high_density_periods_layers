-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Defs
public import FourierGaps.DoubleStack
public import FourierGaps.LowerLabel
public import FourierGaps.TwoLabels

/-!
# Section 3: The two height progressions and reduction to `b ≥ R / 2`
Version 1.00. Applies **G** §8.1 (`twin_heights`) using Eq. (1) to obtain a
`DoubleStack D b`, then reduces to `‖v₁‖ ≥ R / 2` by applying **K** Part II
(`PlanarBravaisClassification`) in the half-stagger case `b < R / 2`.
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps Line Real
open scoped InnerProductSpace Classical ComplexConjugate Matrix

/-- Section 3 (first half): given a three-period unit-gap configuration of covolume `2u`
with `2 ≤ u` and a shortest nonzero reciprocal vector `x` satisfying Eq. (1)
`‖x‖² < 1 - (u/2 - 1/2)²`, the heights form two progressions `DoubleStack D b`. -/
theorem double_stack_of_bound {X : Config} {u : ℝ} (hu : 2 ≤ u)
    (D : Stack X u) (b : Frame) (hfix : ∀ i, D.b i = b)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    {x : E4} (hx : x ∈ spectrum3 D.v b) (hx0 : x ≠ 0)
    (heq1 : ‖x‖ ^ 2 < 1 - (u / 2 - 1 / 2) ^ 2) :
    Nonempty (DoubleStack D b) := by
  have hu0 : 0 < u := by linarith only [hu]
  have h1x : ‖x‖ ^ 2 < 1 := by nlinarith only [heq1, sq_nonneg (u / 2 - 1 / 2)]
  have hx1 : ‖x‖ < 1 := by nlinarith only [h1x, norm_nonneg x]
  have hh : Real.sqrt (1 - ‖x‖ ^ 2) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_one, by nlinarith only [sq_nonneg ‖x‖]⟩
  have hr : u - 1 < 2 * Real.sqrt (1 - ‖x‖ ^ 2) := by
    have hpos : 0 ≤ (u - 1) / 2 := by linarith only [hu]
    have hsq : ((u - 1) / 2) ^ 2 < 1 - ‖x‖ ^ 2 := by linarith only [heq1]
    have hlt := Real.lt_sqrt_of_sq_lt hsq
    linarith only [hlt]
  have hw (j : D.I) : ‖D.mode x j‖ = 1 := by
    rw [Stack.mode, hfix, modeAt, ite_eq_left hx, phase_norm]
  obtain ⟨t, τ, hτ, hτ', e, he'⟩ := twin_heights hu hh hr (D.bounded ht) hw
    (D.unweighted hu0 ht hg) (D.weighted hu0 ht hg hx.1 hx0 hx1)
  exact ⟨⟨hfix, t, τ, hτ, hτ', e, he'⟩⟩

/-- Helper: for `0 < δ < 1`, if `freq k δ = -1` with `k = 1` or `k = -1`, then `δ = 1 / 2`. -/
private lemma delta_eq_half_of_freq_pm1 {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {k : ℝ} (hk : k = 1 ∨ k = -1) (hf : freq k (δ : ℂ) = -1) : δ = 1 / 2 := by
  have hre : Real.cos (2 * Real.pi * (k * δ)) = -1 := by
    have h := congrArg Complex.re hf
    simp only [freq, Complex.neg_re, Complex.one_re] at h
    have hexp : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (δ : ℂ))).re =
        Real.cos (2 * Real.pi * (k * δ)) := by
      have harg : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (δ : ℂ)) =
          ((2 * Real.pi * (k * δ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    linarith
  have hcos := Real.cos_eq_neg_one_iff.mp hre
  obtain ⟨m, hm⟩ := hcos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases hk with rfl | rfl
  · -- `2π δ = π + 2π m` => `δ = 1/2 + m`
    have heq : δ = 1 / 2 + (m : ℝ) := by
      have : 2 * Real.pi * (1 * δ - (1 / 2 + (m : ℝ))) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (by positivity)
      linarith
    have hm0 : m = 0 := by
      have hlo : (-1 : ℝ) < (m : ℝ) := by linarith
      have hhi : (m : ℝ) < 1 := by linarith
      have hlo' : (-1 : ℤ) < m := by exact_mod_cast hlo
      have hhi' : m < (1 : ℤ) := by exact_mod_cast hhi
      omega
    subst hm0; simp [heq]
  · -- `-2π δ = π + 2π m` => `-δ = 1/2 + m`
    have heq : -δ = 1 / 2 + (m : ℝ) := by
      have : 2 * Real.pi * (-1 * δ - (1 / 2 + (m : ℝ))) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left (by positivity)
      linarith
    have hm1 : m = -1 := by
      have hlo : (-2 : ℝ) < (m : ℝ) := by linarith
      have hhi : (m : ℝ) < 0 := by linarith
      have hlo' : (-2 : ℤ) < m := by exact_mod_cast hlo
      have hhi' : m < (0 : ℤ) := by exact_mod_cast hhi
      omega
    subst hm1; push_cast at heq; linarith

/-- Helper: `freq a (b + c) = freq a b * freq a c`. -/
private lemma freq_add_right (a b c : ℝ) :
    freq a ((b + c : ℝ) : ℂ) = freq a (b : ℂ) * freq a (c : ℂ) := by
  simp only [freq, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Helper: `freq (-a) b = freq (-b) a`. -/
private lemma freq_neg_swap (a b : ℝ) :
    freq (-a) (b : ℂ) = freq (-b) (a : ℂ) := by
  simp only [freq]; congr 1; push_cast; ring

/-- Section 3 (second half): reduction to `b ≥ R / 2` via **K** Part II
(`PlanarBravaisClassification`). For `2 ≤ u`, `u² ≤ 7`, and shortest nonzero `x ∈ spectrum3 D.v b`,
either `(1 - u²/16) / 4 ≤ ‖x‖²` or `X.Rigid`. -/
theorem first_lower_or_rigid {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b) (hu : 2 ≤ u) (hu7 : u ^ 2 ≤ 7)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hK : PlanarBravaisClassification)
    {x : E4} (hx : x ∈ spectrum3 D.v b) (hm : MinLength (spectrum3 D.v b) ‖x‖) :
    (1 - u ^ 2 / 16) / 4 ≤ ‖x‖ ^ 2 ∨ X.Rigid := by
  by_cases hge : (1 - u ^ 2 / 16) / 4 ≤ ‖x‖ ^ 2
  · exact Or.inl hge
  right
  push Not at hge
  have hu0 : 0 < u := by linarith only [hu]
  have hq : 0 < u / 2 := half_pos hu0
  have hn : x ≠ 0 := norm_pos_iff.mp hm.1
  have h2 : ‖x + x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq]; ring
  have hn2 : x + x ≠ 0 :=
    norm_pos_iff.mp (by nlinarith only [h2, norm_pos_iff.mpr hn, norm_nonneg (x + x)])
  have hxx : x + x ∈ spectrum3 D.v b := spectrum3_add hx hx
  have hs1 : ‖x‖ ^ 2 < 1 - u ^ 2 / 16 := by linarith only [hge, sq_nonneg ‖x‖]
  have hs2 : ‖x + x‖ ^ 2 < 1 - u ^ 2 / 16 := by linarith only [hge, h2]
  have hno (c : ℂ) (h1 : P.seq x false 0 + P.seq x true 0 * c = 0)
      (h2' : P.seq (x + x) false 0 + P.seq (x + x) true 0 * (c * c) = 0) : False := by
    rw [P.seq_add, P.seq_add, mul_mul_mul_comm (P.seq x true 0), eq_neg_of_add_eq_zero_right h1,
      neg_mul_neg, ← two_mul] at h2'
    exact (mul_ne_zero two_ne_zero (mul_ne_zero (phase4_nz _ _) (phase4_nz _ _))) h2'
  rcases P.lower.eq_or_lt with hp | hp
  · exfalso
    exact hno 1 (by rw [mul_one]; exact P.short_cancel hu ht hg hp.symm hx hn hs1 0)
      (by rw [one_mul, mul_one]; exact P.short_cancel hu ht hg hp.symm hxx hn2 hs2 0)
  -- Distinct heights (`0 < P.τ`): extract pure mode `t` with `|t| < 1/2`!
  obtain ⟨hr1, hrad1, hr1'⟩ := DoubleStack.cutoff hu hs1
  obtain ⟨hr2, hrad2, _⟩ := DoubleStack.cutoff hu hs2
  have hg1 := P.gap hu0 ht hg hx hn hr1
  have hg2 := P.gap hu0 ht hg hxx hn2 hr2
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_between (show 1 - DoubleStack.radius u x < 1 / 2 by linarith only [hrad1])
  obtain ⟨t, ht_abs, ha, hb'⟩ := double_phase (mul_pos hq hp) (P.delta_lt hu0)
    (P.seq_unit x false) (P.seq_unit x true) hg1 hr1' hr_lo hr_hi
  have ht_half : |t| < 1 / 2 := ht_abs.trans_lt hr_hi
  have hsign1 : P.seq x false 0 + P.seq x true 0 * freq (-P.delta) (t : ℂ) = 0 :=
    double_sign hg1 ha hb' (ht_half.trans hrad1)
  have hf2 : ∀ (k : ℤ) (i : Bool),
      (∀ n, P.seq x i n = P.seq x i 0 * freq t (n : ℂ)) →
      ∀ n, P.seq (x + x) i n = P.seq (x + x) i 0 * freq (t + t + (k : ℝ)) (n : ℂ) := by
    intro k i he n
    rw [P.seq_add, he n, P.seq_add, freq_add, freq_add, mul_mul_mul_comm]
    have hfk : freq (k : ℝ) (n : ℂ) = 1 := by
      rw [freq]
      have : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) * (n : ℂ) =
          ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this]; exact Complex.exp_int_mul_two_pi_mul_I _
    rw [hfk, mul_one]
  -- Pick `k ∈ {0, -1, 1}` so `|t + t + k| < radius u (x + x)`!
  have hdelta_half : P.delta = 1 / 2 := by
    by_cases h0 : |t + t| < DoubleStack.radius u (x + x)
    · exfalso
      have hsign2 := double_sign hg2
        (by simpa using hf2 0 false ha) (by simpa using hf2 0 true hb') h0
      rw [freq_add_right] at hsign2
      exact hno _ hsign1 hsign2
    · push Not at h0
      have hcase : (|t + t + (-1 : ℤ)| < DoubleStack.radius u (x + x)) ∨
          (|t + t + (1 : ℤ)| < DoubleStack.radius u (x + x)) := by
        obtain ⟨hlo, hhi⟩ := abs_lt.mp ht_half
        rcases le_or_gt 0 (t + t) with hnn | hneg
        · left
          rw [abs_of_nonneg hnn] at h0
          push_cast
          have : |t + t + -1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        · right
          rw [abs_of_neg hneg] at h0
          push_cast
          have : |t + t + 1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
      have get_delta : ∀ (k : ℤ), (k = 1 ∨ k = -1) →
          |t + t + (k : ℝ)| < DoubleStack.radius u (x + x) → P.delta = 1 / 2 := by
        intro k hk hlt
        have hsign2 := double_sign hg2 (hf2 k false ha) (hf2 k true hb') hlt
        rw [P.seq_add, P.seq_add, freq_add_right, freq_add_right] at hsign2
        have h1' : P.seq x false 0 = -(P.seq x true 0 * freq (-P.delta) (t : ℂ)) :=
          eq_neg_of_add_eq_zero_left hsign1
        rw [h1'] at hsign2
        have hfact : (P.seq x true 0 * freq (-P.delta) (t : ℂ)) ^ 2 *
            (1 + freq (-P.delta) ((k : ℝ) : ℂ)) = 0 := by
          linear_combination hsign2
        have hnz : (P.seq x true 0 * freq (-P.delta) (t : ℂ)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (mul_ne_zero (phase4_nz _ _) (Complex.exp_ne_zero _))
        have hfk : freq (-(k : ℝ)) (P.delta : ℂ) = -1 := by
          rw [← freq_neg_swap]
          have := (mul_eq_zero.mp hfact).resolve_left hnz
          linear_combination this
        exact delta_eq_half_of_freq_pm1 (mul_pos hq hp) (P.delta_lt hu0)
          (by rcases hk with rfl | rfl <;> simp) hfk
      rcases hcase with h_m1 | h_p1
      · exact get_delta (-1) (Or.inr rfl) (by simpa using h_m1)
      · exact get_delta 1 (Or.inl rfl) (by simpa using h_p1)
  -- Now `P.delta = 1 / 2` (so `P.τ = 1 / u`), and we construct `PlanarBravaisPlanes X`!
  have hτ_eq : P.τ = 1 / u := by
    have : u / 2 * P.τ = 1 / 2 := hdelta_half
    field_simp at this ⊢; linarith
  -- Construct the transverse 2-frame `a` and dual basis `![g 0, g 1, g 2]` of `H = range (shift b)`!
  obtain ⟨hr_norm, hr_vol, hr_range, hr_dual⟩ := reciprocal_frame P.normal
  have hx_rec : x ∈ Set.range (shift (reciprocal D.v b)) := hr_range ▸ hx
  have hm_rec : MinLength (Set.range (shift (reciprocal D.v b))) ‖x‖ := hr_range ▸ hm
  obtain ⟨p', hp', hp'0, _, hpm', _, _, _, _⟩ := frame_minimum hr_norm.2.1 hx_rec hm_rec
  obtain ⟨q', hq', _, _, _, _⟩ := frame_partner hr_norm.2.1 hx_rec hm_rec hp' hp'0 (fun w hw hw0 => by
    linarith only [hpm' _ hw hw0, norm_pos_iff.mpr hw0])
  have hnorm_xpq : NormalFrame D.v ![x, p', q'] := normal_same hr_norm hq'
  let g : Frame := reciprocal D.v ![x, p', q']
  obtain ⟨hg_norm, hg_vol, hg_range, _⟩ := reciprocal_frame hnorm_xpq
  -- Verify `Set.range (shift g) = Set.range (shift b)` directly from `hq'.2` and `reciprocal_frame`!
  have hg_same_H : Set.range (shift g) = Set.range (shift b) := by
    rw [hg_range, ← hr_dual]
    ext w
    simp only [spectrum3, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hwv, hwi⟩
      choose cw hcw using hwi
      refine ⟨hwv, fun j => ?_⟩
      have hj : reciprocal D.v b j ∈ Set.range (shift ![x, p', q']) := by
        rw [hq'.2]; exact LayerFrame.mem _ j
      obtain ⟨m, hm'⟩ := hj
      rw [← hm', shift, inner_sum]
      refine ⟨∑ i : Fin 3, m i * cw i, ?_⟩
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, hcw i]
    · rintro ⟨hwv, hwi⟩
      choose cw hcw using hwi
      refine ⟨hwv, fun j => ?_⟩
      have hj : ![x, p', q'] j ∈ Set.range (shift (reciprocal D.v b)) := by
        rw [← hq'.2]; exact LayerFrame.mem _ j
      obtain ⟨m, hm'⟩ := hj
      rw [← hm', shift, inner_sum]
      refine ⟨∑ i : Fin 3, m i * cw i, ?_⟩
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, hcw i]
  -- Now we have a bijection `eH : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ)` such that `shift b (eH m) = shift g m`!
  have he_H : ∃ eH : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ), ∀ m, shift b (eH m) = shift g m := by
    have hinj_b : Function.Injective (shift b) := PeriodOrbits.shift_injective b P.normal.2.1
    have hinj_g : Function.Injective (shift g) := PeriodOrbits.shift_injective g hg_norm.2.1
    have hto : ∀ m, ∃ n, shift b n = shift g m := fun m => by
      have : shift g m ∈ Set.range (shift b) := hg_same_H ▸ Set.mem_range_self m
      exact this
    have hof : ∀ n, ∃ m, shift g m = shift b n := fun n => by
      have : shift b n ∈ Set.range (shift g) := hg_same_H.symm ▸ Set.mem_range_self n
      exact this
    choose fto hfto using hto
    choose fof hfof using hof
    refine ⟨⟨fto, fof, fun m => hinj_g (by rw [hfof, hfto]), fun n => hinj_b (by rw [hfto, hfof])⟩, hfto⟩
  obtain ⟨eH, heH⟩ := he_H
  -- Check phase of `P.point (eK.symm k) - P.point 0 false` along `x`!
  let kIdx (ni : ℤ × Bool) : ℤ := 2 * ni.1 + if ni.2 then 1 else 0
  let ofK (k : ℤ) : ℤ × Bool := (k / 2, k % 2 ≠ 0)
  let eK : ℤ × Bool ≃ ℤ :=
    ⟨kIdx, ofK,
      fun ⟨n, i⟩ => by (cases i <;> simp [kIdx, ofK]); omega,
      fun k => by simp [kIdx, ofK]; split_ifs <;> omega⟩
  have hphase_k : ∀ k : ℤ,
      ∃ r0 : ℤ, ⟪P.point (eK.symm k).1 (eK.symm k).2 - P.point 0 false, x⟫_ℝ =
        (t + 1) / 2 * (k : ℝ) + (r0 : ℝ) := by
    intro k
    rcases hni : eK.symm k with ⟨n, i⟩
    have hk_eq : k = 2 * n + if i then 1 else 0 := by
      have h1 := eK.apply_symm_apply k
      rw [hni] at h1
      exact h1.symm
    have hph : phase4 (P.point n i - P.point 0 false) x =
        freq ((t + 1) / 2) (k : ℂ) := by
      rw [sub_eq_add_neg, phase4_left_add]
      have hneg : phase4 (-P.point 0 false) x = (P.seq x false 0)⁻¹ := by
        simp [DoubleStack.seq, phase4, inner_neg_left, Complex.exp_neg]
      rw [hneg]
      change P.seq x i n * (P.seq x false 0)⁻¹ = _
      have hseq0_nz : P.seq x false 0 ≠ 0 := phase4_nz _ _
      cases i
      · rw [ha n, mul_right_comm, mul_inv_cancel₀ hseq0_nz, one_mul]
        rw [hk_eq]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [freq, freq]
        have hdiff : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (n : ℂ) -
            2 * (Real.pi : ℂ) * Complex.I * (((t + 1) / 2 : ℝ) : ℂ) * ((2 * n : ℤ) : ℂ) =
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        have := congrArg Complex.exp hdiff
        rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I] at this
        exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp this
      · rw [hb' n]
        have htrue : P.seq x true 0 = -(P.seq x false 0 * freq (1 / 2) (t : ℂ)) := by
          have h1 := eq_neg_of_add_eq_zero_right hsign1
          rw [hdelta_half] at h1
          have hmul : freq (-(1 / 2 : ℝ)) (t : ℂ) * freq (1 / 2) (t : ℂ) = 1 := by
            rw [← freq_add, neg_add_cancel, freq]; simp
          have := congrArg (fun z => z * freq (1 / 2) (t : ℂ)) h1
          simp only [mul_assoc, hmul, mul_one, neg_mul] at this
          exact this
        have hsimp : P.seq x true 0 * freq t (n : ℂ) * (P.seq x false 0)⁻¹ =
            -(freq (1 / 2) (t : ℂ) * freq t (n : ℂ)) := by
          rw [htrue]; field_simp [hseq0_nz]
        rw [hsimp]
        rw [hk_eq]; simp only [↓reduceIte]
        rw [freq, freq, freq]
        rw [← Complex.exp_add]
        have hpi_i : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
        rw [← neg_one_mul, ← hpi_i, ← Complex.exp_add]
        have hdiff : (Real.pi * Complex.I + (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (n : ℂ))) -
            2 * (Real.pi : ℂ) * Complex.I * (((t + 1) / 2 : ℝ) : ℂ) * ((2 * n + 1 : ℤ) : ℂ) =
            ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        have := congrArg Complex.exp hdiff
        rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I] at this
        exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp this
    have hdiv1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((⟪P.point n i - P.point 0 false, x⟫_ℝ - (t + 1) / 2 * (k : ℝ) : ℝ) : ℂ)) = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I *
          ((⟪P.point n i - P.point 0 false, x⟫_ℝ - (t + 1) / 2 * (k : ℝ) : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (⟪P.point n i - P.point 0 false, x⟫_ℝ : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (((t + 1) / 2 : ℝ) : ℂ) * (k : ℂ) := by push_cast; ring
      rw [harg, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
      exact hph
    obtain ⟨r0, hr0⟩ := (exp_two_pi_I_mul_real_eq_one_iff _).mp hdiv1
    exact ⟨r0, by linarith⟩
  choose r0 hr0 using hphase_k
  -- Now define `a : Frame2`, `t₀`, `S = Set.univ`, `q`, `f`, and `e` for `PlanarBravaisPlanes X`!
  let a : Frame2 := fun j => match j with
    | 0 => (1 / u) • D.v + ((t + 1) / (2 * ‖x‖ ^ 2)) • x
    | 1 => (1 / ‖x‖ ^ 2) • x
  let f₀ : Frame2 := fun j => match j with | 0 => g 1 | 1 => g 2
  let t₀ : E4 := P.point 0 false
  let S : Set (Fin 2 → ℤ) := Set.univ
  -- For `m : Fin 2 → ℤ` with `k = m 0`, `r = m 1`:
  -- Site `(eK.symm k, eH ![r - r0 k, l 0, l 1])` has position:
  -- `P.point (eK.symm k) + (r - r0 k) • g 0 + l 0 • g 1 + l 1 • g 2`
  -- Decompose `P.point (eK.symm k) - t₀ + (r - r0 k) • g 0` into `span {D.v, x}` + `{D.v, x}ᗮ`:
  -- Its `D.v`-component is `k / u`.
  -- Its `x`-component is `((t+1)/2 * k + r0 k + (r - r0 k)) / ‖x‖^2 = ((t+1)/2 * k + r) / ‖x‖^2`!
  -- So its projection onto `span {D.v, x}` is EXACTLY `k • a 0 + r • a 1 = shift2 a ![k, r]`!!
  -- And the remainder `q m` is `P.point (eK.symm k) - t₀ - (k / u) • D.v - (((t+1)/2 * k + r0 k) / ‖x‖^2) • x + (r - r0 k) • (g 0 - (1 / ‖x‖^2) • x)`!
  -- Notice `q m` is orthogonal to BOTH `D.v` AND `x`, hence orthogonal to `a 0` and `a 1`!!
  let q : S → E4 := fun m =>
    let k := m.1 0
    let r := m.1 1
    (P.point (eK.symm k).1 (eK.symm k).2 - t₀ + ((r - r0 k : ℤ) : ℝ) • g 0) - shift2 a m.1
  let f : S → Frame2 := fun _ => f₀
  -- Bijection `(Σ _m : S, Fin 2 → ℤ) ≃ X.Site`
  let toSite : (Σ _m : S, Fin 2 → ℤ) → X.Site := fun ⟨m, l⟩ =>
    let ni := eK.symm (m.1 0)
    let coords : Fin 3 → ℤ := fun j => match j with
      | 0 => m.1 1 - r0 (m.1 0) | 1 => l 0 | 2 => l 1
    D.e (P.e ni, eH coords)
  let ofSite : X.Site → (Σ _m : S, Fin 2 → ℤ) := fun s =>
    let ⟨iD, nH⟩ := D.e.symm s
    let ni := P.e.symm iD
    let k := eK ni
    let coords := eH.symm nH
    let m : Fin 2 → ℤ := fun j => match j with | 0 => k | 1 => coords 0 + r0 k
    let l : Fin 2 → ℤ := fun j => match j with | 0 => coords 1 | 1 => coords 2
    ⟨⟨m, trivial⟩, l⟩
  have h_left : Function.LeftInverse ofSite toSite := by
    rintro ⟨⟨m, hm⟩, l⟩
    apply Sigma.ext
    · apply Subtype.ext
      funext j
      fin_cases j
      · simp [ofSite, toSite]
      · simp [ofSite, toSite]
    · apply heq_of_eq
      funext j
      fin_cases j <;> simp [ofSite, toSite]
  have h_right : Function.RightInverse ofSite toSite := by
    intro s
    simp only [toSite, ofSite]
    have h1 : (fun j : Fin 3 => match j with
        | 0 => eH.symm (D.e.symm s).2 0 + r0 (eK (P.e.symm (D.e.symm s).1)) -
            r0 (eK (P.e.symm (D.e.symm s).1))
        | 1 => eH.symm (D.e.symm s).2 1
        | 2 => eH.symm (D.e.symm s).2 2) = eH.symm (D.e.symm s).2 := by
      funext j; fin_cases j <;> simp
    rw [Equiv.symm_apply_apply, h1, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  have hx_norm_pos : 0 < ‖x‖ ^ 2 := pow_pos hm.1 2
  have hxv : ⟪D.v, x⟫_ℝ = 0 := hx.1
  have hvx : ⟪x, D.v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hxv
  have hv_sq : ⟪D.v, D.v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, D.unit, one_pow]
  have hx_sq : ⟪x, x⟫_ℝ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have hPBP : PlanarBravaisPlanes X := by
    refine ⟨a, t₀, S, q, f, ⟨toSite, ofSite, h_left, h_right⟩, ?_, ?_, ?_, ?_⟩
    · -- LinearIndependent ℝ a
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hdv := congrArg (fun w => ⟪D.v, w⟫_ℝ) hc
      simp only [Fin.sum_univ_two, a, inner_add_right, real_inner_smul_right,
        inner_zero_right, hv_sq, hxv, mul_zero, mul_one, add_zero] at hdv
      have hc0 : c 0 = 0 := (mul_eq_zero.mp hdv).resolve_right (by positivity)
      have hdx := congrArg (fun w => ⟪x, w⟫_ℝ) hc
      simp only [Fin.sum_univ_two, a, hc0, zero_smul, zero_add, real_inner_smul_right,
        inner_zero_right, hx_sq] at hdx
      have hc1 : c 1 = 0 := (mul_eq_zero.mp hdx).resolve_right (by field_simp; norm_num)
      intro j; fin_cases j <;> assumption
    · -- `1 ≤ covol2 a`!
      have hdet : Matrix.det (Matrix.of fun i j : Fin 2 => ⟪a i, a j⟫_ℝ) = 1 / (u ^ 2 * ‖x‖ ^ 2) := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, a, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hv_sq, hx_sq, hxv, hvx]
        field_simp
        ring
      rw [covol2, hdet]
      have hux : u ^ 2 * ‖x‖ ^ 2 < 1 := by
        have h1 : u ^ 2 * (1 - u ^ 2 / 16) / 4 ≤ 63 / 64 := by nlinarith only [hu, hu7]
        have h2 : u ^ 2 * ‖x‖ ^ 2 < u ^ 2 * ((1 - u ^ 2 / 16) / 4) :=
          mul_lt_mul_of_pos_left hge (sq_pos_of_pos hu0)
        linarith
      have hge1 : 1 ≤ 1 / (u ^ 2 * ‖x‖ ^ 2) :=
        (one_le_div (mul_pos (sq_pos_of_pos hu0) hx_norm_pos)).mpr hux.le
      exact Real.one_le_sqrt.mpr hge1
    · -- Fiber linear independence and orthogonality
      intro m
      refine ⟨?_, ?_, ?_⟩
      · -- LinearIndependent ℝ f₀
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrArg (fun w => ⟪![x, p', q'] 1, w⟫_ℝ) hc
        have h1 := congrArg (fun w => ⟪![x, p', q'] 2, w⟫_ℝ) hc
        have hd11 : ⟪![x, p', q'] 1, g 1⟫_ℝ = 1 := by
          rw [real_inner_comm]; simpa [g] using hnorm_xpq.reciprocal_inner 1 1
        have hd12 : ⟪![x, p', q'] 1, g 2⟫_ℝ = 0 := by
          rw [real_inner_comm]; simpa [g] using hnorm_xpq.reciprocal_inner 2 1
        have hd21 : ⟪![x, p', q'] 2, g 1⟫_ℝ = 0 := by
          rw [real_inner_comm]; simpa [g] using hnorm_xpq.reciprocal_inner 1 2
        have hd22 : ⟪![x, p', q'] 2, g 2⟫_ℝ = 1 := by
          rw [real_inner_comm]; simpa [g] using hnorm_xpq.reciprocal_inner 2 2
        simp only [f, f₀, Fin.sum_univ_two, inner_add_right, real_inner_smul_right,
          inner_zero_right, hd11, hd12, hd21, hd22] at h0 h1
        intro j; match j with
        | 0 => linarith
        | 1 => linarith
      · -- `∀ i, ⟪q m, a i⟫_ℝ = 0`: suffices `⟪D.v, q m⟫ = 0` and `⟪x, q m⟫ = 0`!
        have hqv : ⟪D.v, q m⟫_ℝ = 0 := by
          have hg0v : ⟪D.v, g 0⟫_ℝ = 0 := hg_norm.2.2 0
          have hht : ⟪D.v, P.point (eK.symm (m.1 0)).1 (eK.symm (m.1 0)).2⟫_ℝ - ⟪D.v, t₀⟫_ℝ =
              (m.1 0 : ℝ) / u := by
            have hk_eq := eK.apply_symm_apply (m.1 0)
            rcases h2b : eK.symm (m.1 0) with ⟨n, b2⟩
            rw [h2b] at hk_eq
            change ⟪D.v, P.point n b2⟫_ℝ - ⟪D.v, P.point 0 false⟫_ℝ = (m.1 0 : ℝ) / u
            rw [P.point_height, P.point_height, hτ_eq]
            cases b2
            · simp only [eK, Equiv.coe_fn_mk, kIdx, Bool.false_eq_true, ↓reduceIte, add_zero] at hk_eq ⊢
              rw [← hk_eq]; push_cast; field_simp; ring
            · simp only [eK, Equiv.coe_fn_mk, kIdx, Bool.false_eq_true, ↓reduceIte, add_zero] at hk_eq ⊢
              rw [← hk_eq]; push_cast; field_simp; ring
          simp only [q, shift2, Fin.sum_univ_two, a, inner_sub_right, inner_add_right,
            real_inner_smul_right, hv_sq, hxv, hg0v]
          have hmul1 : ((m.1 0 : ℤ) : ℝ) * (1 / u * 1 + (t + 1) / (2 * ‖x‖ ^ 2) * 0) = (m.1 0 : ℝ) / u := by ring
          linarith
        have hqx : ⟪x, q m⟫_ℝ = 0 := by
          have hg0x : ⟪x, g 0⟫_ℝ = 1 := by
            rw [real_inner_comm]; simpa [g] using hnorm_xpq.reciprocal_inner 0 0
          have hpx : ⟪x, P.point (eK.symm (m.1 0)).1 (eK.symm (m.1 0)).2⟫_ℝ - ⟪x, t₀⟫_ℝ =
              (t + 1) / 2 * (m.1 0 : ℝ) + (r0 (m.1 0) : ℝ) := by
            have := hr0 (m.1 0)
            rw [← inner_sub_right, real_inner_comm]
            exact this
          have hc1 : (t + 1) / (2 * ‖x‖ ^ 2) * ‖x‖ ^ 2 = (t + 1) / 2 := by field_simp
          have hc2 : 1 / ‖x‖ ^ 2 * ‖x‖ ^ 2 = 1 := by field_simp
          simp only [q, shift2, Fin.sum_univ_two, a, inner_sub_right, inner_add_right,
            real_inner_smul_right, hx_sq, hvx, hg0x, mul_zero, zero_add, hc1, hc2, mul_one]
          push_cast
          linarith
        intro i
        match i with
        | 0 =>
          simp only [a, inner_add_right, real_inner_smul_right,
            real_inner_comm D.v (q m), real_inner_comm x (q m), hqv, hqx, mul_zero, add_zero]
        | 1 =>
          simp only [a, real_inner_smul_right, real_inner_comm x (q m), hqx, mul_zero]
      · -- `∀ j i, ⟪f m j, a i⟫_ℝ = 0`
        have hg1v : ⟪D.v, g 1⟫_ℝ = 0 := hg_norm.2.2 1
        have hg2v : ⟪D.v, g 2⟫_ℝ = 0 := hg_norm.2.2 2
        have hg1x : ⟪x, g 1⟫_ℝ = 0 := by
          rw [real_inner_comm]; simpa [g] using hnorm_xpq.reciprocal_inner 1 0
        have hg2x : ⟪x, g 2⟫_ℝ = 0 := by
          rw [real_inner_comm]; simpa [g] using hnorm_xpq.reciprocal_inner 2 0
        intro j i
        match j, i with
        | 0, 0 =>
          simp only [f, f₀, a, inner_add_right, real_inner_smul_right,
            real_inner_comm D.v (g 1), real_inner_comm x (g 1), hg1v, hg1x, mul_zero, add_zero]
        | 0, 1 =>
          simp only [f, f₀, a, real_inner_smul_right, real_inner_comm x (g 1), hg1x, mul_zero]
        | 1, 0 =>
          simp only [f, f₀, a, inner_add_right, real_inner_smul_right,
            real_inner_comm D.v (g 2), real_inner_comm x (g 2), hg2v, hg2x, mul_zero, add_zero]
        | 1, 1 =>
          simp only [f, f₀, a, real_inner_smul_right, real_inner_comm x (g 2), hg2x, mul_zero]
    · -- Position identity
      intro m l
      simp only [Equiv.coe_fn_mk, toSite, D.pos, P.fixed]
      rw [heH]
      have hpt : D.p (P.e (eK.symm (m.1 0))) = P.point (eK.symm (m.1 0)).1 (eK.symm (m.1 0)).2 := rfl
      rw [hpt]
      simp only [q, f, f₀, shift, shift2, Fin.sum_univ_three, Fin.sum_univ_two]
      abel
  exact hK X hPBP ht hg

end ThreePeriodsSeven
