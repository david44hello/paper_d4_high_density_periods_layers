-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.PartV_Kernel
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Part V.3: Soundness bridge from `PartVCert` to real `gainL` and `d₀`
Version 1.00. Proves that the kernel-verified integer subdivision tree `fullTree`
eliminates every real parameter pair `(x, y)` outside the retained triangular box
`[2/3 - 0.001, 2/3 + 0.001]` under the Part V.2 single-label and attenuated double-label
gain inequalities.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartVSoundness

open Real RotationsPlanar PartVCert

private lemma isSqrtFloor_spec {r v : Int} (h : isSqrtFloor r v = true) :
    0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ Real.sqrt (v : ℝ) ∧ Real.sqrt (v : ℝ) < (r : ℝ) + 1 := by
  simp only [isSqrtFloor, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr0, hlo⟩, hhi⟩ := h
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hlo_r : (r : ℝ) ^ 2 ≤ (v : ℝ) := by
    have : ((r * r : Int) : ℝ) ≤ (v : ℝ) := by exact_mod_cast hlo
    simpa [sq] using this
  have hhi_r : (v : ℝ) < ((r : ℝ) + 1) ^ 2 := by
    have : (v : ℝ) < (((r + 1) * (r + 1) : Int) : ℝ) := by exact_mod_cast hhi
    simpa [sq] using this
  have hv_nn : (0 : ℝ) ≤ (v : ℝ) := le_trans (sq_nonneg _) hlo_r
  refine ⟨hr_nn, ?_, ?_⟩
  · nlinarith only [hlo_r, hr_nn, Real.sq_sqrt hv_nn, Real.sqrt_nonneg (v : ℝ)]
  · nlinarith only [hhi_r, hr_nn, Real.sq_sqrt hv_nn, Real.sqrt_nonneg (v : ℝ)]

private lemma int_ediv_le_div {a b : Int} (hb : 0 < b) :
    ((a / b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb_r]
  have hmul : (a / b) * b ≤ a := by
    have := Int.ediv_mul_le a hb.ne'
    linarith
  have hmul_r : ((a / b : Int) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

private lemma div_le_ceilRatio {num den : Int} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ (ceilRatio num den : ℝ) := by
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [div_le_iff₀ hden_r]
  have hmul : num ≤ ((num + den - 1) / den) * den := by
    have h1 := Int.mul_ediv_add_emod (num + den - 1) den
    have h2 : (num + den - 1) % den < den := Int.emod_lt_of_pos _ hden
    nlinarith
  have hmul_r : (num : ℝ) ≤ (ceilRatio num den : ℝ) * (den : ℝ) := by
    unfold ceilRatio; exact_mod_cast hmul
  linarith

private lemma half_angle_arctan {u : ℝ} (hu : 0 ≤ u) :
    Real.arctan u = 2 * Real.arctan (u / (1 + Real.sqrt (1 + u ^ 2))) := by
  set θ : ℝ := Real.arctan u with hθ_def
  have hθ_nn : 0 ≤ θ := Real.arctan_nonneg.mpr hu
  have hθ_lt : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two u
  set y : ℝ := θ / 2 with hy_def
  have hy_nn : 0 ≤ y := by linarith
  have hy_lt : y < Real.pi / 4 := by linarith
  have hcosy_pos : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcosθ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hcosθ_eq : Real.cos θ = 1 / Real.sqrt (1 + u ^ 2) := by
    rw [hθ_def, Real.cos_arctan]
  have htanθ : Real.tan θ = u := Real.tan_arctan u
  have hsinθ : Real.sin θ = u / Real.sqrt (1 + u ^ 2) := by
    have hu_eq : Real.sin θ / Real.cos θ = u := by rw [← Real.tan_eq_sin_div_cos, htanθ]
    calc Real.sin θ
        = (Real.sin θ / Real.cos θ) * Real.cos θ := by field_simp [hcosθ_pos.ne']
      _ = u * (1 / Real.sqrt (1 + u ^ 2)) := by rw [hu_eq, hcosθ_eq]
      _ = u / Real.sqrt (1 + u ^ 2) := by ring
  have htan_y : Real.tan y = u / (1 + Real.sqrt (1 + u ^ 2)) := by
    have h2y : 2 * y = θ := by rw [hy_def]; ring
    have hsin2y : Real.sin θ = 2 * Real.sin y * Real.cos y := by
      rw [← h2y, Real.sin_two_mul]
    have hcos2y : 1 + Real.cos θ = 2 * Real.cos y ^ 2 := by
      rw [← h2y, Real.cos_two_mul]; ring
    have h1cos_pos : 0 < 1 + Real.cos θ := by linarith
    have htan_eq : Real.tan y = Real.sin θ / (1 + Real.cos θ) := by
      rw [Real.tan_eq_sin_div_cos, hsin2y, hcos2y]
      field_simp [hcosy_pos.ne']
    rw [htan_eq, hsinθ, hcosθ_eq]
    have hrt_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hrt_pos.ne']
    ring
  rw [← htan_y, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [hy_def]; ring

private lemma halfTangentCert_sound {num den r t1 : Int}
    (h : halfTangentCert num den r = some t1) :
    0 ≤ num ∧ 0 < den ∧ 0 ≤ t1 ∧
    Real.arctan ((num : ℝ) / (den : ℝ)) ≤ 2 * Real.arctan ((t1 : ℝ) / (M : ℝ)) := by
  unfold halfTangentCert at h
  split_ifs at h with hcond
  · simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hnum0, hden0⟩, hrt⟩ := hcond
    obtain ⟨hr0, hr_le, _⟩ := isSqrtFloor_spec hrt
    have hnum_r : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum0
    have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden0
    have hM_r : (0 : ℝ) < (M : ℝ) := by norm_num [M]
    have ht1_nn : 0 ≤ t1 := by
      rw [← h]; unfold ceilRatio
      have hr_i : 0 ≤ r := by exact_mod_cast hr0
      have hM_i : 0 < M := by decide
      have hnum_nn : 0 ≤ num * M + (den + r) - 1 := by nlinarith
      exact Int.ediv_nonneg hnum_nn (by omega)
    refine ⟨hnum0, hden0, ht1_nn, ?_⟩
    rw [half_angle_arctan (div_nonneg hnum_r hden_r.le)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.arctan_strictMono.monotone
    have hrew : ((num : ℝ) / (den : ℝ)) / (1 + Real.sqrt (1 + ((num : ℝ) / (den : ℝ)) ^ 2)) =
        (num : ℝ) / ((den : ℝ) + Real.sqrt (((sqI num + sqI den : Int) : ℝ))) := by
      have hsq : 1 + ((num : ℝ) / (den : ℝ)) ^ 2 = ((sqI num + sqI den : Int) : ℝ) / (den : ℝ) ^ 2 := by
        simp only [sqI, Int.cast_add, Int.cast_mul]; field_simp [hden_r.ne']; ring
      rw [hsq, Real.sqrt_div (by simp only [sqI, Int.cast_add, Int.cast_mul]; nlinarith [sq_nonneg (num : ℝ), sq_nonneg (den : ℝ)]),
        Real.sqrt_sq hden_r.le]
      field_simp [hden_r.ne']
    rw [hrew]
    have hden_rt_pos : 0 < (den : ℝ) + (r : ℝ) := by linarith
    have hle1 : (num : ℝ) / ((den : ℝ) + Real.sqrt (((sqI num + sqI den : Int) : ℝ))) ≤
        (num : ℝ) / ((den : ℝ) + (r : ℝ)) := by
      apply div_le_div_of_nonneg_left hnum_r hden_rt_pos
      linarith
    have hle2 : (num : ℝ) / ((den : ℝ) + (r : ℝ)) ≤ (t1 : ℝ) / (M : ℝ) := by
      rw [← h]
      have hr_i : 0 ≤ r := by exact_mod_cast hr0
      have hden_r_pos : 0 < den + r := by linarith
      have hceil := div_le_ceilRatio (num := num * M) (den := den + r) hden_r_pos
      push_cast at hceil
      rw [le_div_iff₀ hM_r]
      calc (num : ℝ) / ((den : ℝ) + (r : ℝ)) * (M : ℝ)
          = (num : ℝ) * (M : ℝ) / ((den : ℝ) + (r : ℝ)) := by ring
        _ ≤ (ceilRatio (num * M) (den + r) : ℝ) := hceil
    exact le_trans hle1 hle2

private lemma arctan_le_poly21 {q : ℝ} (hq0 : 0 ≤ q) :
    Real.arctan q ≤
      ∑ k ∈ Finset.range 11, ((-1 : ℝ) ^ k * q ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) := by
  have hmono : MonotoneOn
      (fun x : ℝ => (∑ k ∈ Finset.range 11, ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) -
        Real.arctan x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · apply Continuous.continuousOn; fun_prop
    · intro x _
      have hd1 : HasDerivAt
          (fun x : ℝ => ∑ k ∈ Finset.range 11, ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)))
          (∑ k ∈ Finset.range 11, ((-1 : ℝ) ^ k * x ^ (2 * k))) x := by
        apply HasDerivAt.fun_sum
        intro k _
        have hpow := hasDerivAt_pow (2 * k + 1) x
        have h1 := (hpow.const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1 : ℕ) : ℝ)
        convert h1 using 1
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]; field_simp [hne]
      exact (hd1.fun_sub (Real.hasDerivAt_arctan x)).differentiableAt.differentiableWithinAt
    · intro x _
      have hd1 : HasDerivAt
          (fun x : ℝ => ∑ k ∈ Finset.range 11, ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)))
          (∑ k ∈ Finset.range 11, ((-1 : ℝ) ^ k * x ^ (2 * k))) x := by
        apply HasDerivAt.fun_sum
        intro k _
        have hpow := hasDerivAt_pow (2 * k + 1) x
        have h1 := (hpow.const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1 : ℕ) : ℝ)
        convert h1 using 1
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]; field_simp [hne]
      rw [(hd1.fun_sub (Real.hasDerivAt_arctan x)).deriv]
      have hgeom : (∑ k ∈ Finset.range 11, ((-1 : ℝ) ^ k * x ^ (2 * k))) * (1 + x ^ 2) =
          1 + x ^ 22 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        ring
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hge : (1 + x ^ 2)⁻¹ ≤ ∑ k ∈ Finset.range 11, ((-1 : ℝ) ^ k * x ^ (2 * k)) := by
        rw [inv_le_iff_one_le_mul₀' hpos, mul_comm, hgeom]
        linarith [pow_nonneg (sq_nonneg x) 11]
      rw [one_div]; linarith
  have h0 := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hq0 hq0
  simpa [Nat.cast_add, Nat.cast_mul] using h0

private lemma angleLoop_sound (arg : Int) (harg0 : 0 ≤ arg) :
    ∀ (k : Nat) (odd even total : Int),
      k ≤ 10 →
      0 ≤ odd →
      (odd : ℝ) ≤ (M : ℝ) * ((arg : ℝ) / (M : ℝ)) ^ (2 * (10 - k) + 1) →
      (M : ℝ) * ((arg : ℝ) / (M : ℝ)) ^ (2 * (10 - k) + 1) ≤ (even : ℝ) →
      (M : ℝ) * (∑ j ∈ Finset.range (11 - k),
        ((-1 : ℝ) ^ j * ((arg : ℝ) / (M : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))) ≤ (total : ℝ) →
      (M : ℝ) * (∑ j ∈ Finset.range 11,
        ((-1 : ℝ) ^ j * ((arg : ℝ) / (M : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))) ≤
        (angleLoop arg k odd even total : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro odd even total _ _ _ _ htot
    simpa [angleLoop] using htot
  | succ k ih =>
    intro odd even total hk hodd0 hodd_le heven_ge htot
    unfold angleLoop
    set idx : Nat := 11 - (k + 1)
    have hidx_eq : idx = 10 - k := by omega
    have hidx_prev : 10 - (k + 1) + 1 = idx := by omega
    have h11k : 11 - k = idx + 1 := by omega
    have h11k1 : 11 - (k + 1) = idx := by omega
    set q : ℝ := (arg : ℝ) / (M : ℝ)
    have hM_r : (0 : ℝ) < (M : ℝ) := by norm_num [M]
    have hS_i : (0 : Int) < S := by decide
    have hS_r : (S : ℝ) = (M : ℝ) ^ 2 := by norm_num [S, M]
    have hq_nn : 0 ≤ q := div_nonneg (by exact_mod_cast harg0) hM_r.le
    set odd' : Int := (odd * arg * arg) / S
    set even' : Int := ceilRatio (even * arg * arg) S
    have hodd'_nn : 0 ≤ odd' :=
      Int.ediv_nonneg (mul_nonneg (mul_nonneg hodd0 harg0) harg0) hS_i.le
    have hpow_step : (M : ℝ) * q ^ (2 * idx + 1) =
        ((M : ℝ) * q ^ (2 * (10 - (k + 1)) + 1)) * (arg : ℝ) ^ 2 / (S : ℝ) := by
      have hexp : 2 * idx + 1 = (2 * (10 - (k + 1)) + 1) + 2 := by omega
      rw [hexp, pow_add, hS_r]
      dsimp [q]; field_simp [hM_r.ne']
    have hodd'_le : (odd' : ℝ) ≤ (M : ℝ) * q ^ (2 * (10 - k) + 1) := by
      rw [← hidx_eq, hpow_step]
      have h1 := int_ediv_le_div (a := odd * arg * arg) hS_i
      have h2 : ((odd * arg * arg : Int) : ℝ) / (S : ℝ) ≤
          ((M : ℝ) * q ^ (2 * (10 - (k + 1)) + 1)) * (arg : ℝ) ^ 2 / (S : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by exact_mod_cast hS_i.le)
        push_cast
        have : (odd : ℝ) * (arg : ℝ) * (arg : ℝ) = (odd : ℝ) * (arg : ℝ) ^ 2 := by ring
        rw [this]
        have hodd_le' : (odd : ℝ) ≤ (M : ℝ) * q ^ (2 * (9 - k) + 1) := by
          have : 10 - (k + 1) = 9 - k := by omega
          simpa [this] using hodd_le
        exact mul_le_mul_of_nonneg_right hodd_le' (sq_nonneg _)
      exact le_trans h1 h2
    have heven'_ge : (M : ℝ) * q ^ (2 * (10 - k) + 1) ≤ (even' : ℝ) := by
      rw [← hidx_eq, hpow_step]
      have h1 := div_le_ceilRatio (num := even * arg * arg) hS_i
      have h2 : ((M : ℝ) * q ^ (2 * (10 - (k + 1)) + 1)) * (arg : ℝ) ^ 2 / (S : ℝ) ≤
          ((even * arg * arg : Int) : ℝ) / (S : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by exact_mod_cast hS_i.le)
        push_cast
        have : (even : ℝ) * (arg : ℝ) * (arg : ℝ) = (even : ℝ) * (arg : ℝ) ^ 2 := by ring
        rw [this]
        have heven_ge' : (M : ℝ) * q ^ (2 * (9 - k) + 1) ≤ (even : ℝ) := by
          have : 10 - (k + 1) = 9 - k := by omega
          simpa [this] using heven_ge
        exact mul_le_mul_of_nonneg_right heven_ge' (sq_nonneg _)
      exact le_trans h2 h1
    apply ih odd' even' _ (by omega) hodd'_nn hodd'_le heven'_ge
    rw [h11k, Finset.sum_range_succ, mul_add]
    have hden_i : (0 : Int) < 2 * Int.ofNat idx + 1 := by
      have : (0 : Int) ≤ Int.ofNat idx := Int.natCast_nonneg idx
      linarith
    have hden_r : ((2 * Int.ofNat idx + 1 : Int) : ℝ) = ((2 * idx + 1 : ℕ) : ℝ) := by
      simp [Int.ofNat_eq_natCast]
    by_cases hpar : idx % 2 = 1
    · simp only [hpar, ↓reduceIte, Int.cast_sub]
      have hneg1 : (-1 : ℝ) ^ idx = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hpar)
      rw [hneg1]
      have hdiv := int_ediv_le_div (a := odd') hden_i
      rw [hden_r] at hdiv
      have hterm : ((odd' / (2 * Int.ofNat idx + 1) : Int) : ℝ) ≤
          (M : ℝ) * q ^ (2 * idx + 1) / ((2 * idx + 1 : ℕ) : ℝ) := by
        refine le_trans hdiv (div_le_div_of_nonneg_right ?_ (by positivity))
        rwa [← hidx_eq] at hodd'_le
      have hrew : (M : ℝ) * (-1 * q ^ (2 * idx + 1) / ((2 * idx + 1 : ℕ) : ℝ)) =
          -((M : ℝ) * q ^ (2 * idx + 1) / ((2 * idx + 1 : ℕ) : ℝ)) := by ring
      linarith [htot, hterm, hrew]
    · simp only [hpar, ↓reduceIte, Int.cast_add]
      have hev : Even idx := Nat.even_iff.mpr (by omega)
      have hpos1 : (-1 : ℝ) ^ idx = 1 := Even.neg_one_pow hev
      rw [hpos1]
      have hceil := div_le_ceilRatio (num := even') hden_i
      rw [hden_r] at hceil
      have hterm : (M : ℝ) * q ^ (2 * idx + 1) / ((2 * idx + 1 : ℕ) : ℝ) ≤
          (ceilRatio even' (2 * Int.ofNat idx + 1) : ℝ) := by
        refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hceil
        rwa [← hidx_eq] at heven'_ge
      have hrew : (M : ℝ) * (1 * q ^ (2 * idx + 1) / ((2 * idx + 1 : ℕ) : ℝ)) =
          (M : ℝ) * q ^ (2 * idx + 1) / ((2 * idx + 1 : ℕ) : ℝ) := by ring
      linarith [htot, hterm, hrew]

private lemma angleCert_sound {num den r1 r2 ans : Int}
    (h : angleCert num den r1 r2 = some ans) :
    (M : ℝ) * Real.arctan ((num : ℝ) / (den : ℝ)) ≤ (ans : ℝ) := by
  unfold angleCert at h
  cases ht1 : halfTangentCert num den r1 with
  | none => simp [ht1] at h
  | some t1 =>
    rw [ht1] at h
    dsimp only at h
    cases ht2 : halfTangentCert t1 M r2 with
    | none => simp [ht2] at h
    | some arg =>
      rw [ht2] at h
      dsimp only at h
      split_ifs at h with hle
      · simp only [Option.some.injEq] at h
        obtain ⟨_, _, ht1_nn, hstep1⟩ := halfTangentCert_sound ht1
        obtain ⟨_, _, harg_nn, hstep2⟩ := halfTangentCert_sound ht2
        have hM_r : (0 : ℝ) < (M : ℝ) := by norm_num [M]
        have harg_r : (0 : ℝ) ≤ (arg : ℝ) := by exact_mod_cast harg_nn
        have hpoly := arctan_le_poly21 (q := (arg : ℝ) / (M : ℝ)) (div_nonneg harg_r hM_r.le)
        have hloop := angleLoop_sound arg harg_nn 10 arg arg arg le_rfl harg_nn
          (by simp; rw [mul_div_cancel₀ _ hM_r.ne'])
          (by simp; rw [mul_div_cancel₀ _ hM_r.ne'])
          (by simp; rw [mul_div_cancel₀ _ hM_r.ne'])
        rw [← h]; push_cast
        have hcomb : Real.arctan ((num : ℝ) / (den : ℝ)) ≤ 4 * Real.arctan ((arg : ℝ) / (M : ℝ)) := by
          linarith [hstep1, hstep2]
        nlinarith [hcomb, hpoly, hloop, hM_r]

private lemma hasDerivAt_sqrt_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (f' / (2 * Real.sqrt (f x))) x := by
  have hrp : HasDerivAt (fun t => (f t) ^ (1 / 2 : ℝ))
      (f' * (1 / 2 : ℝ) * (f x) ^ ((1 / 2 : ℝ) - 1)) x :=
    hf.rpow_const (Or.inl hpos.ne')
  convert hrp using 1
  · funext t; exact Real.sqrt_eq_rpow (f t)
  · have hrt : Real.sqrt (f x) = (f x) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (f x)
    have hneg : (f x) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (f x))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le, hrt]
    rw [hneg]; ring

/-- Monotonicity of `gainL s r` in `r` on `[1/2, ∞)` for fixed `0 < s ≤ 1/2`,
plus `gainL s r ≤ π * s²`. -/
private lemma gainL_mono_and_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    (∀ r₁ r₂ : ℝ, 1 / 2 ≤ r₁ → r₁ ≤ r₂ → gainL s r₁ ≤ gainL s r₂) ∧
    (∀ r : ℝ, gainL s r ≤ Real.pi * s ^ 2) := by
  -- Define smooth auxiliary functions on `I := Set.Icc (1/2) (1/2 + s)`
  let aF (r : ℝ) : ℝ := r ^ 2 + 1 / 4 - s ^ 2
  let bF (r : ℝ) : ℝ := r ^ 2 + s ^ 2 - 1 / 4
  let cF (r : ℝ) : ℝ := Real.sqrt (r ^ 2 - aF r ^ 2)
  let αF (r : ℝ) : ℝ := Real.arctan (cF r / aF r)
  let βF (r : ℝ) : ℝ := Real.arctan (cF r / bF r)
  let Fs (r : ℝ) : ℝ := αF r / 4 + s ^ 2 * βF r - cF r / 2
  let HF (r : ℝ) : ℝ := (r ^ 2 - aF r ^ 2) / aF r * βF r - Fs r
  -- Algebraic identities on `Ioo (1/2) (1/2 + s)`
  have ha_pos : ∀ r, 1 / 2 ≤ r → 0 < aF r := fun r hr => by
    dsimp [aF]; nlinarith [hs0, hs1]
  have hb_pos : ∀ r, 1 / 2 ≤ r → 0 < bF r := fun r hr => by
    dsimp [bF]; nlinarith [hs0, hs1]
  have hc2_eq : ∀ r, r ^ 2 - aF r ^ 2 = (r + s - 1 / 2) * (1 / 2 + s - r) * (r + 1 / 2 - s) * (r + 1 / 2 + s) := by
    intro r; dsimp [aF]; ring
  have hc2_pos : ∀ r, 1 / 2 < r → r < 1 / 2 + s → 0 < r ^ 2 - aF r ^ 2 := fun r hr1 hr2 => by
    rw [hc2_eq]
    have h1 : 0 < r + s - 1 / 2 := by linarith
    have h2 : 0 < 1 / 2 + s - r := by linarith
    have h3 : 0 < r + 1 / 2 - s := by linarith
    have h4 : 0 < r + 1 / 2 + s := by linarith
    positivity
  have hc2_nn : ∀ r, 1 / 2 ≤ r → r ≤ 1 / 2 + s → 0 ≤ r ^ 2 - aF r ^ 2 := fun r hr1 hr2 => by
    rw [hc2_eq]
    have h1 : 0 ≤ r + s - 1 / 2 := by linarith
    have h2 : 0 ≤ 1 / 2 + s - r := by linarith
    have h3 : 0 ≤ r + 1 / 2 - s := by linarith
    have h4 : 0 ≤ r + 1 / 2 + s := by linarith
    positivity
  have hderivs : ∀ r, 1 / 2 < r → r < 1 / 2 + s →
      HasDerivAt αF (-bF r / (r * cF r)) r ∧
      HasDerivAt βF (-aF r / (r * cF r)) r ∧
      HasDerivAt Fs (-cF r / r) r ∧
      HasDerivAt HF (2 * r * ((1 / 4 - s ^ 2) / aF r ^ 2 - 1) * βF r) r := by
    intro r hr1 hr2
    have haP : 0 < aF r := ha_pos r hr1.le
    have hbP : 0 < bF r := hb_pos r hr1.le
    have hc2P : 0 < r ^ 2 - aF r ^ 2 := hc2_pos r hr1 hr2
    have hcP : 0 < cF r := Real.sqrt_pos.mpr hc2P
    have hc_sq : cF r ^ 2 = r ^ 2 - aF r ^ 2 := Real.sq_sqrt hc2P.le
    have hrP : 0 < r := by linarith
    have hda : HasDerivAt aF (2 * r) r := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + 1 / 4 - s ^ 2) (2 * r ^ 1 + 0 - 0) r :=
        ((hasDerivAt_pow 2 r).add (hasDerivAt_const r _)).sub (hasDerivAt_const r _)
      convert h1 using 1; ring
    have hdb : HasDerivAt bF (2 * r) r := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + s ^ 2 - 1 / 4) (2 * r ^ 1 + 0 - 0) r :=
        ((hasDerivAt_pow 2 r).add (hasDerivAt_const r _)).sub (hasDerivAt_const r _)
      convert h1 using 1; ring
    have hdc2 : HasDerivAt (fun x : ℝ => x ^ 2 - aF x ^ 2) (2 * r * (1 - 2 * aF r)) r := by
      have h1 := (hasDerivAt_pow 2 r).sub (hda.pow 2)
      convert h1 using 1; ring
    have hdc : HasDerivAt cF (r * (1 - 2 * aF r) / cF r) r := by
      have h1 := hasDerivAt_sqrt_pos hdc2 hc2P
      convert h1 using 1
      change r * (1 - 2 * aF r) / cF r = 2 * r * (1 - 2 * aF r) / (2 * cF r)
      field_simp [hcP.ne']
    have hd_ca : HasDerivAt (fun x => cF x / aF x) (r * (aF r - 2 * r ^ 2) / (aF r ^ 2 * cF r)) r := by
      have h1 := hdc.fun_div hda haP.ne'
      convert h1 using 1
      field_simp [haP.ne', hcP.ne']
      nlinarith [hc_sq]
    have hd_α : HasDerivAt αF (-bF r / (r * cF r)) r := by
      have h1 : HasDerivAt αF ((1 / (1 + (cF r / aF r) ^ 2)) * (r * (aF r - 2 * r ^ 2) / (aF r ^ 2 * cF r))) r :=
        hd_ca.arctan
      convert h1 using 1
      have hden : 1 + (cF r / aF r) ^ 2 = r ^ 2 / aF r ^ 2 := by
        field_simp [haP.ne']; linarith [hc_sq]
      rw [hden]
      have hab : aF r - 2 * r ^ 2 = -bF r := by dsimp [aF, bF]; ring
      rw [hab]
      field_simp [haP.ne', hrP.ne', hcP.ne']
    have hd_cb : HasDerivAt (fun x => cF x / bF x) (-4 * s ^ 2 * r * aF r / (bF r ^ 2 * cF r)) r := by
      have h1 := hdc.fun_div hdb hbP.ne'
      convert h1 using 1
      field_simp [hbP.ne', hcP.ne']
      have halg : bF r * (1 - 2 * aF r) - 2 * (r ^ 2 - aF r ^ 2) = -4 * s ^ 2 * aF r := by
        dsimp [aF, bF]; ring
      nlinarith [hc_sq, halg]
    have hd_β : HasDerivAt βF (-aF r / (r * cF r)) r := by
      have h1 : HasDerivAt βF ((1 / (1 + (cF r / bF r) ^ 2)) * (-4 * s ^ 2 * r * aF r / (bF r ^ 2 * cF r))) r :=
        hd_cb.arctan
      convert h1 using 1
      have hden : 1 + (cF r / bF r) ^ 2 = 4 * s ^ 2 * r ^ 2 / bF r ^ 2 := by
        have hba : r ^ 2 - aF r ^ 2 + bF r ^ 2 = 4 * s ^ 2 * r ^ 2 := by dsimp [aF, bF]; ring
        field_simp [hbP.ne']; linarith [hc_sq, hba]
      rw [hden]
      field_simp [hbP.ne', hrP.ne', hcP.ne', hs0.ne']
    have hd_Fs : HasDerivAt Fs (-cF r / r) r := by
      have h1 := ((hd_α.div_const 4).fun_add (hd_β.const_mul (s ^ 2))).fun_sub (hdc.div_const 2)
      convert h1 using 1
      have halg : -bF r / 4 - s ^ 2 * aF r - r ^ 2 * (1 - 2 * aF r) / 2 = -(r ^ 2 - aF r ^ 2) := by
        dsimp [aF, bF]; ring
      field_simp [hrP.ne', hcP.ne']
      nlinarith [hc_sq, halg]
    have hd_ratio : HasDerivAt (fun x => (x ^ 2 - aF x ^ 2) / aF x)
        (2 * r * ((1 / 4 - s ^ 2) / aF r ^ 2 - 1)) r := by
      have h1 := hdc2.fun_div hda haP.ne'
      convert h1 using 1
      have halg : aF r - r ^ 2 = 1 / 4 - s ^ 2 := by dsimp [aF]; ring
      field_simp [haP.ne']
      nlinarith [halg]
    have hd_HF : HasDerivAt HF (2 * r * ((1 / 4 - s ^ 2) / aF r ^ 2 - 1) * βF r) r := by
      have h1 := (hd_ratio.fun_mul hd_β).fun_sub hd_Fs
      convert h1 using 1
      field_simp [haP.ne', hrP.ne', hcP.ne']
      nlinarith [hc_sq]
    exact ⟨hd_α, hd_β, hd_Fs, hd_HF⟩
  -- Continuity of `Fs` and `HF` on `[1/2, 1/2 + s]`
  have hcont_c : Continuous cF := by unfold cF aF; fun_prop
  have hcont_α : ContinuousOn αF (Set.Icc (1 / 2) (1 / 2 + s)) :=
    Real.continuous_arctan.comp_continuousOn
      (hcont_c.continuousOn.div (by unfold aF; fun_prop) (fun r hr => (ha_pos r hr.1).ne'))
  have hcont_β : ContinuousOn βF (Set.Icc (1 / 2) (1 / 2 + s)) :=
    Real.continuous_arctan.comp_continuousOn
      (hcont_c.continuousOn.div (by unfold bF; fun_prop) (fun r hr => (hb_pos r hr.1).ne'))
  have hcont_Fs : ContinuousOn Fs (Set.Icc (1 / 2) (1 / 2 + s)) :=
    ((hcont_α.div_const 4).add (continuousOn_const.mul hcont_β)).sub (hcont_c.continuousOn.div_const 2)
  have hcont_HF : ContinuousOn HF (Set.Icc (1 / 2) (1 / 2 + s)) :=
    (((by unfold aF; fun_prop : ContinuousOn (fun x => x ^ 2 - aF x ^ 2) (Set.Icc (1 / 2) (1 / 2 + s))).div
      (by unfold aF; fun_prop) (fun r hr => (ha_pos r hr.1).ne')).mul hcont_β).sub hcont_Fs
  -- Boundary values at `r = 1 / 2 + s`: `cF = 0, αF = 0, βF = 0, Fs = 0, HF = 0`
  have hc_end : cF (1 / 2 + s) = 0 := by
    dsimp [cF, aF]; rw [show (1 / 2 + s) ^ 2 - ((1 / 2 + s) ^ 2 + 1 / 4 - s ^ 2) ^ 2 = 0 by ring, Real.sqrt_zero]
  have hFs_end : Fs (1 / 2 + s) = 0 := by
    dsimp [Fs, αF, βF]; rw [hc_end]; simp
  have hHF_end : HF (1 / 2 + s) = 0 := by
    dsimp [HF, βF]; rw [hc_end, hFs_end]; simp
  -- `Fs` is antitone on `[1/2, 1/2 + s]`, so `Fs r ≥ 0`
  have hFs_anti : AntitoneOn Fs (Set.Icc (1 / 2) (1 / 2 + s)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont_Fs
    · intro r hr; rw [interior_Icc] at hr
      exact (hderivs r hr.1 hr.2).2.2.1.differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Icc] at hr
      rw [(hderivs r hr.1 hr.2).2.2.1.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (by linarith [hr.1])
  have hFs_nn : ∀ r, 1 / 2 ≤ r → r ≤ 1 / 2 + s → 0 ≤ Fs r := fun r hr1 hr2 => by
    rw [← hFs_end]; exact hFs_anti ⟨hr1, hr2⟩ ⟨by linarith, le_rfl⟩ hr2
  -- `HF` is antitone on `[1/2, 1/2 + s]`, so `HF r ≥ 0`
  have hHF_anti : AntitoneOn HF (Set.Icc (1 / 2) (1 / 2 + s)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont_HF
    · intro r hr; rw [interior_Icc] at hr
      exact (hderivs r hr.1 hr.2).2.2.2.differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Icc] at hr
      rw [(hderivs r hr.1 hr.2).2.2.2.deriv]
      have haP : 0 < aF r := ha_pos r hr.1.le
      have ha_lb : 1 / 2 - s ^ 2 ≤ aF r := by dsimp [aF]; nlinarith [hr.1]
      have hs2_nn : 0 ≤ 1 / 2 - s ^ 2 := by nlinarith [hs0, hs1]
      have h14_lt : 1 / 4 - s ^ 2 ≤ aF r ^ 2 := by
        have h1 : (1 / 2 - s ^ 2) ^ 2 ≤ aF r ^ 2 := by nlinarith [ha_lb, hs2_nn]
        nlinarith [h1, sq_nonneg (s ^ 2)]
      have hquot : (1 / 4 - s ^ 2) / aF r ^ 2 - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one (sq_pos_of_pos haP)]; exact h14_lt
      have hβ_nn : 0 ≤ βF r :=
        Real.arctan_nonneg.mpr (div_nonneg (Real.sqrt_nonneg _) (hb_pos r hr.1.le).le)
      have hrP : 0 < r := by linarith [hr.1]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hquot) hβ_nn
  have hHF_nn : ∀ r, 1 / 2 ≤ r → r ≤ 1 / 2 + s → 0 ≤ HF r := fun r hr1 hr2 => by
    rw [← hHF_end]; exact hHF_anti ⟨hr1, hr2⟩ ⟨by linarith, le_rfl⟩ hr2
  -- Rewrite `gainL s r = π * s² - π * (Fs r / βF r)` on `[1/2, 1/2 + s)`
  have hβ_pos : ∀ r, 1 / 2 ≤ r → r < 1 / 2 + s → 0 < βF r := fun r hr1 hr2 => by
    have hc2P : 0 < r ^ 2 - aF r ^ 2 := by
      rw [hc2_eq]
      have h1 : 0 < r + s - 1 / 2 := by linarith
      have h2 : 0 < 1 / 2 + s - r := by linarith
      have h3 : 0 < r + 1 / 2 - s := by linarith
      have h4 : 0 < r + 1 / 2 + s := by linarith
      positivity
    exact Real.arctan_pos.mpr (div_pos (Real.sqrt_pos.mpr hc2P) (hb_pos r hr1))
  have hgain_eq : ∀ r, 1 / 2 ≤ r → r < 1 / 2 + s →
      gainL s r = Real.pi * s ^ 2 - Real.pi * (Fs r / βF r) := by
    intro r hr1 hr2
    have hnot1 : ¬ (s ≤ 0 ∨ r < 1 / 2) := by push Not; exact ⟨hs0, hr1⟩
    have hnot2 : ¬ (1 / 2 + s ≤ r) := not_le.mpr hr2
    rw [gainL, ite_eq_right hnot1, ite_eq_right hnot2]
    have hβP := hβ_pos r hr1 hr2
    change Real.pi * (2 * cF r - αF r) / (4 * βF r) =
      Real.pi * s ^ 2 - Real.pi * ((αF r / 4 + s ^ 2 * βF r - cF r / 2) / βF r)
    field_simp [hβP.ne']; ring
  -- `Fs / βF` is antitone on `[1/2, 1/2 + s)`
  have hratio_anti : AntitoneOn (fun r => Fs r / βF r) (Set.Ico (1 / 2) (1 / 2 + s)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · exact hcont_Fs.mono Set.Ico_subset_Icc_self |>.div
        (hcont_β.mono Set.Ico_subset_Icc_self) (fun r hr => (hβ_pos r hr.1 hr.2).ne')
    · intro r hr; rw [interior_Ico] at hr
      have ⟨_, hdβ, hdFs, _⟩ := hderivs r hr.1 hr.2
      exact (hdFs.fun_div hdβ (hβ_pos r hr.1.le hr.2).ne').differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Ico] at hr
      have ⟨_, hdβ, hdFs, _⟩ := hderivs r hr.1 hr.2
      have hβP := hβ_pos r hr.1.le hr.2
      have hc2P := hc2_pos r hr.1 hr.2
      have hcP : 0 < cF r := Real.sqrt_pos.mpr hc2P
      have haP := ha_pos r hr.1.le
      have hrP : 0 < r := by linarith [hr.1]
      rw [(hdFs.fun_div hdβ hβP.ne').deriv]
      have hrew : (-cF r / r * βF r - Fs r * (-aF r / (r * cF r))) / βF r ^ 2 =
          -(aF r * HF r) / (r * cF r * βF r ^ 2) := by
        have hsq : cF r ^ 2 = r ^ 2 - aF r ^ 2 := Real.sq_sqrt hc2P.le
        dsimp only [HF]
        field_simp [haP.ne', hrP.ne', hcP.ne', hβP.ne']
        nlinarith [hsq]
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg haP.le (hHF_nn r hr.1.le hr.2.le))) (by positivity)
  -- `gainL s r ≤ π * s²` for ALL `r`
  have hle_ps2_all : ∀ r : ℝ, gainL s r ≤ Real.pi * s ^ 2 := by
    intro r
    by_cases h1 : r < 1 / 2
    · rw [gainL, ite_eq_left (Or.inr h1)]; positivity
    · push Not at h1
      by_cases h2 : 1 / 2 + s ≤ r
      · have hnot1 : ¬ (s ≤ 0 ∨ r < 1 / 2) := by push Not; exact ⟨hs0, h1⟩
        rw [gainL, ite_eq_right hnot1, ite_eq_left h2]
      · push Not at h2
        rw [hgain_eq r h1 h2]
        have hβP := hβ_pos r h1 h2
        have hFs0 := hFs_nn r h1 h2.le
        have : 0 ≤ Real.pi * (Fs r / βF r) := mul_nonneg Real.pi_pos.le (div_nonneg hFs0 hβP.le)
        linarith
  refine ⟨?_, hle_ps2_all⟩
  intro r₁ r₂ hr1 hr12
  by_cases h2 : 1 / 2 + s ≤ r₂
  · have hnot1 : ¬ (s ≤ 0 ∨ r₂ < 1 / 2) := by push Not; exact ⟨hs0, le_trans hr1 hr12⟩
    have h2_eq : gainL s r₂ = Real.pi * s ^ 2 := by
      rw [gainL, ite_eq_right hnot1, ite_eq_left h2]
    rw [h2_eq]
    exact hle_ps2_all r₁
  · push Not at h2
    have h1 : r₁ < 1 / 2 + s := lt_of_le_of_lt hr12 h2
    rw [hgain_eq r₁ hr1 h1, hgain_eq r₂ (le_trans hr1 hr12) h2]
    have hdec := hratio_anti ⟨hr1, h1⟩ ⟨le_trans hr1 hr12, h2⟩ hr12
    nlinarith [hdec, Real.pi_pos]

private lemma piInt_lt_M_pi : (PiInt : ℝ) < (M : ℝ) * Real.pi := by
  have hpi := Real.pi_gt_d20
  norm_num [PiInt, M] at *; linarith

set_option maxHeartbeats 800000 in
private lemma gainCert_sound {height2 radius g : Int} {cert : GainCert}
    (hcert : gainCert height2 radius cert = some g)
    (hr_le : radius ≤ M / 2)
    (r_real : ℝ) (hr_ge : (height2 : ℝ) / (M : ℝ) ≤ r_real ^ 2) (hr_nn : 0 ≤ r_real) :
    0 ≤ g ∧ (g : ℝ) / (M : ℝ) ≤ max 0 (gainL ((radius : ℝ) / (M : ℝ)) r_real) := by
  have hM_i : (0 : Int) < M := by decide
  have hS_i : (0 : Int) < S := by decide
  have hM_r : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hS_r : (S : ℝ) = (M : ℝ) ^ 2 := by norm_num [S, M]
  have hPi_pos : (0 : Int) < PiInt := by decide
  have hPi_lt := piInt_lt_M_pi
  cases cert with
  | zero =>
    simp [gainCert] at hcert; subst hcert
    exact ⟨le_rfl, by simp⟩
  | full =>
    dsimp only [gainCert] at hcert
    by_cases hcond : (decide (height2 ≥ M / 4) && decide (radius > 0) &&
        decide (height2 * M ≥ sqI (radius + M / 2))) = true
    · rw [ite_eq_left hcond] at hcert
      simp only [Option.some.injEq] at hcert; subst hcert
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hh2, hrad0⟩, hfull⟩ := hcond
      have hrad_r : 0 < (radius : ℝ) := by exact_mod_cast hrad0
      set s : ℝ := (radius : ℝ) / (M : ℝ)
      have hs0 : 0 < s := div_pos hrad_r hM_r
      have hs1 : s ≤ 1 / 2 := by
        dsimp [s]; rw [div_le_iff₀ hM_r]
        have : (radius : ℝ) ≤ ((M / 2 : Int) : ℝ) := by exact_mod_cast hr_le
        norm_num [M] at this ⊢; linarith
      have hr_ge_full : 1 / 2 + s ≤ r_real := by
        have hfull_r : ((radius : ℝ) + (M : ℝ) / 2) ^ 2 ≤ (height2 : ℝ) * (M : ℝ) := by
          have h1 : (((radius + M / 2) * (radius + M / 2) : Int) : ℝ) ≤ ((height2 * M : Int) : ℝ) := by
            exact_mod_cast hfull
          have hM2 : ((M / 2 : Int) : ℝ) = (M : ℝ) / 2 := by norm_num [M]
          push_cast at h1; rw [hM2] at h1; nlinarith [h1]
        have hsq : (1 / 2 + s) ^ 2 ≤ r_real ^ 2 := by
          have h2 : (1 / 2 + s) ^ 2 = ((radius : ℝ) + (M : ℝ) / 2) ^ 2 / (M : ℝ) ^ 2 := by
            dsimp [s]; field_simp [hM_r.ne']; ring
          rw [h2, div_le_iff₀ (sq_pos_of_pos hM_r)]
          have h3 : (height2 : ℝ) * (M : ℝ) ≤ r_real ^ 2 * (M : ℝ) ^ 2 := by
            have hmul := (div_le_iff₀ hM_r).mp hr_ge
            nlinarith [hmul, hM_r]
          linarith
        nlinarith [hsq, hr_nn, hs0]
      have hgain_val : gainL s r_real = Real.pi * s ^ 2 := by
        have hnot1 : ¬ (s ≤ 0 ∨ r_real < 1 / 2) := by push Not; exact ⟨hs0, by linarith⟩
        rw [gainL, ite_eq_right hnot1, ite_eq_left hr_ge_full]
      refine ⟨Int.ediv_nonneg (mul_nonneg (mul_nonneg hPi_pos.le hrad0.le) hrad0.le) hS_i.le, ?_⟩
      refine le_trans ?_ (le_max_right 0 _)
      rw [hgain_val]
      have hdiv := int_ediv_le_div (a := PiInt * radius * radius) hS_i
      have h1 : (diskI radius : ℝ) / (M : ℝ) ≤ ((PiInt * radius * radius : Int) : ℝ) / (S : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right hdiv hM_r.le
      refine le_trans h1 ?_
      push_cast; rw [hS_r]
      dsimp [s]
      have h2 : (PiInt : ℝ) * (radius : ℝ) * (radius : ℝ) / (M : ℝ) ^ 2 / (M : ℝ) =
          ((PiInt : ℝ) / (M : ℝ)) * ((radius : ℝ) / (M : ℝ)) ^ 2 := by field_simp [hM_r.ne']
      rw [h2]
      apply mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ hM_r]; linarith) (sq_nonneg _)
    · rw [ite_eq_right hcond] at hcert; simp at hcert
  | overlap rChord r1a r2a r1b r2b =>
    dsimp only [gainCert] at hcert
    by_cases hcond1 : (decide (height2 ≥ M / 4) && decide (radius > 0)) = true
    · rw [ite_eq_left hcond1] at hcert
      by_cases hcond2 : (decide (0 < height2 * M + S / 4 - radius * radius) &&
          decide (0 < height2 * M - S / 4 + radius * radius) &&
          isSqrtFloor rChord (height2 * M * S - sqI (height2 * M + S / 4 - radius * radius))) = true
      · rw [ite_eq_left hcond2] at hcert
        cases hα : angleCert (rChord + 1) (height2 * M + S / 4 - radius * radius) r1a r2a with
        | none => rw [hα] at hcert; simp at hcert
        | some alpha =>
          cases hβ : angleCert (rChord + 1) (height2 * M - S / 4 + radius * radius) r1b r2b with
          | none => rw [hα, hβ] at hcert; simp at hcert
          | some beta =>
            rw [hα, hβ] at hcert
            dsimp only at hcert
            by_cases hβ_pos : decide (0 < beta) = true
            · rw [ite_eq_left hβ_pos] at hcert
              simp only [Option.some.injEq] at hcert; subst hcert
              set diff : Int := 2 * (rChord / M) - alpha
              by_cases hdiff : diff > 0
              · rw [ite_eq_left hdiff]
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1 hcond2 hβ_pos
                obtain ⟨hh2, hrad0⟩ := hcond1
                obtain ⟨⟨hαd_pos, hβd_pos⟩, hrt⟩ := hcond2
                obtain ⟨hrc0, hrc_le, hrc_gt⟩ := isSqrtFloor_spec hrt
                have hrad_r : 0 < (radius : ℝ) := by exact_mod_cast hrad0
                set s : ℝ := (radius : ℝ) / (M : ℝ)
                have hs0 : 0 < s := div_pos hrad_r hM_r
                have hs1 : s ≤ 1 / 2 := by
                  dsimp [s]; rw [div_le_iff₀ hM_r]
                  have : (radius : ℝ) ≤ ((M / 2 : Int) : ℝ) := by exact_mod_cast hr_le
                  norm_num [M] at this ⊢; linarith
                have hh2_r : (1 / 4 : ℝ) ≤ (height2 : ℝ) / (M : ℝ) := by
                  rw [le_div_iff₀ hM_r]
                  have : ((M / 4 : Int) : ℝ) ≤ (height2 : ℝ) := by exact_mod_cast hh2
                  norm_num [M] at this ⊢; linarith
                set r_low : ℝ := Real.sqrt ((height2 : ℝ) / (M : ℝ))
                have hr_low_ge : 1 / 2 ≤ r_low := by
                  have hsq : (1 / 2 : ℝ) ^ 2 ≤ r_low ^ 2 := by
                    rw [Real.sq_sqrt (by linarith)]; linarith
                  nlinarith [hsq, Real.sqrt_nonneg ((height2 : ℝ) / (M : ℝ))]
                have hr_low_le : r_low ≤ r_real := by
                  have hsq : r_low ^ 2 ≤ r_real ^ 2 := by
                    rw [Real.sq_sqrt (by linarith)]; exact hr_ge
                  nlinarith [hsq, Real.sqrt_nonneg ((height2 : ℝ) / (M : ℝ)), hr_nn]
                have hg_nn : 0 ≤ (PiInt * diff) / (4 * beta) :=
                  Int.ediv_nonneg (mul_nonneg hPi_pos.le (by omega)) (by omega)
                refine ⟨hg_nn, le_trans ?_ (le_max_right 0 _)⟩
                refine le_trans ?_ ((gainL_mono_and_le hs0 hs1).1 r_low r_real hr_low_ge hr_low_le)
                have hr_low_sq : r_low ^ 2 = (height2 : ℝ) / (M : ℝ) := Real.sq_sqrt (by linarith)
                set a_low : ℝ := r_low ^ 2 + 1 / 4 - s ^ 2
                set b_low : ℝ := r_low ^ 2 + s ^ 2 - 1 / 4
                have ha_scale : ((height2 * M + S / 4 - radius * radius : Int) : ℝ) = (S : ℝ) * a_low := by
                  have hS4 : ((S / 4 : Int) : ℝ) = (S : ℝ) / 4 := by norm_num [S, M]
                  push_cast; rw [hS4, hS_r]; dsimp [a_low, s]; rw [hr_low_sq]; field_simp [hM_r.ne']
                have hb_scale : ((height2 * M - S / 4 + radius * radius : Int) : ℝ) = (S : ℝ) * b_low := by
                  have hS4 : ((S / 4 : Int) : ℝ) = (S : ℝ) / 4 := by norm_num [S, M]
                  push_cast; rw [hS4, hS_r]; dsimp [b_low, s]; rw [hr_low_sq]; field_simp [hM_r.ne']; ring
                have hc_scale : ((height2 * M * S - sqI (height2 * M + S / 4 - radius * radius) : Int) : ℝ) =
                    (S : ℝ) ^ 2 * (r_low ^ 2 - a_low ^ 2) := by
                  have hsqI : ((sqI (height2 * M + S / 4 - radius * radius) : Int) : ℝ) =
                      ((height2 * M + S / 4 - radius * radius : Int) : ℝ) ^ 2 := by
                    simp [sqI, sq]
                  push_cast at hsqI ⊢
                  rw [show ((height2 : ℝ) * (M : ℝ) * (S : ℝ) -
                    (sqI (height2 * M + S / 4 - radius * radius) : ℝ)) =
                    (height2 : ℝ) * (M : ℝ) * (S : ℝ) - ((height2 * M + S / 4 - radius * radius : Int) : ℝ) ^ 2 by
                      simp [sqI, sq]]
                  rw [ha_scale, hr_low_sq, hS_r]; field_simp [hM_r.ne']
                have hS_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S, M]
                have hc_val : Real.sqrt (((height2 * M * S - sqI (height2 * M + S / 4 - radius * radius) : Int) : ℝ)) =
                    (S : ℝ) * Real.sqrt (r_low ^ 2 - a_low ^ 2) := by
                  rw [hc_scale, Real.sqrt_mul (sq_nonneg (S : ℝ)), Real.sqrt_sq hS_pos.le]
                rw [hc_val] at hrc_le hrc_gt
                set c_low : ℝ := Real.sqrt (r_low ^ 2 - a_low ^ 2)
                have hc_low_pos : 0 < c_low := by
                  by_contra hle; push Not at hle
                  have hc0 : c_low = 0 := le_antisymm hle (Real.sqrt_nonneg _)
                  rw [hc0, mul_zero] at hrc_le
                  have hrc_zero : rChord = 0 := by
                    have h1 : (rChord : ℝ) = 0 := le_antisymm hrc_le hrc0
                    exact_mod_cast h1
                  have hα_nn : 0 ≤ (alpha : ℝ) := by
                    have h1 := angleCert_sound hα
                    have hnum_nn : 0 ≤ ((rChord + 1 : Int) : ℝ) := by push_cast; linarith only [hrc0]
                    have h2 : 0 ≤ Real.arctan (((rChord + 1 : Int) : ℝ) / ((height2 * M + S / 4 - radius * radius : Int) : ℝ)) :=
                      Real.arctan_nonneg.mpr (div_nonneg hnum_nn (by exact_mod_cast hαd_pos.le))
                    nlinarith only [h1, h2, hM_r]
                  have hα_i : 0 ≤ alpha := by exact_mod_cast hα_nn
                  dsimp [diff] at hdiff; rw [hrc_zero] at hdiff; norm_num [M] at hdiff; omega
                have hr_low_lt : r_low < 1 / 2 + s := by
                  by_contra hge; push Not at hge
                  have hfac : r_low ^ 2 - a_low ^ 2 =
                      (r_low + s - 1 / 2) * (1 / 2 + s - r_low) * (r_low + 1 / 2 - s) * (r_low + 1 / 2 + s) := by
                    dsimp [a_low]; ring
                  have hnp : r_low ^ 2 - a_low ^ 2 ≤ 0 := by
                    rw [hfac]
                    have h1 : 0 ≤ r_low + s - 1 / 2 := by linarith
                    have h2 : 1 / 2 + s - r_low ≤ 0 := by linarith
                    have h3 : 0 ≤ r_low + 1 / 2 - s := by linarith
                    have h4 : 0 ≤ r_low + 1 / 2 + s := by linarith
                    nlinarith [mul_nonneg h1 h3, mul_nonpos_of_nonpos_of_nonneg h2 h4]
                  have hc0 : c_low = 0 := Real.sqrt_eq_zero_of_nonpos hnp
                  linarith
                have hnot1 : ¬ (s ≤ 0 ∨ r_low < 1 / 2) := by push Not; exact ⟨hs0, hr_low_ge⟩
                have hnot2 : ¬ (1 / 2 + s ≤ r_low) := not_le.mpr hr_low_lt
                rw [gainL, ite_eq_right hnot1, ite_eq_right hnot2]
                dsimp only
                have ha_pos : 0 < a_low := by
                  have h1 : (0 : ℝ) < ((height2 * M + S / 4 - radius * radius : Int) : ℝ) := by exact_mod_cast hαd_pos
                  rw [ha_scale] at h1; nlinarith [h1, hS_pos]
                have hb_pos : 0 < b_low := by
                  have h1 : (0 : ℝ) < ((height2 * M - S / 4 + radius * radius : Int) : ℝ) := by exact_mod_cast hβd_pos
                  rw [hb_scale] at h1; nlinarith [h1, hS_pos]
                have hα_ge : (M : ℝ) * Real.arctan (c_low / a_low) ≤ (alpha : ℝ) := by
                  have h1 := angleCert_sound hα
                  have h2 : c_low / a_low ≤ ((rChord + 1 : Int) : ℝ) / ((height2 * M + S / 4 - radius * radius : Int) : ℝ) := by
                    rw [ha_scale, Int.cast_add, Int.cast_one]
                    have : c_low / a_low = ((S : ℝ) * c_low) / ((S : ℝ) * a_low) := by field_simp [hS_pos.ne']
                    rw [this]
                    exact div_le_div_of_nonneg_right hrc_gt.le (mul_pos hS_pos ha_pos).le
                  exact le_trans (mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone h2) hM_r.le) h1
                have hβ_ge : (M : ℝ) * Real.arctan (c_low / b_low) ≤ (beta : ℝ) := by
                  have h1 := angleCert_sound hβ
                  have h2 : c_low / b_low ≤ ((rChord + 1 : Int) : ℝ) / ((height2 * M - S / 4 + radius * radius : Int) : ℝ) := by
                    rw [hb_scale, Int.cast_add, Int.cast_one]
                    have : c_low / b_low = ((S : ℝ) * c_low) / ((S : ℝ) * b_low) := by field_simp [hS_pos.ne']
                    rw [this]
                    exact div_le_div_of_nonneg_right hrc_gt.le (mul_pos hS_pos hb_pos).le
                  exact le_trans (mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone h2) hM_r.le) h1
                have hdiff_le : (diff : ℝ) ≤ (M : ℝ) * (2 * c_low - Real.arctan (c_low / a_low)) := by
                  have hrc_div := int_ediv_le_div (a := rChord) hM_i
                  have hrc_c : (rChord : ℝ) / (M : ℝ) ≤ (M : ℝ) * c_low := by
                    rw [div_le_iff₀ hM_r]
                    have hle' : (rChord : ℝ) ≤ (M : ℝ) ^ 2 * c_low := by rw [← hS_r]; exact hrc_le
                    linarith only [hle', show (M : ℝ) * c_low * (M : ℝ) = (M : ℝ) ^ 2 * c_low by ring]
                  dsimp [diff]; push_cast
                  linarith only [hrc_div, hrc_c, hα_ge]
                have hdiff_pos : (0 : ℝ) < (diff : ℝ) := by exact_mod_cast hdiff
                have hβ_real_pos : 0 < Real.arctan (c_low / b_low) :=
                  Real.arctan_pos.mpr (div_pos hc_low_pos hb_pos)
                have hdiv_g := int_ediv_le_div (a := PiInt * diff) (b := 4 * beta) (by omega)
                have h1 : (((PiInt * diff) / (4 * beta) : Int) : ℝ) / (M : ℝ) ≤
                    ((PiInt : ℝ) * (diff : ℝ)) / (4 * (beta : ℝ)) / (M : ℝ) := by
                  have := div_le_div_of_nonneg_right hdiv_g hM_r.le
                  simpa [Int.cast_mul] using this
                refine le_trans h1 ?_
                have hbeta_pos_r : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast hβ_pos
                rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
                have hnum_le : (PiInt : ℝ) * (diff : ℝ) ≤
                    ((M : ℝ) * Real.pi) * ((M : ℝ) * (2 * c_low - Real.arctan (c_low / a_low))) :=
                  mul_le_mul hPi_lt.le hdiff_le hdiff_pos.le (by positivity)
                have hden_ge : (4 * Real.arctan (c_low / b_low)) * (M : ℝ) ^ 2 ≤ 4 * (beta : ℝ) * (M : ℝ) := by
                  nlinarith [hβ_ge, hM_r]
                have hrhs_nn : 0 ≤ Real.pi * (2 * c_low - Real.arctan (c_low / a_low)) := by
                  have : 0 < 2 * c_low - Real.arctan (c_low / a_low) := by
                    nlinarith [hdiff_pos, hdiff_le, hM_r]
                  positivity
                calc (PiInt : ℝ) * (diff : ℝ) * (4 * Real.arctan (c_low / b_low))
                    ≤ ((M : ℝ) * Real.pi) * ((M : ℝ) * (2 * c_low - Real.arctan (c_low / a_low))) *
                        (4 * Real.arctan (c_low / b_low)) :=
                      mul_le_mul_of_nonneg_right hnum_le (by positivity)
                  _ = (Real.pi * (2 * c_low - Real.arctan (c_low / a_low))) *
                        ((4 * Real.arctan (c_low / b_low)) * (M : ℝ) ^ 2) := by ring
                  _ ≤ (Real.pi * (2 * c_low - Real.arctan (c_low / a_low))) * (4 * (beta : ℝ) * (M : ℝ)) :=
                      mul_le_mul_of_nonneg_left hden_ge hrhs_nn
              · rw [ite_eq_right hdiff]
                exact ⟨le_rfl, by simp⟩
            · rw [ite_eq_right hβ_pos] at hcert; simp at hcert
      · rw [ite_eq_right hcond2] at hcert; simp at hcert
    · rw [ite_eq_right hcond1] at hcert; simp at hcert

set_option maxHeartbeats 800000 in
private lemma checkTree_sound
    (x y u : ℝ)
    (hx_lo : 1 / 2 < x) (hxy : x < y) (hy_hi : y ≤ 8 / 10)
    (hu_lo : Real.sqrt 3 / 2 ≤ u) (hu_hi : u ≤ 1)
    (hdet : u ^ (-2 : ℤ) = 4 * x * y - x ^ 2)
    (hsingle : Real.pi / 4 + max 0 (gainL (1 / 2) (Real.sqrt (1 - x))) ≤ u)
    (hdouble :
      let h := Real.sqrt (1 - x)
      let k := Real.sqrt (1 - y)
      let d₀ := 1 - 2 * (1 - x / y) ^ 2
      ∀ s : ℝ, 0 < s → 2 * s ≤ k → Real.pi / 4 + max 0 (gainL s h) + d₀ * max 0 (gainL s k) ≤ u) :
    ∀ (t : BoxTree) (l0 l1 r0 r1 : Int),
      checkTree l0 l1 r0 r1 t = true →
      0 < l0 →
      (l0 : ℝ) ≤ (M : ℝ) * x → (M : ℝ) * x ≤ (r0 : ℝ) →
      (l1 : ℝ) ≤ (M : ℝ) * y → (M : ℝ) * y ≤ (r1 : ℝ) →
      2 / 3 - 1 / 1000 ≤ x ∧ y ≤ 2 / 3 + 1 / 1000 := by
  have hM_r : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hS_r : (S : ℝ) = (M : ℝ) ^ 2 := by norm_num [S, M]
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hdet_inv : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
  have hu2_inv_ge : 1 ≤ (u ^ 2)⁻¹ := by
    rw [← one_div, one_le_div (sq_pos_of_pos hu_pos)]; nlinarith [hu_pos, hu_hi]
  have hu2_inv_le : (u ^ 2)⁻¹ ≤ 4 / 3 := by
    rw [← one_div, div_le_iff₀ (sq_pos_of_pos hu_pos)]
    have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [hu_lo, Real.sqrt_nonneg 3, h3]
  have hdet_real : (S : ℝ) * (u ^ 2)⁻¹ = 4 * ((M : ℝ) * x) * ((M : ℝ) * y) - ((M : ℝ) * x) ^ 2 := by
    rw [← hdet_inv, hdet, hS_r]; ring
  have hPi4_le : ((PiInt / 4 : Int) : ℝ) ≤ (M : ℝ) * (Real.pi / 4) := by
    have h1 := int_ediv_le_div (a := PiInt) (b := 4) (by decide)
    have h2 := piInt_lt_M_pi
    push_cast at h1; linarith
  have hexclude : ∀ (extra detVal : Int),
      excludeI extra detVal = true →
      0 ≤ extra →
      (detVal : ℝ) ≤ (S : ℝ) * (u ^ 2)⁻¹ →
      (extra : ℝ) / (M : ℝ) + Real.pi / 4 ≤ u →
      False := by
    intro extra detVal hexcl hex0 hdet_le hbound
    unfold excludeI at hexcl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hexcl
    set lower : Int := PiInt / 4 + extra
    have hlow_nn : (0 : ℝ) ≤ (lower : ℝ) := by
      dsimp [lower]; push_cast
      have : (0 : ℝ) ≤ ((PiInt / 4 : Int) : ℝ) := by norm_num [PiInt]
      have : (0 : ℝ) ≤ (extra : ℝ) := by exact_mod_cast hex0
      linarith
    have hlow_le : (lower : ℝ) ≤ (M : ℝ) * u := by
      dsimp [lower]; push_cast
      have hmul : (extra : ℝ) + (M : ℝ) * (Real.pi / 4) ≤ (M : ℝ) * u := by
        have := mul_le_mul_of_nonneg_left hbound hM_r.le
        rw [mul_add, mul_div_cancel₀ _ hM_r.ne'] at this; linarith
      linarith [hPi4_le, hmul]
    rcases hexcl with hgtM | hgtS
    · have h1 : (M : ℝ) < (lower : ℝ) := by exact_mod_cast hgtM
      nlinarith [h1, hlow_le, hu_hi, hM_r]
    · have h1 : (S : ℝ) ^ 2 < (lower : ℝ) ^ 2 * (detVal : ℝ) := by
        have : ((sqI S : Int) : ℝ) < ((sqI lower * detVal : Int) : ℝ) := by exact_mod_cast hgtS
        simpa [sqI, sq] using this
      have hsq_le : (lower : ℝ) ^ 2 ≤ ((M : ℝ) * u) ^ 2 := by nlinarith [hlow_nn, hlow_le]
      have hS_pos : (0 : ℝ) < (S : ℝ) := by norm_num [S, M]
      have hdet_pos : 0 < (S : ℝ) * (u ^ 2)⁻¹ := by positivity
      have hprod : (lower : ℝ) ^ 2 * (detVal : ℝ) ≤ ((M : ℝ) * u) ^ 2 * ((S : ℝ) * (u ^ 2)⁻¹) := by
        by_cases hd0 : 0 ≤ (detVal : ℝ)
        · exact mul_le_mul hsq_le hdet_le hd0 (sq_nonneg _)
        · push Not at hd0
          have : (lower : ℝ) ^ 2 * (detVal : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hd0.le
          have : 0 ≤ ((M : ℝ) * u) ^ 2 * ((S : ℝ) * (u ^ 2)⁻¹) := by positivity
          linarith
      have heqS2 : ((M : ℝ) * u) ^ 2 * ((S : ℝ) * (u ^ 2)⁻¹) = (S : ℝ) ^ 2 := by
        rw [hS_r]; field_simp [hu_pos.ne']
      linarith [h1, hprod, heqS2]
  intro t
  induction t with
  | empty =>
    intro l0 l1 r0 r1 hvalid _ hx0 hx1 hy0 hy1
    unfold checkTree at hvalid
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hvalid
    have hxyM : (M : ℝ) * x < (M : ℝ) * y := mul_lt_mul_of_pos_left hxy hM_r
    rcases hvalid with h | h
    · have h' : min (r0 : ℝ) (r1 : ℝ) < (l0 : ℝ) := by exact_mod_cast h
      have : (M : ℝ) * x ≤ min (r0 : ℝ) (r1 : ℝ) := le_min hx1 (le_trans hxyM.le hy1)
      linarith
    · have h' : (r1 : ℝ) < max (l1 : ℝ) (l0 : ℝ) := by exact_mod_cast h
      have : max (l1 : ℝ) (l0 : ℝ) ≤ (M : ℝ) * y := max_le hy0 (le_trans hx0 hxyM.le)
      linarith
  | det =>
    intro l0 l1 r0 r1 hvalid hl0 hx0 hx1 hy0 hy1
    unfold checkTree at hvalid
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨_, _⟩, hdet_case⟩ := hvalid
    have hxyM : (M : ℝ) * x < (M : ℝ) * y := mul_lt_mul_of_pos_left hxy hM_r
    set l1' : Int := max l1 l0
    set r0' : Int := min r0 r1
    have hl1'_le : (l1' : ℝ) ≤ (M : ℝ) * y := by
      dsimp [l1']; rw [Int.cast_max]; exact max_le hy0 (le_trans hx0 hxyM.le)
    have hr0'_ge : (M : ℝ) * x ≤ (r0' : ℝ) := by
      dsimp [r0']; rw [Int.cast_min]; exact le_min hx1 (le_trans hxyM.le hy1)
    have hl0_le_l1' : (l0 : ℝ) ≤ (l1' : ℝ) := by exact_mod_cast le_max_right l1 l0
    have hr0'_le_r1 : (r0' : ℝ) ≤ (r1 : ℝ) := by exact_mod_cast min_le_right r0 r1
    have hl0_r : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0
    rcases hdet_case with hltS | hgt4S
    · exfalso
      have h1 : (detI r0' r1 : ℝ) < (S : ℝ) := by exact_mod_cast hltS
      have h2 : (S : ℝ) * (u ^ 2)⁻¹ ≤ (detI r0' r1 : ℝ) := by
        rw [hdet_real]; simp only [detI, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        nlinarith [hr0'_ge, hy1, hxyM, hr0'_le_r1, hl0_r, hx0]
      nlinarith [h1, h2, hu2_inv_ge, show (0 : ℝ) < (S : ℝ) by norm_num [S, M]]
    · exfalso
      have h1 : 4 * (S : ℝ) < 3 * (detI l0 l1' : ℝ) := by
        have : ((4 * S : Int) : ℝ) < ((3 * detI l0 l1' : Int) : ℝ) := by exact_mod_cast hgt4S
        simpa using this
      have h2 : (detI l0 l1' : ℝ) ≤ (S : ℝ) * (u ^ 2)⁻¹ := by
        rw [hdet_real]; simp only [detI, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        nlinarith [hx0, hl1'_le, hxyM, hl0_le_l1', hl0_r]
      nlinarith [h1, h2, hu2_inv_le, show (0 : ℝ) < (S : ℝ) by norm_num [S, M]]
  | retained =>
    intro l0 l1 r0 r1 hvalid _ hx0 _ _ hy1
    unfold checkTree at hvalid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨⟨_, _⟩, h3l0⟩, h3r1⟩ := hvalid
    have h1 : (2 * (M : ℝ) - 3000000 : ℝ) ≤ 3 * (l0 : ℝ) := by
      have : ((2 * M - 3000000 : Int) : ℝ) ≤ ((3 * l0 : Int) : ℝ) := by exact_mod_cast h3l0
      push_cast at this; linarith
    have h2 : 3 * (r1 : ℝ) ≤ (2 * (M : ℝ) + 3000000 : ℝ) := by
      have : ((3 * r1 : Int) : ℝ) ≤ ((2 * M + 3000000 : Int) : ℝ) := by exact_mod_cast h3r1
      push_cast at this; linarith
    norm_num [M] at h1 h2 hx0 hy1
    constructor <;> linarith
  | single g1 =>
    intro l0 l1 r0 r1 hvalid hl0 hx0 hx1 hy0 hy1
    exfalso
    dsimp only [checkTree] at hvalid
    split_ifs at hvalid with hbox
    · set l1' : Int := max l1 l0
      set r0' : Int := min r0 r1
      cases hg1 : gainCert (M - r0') (M / 2) g1 with
      | none => rw [hg1] at hvalid; simp at hvalid
      | some g =>
        rw [hg1] at hvalid
        dsimp only at hvalid
        have hxyM : (M : ℝ) * x < (M : ℝ) * y := mul_lt_mul_of_pos_left hxy hM_r
        have hl1'_le : (l1' : ℝ) ≤ (M : ℝ) * y := by
          dsimp [l1']; rw [Int.cast_max]; exact max_le hy0 (le_trans hx0 hxyM.le)
        have hr0'_ge : (M : ℝ) * x ≤ (r0' : ℝ) := by
          dsimp [r0']; rw [Int.cast_min]; exact le_min hx1 (le_trans hxyM.le hy1)
        have hl0_le_l1' : (l0 : ℝ) ≤ (l1' : ℝ) := by exact_mod_cast le_max_right l1 l0
        have hl0_r : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0
        have hdet_le : (detI l0 l1' : ℝ) ≤ (S : ℝ) * (u ^ 2)⁻¹ := by
          rw [hdet_real]; simp only [detI, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
          nlinarith [hx0, hl1'_le, hxyM, hl0_le_l1', hl0_r]
        have hr_ge : ((M - r0' : Int) : ℝ) / (M : ℝ) ≤ (Real.sqrt (1 - x)) ^ 2 := by
          rw [Real.sq_sqrt (by linarith), div_le_iff₀ hM_r]
          push_cast; linarith
        obtain ⟨hg0, hg_le⟩ := gainCert_sound hg1 le_rfl (Real.sqrt (1 - x)) hr_ge (Real.sqrt_nonneg _)
        have hhalf : ((M / 2 : Int) : ℝ) / (M : ℝ) = 1 / 2 := by norm_num [M]
        rw [hhalf] at hg_le
        exact hexclude g (detI l0 l1') hvalid hg0 hdet_le (by linarith [hg_le, hsingle])
  | double rRad g1 g2 =>
    intro l0 l1 r0 r1 hvalid hl0 hx0 hx1 hy0 hy1
    exfalso
    dsimp only [checkTree] at hvalid
    split_ifs at hvalid with hbox hmult
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbox hmult
      obtain ⟨⟨⟨_, _⟩, hrt⟩, hr1_pos⟩ := hbox
      obtain ⟨hmult_nn, hmult_le⟩ := hmult
      set l1' : Int := max l1 l0
      set r0' : Int := min r0 r1
      set radius : Int := rRad / 2
      set mult : Int := sqI r1 - 2 * sqI (r1 - l0)
      cases hga : gainCert (M - r0') radius g1 with
      | none => rw [hga] at hvalid; simp at hvalid
      | some ga =>
        cases hgb : gainCert (M - r1) radius g2 with
        | none => rw [hga, hgb] at hvalid; simp at hvalid
        | some gb =>
          rw [hga, hgb] at hvalid
          dsimp only at hvalid
          have hxyM : (M : ℝ) * x < (M : ℝ) * y := mul_lt_mul_of_pos_left hxy hM_r
          have hl1'_le : (l1' : ℝ) ≤ (M : ℝ) * y := by
            dsimp [l1']; rw [Int.cast_max]; exact max_le hy0 (le_trans hx0 hxyM.le)
          have hr0'_ge : (M : ℝ) * x ≤ (r0' : ℝ) := by
            dsimp [r0']; rw [Int.cast_min]; exact le_min hx1 (le_trans hxyM.le hy1)
          have hl0_le_l1' : (l0 : ℝ) ≤ (l1' : ℝ) := by exact_mod_cast le_max_right l1 l0
          have hl0_r : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0
          have hr1_r : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast hr1_pos
          have hdet_le : (detI l0 l1' : ℝ) ≤ (S : ℝ) * (u ^ 2)⁻¹ := by
            rw [hdet_real]; simp only [detI, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
            nlinarith only [hx0, hl1'_le, hxyM, hl0_le_l1', hl0_r]
          obtain ⟨hrr0, hrr_le, _⟩ := isSqrtFloor_spec hrt
          have h2s_le_k : 2 * ((radius : ℝ) / (M : ℝ)) ≤ Real.sqrt (1 - y) := by
            have h1 : (radius : ℝ) ≤ (rRad : ℝ) / 2 := by
              have := int_ediv_le_div (a := rRad) (b := 2) (by decide)
              simpa [radius] using this
            have h2 : (rRad : ℝ) ≤ (M : ℝ) * Real.sqrt (1 - y) := by
              have hle_m : ((M * (M - r1) : Int) : ℝ) ≤ (M : ℝ) ^ 2 * (1 - y) := by
                push_cast; nlinarith only [hy1, hM_r]
              have hrt_le := Real.sqrt_le_sqrt hle_m
              rw [Real.sqrt_mul (sq_nonneg (M : ℝ)), Real.sqrt_sq hM_r.le] at hrt_le
              exact le_trans hrr_le hrt_le
            rw [mul_div_assoc', div_le_iff₀ hM_r]; linarith only [h1, h2]
          have hrad_le_half : radius ≤ M / 2 := by
            have h1 : (radius : ℝ) ≤ (M : ℝ) / 2 := by
              have hk_le1 : Real.sqrt (1 - y) ≤ 1 := by
                rw [Real.sqrt_le_one]; linarith
              have : 2 * ((radius : ℝ) / (M : ℝ)) ≤ 1 := le_trans h2s_le_k hk_le1
              rw [mul_div_assoc', div_le_iff₀ hM_r] at this; linarith
            have : (radius : ℝ) ≤ ((M / 2 : Int) : ℝ) := by
              have hM2 : ((M / 2 : Int) : ℝ) = (M : ℝ) / 2 := by norm_num [M]
              linarith
            exact_mod_cast this
          have hrx_ge : ((M - r0' : Int) : ℝ) / (M : ℝ) ≤ (Real.sqrt (1 - x)) ^ 2 := by
            rw [Real.sq_sqrt (by linarith), div_le_iff₀ hM_r]; push_cast; linarith
          have hry_ge : ((M - r1 : Int) : ℝ) / (M : ℝ) ≤ (Real.sqrt (1 - y)) ^ 2 := by
            rw [Real.sq_sqrt (by linarith), div_le_iff₀ hM_r]; push_cast; linarith
          obtain ⟨hga0, hga_le⟩ := gainCert_sound hga hrad_le_half (Real.sqrt (1 - x)) hrx_ge (Real.sqrt_nonneg _)
          obtain ⟨hgb0, hgb_le⟩ := gainCert_sound hgb hrad_le_half (Real.sqrt (1 - y)) hry_ge (Real.sqrt_nonneg _)
          have hsq_r1_pos : (0 : Int) < sqI r1 := by dsimp [sqI]; nlinarith
          have hex0 : 0 ≤ ga + (mult * gb) / sqI r1 :=
            add_nonneg hga0 (Int.ediv_nonneg (mul_nonneg hmult_nn hgb0) hsq_r1_pos.le)
          -- Compare `mult / r1²` with `d₀ = 1 - 2 (1 - x / y)²`
          have hmult_le_d0 : (mult : ℝ) / ((sqI r1 : Int) : ℝ) ≤ 1 - 2 * (1 - x / y) ^ 2 := by
            have hratio : (l0 : ℝ) / (r1 : ℝ) ≤ x / y := by
              have hy_pos : 0 < y := by linarith
              rw [div_le_div_iff₀ hr1_r hy_pos]
              have h1 : (l0 : ℝ) * ((M : ℝ) * y) ≤ ((M : ℝ) * x) * (r1 : ℝ) :=
                mul_le_mul hx0 hy1 (by positivity) (by positivity)
              nlinarith [h1, hM_r]
            have h1xy : 1 - x / y ≤ (r1 - l0 : ℝ) / (r1 : ℝ) := by
              have : (r1 - l0 : ℝ) / (r1 : ℝ) = 1 - (l0 : ℝ) / (r1 : ℝ) := by field_simp [hr1_r.ne']
              linarith
            have h1xy_nn : 0 ≤ 1 - x / y := by
              rw [sub_nonneg, div_le_one (by linarith)]; exact hxy.le
            have hsq_cmp : (1 - x / y) ^ 2 ≤ ((r1 - l0 : ℝ) / (r1 : ℝ)) ^ 2 := by
              nlinarith [h1xy, h1xy_nn]
            have hrew : (mult : ℝ) / ((sqI r1 : Int) : ℝ) = 1 - 2 * ((r1 - l0 : ℝ) / (r1 : ℝ)) ^ 2 := by
              dsimp [mult, sqI]; push_cast; field_simp [hr1_r.ne']
            rw [hrew]; linarith
          have hmgb_le : (((mult * gb) / sqI r1 : Int) : ℝ) / (M : ℝ) ≤
              (1 - 2 * (1 - x / y) ^ 2) * max 0 (gainL ((radius : ℝ) / (M : ℝ)) (Real.sqrt (1 - y))) := by
            have hdiv := int_ediv_le_div (a := mult * gb) hsq_r1_pos
            have h1 : (((mult * gb) / sqI r1 : Int) : ℝ) / (M : ℝ) ≤
                ((mult : ℝ) / ((sqI r1 : Int) : ℝ)) * ((gb : ℝ) / (M : ℝ)) := by
              have hstep := div_le_div_of_nonneg_right hdiv hM_r.le
              push_cast at hstep
              linarith [hstep, show (mult : ℝ) * (gb : ℝ) / ((sqI r1 : Int) : ℝ) / (M : ℝ) =
                ((mult : ℝ) / ((sqI r1 : Int) : ℝ)) * ((gb : ℝ) / (M : ℝ)) by ring]
            have hmult_div_nn : 0 ≤ (mult : ℝ) / ((sqI r1 : Int) : ℝ) :=
              div_nonneg (by exact_mod_cast hmult_nn) (by exact_mod_cast hsq_r1_pos.le)
            have hgb_div_nn : 0 ≤ (gb : ℝ) / (M : ℝ) := div_nonneg (by exact_mod_cast hgb0) hM_r.le
            exact le_trans h1 (mul_le_mul hmult_le_d0 hgb_le hgb_div_nn (le_trans hmult_div_nn hmult_le_d0))
          have hbound : ((ga + (mult * gb) / sqI r1 : Int) : ℝ) / (M : ℝ) + Real.pi / 4 ≤ u := by
            push_cast; rw [add_div]
            by_cases hrad_pos : 0 < radius
            · have hs_pos : 0 < (radius : ℝ) / (M : ℝ) := div_pos (by exact_mod_cast hrad_pos) hM_r
              have hd := hdouble ((radius : ℝ) / (M : ℝ)) hs_pos h2s_le_k
              linarith [hga_le, hmgb_le, hd]
            · push Not at hrad_pos
              have hzero_of_rad : ∀ (h2 : Int) (gc : GainCert) (val : Int),
                  gainCert h2 radius gc = some val → val = 0 := by
                intro h2 gc val hgc
                cases gc with
                | zero => simp [gainCert] at hgc; exact hgc.symm
                | full =>
                  dsimp only [gainCert] at hgc
                  have hf : (decide (h2 ≥ M / 4) && decide (radius > 0) &&
                      decide (h2 * M ≥ sqI (radius + M / 2))) = false := by
                    have : decide (radius > 0) = false := decide_eq_false (by omega)
                    simp [this]
                  rw [hf] at hgc; simp at hgc
                | overlap _ _ _ _ _ =>
                  dsimp only [gainCert] at hgc
                  have hf : (decide (h2 ≥ M / 4) && decide (radius > 0)) = false := by
                    have : decide (radius > 0) = false := decide_eq_false (by omega)
                    simp [this]
                  rw [hf] at hgc; simp at hgc
              have hga_z : ga = 0 := hzero_of_rad (M - r0') g1 ga hga
              have hgb_z : gb = 0 := hzero_of_rad (M - r1) g2 gb hgb
              rw [hga_z, hgb_z]; simp
              linarith [hsingle, le_max_left (0 : ℝ) (gainL (1 / 2) (Real.sqrt (1 - x)))]
          exact hexclude (ga + (mult * gb) / sqI r1) (detI l0 l1') hvalid hex0 hdet_le hbound
  | split0 left right ihL ihR =>
    intro l0 l1 r0 r1 hvalid hl0 hx0 hx1 hy0 hy1
    unfold checkTree at hvalid
    simp only [Bool.and_eq_true] at hvalid
    have hxyM : (M : ℝ) * x < (M : ℝ) * y := mul_lt_mul_of_pos_left hxy hM_r
    set l1' : Int := max l1 l0
    set r0' : Int := min r0 r1
    set mid : Int := (l0 + r0') / 2
    have hl1'_le : (l1' : ℝ) ≤ (M : ℝ) * y := by
      dsimp [l1']; rw [Int.cast_max]; exact max_le hy0 (le_trans hx0 hxyM.le)
    have hr0'_ge : (M : ℝ) * x ≤ (r0' : ℝ) := by
      dsimp [r0']; rw [Int.cast_min]; exact le_min hx1 (le_trans hxyM.le hy1)
    rcases le_total ((M : ℝ) * x) (mid : ℝ) with hL | hR
    · exact ihL l0 l1' mid r1 hvalid.1 hl0 hx0 hL hl1'_le hy1
    · have hmid_pos : 0 < mid := by
        have hle : (l0 : ℝ) ≤ (r0' : ℝ) := le_trans hx0 hr0'_ge
        have hle_i : l0 ≤ r0' := by exact_mod_cast hle
        dsimp [mid]; omega
      exact ihR mid l1' r0' r1 hvalid.2 hmid_pos hR hr0'_ge hl1'_le hy1
  | split1 left right ihL ihR =>
    intro l0 l1 r0 r1 hvalid hl0 hx0 hx1 hy0 hy1
    unfold checkTree at hvalid
    simp only [Bool.and_eq_true] at hvalid
    have hxyM : (M : ℝ) * x < (M : ℝ) * y := mul_lt_mul_of_pos_left hxy hM_r
    set l1' : Int := max l1 l0
    set r0' : Int := min r0 r1
    set mid : Int := (l1' + r1) / 2
    have hl1'_le : (l1' : ℝ) ≤ (M : ℝ) * y := by
      dsimp [l1']; rw [Int.cast_max]; exact max_le hy0 (le_trans hx0 hxyM.le)
    have hr0'_ge : (M : ℝ) * x ≤ (r0' : ℝ) := by
      dsimp [r0']; rw [Int.cast_min]; exact le_min hx1 (le_trans hxyM.le hy1)
    rcases le_total ((M : ℝ) * y) (mid : ℝ) with hL | hR
    · exact ihL l0 l1' r0' mid hvalid.1 hl0 hx0 hr0'_ge hl1'_le hL
    · exact ihR l0 mid r0' r1 hvalid.2 hl0 hx0 hr0'_ge hR hy1

/-- Real soundness of the kernel-verified `PartVCert.fullTree`: any real `(x, y, u)` with
`1/2 < x < y ≤ 8/10`, `√3/2 ≤ u ≤ 1`, `u⁻² = 4xy - x²`, obeying the single-label gain bound
at `s = 1/2` and the attenuated double-label gain bound for all `0 < s ≤ √(1 - y) / 2` with
`d₀ = 1 - 2 (1 - x / y)²`, must lie in the retained triangular box `2/3 - 1/1000 ≤ x` and
`y ≤ 2/3 + 1/1000`. -/
theorem partV_enclosure_sound
    (x y u : ℝ)
    (hx_lo : 1 / 2 < x) (hxy : x < y) (hy_hi : y ≤ 8 / 10)
    (hu_lo : Real.sqrt 3 / 2 ≤ u) (hu_hi : u ≤ 1)
    (hdet : u ^ (-2 : ℤ) = 4 * x * y - x ^ 2)
    (hsingle : Real.pi / 4 + max 0 (gainL (1 / 2) (Real.sqrt (1 - x))) ≤ u)
    (hdouble :
      let h := Real.sqrt (1 - x)
      let k := Real.sqrt (1 - y)
      let d₀ := 1 - 2 * (1 - x / y) ^ 2
      ∀ s : ℝ, 0 < s → 2 * s ≤ k → Real.pi / 4 + max 0 (gainL s h) + d₀ * max 0 (gainL s k) ≤ u) :
    2 / 3 - 1 / 1000 ≤ x ∧ y ≤ 2 / 3 + 1 / 1000 := by
  have hx_lt23 : x < 2 / 3 := by
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
    have hdet_inv : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    have hdet_le : 4 * x * y - x ^ 2 ≤ 4 / 3 := by
      rw [← hdet, hdet_inv, ← one_div, div_le_iff₀ (sq_pos_of_pos hu_pos)]
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [hu_lo, Real.sqrt_nonneg 3, h3]
    have h3x : 3 * x ^ 2 < 4 / 3 := by nlinarith [hx_lo, hxy, hdet_le]
    nlinarith [hx_lo, h3x]
  refine checkTree_sound x y u hx_lo hxy hy_hi hu_lo hu_hi hdet hsingle hdouble
    fullTree 500000000 500000000 666666667 800000000 fullTree_valid (by decide) ?_ ?_ ?_ ?_
  · norm_num [M]; linarith
  · norm_num [M]; linarith
  · norm_num [M]; linarith
  · norm_num [M]; linarith

end RotationsPlanar.PartVSoundness
