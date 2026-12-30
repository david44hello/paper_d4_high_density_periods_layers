-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec3TwinHeights
public import FourierGaps.WavePair
public import FourierGaps.ArbitraryArc
public import FourierGaps.WaveShift
public import FourierGaps.TwoLabels
public import FourierGaps.Coincident

/-!
# Section 4: A second independent generator, including labels outside the disk
Version 1.00. Constructs a reduced primitive plane `⟨x, y⟩` with third reduced generator `z`
satisfying the Section 5 length bound `‖x‖² + ‖shadow x y‖² < C(u)` and establishes:
- for distinct heights (`0 < P.τ`), both `x` and `y` have common pure modes (`P.coherent x`, `P.coherent y`);
- for repeated heights (`P.τ = 0`), both `x` and `y` have sign `-1` (`P.seq · true n = -P.seq · false n`).
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps Line Real MeasureTheory FourierTransform
open scoped InnerProductSpace Classical ComplexConjugate Matrix SchwartzMap ContDiff

/-- Output of Section 4: a reduced primitive 3-frame `![x, y, z]` of `spectrum3 D.v b`
ready for Section 5's last-direction classification. -/
structure SevenPlane {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b) (x y z : E4) : Prop where
  same : LayerFrame.Same (reciprocal D.v b) ![x, y, z]
  normal : NormalFrame D.v ![x, y, z]
  volume : covol ![x, y, z] = 1 / (2 * u)
  proj : shadow x y ≠ 0
  reduced : ‖z‖ ^ 2 ≤ ‖shadow x z‖ ^ 2 + ‖x‖ ^ 2 / 4
  angle : |2 * ⟪shadow x y, shadow x z⟫_ℝ| ≤ ‖shadow x y‖ ^ 2
  total_lo : u ≤ 5 / 2 → ‖x‖ ^ 2 + ‖shadow x y‖ ^ 2 < 91 / 100
  total_hi : 5 / 2 ≤ u → ‖x‖ ^ 2 + ‖shadow x y‖ ^ 2 < 892 / 1000
  distinct_phase : 0 < P.τ → P.coherent x ∧ P.coherent y
  repeated_sign : P.τ = 0 →
    (∀ n, P.seq x true n = -P.seq x false n) ∧
    (∀ n, P.seq y true n = -P.seq y false n)

/-- Section 5 length bound `b² + c² < C(u)` for `√6 ≤ u ≤ √7` (`C = 0.91` for `u ≤ 5/2`,
`C = 0.892` for `5/2 ≤ u`). -/
private lemma length_bound_seven {u b c : ℝ}
    (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (hb : 0 < b) (hblo : (1 - u ^ 2 / 16) / 4 ≤ b ^ 2)
    (hbhi : b ^ 2 ≤ 7 / 16) (hbhi5 : 5 / 2 ≤ u → b ^ 2 ≤ 431 / 1000)
    (hc : c ^ 2 ≤ cap u b + b ^ 2 / 4) :
    (u ≤ 5 / 2 → b ^ 2 + c ^ 2 < 91 / 100) ∧
    (5 / 2 ≤ u → b ^ 2 + c ^ 2 < 892 / 1000) := by
  have hb_lo : 3 / 8 ≤ b := by
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3 / 8) hb.le).mp
    nlinarith only [hu7, hblo]
  constructor
  · intro _
    have hb_hi : b ≤ 6615 / 10000 := by
      apply (sq_le_sq₀ hb.le (by norm_num : (0 : ℝ) ≤ 6615 / 10000)).mp
      nlinarith only [hbhi]
    have hchord : 0 ≤ (b - 3 / 8) * (6615 / 10000 - b) * (b + 3 / 8 + 6615 / 10000) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hb_lo) (sub_nonneg.mpr hb_hi)) (by positivity)
    -- `f(b) = (91/100 - 5/4 * b^2) * b` is concave on `[3/8, 0.6615]` and exceeds `0.24` at both ends.
    have hpoly : (24 / 100 : ℝ) < (91 / 100 - 5 * b ^ 2 / 4) * b := by
      nlinarith only [hchord, hb_lo, hb_hi]
    have hsu : (100 / 24 : ℝ) < Real.sqrt 3 * u := by
      apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith only [hu6]
    have hcap : cap u b < 91 / 100 - 5 * b ^ 2 / 4 := by
      unfold cap
      apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt 3 * u * b)).mpr
      have h1 : (1 : ℝ) < (24 / 100) * (Real.sqrt 3 * u) := by linarith only [hsu]
      have h2 : (24 / 100 : ℝ) * (Real.sqrt 3 * u) <
          ((91 / 100 - 5 * b ^ 2 / 4) * b) * (Real.sqrt 3 * u) :=
        mul_lt_mul_of_pos_right hpoly (by positivity)
      linarith only [h1, h2]
    linarith only [hc, hcap]
  · intro hu5
    have hb5 := hbhi5 hu5
    have hb_hi : b ≤ 6566 / 10000 := by
      apply (sq_le_sq₀ hb.le (by norm_num : (0 : ℝ) ≤ 6566 / 10000)).mp
      nlinarith only [hb5]
    have hchord : 0 ≤ (b - 3 / 8) * (6566 / 10000 - b) * (b + 3 / 8 + 6566 / 10000) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hb_lo) (sub_nonneg.mpr hb_hi)) (by positivity)
    have hpoly : (2315 / 10000 : ℝ) < (892 / 1000 - 5 * b ^ 2 / 4) * b := by
      nlinarith only [hchord, hb_lo, hb_hi]
    have hsu : (10000 / 2315 : ℝ) < Real.sqrt 3 * u := by
      apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith only [hu5]
    have hcap : cap u b < 892 / 1000 - 5 * b ^ 2 / 4 := by
      unfold cap
      apply (div_lt_iff₀ (by positivity : 0 < Real.sqrt 3 * u * b)).mpr
      have h1 : (1 : ℝ) < (2315 / 10000) * (Real.sqrt 3 * u) := by linarith only [hsu]
      have h2 : (2315 / 10000 : ℝ) * (Real.sqrt 3 * u) <
          ((892 / 1000 - 5 * b ^ 2 / 4) * b) * (Real.sqrt 3 * u) :=
        mul_lt_mul_of_pos_right hpoly (by positivity)
      linarith only [h1, h2]
    linarith only [hc, hcap]

/-- Section 4 Eq. (5): if every independent label has squared length at least `p = 1 - u²/16`,
then `‖x‖ < 0.41`. -/
private lemma eq5_first_lt {v x p' q' : E4} {u : ℝ}
    (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (hn : NormalFrame v ![x, p', q']) (hv : covol ![x, p', q'] = 1 / (2 * u))
    (hb : 0 < ‖x‖) (hbhi : ‖x‖ ^ 2 ≤ 7 / 16)
    (hmin : ‖shadow x p'‖ ≤ ‖shadow x q'‖)
    (hlo : 0 ≤ ⟪shadow x p', shadow x q'⟫_ℝ)
    (hhi : 2 * ⟪shadow x p', shadow x q'⟫_ℝ ≤ ‖shadow x p'‖ ^ 2)
    (hy : ∀ m : ℤ, 1 - u ^ 2 / 16 ≤ ‖p' + (m : ℝ) • x‖ ^ 2)
    (hz : ∀ m : ℤ, 1 - u ^ 2 / 16 ≤ ‖q' + (m : ℝ) • x‖ ^ 2)
    (hw : ∀ m : ℤ, 1 - u ^ 2 / 16 ≤ ‖(p' - q') + (m : ℝ) • x‖ ^ 2) :
    ‖x‖ < 41 / 100 := by
  have hx := norm_pos_iff.mp hb
  obtain ⟨a, b, c, ha, hb', hc, hs, h1, h2, h3⟩ := tri_lifts hx hy hz hw
  have hm := pow_le_pow_left₀ (norm_nonneg _) hmin 2
  have he := reduced_triangle hn hx hv
  have ht : ‖shadow x (p' - q')‖ ^ 2 =
      ‖shadow x p'‖ ^ 2 - 2 * ⟪shadow x p', shadow x q'⟫_ℝ + ‖shadow x q'‖ ^ 2 := by
    rw [shadow_sub, norm_sub_sq_real]
  have hbp : ‖x‖ ^ 2 ≤ 1 - u ^ 2 / 16 := by linarith only [hbhi, hu7]
  have hF := triArea_lower_of_lifts (1 - u ^ 2 / 16) ‖x‖ a b c (‖shadow x p'‖ ^ 2) (‖shadow x q'‖ ^ 2)
    (‖shadow x (p' - q')‖ ^ 2) hb hbp ha hb' hc hs h1 h2 h3
    (by linarith only [hm, sq_nonneg ‖shadow x (p' - q')‖])
    (by linarith only [ht, hhi, sq_nonneg ‖shadow x p'‖])
    (by linarith only [ht, hlo])
  have harea : 4 * u ^ 2 * ‖x‖ ^ 2 * triArea (‖shadow x p'‖ ^ 2) (‖shadow x q'‖ ^ 2)
      (‖shadow x (p' - q')‖ ^ 2) = 1 := by
    rw [ht, triArea]
    calc
      4 * u ^ 2 * ‖x‖ ^ 2 * _ = 4 * u ^ 2 * (1 / (2 * u)) ^ 2 := by rw [he]; ring
      _ = 1 := by field_simp; ring
  have heq5 : u ^ 2 * ‖x‖ ^ 2 * (1 - u ^ 2 / 16) * (3 * (1 - u ^ 2 / 16) - ‖x‖ ^ 2) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 4 * u ^ 2 * ‖x‖ ^ 2)
    linarith only [hmul, harea]
  by_contra! hge
  have hB : (1681 / 10000 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith only [hge]
  have hmono : (1681 / 10000 : ℝ) * (3 * (1 - u ^ 2 / 16) - 1681 / 10000) ≤
      ‖x‖ ^ 2 * (3 * (1 - u ^ 2 / 16) - ‖x‖ ^ 2) := by
    have hpos : 0 ≤ 3 * (1 - u ^ 2 / 16) - ‖x‖ ^ 2 - 1681 / 10000 := by linarith only [hbhi, hu7]
    nlinarith only [hB, hpos]
  have hp0 : 0 ≤ 1 - u ^ 2 / 16 := by linarith only [hu7]
  have hu2p : 0 ≤ u ^ 2 * (1 - u ^ 2 / 16) := mul_nonneg (sq_nonneg u) hp0
  have hstep1 : u ^ 2 * (1 - u ^ 2 / 16) * ((1681 / 10000 : ℝ) * (3 * (1 - u ^ 2 / 16) - 1681 / 10000)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hmono hu2p
    linarith only [this, heq5]
  -- Concavity of `t ↦ t * (1 - t/16) * (3*(1 - t/16) - 1681/10000)` on `[6, 7]`!
  have hconc : 0 ≤ (u ^ 2 - 6) * (7 - u ^ 2) * (16 * (6 - 1681 / 10000 : ℝ) - 3 * (u ^ 2 + 13)) := by
    have h1' : 0 ≤ u ^ 2 - 6 := sub_nonneg.mpr hu6
    have h2' : 0 ≤ 7 - u ^ 2 := sub_nonneg.mpr hu7
    have h3' : 0 ≤ 16 * (6 - 1681 / 10000 : ℝ) - 3 * (u ^ 2 + 13) := by linarith only [hu7]
    positivity
  have hgt1 : (1 : ℝ) < u ^ 2 * (1 - u ^ 2 / 16) * ((1681 / 10000 : ℝ) * (3 * (1 - u ^ 2 / 16) - 1681 / 10000)) := by
    have hid : u ^ 2 * (1 - u ^ 2 / 16) * (3 * (1 - u ^ 2 / 16) - 1681 / 10000 : ℝ) -
        ((7 - u ^ 2) * (6 * (1 - 6 / 16 : ℝ) * (3 * (1 - 6 / 16 : ℝ) - 1681 / 10000)) +
         (u ^ 2 - 6) * (7 * (1 - 7 / 16 : ℝ) * (3 * (1 - 7 / 16 : ℝ) - 1681 / 10000))) =
        (u ^ 2 - 6) * (7 - u ^ 2) * (16 * (6 - 1681 / 10000 : ℝ) - 3 * (u ^ 2 + 13)) / 256 := by ring
    nlinarith only [hid, hconc, hu6, hu7]
  linarith only [hstep1, hgt1]

private lemma schwartz_int_summable (g : 𝓢(ℝ, ℂ)) :
    Summable (fun n : ℤ => ‖g (n : ℝ)‖) := by
  let B : ℝ := (2 : ℝ) ^ 2 *
    ((Finset.Iic (2, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) g
  have hdec (t : ℝ) : (1 + ‖t‖) ^ 2 * ‖g t‖ ≤ B := by
    simpa only [B, norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0) le_rfl le_rfl g t)
  have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      simp
    exact ((summable_nat_add_iff 1).mpr h1).congr fun n => by push_cast; ring
  have hint : Summable (fun n : ℤ => ((1 + ‖(n : ℝ)‖) ^ 2)⁻¹) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hint.mul_left B)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hdec (n : ℝ)

/-- Helper: if two pure modes `a, b` satisfy `DoubleGap H δ a b`, `a 0 ≠ 0`, and `|s₁| < H`,
then their frequencies must agree modulo 1. -/
private lemma double_freq_eq {a b : SeqC} {H δ s₁ s₂ : ℝ}
    (hg : DoubleGap H δ a b) (ha0 : a 0 ≠ 0)
    (ha : ∀ n, a n = a 0 * freq s₁ (n : ℂ))
    (hb : ∀ n, b n = b 0 * freq s₂ (n : ℂ))
    (hs1 : |s₁| < H) : ∃ k : ℤ, s₁ - s₂ = k := by
  by_contra hne
  let d := min (Int.fract (s₁ - s₂)) (1 - Int.fract (s₁ - s₂))
  have hd_pos : 0 < d := by
    have h0 : 0 < Int.fract (s₁ - s₂) := by
      refine lt_of_le_of_ne (Int.fract_nonneg _) (fun h => hne ?_)
      have hf := Int.fract_add_floor (s₁ - s₂)
      rw [← h, zero_add] at hf
      exact ⟨⌊s₁ - s₂⌋, hf.symm⟩
    have h1 : 0 < 1 - Int.fract (s₁ - s₂) := sub_pos.mpr (Int.fract_lt_one _)
    exact lt_min h0 h1
  have hdist : ∀ k : ℤ, d ≤ |(s₂ + (k : ℝ)) - s₁| := by
    intro k
    have hf := Int.fract_add_floor (s₁ - s₂)
    set n := k - ⌊s₁ - s₂⌋
    have heq : (s₂ + (k : ℝ)) - s₁ = (n : ℝ) - Int.fract (s₁ - s₂) := by
      simp only [n, Int.cast_sub]; linarith only [hf]
    rw [heq]
    rcases le_or_gt n 0 with hn | hn
    · have hle : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      have hneg : (n : ℝ) - Int.fract (s₁ - s₂) ≤ 0 := by linarith [Int.fract_nonneg (s₁ - s₂)]
      rw [abs_of_nonpos hneg]
      exact (min_le_left _ _).trans (by linarith)
    · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnn : 0 ≤ (n : ℝ) - Int.fract (s₁ - s₂) := by linarith [Int.fract_lt_one (s₁ - s₂)]
      rw [abs_of_nonneg hnn]
      exact (min_le_right _ _).trans (by linarith)
  have hm : 0 < min (min 1 d) (H - |s₁|) := lt_min (lt_min zero_lt_one hd_pos) (sub_pos.mpr hs1)
  obtain ⟨r, hr, hrm⟩ := exists_between hm
  obtain ⟨W, _, hc⟩ := window_exists hr hrm
  have hc1 : W.c < 1 := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_left _ _))
  have hcd : W.c < d := lt_of_lt_of_le hc ((min_le_left _ _).trans (min_le_right _ _))
  have hcH : W.c < H - |s₁| := lt_of_lt_of_le hc (min_le_right _ _)
  obtain ⟨ψ0, _, hψ0s, hψ00, _⟩ := W.test 0
  let φ : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ s₁ ψ0
  have hφs : tsupport φ ⊆ Set.Icc (s₁ - W.c) (s₁ + W.c) := by
    refine closure_minimal (fun x hx => ?_) isClosed_Icc
    change (SchwartzMap.compSubConstCLM ℂ s₁ ψ0) x ≠ 0 at hx
    rw [SchwartzMap.compSubConstCLM_apply] at hx
    have hx' : x - s₁ ∈ tsupport ψ0 := subset_tsupport ψ0 hx
    obtain ⟨hl, hu⟩ := hψ0s hx'
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  have hφc : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport φ) hφs
  have hφ_sub : tsupport φ ⊆ Set.Ioo (-H) H :=
    hφs.trans (Set.Icc_subset_Ioo (by linarith only [hcH, neg_le_abs s₁])
      (by linarith only [hcH, le_abs_self s₁]))
  -- Modulate `φ` by `freq (-δ)` so `(𝓕 ψ) ξ = (𝓕 φ) (ξ + δ)`
  let m (x : ℝ) := freq (-δ) (x : ℂ)
  have hm_smooth : ContDiff ℝ ∞ m := by
    unfold m freq
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hψc : HasCompactSupport (m * (φ : ℝ → ℂ)) := hφc.mul_left
  let ψ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hψc (hm_smooth.mul (φ.smooth ⊤))
  have hψ_apply (x : ℝ) : ψ x = freq (-δ) (x : ℂ) * φ x := rfl
  have hψ_F (ξ : ℝ) : (𝓕 ψ) ξ = (𝓕 φ) (ξ + δ) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hψ_apply, freq, smul_eq_mul, Real.inner_apply]
    rw [← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 1; congr 1; push_cast; ring
  have hφ_s1 : φ s₁ = 1 := by simp [φ, SchwartzMap.compSubConstCLM_apply, hψ00]
  have hφ_z : ∀ n : ℤ, n ≠ 0 → φ (s₁ + (n : ℝ)) = 0 := fun n hn => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : |(n : ℝ)| ≤ W.c := abs_le.mpr (by
      have := hφs hmem; exact ⟨by linarith [this.1], by linarith [this.2]⟩)
    linarith
  have hψ_z : ∀ n : ℤ, ψ (s₂ + (n : ℝ)) = 0 := fun n => by
    rw [hψ_apply]
    have h0 : φ (s₂ + (n : ℝ)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h1 := hdist n
      have h2 : |(s₂ + (n : ℝ)) - s₁| ≤ W.c := abs_le.mpr (by
        have := hφs hmem; exact ⟨by linarith [this.1], by linarith [this.2]⟩)
      linarith
    rw [h0, mul_zero]
  have hpa : (∑' n : ℤ, (𝓕 φ) (n : ℝ) * freq s₁ (n : ℂ)) = 1 := by
    have hp := SchwartzMap.tsum_eq_tsum_fourier φ s₁
    rw [tsum_eq_single (0 : ℤ) hφ_z, Int.cast_zero, add_zero, hφ_s1] at hp
    refine (tsum_congr fun n => ?_).symm.trans hp.symm
    simp only [AddCircle.fourier_coe_apply, freq, Complex.ofReal_one, div_one]
    rw [mul_right_comm _ (n : ℂ) (s₁ : ℂ)]
  have hpb : (∑' n : ℤ, (𝓕 ψ) (n : ℝ) * freq s₂ (n : ℂ)) = 0 := by
    have hp := SchwartzMap.tsum_eq_tsum_fourier ψ s₂
    have h0 : (∑' n : ℤ, ψ (s₂ + (n : ℝ))) = 0 := by simp [hψ_z]
    rw [h0] at hp
    refine (tsum_congr fun n => ?_).symm.trans hp.symm
    simp only [AddCircle.fourier_coe_apply, freq, Complex.ofReal_one, div_one]
    rw [mul_right_comm _ (n : ℂ) (s₂ : ℂ)]
  have hsum_a : Summable (fun n : ℤ => a n * (𝓕 φ) (n : ℝ)) := by
    have hbd : ∀ n : ℤ, ‖a n * (𝓕 φ) (n : ℝ)‖ ≤ ‖a 0‖ * ‖(𝓕 φ) (n : ℝ)‖ := fun n => by
      rw [ha n, norm_mul, norm_mul, norm_freq]
      simp
    exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
      ((schwartz_int_summable (𝓕 φ)).mul_left ‖a 0‖)).of_norm
  have hsum_b : Summable (fun n : ℤ => b n * (𝓕 φ) ((n : ℝ) + δ)) := by
    have hbd : ∀ n : ℤ, ‖b n * (𝓕 φ) ((n : ℝ) + δ)‖ ≤ ‖b 0‖ * ‖(𝓕 ψ) (n : ℝ)‖ := fun n => by
      rw [hb n, ← hψ_F, norm_mul, norm_mul, norm_freq]
      simp
    exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
      ((schwartz_int_summable (𝓕 ψ)).mul_left ‖b 0‖)).of_norm
  have htot := (hg φ hφc hφ_sub).tsum_eq
  rw [hsum_a.tsum_add hsum_b] at htot
  have hta : (∑' n : ℤ, a n * (𝓕 φ) (n : ℝ)) = a 0 := by
    calc (∑' n : ℤ, a n * (𝓕 φ) (n : ℝ))
        = ∑' n : ℤ, a 0 * ((𝓕 φ) (n : ℝ) * freq s₁ (n : ℂ)) := tsum_congr fun n => by rw [ha n]; ring
      _ = a 0 * ∑' n : ℤ, (𝓕 φ) (n : ℝ) * freq s₁ (n : ℂ) := tsum_mul_left
      _ = a 0 := by rw [hpa, mul_one]
  have htb : (∑' n : ℤ, b n * (𝓕 φ) ((n : ℝ) + δ)) = 0 := by
    calc (∑' n : ℤ, b n * (𝓕 φ) ((n : ℝ) + δ))
        = ∑' n : ℤ, b 0 * ((𝓕 ψ) (n : ℝ) * freq s₂ (n : ℂ)) := tsum_congr fun n => by rw [hb n, ← hψ_F]; ring
      _ = b 0 * ∑' n : ℤ, (𝓕 ψ) (n : ℝ) * freq s₂ (n : ℂ) := tsum_mul_left
      _ = 0 := by rw [hpb, mul_zero]
  rw [hta, htb, add_zero] at htot
  exact ha0 htot

/-- Section 4 Eq. (6): numerical height bounds when `b < 0.41`, `c² < 0.597`, `0 ≤ z ≤ b/2`,
and `‖y‖² ≥ 1 - u²/16`. -/
private lemma eq6_bounds {u : ℝ} {x y : E4}
    (_hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (hb : 0 < ‖x‖) (hb41 : ‖x‖ < 41 / 100)
    (hc : ‖shadow x y‖ ^ 2 < 597 / 1000)
    (hxy0 : 0 ≤ ⟪x, y⟫_ℝ) (hxy_hi : 2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2)
    (hy_long : 1 - u ^ 2 / 16 ≤ ‖y‖ ^ 2) :
    ‖y‖ < 1 ∧ ‖y - x‖ < 1 ∧ ‖y + x‖ < 1 ∧ ‖x + x‖ < 1 ∧
    60 / 100 < Real.sqrt (1 - ‖y‖ ^ 2) ∧
    Real.sqrt (1 - ‖y‖ ^ 2) ≤ u / 4 ∧
    48 / 100 < Real.sqrt (1 - ‖y - x‖ ^ 2) ∧
    572 / 1000 < Real.sqrt (1 - ‖x + x‖ ^ 2) ∧
    u / 2 - Real.sqrt (1 - ‖x + x‖ ^ 2) <
      Real.sqrt (1 - ‖y - x‖ ^ 2) + Real.sqrt (1 - ‖y + x‖ ^ 2) := by
  set b := ‖x‖
  set z := ⟪x, y⟫_ℝ / b
  have hz0 : 0 ≤ z := div_nonneg hxy0 hb.le
  have hz_hi : z ≤ b / 2 := by
    rw [div_le_div_iff₀ hb (by norm_num : (0 : ℝ) < 2)]
    linarith only [hxy_hi, sq b]
  have hy_decomp : ‖y‖ ^ 2 = ‖shadow x y‖ ^ 2 + z ^ 2 := by
    have hsg := shadow_gram x y
    have hnz : b ^ 2 ≠ 0 := (pow_pos hb 2).ne'
    have h1 : ⟪x, y⟫_ℝ ^ 2 = z ^ 2 * b ^ 2 := by simp only [z]; field_simp
    have h2 : b ^ 2 * ‖shadow x y‖ ^ 2 = b ^ 2 * ‖y‖ ^ 2 - z ^ 2 * b ^ 2 := by
      rw [← h1]; exact hsg
    nlinarith only [h2, pow_pos hb 2]
  have hym_decomp : ‖y - x‖ ^ 2 = ‖shadow x y‖ ^ 2 + (b - z) ^ 2 := by
    rw [norm_sub_sq_real, hy_decomp]
    have hzb : z * b = ⟪x, y⟫_ℝ := div_mul_cancel₀ _ hb.ne'
    have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
    nlinarith only [hzb, hcomm]
  have hyp_decomp : ‖y + x‖ ^ 2 = ‖shadow x y‖ ^ 2 + (b + z) ^ 2 := by
    rw [norm_add_sq_real, hy_decomp]
    have hzb : z * b = ⟪x, y⟫_ℝ := div_mul_cancel₀ _ hb.ne'
    have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
    nlinarith only [hzb, hcomm]
  have h2x : ‖x + x‖ ^ 2 = 4 * b ^ 2 := by
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq]; ring
  have hy_sq_lt : ‖y‖ ^ 2 < 64 / 100 := by nlinarith only [hy_decomp, hc, hz0, hz_hi, hb, hb41]
  have hym_sq_lt : ‖y - x‖ ^ 2 < 1 - (48 / 100 : ℝ) ^ 2 := by
    nlinarith only [hym_decomp, hc, hz0, hz_hi, hb, hb41]
  have hyp_sq_lt : ‖y + x‖ ^ 2 < 1 := by nlinarith only [hyp_decomp, hc, hz0, hz_hi, hb, hb41]
  have h2x_sq_lt : ‖x + x‖ ^ 2 < 1 - (572 / 1000 : ℝ) ^ 2 := by nlinarith only [h2x, hb, hb41]
  have hy1 : ‖y‖ < 1 := by nlinarith only [hy_sq_lt, norm_nonneg y]
  have hym1 : ‖y - x‖ < 1 := by nlinarith only [hym_sq_lt, norm_nonneg (y - x)]
  have hyp1 : ‖y + x‖ < 1 := by nlinarith only [hyp_sq_lt, norm_nonneg (y + x)]
  have h2x1 : ‖x + x‖ < 1 := by nlinarith only [h2x_sq_lt, norm_nonneg (x + x)]
  have h_hy : 60 / 100 < Real.sqrt (1 - ‖y‖ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [hy_sq_lt])
  have h_hy_hi : Real.sqrt (1 - ‖y‖ ^ 2) ≤ u / 4 :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [hu0], by linarith only [hy_long]⟩
  have h_hm : 48 / 100 < Real.sqrt (1 - ‖y - x‖ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [hym_sq_lt])
  have h_h2 : 572 / 1000 < Real.sqrt (1 - ‖x + x‖ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [h2x_sq_lt])
  -- Algebraic proof of `h_- + h_+ > 0.756 > u/2 - h_2`:
  have hsum_gt : 756 / 1000 < Real.sqrt (1 - ‖y - x‖ ^ 2) + Real.sqrt (1 - ‖y + x‖ ^ 2) := by
    set A := 1 - ‖shadow x y‖ ^ 2
    have hA : 403 / 1000 < A := by linarith only [hc]
    set u1 := 1 - ‖y - x‖ ^ 2
    set u2 := 1 - ‖y + x‖ ^ 2
    have hu1_eq : u1 = A - (b - z) ^ 2 := by simp only [u1, A]; linarith only [hym_decomp]
    have hu2_eq : u2 = A - (b + z) ^ 2 := by simp only [u2, A]; linarith only [hyp_decomp]
    have hu1_nn : 0 ≤ u1 := by linarith only [hym_sq_lt]
    have hu2_nn : 0 ≤ u2 := by linarith only [hyp_sq_lt]
    -- Compare `(√u1 + √u2)^2 = u1 + u2 + 2√(u1*u2)` with `(0.756)^2`:
    have hz2 : z ^ 2 ≤ b ^ 2 / 4 := by nlinarith only [hz0, hz_hi]
    have hb2 : b ^ 2 < 1681 / 10000 := by nlinarith only [hb, hb41]
    have hsum_lin : 2 * (403 / 1000 : ℝ) - 5 / 2 * (1681 / 10000) < u1 + u2 := by
      have : u1 + u2 = 2 * A - 2 * b ^ 2 - 2 * z ^ 2 := by rw [hu1_eq, hu2_eq]; ring
      nlinarith only [this, hA, hz2, hb2]
    have hprod_ge : (93 / 1000 : ℝ) ^ 2 < u1 * u2 := by
      have hid : u1 * u2 = (A - b ^ 2 - z ^ 2) ^ 2 - 4 * b ^ 2 * z ^ 2 := by
        rw [hu1_eq, hu2_eq]; ring
      have hterm1 : (403 / 1000 : ℝ) - 5 / 4 * (1681 / 10000) < A - b ^ 2 - z ^ 2 := by
        nlinarith only [hA, hz2, hb2]
      have hterm2 : 4 * b ^ 2 * z ^ 2 < (1681 / 10000 : ℝ) ^ 2 := by
        nlinarith only [hz2, hb2, sq_nonneg b, sq_nonneg z]
      have hpos1 : (0 : ℝ) ≤ 403 / 1000 - 5 / 4 * (1681 / 10000) := by norm_num
      have hsq1 : (403 / 1000 - 5 / 4 * (1681 / 10000 : ℝ)) ^ 2 < (A - b ^ 2 - z ^ 2) ^ 2 := by
        nlinarith only [hterm1, hpos1]
      nlinarith only [hid, hsq1, hterm2]
    have hsqrt_prod : (93 / 1000 : ℝ) < Real.sqrt (u1 * u2) := Real.lt_sqrt_of_sq_lt hprod_ge
    have hsq_sum : (756 / 1000 : ℝ) ^ 2 < (Real.sqrt u1 + Real.sqrt u2) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hu1_nn, Real.sq_sqrt hu2_nn, mul_assoc 2, ← Real.sqrt_mul hu1_nn]
      linarith only [hsum_lin, hsqrt_prod]
    nlinarith only [hsq_sum, Real.sqrt_nonneg u1, Real.sqrt_nonneg u2]
  have hu_hi : u / 2 < 1323 / 1000 := by nlinarith only [hu7, hu0]
  exact ⟨hy1, hym1, hyp1, h2x1, h_hy, h_hy_hi, h_hm, h_h2, by linarith only [hsum_gt, hu_hi, h_h2]⟩

private lemma freq_add_right' (a b c : ℝ) :
    freq a ((b + c : ℝ) : ℂ) = freq a (b : ℂ) * freq a (c : ℂ) := by
  simp only [freq, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma freq_int_one (k n : ℤ) : freq (k : ℝ) (n : ℂ) = 1 := by
  rw [freq]
  have : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) * (n : ℂ) =
      ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this]; exact Complex.exp_int_mul_two_pi_mul_I _

private lemma delta_eq_half_of_neg_one {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {k : ℤ} (hk : k = 1 ∨ k = -1) (hf : freq (-δ) ((k : ℝ) : ℂ) = -1) : δ = 1 / 2 := by
  have hre : Real.cos (2 * Real.pi * (-δ * (k : ℝ))) = -1 := by
    have h := congrArg Complex.re hf
    simp only [freq, Complex.neg_re, Complex.one_re] at h
    have hexp : (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-δ : ℝ) : ℂ) * ((k : ℝ) : ℂ))).re =
        Real.cos (2 * Real.pi * (-δ * (k : ℝ))) := by
      have harg : (2 * (Real.pi : ℂ) * Complex.I * ((-δ : ℝ) : ℂ) * ((k : ℝ) : ℂ)) =
          ((2 * Real.pi * (-δ * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    linarith only [h, hexp]
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.mp hre
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rcases hk with rfl | rfl
  · have heq : -δ = 1 / 2 + (m : ℝ) := by
      have : 2 * Real.pi * (-δ - (1 / 2 + (m : ℝ))) = 0 := by push_cast at hm; linarith
      have := (mul_eq_zero.mp this).resolve_left (by positivity)
      linarith
    have hm1 : m = -1 := by
      have hlo : (-2 : ℤ) < m := by exact_mod_cast (show (-2 : ℝ) < (m : ℝ) by linarith)
      have hhi : m < (0 : ℤ) := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
      omega
    subst hm1; push_cast at heq; linarith
  · have heq : δ = 1 / 2 + (m : ℝ) := by
      have : 2 * Real.pi * (δ - (1 / 2 + (m : ℝ))) = 0 := by push_cast at hm; linarith
      have := (mul_eq_zero.mp this).resolve_left (by positivity)
      linarith
    have hm0 : m = 0 := by
      have hlo : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by linarith)
      have hhi : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
      omega
    subst hm0; push_cast at heq; linarith

/-- Subcase B-i: distinct heights other than the half stagger (`0 < P.τ`, `P.delta ≠ 1/2`). -/
private lemma second_distinct_nonhalf {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b) (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : 0 < P.τ) (hne_half : P.delta ≠ 1 / 2)
    {x y : E4} (hx : x ∈ spectrum3 D.v b) (hy : y ∈ spectrum3 D.v b)
    (hx0 : x ≠ 0) (hy_ne_x : y - x ≠ 0) (hy_add_x : y + x ≠ 0) (hy0 : y ≠ 0)
    (hb41 : ‖x‖ < 41 / 100)
    (hy1 : ‖y‖ < 1) (hym1 : ‖y - x‖ < 1) (hyp1 : ‖y + x‖ < 1) (h2x1 : ‖x + x‖ < 1)
    (h_hy : 60 / 100 < Real.sqrt (1 - ‖y‖ ^ 2))
    (h_hy_hi : Real.sqrt (1 - ‖y‖ ^ 2) ≤ u / 4)
    (h_hm : 48 / 100 < Real.sqrt (1 - ‖y - x‖ ^ 2))
    (h_h2 : 572 / 1000 < Real.sqrt (1 - ‖x + x‖ ^ 2))
    (h_sum : u / 2 - Real.sqrt (1 - ‖x + x‖ ^ 2) <
      Real.sqrt (1 - ‖y - x‖ ^ 2) + Real.sqrt (1 - ‖y + x‖ ^ 2)) :
    P.coherent y := by
  have hu : 2 ≤ u := by nlinarith only [hu6, hu0]
  have hq : 0 < u / 2 := half_pos hu0
  have hq_hi : u / 2 < 1323 / 1000 := by nlinarith only [hu7, hu0]
  have hs1 : ‖x‖ ^ 2 < 1 - u ^ 2 / 16 := by nlinarith only [hb41, norm_nonneg x, hu7]
  obtain ⟨hr1, hrad1, hr1'⟩ := DoubleStack.cutoff hu hs1
  have hg_x := P.gap hu0 ht hg hx hx0 hr1
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_between (show 1 - DoubleStack.radius u x < 1 / 2 by linarith only [hrad1])
  obtain ⟨t, ht_abs, ha, hb'⟩ := double_phase (mul_pos hq hp) (P.delta_lt hu0)
    (P.seq_unit x false) (P.seq_unit x true) hg_x hr1' hr_lo hr_hi
  have ht_half : |t| < 1 / 2 := ht_abs.trans_lt hr_hi
  have hsign1 : P.seq x false 0 + P.seq x true 0 * freq (-P.delta) (t : ℂ) = 0 :=
    double_sign hg_x ha hb' (ht_half.trans hrad1)
  -- Normalized radii:
  set ry := DoubleStack.radius u y
  set rm := DoubleStack.radius u (y - x)
  set rp := DoubleStack.radius u (y + x)
  set r2 := DoubleStack.radius u (x + x)
  have hry_lo : 453 / 1000 < ry := by
    rw [show ry = Real.sqrt (1 - ‖y‖ ^ 2) / (u / 2) from rfl, lt_div_iff₀ hq]; nlinarith only [h_hy, hq_hi]
  have hry_hi : ry ≤ 1 / 2 := by
    rw [show ry = Real.sqrt (1 - ‖y‖ ^ 2) / (u / 2) from rfl, div_le_iff₀ hq]; linarith only [h_hy_hi]
  have hrm_lo : 362 / 1000 < rm := by
    rw [show rm = Real.sqrt (1 - ‖y - x‖ ^ 2) / (u / 2) from rfl, lt_div_iff₀ hq]; nlinarith only [h_hm, hq_hi]
  have hr2_lo : 432 / 1000 < r2 := by
    rw [show r2 = Real.sqrt (1 - ‖x + x‖ ^ 2) / (u / 2) from rfl, lt_div_iff₀ hq]; nlinarith only [h_h2, hq_hi]
  have hsum_r : 1 - r2 < rm + rp := by
    have : 1 - r2 = (u / 2 - Real.sqrt (1 - ‖x + x‖ ^ 2)) / (u / 2) := by
      simp only [r2, DoubleStack.radius]; field_simp
    have h2 : rm + rp = (Real.sqrt (1 - ‖y - x‖ ^ 2) + Real.sqrt (1 - ‖y + x‖ ^ 2)) / (u / 2) := by
      simp only [rm, rp, DoubleStack.radius, add_div]
    rw [this, h2]; exact div_lt_div_of_pos_right h_sum hq
  -- Bound `r2 ≤ 2 * |t| ≤ 1 - r2` using `x + x`!
  have h2x_ne : x + x ≠ 0 := by
    intro he; apply hx0; exact smul_right_injective E4 (by norm_num : (2 : ℝ) ≠ 0) (by
      simpa [two_smul] using he)
  have hg_2x := P.gap hu0 ht hg (spectrum3_add hx hx) h2x_ne h2x1
  have hf2 : ∀ (k : ℤ) (i : Bool),
      (∀ n, P.seq x i n = P.seq x i 0 * freq t (n : ℂ)) →
      ∀ n, P.seq (x + x) i n = P.seq (x + x) i 0 * freq (t + t + (k : ℝ)) (n : ℂ) := by
    intro k i he n
    rw [P.seq_add, he n, P.seq_add, freq_add, freq_add, mul_mul_mul_comm, freq_int_one, mul_one]
  have ht_lo : r2 ≤ |t + t| := by
    by_contra! hlt
    have hsign2 := double_sign hg_2x
      (by simpa using hf2 0 false ha) (by simpa using hf2 0 true hb') hlt
    rw [P.seq_add, P.seq_add, freq_add_right'] at hsign2
    have h1' : P.seq x false 0 = -(P.seq x true 0 * freq (-P.delta) (t : ℂ)) :=
      eq_neg_of_add_eq_zero_left hsign1
    rw [h1'] at hsign2
    have hfact : 2 * (P.seq x true 0 * freq (-P.delta) (t : ℂ)) ^ 2 = 0 := by linear_combination hsign2
    have hnz : 2 * (P.seq x true 0 * freq (-P.delta) (t : ℂ)) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero (phase4_nz _ _) (Complex.exp_ne_zero _)))
    exact hnz hfact
  have ht_hi : |t + t| ≤ 1 - r2 := by
    by_contra! hgt
    have hk : (|t + t + (-1 : ℤ)| < r2) ∨ (|t + t + (1 : ℤ)| < r2) := by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp ht_half
      rcases le_or_gt 0 (t + t) with hnn | hneg
      · left; rw [abs_of_nonneg hnn] at hgt; push_cast; rw [abs_lt]; constructor <;> linarith
      · right; rw [abs_of_neg hneg] at hgt; push_cast; rw [abs_lt]; constructor <;> linarith
    have contra : ∀ k : ℤ, (k = 1 ∨ k = -1) → |t + t + (k : ℝ)| < r2 → False := by
      intro k hk1 hlt
      have hsign2 := double_sign hg_2x (hf2 k false ha) (hf2 k true hb') hlt
      rw [P.seq_add, P.seq_add, freq_add_right', freq_add_right'] at hsign2
      have h1' : P.seq x false 0 = -(P.seq x true 0 * freq (-P.delta) (t : ℂ)) :=
        eq_neg_of_add_eq_zero_left hsign1
      rw [h1'] at hsign2
      have hfact : (P.seq x true 0 * freq (-P.delta) (t : ℂ)) ^ 2 *
          (1 + freq (-P.delta) ((k : ℝ) : ℂ)) = 0 := by linear_combination hsign2
      have hnz : (P.seq x true 0 * freq (-P.delta) (t : ℂ)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (mul_ne_zero (phase4_nz _ _) (Complex.exp_ne_zero _))
      have hfk : freq (-P.delta) ((k : ℝ) : ℂ) = -1 := by
        have := (mul_eq_zero.mp hfact).resolve_left hnz; linear_combination this
      exact hne_half (delta_eq_half_of_neg_one (mul_pos hq hp) (P.delta_lt hu0) hk1 hfk)
    rcases hk with h_m1 | h_p1
    · exact contra (-1) (Or.inr rfl) (by simpa using h_m1)
    · exact contra 1 (Or.inl rfl) (by simpa using h_p1)
  -- Gaps at `y`, `y - x`, `y + x`:
  have hg_y := P.gap hu0 ht hg hy hy0 hy1
  have hsub_mem : y - x ∈ spectrum3 D.v b := by
    rw [sub_eq_add_neg]; exact spectrum3_add hy (spectrum3_neg hx)
  have hg_m := P.gap hu0 ht hg hsub_mem hy_ne_x hym1
  have hg_p := P.gap hu0 ht hg (spectrum3_add hy hx) hy_add_x hyp1
  have hseq_sub : ∀ (i : Bool) (n : ℤ),
      P.seq (y - x) i n = (P.seq x i 0)⁻¹ * freq (-t) (n : ℂ) * P.seq y i n := by
    intro i n
    have h1 : P.seq y i n = P.seq (y - x) i n * P.seq x i n := by
      rw [← P.seq_add, sub_add_cancel]
    have h2 : P.seq x i n = P.seq x i 0 * freq t (n : ℂ) := by cases i; exacts [ha n, hb' n]
    have hinv : (freq t (n : ℂ))⁻¹ = freq (-t) (n : ℂ) := by
      simp [freq, ← Complex.exp_neg]
    rw [h2] at h1
    have hnz : P.seq x i 0 * freq t (n : ℂ) ≠ 0 := mul_ne_zero (phase4_nz _ _) (Complex.exp_ne_zero _)
    have h3 : P.seq (y - x) i n = P.seq y i n * (P.seq x i 0 * freq t (n : ℂ))⁻¹ := by
      rw [h1, mul_inv_cancel_right₀ hnz]
    rw [h3, mul_inv, hinv]; ring
  have hseq_add : ∀ (i : Bool) (n : ℤ),
      P.seq (y + x) i n = P.seq x i 0 * freq t (n : ℂ) * P.seq y i n := by
    intro i n
    rw [P.seq_add]
    have h2 : P.seq x i n = P.seq x i 0 * freq t (n : ℂ) := by cases i; exacts [ha n, hb' n]
    rw [h2]; ring
  -- Main step: `¬ joint (P.seq y false) (P.seq y true) s` for all `|s| < ry`!
  have hno_joint : ∀ s : ℝ, |s| < ry → ¬ joint (P.seq y false) (P.seq y true) s := by
    intro s hs hj
    -- Helper for `y - x` with shift `-t + k` (`k ∈ {-1, 0, 1}`):
    have kill_m : ∀ k : ℤ, (k = 0 ∨ k = 1 ∨ k = -1) → |s + (-t + (k : ℝ))| < rm → False := by
      intro k hk hlt
      have hg_y' : DoubleGap ry P.delta (fun n => (1 : ℂ) * freq 0 (n : ℂ) * P.seq y false n)
          (fun n => (1 : ℂ) * freq 0 (n : ℂ) * P.seq y true n) := by
        simpa [freq] using hg_y
      have hg_m' : DoubleGap rm P.delta
          (fun n => (P.seq x false 0)⁻¹ * freq (-t + (k : ℝ)) (n : ℂ) * P.seq y false n)
          (fun n => (P.seq x true 0)⁻¹ * freq (-t + (k : ℝ)) (n : ℂ) * P.seq y true n) := by
        have hfeq : ∀ (i : Bool) (n : ℤ), (P.seq x i 0)⁻¹ * freq (-t + (k : ℝ)) (n : ℂ) * P.seq y i n = P.seq (y - x) i n := by
          intro i n; rw [freq_add, freq_int_one, mul_one, hseq_sub]
        have hf0 : (fun n : ℤ => (P.seq x false 0)⁻¹ * freq (-t + (k : ℝ)) (n : ℂ) * P.seq y false n) = P.seq (y - x) false := funext (hfeq false)
        have hf1 : (fun n : ℤ => (P.seq x true 0)⁻¹ * freq (-t + (k : ℝ)) (n : ℂ) * P.seq y true n) = P.seq (y - x) true := funext (hfeq true)
        rw [hf0, hf1]; exact hg_m
      obtain ⟨ε, hε, h1⟩ := double_translate (t := s) hg_y' (by simpa using hs)
      obtain ⟨η, hη, h2⟩ := double_translate (t := s) hg_m' hlt
      have hdet := wave_separate hε hη hj h1 h2
      simp only [one_mul, freq_add_right'] at hdet
      have hf0 : freq (-P.delta) ((0 : ℝ) : ℂ) = 1 := by simp [freq]
      rw [hf0, mul_one] at hdet
      -- `hdet`: `(P.seq x true 0)⁻¹ * (freq (-δ) (-t) * freq (-δ) k) = (P.seq x false 0)⁻¹`
      have h1' : P.seq x false 0 = -(P.seq x true 0 * freq (-P.delta) (t : ℂ)) :=
        eq_neg_of_add_eq_zero_left hsign1
      have hft_inv : freq (-P.delta) (-(t : ℂ)) * freq (-P.delta) (t : ℂ) = 1 := by
        simp only [freq, ← Complex.exp_add]
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-P.delta : ℝ) : ℂ) * -(t : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((-P.delta : ℝ) : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]
      have hfk : freq (-P.delta) ((k : ℝ) : ℂ) = -1 := by
        have hnzt : P.seq x true 0 ≠ 0 := phase4_nz _ _
        have hnzf : P.seq x false 0 ≠ 0 := phase4_nz _ _
        have hmul := congrArg (fun z => z * (P.seq x true 0 * P.seq x false 0)) hdet
        have hlhs : (P.seq x true 0)⁻¹ * (freq (-P.delta) (-(t : ℂ)) * freq (-P.delta) ((k : ℝ) : ℂ)) *
            (P.seq x true 0 * P.seq x false 0) =
            -(P.seq x true 0 * freq (-P.delta) ((k : ℝ) : ℂ)) := by
          rw [h1']
          calc (P.seq x true 0)⁻¹ * (freq (-P.delta) (-(t : ℂ)) * freq (-P.delta) ((k : ℝ) : ℂ)) *
                (P.seq x true 0 * -(P.seq x true 0 * freq (-P.delta) (t : ℂ)))
              = -(((P.seq x true 0)⁻¹ * P.seq x true 0) *
                (freq (-P.delta) (-(t : ℂ)) * freq (-P.delta) (t : ℂ)) *
                (P.seq x true 0 * freq (-P.delta) ((k : ℝ) : ℂ))) := by ring
            _ = -(P.seq x true 0 * freq (-P.delta) ((k : ℝ) : ℂ)) := by
                rw [inv_mul_cancel₀ hnzt, hft_inv, one_mul, one_mul]
        have hrhs : (P.seq x false 0)⁻¹ * (P.seq x true 0 * P.seq x false 0) = P.seq x true 0 := by
          rw [mul_comm (P.seq x true 0), ← mul_assoc, inv_mul_cancel₀ hnzf, one_mul]
        simp only [Complex.ofReal_neg] at hmul
        rw [hlhs, hrhs] at hmul
        have hsum0 : P.seq x true 0 * (freq (-P.delta) ((k : ℝ) : ℂ) + 1) = 0 := by
          linear_combination -hmul
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum0).resolve_left hnzt)
      rcases hk with rfl | hk1
      · simp only [Int.cast_zero, Complex.ofReal_zero, freq, mul_zero, Complex.exp_zero] at hfk
        norm_num at hfk
      · exact hne_half (delta_eq_half_of_neg_one (mul_pos hq hp) (P.delta_lt hu0) hk1 hfk)
    -- Try `k = 0, 1, -1` on `y - x`; if all fail, then `|s + t| < rp` and `y + x` kills it!
    by_cases hm0 : |s + (-t + (0 : ℤ))| < rm
    · exact kill_m 0 (Or.inl rfl) hm0
    by_cases hm1 : |s + (-t + (1 : ℤ))| < rm
    · exact kill_m 1 (Or.inr (Or.inl rfl)) hm1
    by_cases hmm1 : |s + (-t + (-1 : ℤ))| < rm
    · exact kill_m (-1) (Or.inr (Or.inr rfl)) hmm1
    push Not at hm0 hm1 hmm1
    have hsp : |s + t| < rp := by
      simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, add_zero] at hm0 hm1 hmm1
      obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
      rcases le_or_gt 0 t with ht0 | ht0
      · have h2t_lo : r2 ≤ 2 * t := by rw [abs_of_nonneg (by linarith)] at ht_lo; linarith
        have h2t_hi : 2 * t ≤ 1 - r2 := by rw [abs_of_nonneg (by linarith)] at ht_hi; linarith
        have hst_hi : s + -t ≤ -rm := by
          rcases le_abs.mp hm0 with h | h
          · linarith only [h, hs_hi, hry_hi, hrm_lo, h2t_lo, hr2_lo]
          · linarith
        have hst_lo : rm - 1 ≤ s + -t := by
          rcases le_abs.mp hm1 with h | h
          · linarith
          · linarith only [h, hs_lo, hry_hi, hrm_lo, h2t_hi, hr2_lo]
        rw [abs_lt]; constructor <;> linarith only [hst_lo, hst_hi, h2t_lo, h2t_hi, hsum_r]
      · have h2t_lo : r2 ≤ -2 * t := by rw [abs_of_neg (by linarith)] at ht_lo; linarith
        have h2t_hi : -2 * t ≤ 1 - r2 := by rw [abs_of_neg (by linarith)] at ht_hi; linarith
        have hst_lo : rm ≤ s + -t := by
          rcases le_abs.mp hm0 with h | h
          · linarith
          · linarith only [h, hs_lo, hry_hi, hrm_lo, h2t_lo, hr2_lo]
        have hst_hi : s + -t ≤ 1 - rm := by
          rcases le_abs.mp hmm1 with h | h
          · linarith only [h, hs_hi, hry_hi, hrm_lo, h2t_hi, hr2_lo]
          · linarith
        rw [abs_lt]; constructor <;> linarith only [hst_lo, hst_hi, h2t_lo, h2t_hi, hsum_r]
    -- Apply `double_translate` + `wave_separate` to `y` and `y + x`!
    have hg_y' : DoubleGap ry P.delta (fun n => (1 : ℂ) * freq 0 (n : ℂ) * P.seq y false n)
        (fun n => (1 : ℂ) * freq 0 (n : ℂ) * P.seq y true n) := by simpa [freq] using hg_y
    have hg_p' : DoubleGap rp P.delta
        (fun n => P.seq x false 0 * freq t (n : ℂ) * P.seq y false n)
        (fun n => P.seq x true 0 * freq t (n : ℂ) * P.seq y true n) := by
      have hf0 : (fun n : ℤ => P.seq x false 0 * freq t (n : ℂ) * P.seq y false n) = P.seq (y + x) false :=
        funext fun n => (hseq_add false n).symm
      have hf1 : (fun n : ℤ => P.seq x true 0 * freq t (n : ℂ) * P.seq y true n) = P.seq (y + x) true :=
        funext fun n => (hseq_add true n).symm
      rw [hf0, hf1]; exact hg_p
    obtain ⟨ε, hε, h1⟩ := double_translate (t := s) hg_y' (by simpa using hs)
    obtain ⟨η, hη, h2⟩ := double_translate (t := s) hg_p' hsp
    have hdet := wave_separate hε hη hj h1 h2
    simp only [one_mul] at hdet
    have hf0 : freq (-P.delta) ((0 : ℝ) : ℂ) = 1 := by simp [freq]
    rw [hf0, mul_one] at hdet
    have hsum2 : 2 * P.seq x false 0 = 0 := by linear_combination hsign1 - hdet
    exact mul_ne_zero two_ne_zero (phase4_nz _ _) hsum2
  -- Extract pure modes on the arc `[ry, 1 - ry]` around `1/2` of radius `1/2 - ry < 1/4`!
  have harc_a : ArcAt (1 / 2) (1 / 2 - ry) (P.seq y false) := by
    refine ⟨fun n => (P.seq_unit y false n).le, ?_⟩
    rintro s ⟨hlo, hhi⟩ hw
    have hw' := wave_mod (r := (-1 : ℝ)) hw
    have heq : (fun n : ℤ => freq (-1 : ℝ) (n : ℂ) * P.seq y false n) = P.seq y false := by
      funext n; have := freq_int_one (-1) n; push_cast at this; rw [this, one_mul]
    rw [heq] at hw'
    exact hno_joint (s + -1) (abs_lt.mpr ⟨by linarith, by linarith⟩) (.inl hw')
  have harc_b : ArcAt (1 / 2) (1 / 2 - ry) (P.seq y true) := by
    refine ⟨fun n => (P.seq_unit y true n).le, ?_⟩
    rintro s ⟨hlo, hhi⟩ hw
    have hw' := wave_mod (r := (-1 : ℝ)) hw
    have heq : (fun n : ℤ => freq (-1 : ℝ) (n : ℂ) * P.seq y true n) = P.seq y true := by
      funext n; have := freq_int_one (-1) n; push_cast at this; rw [this, one_mul]
    rw [heq] at hw'
    exact hno_joint (s + -1) (abs_lt.mpr ⟨by linarith, by linarith⟩) (.inr hw')
  have hd_lt : 1 / 2 - ry < 1 / 4 := by linarith only [hry_lo]
  obtain ⟨sa, hsa, hmode_a⟩ := ArcAt.character_in_arc _ _ _ harc_a hd_lt (P.seq_unit y false)
  obtain ⟨sb, hsb, hmode_b⟩ := ArcAt.character_in_arc _ _ _ harc_b hd_lt (P.seq_unit y true)
  -- Identify `sa = sb` via `y - x`: nearest integer lift of `sa - t` has modulus `< rm`!
  have hshift_ex : ∃ k : ℤ, |sa - t + (k : ℝ)| < rm := by
    obtain ⟨hsa_lo, hsa_hi⟩ := abs_le.mp hsa
    rcases le_or_gt 0 t with ht0 | ht0
    · refine ⟨0, ?_⟩
      have h2t_lo : r2 ≤ 2 * t := by rw [abs_of_nonneg (by linarith)] at ht_lo; linarith
      have h2t_hi : 2 * t ≤ 1 - r2 := by rw [abs_of_nonneg (by linarith)] at ht_hi; linarith
      rw [Int.cast_zero, add_zero, abs_lt]
      constructor <;> linarith only [hsa_lo, hsa_hi, h2t_lo, h2t_hi, hry_lo, hrm_lo, hr2_lo]
    · refine ⟨-1, ?_⟩
      have h2t_lo : r2 ≤ -2 * t := by rw [abs_of_neg (by linarith)] at ht_lo; linarith
      have h2t_hi : -2 * t ≤ 1 - r2 := by rw [abs_of_neg (by linarith)] at ht_hi; linarith
      rw [Int.cast_neg, Int.cast_one, abs_lt]
      constructor <;> linarith only [hsa_lo, hsa_hi, h2t_lo, h2t_hi, hry_lo, hrm_lo, hr2_lo]
  obtain ⟨k, hk⟩ := hshift_ex
  have hma_sub : ∀ n, P.seq (y - x) false n = P.seq (y - x) false 0 * freq (sa - t + (k : ℝ)) (n : ℂ) := by
    intro n
    rw [hseq_sub false n, hseq_sub false 0, hmode_a n]
    simp only [freq, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [show sa - t + (k : ℝ) = sa + (-t) + (k : ℝ) by ring]
    have hfk := freq_int_one k n
    simp only [freq] at hfk ⊢
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ↑(sa + -t + (k : ℝ)) * ↑n =
        2 * (Real.pi : ℂ) * Complex.I * ↑sa * ↑n +
        2 * (Real.pi : ℂ) * Complex.I * ↑(-t) * ↑n +
        2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) * ↑n by push_cast; ring,
      Complex.exp_add, Complex.exp_add, hfk, mul_one]
    ring
  have hmb_sub : ∀ n, P.seq (y - x) true n = P.seq (y - x) true 0 * freq (sb - t) (n : ℂ) := by
    intro n
    rw [hseq_sub true n, hseq_sub true 0, hmode_b n]
    simp only [freq, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ↑(sb - t) * ↑n =
        2 * (Real.pi : ℂ) * Complex.I * ↑sb * ↑n +
        2 * (Real.pi : ℂ) * Complex.I * ↑(-t) * ↑n by push_cast; ring,
      Complex.exp_add]
    ring
  obtain ⟨m, hm_eq⟩ := double_freq_eq hg_m (phase4_nz _ _) hma_sub hmb_sub hk
  have hsb_mode : ∀ n, P.seq y true n = P.seq y true 0 * freq sa (n : ℂ) := by
    intro n
    rw [hmode_b n]
    have hdiff : sb = sa + ((k - m : ℤ) : ℝ) := by push_cast; linarith only [hm_eq]
    rw [hdiff, freq_add, freq_int_one, mul_one]
  exact ⟨hy, sa, hmode_a, hsb_mode⟩

/-- Rescale a half-stagger `DoubleGap H (1/2)` to a single-sequence spectral gap of radius `H/2`. -/
private lemma half_stagger_gap {a b : SeqC} {H : ℝ}
    (hg : DoubleGap H (1 / 2) a b)
    (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1) :
    let c : SeqC := fun k => if k % 2 = 0 then a (k / 2) else b (k / 2)
    ∀ s : ℝ, |s| < H / 2 → ¬ Wave c s := by
  intro c s hs hw
  have hε : 0 < H / 2 - |s| := sub_pos.mpr hs
  obtain ⟨ψ, hψc, hψs, hnot⟩ := hw (H / 2 - |s|) hε
  apply hnot
  have hψ_sub : tsupport ψ ⊆ Set.Ioo (-(H / 2)) (H / 2) :=
    hψs.trans (Set.Ioo_subset_Ioo (by linarith only [neg_le_abs s]) (by linarith only [le_abs_self s]))
  -- Define `φ(t) = (1/2) * ψ(t/2)`, supported in `(-H, H)`, with `(𝓕 φ)(ξ) = (𝓕 ψ)(2ξ)`!
  let f : ℝ → ℂ := fun t => (1 / 2 : ℂ) * ψ (t / 2)
  have hf_sub : tsupport f ⊆ Set.Ioo (-H) H := by
    have hpre : tsupport f ⊆ (fun t : ℝ => t / 2) ⁻¹' tsupport ψ := by
      refine closure_minimal (fun t ht => ?_)
        ((isClosed_tsupport ψ).preimage (continuous_id.div_const 2))
      change (1 / 2 : ℂ) * ψ (t / 2) ≠ 0 at ht
      exact subset_tsupport ψ (right_ne_zero_of_mul ht)
    intro t ht
    have hmem := hψ_sub (hpre ht)
    exact ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩
  have hf_comp : HasCompactSupport f := by
    have hsub_cl : tsupport f ⊆ Set.Icc (-H) H := hf_sub.trans Set.Ioo_subset_Icc_self
    exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport f) hsub_cl
  have hf_smooth : ContDiff ℝ ∞ f :=
    contDiff_const.mul ((ψ.smooth ⊤).comp (contDiff_id.div_const 2))
  let φ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hf_comp hf_smooth
  have hφ_apply (t : ℝ) : φ t = (1 / 2 : ℂ) * ψ (t / 2) := rfl
  have hφ_F (ξ : ℝ) : (𝓕 φ) ξ = (𝓕 ψ) (2 * ξ) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    have hchange := Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ u (2 * ξ)) * Complex.I) • ψ u) (1 / 2 : ℝ)
    simp only [one_div, inv_inv] at hchange
    have hfn : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) • φ x) =
        fun x : ℝ => (1 / 2 : ℂ) * (Complex.exp (↑(-2 * Real.pi * inner ℝ ((2 : ℝ)⁻¹ * x) (2 * ξ)) * Complex.I) • ψ ((2 : ℝ)⁻¹ * x)) := by
      funext x
      simp only [hφ_apply, smul_eq_mul, Real.inner_apply]
      rw [show x / 2 = (2 : ℝ)⁻¹ * x by ring, show (2 : ℝ)⁻¹ * x * (2 * ξ) = x * ξ by ring]
      ring
    rw [hfn, MeasureTheory.integral_const_mul, hchange, Complex.real_smul]
    push_cast
    rw [← mul_assoc]
    norm_num
  have hgap := hg φ hf_comp hf_sub
  have hc_unit : ∀ k : ℤ, ‖c k‖ = 1 := fun k => by
    simp only [c]; split_ifs; exacts [ha _, hb _]
  have hsumm : Summable (fun k : ℤ => c k * (𝓕 ψ) (k : ℝ)) := by
    have hbd : ∀ k : ℤ, ‖c k * (𝓕 ψ) (k : ℝ)‖ ≤ ‖(𝓕 ψ) (k : ℝ)‖ := fun k => by
      rw [norm_mul, hc_unit k, one_mul]
    exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
      (schwartz_int_summable (𝓕 ψ))).of_norm
  have htsum_eq : (∑' k : ℤ, c k * (𝓕 ψ) (k : ℝ)) =
      ∑' n : ℤ, (a n * (𝓕 φ) (n : ℝ) + b n * (𝓕 φ) ((n : ℝ) + 1 / 2)) := by
    let e2 : ℤ × Bool ≃ ℤ :=
      ⟨fun ni => 2 * ni.1 + if ni.2 then 1 else 0,
       fun k => (k / 2, k % 2 ≠ 0),
       fun ⟨n, i⟩ => by (cases i <;> simp); omega,
       fun k => by simp; split_ifs <;> omega⟩
    rw [← e2.tsum_eq]
    have hsum_prod : Summable (fun ni : ℤ × Bool => c (e2 ni) * (𝓕 ψ) ((e2 ni : ℤ) : ℝ)) :=
      (Equiv.summable_iff e2).mpr hsumm
    rw [hsum_prod.tsum_prod' (fun _ => Summable.of_finite)]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [e2, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, add_zero, hφ_F]
    have hfev : c (2 * n) = a n := by simp [c]
    have hfod : c (2 * n + 1) = b n := by
      simp only [c, show (2 * n + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      congr 1; omega
    rw [hfev, hfod]
    push_cast
    rw [show 2 * ((n : ℝ) + 1 / 2) = 2 * (n : ℝ) + 1 by ring, add_comm]
  have hz : (∑' k : ℤ, c k * (𝓕 ψ) (k : ℝ)) = 0 := htsum_eq.trans hgap.tsum_eq
  rw [← hz]
  exact hsumm.hasSum

/-- Subcase B-ii: half stagger (`0 < P.τ`, `P.delta = 1/2`). -/
private lemma second_distinct_half {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b) (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : 0 < P.τ) (h_half : P.delta = 1 / 2)
    {x y : E4} (hx : x ∈ spectrum3 D.v b) (hy : y ∈ spectrum3 D.v b)
    (hx0 : x ≠ 0) (hy_ne_x : y - x ≠ 0) (hy0 : y ≠ 0)
    (hb41 : ‖x‖ < 41 / 100)
    (hy1 : ‖y‖ < 1) (hym1 : ‖y - x‖ < 1) (h2x1 : ‖x + x‖ < 1)
    (h_hy : 60 / 100 < Real.sqrt (1 - ‖y‖ ^ 2))
    (h_hm : 48 / 100 < Real.sqrt (1 - ‖y - x‖ ^ 2))
    (h_h2 : 572 / 1000 < Real.sqrt (1 - ‖x + x‖ ^ 2)) :
    P.coherent y := by
  have hu : 2 ≤ u := by nlinarith only [hu6, hu0]
  have hq : 0 < u / 2 := half_pos hu0
  have hq_hi : u / 2 < 1323 / 1000 := by nlinarith only [hu7, hu0]
  have hs1 : ‖x‖ ^ 2 < 1 - u ^ 2 / 16 := by nlinarith only [hb41, norm_nonneg x, hu7]
  obtain ⟨hr1, hrad1, hr1'⟩ := DoubleStack.cutoff hu hs1
  have hg_x := P.gap hu0 ht hg hx hx0 hr1
  have hrx_lo : 91 / 100 < Real.sqrt (1 - ‖x‖ ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith only [hb41, norm_nonneg x])
  have h1rx : 1 - DoubleStack.radius u x < 313 / 1000 := by
    have : 687 / 1000 < DoubleStack.radius u x := by
      rw [DoubleStack.radius, lt_div_iff₀ hq]; nlinarith only [hrx_lo, hq_hi]
    linarith
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_between (show 1 - DoubleStack.radius u x < 313 / 1000 from h1rx)
  obtain ⟨t, ht_abs, ha, hb'⟩ := double_phase (mul_pos hq hp) (P.delta_lt hu0)
    (P.seq_unit x false) (P.seq_unit x true) hg_x hr1' hr_lo (hr_hi.trans (by norm_num))
  have ht_ub : |t| < 313 / 1000 := ht_abs.trans_lt hr_hi
  have hsign1 : P.seq x false 0 + P.seq x true 0 * freq (-P.delta) (t : ℂ) = 0 :=
    double_sign hg_x ha hb' ((ht_ub.trans (by norm_num)).trans hrad1)
  set ry := DoubleStack.radius u y
  set rm := DoubleStack.radius u (y - x)
  set r2 := DoubleStack.radius u (x + x)
  have hry_lo : 453 / 1000 < ry := by
    rw [show ry = Real.sqrt (1 - ‖y‖ ^ 2) / (u / 2) from rfl, lt_div_iff₀ hq]; nlinarith only [h_hy, hq_hi]
  have hrm_lo : 362 / 1000 < rm := by
    rw [show rm = Real.sqrt (1 - ‖y - x‖ ^ 2) / (u / 2) from rfl, lt_div_iff₀ hq]; nlinarith only [h_hm, hq_hi]
  have hr2_lo : 432 / 1000 < r2 := by
    rw [show r2 = Real.sqrt (1 - ‖x + x‖ ^ 2) / (u / 2) from rfl, lt_div_iff₀ hq]; nlinarith only [h_h2, hq_hi]
  -- Lower bound `r2 ≤ 2 * |t|` from unshifted `2x`:
  have h2x_ne : x + x ≠ 0 := by
    intro he; apply hx0; exact smul_right_injective E4 (by norm_num : (2 : ℝ) ≠ 0) (by simpa [two_smul] using he)
  have hg_2x := P.gap hu0 ht hg (spectrum3_add hx hx) h2x_ne h2x1
  have ht_lo : r2 ≤ |t + t| := by
    by_contra! hlt
    have hf2 : ∀ i : Bool, (∀ n, P.seq x i n = P.seq x i 0 * freq t (n : ℂ)) →
        ∀ n, P.seq (x + x) i n = P.seq (x + x) i 0 * freq (t + t) (n : ℂ) := fun i he n => by
      rw [P.seq_add, he n, P.seq_add, freq_add]; ring
    have hsign2 := double_sign hg_2x (hf2 false ha) (hf2 true hb') hlt
    rw [P.seq_add, P.seq_add, freq_add_right'] at hsign2
    have h1' := eq_neg_of_add_eq_zero_left hsign1
    rw [h1'] at hsign2
    have hfact : 2 * (P.seq x true 0 * freq (-P.delta) (t : ℂ)) ^ 2 = 0 := by linear_combination hsign2
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (mul_ne_zero (phase4_nz _ _) (Complex.exp_ne_zero _))) hfact
  -- Define single unified sequences `seq2 w k := if k % 2 = 0 then P.seq w false (k/2) else P.seq w true (k/2)`.
  let seq2 (w : E4) : SeqC := fun k => if k % 2 = 0 then P.seq w false (k / 2) else P.seq w true (k / 2)
  have hseq2_unit : ∀ w k, ‖seq2 w k‖ = 1 := fun w k => by
    simp only [seq2]; split_ifs; exacts [P.seq_unit w false _, P.seq_unit w true _]
  -- Pure mode formula for `seq2 x`: `seq2 x k = P.seq x false 0 * freq ((t + 1) / 2) k`!
  have hseq2_x : ∀ k : ℤ, seq2 x k = P.seq x false 0 * freq ((t + 1) / 2) (k : ℂ) := by
    intro k
    have htrue : P.seq x true 0 = -(P.seq x false 0 * freq (1 / 2) (t : ℂ)) := by
      have h1 := eq_neg_of_add_eq_zero_right hsign1
      rw [h_half] at h1
      have hmul : freq (-(1 / 2 : ℝ)) (t : ℂ) * freq (1 / 2) (t : ℂ) = 1 := by
        rw [← freq_add, neg_add_cancel, freq]; simp
      have := congrArg (fun z => z * freq (1 / 2) (t : ℂ)) h1
      simp only [mul_assoc, hmul, mul_one, neg_mul] at this
      exact this
    simp only [seq2]
    set m : ℤ := k / 2
    split_ifs with hev
    · rw [ha m]
      have hk : k = 2 * m := by omega
      congr 1; rw [freq, freq]
      have hdiff : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (m : ℂ) -
          2 * (Real.pi : ℂ) * Complex.I * (((t + 1) / 2 : ℝ) : ℂ) * (k : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hk]; push_cast; ring
      have := congrArg Complex.exp hdiff
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I] at this
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp this
    · rw [hb' m, htrue]
      have hk : k = 2 * m + 1 := by omega
      have h1 : -(P.seq x false 0 * freq (1 / 2) (t : ℂ)) * freq t (m : ℂ) =
          P.seq x false 0 * (-(freq (1 / 2) (t : ℂ) * freq t (m : ℂ))) := by ring
      rw [h1]; congr 1
      rw [freq, freq, freq, ← Complex.exp_add]
      have hpi_i : Complex.exp (Real.pi * Complex.I) = -1 := Complex.exp_pi_mul_I
      rw [← neg_one_mul, ← hpi_i, ← Complex.exp_add]
      have hdiff : (Real.pi * Complex.I + (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * (t : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (m : ℂ))) -
          2 * (Real.pi : ℂ) * Complex.I * (((t + 1) / 2 : ℝ) : ℂ) * (k : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hk]; push_cast; ring
      have := congrArg Complex.exp hdiff
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I] at this
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp this
  -- Gaps of `seq2 y` and `seq2 (y - x)`:
  have hg_y := P.gap hu0 ht hg hy hy0 hy1
  rw [h_half] at hg_y
  have hsub_mem : y - x ∈ spectrum3 D.v b := by rw [sub_eq_add_neg]; exact spectrum3_add hy (spectrum3_neg hx)
  have hg_m := P.gap hu0 ht hg hsub_mem hy_ne_x hym1
  rw [h_half] at hg_m
  have hgap_y : ∀ s : ℝ, |s| < ry / 2 → ¬ Wave (seq2 y) s :=
    half_stagger_gap hg_y (P.seq_unit y false) (P.seq_unit y true)
  have hgap_m : ∀ s : ℝ, |s| < rm / 2 → ¬ Wave (seq2 (y - x)) s :=
    half_stagger_gap hg_m (P.seq_unit (y - x) false) (P.seq_unit (y - x) true)
  have hgap_y_shift : ∀ s : ℝ, |s - (t + 1) / 2| < rm / 2 → ¬ Wave (seq2 y) s := by
    intro s hs hw
    have h1 := wave_scale (c := (P.seq x false 0)⁻¹) (inv_ne_zero (phase4_nz _ _))
      (wave_mod (r := -((t + 1) / 2)) hw)
    have heq : (fun k : ℤ => (P.seq x false 0)⁻¹ * (freq (-((t + 1) / 2)) (k : ℂ) * seq2 y k)) = seq2 (y - x) := by
      funext k
      have hmul : seq2 y k = seq2 (y - x) k * seq2 x k := by
        simp only [seq2]; split_ifs <;> rw [← P.seq_add, sub_add_cancel]
      rw [hmul, hseq2_x k]
      have hinv : freq (-((t + 1) / 2)) (k : ℂ) * freq ((t + 1) / 2) (k : ℂ) = 1 := by
        rw [← freq_add, neg_add_cancel]; simp [freq]
      have hnz : P.seq x false 0 ≠ 0 := phase4_nz _ _
      calc (P.seq x false 0)⁻¹ * (freq (-((t + 1) / 2)) (k : ℂ) * (seq2 (y - x) k * (P.seq x false 0 * freq ((t + 1) / 2) (k : ℂ))))
          = ((P.seq x false 0)⁻¹ * P.seq x false 0) * (freq (-((t + 1) / 2)) (k : ℂ) * freq ((t + 1) / 2) (k : ℂ)) * seq2 (y - x) k := by ring
        _ = seq2 (y - x) k := by rw [inv_mul_cancel₀ hnz, hinv, one_mul, one_mul]
    rw [heq] at h1
    exact hgap_m (s + -((t + 1) / 2)) (by simpa [sub_eq_add_neg] using hs) h1
  -- Show `seq2 y` is pure by confining its spectrum to an arc of radius `d < 1/4`!
  have hpure2 : pure (seq2 y) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have ht_lo' : r2 / 2 ≤ t := by rw [abs_of_nonneg (by linarith)] at ht_lo; linarith
      have ht_hi' : t < 313 / 1000 := by rw [abs_of_nonneg ht0] at ht_ub; exact ht_ub
      -- Surviving arc is `[ry/2, (t+1)/2 - rm/2]`!
      set aL := ry / 2
      set aR := (t + 1) / 2 - rm / 2
      set c0 := (aL + aR) / 2
      set d0 := (aR - aL) / 2
      have hd0_lt : d0 < 1 / 4 := by
        simp only [d0, aL, aR]; linarith only [ht_hi', hry_lo, hrm_lo]
      have harc : ArcAt c0 d0 (seq2 y) := by
        refine ⟨fun k => (hseq2_unit y k).le, ?_⟩
        rintro s ⟨hlo, hhi⟩ hw
        have hlo' : (t + 1) / 2 - rm / 2 < s := by
          have : c0 + d0 = (t + 1) / 2 - rm / 2 := by simp only [c0, d0, aL, aR]; ring
          linarith only [hlo, this]
        have hhi' : s < ry / 2 + 1 := by
          have : c0 + 1 - d0 = ry / 2 + 1 := by simp only [c0, d0, aL, aR]; ring
          linarith only [hhi, this]
        by_cases hlt : s < (t + 1) / 2 + rm / 2
        · exact hgap_y_shift s (abs_lt.mpr ⟨by linarith only [hlo'], by linarith only [hlt]⟩) hw
        · push Not at hlt
          have hw1 := wave_mod (r := (-1 : ℝ)) hw
          have heq1 : (fun k : ℤ => freq (-1 : ℝ) (k : ℂ) * seq2 y k) = seq2 y := by
            funext k; have := freq_int_one (-1) k; push_cast at this; rw [this, one_mul]
          rw [heq1] at hw1
          exact hgap_y (s + -1) (abs_lt.mpr (by
            change -(ry / 2) < s + -1 ∧ s + -1 < ry / 2
            exact ⟨by linarith only [hlt, ht_lo', hr2_lo, hry_lo, hrm_lo],
              by linarith only [hhi']⟩)) hw1
      exact ArcAt.character c0 d0 (seq2 y) harc hd0_lt (hseq2_unit y)
    · have ht_lo' : r2 / 2 ≤ -t := by rw [abs_of_neg (by linarith)] at ht_lo; linarith
      have ht_hi' : -t < 313 / 1000 := by rw [abs_of_neg ht0] at ht_ub; exact ht_ub
      set aL := (t + 1) / 2 + rm / 2
      set aR := 1 - ry / 2
      set c0 := (aL + aR) / 2
      set d0 := (aR - aL) / 2
      have hd0_lt : d0 < 1 / 4 := by
        simp only [d0, aL, aR]; linarith only [ht_hi', hry_lo, hrm_lo]
      have harc : ArcAt c0 d0 (seq2 y) := by
        refine ⟨fun k => (hseq2_unit y k).le, ?_⟩
        rintro s ⟨hlo, hhi⟩ hw
        have hlo' : 1 - ry / 2 < s := by
          have : c0 + d0 = 1 - ry / 2 := by simp only [c0, d0, aL, aR]; ring
          linarith only [hlo, this]
        have hhi' : s < (t + 1) / 2 + rm / 2 + 1 := by
          have : c0 + 1 - d0 = (t + 1) / 2 + rm / 2 + 1 := by simp only [c0, d0, aL, aR]; ring
          linarith only [hhi, this]
        have hw1 := wave_mod (r := (-1 : ℝ)) hw
        have heq1 : (fun k : ℤ => freq (-1 : ℝ) (k : ℂ) * seq2 y k) = seq2 y := by
          funext k; have := freq_int_one (-1) k; push_cast at this; rw [this, one_mul]
        rw [heq1] at hw1
        by_cases hlt : s - 1 < ry / 2
        · exact hgap_y (s + -1) (abs_lt.mpr ⟨by linarith only [hlo'], by linarith only [hlt]⟩) hw1
        · push Not at hlt
          exact hgap_y_shift (s + -1) (abs_lt.mpr ⟨by linarith only [hlt, ht_lo', hr2_lo, hry_lo, hrm_lo],
            by linarith only [hhi']⟩) hw1
      exact ArcAt.character c0 d0 (seq2 y) harc hd0_lt (hseq2_unit y)
  obtain ⟨s, hs⟩ := hpure2
  refine ⟨hy, 2 * s, ?_, ?_⟩
  · intro n
    have h1 := hs (2 * n)
    have hev : seq2 y (2 * n) = P.seq y false n := by simp [seq2]
    have h0 : seq2 y 0 = P.seq y false 0 := by simp [seq2]
    rw [hev, h0] at h1
    rw [h1]; congr 1; simp only [freq]; congr 1; push_cast; ring
  · intro n
    have h1 := hs (2 * n + 1)
    have h0 := hs 1
    have hod : seq2 y (2 * n + 1) = P.seq y true n := by
      simp only [seq2, show (2 * n + 1) % 2 ≠ 0 by omega, ↓reduceIte]; congr 1; omega
    have hod0 : seq2 y 1 = P.seq y true 0 := by simp [seq2]
    rw [hod] at h1; rw [hod0] at h0
    rw [h1, h0, mul_assoc]; congr 1
    simp only [freq, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Subcase B-iii: repeated heights (`P.τ = 0`). Proves ratio `+1` at `y`. -/
private lemma second_repeated {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b) (_hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : P.τ = 0)
    {x y : E4} (hx : x ∈ spectrum3 D.v b) (hy : y ∈ spectrum3 D.v b)
    (hx0 : x ≠ 0) (hy_ne_x : y - x ≠ 0) (hy_add_x : y + x ≠ 0)
    (hx_sign : ∀ n, P.seq x true n = -P.seq x false n)
    (hym1 : ‖y - x‖ < 1) (hyp1 : ‖y + x‖ < 1) (h2x1 : ‖x + x‖ < 1)
    (h_h2 : 572 / 1000 < Real.sqrt (1 - ‖x + x‖ ^ 2))
    (h_sum : u / 2 - Real.sqrt (1 - ‖x + x‖ ^ 2) <
      Real.sqrt (1 - ‖y - x‖ ^ 2) + Real.sqrt (1 - ‖y + x‖ ^ 2)) :
    ∀ n, P.seq y true n = P.seq y false n := by
  have hq : 0 < u / 2 := half_pos hu0
  have hq_hi : u / 2 < 1323 / 1000 := by nlinarith only [hu7, hu0]
  have hdelta0 : P.delta = 0 := by simp [DoubleStack.delta, hp]
  set rm := DoubleStack.radius u (y - x)
  set rp := DoubleStack.radius u (y + x)
  set r2 := DoubleStack.radius u (x + x)
  have hr2_lo : 432 / 1000 < r2 := by
    rw [show r2 = Real.sqrt (1 - ‖x + x‖ ^ 2) / (u / 2) from rfl, lt_div_iff₀ hq]; nlinarith only [h_h2, hq_hi]
  have hsum_r : 1 - r2 < rm + rp := by
    have : 1 - r2 = (u / 2 - Real.sqrt (1 - ‖x + x‖ ^ 2)) / (u / 2) := by
      simp only [r2, DoubleStack.radius]; field_simp
    have h2 : rm + rp = (Real.sqrt (1 - ‖y - x‖ ^ 2) + Real.sqrt (1 - ‖y + x‖ ^ 2)) / (u / 2) := by
      simp only [rm, rp, DoubleStack.radius, add_div]
    rw [this, h2]; exact div_lt_div_of_pos_right h_sum hq
  -- `2x` has equal sequences, so `P.seq (x + x) false` is a pure mode near `1/2`!
  have h2x_ne : x + x ≠ 0 := by
    intro he; apply hx0; exact smul_right_injective E4 (by norm_num : (2 : ℝ) ≠ 0) (by simpa [two_smul] using he)
  have h2x_eq : ∀ n, P.seq (x + x) true n = P.seq (x + x) false n := fun n => by
    rw [P.seq_add, P.seq_add, hx_sign n, neg_mul_neg]
  have hg_2x : DoubleGap r2 0 (P.seq (x + x) false) (P.seq (x + x) false) := by
    have h1 := P.gap hu0 ht hg (spectrum3_add hx hx) h2x_ne h2x1
    rw [hdelta0] at h1
    have hfn : P.seq (x + x) true = P.seq (x + x) false := funext h2x_eq
    rwa [hfn] at h1
  have harc2 : ArcAt (1 / 2) (1 / 2 - r2) (P.seq (x + x) false) := by
    refine ⟨fun n => (P.seq_unit (x + x) false n).le, ?_⟩
    rintro s ⟨hlo, hhi⟩ hw
    have hw1 := wave_mod (r := (-1 : ℝ)) hw
    have heq1 : (fun n : ℤ => freq (-1 : ℝ) (n : ℂ) * P.seq (x + x) false n) = P.seq (x + x) false := by
      funext n; have := freq_int_one (-1) n; push_cast at this; rw [this, one_mul]
    rw [heq1] at hw1
    have h2w := wave_scale (c := (2 : ℂ)) two_ne_zero hw1
    have h2eq : (fun n : ℤ => (2 : ℂ) * P.seq (x + x) false n) =
        fun n => P.seq (x + x) false n + P.seq (x + x) false n := by funext n; ring
    rw [h2eq] at h2w
    have hexcl := wave_exclude hg_2x h2w
    have hlt : |s + -1| < r2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨t2, ht2, hmode2⟩ := ArcAt.character_in_arc _ _ _ harc2 (by linarith only [hr2_lo]) (P.seq_unit (x + x) false)
  -- Show `P.sumSeq (y - x) n = 0` for all `n`!
  have hsub_mem : y - x ∈ spectrum3 D.v b := by rw [sub_eq_add_neg]; exact spectrum3_add hy (spectrum3_neg hx)
  have hg_m := P.gap hu0 ht hg hsub_mem hy_ne_x hym1
  rw [hdelta0] at hg_m
  have hg_p := P.gap hu0 ht hg (spectrum3_add hy hx) hy_add_x hyp1
  rw [hdelta0] at hg_p
  have hsum_zero : ∀ n, P.sumSeq (y - x) n = 0 := by
    apply absent_zero
    intro s hw
    -- Shift `s` into `[0, 1)`!
    let k0 : ℤ := -⌊s⌋
    have hs'_0 : 0 ≤ s + (k0 : ℝ) := by simp only [k0, Int.cast_neg]; linarith [Int.floor_le s]
    have hs'_1 : s + (k0 : ℝ) < 1 := by simp only [k0, Int.cast_neg]; linarith [Int.lt_floor_add_one s]
    have hw' : Wave (P.sumSeq (y - x)) (s + (k0 : ℝ)) := by
      have h1 := wave_mod (r := (k0 : ℝ)) hw
      have heq : (fun n : ℤ => freq (k0 : ℝ) (n : ℂ) * P.sumSeq (y - x) n) = P.sumSeq (y - x) := by
        funext n; rw [freq_int_one, one_mul]
      rwa [heq] at h1
    set s' := s + (k0 : ℝ)
    have hlo_m : rm ≤ s' := by
      have := wave_exclude hg_m hw'; rw [abs_of_nonneg hs'_0] at this; exact this
    have hhi_m : s' ≤ 1 - rm := by
      have hw'' := wave_mod (r := (-1 : ℝ)) hw'
      have heq : (fun n : ℤ => freq (-1 : ℝ) (n : ℂ) * P.sumSeq (y - x) n) = P.sumSeq (y - x) := by
        funext n; have := freq_int_one (-1) n; push_cast at this; rw [this, one_mul]
      rw [heq] at hw''
      have := wave_exclude hg_m hw''
      rw [abs_of_nonpos (by linarith)] at this; linarith
    -- Multiply `P.sumSeq (y - x)` by `P.seq (x + x) false` to get `P.sumSeq (y + x)`!
    have hwp : Wave (P.sumSeq (y + x)) (s' + t2 + (-1 : ℝ)) := by
      have h1 := wave_mod (r := (-1 : ℝ)) (wave_scale (c := P.seq (x + x) false 0) (phase4_nz _ _)
        (wave_mod (r := t2) hw'))
      have heq : (fun n : ℤ => freq (-1 : ℝ) (n : ℂ) *
          (P.seq (x + x) false 0 * (freq t2 (n : ℂ) * P.sumSeq (y - x) n))) = P.sumSeq (y + x) := by
        funext n
        have hf1 := freq_int_one (-1) n; push_cast at hf1; rw [hf1, one_mul]
        rw [← mul_assoc, ← hmode2 n, DoubleStack.sumSeq, DoubleStack.sumSeq, mul_add]
        have h1' : P.seq (x + x) false n * P.seq (y - x) false n = P.seq (y + x) false n := by
          rw [← P.seq_add]; congr 1; abel
        have h2' : P.seq (x + x) false n * P.seq (y - x) true n = P.seq (y + x) true n := by
          rw [← h2x_eq n, ← P.seq_add]; congr 1; abel
        rw [h1', h2']
      rwa [heq] at h1
    have hexcl_p := wave_exclude hg_p hwp
    have hlt_p : |s' + t2 + -1| < rp := by
      obtain ⟨ht2_lo, ht2_hi⟩ := abs_le.mp ht2
      rw [abs_lt]; constructor <;> linarith only [hlo_m, hhi_m, ht2_lo, ht2_hi, hsum_r]
    linarith only [hexcl_p, hlt_p]
  -- Deduce `P.seq y true n = P.seq y false n`!
  intro n
  have h0 := hsum_zero n
  simp only [DoubleStack.sumSeq] at h0
  have hsub : P.seq (y - x) true n = -P.seq (y - x) false n := eq_neg_of_add_eq_zero_right h0
  have hy_eq : ∀ i, P.seq y i n = P.seq (y - x) i n * P.seq x i n := fun i => by
    rw [← P.seq_add, sub_add_cancel]
  rw [hy_eq true, hy_eq false, hsub, hx_sign n, neg_mul_neg]

/-- Section 4 main theorem: constructs a reduced primitive plane `SevenPlane P x y z`
for `√6 ≤ u ≤ √7` given `b ≥ R / 2` and the 3D Hermite upper bounds. -/
theorem second_gen_seven {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b) (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    {x : E4} (hx : x ∈ spectrum3 D.v b) (hm : MinLength (spectrum3 D.v b) ‖x‖)
    (hblo : (1 - u ^ 2 / 16) / 4 ≤ ‖x‖ ^ 2)
    (hbhi : ‖x‖ ^ 2 ≤ 7 / 16) (hbhi5 : 5 / 2 ≤ u → ‖x‖ ^ 2 ≤ 431 / 1000) :
    ∃ y z : E4, SevenPlane P x y z := by
  have hu : 2 ≤ u := by nlinarith only [hu6, hu0]
  have hx0 : x ≠ 0 := norm_pos_iff.mp hm.1
  have hx_short : ‖x‖ ^ 2 < 1 - u ^ 2 / 16 := by linarith only [hbhi, hu7]
  obtain ⟨hr_norm, hr_vol, hr_range, _⟩ := reciprocal_frame P.normal
  have hvol_rec : covol (reciprocal D.v b) = 1 / (2 * u) := by
    rw [hr_vol, P.volume, one_div]
  have hx_rec : x ∈ Set.range (shift (reciprocal D.v b)) := hr_range ▸ hx
  have hm_rec : MinLength (Set.range (shift (reciprocal D.v b))) ‖x‖ := hr_range ▸ hm
  obtain ⟨p', hp', hp'0, hpr, hpm', y0, hy0, hy00, hy0m⟩ := frame_minimum hr_norm.2.1 hx_rec hm_rec
  obtain ⟨q', hq', hq'0, _, hl, hr⟩ := frame_partner hr_norm.2.1 hx_rec hm_rec hp' hp'0 (by
    intro w hw hw0; linarith only [hpm' _ hw hw0, norm_pos_iff.mpr hw0])
  have hq'_mem : q' ∈ Set.range (shift (reciprocal D.v b)) := hq'.2 ▸ LayerFrame.mem ![x, p', q'] 2
  have hle_pq := hpm' q' hq'_mem hq'0
  have he_tri := reduced_triangle (normal_same hr_norm hq') hx0 (hq'.1.trans hvol_rec)
  have hcap_p' := cap_of_reduced hu0 hm.1 (norm_pos_iff.mpr hp'0) hle_pq he_tri
    (by rw [abs_of_nonneg (mul_nonneg (by norm_num) hl)]; exact hr)
  -- Helper: finish constructing `SevenPlane P x y z` given any primitive `y` with `‖shadow x y‖² ≤ cap u ‖x‖ + ‖x‖²/4`
  -- and the required phase/sign property on `y`!
  have build_plane : ∀ (y : E4), y ∈ Set.range (shift (reciprocal D.v b)) → shadow x y ≠ 0 →
      (∀ w ∈ Set.range (shift (reciprocal D.v b)), shadow x w ≠ 0 → ‖shadow x y‖ < 2 * ‖shadow x w‖) →
      ‖shadow x y‖ ^ 2 ≤ cap u ‖x‖ + ‖x‖ ^ 2 / 4 →
      (0 < P.τ → P.coherent y) →
      (P.τ = 0 → (∀ n, P.seq y true n = -P.seq y false n) ∨ (∀ n, P.seq y true n = P.seq y false n)) →
      ∃ y' z : E4, SevenPlane P x y' z := by
    intro y hy_mem hy_sh hy_prim hy_c hph_y hsg_y
    obtain ⟨z, hz_same, _, hz_red, hz_lo, hz_hi⟩ :=
      frame_partner hr_norm.2.1 hx_rec hm_rec hy_mem hy_sh hy_prim
    have hlen := length_bound_seven hu6 hu7 hu0 hm.1 hblo hbhi hbhi5 hy_c
    have hangle : |2 * ⟪shadow x y, shadow x z⟫_ℝ| ≤ ‖shadow x y‖ ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hz_lo)]; exact hz_hi
    -- If `P.τ = 0` and `y` has `+` sign, shear `y ↦ y + x` (which preserves `shadow x`, `covol`, `Same`, `angle`!)
    rcases P.lower.eq_or_lt with hτ0 | hτpos
    · have hx_neg : ∀ n, P.seq x true n = -P.seq x false n := fun n =>
        eq_neg_of_add_eq_zero_right (P.short_cancel hu ht hg hτ0.symm hx hx0 hx_short n)
      rcases hsg_y hτ0.symm with hy_neg | hy_pos
      · refine ⟨y, z, hz_same, normal_same hr_norm hz_same, hz_same.1.trans hvol_rec, hy_sh,
          hz_red, hangle, hlen.1, hlen.2, fun hp' => absurd hτ0.symm hp'.ne', fun _ => ⟨hx_neg, hy_neg⟩⟩
      · have hshear : LayerFrame.Same ![x, y, z] ![x, y + x, z] := by
          have hsh := LayerFrame.shear_same ![x, y, z] (by decide : (1 : Fin 3) ≠ 0) 1
          have heq : LayerFrame.shear ![x, y, z] 1 0 1 = ![x, y + x, z] := by
            funext i; fin_cases i <;> simp [LayerFrame.shear]
          rwa [heq] at hsh
        have hsame' := hz_same.trans hshear
        have hsh_eq : shadow x (y + x) = shadow x y := by
          rw [shadow_add, shadow_self, add_zero]
        have hy'_neg : ∀ n, P.seq (y + x) true n = -P.seq (y + x) false n := fun n => by
          rw [P.seq_add, P.seq_add, hy_pos n, hx_neg n]; ring
        refine ⟨y + x, z, hsame', normal_same hr_norm hsame', hsame'.1.trans hvol_rec,
          by rwa [hsh_eq], hz_red, by rwa [hsh_eq],
          fun h5 => by rw [hsh_eq]; exact hlen.1 h5,
          fun h5 => by rw [hsh_eq]; exact hlen.2 h5,
          fun hp' => absurd hτ0.symm hp'.ne', fun _ => ⟨hx_neg, hy'_neg⟩⟩
    · refine ⟨y, z, hz_same, normal_same hr_norm hz_same, hz_same.1.trans hvol_rec, hy_sh,
        hz_red, hangle, hlen.1, hlen.2,
        fun _ => ⟨P.short_coherent hu ht hg hτpos hx hx0 hx_short, hph_y hτpos⟩,
        fun h0 => absurd h0 hτpos.ne'⟩
  -- Case A vs Case B!
  by_cases hcaseA : ‖y0‖ ^ 2 < 1 - u ^ 2 / 16
  · -- Case A: `y0` is a shortest independent label and `‖y0‖² < p`!
    have hpy0 := hy0m p' hp' hp'0
    have hxy0 := hm_rec.2 _ hy0 (shadow_ne_label hy00)
    have hpr' := pow_le_pow_left₀ (norm_nonneg _) hpy0 2
    have hy0_sh_le := pow_le_pow_left₀ (norm_nonneg _) (shadow_le x y0) 2
    have hy0_c : ‖shadow x y0‖ ^ 2 ≤ cap u ‖x‖ + ‖x‖ ^ 2 / 4 := by
      linarith only [hpr', hy0_sh_le, hcap_p', hpr]
    have hp1 : ‖x‖ ^ 2 ≤ ‖p'‖ ^ 2 := pow_le_pow_left₀ hm.1.le (hxy0.trans hpy0) 2
    have hy0_prim : ∀ w ∈ Set.range (shift (reciprocal D.v b)), shadow x w ≠ 0 →
        ‖shadow x y0‖ < 2 * ‖shadow x w‖ := by
      intro w hw hw0
      have hw' := pow_le_pow_left₀ (norm_nonneg _) (hpm' _ hw hw0) 2
      apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      linarith only [hw', hp1, hpr, hpr', hy0_sh_le, pow_pos hm.1 2]
    exact build_plane y0 hy0 hy00 hy0_prim hy0_c
      (fun hτpos => P.short_coherent hu ht hg hτpos (hr_range ▸ hy0) (shadow_ne_label hy00) hcaseA)
      (fun hτ0 => Or.inl fun n =>
        eq_neg_of_add_eq_zero_right (P.short_cancel hu ht hg hτ0 (hr_range ▸ hy0) (shadow_ne_label hy00) hcaseA n))
  · -- Case B: NO independent label has squared length `< p`!
    push Not at hcaseA
    have hbound : ∀ (w : E4), w ∈ Set.range (shift (reciprocal D.v b)) → shadow x w ≠ 0 →
        ∀ m : ℤ, 1 - u ^ 2 / 16 ≤ ‖w + (m : ℝ) • x‖ ^ 2 := by
      intro w hw hw0 m
      have hw' : w + (m : ℝ) • x ∈ Set.range (shift (reciprocal D.v b)) := by
        obtain ⟨i, rfl⟩ := hw; obtain ⟨j, hj⟩ := hx_rec
        refine ⟨i + fun k => m * j k, ?_⟩
        rw [PeriodOrbits.shift_add, ← hj]; simp [shift, mul_smul, Finset.smul_sum]
      exact hcaseA.trans (pow_le_pow_left₀ (norm_nonneg _) (hy0m _ hw'
        (by rwa [shadow_add, shadow_smul, shadow_self, smul_zero, add_zero])) 2)
    have hdiff_mem : p' - q' ∈ Set.range (shift (reciprocal D.v b)) := by
      rw [← hq'.2]; exact ⟨![0, 1, -1], by simp [shift, Fin.sum_univ_three, sub_eq_add_neg]⟩
    have hdiff_sh : shadow x (p' - q') ≠ 0 := by
      rw [shadow_sub, sub_ne_zero]; intro hh
      rw [← hh, real_inner_self_eq_norm_sq] at hr
      linarith only [hr, pow_pos (norm_pos_iff.mpr hp'0) 2]
    have hb41 : ‖x‖ < 41 / 100 := eq5_first_lt hu6 hu7 hu0 (normal_same hr_norm hq')
      (hq'.1.trans hvol_rec) hm.1 hbhi hle_pq hl hr
      (hbound p' hp' hp'0) (hbound q' hq'_mem hq'0) (hbound _ hdiff_mem hdiff_sh)
    -- Pick sign of `y = ±p'` so `0 ≤ ⟪x, y⟫_ℝ`!
    let y : E4 := if 0 ≤ ⟪x, p'⟫_ℝ then p' else -p'
    have hy_mem : y ∈ Set.range (shift (reciprocal D.v b)) := by
      simp only [y]; split_ifs
      · exact hp'
      · obtain ⟨m, hm'⟩ := hp'; exact ⟨-m, by simp [shift, ← hm']⟩
    have hy_sh_eq : ‖shadow x y‖ = ‖shadow x p'‖ := by
      simp only [y]; split_ifs
      · rfl
      · rw [shadow_neg, norm_neg]
    have hy_sh : shadow x y ≠ 0 := by
      rw [← norm_pos_iff, hy_sh_eq]; exact norm_pos_iff.mpr hp'0
    have hxy0 : 0 ≤ ⟪x, y⟫_ℝ := by
      simp only [y]; split_ifs with h
      · exact h
      · rw [inner_neg_right]; linarith
    have hy_red : ‖y‖ ^ 2 ≤ ‖shadow x y‖ ^ 2 + ‖x‖ ^ 2 / 4 := by
      rw [hy_sh_eq]; simp only [y]; split_ifs; exacts [hpr, by rw [norm_neg]; exact hpr]
    have hxy_hi : 2 * ⟪x, y⟫_ℝ ≤ ‖x‖ ^ 2 := by
      have hsg := shadow_gram x y
      have hsq : ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 4 / 4 := by
        have h1 : ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖x‖ ^ 2 * ‖shadow x y‖ ^ 2 ≤ ‖x‖ ^ 4 / 4 := by
          nlinarith only [hy_red, sq_nonneg ‖x‖]
        linarith only [hsg, h1]
      nlinarith only [hsq, hxy0, sq_nonneg ‖x‖]
    have hy_c597 : ‖shadow x y‖ ^ 2 < 597 / 1000 := by
      rw [hy_sh_eq]
      have hub : (15 / 16 : ℝ) ≤ u ^ 2 * ‖x‖ ^ 2 := by
        have h1 : 15 / 16 ≤ u ^ 2 * ((1 - u ^ 2 / 16) / 4) := by nlinarith only [hu6, hu7]
        have h2 := mul_le_mul_of_nonneg_left hblo (sq_nonneg u)
        linarith only [h1, h2]
      have hcap597 : cap u ‖x‖ < 597 / 1000 := by
        unfold cap
        rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 3 * u * ‖x‖)]
        have hsq : (1 : ℝ) ^ 2 < (597 / 1000 * (Real.sqrt 3 * u * ‖x‖)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          nlinarith only [hub]
        have hnn : 0 ≤ Real.sqrt 3 * u * ‖x‖ := by positivity
        nlinarith only [hsq, hnn]
      exact hcap_p'.trans_lt hcap597
    have hy_long : 1 - u ^ 2 / 16 ≤ ‖y‖ ^ 2 := by
      simpa using hbound y hy_mem hy_sh 0
    obtain ⟨hy1, hym1, hyp1, h2x1, h_hy, h_hy_hi, h_hm, h_h2, h_sum⟩ :=
      eq6_bounds hu6 hu7 hu0 hm.1 hb41 hy_c597 hxy0 hxy_hi hy_long
    have hy_spec : y ∈ spectrum3 D.v b := hr_range ▸ hy_mem
    have hy0 : y ≠ 0 := shadow_ne_label hy_sh
    have hy_ne_x : y - x ≠ 0 := shadow_ne_label (x := x) (by
      rwa [shadow_sub, shadow_self, sub_zero])
    have hy_add_x : y + x ≠ 0 := shadow_ne_label (x := x) (by
      rwa [shadow_add, shadow_self, add_zero])
    have hy_prim : ∀ w ∈ Set.range (shift (reciprocal D.v b)), shadow x w ≠ 0 →
        ‖shadow x y‖ < 2 * ‖shadow x w‖ := fun w hw hw0 => by
      rw [hy_sh_eq]; linarith only [hpm' w hw hw0, norm_pos_iff.mpr hw0]
    have hy_c : ‖shadow x y‖ ^ 2 ≤ cap u ‖x‖ + ‖x‖ ^ 2 / 4 := by
      rw [hy_sh_eq]; linarith only [hcap_p', sq_nonneg ‖x‖]
    exact build_plane y hy_mem hy_sh hy_prim hy_c
      (fun hτpos => by
        by_cases hhalf : P.delta = 1 / 2
        · exact second_distinct_half P hu6 hu7 hu0 ht hg hτpos hhalf hx hy_spec hx0 hy_ne_x hy0
            hb41 hy1 hym1 h2x1 h_hy h_hm h_h2
        · exact second_distinct_nonhalf P hu6 hu7 hu0 ht hg hτpos hhalf hx hy_spec hx0 hy_ne_x
            hy_add_x hy0 hb41 hy1 hym1 hyp1 h2x1 h_hy h_hy_hi h_hm h_h2 h_sum)
      (fun hτ0 => Or.inr (second_repeated P hu6 hu7 hu0 ht hg hτ0 hx hy_spec hx0 hy_ne_x hy_add_x
        (fun n => eq_neg_of_add_eq_zero_right (P.short_cancel hu ht hg hτ0 hx hx0 hx_short n))
        hym1 hyp1 h2x1 h_h2 h_sum))

end ThreePeriodsSeven
