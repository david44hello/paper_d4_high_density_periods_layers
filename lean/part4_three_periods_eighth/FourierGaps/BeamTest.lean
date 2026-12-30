-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace SchwartzMap ContDiff

private theorem beam_height_bound {r : ℝ} (hr : 0 < r) (φ : 𝓢(ℝ, ℂ))
    (hφ : HasCompactSupport φ) (hs : tsupport φ ⊆ Set.Ioo (-r) r) :
    ∃ a : ℝ, 0 ≤ a ∧ a < r ∧ ∀ t : ℝ, φ t ≠ 0 → ‖t‖ ≤ a := by
  rcases (tsupport φ).eq_empty_or_nonempty with he | hn
  · refine ⟨0, le_rfl, hr, ?_⟩
    intro t ht
    have hm : t ∈ tsupport φ := subset_tsupport _ ht
    rw [he] at hm
    exact False.elim hm
  obtain ⟨t, ht, hmax⟩ :=
    hφ.isCompact.exists_isMaxOn hn continuous_norm.continuousOn
  refine ⟨‖t‖, norm_nonneg t, ?_, ?_⟩
  · rw [Real.norm_eq_abs]
    exact abs_lt.mpr (hs ht)
  · intro u hu
    exact hmax (show u ∈ tsupport φ from subset_tsupport _ hu)

theorem beam_test {v y : E4} (hv : ‖v‖ = 1) (hy : ⟪v,y⟫_ℝ = 0)
    {r : ℝ} (hr : 0 < r) (hry : ‖y‖ ^ 2 + r ^ 2 = 1) (φ : 𝓢(ℝ, ℂ))
    (hφ : HasCompactSupport φ) (hs : tsupport φ ⊆ Set.Ioo (-r) r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ →
      ∃ (χ : E4 → ℂ) (f : 𝓢(E4, ℂ)), (∀ x, f x = beam v χ φ x) ∧
        HasCompactSupport f ∧ tsupport f ⊆ Metric.ball (0:E4) 1 ∧
        χ y = 1 ∧ (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ x, χ x ≠ 0 → dist x y < ε) := by
  obtain ⟨a, ha, har, haφ⟩ := beam_height_bound hr φ hφ hs
  let s : ℝ := Real.sqrt (‖y‖ ^ 2 + a ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = ‖y‖ ^ 2 + a ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg ‖y‖) (sq_nonneg a))
  have hs1 : s < 1 := by
    apply (sq_lt_sq₀ hs0 zero_le_one).mp
    rw [hs2, one_pow]
    linarith only [hry, (sq_lt_sq₀ ha hr.le).mpr har]
  -- The central segment of the beam lies in the closed ball of radius s.
  have haxis (t : ℝ) (ht : φ t ≠ 0) : dist y (t • v) ≤ s := by
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg (y - t • v)) hs0).mp
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, hy,
      norm_smul, hv, mul_one, hs2]
    simp only [mul_zero, sub_zero]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg t) (haφ t ht) 2)
  obtain ⟨R, hsR, hR⟩ := exists_between hs1
  refine ⟨R - s, sub_pos.mpr hsR, ?_⟩
  intro ε hε hεR
  let b : ContDiffBump y :=
    { rIn := ε / 2
      rOut := ε
      rIn_pos := half_pos hε
      rIn_lt_rOut := half_lt_self hε }
  let χ : E4 → ℂ := fun x => ((b x : ℝ) : ℂ)
  have hχdist (x : E4) (hx : χ x ≠ 0) : dist x y < ε := by
    apply lt_of_not_ge
    intro h
    apply hx
    change ((b x : ℝ) : ℂ) = 0
    exact Complex.ofReal_eq_zero.mpr (b.zero_of_le_dist h)
  -- A uniform closed ball contains the support and hence its closure.
  have hsub : tsupport (beam v χ φ) ⊆ Metric.closedBall (0 : E4) R := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    change χ (-horizontal v x) * φ ⟪v,x⟫_ℝ ≠ 0 at hx
    have hχx : χ (-horizontal v x) ≠ 0 := by
      intro he
      apply hx
      rw [he, zero_mul]
    have hφx : φ ⟪v,x⟫_ℝ ≠ 0 := by
      intro he
      apply hx
      rw [he, mul_zero]
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = dist (-horizontal v x) (⟪v,x⟫_ℝ • v) := by
        rw [dist_comm, dist_eq_norm, horizontal, neg_sub, sub_sub_cancel]
      _ ≤ dist (-horizontal v x) y + dist y (⟪v,x⟫_ℝ • v) :=
        dist_triangle _ _ _
      _ ≤ ε + s := add_le_add (hχdist _ hχx).le (haxis _ hφx)
      _ ≤ R := by linarith only [hεR]
  have hc : HasCompactSupport (beam v χ φ) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) R)
      (isClosed_tsupport (beam v χ φ)) hsub
  have hheight : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => ⟪v,x⟫_ℝ) :=
    (innerSL ℝ v).contDiff
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => ⟪v,x⟫_ℝ • v) :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).contDiff.comp hheight
  have hhorizontal : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 => -horizontal v x) :=
    (contDiff_id.sub hproj).neg
  have hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hφsmooth : ContDiff ℝ (⊤ : ℕ∞) (φ : ℝ → ℂ) :=
    φ.smooth ⊤
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (beam v χ φ) :=
    (hχsmooth.comp hhorizontal).mul (hφsmooth.comp hheight)
  let f : 𝓢(E4, ℂ) :=
    HasCompactSupport.toSchwartzMap (f := beam v χ φ) hc hsmooth
  refine ⟨χ, f, fun _ => rfl, hc,
    hsub.trans (Metric.closedBall_subset_ball hR), ?_, ?_, hχdist⟩
  · have hb : b y = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    change ((b y : ℝ) : ℂ) = 1
    rw [hb, Complex.ofReal_one]
  · intro x
    change ‖((b x : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]
    exact b.le_one

end FourierGaps
