-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Foundation
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.PSeries

/-!
# 2D Schwartz Poisson summation, product Schwartz tests, and isometry equivariance
Version 1.00. Reusable Fourier analysis helpers in `ℝ²` and `ℝ⁴` for Parts II and VI.
-/

@[expose] public section
noncomputable section

open D4GaussianOptimality

namespace Layers.ImportedZ
/-- Horizontal projection `ℝ⁴ → ℝ²` onto the first two coordinates. -/
def projH (v : E4) : E2 :=
  WithLp.toLp 2 ![v 0, v 1]

/-- Transverse projection `ℝ⁴ → ℝ²` onto the last two coordinates. -/
def projT (v : E4) : E2 :=
  WithLp.toLp 2 ![v 2, v 3]

end Layers.ImportedZ

namespace Layers.ImportedZ.Poisson2D

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical

/-- Explicit reciprocal (dual) basis of a linearly independent `b : Frame2` in `ℝ²`. -/
def dualFrame2 (b : Frame2) : Frame2 :=
  let d := det2 b
  ![WithLp.toLp 2 ![b 1 1 / d, -b 1 0 / d],
    WithLp.toLp 2 ![-b 0 1 / d, b 0 0 / d]]

/-- 2D Schwartz decay bound: `‖g x‖ ≤ C * (1 + ‖x‖)^(-6)`. -/
theorem schwartz_norm_le_rpow_neg6 (g : 𝓢(E2, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E2, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-6 : ℝ) := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (6, 0)) le_rfl le_rfl g
  set B : ℝ := 2 ^ 6 * ((Finset.Iic (6, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) g
  have hB : 0 ≤ B := by positivity
  refine ⟨B, hB, fun x => ?_⟩
  have hx := h x
  simp only [norm_iteratedFDeriv_zero] at hx
  have hpos : 0 < (1 + ‖x‖) ^ 6 := by positivity
  have hinv : (1 + ‖x‖) ^ (-6 : ℝ) = ((1 + ‖x‖) ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

/-- 1D summability of `(1 + |k|)^(-2)` over `ℤ`. -/
theorem summable_int_rpow_neg2 : Summable fun k : ℤ => (1 + |(k : ℝ)|) ^ (-2 : ℝ) := by
  have hnat : Summable fun n : ℕ => (1 + (n : ℝ)) ^ (-2 : ℝ) := by
    have hp : Summable fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ :=
      hp.comp_injective Nat.succ_injective
    refine hshift.congr fun n => ?_
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
    push_cast; ring_nf
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩

/-- 2D product summability over `Fin 2 → ℤ`. -/
theorem summable_int2_prod_rpow :
    Summable fun z : Fin 2 → ℤ => ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
  have hpair := summable_int_rpow_neg2.mul_of_nonneg summable_int_rpow_neg2
    (fun _ => by positivity) (fun _ => by positivity)
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  refine (e.summable_iff.mpr hpair).congr fun z => ?_
  simp [e, Fin.prod_univ_two, mul_comm]

/-- Every Schwartz function on `E2` is absolutely summable over `ℤ²` with any shift `y`. -/
theorem summable_int2_norm_schwartz (g : 𝓢(E2, ℂ)) (y : E2) :
    Summable fun z : Fin 2 → ℤ => ‖g (y + WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ)])‖ := by
  obtain ⟨C, hC, hle⟩ := schwartz_norm_le_rpow_neg6 g
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    ((summable_int2_prod_rpow.mul_left ((1 + ‖y‖) ^ 6)).mul_left C)
  set v : E2 := WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ)]
  have hstep : (1 + ‖y + v‖) ^ (-6 : ℝ) ≤
      (1 + ‖y‖) ^ 6 * ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
    have hv0 : |(z 0 : ℝ)| ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v 0; simpa [v, Real.norm_eq_abs] using this
    have hv1 : |(z 1 : ℝ)| ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v 1; simpa [v, Real.norm_eq_abs] using this
    have htri : ‖v‖ ≤ ‖y + v‖ + ‖y‖ := by
      have := norm_sub_le (y + v) y; simpa using this
    have hmul : 1 + ‖v‖ ≤ (1 + ‖y + v‖) * (1 + ‖y‖) := by
      nlinarith [htri, norm_nonneg (y + v), norm_nonneg y]
    have hprod_le : (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) ≤ (1 + ‖v‖) ^ 2 := by
      nlinarith [hv0, hv1, abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ), norm_nonneg v]
    have hpow : ((1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|)) ^ 2 ≤ ((1 + ‖y + v‖) * (1 + ‖y‖)) ^ 6 := by
      have h1 : ((1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|)) ^ 2 ≤ (1 + ‖v‖) ^ 4 := by
        have ha : 0 ≤ (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) := by positivity
        nlinarith [hprod_le, ha]
      have h2 : (1 + ‖v‖) ^ 4 ≤ (1 + ‖v‖) ^ 6 := by
        have hv1' : 1 ≤ 1 + ‖v‖ := by linarith [norm_nonneg v]
        have hsq1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ 2 := by nlinarith [hv1']
        have h4 : 0 ≤ (1 + ‖v‖) ^ 4 := by positivity
        nlinarith [hsq1, h4, show (1 + ‖v‖) ^ 6 = (1 + ‖v‖) ^ 4 * (1 + ‖v‖) ^ 2 by ring]
      have h3 : (1 + ‖v‖) ^ 6 ≤ ((1 + ‖y + v‖) * (1 + ‖y‖)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) hmul 6
      linarith
    have h1 : (1 + ‖y + v‖) ^ (-6 : ℝ) = ((1 + ‖y + v‖) ^ 6)⁻¹ := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    have h2 : ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) =
        (((1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|)) ^ 2)⁻¹ := by
      rw [Fin.prod_univ_two]
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_natCast, Real.rpow_natCast, ← mul_inv, mul_pow]
    rw [h1, h2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_pow] at hpow
    linarith
  exact le_trans (hle _) (mul_le_mul_of_nonneg_left hstep hC)

/-- 1D slice of a 2D Schwartz function `g : 𝓢(E2, ℂ)` fixing the second coordinate `t`. -/
def slice0 (g : 𝓢(E2, ℂ)) (t : ℝ) : 𝓢(ℝ, ℂ) :=
    ⟨fun x => g (WithLp.toLp 2 ![x, t]), by
      have hinj : ContDiff ℝ ∞ (fun x : ℝ => WithLp.toLp 2 ![x, t]) := by
        let L : ℝ →L[ℝ] E2 :=
          { toLinearMap :=
              { toFun := fun x => WithLp.toLp 2 ![x, 0]
                map_add' := fun a b => by ext i; fin_cases i <;> simp
                map_smul' := fun c a => by ext i; fin_cases i <;> simp }
            cont := by fun_prop }
        have heq : (fun x : ℝ => WithLp.toLp 2 ![x, t]) = fun x => L x + WithLp.toLp 2 ![0, t] := by
          funext x; ext i; fin_cases i <;> simp [L]
        rw [heq]
        exact L.contDiff.add contDiff_const
      exact g.smooth'.comp hinj, by
      intro k n
      -- Bound via `g.decay'` on `WithLp.toLp 2 ![x, t]`
      let L : ℝ →L[ℝ] E2 :=
        { toLinearMap :=
            { toFun := fun x => WithLp.toLp 2 ![x, 0]
              map_add' := fun a b => by ext i; fin_cases i <;> simp
              map_smul' := fun c a => by ext i; fin_cases i <;> simp }
          cont := by fun_prop }
      have hL_norm : ∀ x : ℝ, ‖L x‖ = ‖x‖ := fun x => by
        have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
          simp [L, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        nlinarith [hsq, norm_nonneg (L x), norm_nonneg x]
      have hheq : (fun x : ℝ => g (WithLp.toLp 2 ![x, t])) =
          (fun y : E2 => g (y + WithLp.toLp 2 ![0, t])) ∘ L := by
        funext x; congr 1; ext i; fin_cases i <;> simp [L]
      let gshift : 𝓢(E2, ℂ) := SchwartzMap.compSubConstCLM ℂ (-WithLp.toLp 2 ![0, t]) g
      obtain ⟨C, hC⟩ := gshift.decay' k n
      refine ⟨C * ‖L‖ ^ n, fun x => ?_⟩
      have hcomp : (fun x : ℝ => g (WithLp.toLp 2 ![x, t])) = gshift.toFun ∘ L := by
        funext u
        change g (WithLp.toLp 2 ![u, t]) = g (L u - (-WithLp.toLp 2 ![0, t]))
        rw [sub_neg_eq_add]; congr 1; ext i; fin_cases i <;> simp [L]
      rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L gshift.smooth' x (by exact_mod_cast le_top)]
      have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ n (gshift : E2 → ℂ) (L x)) (fun _ : Fin n => L)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      have h2 := hC (L x)
      rw [hL_norm x] at h2
      calc ‖x‖ ^ k * ‖(iteratedFDeriv ℝ n (gshift : E2 → ℂ) (L x)).compContinuousLinearMap fun _ => L‖
          ≤ ‖x‖ ^ k * (‖iteratedFDeriv ℝ n (gshift : E2 → ℂ) (L x)‖ * ‖L‖ ^ n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (gshift : E2 → ℂ) (L x)‖) * ‖L‖ ^ n := by ring
        _ ≤ C * ‖L‖ ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)⟩

private lemma slice0_apply (g : 𝓢(E2, ℂ)) (t x : ℝ) :
    slice0 g t x = g (WithLp.toLp 2 ![x, t]) := rfl

/-- Coordinate swap linear isometry `(x, y) ↦ (y, x)` on `E2`. -/
def swapE2 : E2 ≃ₗᵢ[ℝ] E2 where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 0]
      invFun := fun v => WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }
  norm_map' := fun v => by
    change ‖WithLp.toLp 2 ![v 1, v 0]‖ = ‖v‖
    have hsq : ‖WithLp.toLp 2 ![v 1, v 0]‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 ![v 1, v 0]), norm_nonneg v]

/-- Coordinatewise 1D Fourier transform of a 2D Schwartz function equals its 2D Fourier transform. -/
theorem fourier_E2_eq_iterated (g : 𝓢(E2, ℂ)) (ξ₀ ξ₁ : ℝ) :
    (𝓕 g) (WithLp.toLp 2 ![ξ₀, ξ₁]) =
      ∫ y : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((y * ξ₁ : ℝ) : ℂ)) *
        (𝓕 (slice0 g y)) ξ₀ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  -- Change from `E2` to `ℝ × ℝ` via measure-preserving equivalence
  let e : E2 ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have hmp : MeasurePreserving e volume (volume.prod volume) := by
    have h1 := PiLp.volume_preserving_ofLp (Fin 2)
    have h2 := volume_preserving_finTwoArrow ℝ
    exact h2.comp h1
  let H : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (((-2 * Real.pi * (p.1 * ξ₀ + p.2 * ξ₁) : ℝ) : ℂ) * Complex.I) *
      g (WithLp.toLp 2 ![p.1, p.2])
  have hHeq : ∀ v : E2,
      Complex.exp (((-2 * Real.pi * ⟪v, WithLp.toLp 2 ![ξ₀, ξ₁]⟫_ℝ : ℝ) : ℂ) * Complex.I) • g v =
        H (e v) := fun v => by
    have hv : WithLp.toLp 2 ![(e v).1, (e v).2] = v := by ext i; fin_cases i <;> rfl
    have hip : ⟪v, WithLp.toLp 2 ![ξ₀, ξ₁]⟫_ℝ = (e v).1 * ξ₀ + (e v).2 * ξ₁ := by
      simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
    dsimp [H]; rw [hv, hip]
  simp_rw [hHeq]
  rw [hmp.integral_comp e.measurableEmbedding H]
  -- Swap `ℝ × ℝ` to integrate `x` inside `y` via Fubini (`integral_prod_symm`)
  have hintH : Integrable H (volume.prod volume) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have hg_int : Integrable (fun v : E2 => (g v : ℂ)) volume := g.integrable
    refine hg_int.norm.mono' (by
      have hcont : Continuous (fun v : E2 => H (e v)) := by
        simp_rw [← hHeq]; exact (Continuous.cexp (by fun_prop)).smul g.continuous
      exact hcont.aestronglyMeasurable) (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [Function.comp_apply]
    rw [← hHeq v, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_prod_symm H hintH]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp [H, slice0]
  simp only [conj_trivial, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma integrable_one_add_abs_rpow_neg2 :
    Integrable (fun s : ℝ => (1 + |s|) ^ (-2 : ℝ)) volume := by
  have hsq : Integrable (fun s : ℝ => (1 + s ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hcont : Continuous (fun s : ℝ => (1 + |s|) ^ (-2 : ℝ)) :=
    (continuous_const.add continuous_abs).rpow_const fun s =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg s)))
  refine (hsq.const_mul 2).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hp2 : (1 + |s|) ^ (-2 : ℝ) = ((1 + |s|) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hp2]
  have hle : 1 + s ^ 2 ≤ 2 * (1 + |s|) ^ 2 := by
    have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    rw [this]; nlinarith [abs_nonneg s]
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hle]

/-- Key 1D-inversion identity for 2D Schwartz Poisson summation. -/
private lemma fourierInv_slice0_swap_eq (g : 𝓢(E2, ℂ)) (ξ₀ y : ℝ) :
    (𝓕⁻ (slice0 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ swapE2.toContinuousLinearEquiv (𝓕 g)) ξ₀)) y =
      (𝓕 (slice0 g y)) ξ₀ := by
  let g_hat_swap : 𝓢(E2, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ swapE2.toContinuousLinearEquiv (𝓕 g)
  let fy : ℝ → ℂ := fun t => (𝓕 (slice0 g t)) ξ₀
  obtain ⟨Cg, hCg, hg_dec⟩ := schwartz_norm_le_rpow_neg6 g
  have hfy_bound : ∀ t : ℝ, ‖fy t‖ ≤
      (Cg * ∫ s : ℝ, (1 + |s|) ^ (-2 : ℝ)) * (1 + |t|) ^ (-4 : ℝ) := by
    intro t
    dsimp [fy]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hdom : ∀ s : ℝ,
        ‖Complex.exp (((-2 * Real.pi * ⟪s, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g t s‖ ≤
          Cg * (1 + |t|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) := by
      intro s
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      change ‖g (WithLp.toLp 2 ![s, t])‖ ≤ _
      refine le_trans (hg_dec _) ?_
      have hstep : (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ (-6 : ℝ) ≤
          (1 + |t|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) := by
        have hs_le : |s| ≤ ‖WithLp.toLp 2 ![s, t]‖ := by
          have := PiLp.norm_apply_le (WithLp.toLp 2 ![s, t]) 0; simpa [Real.norm_eq_abs] using this
        have ht_le : |t| ≤ ‖WithLp.toLp 2 ![s, t]‖ := by
          have := PiLp.norm_apply_le (WithLp.toLp 2 ![s, t]) 1; simpa [Real.norm_eq_abs] using this
        have h1 : (1 + |t|) ^ 4 * (1 + |s|) ^ 2 ≤ (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 6 := by
          have ha : (1 + |t|) ^ 4 ≤ (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
          have hb : (1 + |s|) ^ 2 ≤ (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          calc (1 + |t|) ^ 4 * (1 + |s|) ^ 2
              ≤ (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 4 * (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 2 :=
                mul_le_mul ha hb (by positivity) (by positivity)
            _ = (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 6 := by ring
        have hp6 : (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ (-6 : ℝ) = ((1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 6)⁻¹ := by
          rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hp4 : (1 + |t|) ^ (-4 : ℝ) = ((1 + |t|) ^ 4)⁻¹ := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hp2 : (1 + |s|) ^ (-2 : ℝ) = ((1 + |s|) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [hp6, hp4, hp2, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
        exact h1
      have := mul_le_mul_of_nonneg_left hstep hCg
      linarith
    have hint_s : Integrable (fun s : ℝ => (1 + |s|) ^ (-2 : ℝ)) volume :=
      integrable_one_add_abs_rpow_neg2
    have hint_lhs : Integrable (fun s : ℝ =>
        ‖Complex.exp (((-2 * Real.pi * ⟪s, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g t s‖) volume := by
      refine (hint_s.const_mul (Cg * (1 + |t|) ^ (-4 : ℝ))).mono' (by
        have : Continuous (fun s : ℝ =>
            ‖Complex.exp (((-2 * Real.pi * ⟪s, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g t s‖) :=
          ((Continuous.cexp (by fun_prop)).smul (slice0 g t).continuous).norm
        exact this.aestronglyMeasurable) (Filter.Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hdom s
    calc ∫ s : ℝ, ‖Complex.exp (((-2 * Real.pi * ⟪s, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g t s‖
        ≤ ∫ s : ℝ, Cg * (1 + |t|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) :=
          integral_mono hint_lhs (hint_s.const_mul _) hdom
      _ = Cg * (1 + |t|) ^ (-4 : ℝ) * ∫ s : ℝ, (1 + |s|) ^ (-2 : ℝ) := integral_const_mul _ _
      _ = (Cg * ∫ s : ℝ, (1 + |s|) ^ (-2 : ℝ)) * (1 + |t|) ^ (-4 : ℝ) := by ring
  have hfy_cont : Continuous fy := by
    dsimp [fy]
    have heq_fy : (fun t : ℝ => (𝓕 (slice0 g t)) ξ₀) =
        fun t : ℝ => ∫ s : ℝ, Complex.exp (((-2 * Real.pi * (s * ξ₀) : ℝ) : ℂ) * Complex.I) *
          g (WithLp.toLp 2 ![s, t]) := by
      funext t; rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      change Complex.exp (((-2 * Real.pi * ⟪s, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) •
          g (WithLp.toLp 2 ![s, t]) = _
      simp only [smul_eq_mul, Real.inner_apply]
    rw [heq_fy]
    have hint_dom : Integrable (fun s : ℝ => Cg * (1 + |s|) ^ (-2 : ℝ)) volume :=
      integrable_one_add_abs_rpow_neg2.const_mul Cg
    refine continuous_of_dominated (bound := fun s : ℝ => Cg * (1 + |s|) ^ (-2 : ℝ))
      (fun t => ((Continuous.cexp (by fun_prop)).mul (g.continuous.comp (by fun_prop))).aestronglyMeasurable)
      (fun t => Filter.Eventually.of_forall fun s => ?_) hint_dom
      (Filter.Eventually.of_forall fun s =>
        continuous_const.mul (g.continuous.comp (by fun_prop)))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine le_trans (hg_dec _) ?_
    apply mul_le_mul_of_nonneg_left _ hCg
    have hs_le : |s| ≤ ‖WithLp.toLp 2 ![s, t]‖ := by
      have := PiLp.norm_apply_le (WithLp.toLp 2 ![s, t]) 0; simpa [Real.norm_eq_abs] using this
    have hp6 : (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ (-6 : ℝ) = ((1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 6)⁻¹ := by
      rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hp2 : (1 + |s|) ^ (-2 : ℝ) = ((1 + |s|) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hp6, hp2, inv_le_inv₀ (by positivity) (by positivity)]
    have h1 : (1 + |s|) ^ 2 ≤ (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : 1 ≤ (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 4 :=
      one_le_pow₀ (by linarith [norm_nonneg (WithLp.toLp 2 ![s, t])])
    nlinarith [h1, h2, show (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 6 = (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 2 * (1 + ‖WithLp.toLp 2 ![s, t]‖) ^ 4 by ring]
  have hfy_int : Integrable fy volume := by
    have hsq : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    refine (hsq.const_mul (2 * (Cg * ∫ s : ℝ, (1 + |s|) ^ (-2 : ℝ)))).mono'
      hfy_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    refine le_trans (hfy_bound t) ?_
    have hpos_int : 0 ≤ Cg * ∫ s : ℝ, (1 + |s|) ^ (-2 : ℝ) :=
      mul_nonneg hCg (integral_nonneg fun _ => by positivity)
    have hstep_t : (1 + |t|) ^ (-4 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      have hp4 : (1 + |t|) ^ (-4 : ℝ) = ((1 + |t|) ^ 4)⁻¹ := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
      rw [hp4, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      have h1 : 1 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t]
      nlinarith [ht2, h1, abs_nonneg t, show (1 + |t|) ^ 4 = (1 + |t|) ^ 2 * (1 + |t|) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left hstep_t hpos_int
    linarith
  have h𝓕_fy : 𝓕 fy = (slice0 g_hat_swap ξ₀ : ℝ → ℂ) := by
    funext ξ₁
    rw [Real.fourier_eq']
    have h1 := fourier_E2_eq_iterated g ξ₀ ξ₁
    have h2 : slice0 g_hat_swap ξ₀ ξ₁ = (𝓕 g) (WithLp.toLp 2 ![ξ₀, ξ₁]) := by
      change (𝓕 g) (swapE2 (WithLp.toLp 2 ![ξ₁, ξ₀])) = (𝓕 g) (WithLp.toLp 2 ![ξ₀, ξ₁])
      congr 1
    rw [h2, h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp [fy]; simp only [conj_trivial]; congr 2; push_cast; ring
  have h𝓕_int : Integrable (𝓕 fy) volume := by
    rw [h𝓕_fy]; exact (slice0 g_hat_swap ξ₀).integrable
  have hinv := hfy_cont.fourierInv_fourier_eq hfy_int h𝓕_int
  have hval := congrFun hinv y
  rw [SchwartzMap.fourierInv_coe, ← h𝓕_fy]
  exact hval

/-- Abstract 2D `tsum` swap over `ℤ × ℤ` so the kernel never unfolds concrete summands. -/
private lemma tsum_comm_int (f : ℤ → ℤ → ℂ) (hf : Summable (Function.uncurry f)) :
    (∑' a : ℤ, ∑' b : ℤ, f a b) = ∑' b : ℤ, ∑' a : ℤ, f a b :=
  (Summable.tsum_comm' (f := f) hf
    (fun a => hf.comp_injective (i := fun b => (a, b)) (fun _ _ h => (Prod.mk.inj h).2))
    (fun b => hf.comp_injective (i := fun a => (a, b)) (fun _ _ h => (Prod.mk.inj h).1))).symm

/-- Intermediate mixed Fourier-physical summand for 2D Poisson summation. -/
private def mixedTerm (g : 𝓢(E2, ℂ)) (x : E2) (m0 n1 : ℤ) : ℂ :=
  (𝓕⁻ (slice0 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ swapE2.toContinuousLinearEquiv (𝓕 g)) (m0 : ℝ)))
    (x 1 + (n1 : ℝ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((m0 : ℝ) * x 0 : ℝ))

/-- Joint summability of the intermediate mixed Fourier-physical sum in 2D Poisson summation. -/
private lemma summable_mixed_poisson (g : 𝓢(E2, ℂ)) (x : E2) :
    Summable (Function.uncurry (mixedTerm g x)) := by
  let g_hat_swap : 𝓢(E2, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ swapE2.toContinuousLinearEquiv (𝓕 g)
  let H : ℝ → 𝓢(ℝ, ℂ) := fun ξ₀ => 𝓕⁻ (slice0 g_hat_swap ξ₀)
  have hH_eq : ∀ ξ₀ y : ℝ, (H ξ₀) y = (𝓕 (slice0 g y)) ξ₀ := fourierInv_slice0_swap_eq g
  obtain ⟨Cg, hCg, hg_dec⟩ := schwartz_norm_le_rpow_neg6 g
  obtain ⟨Ch, hCh, hh_dec⟩ := schwartz_norm_le_rpow_neg6 (𝓕 g)
  have hint_rpow2 : Integrable (fun s : ℝ => (1 + |s|) ^ (-2 : ℝ)) volume :=
    integrable_one_add_abs_rpow_neg2
  set I2 : ℝ := ∫ s : ℝ, (1 + |s|) ^ (-2 : ℝ)
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => by positivity
  have hB1 : ∀ ξ₀ y : ℝ, ‖(H ξ₀) y‖ ≤ (Cg * I2) * (1 + |y|) ^ (-4 : ℝ) := by
    intro ξ₀ y
    rw [hH_eq ξ₀ y, SchwartzMap.fourier_coe, Real.fourier_eq']
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hdom : ∀ s : ℝ,
        ‖Complex.exp (((-2 * Real.pi * ⟪s, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g y s‖ ≤
          Cg * (1 + |y|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) := by
      intro s
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      change ‖g (WithLp.toLp 2 ![s, y])‖ ≤ _
      refine le_trans (hg_dec _) ?_
      have hs_le : |s| ≤ ‖WithLp.toLp 2 ![s, y]‖ := by
        have := PiLp.norm_apply_le (WithLp.toLp 2 ![s, y]) 0; simpa [Real.norm_eq_abs] using this
      have hy_le : |y| ≤ ‖WithLp.toLp 2 ![s, y]‖ := by
        have := PiLp.norm_apply_le (WithLp.toLp 2 ![s, y]) 1; simpa [Real.norm_eq_abs] using this
      have hstep : (1 + ‖WithLp.toLp 2 ![s, y]‖) ^ (-6 : ℝ) ≤
          (1 + |y|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) := by
        have ha : (1 + |y|) ^ 4 ≤ (1 + ‖WithLp.toLp 2 ![s, y]‖) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        have hb : (1 + |s|) ^ 2 ≤ (1 + ‖WithLp.toLp 2 ![s, y]‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hp6 : (1 + ‖WithLp.toLp 2 ![s, y]‖) ^ (-6 : ℝ) = ((1 + ‖WithLp.toLp 2 ![s, y]‖) ^ 6)⁻¹ := by
          rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hp4 : (1 + |y|) ^ (-4 : ℝ) = ((1 + |y|) ^ 4)⁻¹ := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hp2 : (1 + |s|) ^ (-2 : ℝ) = ((1 + |s|) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [hp6, hp4, hp2, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
        calc (1 + |y|) ^ 4 * (1 + |s|) ^ 2
            ≤ (1 + ‖WithLp.toLp 2 ![s, y]‖) ^ 4 * (1 + ‖WithLp.toLp 2 ![s, y]‖) ^ 2 :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = (1 + ‖WithLp.toLp 2 ![s, y]‖) ^ 6 := by ring
      have := mul_le_mul_of_nonneg_left hstep hCg; linarith
    have hint_lhs : Integrable (fun s : ℝ =>
        ‖Complex.exp (((-2 * Real.pi * ⟪s, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g y s‖) volume := by
      refine (hint_rpow2.const_mul (Cg * (1 + |y|) ^ (-4 : ℝ))).mono'
        (((Continuous.cexp (by fun_prop)).smul (slice0 g y).continuous).norm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom s)
    calc ∫ s : ℝ, ‖Complex.exp (((-2 * Real.pi * ⟪s, ξ₀⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g y s‖
        ≤ ∫ s : ℝ, Cg * (1 + |y|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) :=
          integral_mono hint_lhs (hint_rpow2.const_mul _) hdom
      _ = Cg * (1 + |y|) ^ (-4 : ℝ) * I2 := integral_const_mul _ _
      _ = (Cg * I2) * (1 + |y|) ^ (-4 : ℝ) := by ring
  have hB2 : ∀ ξ₀ y : ℝ, ‖(H ξ₀) y‖ ≤ (Ch * I2) * (1 + |ξ₀|) ^ (-4 : ℝ) := by
    intro ξ₀ y
    dsimp [H]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hdom : ∀ s : ℝ,
        ‖Complex.exp (((2 * Real.pi * ⟪s, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g_hat_swap ξ₀ s‖ ≤
          Ch * (1 + |ξ₀|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) := by
      intro s
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hval : slice0 g_hat_swap ξ₀ s = (𝓕 g) (WithLp.toLp 2 ![ξ₀, s]) := by
        change (𝓕 g) (swapE2 (WithLp.toLp 2 ![s, ξ₀])) = (𝓕 g) (WithLp.toLp 2 ![ξ₀, s])
        congr 1
      rw [hval]
      refine le_trans (hh_dec _) ?_
      have hξ_le : |ξ₀| ≤ ‖WithLp.toLp 2 ![ξ₀, s]‖ := by
        have := PiLp.norm_apply_le (WithLp.toLp 2 ![ξ₀, s]) 0; simpa [Real.norm_eq_abs] using this
      have hs_le : |s| ≤ ‖WithLp.toLp 2 ![ξ₀, s]‖ := by
        have := PiLp.norm_apply_le (WithLp.toLp 2 ![ξ₀, s]) 1; simpa [Real.norm_eq_abs] using this
      have hstep : (1 + ‖WithLp.toLp 2 ![ξ₀, s]‖) ^ (-6 : ℝ) ≤
          (1 + |ξ₀|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) := by
        have ha : (1 + |ξ₀|) ^ 4 ≤ (1 + ‖WithLp.toLp 2 ![ξ₀, s]‖) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        have hb : (1 + |s|) ^ 2 ≤ (1 + ‖WithLp.toLp 2 ![ξ₀, s]‖) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hp6 : (1 + ‖WithLp.toLp 2 ![ξ₀, s]‖) ^ (-6 : ℝ) = ((1 + ‖WithLp.toLp 2 ![ξ₀, s]‖) ^ 6)⁻¹ := by
          rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hp4 : (1 + |ξ₀|) ^ (-4 : ℝ) = ((1 + |ξ₀|) ^ 4)⁻¹ := by
          rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hp2 : (1 + |s|) ^ (-2 : ℝ) = ((1 + |s|) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [hp6, hp4, hp2, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
        calc (1 + |ξ₀|) ^ 4 * (1 + |s|) ^ 2
            ≤ (1 + ‖WithLp.toLp 2 ![ξ₀, s]‖) ^ 4 * (1 + ‖WithLp.toLp 2 ![ξ₀, s]‖) ^ 2 :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = (1 + ‖WithLp.toLp 2 ![ξ₀, s]‖) ^ 6 := by ring
      have := mul_le_mul_of_nonneg_left hstep hCh; linarith
    have hint_lhs : Integrable (fun s : ℝ =>
        ‖Complex.exp (((2 * Real.pi * ⟪s, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g_hat_swap ξ₀ s‖) volume := by
      refine (hint_rpow2.const_mul (Ch * (1 + |ξ₀|) ^ (-4 : ℝ))).mono'
        (((Continuous.cexp (by fun_prop)).smul (slice0 g_hat_swap ξ₀).continuous).norm.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom s)
    calc ∫ s : ℝ, ‖Complex.exp (((2 * Real.pi * ⟪s, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • slice0 g_hat_swap ξ₀ s‖
        ≤ ∫ s : ℝ, Ch * (1 + |ξ₀|) ^ (-4 : ℝ) * (1 + |s|) ^ (-2 : ℝ) :=
          integral_mono hint_lhs (hint_rpow2.const_mul _) hdom
      _ = Ch * (1 + |ξ₀|) ^ (-4 : ℝ) * I2 := integral_const_mul _ _
      _ = (Ch * I2) * (1 + |ξ₀|) ^ (-4 : ℝ) := by ring
  set K : ℝ := (Cg + Ch) * I2
  have hK_nn : 0 ≤ K := by positivity
  have hGM : ∀ ξ₀ y : ℝ, ‖(H ξ₀) y‖ ≤ K * ((1 + |ξ₀|) ^ (-2 : ℝ) * (1 + |y|) ^ (-2 : ℝ)) := by
    intro ξ₀ y
    have h1 : ‖(H ξ₀) y‖ ≤ K * (1 + |y|) ^ (-4 : ℝ) :=
      le_trans (hB1 ξ₀ y) (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [hCh, hI2_nn]) (by positivity))
    have h2 : ‖(H ξ₀) y‖ ≤ K * (1 + |ξ₀|) ^ (-4 : ℝ) :=
      le_trans (hB2 ξ₀ y) (mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith [hCg, hI2_nn]) (by positivity))
    have hsq : ‖(H ξ₀) y‖ ^ 2 ≤ (K * ((1 + |ξ₀|) ^ (-2 : ℝ) * (1 + |y|) ^ (-2 : ℝ))) ^ 2 := by
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hpow_y : (1 + |y|) ^ (-4 : ℝ) = ((1 + |y|) ^ (-2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hpow_ξ : (1 + |ξ₀|) ^ (-4 : ℝ) = ((1 + |ξ₀|) ^ (-2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [hpow_y, hpow_ξ] at hmul
      nlinarith [hmul]
    nlinarith [hsq, norm_nonneg ((H ξ₀) y), show 0 ≤ K * ((1 + |ξ₀|) ^ (-2 : ℝ) * (1 + |y|) ^ (-2 : ℝ)) by positivity]
  have hsum_dom : Summable fun p : ℤ × ℤ =>
      (K * (1 + |x 1|) ^ 2) * ((1 + |(p.1 : ℝ)|) ^ (-2 : ℝ) * (1 + |(p.2 : ℝ)|) ^ (-2 : ℝ)) :=
    (summable_int_rpow_neg2.mul_of_nonneg summable_int_rpow_neg2
      (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hsum_dom)
  dsimp only [Function.uncurry, mixedTerm]
  have hexp : 2 * Real.pi * Complex.I * ((p.1 : ℝ) * x 0 : ℝ) =
      ((2 * Real.pi * ((p.1 : ℝ) * x 0) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine le_trans (hGM (p.1 : ℝ) (x 1 + (p.2 : ℝ))) ?_
  have hsh : (1 + |x 1 + (p.2 : ℝ)|) ^ (-2 : ℝ) ≤ (1 + |x 1|) ^ 2 * (1 + |(p.2 : ℝ)|) ^ (-2 : ℝ) := by
    have htri : |(p.2 : ℝ)| ≤ |x 1 + (p.2 : ℝ)| + |x 1| := by
      have := abs_sub (x 1 + (p.2 : ℝ)) (x 1); simpa using this
    have h1 : 1 + |(p.2 : ℝ)| ≤ (1 + |x 1 + (p.2 : ℝ)|) * (1 + |x 1|) := by
      nlinarith [htri, abs_nonneg (x 1 + (p.2 : ℝ)), abs_nonneg (x 1)]
    have hsq : (1 + |(p.2 : ℝ)|) ^ 2 ≤ (1 + |x 1 + (p.2 : ℝ)|) ^ 2 * (1 + |x 1|) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
    have hp1 : (1 + |x 1 + (p.2 : ℝ)|) ^ (-2 : ℝ) = ((1 + |x 1 + (p.2 : ℝ)|) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    have hp2 : (1 + |(p.2 : ℝ)|) ^ (-2 : ℝ) = ((1 + |(p.2 : ℝ)|) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    rw [hp1, hp2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hstep := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsh (by positivity : (0 : ℝ) ≤ (1 + |(p.1 : ℝ)|) ^ (-2 : ℝ))) hK_nn
  linarith [hstep, show K * ((1 + |(p.1 : ℝ)|) ^ (-2 : ℝ) * ((1 + |x 1|) ^ 2 * (1 + |(p.2 : ℝ)|) ^ (-2 : ℝ))) =
    K * (1 + |x 1|) ^ 2 * ((1 + |(p.1 : ℝ)|) ^ (-2 : ℝ) * (1 + |(p.2 : ℝ)|) ^ (-2 : ℝ)) by ring]

private lemma poisson_Z2_step1 (g : 𝓢(E2, ℂ)) (x : E2) (m0 : ℤ) :
    (∑' n1 : ℤ, mixedTerm g x m0 n1) =
      ∑' m1 : ℤ, (𝓕 g) (WithLp.toLp 2 ![(m0 : ℝ), (m1 : ℝ)]) *
        Complex.exp (2 * Real.pi * Complex.I *
          (⟪x, WithLp.toLp 2 ![(m0 : ℝ), (m1 : ℝ)]⟫_ℝ : ℂ)) := by
  let g_hat_swap : 𝓢(E2, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ swapE2.toContinuousLinearEquiv (𝓕 g)
  let s0 : 𝓢(ℝ, ℂ) := slice0 g_hat_swap (m0 : ℝ)
  have hswap_eq : ∀ a b : ℝ, swapE2 (WithLp.toLp 2 ![b, a]) = WithLp.toLp 2 ![a, b] := fun a b => by
    ext i; fin_cases i <;> rfl
  change (∑' n1 : ℤ, (𝓕⁻ s0) (x 1 + (n1 : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((m0 : ℝ) * x 0 : ℝ))) = _
  rw [tsum_mul_right, SchwartzMap.tsum_eq_tsum_fourier (𝓕⁻ s0) (x 1), ← tsum_mul_right]
  refine tsum_congr fun m1 => ?_
  have hFH : (𝓕 (𝓕⁻ s0)) (m1 : ℝ) = (𝓕 g) (WithLp.toLp 2 ![(m0 : ℝ), (m1 : ℝ)]) := by
    have hinv : (𝓕 (𝓕⁻ s0) : 𝓢(ℝ, ℂ)) = s0 := FourierTransform.fourier_fourierInv_eq s0
    rw [hinv]
    change (𝓕 g) (swapE2 (WithLp.toLp 2 ![(m1 : ℝ), (m0 : ℝ)])) = _
    rw [hswap_eq]
  rw [hFH, AddCircle.fourier_coe_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  have hip : ⟪x, WithLp.toLp 2 ![(m0 : ℝ), (m1 : ℝ)]⟫_ℝ = x 0 * (m0 : ℝ) + x 1 * (m1 : ℝ) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hip]; push_cast; ring

/-- 2D Schwartz Poisson summation on `ℤ²` with arbitrary shift `x : E2`. -/
theorem poisson_Z2_schwartz (g : 𝓢(E2, ℂ)) (x : E2) :
    (∑' n : Fin 2 → ℤ, g (x + WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)])) =
      ∑' m : Fin 2 → ℤ, (𝓕 g) (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]) *
        Complex.exp (2 * Real.pi * Complex.I *
          (⟪x, WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]⟫_ℝ : ℂ)) := by
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let FL : ℤ → ℤ → ℂ := fun n0 n1 => g (x + WithLp.toLp 2 ![(n0 : ℝ), (n1 : ℝ)])
  let FR : ℤ → ℤ → ℂ := fun m0 m1 =>
    (𝓕 g) (WithLp.toLp 2 ![(m0 : ℝ), (m1 : ℝ)]) *
      Complex.exp (2 * Real.pi * Complex.I *
        (⟪x, WithLp.toLp 2 ![(m0 : ℝ), (m1 : ℝ)]⟫_ℝ : ℂ))
  have hsum_L : Summable (Function.uncurry FL) := by
    have h1 := Summable.of_norm (summable_int2_norm_schwartz g x)
    exact (e.symm.summable_iff.mpr h1).congr fun ⟨_, _⟩ => by simp [e, FL]
  have hsum_R : Summable (Function.uncurry FR) := by
    have h1 := summable_int2_norm_schwartz (𝓕 g) 0
    have h2 : Summable fun z : Fin 2 → ℤ =>
        ‖(𝓕 g) (WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ)]) *
          Complex.exp (2 * Real.pi * Complex.I *
            (⟪x, WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ)]⟫_ℝ : ℂ))‖ := by
      refine h1.congr fun z => ?_
      have hexp : 2 * Real.pi * Complex.I * (⟪x, WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ)]⟫_ℝ : ℂ) =
          ((2 * Real.pi * ⟪x, WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ)]⟫_ℝ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [zero_add, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact (e.symm.summable_iff.mpr (Summable.of_norm h2)).congr fun ⟨_, _⟩ => by simp [e, FR]
  have hstep_coord0 : ∀ n1 : ℤ, (∑' n0 : ℤ, FL n0 n1) = ∑' m0 : ℤ, mixedTerm g x m0 n1 := by
    intro n1
    have hp1 := SchwartzMap.tsum_eq_tsum_fourier (slice0 g (x 1 + (n1 : ℝ))) (x 0)
    have hL : (fun n0 : ℤ => FL n0 n1) = fun n0 : ℤ => slice0 g (x 1 + (n1 : ℝ)) (x 0 + (n0 : ℝ)) := by
      funext n0; dsimp [FL]; rw [slice0_apply]; congr 1; ext i; fin_cases i <;> simp
    rw [hL, hp1]
    refine tsum_congr fun m0 => ?_
    dsimp only [mixedTerm]
    rw [fourierInv_slice0_swap_eq g (m0 : ℝ) (x 1 + (n1 : ℝ)), AddCircle.fourier_coe_apply]
    congr 2; push_cast; ring
  have hres : (∑' n : Fin 2 → ℤ, g (x + WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)])) =
      ∑' m : Fin 2 → ℤ, (𝓕 g) (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]) *
        Complex.exp (2 * Real.pi * Complex.I *
          (⟪x, WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]⟫_ℝ : ℂ)) :=
    calc (∑' n : Fin 2 → ℤ, g (x + WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)]))
        = ∑' p : ℤ × ℤ, Function.uncurry FL p :=
            (e.symm.tsum_eq _).symm.trans (tsum_congr fun ⟨_, _⟩ => by simp [e, FL])
      _ = ∑' n0 : ℤ, ∑' n1 : ℤ, FL n0 n1 :=
            hsum_L.tsum_prod' (fun n0 => hsum_L.comp_injective (i := fun n1 => (n0, n1)) (fun _ _ h => (Prod.mk.inj h).2))
      _ = ∑' n1 : ℤ, ∑' n0 : ℤ, FL n0 n1 := tsum_comm_int FL hsum_L
      _ = ∑' n1 : ℤ, ∑' m0 : ℤ, mixedTerm g x m0 n1 := tsum_congr hstep_coord0
      _ = ∑' m0 : ℤ, ∑' n1 : ℤ, mixedTerm g x m0 n1 :=
            (tsum_comm_int (mixedTerm g x) (summable_mixed_poisson g x)).symm
      _ = ∑' m0 : ℤ, ∑' m1 : ℤ, FR m0 m1 := tsum_congr (poisson_Z2_step1 g x)
      _ = ∑' p : ℤ × ℤ, Function.uncurry FR p :=
            (hsum_R.tsum_prod' (fun m0 => hsum_R.comp_injective (i := fun m1 => (m0, m1)) (fun _ _ h => (Prod.mk.inj h).2))).symm
      _ = ∑' m : Fin 2 → ℤ, (𝓕 g) (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]) *
            Complex.exp (2 * Real.pi * Complex.I *
              (⟪x, WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]⟫_ℝ : ℂ)) := by
            rw [← e.symm.tsum_eq]
            exact tsum_congr fun ⟨_, _⟩ => by simp [e, FR]
  exact hres

/-- Linear equivalence sending standard `ℤ²` basis to `b : Frame2`. -/
def frameEquiv2 (b : Frame2) (hdet : det2 b ≠ 0) : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => v 0 • b 0 + v 1 • b 1
      invFun := fun v => WithLp.toLp 2 ![⟪dualFrame2 b 0, v⟫_ℝ, ⟪dualFrame2 b 1, v⟫_ℝ]
      map_add' := fun x y => by simp [add_smul]; abel
      map_smul' := fun c x => by simp [mul_smul, smul_add]
      left_inv := fun v => by
        ext i; fin_cases i <;>
          (simp only [Fin.zero_eta, Fin.mk_one, dualFrame2, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, dotProduct, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one];
           have hdet' : det2 b ≠ 0 := hdet
           field_simp [hdet']; dsimp [det2]; ring)
      right_inv := fun v => by
        ext i; fin_cases i <;>
          (simp only [Fin.zero_eta, Fin.mk_one, dualFrame2, EuclideanSpace.inner_eq_star_dotProduct,
            star_trivial, dotProduct, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one];
           have hdet' : det2 b ≠ 0 := hdet
           field_simp [hdet']; dsimp [det2]; ring) }

private lemma frameEquiv2_apply (b : Frame2) (hdet : det2 b ≠ 0) (v : E2) :
    frameEquiv2 b hdet v = v 0 • b 0 + v 1 • b 1 := rfl

private lemma frameEquiv2_symm_apply (b : Frame2) (hdet : det2 b ≠ 0) (v : E2) :
    (frameEquiv2 b hdet).symm v = WithLp.toLp 2 ![⟪dualFrame2 b 0, v⟫_ℝ, ⟪dualFrame2 b 1, v⟫_ℝ] := rfl

/-- 2D Poisson summation for `𝓕 g` on an arbitrary planar Bravais lattice `Lattice2 b`. -/
theorem poisson_lattice2_fourier (b : Frame2) (hdet : det2 b ≠ 0)
    (g : 𝓢(E2, ℂ)) (x₀ : E2) :
    HasSum (fun n : Fin 2 → ℤ => (𝓕 g) (x₀ + shift2 b n))
      ((((area2 b)⁻¹ : ℝ) : ℂ) * ∑' m : Fin 2 → ℤ,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪shift2 (dualFrame2 b) m, x₀⟫_ℝ : ℂ)) *
          g (shift2 (dualFrame2 b) m)) := by
  let T : E2 ≃L[ℝ] E2 := frameEquiv2 b hdet
  have hT_int : ∀ n : Fin 2 → ℤ, T (WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)]) = shift2 b n := fun n => by
    simp [T, frameEquiv2, shift2]
  -- Pull back `𝓕 g` via `T` with shift `T.symm x₀`
  let φ : 𝓢(E2, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ T (𝓕 g)
  have hφ_apply : ∀ n : Fin 2 → ℤ,
      φ (T.symm x₀ + WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)]) = (𝓕 g) (x₀ + shift2 b n) := fun n => by
    change (𝓕 g) (T (T.symm x₀ + WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)])) = _
    rw [map_add, T.apply_symm_apply, hT_int]
  have hsum_lhs : Summable fun n : Fin 2 → ℤ => (𝓕 g) (x₀ + shift2 b n) := by
    have h1 := Summable.of_norm (summable_int2_norm_schwartz φ (T.symm x₀))
    exact h1.congr hφ_apply
  -- Compute `(𝓕 φ) (m 0, m 1)` via change of variables `y = T u` (Jacobian `|det T| = area2 b`)
  have hdet_T : LinearMap.det (T : E2 →ₗ[ℝ] E2) = det2 b := by
    let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => b j i
    have hconj : (T : E2 →ₗ[ℝ] E2) = e.toLinearMap.comp (M.mulVecLin.comp e.symm.toLinearMap) := by
      ext v i; fin_cases i <;> simp [T, frameEquiv2, e, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hconj, LinearMap.det_conj, Matrix.det_mulVecLin, Matrix.det_fin_two]
    simp [M, det2]; ring
  have hmap_vol : Measure.map T volume = ENNReal.ofReal ((area2 b)⁻¹) • (volume : Measure E2) := by
    ext s hs
    rw [Measure.map_apply T.continuous.measurable hs, smul_apply, smul_eq_mul]
    have hpre : (T : E2 → E2) ⁻¹' s = (T.symm : E2 →ₗ[ℝ] E2) '' s := by
      ext y; constructor
      · intro hy; exact ⟨T y, hy, T.symm_apply_apply y⟩
      · rintro ⟨z, hz, rfl⟩; change T (T.symm z) ∈ s; rwa [T.apply_symm_apply]
    have hdet_inv : LinearMap.det (T.symm : E2 →ₗ[ℝ] E2) = (det2 b)⁻¹ := by
      have hmul : LinearMap.det (T : E2 →ₗ[ℝ] E2) * LinearMap.det (T.symm : E2 →ₗ[ℝ] E2) = 1 := by
        rw [← LinearMap.det_comp]
        have : (T : E2 →ₗ[ℝ] E2).comp (T.symm : E2 →ₗ[ℝ] E2) = LinearMap.id :=
          LinearMap.ext fun x => T.apply_symm_apply x
        rw [this, LinearMap.det_id]
      rw [hdet_T] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
    rw [hpre, Measure.addHaar_image_linearMap volume (T.symm : E2 →ₗ[ℝ] E2) s, hdet_inv, abs_inv, area2]
  have h𝓕φ : ∀ m : Fin 2 → ℤ,
      (𝓕 φ) (WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]) =
        (((area2 b)⁻¹ : ℝ) : ℂ) * g (-shift2 (dualFrame2 b) m) := by
    intro m
    set ξ : E2 := shift2 (dualFrame2 b) m
    have hip_T : ∀ u : E2, ⟪u, WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]⟫_ℝ = ⟪T u, ξ⟫_ℝ := fun u => by
      dsimp only [T]
      rw [frameEquiv2_apply]
      simp only [ξ, shift2, dualFrame2, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdet' : det2 b ≠ 0 := hdet
      field_simp [hdet']; dsimp [det2]; ring
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    let H : E2 → ℂ := fun y =>
      Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • (𝓕 g) y
    have hH_cont : Continuous H := (Continuous.cexp (by fun_prop)).smul (𝓕 g).continuous
    have hchg := integral_map T.continuous.measurable.aemeasurable
      (f := H) (μ := (volume : Measure E2)) hH_cont.aestronglyMeasurable
    have ha_pos : 0 < area2 b := abs_pos.mpr hdet
    rw [hmap_vol, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr ha_pos).le] at hchg
    have hLHS : (∫ u : E2, Complex.exp (((-2 * Real.pi * ⟪u, WithLp.toLp 2 ![(m 0 : ℝ), (m 1 : ℝ)]⟫_ℝ : ℝ) : ℂ) *
        Complex.I) • φ u) = ∫ u : E2, H (T u) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp [H, φ]; rw [hip_T u]
    rw [hLHS, ← hchg, Complex.real_smul]
    congr 1
    -- `∫ y, exp(-2πi ⟪y, ξ⟫) • (𝓕 g) y = (𝓕 (𝓕 g)) ξ = g (-ξ)`!
    have hinv : (𝓕 (𝓕 g)) ξ = g (-ξ) := by
      have h := congrFun (g.continuous.fourierInv_fourier_eq g.integrable
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).integrable)) (-ξ)
      rw [← SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
        ← SchwartzMap.fourier_coe] at h
      exact h
    rw [← hinv, SchwartzMap.fourier_coe, Real.fourier_eq']
  -- Combine via `poisson_Z2_schwartz φ (T.symm x₀)` and reindex `m ↦ -m`
  have hsum_eq :
      (∑' n : Fin 2 → ℤ, (𝓕 g) (x₀ + shift2 b n)) =
        (((area2 b)⁻¹ : ℝ) : ℂ) * ∑' m : Fin 2 → ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * (⟪shift2 (dualFrame2 b) m, x₀⟫_ℝ : ℂ)) *
            g (shift2 (dualFrame2 b) m) := by
    have hp := poisson_Z2_schwartz φ (T.symm x₀)
    simp_rw [hφ_apply, h𝓕φ] at hp
    rw [hp, ← (Equiv.neg (Fin 2 → ℤ)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hshift_neg : shift2 (dualFrame2 b) (-m) = -shift2 (dualFrame2 b) m := by
      simp only [shift2, Pi.neg_apply, Int.cast_neg, neg_smul]; abel
    have hip_eq : ⟪T.symm x₀, WithLp.toLp 2 ![((-m) 0 : ℝ), ((-m) 1 : ℝ)]⟫_ℝ =
        -⟪shift2 (dualFrame2 b) m, x₀⟫_ℝ := by
      dsimp only [T]
      rw [frameEquiv2_symm_apply]
      simp only [shift2, Pi.neg_apply, Int.cast_neg,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left, inner_smul_left,
        conj_trivial]
      ring
    simp only [Equiv.neg_apply, hshift_neg, neg_neg, hip_eq]
    have hexp : 2 * Real.pi * Complex.I * ((-⟪shift2 (dualFrame2 b) m, x₀⟫_ℝ : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * (⟪shift2 (dualFrame2 b) m, x₀⟫_ℝ : ℂ) := by
      push_cast; ring
    rw [hexp]; ring
  rw [← hsum_eq]
  exact hsum_lhs.hasSum

/-- Compactly supported product of two smooth compactly supported 2D functions as a 4D Schwartz function. -/
def schwartzProdCompact (φ ψ : 𝓢(E2, ℂ))
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun v : E4 => φ (projH v) * ψ (projT v))
    (by
      obtain ⟨r₁, hr₁⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : E2)
      obtain ⟨r₂, hr₂⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : E2)
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (max 0 r₁ + max 0 r₂)) ?_
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      have htri : ‖v‖ ≤ ‖projH v‖ + ‖projT v‖ := by
        have hsq : ‖v‖ ^ 2 = ‖projH v‖ ^ 2 + ‖projT v‖ ^ 2 := by
          simp [projH, projT, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
            Real.norm_eq_abs, sq_abs]; ring
        nlinarith [hsq, norm_nonneg v, norm_nonneg (projH v), norm_nonneg (projT v)]
      by_cases h1 : max 0 r₁ < ‖projH v‖
      · have hnot : projH v ∉ tsupport φ := fun hm => by
          have := Metric.mem_closedBall.mp (hr₁ hm)
          rw [dist_zero_right] at this
          linarith [le_max_right (0 : ℝ) r₁]
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      · push Not at h1
        have h2 : max 0 r₂ < ‖projT v‖ := by linarith
        have hnot : projT v ∉ tsupport ψ := fun hm => by
          have := Metric.mem_closedBall.mp (hr₂ hm)
          rw [dist_zero_right] at this
          linarith [le_max_right (0 : ℝ) r₂]
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero])
    (by
      let pH : E4 →L[ℝ] E2 :=
        { toLinearMap :=
            { toFun := projH
              map_add' := fun a b => by ext i; fin_cases i <;> simp [projH]
              map_smul' := fun c a => by ext i; fin_cases i <;> simp [projH] }
          cont := by unfold projH; fun_prop }
      let pT : E4 →L[ℝ] E2 :=
        { toLinearMap :=
            { toFun := projT
              map_add' := fun a b => by ext i; fin_cases i <;> simp [projT]
              map_smul' := fun c a => by ext i; fin_cases i <;> simp [projT] }
          cont := by unfold projT; fun_prop }
      exact (φ.smooth'.comp pH.contDiff).mul (ψ.smooth'.comp pT.contDiff))

theorem schwartzProdCompact_apply (φ ψ : 𝓢(E2, ℂ))
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) (x y : E2) :
    schwartzProdCompact φ ψ hφ hψ (embed4 x y) = φ x * ψ y := by
  change φ (projH (embed4 x y)) * ψ (projT (embed4 x y)) = φ x * ψ y
  have h1 : projH (embed4 x y) = x := by ext i; fin_cases i <;> rfl
  have h2 : projT (embed4 x y) = y := by ext i; fin_cases i <;> rfl
  rw [h1, h2]

theorem schwartzProdCompact_hasCompactSupport (φ ψ : 𝓢(E2, ℂ))
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (schwartzProdCompact φ ψ hφ hψ) := by
  obtain ⟨r₁, hr₁⟩ := hφ.isCompact.isBounded.subset_closedBall (0 : E2)
  obtain ⟨r₂, hr₂⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : E2)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (max 0 r₁ + max 0 r₂)) ?_
  intro v hv
  change φ (projH v) * ψ (projT v) = 0
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have htri : ‖v‖ ≤ ‖projH v‖ + ‖projT v‖ := by
    have hsq : ‖v‖ ^ 2 = ‖projH v‖ ^ 2 + ‖projT v‖ ^ 2 := by
      simp [projH, projT, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]; ring
    nlinarith [hsq, norm_nonneg v, norm_nonneg (projH v), norm_nonneg (projT v)]
  by_cases h1 : max 0 r₁ < ‖projH v‖
  · have hnot : projH v ∉ tsupport φ := fun hm => by
      have := Metric.mem_closedBall.mp (hr₁ hm)
      rw [dist_zero_right] at this
      linarith [le_max_right (0 : ℝ) r₁]
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
  · push Not at h1
    have h2 : max 0 r₂ < ‖projT v‖ := by linarith
    have hnot : projT v ∉ tsupport ψ := fun hm => by
      have := Metric.mem_closedBall.mp (hr₂ hm)
      rw [dist_zero_right] at this
      linarith [le_max_right (0 : ℝ) r₂]
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

/-- Linear isometry equivalence `E4 ≃ₗᵢ[ℝ] WithLp 2 (E2 × E2)`. -/
def splitE4 : E4 ≃ₗᵢ[ℝ] WithLp 2 (E2 × E2) where
  toLinearEquiv :=
    { toFun := fun z => WithLp.toLp 2 (projH z, projT z)
      invFun := fun p => embed4 (WithLp.ofLp p).1 (WithLp.ofLp p).2
      map_add' := fun x y => by
        apply WithLp.ofLp_injective; ext i <;> fin_cases i <;> simp [projH, projT]
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective; ext i <;> fin_cases i <;> simp [projH, projT]
      left_inv := fun z => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by
        apply WithLp.ofLp_injective; ext i <;> fin_cases i <;> rfl }
  norm_map' := fun z => by
    change ‖WithLp.toLp 2 (projH z, projT z)‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 (projH z, projT z)‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [projH, projT, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]; ring
    nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (projH z, projT z)), norm_nonneg z]

/-- 4D Fourier transform of a product Schwartz function factors as the product of 2D transforms. -/
theorem fourier_schwartzProdCompact (φ ψ : 𝓢(E2, ℂ))
    (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ) (u v : E2) :
    (𝓕 (schwartzProdCompact φ ψ hφ hψ)) (embed4 u v) = (𝓕 φ) u * (𝓕 ψ) v := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
  let e : E4 ≃ᵐ E2 × E2 :=
    splitE4.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (E2 × E2)).symm
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp (U := E2) (V := E2)).comp splitE4.measurePreserving
  let f1 : E2 → ℂ := fun x =>
    Complex.exp (((-2 * Real.pi * ⟪x, u⟫_ℝ : ℝ) : ℂ) * Complex.I) * φ x
  let f2 : E2 → ℂ := fun y =>
    Complex.exp (((-2 * Real.pi * ⟪y, v⟫_ℝ : ℝ) : ℂ) * Complex.I) * ψ y
  have hFeq : ∀ z : E4,
      Complex.exp (((-2 * Real.pi * ⟪z, embed4 u v⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        schwartzProdCompact φ ψ hφ hψ z = f1 (e z).1 * f2 (e z).2 := fun z => by
    change Complex.exp (((-2 * Real.pi * ⟪z, embed4 u v⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (φ (projH z) * ψ (projT z)) = _
    have hip : ⟪z, embed4 u v⟫_ℝ = ⟪projH z, u⟫_ℝ + ⟪projT z, v⟫_ℝ := by
      simp [embed4, projH, projT, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_two]; ring
    have hez : e z = (projH z, projT z) := rfl
    rw [hez]
    dsimp only [f1, f2]
    rw [hip, smul_eq_mul]
    have hexp : ((-2 * Real.pi * (⟪projH z, u⟫_ℝ + ⟪projT z, v⟫_ℝ) : ℝ) : ℂ) * Complex.I =
        ((-2 * Real.pi * ⟪projH z, u⟫_ℝ : ℝ) : ℂ) * Complex.I +
        ((-2 * Real.pi * ⟪projT z, v⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_add]; ring
  simp_rw [hFeq]
  rw [hmp.integral_comp e.measurableEmbedding (fun p : E2 × E2 => f1 p.1 * f2 p.2)]
  have hprod := integral_prod_mul f1 f2 (μ := (volume : Measure E2)) (ν := (volume : Measure E2))
  simpa [f1, f2, smul_eq_mul] using hprod

/-- Pullback of a 4D Schwartz function by a linear isometry equivalence preserves Fourier transform. -/
def schwartzCompIsom4 (O : E4 ≃ₗᵢ[ℝ] E4) (f : 𝓢(E4, ℂ)) : 𝓢(E4, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv f

theorem fourier_schwartzCompIsom4 (O : E4 ≃ₗᵢ[ℝ] E4) (f : 𝓢(E4, ℂ)) (x : E4) :
    (𝓕 (schwartzCompIsom4 O f)) (O.symm x) = (𝓕 f) x := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hmp : MeasurePreserving O volume volume := O.measurePreserving
  let H : E4 → ℂ := fun y =>
    Complex.exp (((-2 * Real.pi * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • f y
  have hHeq : ∀ y : E4,
      Complex.exp (((-2 * Real.pi * ⟪y, O.symm x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        schwartzCompIsom4 O f y = H (O y) := fun y => by
    dsimp [H, schwartzCompIsom4]
    have hip : ⟪y, O.symm x⟫_ℝ = ⟪O y, x⟫_ℝ := by
      have := O.inner_map_map y (O.symm x)
      rw [O.apply_symm_apply] at this; exact this.symm
    rw [hip]
  simp_rw [hHeq]
  exact hmp.integral_comp O.toHomeomorph.toMeasurableEquiv.measurableEmbedding H

/-- Smooth real bump function `ψ : 𝓢(E2, ℂ)` supported in `Metric.ball 0 r` with `ψ 0 = 1`,
values in `[0, 1]`, and `ψ x = 1` on `Metric.closedBall 0 (r / 2)`. -/
theorem exists_smooth_bump_E2 {r : ℝ} (hr : 0 < r) :
    ∃ ψ : 𝓢(E2, ℂ), HasCompactSupport ψ ∧ tsupport ψ ⊆ Metric.ball (0 : E2) r ∧
      ψ 0 = 1 ∧ (∀ x, ‖x‖ ≤ r / 2 → ψ x = 1) ∧
      (∀ x, (ψ x).im = 0 ∧ 0 ≤ (ψ x).re ∧ (ψ x).re ≤ 1) := by
  let B : ContDiffBump (0 : E2) := ⟨r / 2, (3 / 4) * r, by linarith, by linarith⟩
  let ψ : 𝓢(E2, ℂ) :=
    (B.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp B.contDiff)
  have hψ_coe : (ψ : E2 → ℂ) = Complex.ofReal ∘ (B : E2 → ℝ) := rfl
  refine ⟨ψ, by rw [HasCompactSupport, hψ_coe]; exact B.hasCompactSupport.comp_left Complex.ofReal_zero,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hψ_coe] at hx
    have h1 : x ∈ tsupport (B : E2 → ℝ) :=
      tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) Complex.ofReal_zero (B : E2 → ℝ) hx
    rw [B.tsupport_eq] at h1
    have hnorm : ‖x‖ ≤ (3 / 4) * r := by
      have := Metric.mem_closedBall.mp h1
      simpa [B, dist_zero_right] using this
    rw [Metric.mem_ball, dist_zero_right]; linarith
  · change ((B 0 : ℝ) : ℂ) = 1
    rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [B]; linarith))]; simp
  · intro x hx
    change ((B x : ℝ) : ℂ) = 1
    rw [B.one_of_mem_closedBall (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hx)]; simp
  · intro x
    change ((B x : ℝ) : ℂ).im = 0 ∧ 0 ≤ ((B x : ℝ) : ℂ).re ∧ ((B x : ℝ) : ℂ).re ≤ 1
    exact ⟨Complex.ofReal_im _, B.nonneg, B.le_one⟩

/-- Modulated autocorrelation of a real-valued compactly supported 2D Schwartz function:
given `g : 𝓢(E2, ℂ)` with `g x = (B x : ℂ)` supported in `closedBall 0 r` and any `p₁ : E2`,
builds `h₁ : 𝓢(E2, ℂ)` supported in `closedBall 0 (2 * r)` with `(𝓕 h₁) y = ‖(𝓕 g)(y - p₁)‖²`
and `h₁ 0 = ∫ η, (B η)²`. -/
theorem exists_modulated_autocorr_E2 (B : E2 → ℝ) (hB_supp : HasCompactSupport B)
    (hB_smooth : ContDiff ℝ ∞ B) {r : ℝ} (_hr : 0 < r)
    (hB_ball : tsupport B ⊆ Metric.closedBall (0 : E2) r) (p₁ : E2) :
    let g : 𝓢(E2, ℂ) :=
      (hB_supp.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp hB_smooth)
    ∃ h₁ : 𝓢(E2, ℂ),
      HasCompactSupport h₁ ∧
      tsupport h₁ ⊆ Metric.closedBall (0 : E2) (2 * r) ∧
      (∀ y : E2, (𝓕 h₁) y = ((‖(𝓕 g) (y - p₁)‖ ^ 2 : ℝ) : ℂ)) ∧
      h₁ 0 = ((∫ η : E2, (B η) ^ 2 : ℝ) : ℂ) := by
  intro g
  have hg_coe : ∀ x : E2, g x = ((B x : ℝ) : ℂ) := fun _ => rfl
  let g_neg : 𝓢(E2, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (𝓕 g)
  have hstar_Fg : ∀ y : E2, (𝓕 g) (-y) = starRingEnd ℂ ((𝓕 g) y) := fun y => by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, map_mul, hg_coe, Complex.conj_ofReal,
      ← Complex.exp_conj]
    congr 2
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
    push_cast; ring
  let q : 𝓢(E2, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) (𝓕 g) g_neg
  have hq_apply : ∀ y : E2, q y = ((‖(𝓕 g) y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    change (𝓕 g) y * (𝓕 g) (-y) = _
    rw [hstar_Fg y, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let q₁ : 𝓢(E2, ℂ) := SchwartzMap.compSubConstCLM ℂ p₁ q
  have hq₁_apply : ∀ y : E2, q₁ y = ((‖(𝓕 g) (y - p₁)‖ ^ 2 : ℝ) : ℂ) := fun y => by
    change q (y - p₁) = _; exact hq_apply (y - p₁)
  let h₁ : 𝓢(E2, ℂ) := 𝓕⁻ q₁
  have hFh₁ : ∀ y : E2, (𝓕 h₁) y = ((‖(𝓕 g) (y - p₁)‖ ^ 2 : ℝ) : ℂ) := fun y => by
    dsimp [h₁]
    rw [FourierTransform.fourier_fourierInv_eq]
    exact hq₁_apply y
  let convB : E2 → ℂ := fun ξ => ((∫ η : E2, B (ξ + η) * B η : ℝ) : ℂ)
  have hconvB_cont : Continuous convB := by
    have hB_cont : Continuous B := hB_smooth.continuous
    have hB_bdd : ∃ M : ℝ, ∀ x : E2, |B x| ≤ M := by
      obtain ⟨M, hM⟩ := hB_supp.isCompact.exists_bound_of_continuousOn hB_cont.continuousOn
      refine ⟨max 0 M, fun x => ?_⟩
      by_cases hx : x ∈ tsupport B
      · exact le_trans (by simpa [Real.norm_eq_abs] using hM x hx) (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; exact le_max_left _ _
    obtain ⟨M, hM⟩ := hB_bdd
    have hint_dom : Integrable (fun η : E2 => M * |B η|) volume :=
      (hB_cont.integrable_of_hasCompactSupport hB_supp).norm.const_mul M
    have hcont_real : Continuous (fun ξ : E2 => ∫ η : E2, B (ξ + η) * B η) := by
      refine continuous_of_dominated (bound := fun η : E2 => M * |B η|)
        (fun ξ => (hB_cont.comp (continuous_const.add continuous_id) |>.mul hB_cont).aestronglyMeasurable)
        (fun ξ => Filter.Eventually.of_forall fun η => ?_) hint_dom
        (Filter.Eventually.of_forall fun η => (hB_cont.comp (continuous_id.add continuous_const)).mul continuous_const)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    exact Complex.continuous_ofReal.comp hcont_real
  have hconvB_supp : ∀ ξ : E2, 2 * r < ‖ξ‖ → convB ξ = 0 := by
    intro ξ hξ
    dsimp [convB]
    have hzero : ∀ η : E2, B (ξ + η) * B η = 0 := by
      intro η
      by_cases hη : r < ‖η‖
      · have hnot : η ∉ tsupport B := fun hm => by
          have := Metric.mem_closedBall.mp (hB_ball hm)
          rw [dist_zero_right] at this; linarith
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      · push Not at hη
        have hsum : r < ‖ξ + η‖ := by
          have := norm_sub_le (ξ + η) η
          simp only [add_sub_cancel_right] at this; linarith
        have hnot : ξ + η ∉ tsupport B := fun hm => by
          have := Metric.mem_closedBall.mp (hB_ball hm)
          rw [dist_zero_right] at this; linarith
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    simp_rw [hzero]
    rw [integral_zero, Complex.ofReal_zero]
  have hconvB_cs : HasCompactSupport convB :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E2) (2 * r)) fun ξ hξ =>
      hconvB_supp ξ (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ)
  have hconvB_int : Integrable convB volume := hconvB_cont.integrable_of_hasCompactSupport hconvB_cs
  have hF_convB : 𝓕 convB = (q : E2 → ℂ) := by
    funext y
    rw [Real.fourier_eq']
    have h1 : (∫ ξ : E2, Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • convB ξ) =
        ∫ ξ : E2, ∫ η : E2,
          Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
            ((B (ξ + η) : ℝ) : ℂ) * ((B η : ℝ) : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp [convB]
      have hint_ξ : Integrable (fun η : E2 => B (ξ + η) * B η) volume :=
        ((hB_smooth.continuous.comp (continuous_const.add continuous_id)).mul
          hB_smooth.continuous).integrable_of_hasCompactSupport hB_supp.mul_left
      have hc_int : ((∫ η : E2, B (ξ + η) * B η : ℝ) : ℂ) =
          ∫ η : E2, ((B (ξ + η) * B η : ℝ) : ℂ) := by
        simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hint_ξ).symm
      rw [hc_int, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      push_cast; ring
    rw [h1]
    let K : E2 × E2 → ℂ := fun p =>
      Complex.exp (((-2 * Real.pi * ⟪p.1, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        ((B (p.1 + p.2) : ℝ) : ℂ) * ((B p.2 : ℝ) : ℂ)
    have hK_int : Integrable K (volume.prod volume) := by
      have hK_cont : Continuous K :=
        ((Continuous.cexp (by fun_prop)).mul
          (Complex.continuous_ofReal.comp (hB_smooth.continuous.comp (continuous_fst.add continuous_snd)))).mul
          (Complex.continuous_ofReal.comp (hB_smooth.continuous.comp continuous_snd))
      have hK_supp : HasCompactSupport K := by
        refine HasCompactSupport.intro
          ((isCompact_closedBall (0 : E2) (2 * r)).prod (isCompact_closedBall (0 : E2) r)) ?_
        rintro ⟨ξ, η⟩ hmem
        dsimp [K]
        by_cases hη : r < ‖η‖
        · have hnot : η ∉ tsupport B := fun hm => by
            have := Metric.mem_closedBall.mp (hB_ball hm); rw [dist_zero_right] at this; linarith
          rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, mul_zero]
        · push Not at hη
          have hξ : 2 * r < ‖ξ‖ := by
            by_contra hle; push Not at hle
            exact hmem ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
              by simpa [Metric.mem_closedBall, dist_zero_right] using hη⟩
          have hsum : r < ‖ξ + η‖ := by
            have := norm_sub_le (ξ + η) η; simp only [add_sub_cancel_right] at this; linarith
          have hnot : ξ + η ∉ tsupport B := fun hm => by
            have := Metric.mem_closedBall.mp (hB_ball hm); rw [dist_zero_right] at this; linarith
          rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, mul_zero, zero_mul]
      exact hK_cont.integrable_of_hasCompactSupport hK_supp
    rw [integral_integral_swap hK_int]
    have hinner : ∀ η : E2,
        (∫ ξ : E2, Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((B (ξ + η) : ℝ) : ℂ) * ((B η : ℝ) : ℂ)) =
        (Complex.exp (((-2 * Real.pi * ⟪η, -y⟫_ℝ : ℝ) : ℂ) * Complex.I) * ((B η : ℝ) : ℂ)) *
          (𝓕 g) y := by
      intro η
      have hshift := integral_add_right_eq_self (μ := (volume : Measure E2))
        (fun u : E2 => Complex.exp (((-2 * Real.pi * ⟪u - η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((B u : ℝ) : ℂ) * ((B η : ℝ) : ℂ)) η
      have hrew : (fun ξ : E2 => Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((B (ξ + η) : ℝ) : ℂ) * ((B η : ℝ) : ℂ)) =
          fun ξ : E2 => Complex.exp (((-2 * Real.pi * ⟪ξ + η - η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          ((B (ξ + η) : ℝ) : ℂ) * ((B η : ℝ) : ℂ) := by
        funext ξ; rw [add_sub_cancel_right]
      rw [hrew, hshift, SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [smul_eq_mul, hg_coe, inner_sub_left, inner_neg_right]
      have hexp : ((-2 * Real.pi * (⟪u, y⟫_ℝ - ⟪η, y⟫_ℝ) : ℝ) : ℂ) * Complex.I =
          ((-2 * Real.pi * -⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I +
          ((-2 * Real.pi * ⟪u, y⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_add]; ring
    simp_rw [hinner]
    rw [integral_mul_const]
    have hFg_neg : (∫ η : E2, Complex.exp (((-2 * Real.pi * ⟪η, -y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
        ((B η : ℝ) : ℂ)) = (𝓕 g) (-y) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      dsimp only; rw [smul_eq_mul, hg_coe]
    rw [hFg_neg, hstar_Fg y, hq_apply y, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hh₁_eq : ∀ ξ : E2,
      h₁ ξ = Complex.exp (2 * Real.pi * Complex.I * (⟪p₁, ξ⟫_ℝ : ℂ)) * convB ξ := by
    intro ξ
    have hinv_q : (𝓕⁻ q) ξ = convB ξ := by
      have h := congrFun (hconvB_cont.fourierInv_fourier_eq hconvB_int (by rw [hF_convB]; exact q.integrable)) ξ
      rw [hF_convB] at h
      rw [SchwartzMap.fourierInv_coe]; exact h
    dsimp [h₁]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← hinv_q,
      SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hshift := integral_sub_right_eq_self (μ := (volume : Measure E2))
      (fun u : E2 => Complex.exp (((2 * Real.pi * ⟪u + p₁, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • q u) p₁
    have hrew : (fun y : E2 => Complex.exp (((2 * Real.pi * ⟪y, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • q₁ y) =
        fun y : E2 => Complex.exp (((2 * Real.pi * ⟪y - p₁ + p₁, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) • q (y - p₁) := by
      funext y; rw [sub_add_cancel]; rfl
    rw [hrew, hshift, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, inner_add_left, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hh₁_supp : ∀ ξ : E2, 2 * r < ‖ξ‖ → h₁ ξ = 0 := fun ξ hξ => by
    rw [hh₁_eq ξ, hconvB_supp ξ hξ, mul_zero]
  refine ⟨h₁, HasCompactSupport.intro (isCompact_closedBall (0 : E2) (2 * r)) fun ξ hξ =>
      hh₁_supp ξ (by simpa [Metric.mem_closedBall, dist_zero_right] using hξ),
    ?_, hFh₁, ?_⟩
  · refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    exact hξ (hh₁_supp ξ hgt)
  · rw [hh₁_eq 0]
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, convB, zero_add]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)

end Layers.ImportedZ.Poisson2D
