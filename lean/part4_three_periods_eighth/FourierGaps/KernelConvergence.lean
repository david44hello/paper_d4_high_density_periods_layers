-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LimitJets
import all D4GaussianOptimality.Proofs.AppendixQ_Kernel

/-!
# Schwartz convergence of the auxiliary interaction
Version 1.00. Retaining the inverse factor in the outer-shell estimate
from Appendix Q gives convergence in every Schwartz seminorm.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology Classical

theorem tail_seminorm_decay (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (hT : 1 ≤ T),
      SchwartzMap.seminorm ℝ k n (hInfSchwartz T (lt_of_lt_of_le zero_lt_one hT)) ≤ C * T⁻¹ := by
  have htg_chi : Function.HasTemperateGrowth (fun ξ : E4 => chiInf (‖ξ‖ ^ 2)) :=
    hasTemperateGrowth_chiInf_norm_sq
  obtain ⟨k_c, C_c, hCc, hchi_b⟩ := htg_chi.norm_iteratedFDeriv_le_uniform n
  have hgauss : ∀ i : ℕ, ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ ξ : E4,
      ‖iteratedFDeriv ℝ i (fun x : E4 => Real.exp (-T * ‖x‖ ^ 2)) ξ‖ ≤
        C * T ^ i * (1 + ‖ξ‖) ^ d * Real.exp (-T * ‖ξ‖ ^ 2) := by
    intro i
    obtain ⟨d, C, hC, hb⟩ := exists_norm_iteratedFDeriv_gaussian_bound i
    refine ⟨d, C, hC, fun T hT ξ => ?_⟩
    have hmax : max 1 T = T := max_eq_right hT
    simpa [hmax] using hb T (by linarith) ξ
  choose dg Cg hCg hgb using hgauss
  let dMax : ℕ := (Finset.range (n + 1)).sup dg
  let CgMax : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C_c * Cg (n - i)
  have hCgMax : 0 ≤ CgMax := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCc) (hCg (n - i))
  obtain ⟨B_T, hBT, hBT_b⟩ := exists_bound_pow_mul_exp_linear (c := 1 / 8) (by norm_num) n
  obtain ⟨B_x, hBx, hBx_b⟩ := exists_bound_one_add_norm_pow_mul_exp (c := 1 / 4) (by norm_num)
    (k + k_c + dMax)
  refine ⟨CgMax * B_T * B_x, by positivity, fun T hT => ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun ξ => ?_
  have hreal_fn : (hInfSchwartz T hTpos : E4 → ℂ) =
      Complex.ofRealLI ∘ fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) := by
    ext x
    rw [hInfSchwartz_apply T hTpos x]
    simp only [Function.comp_apply, Complex.ofRealLI_apply, hInf]
    congr 1
    have hexp : Real.exp T * Real.exp (-T * ‖x‖ ^ 2) = Real.exp (T * (1 - ‖x‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc chiInf (‖x‖ ^ 2) * (Real.exp (T * (1 - ‖x‖ ^ 2)) / T)
        = chiInf (‖x‖ ^ 2) * ((Real.exp T * Real.exp (-T * ‖x‖ ^ 2)) / T) := by rw [hexp]
      _ = Real.exp T / T * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) := by ring
  have hnorm_ofReal : ‖iteratedFDeriv ℝ n (hInfSchwartz T hTpos : E4 → ℂ) ξ‖ =
      ‖iteratedFDeriv ℝ n (fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2))) ξ‖ := by
    rw [hreal_fn]
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2))) :=
      contDiff_const.mul (htg_chi.1.mul (gaussianSchwartzReal T hTpos).smooth')
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hsm.contDiffAt (mod_cast le_top)
  rw [hnorm_ofReal]
  by_cases hsmall : ‖ξ‖ ^ 2 < 3 / 2
  · have hev : Filter.EventuallyEq (𝓝 ξ)
        (fun x : E4 => (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)))
        (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {x : E4 | ‖x‖ ^ 2 < 3 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      refine Filter.eventually_of_mem (hopen.mem_nhds hsmall) fun x hx => ?_
      have h0 : chiInf (‖x‖ ^ 2) = 0 := by
        apply chiInf_zero_of_abs_le
        rw [abs_of_nonneg (sq_nonneg _)]; exact le_of_lt hx
      simp [h0]
    have hzero : iteratedFDeriv ℝ n (fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2))) ξ = 0 := by
      have h1 := (Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds
      rw [h1]; simp
    rw [hzero, norm_zero, mul_zero]
    positivity
  · push Not at hsmall
    have hconst_pull : ‖iteratedFDeriv ℝ n (fun x : E4 =>
        (Real.exp T / T) * (chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2))) ξ‖ =
        (Real.exp T / T) * ‖iteratedFDeriv ℝ n (fun x : E4 =>
          chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ‖ := by
      have hsm : ContDiffAt ℝ n (fun x : E4 => chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ :=
        ((htg_chi.1.mul (gaussianSchwartzReal T hTpos).smooth').of_le (mod_cast le_top)).contDiffAt
      change ‖iteratedFDeriv ℝ n ((Real.exp T / T) • fun x : E4 =>
          chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ‖ = _
      rw [iteratedFDeriv_const_smul_apply hsm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [hconst_pull]
    have hleib := norm_iteratedFDeriv_mul_le (n := n)
      (htg_chi.1.of_le (mod_cast le_top))
      ((gaussianSchwartzReal T hTpos).smooth'.of_le (mod_cast le_top)) ξ le_rfl
    have hsum_le : ‖iteratedFDeriv ℝ n (fun x : E4 =>
        chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ‖ ≤
        CgMax * T ^ n * (1 + ‖ξ‖) ^ (k_c + dMax) * Real.exp (-T * ‖ξ‖ ^ 2) := by
      refine hleib.trans ?_
      calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun x : E4 => chiInf (‖x‖ ^ 2)) ξ‖ *
            ‖iteratedFDeriv ℝ (n - i) (fun x : E4 => Real.exp (-T * ‖x‖ ^ 2)) ξ‖
          ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (C_c * (1 + ‖ξ‖) ^ k_c) *
            (Cg (n - i) * T ^ (n - i) * (1 + ‖ξ‖) ^ dg (n - i) * Real.exp (-T * ‖ξ‖ ^ 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            gcongr
            · exact hchi_b i hin ξ
            · exact hgb (n - i) T hT ξ
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C_c * Cg (n - i) *
            (T ^ n * (1 + ‖ξ‖) ^ (k_c + dMax) * Real.exp (-T * ‖ξ‖ ^ 2)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hTpow : T ^ (n - i) ≤ T ^ n := pow_le_pow_right₀ hT (Nat.sub_le n i)
            have hd_le : dg (n - i) ≤ dMax :=
              Finset.le_sup (f := dg) (Finset.mem_range.mpr (by omega))
            have hxpow : (1 + ‖ξ‖) ^ dg (n - i) ≤ (1 + ‖ξ‖) ^ dMax :=
              pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hd_le
            have hstep : (n.choose i : ℝ) * (C_c * (1 + ‖ξ‖) ^ k_c) *
                (Cg (n - i) * T ^ (n - i) * (1 + ‖ξ‖) ^ dg (n - i) * Real.exp (-T * ‖ξ‖ ^ 2)) =
                (n.choose i : ℝ) * C_c * Cg (n - i) *
                (T ^ (n - i) * ((1 + ‖ξ‖) ^ k_c * (1 + ‖ξ‖) ^ dg (n - i)) * Real.exp (-T * ‖ξ‖ ^ 2)) := by ring
            rw [hstep, pow_add]
            have hnn_c : 0 ≤ (n.choose i : ℝ) * C_c * Cg (n - i) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCc) (hCg (n - i))
            gcongr
        _ = CgMax * T ^ n * (1 + ‖ξ‖) ^ (k_c + dMax) * Real.exp (-T * ‖ξ‖ ^ 2) := by
            rw [← Finset.sum_mul]; dsimp [CgMax]; ring
    have hexp_split : Real.exp T * Real.exp (-T * ‖ξ‖ ^ 2) ≤
        Real.exp (-(1 / 8 : ℝ) * T) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hnorm_k : ‖ξ‖ ^ k ≤ (1 + ‖ξ‖) ^ k := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) k
    calc ‖ξ‖ ^ k * ((Real.exp T / T) * ‖iteratedFDeriv ℝ n (fun x : E4 =>
          chiInf (‖x‖ ^ 2) * Real.exp (-T * ‖x‖ ^ 2)) ξ‖)
        ≤ (1 + ‖ξ‖) ^ k * ((Real.exp T / T) *
            (CgMax * T ^ n * (1 + ‖ξ‖) ^ (k_c + dMax) * Real.exp (-T * ‖ξ‖ ^ 2))) := by
          gcongr
      _ = CgMax * (1 / T) * (T ^ n * (Real.exp T * Real.exp (-T * ‖ξ‖ ^ 2))) *
            (1 + ‖ξ‖) ^ (k + k_c + dMax) := by
          rw [pow_add, pow_add]; ring
      _ ≤ CgMax * (1 / T) * (T ^ n * (Real.exp (-(1 / 8 : ℝ) * T) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2))) *
            (1 + ‖ξ‖) ^ (k + k_c + dMax) := by
          gcongr
      _ = CgMax * (1 / T) * (T ^ n * Real.exp (-(1 / 8 : ℝ) * T)) *
            ((1 + ‖ξ‖) ^ (k + k_c + dMax) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2)) := by ring
      _ ≤ CgMax * (1 / T) * B_T * B_x := by
          gcongr
          · exact hBT_b T hTpos.le
          · exact hBx_b ξ
      _ = CgMax * B_T * B_x * T⁻¹ := by ring

theorem outer_tendsto_zero :
    Tendsto (fun T : ℝ => hInfSchwartz (max T 1)
      (zero_lt_one.trans_le (le_max_right T 1))) atTop (𝓝 0) := by
  apply ((schwartz_withSeminorms ℝ E4 ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε hε
  obtain ⟨C,_,hC⟩ := tail_seminorm_decay k n
  have h : Tendsto (fun T : ℝ => C * T⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℝ), h.eventually (gt_mem_nhds hε)] with T hT hsmall
  rw [sub_zero]
  exact (hC _ (le_max_right T 1)).trans_lt (by rwa [max_eq_left hT])

def limitingProfile : 𝓢(E4, ℂ) := phiB_schwartz + (M_aux : ℂ) • phiC_schwartz

theorem profile_convergence :
    Tendsto (fun T : ℝ => hAuxSchwartz (max T 1)
      (zero_lt_one.trans_le (le_max_right T 1))) atTop (𝓝 limitingProfile) := by
  have ht : Tendsto (fun T : ℝ => max T 1) atTop atTop :=
    tendsto_atTop_mono (fun T => le_max_left T 1) tendsto_id
  have hi : Tendsto (fun T : ℝ => (((max T 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hz := (Complex.continuous_ofReal.tendsto 0).comp ht.inv_tendsto_atTop
    rw [Complex.ofReal_zero] at hz
    exact hz.congr (fun _ => rfl)
  have ha := hi.smul (tendsto_const_nhds (x := phiA_schwartz))
  have hb := ha.add (tendsto_const_nhds (x := phiB_schwartz))
  have hc := (hb.add outer_tendsto_zero).add
    (tendsto_const_nhds (x := (M_aux : ℂ) • phiC_schwartz))
  simpa only [zero_smul, zero_add, add_zero, hAuxSchwartz, limitingProfile] using hc

def limitingKernel : 𝓢(E4, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (𝓕⁻ limitingProfile)

/-- The actual signed kernels of the estimate converge in Schwartz space.
The maximum only extends the family to all real parameter values. -/
theorem kernel_convergence :
    Tendsto (fun T : ℝ => fStarSchwartzReal (max T 1)
      (zero_lt_one.trans_le (le_max_right T 1))) atTop (𝓝 limitingKernel) := by
  have hf : Continuous (𝓕⁻ : 𝓢(E4, ℂ) → 𝓢(E4, ℂ)) := continuous_fourierInv
  have h := (hf.tendsto limitingProfile).comp profile_convergence
  exact ((SchwartzMap.postcompCLM (E := E4) Complex.reCLM).continuous.tendsto _).comp h

/-- Both inequalities with the same positive constant for the limiting kernel. -/
theorem limiting_inequalities :
    0 < (M_aux - 12) / 2 ∧
    ∃ c : ℝ, 0 < c ∧
      (∀ A : Mat4,
        (∑' v : checkerGroup, limitFirstJet limitingKernel A v) +
          (M_aux - 12) / 2 * A.trace = 0 ∧
        c * frobNorm (symPart A) ^ 2 ≤
          (∑' v : D4Nonzero,
            (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 limitingKernel v.val
              ![A.toEuclideanLin v.val, A.toEuclideanLin v.val]) +
            (M_aux - 12) / 2 * e₂ ℝ (fun i j => A i j)) ∧
      (∀ χ : E4 → ℂ,
        (∀ x ∈ D4, ‖χ x‖ = 1) →
        (∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y) →
        ∀ z u : E4,
          c * (∑ r ∈ d4Shell 1,
            ‖χ r - 1‖ ^ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2)) ≤
          ∑' v : D4Nonzero, limitCharacterHessian limitingKernel χ z u v.val) :=
  limit_jets limitingKernel kernel_convergence

end FourierGaps
