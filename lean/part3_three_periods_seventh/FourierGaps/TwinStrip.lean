-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwinGrowth
public import FourierGaps.SafeBound
public import FourierGaps.SafeCircle
public import Mathlib.Analysis.Complex.AbsMax

/-!
# A uniform bound for the entire difference near the real axis
Version 1.00. Each point is surrounded by a circle separated from all the
heights. The maximum principle transfers the bound on the circle to its center.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {u h : ℝ} {w : I → ℂ}
  {f G A B E : ℂ → ℂ} {a b : ℝ}

theorem middle_bound (hf : Differentiable ℂ f)
    (hs : ∀ z, conj (f (conj z)) = f z)
    (hm : ∃ C : ℝ, ∀ z : ℂ, 0 < z.im → z.im ≤ 1 → ‖f z‖ ≤ C)
    (ha : 0 < a) (h : UpBound a f) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hm
  obtain ⟨B,hB,hb⟩ := h
  let M := max C (B * Real.exp (a*2))
  have pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hupper (z : ℂ) (hz : 0 < z.im) (hz' : z.im ≤ 2) : ‖f z‖ ≤ M := by
    rcases le_total z.im 1 with hl|hl
    · exact (hC z hz hl).trans (le_max_left _ _)
    exact (hb z hl).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz' ha.le)) hB.le).trans (le_max_right _ _))
  refine ⟨M,pos,fun z hz => ?_⟩
  rcases lt_trichotomy 0 z.im with hpos|he|hneg
  · exact hupper z hpos (abs_le.mp hz).2
  · have hc : Continuous (fun t : ℝ => z + (t:ℂ)*Complex.I) := by fun_prop
    have hh : Tendsto (fun t : ℝ => z + (t:ℂ)*Complex.I) (𝓝[>] 0) (𝓝 z) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    refine le_of_tendsto (((hf.continuous.tendsto z).comp hh).norm) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 2 by norm_num))] with t ht hl
    change ‖f (z + (t:ℂ)*Complex.I)‖ ≤ M
    have hi : (z + (t:ℂ)*Complex.I).im = t := by simp [← he]
    exact hupper _ (hi.symm ▸ (show 0 < t from ht)) (by rw [hi]; exact le_of_lt hl)
  · rw [← hs z,Complex.norm_conj]
    exact hupper _ (by rw [Complex.conj_im]; linarith only [hneg])
      (by rw [Complex.conj_im]; linarith only [(abs_le.mp hz).1])

theorem safe_strip (ht : LineTB p) (hg : Differentiable ℂ G)
    (hs : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 2 →
      (∀ i, δ ≤ ‖z - (p i:ℂ)‖) → ‖G z‖ ≤ C) :
    ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C := by
  obtain ⟨δ,hd,hδ⟩ := safe_circle ht
  obtain ⟨C,hC⟩ := hs δ hd
  refine ⟨C,fun z hz => ?_⟩
  obtain ⟨r,hr,hr1,hsep⟩ := hδ z
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := z) (r := r)) hg.diffContOnCl ?_
    (subset_closure (Metric.mem_ball_self hr))
  rw [frontier_ball z hr.ne']
  intro t ht'
  apply hC t _ (hsep t ht')
  have hi := Complex.abs_im_le_norm (t-z)
  rw [Metric.mem_sphere,dist_eq_norm] at ht'
  rw [Complex.sub_im,ht'] at hi
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hi).1,(abs_le.mp hz).1,hr1],
    by linarith only [(abs_le.mp hi).2,(abs_le.mp hz).2,hr1]⟩

theorem quad_strip (W V : Window) (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    (hg : Differentiable ℂ G)
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M)
    (he : ∀ z, clear p z → G z = f z * (weighted V p w z *
      weighted V p (fun i => conj (w i)) z - field W p z ^ 2)) :
    ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C := by
  apply safe_strip ht hg
  intro δ hd
  obtain ⟨M,hM,hf⟩ := hb
  obtain ⟨A,hA,h1⟩ := weighted_safe V ht hw hd
  obtain ⟨B,hB,h2⟩ := weighted_safe V ht (w := fun i => conj (w i))
    (fun i => by rw [Complex.norm_conj,hw]) hd
  obtain ⟨C,hC,h3⟩ := weighted_safe W ht (w := fun _ => 1) (fun _ => norm_one) hd
  simp only [weighted,one_mul] at h3
  refine ⟨M*(A*B+C^2),fun z hz hs => ?_⟩
  have hclear : clear p z := fun i => sub_ne_zero.mp
    (norm_pos_iff.mp (hd.trans_le (hs i)))
  rw [he z hclear,norm_mul]
  refine mul_le_mul (hf z hz) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hM.le
  rw [norm_mul,norm_pow]
  exact add_le_add (mul_le_mul (h1 z hz hs) (h2 z hz hs) (norm_nonneg _) hA.le)
    (pow_le_pow_left₀ (norm_nonneg _) (h3 z hz hs) 2)

end FourierGaps.Line
