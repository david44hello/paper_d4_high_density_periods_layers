-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Twin

@[expose] public section
noncomputable section
namespace FourierGaps.Line

set_option autoImplicit false

open Filter
open scoped Topology Classical

private theorem local_weight_radius {I : Type} {p : I → ℝ} {z : ℂ}
    {S : Finset I} (ht : LineTB p) (hs : fiber p z S) :
    ∃ r : ℝ, 0 < r ∧
      ∀ i ∉ S, ∀ t ∈ Metric.ball z r, r ≤ ‖t - (p i : ℂ)‖ := by
  let T : Set I := {i | |p i| ≤ ‖z‖ + 1 ∧ i ∉ S}
  have hT : T.Finite := by
    refine (ht.bounded_finite (‖z‖ + 1)).subset ?_
    intro i hi
    exact hi.1
  let E : Set ℂ := (fun i : I => (p i : ℂ)) '' T
  have hE : E.Finite := hT.image (fun i : I => (p i : ℂ))
  have hz : z ∈ Eᶜ := by
    rintro ⟨i, hi, he⟩
    exact hi.2 ((hs i).mpr he.symm)
  have hb : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by
    simp [Metric.mem_ball]
  have hu : Eᶜ ∩ Metric.ball (0 : ℂ) (‖z‖ + 1) ∈ 𝓝 z :=
    inter_mem (hE.isClosed.isOpen_compl.mem_nhds hz)
      (Metric.isOpen_ball.mem_nhds hb)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨R / 2, half_pos hR, ?_⟩
  intro i hi t h
  have hd : R ≤ dist (p i : ℂ) z := by
    apply le_of_not_gt
    intro hj
    have hp := hsub (Metric.mem_ball.mpr hj)
    have hpi : |p i| ≤ ‖z‖ + 1 := by
      simpa only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using
        (Metric.mem_ball.mp hp.2).le
    exact hp.1 ⟨i, ⟨hpi, hi⟩, rfl⟩
  rw [← dist_eq_norm, dist_comm]
  linarith only [hd, dist_triangle (p i : ℂ) t z, Metric.mem_ball.mp h]

private theorem local_weight_compare {r x : ℝ} {z t : ℂ}
    (hr : 0 < r) (ht : t ∈ Metric.ball z r)
    (hx : r ≤ ‖t - (x : ℂ)‖) :
    1 + (x - z.re) ^ 2 ≤ ((r⁻¹) ^ 2 + 4) * ‖t - (x : ℂ)‖ ^ 2 := by
  have hd : dist z t ≤ ‖t - (x : ℂ)‖ := by
    rw [dist_comm]
    exact (Metric.mem_ball.mp ht).le.trans hx
  have hn : ‖z - (x : ℂ)‖ ≤ ‖t - (x : ℂ)‖ + ‖t - (x : ℂ)‖ := by
    simpa only [dist_eq_norm] using
      (dist_triangle z t (x : ℂ)).trans (add_le_add hd le_rfl)
  have hs := pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm (z - (x : ℂ))).trans hn) 2
  rw [sq_abs, Complex.sub_re, Complex.ofReal_re, sub_sq_comm z.re x] at hs
  have h1 := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr.le)
  rw [inv_mul_cancel₀ hr.ne'] at h1
  have h2 := pow_le_pow_left₀ zero_le_one h1 2
  rw [one_pow, mul_pow] at h2
  rw [add_mul]
  refine add_le_add h2 (hs.trans_eq ?_)
  ring

private theorem local_weight_split {I : Type} {p : I → ℝ}
    (W : Window) (w : I → ℂ) {z : ℂ} {S : Finset I}
    (hs : fiber p z S) (t : ℂ)
    (h : Summable (fun i => w i * regularized W p S t i)) :
    weighted W p w t =
      (∑' i, w i * regularized W p S t i) + (∑ i ∈ S, w i) / (t - z) := by
  let d (i : I) := if i ∈ S then w i / (t - z) else 0
  have hf (i : I) (hi : i ∉ S) : d i = 0 := ite_eq_right hi
  have hd : Summable d := summable_of_ne_finset_zero hf
  have he : (fun i => w i * W.K (t - p i)) =
      fun i => w i * regularized W p S t i + d i := by
    funext i
    rw [finite_part W p S t i, mul_add]
    by_cases hi : i ∈ S
    · simp only [d, ite_eq_left hi, (hs i).mp hi, div_eq_mul_inv]
    · simp only [d, ite_eq_right hi, mul_zero]
  have hdSum : (∑' i, d i) = (∑ i ∈ S, w i) / (t - z) := by
    rw [tsum_eq_sum hf, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact ite_eq_left hi
  rw [weighted, he, h.tsum_add hd, hdSum]

theorem weighted_local {I : Type} {p : I → ℝ} {w : I → ℂ} (W : Window)
    (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1) (z : ℂ) {S : Finset I} (hs : fiber p z S) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ t in 𝓝 z, weighted W p w t = g t + (∑ i ∈ S, w i) / (t-z) := by
  obtain ⟨r, hr, hsep⟩ := local_weight_radius ht hs
  let A : ℝ := r + ‖z‖
  have ha : 0 < A := add_pos_of_pos_of_nonneg hr (norm_nonneg z)
  obtain ⟨B, _, hj⟩ := W.J_bound A
  obtain ⟨C, hC, hk⟩ := W.K_strip A ha
  let M : ℝ := (r⁻¹) ^ 2 + 4
  have hM : 0 ≤ M := by
    unfold M
    positivity
  let F (i : I) (t : ℂ) := w i * regularized W p S t i
  let u (i : I) :=
    (if i ∈ S then B else 0) + (M * C) * (1 + (p i - z.re) ^ 2)⁻¹
  have hu : Summable u := by
    obtain ⟨_, _, hweights⟩ := ht.weights
    exact (summable_of_ne_finset_zero (s := S)
      (f := fun i => if i ∈ S then B else 0)
      (fun _ hi => ite_eq_right hi)).add
        ((hweights z.re).1.mul_left (M * C))
  have hb (i : I) (t : ℂ) (h : t ∈ Metric.ball z r) :
      ‖F i t‖ ≤ u i := by
    have hnorm : ‖t‖ ≤ A := by
      have hdist : ‖t - z‖ ≤ r := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp h).le
      exact (norm_le_norm_sub_add t z).trans (add_le_add hdist le_rfl)
    have him : -A ≤ (t - p i).im := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact (abs_le.mp ((Complex.abs_im_le_norm t).trans hnorm)).1
    unfold F
    rw [norm_mul, hw i, one_mul]
    unfold regularized u
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact (hj (t - p i) him).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      have hdist := hsep i hi t h
      have hne : t - (p i : ℂ) ≠ 0 :=
        norm_pos_iff.mp (hr.trans_le hdist)
      have hcomp : 1 + (p i - z.re) ^ 2 ≤ M * ‖t - (p i : ℂ)‖ ^ 2 :=
        local_weight_compare hr h hdist
      refine (mul_le_mul_of_nonneg_left hcomp
        (norm_nonneg (W.K (t - p i)))).trans ?_
      rw [mul_left_comm ‖W.K (t - p i)‖ M]
      exact mul_le_mul_of_nonneg_left (hk (t - p i) hne him) hM
  have hd (i : I) : DifferentiableOn ℂ (F i) (Metric.ball z r) := by
    have hJ := (W.entire.comp (differentiable_id.sub_const (p i : ℂ))).differentiableOn
      (s := Metric.ball z r)
    have hreg : DifferentiableOn ℂ (fun t => regularized W p S t i)
        (Metric.ball z r) := by
      by_cases hi : i ∈ S
      · simpa only [regularized, ite_eq_left hi, Function.comp_def, id_eq] using hJ
      · simp only [regularized, ite_eq_right hi, Window.K]
        refine DifferentiableOn.add ?_ hJ
        refine DifferentiableOn.inv (differentiableOn_id.sub_const (p i : ℂ)) ?_
        intro t h
        exact norm_pos_iff.mp (hr.trans_le (hsep i hi t h))
    have hc : DifferentiableOn ℂ (fun _ : ℂ => w i) (Metric.ball z r) :=
      differentiableOn_const (w i)
    exact hc.mul hreg
  have hg : DifferentiableOn ℂ (fun t => ∑' i, F i t) (Metric.ball z r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      (F := F) hu hd Metric.isOpen_ball hb
  refine ⟨fun t => ∑' i, F i t,
    hg.analyticOnNhd Metric.isOpen_ball z (Metric.mem_ball_self hr), ?_⟩
  have hball : Metric.ball z r ∈ 𝓝 z :=
    Metric.ball_mem_nhds z hr
  filter_upwards [hball] with t h
  exact local_weight_split W w hs t
    (Summable.of_norm_bounded hu (fun i => hb i t h))

end FourierGaps.Line
