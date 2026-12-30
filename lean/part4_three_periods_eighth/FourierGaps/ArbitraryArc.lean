-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import FourierGaps.ShortArcs
public import FourierGaps.WaveUnique

/-!
# Short arcs with arbitrary center and bounded single-frequency sequences

Frequencies are in cycles. The complement of the closed arc of radius `d`
about `c` lifts to the interval `(c+d,c+1-d)` and its integer translates.

For radius zero, sampling uniqueness gives a common entire interpolant
of arbitrarily small exponential type. A half-plane estimate makes the
growth constant independent of the type, so Liouville gives constancy.

Version 1.00. Centering the arc and isolating one frequency by interpolation.
-/

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

/-- Local spectral vanishing on the open complementary arc. -/
def ArcAt (c d : ℝ) (a : SeqC) : Prop :=
  BoundedSeq a ∧ ∀ x ∈ Set.Ioo (c + d) (c + 1 - d), ¬ Wave a x

/-- Equivalence with vanishing against all compact tests in the gap. -/
theorem arcAt_iff_tests (c d : ℝ) (a : SeqC) :
    ArcAt c d a ↔ BoundedSeq a ∧
      ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo (c + d) (c + 1 - d) →
        HasSum (fun n : ℤ => a n * (𝓕 φ) (n : ℝ)) 0 := by
  constructor
  · intro h
    exact ⟨h.1, wave_local h.2⟩
  · rintro ⟨ha, hg⟩
    refine ⟨ha, ?_⟩
    rintro x ⟨hl, hu⟩ hw
    let ε : ℝ := min (x - (c + d)) (c + 1 - d - x)
    have hε : 0 < ε :=
      lt_min (sub_pos.mpr hl) (sub_pos.mpr hu)
    have h₁ : ε ≤ x - (c + d) := min_le_left _ _
    have h₂ : ε ≤ c + 1 - d - x := min_le_right _ _
    obtain ⟨φ, hc, hs, hn⟩ := hw ε hε
    have hsub : Set.Ioo (x - ε) (x + ε) ⊆
        Set.Ioo (c + d) (c + 1 - d) :=
      Set.Ioo_subset_Ioo (by linarith only [h₁]) (by linarith only [h₂])
    exact hn (hg φ hc (hs.trans hsub))

theorem arcAt_zero_iff (d : ℝ) (a : SeqC) :
    ArcAt 0 d a ↔ Arc d a := by
  simpa only [zero_add, Arc] using arcAt_iff_tests 0 d a

private theorem arc_integer_freq (k n : ℤ) :
    freq (k : ℝ) (n : ℂ) = 1 := by
  rw [freq]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * n =
      ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast
        ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- The spectrum lies in the union of all integer translates of the
closed interval with center `c` and radius `d`. -/
theorem arcAt_iff_spectrum (c d : ℝ) (a : SeqC) :
    ArcAt c d a ↔ BoundedSeq a ∧
      ∀ x : ℝ, Wave a x → ∃ k : ℤ, |x - c - (k : ℝ)| ≤ d := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro x hx
    let k : ℤ := ⌊x - c⌋
    have hl : (k : ℝ) ≤ x - c := Int.floor_le (x - c)
    have hu : x - c < (k : ℝ) + 1 := Int.lt_floor_add_one (x - c)
    by_contra! hgap
    have h₁ := hgap k
    have h₂ := hgap (k + 1)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h₁
    rw [Int.cast_add, Int.cast_one,
      abs_of_nonpos (sub_nonpos.mpr hu.le)] at h₂
    have hw := wave_mod (r := ((-k : ℤ) : ℝ)) hx
    have he : (fun n : ℤ =>
        freq ((-k : ℤ) : ℝ) (n : ℂ) * a n) = a := by
      funext n
      rw [arc_integer_freq, one_mul]
    rw [he, Int.cast_neg] at hw
    exact h.2 (x + -(k : ℝ))
      ⟨by linarith only [h₁], by linarith only [h₂]⟩ hw
  · rintro ⟨ha, hs⟩
    refine ⟨ha, ?_⟩
    rintro x ⟨hl, hu⟩ hw
    obtain ⟨k, hk⟩ := hs x hw
    obtain ⟨h₁, h₂⟩ := abs_le.mp hk
    have hp : (0 : ℝ) < (k : ℝ) := by
      linarith only [hl, h₂]
    have hq : (k : ℝ) < 1 := by
      linarith only [hu, h₁]
    have hp' : 0 < k := by exact_mod_cast hp
    have hq' : k < 1 := by exact_mod_cast hq
    omega

/-- Modulation by the negative center moves the arc to the origin. -/
theorem arcAt_iff_modulation (c d : ℝ) (a : SeqC) :
    ArcAt c d a ↔ Arc d (fun n : ℤ => freq (-c) (n : ℂ) * a n) := by
  let b : SeqC := fun n => freq (-c) (n : ℂ) * a n
  have hn (n : ℤ) : ‖b n‖ = ‖a n‖ := by
    simp [b, norm_freq]
  change ArcAt c d a ↔ Arc d b
  constructor
  · intro ha
    refine ⟨fun n => (hn n).le.trans (ha.1 n), wave_local ?_⟩
    intro x hx hw
    have hw' := wave_mod (r := c) hw
    have he : (fun n : ℤ => freq c (n : ℂ) * b n) = a :=
      funext (mod_center a c)
    rw [he] at hw'
    exact ha.2 (x + c)
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩ hw'
  · intro hb
    have h₀ := (arcAt_zero_iff d b).mpr hb
    refine ⟨fun n => (hn n).symm.le.trans (hb.1 n), ?_⟩
    intro x hx hw
    exact h₀.2 (x + -c)
      ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
      (wave_mod (r := -c) hw)

theorem ArcAt.center (c d : ℝ) (a : SeqC) (h : ArcAt c d a) :
    Arc d (fun n : ℤ => freq (-c) (n : ℂ) * a n) :=
  (arcAt_iff_modulation c d a).mp h

/-- Section 6.2 for an arbitrary center. The arc length is `2*d`. -/
theorem ArcAt.character (c d : ℝ) (a : SeqC) (h : ArcAt c d a)
    (hd : d < 1 / 4) (ha : ∀ n : ℤ, ‖a n‖ = 1) :
    pure a := by
  let b : SeqC := fun n => freq (-c) (n : ℂ) * a n
  have hb : Arc d b := ArcAt.center c d a h
  have hunit (n : ℤ) : ‖b n‖ = 1 := by
    simp [b, norm_freq, ha]
  obtain ⟨s, hs⟩ := hb.character hd hunit
  have hb₀ : b 0 = a 0 := by simp [b, freq]
  refine ⟨c + s, ?_⟩
  intro n
  calc
    a n = freq c (n : ℂ) * b n := (mod_center a c n).symm
    _ = a 0 * freq (c + s) (n : ℂ) := by
      rw [hs n, hb₀, freq_add, mul_left_comm]

/-- The character frequency can be chosen in the specified closed lift. -/
theorem ArcAt.character_in_arc (c d : ℝ) (a : SeqC) (h : ArcAt c d a)
    (hd : d < 1 / 4) (ha : ∀ n : ℤ, ‖a n‖ = 1) :
    ∃ s : ℝ, |s - c| ≤ d ∧
      ∀ n : ℤ, a n = a 0 * freq s (n : ℂ) := by
  obtain ⟨s, he⟩ := ArcAt.character c d a h hd ha
  have hn : a 0 ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [ha 0]
    exact one_ne_zero
  have hw : Wave a s := wave_mode hn he
  obtain ⟨k, hk⟩ := ((arcAt_iff_spectrum c d a).mp h).2 s hw
  refine ⟨s - (k : ℝ), ?_, ?_⟩
  · rw [show s - (k : ℝ) - c = s - c - (k : ℝ) by ring]
    exact hk
  · intro n
    rw [he n, sub_eq_add_neg, freq_add, ← Int.cast_neg,
      arc_integer_freq, mul_one]

/-!
## A uniform estimate for entire functions of small exponential type
-/

-- Divide by a linear factor whose zero lies below the real axis.
-- The maximum principle on a bounded half-disk then removes the
-- dependence on the upper half-plane bound C.
private theorem arc_half_plane_bound (G : ℂ → ℂ) (M C : ℝ)
    (hG : Differentiable ℂ G) (hM : 1 ≤ M)
    (hreal : ∀ w : ℂ, w.im = 0 → ‖G w‖ ≤ M)
    (hupper : ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ C)
    (z : ℂ) (hz : 0 ≤ z.im) :
    ‖G z‖ ≤ 2 * M := by
  let R : ℝ := ‖z‖ + 1
  let p : ℂ := -(R : ℂ) * Complex.I
  have hR : 0 < R := by
    unfold R
    positivity
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hp : p.im = -R := by
    simp only [p, Complex.mul_I_im, Complex.neg_re, Complex.ofReal_re]
  have hd (w : ℂ) (hw : 0 ≤ w.im) : R ≤ ‖w - p‖ := by
    refine le_trans ?_
      ((le_abs_self (w - p).im).trans (Complex.abs_im_le_norm (w - p)))
    rw [Complex.sub_im, hp]
    linarith only [hw]
  let U : Set ℂ := Metric.ball p (C * R) ∩ {w : ℂ | 0 < w.im}
  have hop : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hcl : closure U ⊆ {w : ℂ | 0 ≤ w.im} := by
    refine closure_minimal ?_
      (isClosed_le continuous_const Complex.continuous_im)
    intro w hw
    exact (show 0 < w.im from hw.2).le
  have hreg (w : ℂ) (hw : w ∈ closure U) :
      DifferentiableAt ℂ (fun v : ℂ => G v / (v - p)) w := by
    have hne : w - p ≠ 0 :=
      norm_pos_iff.mp (hR.trans_le (hd w (hcl hw)))
    have hsub : Differentiable ℂ (fun v : ℂ => v - p) :=
      differentiable_id.sub_const p
    exact (hG w).div (hsub w) hne
  have hdiff : DiffContOnCl ℂ (fun w : ℂ => G w / (w - p)) U := by
    exact ⟨fun w hw =>
        (hreg w (subset_closure hw)).differentiableWithinAt,
      fun w hw => (hreg w hw).continuousAt.continuousWithinAt⟩
  have hout (w : ℂ) (hw : 0 ≤ w.im) (hwu : w ∉ U) :
      ‖G w / (w - p)‖ ≤ M / R := by
    rw [norm_div, div_le_div_iff₀ (hR.trans_le (hd w hw)) hR]
    rcases hw.eq_or_lt with he | hs
    · exact mul_le_mul (hreal w he.symm) (hd w hw) hR.le hM₀
    · have hle : C * R ≤ ‖w - p‖ := by
        apply le_of_not_gt
        intro hlt
        apply hwu
        refine ⟨?_, hs⟩
        rw [Metric.mem_ball, dist_eq_norm]
        exact hlt
      exact ((mul_le_mul_of_nonneg_right (hupper w hw) hR.le).trans hle).trans
        (le_mul_of_one_le_left (norm_nonneg (w - p)) hM)
  have hbound : ‖G z / (z - p)‖ ≤ M / R := by
    by_cases hu : z ∈ U
    · have hb : Bornology.IsBounded U :=
        Metric.isBounded_ball.subset
          (show U ⊆ Metric.ball p (C * R) from fun _ hw => hw.1)
      refine Complex.norm_le_of_forall_mem_frontier_norm_le
        (U := U) hb hdiff ?_ (subset_closure hu)
      intro w hw
      apply hout w (hcl hw.1)
      intro h
      apply hw.2
      rwa [hop.interior_eq]
    · exact hout z hz hu
  have hnorm : ‖p‖ = R := by
    simp only [p, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, Complex.norm_I, mul_one]
  have hdist : ‖z - p‖ ≤ R + R := by
    refine (norm_sub_le z p).trans (add_le_add ?_ hnorm.le)
    exact le_add_of_nonneg_right zero_le_one
  rw [norm_div, div_le_div_iff₀ (hR.trans_le (hd z hz)) hR] at hbound
  have hmul : ‖G z‖ * R ≤ M * (R + R) :=
    hbound.trans (mul_le_mul_of_nonneg_left hdist hM₀)
  apply le_of_not_gt
  intro hgt
  have hlt := mul_lt_mul_of_pos_right hgt hR
  linarith only [hmul, hlt]

-- The real-axis bound is common to all admissible growth radii.
private theorem arc_growth_bound (F : ℂ → ℂ) (r M : ℝ)
    (hf : Growth r F) (hM : 1 ≤ M)
    (haxis : ∀ w : ℂ, w.im = 0 → ‖F w‖ ≤ M)
    (z : ℂ) :
    ‖F z‖ ≤ 2 * M * Real.exp (2 * Real.pi * r * |z.im|) := by
  have hu (G : ℂ → ℂ) (hg : Growth r G)
      (hg₀ : ∀ w : ℂ, w.im = 0 → ‖G w‖ ≤ M)
      (v : ℂ) (hv : 0 ≤ v.im) :
      ‖G v‖ ≤ 2 * M * Real.exp (2 * Real.pi * r * |v.im|) := by
    obtain ⟨hdG, C, _, hb⟩ := hg
    let H : ℂ → ℂ := fun w => G w * freq r w
    have hfreq : Differentiable ℂ (freq r) :=
      ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).const_mul
        (2 * Real.pi * Complex.I * (r : ℂ))).cexp
    have hdH : Differentiable ℂ H := hdG.mul hfreq
    have he (w : ℂ) (hw : 0 ≤ w.im) :
        ‖H w‖ = ‖G w‖ / Real.exp (2 * Real.pi * r * |w.im|) := by
      dsimp only [H]
      rw [norm_mul, norm_freq, abs_of_nonneg hw,
        show -2 * Real.pi * r * w.im = -(2 * Real.pi * r * w.im) by ring,
        Real.exp_neg, div_eq_mul_inv]
    have h₀ (w : ℂ) (hw : w.im = 0) : ‖H w‖ ≤ M := by
      rw [he w hw.symm.le, hw, abs_zero, mul_zero, Real.exp_zero, div_one]
      exact hg₀ w hw
    have h₁ (w : ℂ) (hw : 0 ≤ w.im) : ‖H w‖ ≤ C := by
      rw [he w hw]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (hb w)
    have hh := arc_half_plane_bound H M C hdH hM h₀ h₁ v hv
    rw [he v hv] at hh
    exact (div_le_iff₀ (Real.exp_pos _)).mp hh
  rcases le_total 0 z.im with hz | hz
  · exact hu F hf haxis z hz
  · have hm (w : ℂ) (hw : w.im = 0) : ‖mirror F w‖ ≤ M := by
      rw [mirror, Complex.norm_conj]
      apply haxis
      rw [Complex.conj_im, hw, neg_zero]
    have hz' : 0 ≤ (conj z).im := by
      rw [Complex.conj_im]
      exact neg_nonneg.mpr hz
    simpa only [mirror, Complex.norm_conj, starRingEnd_self_apply,
      Complex.conj_im, abs_neg] using
      hu (mirror F) hf.reflect hm (conj z) hz'

/-- At radius zero all sufficiently narrow interpolation windows give
the same entire function. -/
private theorem arc_zero_interpolant (a : SeqC) (h : Arc 0 a) :
    ∃ F : ℂ → ℂ, (∀ n : ℤ, F (n : ℂ) = a n) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → Growth r F := by
  obtain ⟨F, hF, hf⟩ := h.interpolate le_rfl
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  refine ⟨F, hf, ?_⟩
  intro r hr hr'
  obtain ⟨G, hG, hg⟩ := h.interpolate le_rfl hr
    (hr'.trans_lt (by norm_num))
  have hdiff : Growth (1 / 4) (fun z : ℂ => F z - G z) := by
    obtain ⟨dF, C, hC, h₁⟩ := hF
    obtain ⟨dG, D, hD, h₂⟩ := hG
    refine ⟨dF.fun_sub dG, C + D, add_pos hC hD, ?_⟩
    intro z
    rw [add_mul]
    refine (norm_sub_le (F z) (G z)).trans
      (add_le_add (h₁ z) ((h₂ z).trans ?_))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr' (by positivity))
      (abs_nonneg z.im)
  have hzero (n : ℤ) : F (n : ℂ) - G (n : ℂ) = 0 := by
    rw [hf n, hg n, sub_self]
  have heq : F = G := by
    funext z
    exact sub_eq_zero.mp (sampling_zero (by norm_num) hdiff hzero z)
  rw [heq]
  exact hG

/-- Bounded coefficients supported at zero modulo one are constant. -/
theorem Arc.zero_constant (a : SeqC) (h : Arc 0 a) :
    ∀ n : ℤ, a n = a 0 := by
  obtain ⟨F, hf, hsmall⟩ := arc_zero_interpolant a h
  have hF : Growth (1 / 4) F :=
    hsmall (1 / 4) (by norm_num) le_rfl
  obtain ⟨C, _, hc⟩ := hF.2
  let M : ℝ := max 1 C
  have hM : 1 ≤ M := le_max_left 1 C
  have haxis (w : ℂ) (hw : w.im = 0) : ‖F w‖ ≤ M := by
    have hb := hc w
    rw [hw, abs_zero, mul_zero, Real.exp_zero, mul_one] at hb
    exact hb.trans (le_max_right 1 C)
  have hbounded : Bornology.IsBounded (Set.range F) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨2 * M * Real.exp (2 * Real.pi), ?_⟩
    rintro _ ⟨z, rfl⟩
    let r : ℝ := 1 / (4 + |z.im|)
    have hp : 0 < 4 + |z.im| := by positivity
    have hr : 0 < r := div_pos zero_lt_one hp
    have hr' : r ≤ 1 / 4 := by
      dsimp only [r]
      rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 4)]
      linarith only [abs_nonneg z.im]
    have ht : r * |z.im| ≤ 1 := by
      calc
        r * |z.im| ≤ r * (4 + |z.im|) :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (by norm_num)) hr.le
        _ = 1 := div_mul_cancel₀ (1 : ℝ) hp.ne'
    have hM₀ : 0 ≤ 2 * M :=
      mul_nonneg (by norm_num) (zero_le_one.trans hM)
    refine (arc_growth_bound F r M (hsmall r hr hr') hM haxis z).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM₀)
    rw [mul_assoc (2 * Real.pi) r |z.im|]
    exact mul_le_of_le_one_right (by positivity) ht
  intro n
  rw [← hf n, ← hf 0]
  exact hF.1.apply_eq_apply_of_bounded hbounded (n : ℂ) ((0 : ℤ) : ℂ)

/-- The radius-zero conclusion at an arbitrary center requires only
the coefficient bound in `ArcAt`. -/
theorem ArcAt.single (t : ℝ) (a : SeqC) (h : ArcAt t 0 a) :
    ∀ n : ℤ, a n = a 0 * freq t (n : ℂ) := by
  let b : SeqC := fun n => freq (-t) (n : ℂ) * a n
  have hb : Arc 0 b := ArcAt.center t 0 a h
  have hc := Arc.zero_constant b hb
  have hb₀ : b 0 = a 0 := by simp [b, freq]
  intro n
  calc
    a n = freq t (n : ℂ) * b n := (mod_center a t n).symm
    _ = a 0 * freq t (n : ℂ) := by
      rw [hc n, hb₀, mul_comm]

/-- Section 8.3 with coefficients in the closed unit disk. -/
theorem single_wave_of_boundedSeq (a : SeqC) (t : ℝ)
    (ha : BoundedSeq a)
    (hs : ∀ x : ℝ, Wave a x → ∃ k : ℤ, x - t = (k : ℝ)) :
    ∀ n : ℤ, a n = a 0 * freq t (n : ℂ) := by
  have harc : ArcAt t 0 a := by
    refine (arcAt_iff_spectrum t 0 a).mpr ⟨ha, ?_⟩
    intro x hx
    obtain ⟨k, hk⟩ := hs x hx
    exact ⟨k, by simp [hk]⟩
  exact ArcAt.single t a harc

/-- A periodic spectrum supported at one point modulo one with
arbitrarily bounded Fourier coefficients is a single mode.
The zero sequence is included. -/
theorem single_wave_bounded (a : SeqC) (t : ℝ)
    (ha : ∃ C : ℝ, ∀ n : ℤ, ‖a n‖ ≤ C)
    (hs : ∀ x : ℝ, Wave a x → ∃ k : ℤ, x - t = (k : ℝ)) :
    ∀ n : ℤ, a n = a 0 * freq t (n : ℂ) := by
  obtain ⟨C, hC⟩ := ha
  let R : ℝ := max 1 C
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left 1 C)
  have hne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let b : SeqC := fun n => a n / (R : ℂ)
  have he (n : ℤ) : (R : ℂ) * b n = a n := by
    rw [mul_comm]
    exact div_mul_cancel₀ (a n) hne
  have hb : BoundedSeq b := by
    intro n
    dsimp only [b]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      div_le_iff₀ hR, one_mul]
    exact (hC n).trans (le_max_right 1 C)
  have hs' (x : ℝ) (hx : Wave b x) :
      ∃ k : ℤ, x - t = (k : ℝ) := by
    have hw := wave_scale hne hx
    rw [show (fun n : ℤ => (R : ℂ) * b n) = a from funext he] at hw
    exact hs x hw
  have hmode := single_wave_of_boundedSeq b t hb hs'
  intro n
  calc
    a n = (R : ℂ) * b n := (he n).symm
    _ = a 0 * freq t (n : ℂ) := by
      rw [hmode n, ← mul_assoc, he 0]

end Line
end FourierGaps

end
end
