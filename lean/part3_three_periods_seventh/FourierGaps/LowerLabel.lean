-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DoublePhase
public import FourierGaps.DoubleSign

/-!
# The first reciprocal length at higher covolume
Version 1.00. A very small label and its double would both have to acquire
opposite phases at the two heights, contrary to multiplicativity.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Line
open scoped InnerProductSpace Classical ComplexConjugate Matrix
variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame} {x y z : E4}

theorem phase4_right_add (a x y : E4) : phase4 a (x+y) = phase4 a x * phase4 a y := by
  rw [phase4,phase4,phase4,inner_add_right,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase4_left_add (a x y : E4) : phase4 (x+y) a = phase4 x a * phase4 y a := by
  rw [phase4,phase4,phase4,inner_add_left,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase4_nz (x y : E4) : phase4 x y ≠ 0 := Complex.exp_ne_zero _

theorem phase4_one (x y : E4) : phase4 x y = 1 ↔ ∃ k : ℤ, ⟪x,y⟫_ℝ = k :=
  exp_two_pi_I_mul_real_eq_one_iff _

theorem freq_add (s t : ℝ) (x : ℂ) : freq (s+t) x = freq s x * freq t x := by
  rw [freq,freq,freq,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]

theorem freq_arg_add (s : ℝ) (x y : ℂ) : freq s (x+y) = freq s x * freq s y := by
  rw [freq,freq,freq,mul_add,Complex.exp_add]

namespace DoubleStack
variable (P : DoubleStack D b)

theorem seq_add (x y : E4) (i : Bool) (n : ℤ) :
    P.seq (x+y) i n = P.seq x i n * P.seq y i n := phase4_right_add _ _ _

include P in
theorem first_lower (hu : 2 ≤ u) (hu6 : u^2 ≤ 6) (ht : X.TranslationBounded)
    (hg : X.UnitGap) (hx : x ∈ spectrum3 D.v b) (hn : x ≠ 0) :
    (1-u^2/16)/4 ≤ ‖x‖^2 := by
  by_contra! hs
  have hu0 : 0 < u := by linarith only [hu]
  have hq := half_pos hu0
  have h2 : ‖x+x‖^2 = 4*‖x‖^2 := by rw [norm_add_sq_real,real_inner_self_eq_norm_sq]; ring
  have hn2 : x+x ≠ 0 := by
    exact norm_pos_iff.mp (by nlinarith only [h2,norm_pos_iff.mpr hn,norm_nonneg (x+x)])
  have hxx := spectrum3_add hx hx
  have hs1 : ‖x‖^2 < 1-u^2/16 := by linarith only [hs,sq_nonneg ‖x‖]
  have hs2 : ‖x+x‖^2 < 1-u^2/16 := by linarith only [hs,h2]
  have hno (c : ℂ) (h1 : P.seq x false 0 + P.seq x true 0 * c = 0)
      (h2 : P.seq (x+x) false 0 + P.seq (x+x) true 0 * (c*c) = 0) : False := by
    rw [seq_add,seq_add,mul_mul_mul_comm (P.seq x true 0),eq_neg_of_add_eq_zero_right h1,
      neg_mul_neg,← two_mul] at h2
    exact (mul_ne_zero two_ne_zero (mul_ne_zero (phase4_nz _ _) (phase4_nz _ _))) h2
  rcases P.lower.eq_or_lt with hp|hp
  · exact hno 1 (by rw [mul_one]; exact P.short_cancel hu ht hg hp.symm hx hn hs1 0)
      (by rw [one_mul,mul_one]; exact P.short_cancel hu ht hg hp.symm hxx hn2 hs2 0)
  obtain ⟨hr,_,hr'⟩ := cutoff hu hs1
  have hg1 := P.gap hu0 ht hg hx hn hr
  have hl : 3/4 < radius u x := (lt_div_iff₀ hq).mpr
    (Real.lt_sqrt_of_sq_lt (by linarith only [hs,hu6]))
  obtain ⟨t,ht',ha,hb⟩ := double_phase (mul_pos hq hp) (P.delta_lt hu0)
    (P.seq_unit x false) (P.seq_unit x true) hg1 hr' (r := 1/4)
    (by linarith only [hl]) (by norm_num)
  have ht2 : |t+t| < radius u (x+x) :=
    (abs_add_le t t).trans_lt (by linarith only [ht',(cutoff hu hs2).2.1])
  refine hno _ (double_sign hg1 ha hb (by linarith only [ht',hl])) ?_
  have hf (i : Bool) (he : ∀ n, P.seq x i n = P.seq x i 0 * freq t (n:ℂ)) (n : ℤ) :
      P.seq (x+x) i n = P.seq (x+x) i 0 * freq (t+t) (n:ℂ) := by
    rw [seq_add,he n,seq_add,freq_add,mul_mul_mul_comm]
  have hd := double_sign (P.gap hu0 ht hg hxx hn2 (cutoff hu hs2).1) (hf false ha) (hf true hb) ht2
  rwa [Complex.ofReal_add,freq_arg_add] at hd

end DoubleStack
end FourierGaps
