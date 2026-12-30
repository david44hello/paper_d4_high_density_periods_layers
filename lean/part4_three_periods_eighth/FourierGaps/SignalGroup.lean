-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Line
open scoped InnerProductSpace

variable {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}

namespace DoubleStack

private theorem seq_zsmul (P : DoubleStack D b) (x : E4) (k : ℤ)
    (i : Bool) (n : ℤ) :
    P.seq ((k : ℝ) • x) i n = P.seq x i n ^ k := by
  unfold seq phase4
  rw [real_inner_smul_right, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_left_comm, Complex.exp_intCast_mul]

private theorem freq_zsmul (s : ℝ) (k : ℤ) (z : ℂ) :
    freq ((k : ℝ) * s) z = freq s z ^ k := by
  unfold freq
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, ← Complex.exp_intCast_mul]
  apply congrArg Complex.exp
  ring

theorem signal_zero (P : DoubleStack D b) : P.signal 0 0 := by
  refine ⟨spectrum3_zero D.v b, ?_⟩
  intro n i
  simp [seq, phase4, freq]

theorem signal_int (P : DoubleStack D b) (k : ℤ) :
    P.signal 0 (k : ℝ) := by
  refine ⟨spectrum3_zero D.v b, ?_⟩
  intro n i
  have h : freq (k : ℝ) (n : ℂ) = 1 := by
    rw [freq, mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
    exact (exp_two_pi_I_mul_real_eq_one_iff ((k : ℝ) * (n : ℝ))).mpr
      ⟨k * n, by rw [Int.cast_mul]⟩
  simp [h, seq, phase4]

variable {P : DoubleStack D b} {x y : E4} {s t : ℝ}

theorem signal_add (hx : P.signal x s) (hy : P.signal y t) :
    P.signal (x + y) (s + t) := by
  refine ⟨spectrum3_add hx.1 hy.1, ?_⟩
  intro n i
  rw [P.seq_add x y i n, P.seq_add x y i 0, hx.2 n i, hy.2 n i,
    freq_add s t (n : ℂ), mul_mul_mul_comm]

theorem signal_mul (hx : P.signal x s) (k : ℤ) :
    P.signal ((k : ℝ) • x) ((k : ℝ) * s) := by
  refine ⟨spectrum3_zsmul hx.1 k, ?_⟩
  intro n i
  rw [seq_zsmul P x k i n, seq_zsmul P x k i 0,
    freq_zsmul s k (n : ℂ), hx.2 n i, mul_zpow]

theorem coherent_signal (hx : P.coherent x) :
    ∃ t : ℝ, P.signal x t := by
  obtain ⟨t, hf, ht⟩ := hx.2
  refine ⟨t, hx.1, ?_⟩
  intro n i
  cases i
  · exact hf n
  · exact ht n

theorem sameSign_add (hx : P.sameSign x) (hy : P.sameSign y) :
    P.sameSign (x + y) := by
  obtain ⟨hx, r, hr, hxr⟩ := hx
  obtain ⟨hy, q, hq, hyq⟩ := hy
  refine ⟨spectrum3_add hx hy, r * q, ?_, ?_⟩
  · rcases hr with hr | hr <;> rcases hq with hq | hq <;> simp [hr, hq]
  · intro n
    rw [P.seq_add x y true n, P.seq_add x y false n,
      hxr n, hyq n, mul_mul_mul_comm]

theorem sameSign_mul (hx : P.sameSign x) (k : ℤ) :
    P.sameSign ((k : ℝ) • x) := by
  obtain ⟨hx, r, hr, he⟩ := hx
  refine ⟨spectrum3_zsmul hx k, r ^ k, ?_, ?_⟩
  · have hrr : r * r = 1 := by
      rcases hr with hr | hr <;> simp [hr]
    have h : (r ^ k - 1) * (r ^ k + 1) = 0 := by
      calc
        _ = (r * r) ^ k - 1 := by
          rw [mul_zpow]
          ring
        _ = 0 := by rw [hrr, one_zpow, sub_self]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · intro n
    rw [seq_zsmul P x k true n, seq_zsmul P x k false n, he n, mul_zpow]

theorem aligned_add (hx : P.aligned x) (hy : P.aligned y) :
    P.aligned (x + y) := by
  refine ⟨spectrum3_add hx.1 hy.1, ?_⟩
  intro n
  rw [P.seq_add x y true n, P.seq_add x y false n, hx.2 n, hy.2 n]

theorem aligned_mul (hx : P.aligned x) (k : ℤ) :
    P.aligned ((k : ℝ) • x) := by
  refine ⟨spectrum3_zsmul hx.1 k, ?_⟩
  intro n
  rw [seq_zsmul P x k true n, seq_zsmul P x k false n, hx.2 n]

theorem negative_pair (hx : x ∈ spectrum3 D.v b) (hy : y ∈ spectrum3 D.v b)
    (hx' : ∀ n, P.seq x true n = - P.seq x false n)
    (hy' : ∀ n, P.seq y true n = - P.seq y false n) :
    P.aligned (x + y) ∧ P.aligned (x - y) := by
  constructor
  · refine ⟨spectrum3_add hx hy, ?_⟩
    intro n
    rw [P.seq_add x y true n, P.seq_add x y false n,
      hx' n, hy' n, neg_mul_neg]
  · have hxy : x - y ∈ spectrum3 D.v b := by
      rw [sub_eq_add_neg]
      exact spectrum3_add hx (spectrum3_neg hy)
    refine ⟨hxy, ?_⟩
    intro n
    have he := P.seq_add (x - y) y true n
    rw [sub_add_cancel, hx' n, hy' n, mul_neg, neg_inj] at he
    have hn : P.seq y false n ≠ 0 := phase4_nz (P.point n false) y
    apply mul_right_cancel₀ hn
    rw [← P.seq_add (x - y) y false n, sub_add_cancel]
    exact he.symm

end DoubleStack
end FourierGaps
