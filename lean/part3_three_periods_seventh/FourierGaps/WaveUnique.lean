-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.WaveMode
public import FourierGaps.WaveLocal
public import FourierGaps.WaveShift
public import FourierGaps.WavePair

/-!
# Bounded phases with one possible frequency modulo one
Version 1.00. Modulate to the origin and apply short-arc rigidity. A separate
test at the frequency of the resulting mode fixes the representative.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {a b : SeqC} {s t : ℝ}

theorem absent_zero (h : ∀ t, ¬ Wave a t) (n : ℤ) : a n = 0 := by
  have hg : DoubleGap 1 0 a (fun _ => 0) := by
    intro φ hc hs
    simpa only [zero_mul,add_zero] using
      wave_local (l := -1) (r := 1) (fun x _ => h x) φ hc hs
  simpa only [add_zero] using double_cancel (by norm_num : (1:ℝ)/2 < 1) hg n

theorem wave_scale {c : ℂ} (hc : c ≠ 0) (h : Wave a t) :
    Wave (fun n => c * a n) t := by
  intro ε he
  obtain ⟨φ,hφ,hs,hn⟩ := h ε he
  refine ⟨φ,hφ,hs,fun hh => hn ?_⟩
  have hz := HasSum.const_smul c⁻¹ hh
  rw [smul_zero] at hz
  exact hz.congr_fun fun n => by rw [smul_eq_mul,← mul_assoc,inv_mul_cancel_left₀ hc]

theorem mod_center (a : SeqC) (t : ℝ) (n : ℤ) :
    freq t (n:ℂ) * (freq (-t) (n:ℂ) * a n) = a n := by
  rw [← mul_assoc,← freq_add,add_neg_cancel]
  simp [freq]

theorem single_wave (ha : ∀ n, ‖a n‖ = 1)
    (hs : ∀ x, Wave a x → ∃ k : ℤ, x-t = k) :
    ∀ n, a n = a 0 * freq t (n:ℂ) := by
  let b : SeqC := fun n => freq (-t) (n:ℂ) * a n
  have hunit (n) : ‖b n‖ = 1 := by simp [b,norm_freq,ha]
  have hb (x) (hx : Wave b x) : ∃ k : ℤ, x = k := by
    have h := wave_mod (r := t) hx
    rw [show (fun n : ℤ => freq t (n:ℂ) * b n) = a from funext (mod_center a t)] at h
    simpa only [add_sub_cancel_right] using hs (x+t) h
  have harc : Arc 0 b := by
    refine ⟨fun n => (hunit n).le,wave_local ?_⟩
    intro x hx hx'
    obtain ⟨k,rfl⟩ := hb x hx'
    have h1 : 0 < k := by exact_mod_cast hx.1
    have h2 : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by simpa using hx.2)
    omega
  obtain ⟨s,he⟩ := harc.character (by norm_num) hunit
  obtain ⟨k,hk⟩ := hb s (wave_mode (norm_ne_zero_iff.mp (by rw [hunit];norm_num)) he)
  intro n
  have hsn : freq s (n:ℂ) = 1 := by
    rw [hk,freq]
    push_cast
    rw [show 2 * (Real.pi:ℂ) * Complex.I * (k:ℂ) * n =
      ((k*n:ℤ):ℂ) * (2*Real.pi*Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hh := he n
  rw [hsn,mul_one] at hh
  calc
    a n = freq t (n:ℂ) * b n := (mod_center a t n).symm
    _ = a 0 * freq t (n:ℂ) := by rw [hh,mul_comm]; simp [b,freq]

theorem joint_single (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1)
    (hs : ∀ t s, joint a b t → joint a b s → ∃ k : ℤ, t-s = k) :
    paired a b := by
  have hex : ∃ x, Wave a x := by
    by_contra! he
    have hh := ha 0
    rw [absent_zero he,norm_zero] at hh
    exact zero_ne_one hh
  obtain ⟨t,ht⟩ := hex
  exact ⟨t,single_wave ha (fun x hx => hs x t (.inl hx) (.inl ht)),
    single_wave hb (fun x hx => hs x t (.inr hx) (.inl ht))⟩

end FourierGaps.Line
