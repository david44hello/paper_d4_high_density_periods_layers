-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwinStrip
public import FourierGaps.TiltLiouville
public import FourierGaps.WeightReflection

/-!
# An entire quadratic expression for the weighted gap
Version 1.00. Subtract the square of the unweighted upper field. This cancels
the double pole at every simple zero. The remaining leading term in the lower
half-plane is a single exponential, determined by a tilted Liouville argument.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {u h : ℝ} {w : I → ℂ}
  {f G A B E : ℂ → ℂ} {a b : ℝ}

theorem spin_conj (u : ℝ) : conj (spin u) = -spin u := by
  simp [spin]

theorem quad_identity {c : ℂ} (hu : 0 < u)
    (h2 : b ≤ a) (h3 : a ≤ Real.pi*u) (h4 : 2*Real.pi*u < a+2*b)
    (hg : Differentiable ℂ G)
    (hs : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C)
    (hf : UpBound (Real.pi*u) f)
    (hf' : UpBound (Real.pi*u-a) (fun z => f z - c * Complex.exp (-spin u*z)))
    (hA : UpBound (-b) A) (hB : UpBound (-b) B) (hE : UpBound (-a) E)
    (hpos : ∀ z ∈ upper, G z = f z * (A z * B z - E z ^ 2))
    (hneg : ∀ z ∈ upper, LowerMirror G z = f z * (A z * B z - (E z - 2*spin u) ^ 2)) :
    ∀ z, G z + (2*spin u)^2 * (conj c * Complex.exp (spin u*z)) = 0 := by
  let T := fun z => G z + (2*spin u)^2 * (conj c * Complex.exp (spin u*z))
  have hd : Differentiable ℂ T := by
    have hlin : Differentiable ℂ (fun z => spin u * z) :=
      (differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).const_mul _
    exact hg.fun_add ((hlin.cexp.const_mul _).const_mul _)
  have heal : UpBound (Real.pi*u-2*b) G := by
    have he := hE.mono (neg_le_neg h2)
    have hp := hf.mul ((hA.mul hB).sub (he.mul he))
    rw [show Real.pi*u-2*b = Real.pi*u+(-b+-b) by ring]
    exact hp.congr (fun z hz => by rw [hpos z (zero_lt_one.trans_le hz),sq])
  have hup : UpBound (Real.pi*u-2*b) T := by
    have he : UpBound (-(Real.pi*u)) (fun z => Complex.exp (spin u*z)) :=
      ⟨1,one_pos,fun z _ => by rw [exp_spin,one_mul]⟩
    exact heal.add (((he.scale (conj c)).scale ((2*spin u)^2)).mono
      (by linarith only [h2,h3]))
  have hlow : UpBound (Real.pi*u-a) (LowerMirror T) := by
    have hL := (heal.mono (show Real.pi*u-2*b ≤ Real.pi*u-a by linarith only [h3,h4])).add
      ((hf.mul hE).scale (4*spin u))
    apply (hL.sub (hf'.scale ((2*spin u)^2))).congr
    intro z hz
    have hz' : z ∈ upper := zero_lt_one.trans_le hz
    simp only [LowerMirror,T,map_add,map_mul,map_pow,map_ofNat,spin_conj,
      ← Complex.exp_conj,starRingEnd_self_apply]
    rw [show conj (G (conj z)) = _ from hneg z hz',hpos z hz']
    ring
  have hmid : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖T z‖ ≤ C := by
    obtain ⟨C,hC⟩ := hs
    refine ⟨C + ‖(2*spin u)^2‖ * (‖conj c‖ * Real.exp (Real.pi*u)),fun z hz =>
      (norm_add_le _ _).trans (add_le_add (hC z hz) ?_)⟩
    rw [norm_mul,norm_mul,exp_spin]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (norm_nonneg _)) (norm_nonneg _)
    rw [neg_mul,← mul_neg]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [(abs_le.mp hz).1])
  exact tilt_liouville hd hup hlow hmid (by linarith only [h4])

theorem dual_growth (W V : Window) {c : ℂ}
    (hu : 2 ≤ u) (hw : W.c < 1) (hv : V.a < W.a) (hr : u < W.a + 2*V.a)
    (ht : LineTB p) (hunit : ∀ i, ‖w i‖ = 1)
    (hf : UpBound (Real.pi*u) f)
    (hf' : UpBound (Real.pi*u-(2*Real.pi*W.a)) (fun z => f z - c * Complex.exp (-spin u*z)))
    (hg : Differentiable ℂ G)
    (hs : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C)
    (hp : ∀ z ∈ upper, G z = f z * (weighted V p w z *
      weighted V p (fun i => conj (w i)) z - field W p z ^ 2))
    (hn : ∀ z ∈ upper, LowerMirror G z = f z * (weighted V p w z *
      weighted V p (fun i => conj (w i)) z - (field W p z - 2*spin u) ^ 2)) :
    ∀ z, G z + (2*spin u)^2 * (conj c * Complex.exp (spin u*z)) = 0 := by
  have hV : ∀ i, ‖conj (w i)‖ = 1 := fun i => by rw [Complex.norm_conj,hunit]
  have hu0 : 0 < u := by linarith only [hu]
  refine quad_identity hu0 ?_ ?_ ?_ hg hs hf hf' (weighted_upper V ht hunit)
    (weighted_upper V ht hV) (field_upper W ht) hp hn
  · exact mul_le_mul_of_nonneg_left hv.le (by positivity)
  · rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [W.lt,hw,hu]) Real.pi_pos.le
  · linarith only [mul_lt_mul_of_pos_left hr Real.pi_pos]

end FourierGaps.Line
