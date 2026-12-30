-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.SampleMean
public import FourierGaps.EdgeChange
public import FourierGaps.SampleQuadratics
public import FourierGaps.SampleScale

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical InnerProductSpace

private theorem sample_four_point_sq (a b c : E4) :
    ‖c‖ ^ 2 + ‖a - b‖ ^ 2 + ‖c - a - b‖ ^ 2 =
      ‖a‖ ^ 2 + ‖c - b‖ ^ 2 + (‖b‖ ^ 2 + ‖c - a‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
  ring

private theorem sample_parallelogram_identity {X : Config} {θ : ℝ}
    (A : Atlas X θ) (P : Presentation X) (x y : L) :
    A.changeSq P (x + y) + A.edgeChange P x y +
        expectation P (fun p =>
          ‖A.obs P p (x + y) - A.obs P p x - A.obs P p y‖ ^ 2) =
      A.changeSq P x + A.edgeChange P (x + y) y +
        (A.changeSq P y + A.edgeChange P (x + y) x) := by
  simp only [Atlas.changeSq, Atlas.edgeChange, ← expectation_add]
  refine congrArg (expectation P) ?_
  funext p
  have href := sample_four_point_sq x.val y.val (x + y).val
  have hdef := sample_four_point_sq
    (x.val + A.obs P p x) (y.val + A.obs P p y)
    ((x + y).val + A.obs P p (x + y))
  have hz : (x + y).val - x.val - y.val = 0 := by
    rw [AddSubgroup.coe_add, add_sub_cancel_left, sub_self]
  have hm :
      (x + y).val + A.obs P p (x + y) - (x.val + A.obs P p x) -
          (y.val + A.obs P p y) =
        A.obs P p (x + y) - A.obs P p x - A.obs P p y := by
    rw [AddSubgroup.coe_add]
    abel
  rw [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at href
  rw [hm] at hdef
  simp only [AddSubgroup.coe_sub]
  linarith only [href, hdef]

private theorem sample_mixed_cost {X : Config} {θ S : ℝ}
    (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity)
    (hS : 1 ≤ S) (x y : L)
    (hx : ‖x.val‖ ≤ S) (hy : ‖y.val‖ ≤ S) (hxy : ‖(x + y).val‖ ≤ S) :
    |P.strain θ * doubleSq (A.field P) x y -
        expectation P (fun p =>
          ‖A.obs P p (x + y) - A.obs P p x - A.obs P p y‖ ^ 2)| ≤
      10 ^ 63 * S ^ 12 * (θ * P.strain θ + P.badMass θ) := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  calc
    _ ≤ 9 * (10 ^ 61 * S ^ 10) * P.badMass θ := by
      rw [A.doubleSq_sample P x y]
      refine sample_scale_cost (K := 9) P hd A.pos A.small hS
        (fun p => ‖A.obs P p (x + y) - A.obs P p x - A.obs P p y‖ ^ 2)
        (by norm_num) ?_
      intro p
      rw [abs_of_nonneg (sq_nonneg _)]
      have hn :
          ‖A.obs P p (x + y) - A.obs P p x - A.obs P p y‖ ≤
            3 * sampleError P θ S p := by
        linarith only [
          norm_sub_le (A.obs P p (x + y) - A.obs P p x) (A.obs P p y),
          norm_sub_le (A.obs P p (x + y)) (A.obs P p x),
          A.obs_bound P p hS hxy, A.obs_bound P p hS hx, A.obs_bound P p hS hy]
      calc
        _ ≤ (3 * sampleError P θ S p) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = _ := by ring
    _ ≤ _ := by
      have hk : (9 : ℝ) * 10 ^ 61 ≤ 10 ^ 63 := by norm_num
      have hp : S ^ 10 ≤ S ^ 12 := pow_le_pow_right₀ hS (by norm_num)
      have hb : P.badMass θ ≤ θ * P.strain θ + P.badMass θ :=
        le_add_of_nonneg_left (mul_nonneg A.pos.le (P.strain_nonneg θ))
      rw [← mul_assoc (9 : ℝ)]
      exact mul_le_mul (mul_le_mul hk hp (by positivity) (by positivity))
        hb (P.badMass_nonneg θ) (by positivity)

private theorem sample_parallelogram_bound {a b c d e f g m t B : ℝ}
    (hid : c + g + m = a + e + (b + f))
    (he : |e - a| ≤ B) (hf : |f - b| ≤ B)
    (hg : |g - d| ≤ B) (ht : |t - m| ≤ B) :
    |c + d - 2 * a - 2 * b + t| ≤ 4 * B := by
  rw [abs_le] at he hf hg ht ⊢
  constructor
  · linarith only [hid, he.1, hf.1, hg.2, ht.1]
  · linarith only [hid, he.2, hf.2, hg.1, ht.2]

theorem Atlas.parallelogram {X : Config} {θ : ℝ} {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (hd : X.HalfDensity) (R : ℝ) (hR : 0 ≤ R)
    (w u : E4) (hw : w ∈ D4) (hu : u ∈ D4) (hwR : ‖w‖ ≤ R) (huR : ‖u‖ ≤ R) :
    |(A.data P).z (w + u) + (A.data P).z (w - u) - 2 * (A.data P).z w - 2 * (A.data P).z u +
        P.strain θ * doubleSq (A.field P) (latticePoint w) (latticePoint u)| ≤
      10 ^ 70 * (1 + R) ^ 12 * (θ * P.strain θ + P.badMass θ) := by
  let x : L := ⟨w, hw⟩
  let y : L := ⟨u, hu⟩
  have hx : latticePoint w = x := latticePoint_coe x
  have hy : latticePoint u = y := latticePoint_coe y
  have hadd : latticePoint (w + u) = x + y := latticePoint_coe (x + y)
  have hsub : latticePoint (w - u) = x - y := latticePoint_coe (x - y)
  have hz (v : E4) : (A.data P).z v = A.changeSq P (latticePoint v) := rfl
  simp only [hz, hx, hy, hadd, hsub]
  let S : ℝ := 2 * (1 + R)
  have hS : 1 ≤ S := by
    unfold S
    linarith only [hR]
  have hRS : R ≤ S := by
    unfold S
    linarith only [hR]
  have hxS : ‖x.val‖ ≤ S := hwR.trans hRS
  have hyS : ‖y.val‖ ≤ S := huR.trans hRS
  have haddS : ‖(x + y).val‖ ≤ S := by
    change ‖w + u‖ ≤ 2 * (1 + R)
    linarith only [norm_add_le w u, hwR, huR]
  have hsubS : ‖(x - y).val‖ ≤ S := by
    change ‖w - u‖ ≤ 2 * (1 + R)
    linarith only [norm_sub_le w u, hwR, huR]
  have he := Atlas.edge_change ha hd hS (x + y) y haddS hyS
    (by
      rw [add_sub_cancel_right]
      exact hxS)
  have hf := Atlas.edge_change ha hd hS (x + y) x haddS hxS
    (by
      rw [add_sub_cancel_left]
      exact hyS)
  rw [add_sub_cancel_right] at he
  rw [add_sub_cancel_left] at hf
  have hg := Atlas.edge_change ha hd hS x y hxS hyS hsubS
  have ht := sample_mixed_cost A P hd hS x y hxS hyS haddS
  have hcost : 0 ≤ θ * P.strain θ + P.badMass θ :=
    add_nonneg (mul_nonneg A.pos.le (P.strain_nonneg θ)) (P.badMass_nonneg θ)
  calc
    _ ≤ 4 * (10 ^ 63 * S ^ 12 * (θ * P.strain θ + P.badMass θ)) :=
      sample_parallelogram_bound (sample_parallelogram_identity A P x y) he hf hg ht
    _ = (4 * 10 ^ 63 * 2 ^ 12) * (1 + R) ^ 12 *
        (θ * P.strain θ + P.badMass θ) := by
      simp only [S, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hcost

end FourierGaps
