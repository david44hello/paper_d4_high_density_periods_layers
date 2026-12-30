-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CoreSites

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

variable {X : Config} {θ r R : ℝ}

theorem Presentation.coreBall_bound (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hr : 0 ≤ r) :
    P.siteMean (fun i => if P.CoreBall θ r i then 0 else 1) ≤
      6 * (1 + (2 * r + 1) ^ 4) * P.badMass θ := by
  let w (i : X.Site) : ℝ := if P.Core θ i then 0 else 1
  let f (i : X.Site) : ℝ := ∑' j, X.send θ r w i j
  have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
      w (P.label (i,m)) = w (P.label (i,0)) := by
    simp only [w, P.core_shift hd θ i m]
  have hw0 (i : X.Site) : 0 ≤ w i := by
    unfold w
    split
    · exact le_rfl
    · exact zero_le_one
  have hf (i j : X.Site) : 0 ≤ X.send θ r w i j := by
    unfold Config.send
    split
    · exact hw0 j
    · exact le_rfl
  have hb (i : X.Site) :
      (if P.CoreBall θ r i then (0 : ℝ) else 1) ≤ w i + f i := by
    have hp : 0 ≤ f i := tsum_nonneg (hf i)
    split
    · exact add_nonneg (hw0 i) hp
    · rename_i hi
      by_cases hc : P.Core θ i
      · have hv : X.Visible θ i := P.core_visible θ i hc
        unfold Presentation.CoreBall at hi
        push Not at hi
        obtain ⟨j, hj, hj'⟩ := hi
        have h1 : X.send θ r w i j = 1 := by
          simp [Config.send, hv, hj, w, hj']
        refine le_trans (b := f i) ?_ (le_add_of_nonneg_left (hw0 i))
        exact h1.symm.trans_le
          ((Config.send_summable θ r w i).le_tsum j (fun k _ => hf i k))
      · have hwi : w i = 1 := ite_eq_right hc
        rw [hwi]
        exact le_add_of_nonneg_right hp
  have hu : P.siteMean w ≤ 6 * P.badMass θ := P.outside_core hd θ
  have hv : P.siteMean f ≤ (2 * r + 1) ^ 4 * P.siteMean w :=
    P.siteMean_send hθ hs hr w hw0 hw
  calc
    _ ≤ P.siteMean w + P.siteMean f := by
      unfold Presentation.siteMean
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hb (P.label (i,0))) (by positivity)
    _ ≤ P.siteMean w + (2 * r + 1) ^ 4 * P.siteMean w :=
      add_le_add le_rfl hv
    _ = (1 + (2 * r + 1) ^ 4) * P.siteMean w := by
      rw [add_mul, one_mul]
    _ ≤ (1 + (2 * r + 1) ^ 4) * (6 * P.badMass θ) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

theorem Presentation.CoreBall.reliable {P : Presentation X} {i : X.Site}
    (hi : P.CoreBall θ (40 * R + 7) i)
    (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1) :
    X.Reliable θ R i := by
  have he : X.radiusError θ (40 * R) i ≤ 8 * θ := min_le_left _ _
  refine ⟨hi.clear, le_trans ?_ hsmall⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (sq_nonneg R)

theorem Atlas.coreBall_link (A : Atlas X θ) {P : Presentation X} {i : X.Site}
    (hr : 1 ≤ R) (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1)
    (hi : P.CoreBall θ (40 * R + 7) i)
    (g : latticeAut) (v : L) (hv : ‖v.val‖ ≤ R) :
    ∃ (j : X.Site) (f : latticeAut), A.Link v i g j f ∧
      ‖X.pos j - X.pos i - A.axes i g v‖ ≤
        4 * 10 ^ 8 * X.radiusError θ (40 * R) i * R ^ 2 ∧
      ∀ u : L, ‖A.axes j f u - A.axes i g u‖ ≤
        2 * 10 ^ 7 * X.radiusError θ (40 * R) i * R * ‖u.val‖ :=
  A.reliable_link hr (hi.reliable hsmall) g v hv

theorem Atlas.coreBall_delta (A : Atlas X θ) {P : Presentation X} {i : X.Site}
    (hr : 1 ≤ R) (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1)
    (hi : P.CoreBall θ (40 * R + 7) i)
    (g : latticeAut) (v : L) (hv : ‖v.val‖ ≤ R) :
    ‖A.delta i g v‖ ≤ 4 * 10 ^ 8 * (8 * θ) * R ^ 2 := by
  refine (A.reliable_delta hr (hi.reliable hsmall) g hv).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (X.radiusError_bounds A.pos (40 * R) i).2 (by positivity))
    (sq_nonneg R)

theorem coreBall_sampleError {P : Presentation X} (p : Sample P)
    (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1)
    (hi : P.CoreBall θ (40 * R + 7) (P.label (p.1,0))) :
    sampleError P θ R p ≤ 10 ^ 9 * (8 * θ) * R ^ 2 := by
  rw [sampleError, ite_eq_left (hi.reliable hsmall)]
  have he : X.radiusError θ (40 * R) (P.label (p.1,0)) ≤ 8 * θ :=
    min_le_left _ _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (sq_nonneg R)

theorem Presentation.coreBall_missing (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hr : 1 ≤ R)
    (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1) :
    P.siteMean (fun i => if P.CoreBall θ (40 * R + 7) i then 0 else 1) ≤
      10 ^ 9 * R ^ 4 * P.badMass θ := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hR2 : 1 ≤ R ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hr 2
  have hs : θ ≤ 1 / 10000000 := by
    have hh := mul_le_mul_of_nonneg_left hR2
      (show 0 ≤ 10 ^ 12 * (8 * θ) by positivity)
    linarith only [hh, hsmall]
  have h95 : (2 * (40 * R + 7) + 1) ^ 4 ≤ 95 ^ 4 * R ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) 4
  have hR4 : 1 ≤ R ^ 4 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hr 4
  refine (P.coreBall_bound hd hθ hs (by positivity : 0 ≤ 40 * R + 7)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (P.badMass_nonneg θ)
  linarith only [h95, hR4]

theorem Presentation.core_failure_bound (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hr : 1 ≤ R)
    (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1) :
    P.siteMean (fun i => if X.Reliable θ R i then 0 else 1) ≤
      10 ^ 9 * R ^ 4 * P.badMass θ := by
  have hpoint (i : X.Site) :
      (if X.Reliable θ R i then (0 : ℝ) else 1) ≤
        (if P.CoreBall θ (40 * R + 7) i then (0 : ℝ) else 1) := by
    by_cases hi : P.CoreBall θ (40 * R + 7) i
    · simp only [ite_eq_left hi, ite_eq_left (hi.reliable hsmall), le_refl]
    · rw [ite_eq_right hi]
      split
      · exact zero_le_one
      · exact le_rfl
  refine le_trans ?_ (P.coreBall_missing hd hθ hr hsmall)
  unfold Presentation.siteMean
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hpoint (P.label (i,0))) (by positivity)

def Atlas.CoreAvailable (A : Atlas X θ) (R : ℝ) (i : X.Site) : Prop :=
  X.Reliable θ R i ∧
    ∀ (g : latticeAut) (v : L), ‖v.val‖ ≤ R →
      (∃ (j : X.Site) (f : latticeAut), A.Link v i g j f) ∧
        ‖A.delta i g v‖ ≤ 4 * 10 ^ 8 * (8 * θ) * R ^ 2

theorem Atlas.core_available (A : Atlas X θ) {P : Presentation X} {i : X.Site}
    (hr : 1 ≤ R) (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1)
    (hi : P.CoreBall θ (40 * R + 7) i) :
    A.CoreAvailable R i := by
  refine ⟨hi.reliable hsmall, ?_⟩
  intro g v hv
  obtain ⟨j, f, e, _, _⟩ := A.coreBall_link hr hsmall hi g v hv
  exact ⟨⟨j, f, e⟩, A.coreBall_delta hr hsmall hi g v hv⟩

theorem Atlas.core_missing_mass (A : Atlas X θ) (P : Presentation X)
    (hd : X.HalfDensity) (hr : 1 ≤ R)
    (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1) :
    P.siteMean (fun i => if A.CoreAvailable R i then 0 else 1) ≤
      10 ^ 9 * R ^ 4 * P.badMass θ := by
  have hpoint (i : X.Site) :
      (if A.CoreAvailable R i then (0 : ℝ) else 1) ≤
        (if P.CoreBall θ (40 * R + 7) i then (0 : ℝ) else 1) := by
    by_cases hi : P.CoreBall θ (40 * R + 7) i
    · have ha : A.CoreAvailable R i := A.core_available hr hsmall hi
      simp only [ite_eq_left hi, ite_eq_left ha, le_refl]
    · rw [ite_eq_right hi]
      split
      · exact zero_le_one
      · exact le_rfl
  refine le_trans ?_ (P.coreBall_missing hd A.pos hr hsmall)
  unfold Presentation.siteMean
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hpoint (P.label (i,0))) (by positivity)

end FourierGaps
