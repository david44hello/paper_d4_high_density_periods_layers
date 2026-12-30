-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FrameSkew
public import FourierGaps.SampleError
public import FourierGaps.SamplePerm

/-!
# Recenter a labeled patch
Version 1.00. On the original probability space, recentering is a permutation
up to a translation and an infinitesimal rotation, with quadratic error.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Atlas
open D4GaussianOptimality
open scoped InnerProductSpace Classical

variable {X : Config} {θ r : ℝ} {A : Atlas X θ} {P : Presentation X}

theorem overlap (ha : A.Periodic P) (hr : 1 ≤ r) (t : L) :
    ∃ e : Equiv.Perm (Sample P), ∀ p : Sample P,
      let R := r + ‖t.val‖
      let d := sampleError P θ R p
      ∃ (c : E4) (B : E4 →ₗ[ℝ] E4),
        (∀ u v : E4, ⟪B u,v⟫_ℝ + ⟪u,B v⟫_ℝ = 0) ∧
        ∀ w : L, ‖w.val‖ ≤ r →
          ‖A.obs P p (w+t)‖ ≤ d ∧
          ‖A.obs P p (w+t) - (c + B w.val) - A.obs P (e p) w‖ ≤ 40 * R * d ^ 2 := by
  obtain ⟨e, he⟩ := sample_perm ha t
  refine ⟨e, fun p => ?_⟩
  let R := r + ‖t.val‖
  let d := sampleError P θ R p
  have hR : 1 ≤ R := hr.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have ht : ‖t.val‖ ≤ R := le_add_of_nonneg_left (zero_le_one.trans hr)
  have hd : 0 ≤ d := sampleError_nonneg A.pos p
  have hw' (w : L) (hw : ‖w.val‖ ≤ r) : ‖(w+t).val‖ ≤ R :=
    (norm_add_le w.val t.val).trans (add_le_add hw le_rfl)
  let i := P.label (p.1,0)
  by_cases hi : X.Reliable θ R i
  · obtain ⟨q, hq⟩ := A.transport_on_motif (P := P) p hR hi t ht
    have hpq := he _ _ hq
    obtain ⟨n, hlink⟩ := hq
    let j := P.label (q.1,n)
    let Q := (A.rotation j q.2).trans (A.rotation i p.2).symm
    have hQ (v : L) : ‖Q v.val - v.val‖ ≤ d * ‖v.val‖ := by
      obtain ⟨j',g',h',_,hc⟩ := A.reliable_link hR hi p.2 t ht
      obtain ⟨rfl,rfl⟩ := hlink.unique h'
      rw [← (A.rotation i p.2).norm_map (Q v.val - v.val), map_sub]
      have heq : A.rotation i p.2 (Q v.val) = A.rotation j q.2 v.val :=
        (A.rotation i p.2).apply_symm_apply _
      rw [heq, rotation_axes, rotation_axes]
      refine (hc v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have he₀ := (X.radiusError_bounds A.pos (40 * R) i).1
      have heq' : d = 10 ^ 9 * X.radiusError θ (40 * R) i * R ^ 2 := ite_eq_left hi
      rw [heq']
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) he₀)
        (by nlinarith only [hR] : R ≤ R ^ 2) hR'.le (by positivity)
    obtain ⟨B,hB,hmove,hskew⟩ := near_skew Q hd hQ
    refine ⟨A.obs P p t, B, hB, fun w hw => ?_⟩
    have hwR := hw.trans (show r ≤ R from le_add_of_nonneg_right (norm_nonneg _))
    have hwt := hw' w hw
    have htw : ‖(t+w).val‖ ≤ R := by rwa [add_comm]
    obtain ⟨k,f,hk,_,_⟩ := A.reliable_link hR hi p.2 (t+w) htw
    have hinc := hlink.increment hk hR hi ht hwR htw
    rw [delta_shift ha q.1 n, add_comm t w] at hinc
    let z := A.obs P q w
    let a := A.obs P p (w+t)
    let c := A.obs P p t
    have heq : w.val + (a - c) = Q (w.val + z) := hinc
    rw [map_add] at heq
    have ha' : ‖a‖ ≤ d := A.obs_bound P p hR hwt
    have hc' : ‖c‖ ≤ d := A.obs_bound P p hR ht
    have hz : ‖z‖ ≤ 6 * R * d := by
      rw [← Q.norm_map z, show Q z = (a - c) - (Q w.val - w.val) by
          rw [← add_sub_cancel_left (Q w.val) (Q z), ← heq]; abel]
      refine (norm_sub_le _ _).trans ((add_le_add
        ((norm_sub_le _ _).trans (add_le_add ha' hc')) (hmove w.val)).trans ?_)
      linarith only [mul_le_mul_of_nonneg_left hwR hd, mul_le_mul_of_nonneg_right hR hd]
    refine ⟨ha', ?_⟩
    rw [hpq]
    change ‖a - (c + B w.val) - z‖ ≤ 40 * R * d ^ 2
    rw [show a - (c + B w.val) - z = (Q w.val - w.val - B w.val) + (Q z - z) by
      rw [show a = (Q w.val + Q z) - w.val + c by rw [← heq]; abel]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (hskew w.val) (hmove z)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left hwR (sq_nonneg d),
      mul_le_mul_of_nonneg_left hz hd, mul_nonneg hR'.le (sq_nonneg d)]
  · have hd' : d = 1 := ite_eq_right hi
    refine ⟨0, 0, by simp, fun w hw => ⟨A.obs_bound P p hR (hw' w hw), ?_⟩⟩
    change ‖A.obs P p (w+t) - (0 + (0 : E4 →ₗ[ℝ] E4) w.val) - A.obs P (e p) w‖ ≤
      40 * R * d ^ 2
    rw [hd', LinearMap.zero_apply, add_zero, sub_zero]
    exact (norm_sub_le _ _).trans ((add_le_add (A.delta_bound _ _ _) (A.delta_bound _ _ _)).trans
      (by linarith only [hR]))

end FourierGaps.Atlas
