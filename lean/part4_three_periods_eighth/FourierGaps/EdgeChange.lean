-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.SampleError
public import FourierGaps.SamplePerm

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

def Atlas.edgeChange {X : Config} {θ : ℝ} (A : Atlas X θ) (P : Presentation X)
    (u v : L) : ℝ :=
  expectation P fun p =>
    ‖(u.val + A.obs P p u) - (v.val + A.obs P p v)‖ ^ 2 - ‖(u-v).val‖ ^ 2

private theorem edge_norm_on_motif {X : Config} {θ R : ℝ} {A : Atlas X θ}
    {P : Presentation X} (ha : A.Periodic P) (hr : 1 ≤ R) (p q : Sample P)
    (hi : X.Reliable θ R (P.label (p.1,0))) (u v : L)
    (hu : ‖u.val‖ ≤ R) (hv : ‖v.val‖ ≤ R) (huv : ‖(u-v).val‖ ≤ R)
    (hq : A.OnMotif P v p q) :
    ‖(u.val + A.obs P p u) - (v.val + A.obs P p v)‖ =
      ‖(u-v).val + A.obs P q (u-v)‖ := by
  obtain ⟨n, hlink⟩ := hq
  have he : v + (u-v) = u := by abel
  have hsum : ‖(v + (u-v)).val‖ ≤ R := by
    rw [he]
    exact hu
  obtain ⟨k, f, hnext, _, _⟩ :=
    A.reliable_link hr hi p.2 (v + (u-v)) hsum
  have hinc := Atlas.Link.increment (w := u-v) hlink hnext hr hi hv huv hsum
  rw [he, Atlas.delta_shift ha q.1 n q.2 (u-v)] at hinc
  have hvec : (u.val + A.obs P p u) - (v.val + A.obs P p v) =
      (u-v).val + (A.obs P p u - A.obs P p v) := by
    rw [AddSubgroup.coe_sub]
    abel
  rw [hvec]
  unfold Atlas.obs
  rw [hinc, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

private theorem edge_sq_crude {R : ℝ} (c : ℝ) {x y z : E4}
    (hx : ‖x‖ ≤ 2 * R) (hy : ‖y‖ ≤ 2 * R) (hz : ‖z‖ ≤ 2 * R) :
    |(‖x - y‖ ^ 2 - c) - (‖z‖ ^ 2 - c)| ≤ 100 * R ^ 2 := by
  have hxy : ‖x - y‖ ≤ 4 * R := by
    linarith only [norm_sub_le x y, hx, hy]
  have hxy' := pow_le_pow_left₀ (norm_nonneg (x - y)) hxy 2
  have hz' := pow_le_pow_left₀ (norm_nonneg z) hz 2
  apply abs_le.mpr
  constructor <;>
    linarith only [hxy', hz', sq_nonneg ‖x - y‖, sq_nonneg ‖z‖, sq_nonneg R]

theorem Atlas.edge_change {X : Config} {θ R : ℝ} {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (hd : X.HalfDensity) (hr : 1 ≤ R)
    (u v : L) (hu : ‖u.val‖ ≤ R) (hv : ‖v.val‖ ≤ R) (huv : ‖(u-v).val‖ ≤ R) :
    |A.edgeChange P u v - A.changeSq P (u-v)| ≤
      10 ^ 63 * R ^ 12 * (θ * P.strain θ + P.badMass θ) := by
  obtain ⟨e, he⟩ := Atlas.sample_perm ha v
  let f (p : Sample P) : ℝ :=
    ‖(u.val + A.obs P p u) - (v.val + A.obs P p v)‖ ^ 2 - ‖(u-v).val‖ ^ 2
  let g (p : Sample P) : ℝ :=
    ‖(u-v).val + A.obs P p (u-v)‖ ^ 2 - ‖(u-v).val‖ ^ 2
  let bad (p : Sample P) : ℝ :=
    if X.Reliable θ R (P.label (p.1,0)) then 0 else 1
  have hbound (p : Sample P) (w : L) (hw : ‖w.val‖ ≤ R) :
      ‖w.val + A.obs P p w‖ ≤ 2 * R := by
    have ho : ‖A.obs P p w‖ ≤ 1 / 10 :=
      A.delta_bound (P.label (p.1,0)) p.2 w
    linarith only [norm_add_le w.val (A.obs P p w), hw, ho, hr]
  have hpoint (p : Sample P) :
      |f p - g (e p)| ≤ 100 * R ^ 2 * bad p := by
    by_cases hi : X.Reliable θ R (P.label (p.1,0))
    · obtain ⟨q, hq⟩ := A.transport_on_motif (P := P) p hr hi v hv
      have hn := edge_norm_on_motif ha hr p q hi u v hu hv huv hq
      unfold f g bad
      rw [he p q hq, hn, sub_self, abs_zero]
      simp only [ite_eq_left hi, mul_zero, le_refl]
    · unfold f g bad
      rw [ite_eq_right hi, mul_one]
      exact edge_sq_crude (‖(u-v).val‖ ^ 2)
        (hbound p u hu) (hbound p v hv) (hbound (e p) (u-v) huv)
  have hf : expectation P bad ≤
      10 ^ 60 * R ^ 10 * (θ * P.strain θ + P.badMass θ) :=
    failure_mean P hd A.pos A.small hr
  have hcost : 0 ≤ θ * P.strain θ + P.badMass θ :=
    add_nonneg (mul_nonneg A.pos.le (P.strain_nonneg θ)) (P.badMass_nonneg θ)
  change |expectation P f - expectation P g| ≤ _
  rw [← expectation_perm P g e]
  refine (expectation_diff (P := P) (f := f) (g := fun p => g (e p))
    (z := fun p => 100 * R ^ 2 * bad p) hpoint).trans ?_
  rw [expectation_mul P (100 * R ^ 2) bad]
  calc
    _ ≤ 100 * R ^ 2 * (10 ^ 60 * R ^ 10 * (θ * P.strain θ + P.badMass θ)) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 10 ^ 62 * R ^ 12 * (θ * P.strain θ + P.badMass θ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hcost

end FourierGaps
