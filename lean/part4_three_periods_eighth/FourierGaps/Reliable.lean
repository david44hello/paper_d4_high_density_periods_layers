-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.NearbyTolerance
public import FourierGaps.Recenter

/-!
# A simultaneous chart at a chosen radius
Version 1.00. Impose a smallness test on the accumulated edge errors in addition
to visibility of the sites along every path.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

def Config.Reliable (X : Config) (θ R : ℝ) (i : X.Site) : Prop :=
  X.Clear θ (40 * R + 7) i ∧ 10 ^ 12 * X.radiusError θ (40 * R) i * R ^ 2 ≤ 1

variable {X : Config} {θ R : ℝ} {i : X.Site}

theorem Config.radiusError_bounds (X : Config) (hθ : 0 < θ) (R : ℝ) (i : X.Site) :
    0 ≤ X.radiusError θ R i ∧ X.radiusError θ R i ≤ 8 * θ :=
  ⟨le_min (by positivity) (Real.sqrt_nonneg _), min_le_left _ _⟩

theorem Config.Reliable.controls (h : X.Reliable θ R i) (hθ : 0 < θ)
    (j : X.Site) (hj : dist (X.pos i) (X.pos j) ≤ 40 * R) :
    X.tolerance θ j ≤ X.radiusError θ (40 * R) i := by
  have hv := h.1 j (by linarith)
  refine le_min (X.tolerance_bounds hθ j).2 ?_
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => (X.tolerance θ j) ^ 2)
    (fun _ _ => sq_nonneg _) (Config.mem_nearSites.mpr ⟨hv,hj⟩))

theorem Atlas.reliable_link (A : Atlas X θ) (hr : 1 ≤ R) (h : X.Reliable θ R i)
    (g : latticeAut) (v : L) (hv : ‖v.val‖ ≤ R) :
    ∃ (j : X.Site) (f : latticeAut), A.Link v i g j f ∧
      ‖X.pos j - X.pos i - A.axes i g v‖ ≤ 4 * 10 ^ 8 * X.radiusError θ (40 * R) i * R ^ 2 ∧
      ∀ u : L, ‖A.axes j f u - A.axes i g u‖ ≤
        2 * 10 ^ 7 * X.radiusError θ (40 * R) i * R * ‖u.val‖ := by
  let E := X.radiusError θ (40 * R) i
  have he : 0 ≤ E := (X.radiusError_bounds A.pos _ _).1
  have hR : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨j,f,hd,hp,hq⟩ := A.reach he i g h.1 (h.controls A.pos) v hv
  have hER : 0 ≤ E * R ^ 2 := mul_nonneg he (sq_nonneg R)
  have hsmall : 10 ^ 12 * E * R ^ 2 ≤ 1 := h.2
  have hf : ‖X.pos j - X.pos i - A.axes i g v‖ ≤ 1 / 100 :=
    hp.trans (by linarith)
  have hu : 2 * 10 ^ 7 * E * R ≤ 1 / 10 := by
    have h1 := mul_le_mul_of_nonneg_left (show R ≤ R ^ 2 by nlinarith) he
    linarith
  refine ⟨j, f, ⟨h.1.visible (by linarith), h.1 j (by linarith),
    hf.trans (by norm_num), ?_, fun w => (hq w).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))⟩, hp, hq⟩
  have hneg : A.axes j f (-v) = - A.axes j f v := by
    rw [Atlas.axes, map_neg, AddSubgroup.coe_neg, map_neg]
    rfl
  rw [hneg, show X.pos i - X.pos j - -A.axes j f v =
    (A.axes j f v - A.axes i g v) - (X.pos j - X.pos i - A.axes i g v) by abel]
  refine (norm_sub_le _ _).trans ((add_le_add (hq v) hf).trans ?_)
  have hh := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * 10 ^ 7 * E * R)
  linarith

end FourierGaps
