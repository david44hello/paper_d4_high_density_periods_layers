-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.MeasurementBound
public import FourierGaps.MeasurementSkew
public import FourierGaps.SampleOverlap

/-!
# Stability of finite measurements
Version 1.00. Subtract the infinitesimal rigid motion before applying the local bound.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

def Measurement.atPatch (a : Measurement) (x : L) (f : L → E4) : ℝ :=
  a.read (movedField (fun v i => f v i) x)

theorem Measurement.atPatch_sub (a : Measurement) (x : L) (f g : L → E4) :
    a.atPatch x (fun v => f v - g v) = a.atPatch x f - a.atPatch x g := by
  let V : Field4 L ℝ := movedField (fun v i => f v i) x
  let W : Field4 L ℝ := movedField (fun v i => g v i) x
  change a.read (V - W) = a.read V - a.read W
  cases a <;> simp only [Measurement.read, map_sub]

theorem Measurement.atPatch_translate (a : Measurement) (x t : L) (f : L → E4) :
    a.atPatch (x+t) f = a.atPatch x (fun v => f (v+t)) := by
  unfold atPatch
  apply congrArg (fun V : Field4 L ℝ => a.read V)
  funext v i
  change f (v+(x+t)) i = f (v+x+t) i
  rw [add_assoc]

theorem Measurement.atPatch_close (a : Measurement) (x : L) :
    ∃ (r C : ℝ), 1 ≤ r ∧ 1 ≤ C ∧ ∀ (f g : L → E4) (c : E4) (B : E4 →ₗ[ℝ] E4)
      (d ε : ℝ), (∀ u v : E4, ⟪B u,v⟫_ℝ + ⟪u,B v⟫_ℝ = 0) → 0 ≤ d → 0 ≤ ε →
      (∀ v : L, ‖v.val‖ ≤ r → ‖f v‖ ≤ d ∧ ‖f v - (c + B v.val) - g v‖ ≤ ε) →
      |a.atPatch x f| ≤ C * d ∧ |a.atPatch x f - a.atPatch x g| ≤ C * ε := by
  obtain ⟨r,C,hr,hc,h⟩ := a.local_bound x
  refine ⟨r,C,hr,hc, fun f g c B d ε hB hd hε hv => ?_⟩
  refine ⟨h f d hd (fun v hv' => (hv v hv').1), ?_⟩
  let f' (v : L) := f v - (c + B v.val)
  have h' : a.atPatch x f = a.atPatch x f' := by
    have hk := a.skew_cancel x c B hB f'
    simpa only [atPatch, f', sub_add_cancel] using hk
  rw [h', ← a.atPatch_sub]
  exact h (fun v => f' v - g v) ε hε (fun v hv' => (hv v hv').2)

private theorem prod_error {s t u v C D R d : ℝ}
    (hc : 1 ≤ C) (hb : 1 ≤ D) (hr : 1 ≤ R) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hs : |s| ≤ C * d) (hu : |u| ≤ D * d)
    (hst : |s - t| ≤ C * (40 * R * d ^ 2)) (huv : |u - v| ≤ D * (40 * R * d ^ 2)) :
    |s * u - t * v| ≤ 2000 * C * D * R ^ 2 * d ^ 3 := by
  have hC := zero_lt_one.trans_le hc
  have hD := zero_lt_one.trans_le hb
  have hR := zero_lt_one.trans_le hr
  have ht : |t| ≤ 41 * C * R * d := by
    have h₁ : |t| ≤ |s| + |s-t| := by
      simpa only [sub_sub_cancel] using abs_sub s (s-t)
    refine (h₁.trans (add_le_add hs hst)).trans ?_
    have h₂ := mul_le_mul_of_nonneg_left (show d ^ 2 ≤ d by nlinarith only [hd,hd']) (show 0 ≤ C * R by positivity)
    linarith only [h₂, mul_le_mul_of_nonneg_right hr (show 0 ≤ C * d by positivity)]
  rw [show s*u - t*v = (s-t)*u + t*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hst hu (abs_nonneg _) (by positivity))
    (mul_le_mul ht huv (abs_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ C * D * R * d ^ 3 by positivity),
    show 0 ≤ C * D * R ^ 2 * d ^ 3 by positivity]

variable {X : Config} {θ : ℝ} {A : Atlas X θ} {P : Presentation X}

def Atlas.readPair (A : Atlas X θ) (P : Presentation X) (a b : Measurement)
    (x y : L) (p : Sample P) :=
  a.atPatch x (A.obs P p) * b.atPatch y (A.obs P p)

theorem pair_close (a b : Measurement) (x y t : L) :
    ∃ (R K : ℝ), 1 ≤ R ∧ 0 ≤ K ∧ ∀ {X : Config} {θ : ℝ} {A : Atlas X θ}
      {P : Presentation X}, A.Periodic P → ∃ e : Equiv.Perm (Sample P), ∀ p : Sample P,
        |A.readPair P a b (x+t) (y+t) p - A.readPair P a b x y (e p)| ≤
          K * sampleError P θ R p ^ 3 := by
  obtain ⟨r,C,hr,hc,ha⟩ := a.atPatch_close x
  obtain ⟨s,D,_,hd,hb⟩ := b.atPatch_close y
  let R := max r s + ‖t.val‖
  have hm := hr.trans (le_max_left r s)
  have hR : 1 ≤ R := hm.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hc' := zero_lt_one.trans_le hc
  have hd' := zero_lt_one.trans_le hd
  refine ⟨R, 2000 * C * D * R ^ 2, hR, by positivity, ?_⟩
  intro X θ A P h
  obtain ⟨e,he⟩ := Atlas.overlap h hm t
  refine ⟨e, fun p => ?_⟩
  obtain ⟨c,B,hB,hv⟩ := he p
  let f (v : L) := A.obs P p (v+t)
  let g := A.obs P (e p)
  let d := sampleError P θ R p
  have hz : 0 ≤ d := sampleError_nonneg A.pos p
  have hR' := zero_lt_one.trans_le hR
  have hε : 0 ≤ 40 * R * d ^ 2 := by positivity
  obtain ⟨hu,hu'⟩ := ha f g c B d _ hB hz hε (fun v h' => hv v (h'.trans (le_max_left _ _)))
  obtain ⟨hw,hw'⟩ := hb f g c B d _ hB hz hε (fun v h' => hv v (h'.trans (le_max_right _ _)))
  rw [Atlas.readPair, Atlas.readPair, Measurement.atPatch_translate a x t,
    Measurement.atPatch_translate b y t]
  exact prod_error hc hd hR hz (sampleError_le A.pos p) hu hw hu' hw'

end FourierGaps
