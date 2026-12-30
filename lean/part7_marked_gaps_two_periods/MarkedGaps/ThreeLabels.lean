-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.PlanarBound
public import MarkedGaps.Shape

/-!
# Simultaneous tests on the two labels and their quotient
Version 1.00. The Fourier gaps yield all disk and sector estimates for one common sequence of coefficients.
-/
@[expose] public section
noncomputable section

namespace MarkedGaps.ThreeLabels
open Filter MeasureTheory Metric Window Bessel Projections Moving Spectral Planar WeakLimit Real
open scoped ComplexConjugate

variable {X : Marked} {u h k e : ℝ} {w v c : X.Site → ℂ}

structure Data (X : Marked) (w v : X.Site → ℂ) (u h k e : ℝ) : Prop where
  hu : 0 < u
  gap : X.Gap (fun _=>1) 1 u
  hw : ∀ i, ‖w i‖ = 1
  hv : ∀ i, ‖v i‖ = 1
  gw : X.Gap w h 0
  gv : X.Gap v k 0
  gd : X.Gap (fun i => w i * conj (v i)) e 0

variable (d : Data X w v u h k e)
include d

theorem gap_ratio : X.Gap (fun i => w i * conj (w i * conj (v i))) k 0 := by
  have hw : (fun i => w i * conj (w i * conj (v i))) = v := by
    funext i
    rw [map_mul,starRingEnd_self_apply,← mul_assoc,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,d.hw]
    simp
  rw [hw]
  exact d.gv

theorem joint (hc : Normalized X u c) :
    MarkedGaps.Joint.Bessel (spectrum X w c u)
      (spectrum X (fun i => w i * conj (v i)) c u) k :=
  Bessel.joint d.hu d.gap hc d.hw (unit_quotient d.hw d.hv) (gap_ratio d)

theorem double (hc : Normalized X u c) (s t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hst : s+t ≤ e) :
    π/4 + (gainAt (spectrum X w c u) s + gainAt (spectrum X v c u) t) ≤ u := by
  have hj := FiniteJoint.joint d.hu d.gap d.hw d.hv d.gd (narrow_ball _ hs')
    (narrow_ball _ ht') (cross_ball hst)
  have hi := three d.hu d.gap hc d.hw d.hv (by simp : ∀ _ : X.Site, ‖(1:ℂ)‖ = 1)
    hs hs' ht ht' (by norm_num) (le_refl (1/2)) hj
  simp only [map_one,mul_one] at hi
  simp_rw [swap_area s (1/2), swap_area t (1/2)] at hi
  unfold gainAt
  linarith

theorem small (hc : Normalized X u c) (s t : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hfit : Fits s h) :
    π*((1/2)^2+s^2+t^2) -
      (∫ ξ, overlap s t ξ ∂(spectrum X (fun i => w i * conj (v i)) c u)) -
      (∫ ξ, overlap (1/2) t ξ ∂(spectrum X v c u)) ≤ u := by
  have hx : Cross (ball 0 s) (ball 0 (1/2)) h := by
    rcases hfit with rfl|hh
    · simp [Cross]
    · exact cross_ball (by linarith)
  have h1 : ∀ _ : X.Site, ‖(1:ℂ)‖ = 1 := by simp
  have hj := FiniteJoint.joint d.hu d.gap d.hw h1 (k := h) (by simpa using d.gw)
    (narrow_ball _ hs') (narrow_ball _ le_rfl) hx
  have hi := three d.hu d.gap hc d.hw h1 d.hv hs hs' (by norm_num) le_rfl ht ht' hj
  simp only [one_mul] at hi
  rw [conjugate_overlap hc d.hv] at hi
  linarith

theorem approximate (n : ℕ) : Approx (spec X u w n) (spec X u v n)
    (spec X u (fun i => w i * conj (v i)) n) h k e u (width n) := by
  have hc := normal d.gap n
  exact ⟨Bessel.gap (width_pos n) d.gw,Bessel.gap (width_pos n) d.gv,
    Bessel.gap (width_pos n) d.gd,cap d.hu d.gap d.hw n,cap d.hu d.gap d.hv n,
    cap d.hu d.gap (unit_quotient d.hw d.hv) n,joint d hc,
    fun _ hs hs' => one d.hu d.gap hc d.hw hs hs',double d hc,
    fun s t hs hs' ht ht' hfit _ => small d hc s t hs hs' ht ht' hfit⟩

theorem exact_estimates (hh : h ≤ 2) (hk : k ≤ 2) (he : e ≤ 2) :
    ∃ (φ : ℕ → ℕ) (μ ν ρ : Measure Plane), StrictMono φ ∧
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ IsFiniteMeasure ρ ∧
      LocalLimit (spec X u w ∘ φ) μ ∧ LocalLimit (spec X u v ∘ φ) ν ∧
      LocalLimit (spec X u (fun i => w i * conj (v i)) ∘ φ) ρ ∧
      Estimates μ ν ρ h k e u := by
  have h1 := local_finite d.gap d.hw
  have h2 := local_finite d.gap d.hv
  have h3 := local_finite d.gap (unit_quotient d.hw d.hv)
  exact simultaneous hh hk he width_zero (approximate d)

end MarkedGaps.ThreeLabels
