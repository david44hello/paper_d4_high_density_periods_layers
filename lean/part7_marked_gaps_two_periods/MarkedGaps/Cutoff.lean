-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Tactic
public import MarkedGaps.Fields

@[expose] public section
noncomputable section
namespace MarkedGaps.Cutoff

open scoped ContDiff

/-- Every smooth compactly supported function on the plane is a test. -/
theorem exists_test (f : Plane → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ φ : Fields.Test, (φ : Plane → ℂ) = f :=
  ⟨hc.toSchwartzMap hf, rfl⟩

section

variable {h R : ℝ} (hh : 0 < h) (hR : h < R)

/-- The outer radius leaves a positive margin inside the prescribed ball. -/
def bump : ContDiffBump (0 : Plane) where
  rIn := h
  rOut := (h + R) / 2
  rIn_pos := hh
  rIn_lt_rOut := by linarith only [hR]

/-- The real radial cutoff viewed as a complex Schwartz test. -/
def chi : Fields.Test :=
  ((bump hh hR).hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (bump hh hR).contDiff)

theorem chi_apply (ξ : Plane) :
    chi hh hR ξ = (bump hh hR ξ : ℂ) := rfl

theorem hasCompactSupport_chi : HasCompactSupport (chi hh hR) :=
  (bump hh hR).hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)

theorem tsupport_chi :
    tsupport (chi hh hR) ⊆ Metric.ball (0 : Plane) R := by
  have hs : tsupport (chi hh hR) ⊆ tsupport (bump hh hR) :=
    tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) (bump hh hR)
  rw [(bump hh hR).tsupport_eq] at hs
  exact hs.trans (Metric.closedBall_subset_ball
    (show (h + R) / 2 < R by linarith only [hR]))

theorem chi_eq_one {ξ : Plane} (hξ : ‖ξ‖ ≤ h) :
    chi hh hR ξ = 1 := by
  have hb : bump hh hR ξ = 1 := by
    apply (bump hh hR).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hξ
  rw [chi_apply, hb, Complex.ofReal_one]

theorem chi_zero : chi hh hR 0 = 1 :=
  chi_eq_one hh hR (by simpa only [norm_zero] using hh.le)

end

/-- A compactly supported test inside the open ball, equal to one on the circle. -/
theorem exists_cutoff (h R : ℝ) (hh : 0 < h) (hR : h < R) :
    ∃ χ : Fields.Test, HasCompactSupport χ ∧
      tsupport χ ⊆ Metric.ball (0 : Plane) R ∧
      ∀ ξ : Plane, ‖ξ‖ = h → χ ξ = 1 :=
  ⟨chi hh hR, hasCompactSupport_chi hh hR, tsupport_chi hh hR,
    fun _ hξ => chi_eq_one hh hR hξ.le⟩

section

variable (h : ℝ) (χ : Fields.Test) (hc : HasCompactSupport χ)

/-- Multiply a compactly supported test by the defining polynomial of the circle. -/
def psi : Fields.Test :=
  let q : Plane → ℂ := fun ξ => ((‖ξ‖ ^ 2 - h ^ 2 : ℝ) : ℂ)
  have hsq : ContDiff ℝ ∞ (fun ξ : Plane => ‖ξ‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq Plane).1
  have hsub : ContDiff ℝ ∞ (fun ξ : Plane => ‖ξ‖ ^ 2 - h ^ 2) :=
    hsq.sub contDiff_const
  have hq : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp hsub
  have hk : HasCompactSupport (fun ξ : Plane => q ξ * χ ξ) := hc.mul_left
  hk.toSchwartzMap (hq.mul (χ.smooth ⊤))

theorem psi_apply (ξ : Plane) :
    psi h χ hc ξ = ((‖ξ‖ ^ 2 - h ^ 2 : ℝ) : ℂ) * χ ξ := rfl

theorem tsupport_psi_subset :
    tsupport (psi h χ hc) ⊆ tsupport χ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro ξ hξ
  change psi h χ hc ξ ≠ 0 at hξ
  rw [psi_apply] at hξ
  exact subset_tsupport χ (right_ne_zero_of_mul hξ)

theorem hasCompactSupport_psi : HasCompactSupport (psi h χ hc) :=
  IsCompact.of_isClosed_subset hc.isCompact
    (isClosed_tsupport _) (tsupport_psi_subset h χ hc)

theorem psi_eq_zero {ξ : Plane} (hξ : ‖ξ‖ = h) :
    psi h χ hc ξ = 0 := by
  rw [psi_apply, hξ, sub_self, Complex.ofReal_zero, zero_mul]

end

/-- Positive mass in the unweighted gap forces at least one occurrence. -/
theorem nonempty_site_of_gap (X : Marked) (u : ℝ) (hu : 0 < u)
    (hgap : X.Gap (fun _ => 1) 1 (u : ℂ)) :
    Nonempty X.Site := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : (1 / 2 : ℝ) < 1 := by norm_num
  have hsum := hgap (chi hh hR) (hasCompactSupport_chi hh hR) (tsupport_chi hh hR)
  rw [chi_zero, mul_one] at hsum
  by_contra hempty
  have hz : HasSum (fun _ : X.Site => (0 : ℂ)) (u : ℂ) := by
    refine hsum.congr_fun fun i => ?_
    exact (hempty ⟨i⟩).elim
  exact (Complex.ofReal_ne_zero.mpr hu.ne') (hz.unique hasSum_zero)

end MarkedGaps.Cutoff
