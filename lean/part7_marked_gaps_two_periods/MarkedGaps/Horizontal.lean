-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Orbits
public import MarkedGaps.Window
import MarkedGaps.MatrixProduct
import MarkedGaps.PlanePoisson

/-!
# Horizontal Fourier coefficients of the unit gap
Version 1.00. Isolate one reciprocal frequency with a compactly supported test
and sum over all horizontal translates of each transverse occurrence.

We take the coefficient at `r`. The resulting mark is `Window.wave x r`, with
negative exponent, so the label in the positive-exponent convention is `-r`.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.Horizontal

open FourierGaps D4GaussianOptimality MeasureTheory FourierTransform
open scoped ComplexConjugate InnerProductSpace SchwartzMap ContDiff Topology

variable {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4}

section Tensor

variable (h : PeriodPlane.OrthogonalPlanes a b ih iv)

/-- The Euclidean product of the two planes is isometric to the ambient space. -/
def sumIsometry : WithLp 2 (Plane × Plane) ≃ₗᵢ[ℝ] E4 := by
  let L : WithLp 2 (Plane × Plane) →ₗᵢ[ℝ] E4 :=
    { toLinearMap := ih.toLinearMap.comp (WithLp.fstₗ ..) +
        iv.toLinearMap.comp (WithLp.sndₗ ..)
      norm_map' := by
        intro z
        change ‖ih z.fst + iv z.snd‖ = ‖z‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h.norm_sq_add,
          WithLp.prod_norm_sq_eq_of_L2] }
  refine LinearIsometryEquiv.ofSurjective L fun t => ?_
  obtain ⟨x, y, hxy⟩ := h.jointly_onto t
  exact ⟨WithLp.toLp 2 (x, y), hxy⟩

/-- Ordinary product coordinates for integration and support. -/
def assemble : (Plane × Plane) ≃L[ℝ] E4 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Plane Plane).symm.trans
    (sumIsometry h).toContinuousLinearEquiv

theorem assemble_apply (z : Plane × Plane) : assemble h z = ih z.1 + iv z.2 := rfl

theorem assemble_preserving :
    MeasurePreserving (assemble h) (volume.prod volume) volume :=
  (sumIsometry h).measurePreserving.comp (WithLp.volume_preserving_toLp Plane Plane)

variable (g f : 𝓢(Plane, ℂ))

/-- Product test in the given orthogonal coordinates. -/
def productTest (t : E4) : ℂ := g ((assemble h).symm t).1 * f ((assemble h).symm t).2

theorem productTest_apply (x y : Plane) :
    productTest h g f (ih x + iv y) = g x * f y := by
  change productTest h g f (assemble h (x, y)) = _
  rw [productTest, ContinuousLinearEquiv.symm_apply_apply]

theorem productTest_smooth : ContDiff ℝ ∞ (productTest h g f) :=
  ((g.smooth ⊤).comp (assemble h).symm.contDiff.fst).mul
    ((f.smooth ⊤).comp (assemble h).symm.contDiff.snd)

theorem productTest_support (hg : HasCompactSupport g) (hf : HasCompactSupport f) :
    tsupport (productTest h g f) ⊆ assemble h '' (tsupport g ×ˢ tsupport f) := by
  apply closure_minimal _ ((hg.prod hf).image (assemble h).continuous).isClosed
  intro t ht
  refine ⟨(assemble h).symm t, ?_, (assemble h).apply_symm_apply _⟩
  have hn := Function.mem_support.mp ht
  exact ⟨subset_tsupport g (Function.mem_support.mpr (left_ne_zero_of_mul hn)),
    subset_tsupport f (Function.mem_support.mpr (right_ne_zero_of_mul hn))⟩

theorem productTest_compact (hg : HasCompactSupport g) (hf : HasCompactSupport f) :
    HasCompactSupport (productTest h g f) :=
  ((hg.prod hf).image (assemble h).continuous).of_isClosed_subset
    (isClosed_tsupport _) (productTest_support h g f hg hf)

/-- Orthogonal coordinates preserve volume and split the Fourier character. -/
theorem fourier_productTest (x y : Plane) :
    𝓕 (productTest h g f) (ih x + iv y) = (𝓕 g) x * (𝓕 f) y := by
  rw [SchwartzMap.fourier_coe g, SchwartzMap.fourier_coe f, Real.fourier_eq,
    Real.fourier_eq, Real.fourier_eq, ← integral_prod_mul,
    ← (assemble_preserving h).integral_comp
      (assemble h).toHomeomorph.isClosedEmbedding.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  rw [assemble_apply, productTest_apply, h.inner_add, neg_add, AddChar.map_add_eq_mul]
  simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul]
  ring

end Tensor

variable {X : Config} {p q v w : Plane}

section Localization

/-- A transverse point in the open disk at label `r` gives a point in the
open ambient ball. This also covers the empty disk when `1 ≤ ‖r‖`. -/
theorem mem_unit_ball (h : PeriodPlane.OrthogonalPlanes a b ih iv) {r t : Plane}
    (ht : t ∈ Metric.ball (0 : Plane) (Real.sqrt (max 0 (1 - ‖r‖ ^ 2)))) :
    ih r + iv t ∈ Metric.ball (0 : E4) 1 := by
  rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg t), lt_max_iff] at ht
  have ht' := ht.resolve_left (not_lt.mpr (sq_nonneg _))
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
    h.norm_sq_add]
  linarith only [ht']

/-- Thicken the horizontal slice uniformly over the compact transverse support.
The bump can also be taken inside any prescribed neighborhood of the label. -/
theorem exists_bump (h : PeriodPlane.OrthogonalPlanes a b ih iv) (r : Plane)
    {U : Set Plane} (hU : U ∈ 𝓝 r) {f : 𝓢(Plane, ℂ)} (hf : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball (0 : Plane) (Real.sqrt (max 0 (1 - ‖r‖ ^ 2)))) :
    ∃ g : 𝓢(Plane, ℂ), HasCompactSupport g ∧ g r = 1 ∧ tsupport g ⊆ U ∧
      tsupport (productTest h g f) ⊆ Metric.ball (0 : E4) 1 := by
  have hsub : ({r} : Set Plane) ×ˢ tsupport f ⊆ assemble h ⁻¹' Metric.ball (0 : E4) 1 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x = r at hx
    subst x
    exact mem_unit_ball h (hs hy)
  obtain ⟨V, W, hV, _, hrV, hfW, hVW⟩ := generalized_tube_lemma
    isCompact_singleton hf (Metric.isOpen_ball.preimage (assemble h).continuous) hsub
  obtain ⟨ψ, hψ, hc, hd, _, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Filter.inter_mem hU (hV.mem_nhds (hrV (Set.mem_singleton r))))
  let g : 𝓢(Plane, ℂ) :=
    (hc.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hd)
  have hg : HasCompactSupport g := hc.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hgs : tsupport g ⊆ U ∩ V :=
    (tsupport_comp_subset (g := Complex.ofRealCLM) (map_zero _) ψ).trans hψ
  refine ⟨g, hg, ?_, hgs.trans Set.inter_subset_left, (productTest_support h g f hg hf).trans ?_⟩
  · change (ψ r : ℂ) = 1
    rw [h1, Complex.ofReal_one]
  · rintro _ ⟨z, hz, rfl⟩
    exact hVW (show z ∈ V ×ˢ W from ⟨(hgs hz.1).2, hfW hz.2⟩)

variable (h : PeriodPlane.Coordinates X a b ih iv p q v w)
include h

/-- The shortest reciprocal vector separates every label from all the others. -/
theorem isolate {r : Plane} (hr : r ∈ Submodule.span ℤ ({v, w} : Set Plane))
    {g : 𝓢(Plane, ℂ)} (hs : tsupport g ⊆ Metric.ball r ‖v‖)
    {s : Plane} (hs' : s ∈ Submodule.span ℤ ({v, w} : Set Plane)) (hne : s ≠ r) :
    g s = 0 := by
  by_contra hn
  have hd := Metric.mem_ball.mp (hs (subset_tsupport g (Function.mem_support.mpr hn)))
  rw [dist_eq_norm] at hd
  exact (h.shortest (Submodule.sub_mem _ hs' hr) (sub_ne_zero.mpr hne)).not_gt hd

theorem reciprocal_injective :
    Function.Injective (fun z : ℤ × ℤ => z.1 • v + z.2 • w) := by
  intro z z' hz
  have hp := congrArg (fun t => ⟪t, p⟫_ℝ) hz
  have hq := congrArg (fun t => ⟪t, q⟫_ℝ) hz
  simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_left, real_inner_smul_left,
    h.vp, h.vq, h.wp, h.wq, mul_zero, mul_one, zero_add, add_zero] at hp hq
  exact Prod.ext (Int.cast_injective hp) (Int.cast_injective hq)

end Localization

/-- Reindex the ambient sum by transverse occurrences and horizontal translates.
In particular the whole double series is summable before any regrouping. -/
theorem sum_tensor (hx : X.UnitGap) (h : PeriodPlane.OrthogonalPlanes a b ih iv)
    (D : Orbits.Decomposition X ih iv p q)
    (g f : 𝓢(Plane, ℂ)) (hg : HasCompactSupport g) (hf : HasCompactSupport f)
    (hs : tsupport (productTest h g f) ⊆ Metric.ball (0 : E4) 1) :
    HasSum (fun z : D.Y.Site × (ℤ × ℤ) =>
      (𝓕 g) (D.off z.1 + (z.2.1 : ℝ) • p + (z.2.2 : ℝ) • q) *
        (𝓕 f) (D.Y.pos z.1)) ((1 / 2 : ℂ) * (g 0 * f 0)) := by
  have hc := productTest_compact h g f hg hf
  let F := hc.toSchwartzMap (productTest_smooth h g f)
  have hsum := D.label.hasSum_iff.mpr (hx F hc hs)
  have h0 : F 0 = g 0 * f 0 := by
    change productTest h g f 0 = _
    simpa only [map_zero, add_zero] using productTest_apply h g f 0 0
  rw [h0] at hsum
  refine hsum.congr_fun ?_
  rintro ⟨i, m, n⟩
  rw [Function.comp_apply, D.positions, SchwartzMap.fourier_coe F]
  exact (fourier_productTest h g f _ _).symm

/-- Only one term survives on the reciprocal side of Poisson summation. -/
theorem reciprocal_sum (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    {r : Plane} (hr : r ∈ Submodule.span ℤ ({v, w} : Set Plane))
    {g : 𝓢(Plane, ℂ)} (h1 : g r = 1) (hs : tsupport g ⊆ Metric.ball r ‖v‖)
    (x : Plane) :
    (∑' z : ℤ × ℤ, Window.wave x (z.1 • v + z.2 • w) * g (z.1 • v + z.2 • w)) =
      Window.wave x r := by
  obtain ⟨m, n, he⟩ := Submodule.mem_span_pair.mp hr
  rw [tsum_eq_single (m, n)]
  · simp only [he, h1, mul_one]
  · intro z hz
    have hne : z.1 • v + z.2 • w ≠ r := by
      intro ht
      exact hz (reciprocal_injective h (ht.trans he.symm))
    have hmem : z.1 • v + z.2 • w ∈ Submodule.span ℤ ({v, w} : Set Plane) :=
      Submodule.mem_span_pair.mpr ⟨z.1, z.2, rfl⟩
    rw [isolate h hr hs hmem hne, mul_zero]

section Coefficients

variable (hx : X.UnitGap) (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (D : Orbits.Decomposition X ih iv p q)

include hx h

/-- The coefficient at a reciprocal label. At zero, multiplying the ambient
mass by the covolume gives the transverse intensity. -/
theorem coefficient {r : Plane} (hr : r ∈ Submodule.span ℤ ({v, w} : Set Plane)) :
    D.Y.Gap (fun i => Window.wave (D.off i) r) (Real.sqrt (max 0 (1 - ‖r‖ ^ 2)))
      (if r = 0 then (area a b : ℂ) / 2 else 0) := by
  intro f hf hs
  obtain ⟨g, hg, h1, hgs, hfull⟩ := exists_bump h.toOrthogonalPlanes r
    (Metric.ball_mem_nhds r h.toReducedPair.norm_pos) hf hs
  have hsum := sum_tensor hx h.toOrthogonalPlanes D g f hg hf hfull
  have harea : (area a b : ℂ) ≠ 0 := by exact_mod_cast h.ambient.area_pos.ne'
  have hmass : (area a b : ℂ) * (1 / 2 * (g 0 * f 0)) =
      (if r = 0 then (area a b : ℂ) / 2 else 0) * f 0 := by
    split_ifs with he
    · rw [he] at h1
      rw [h1]
      ring
    · rw [isolate h hr hgs (Submodule.zero_mem _) (Ne.symm he)]
      ring
  rw [← hmass]
  refine (hsum.mul_left (area a b : ℂ)).prod_fiberwise ?_
  intro i
  have hi := PlanePoisson.poisson h.toReducedPair g (D.off i)
  rw [reciprocal_sum h hr h1 hgs] at hi
  have hm := (hi.mul_right ((𝓕 f) (D.Y.pos i))).mul_left (area a b : ℂ)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ harea, one_mul] at hm
  exact hm

/-- The transverse counting measure has the unit gap. -/
theorem unit_gap : D.Y.Gap (fun _ => 1) 1 (area a b / 2) := by
  simpa [Window.wave] using coefficient hx h D (r := 0) (Submodule.zero_mem _)

/-- The same identity with the real intensity cast to the complex scalars. -/
theorem unit_gap_real : D.Y.Gap (fun _ => 1) 1 ((area a b / 2 : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using unit_gap hx h D

/-- A nonzero reciprocal label gives a vanishing marked coefficient. -/
theorem nonzero_gap {r : Plane} (hr : r ∈ Submodule.span ℤ ({v, w} : Set Plane))
    (hne : r ≠ 0) :
    D.Y.Gap (fun i => Window.wave (D.off i) r) (Real.sqrt (max 0 (1 - ‖r‖ ^ 2))) 0 := by
  simpa only [ite_eq_right hne] using coefficient hx h D hr

/-- Integer-coordinate form of the marked gap. -/
theorem label_gap (m n : ℤ) (hne : m • v + n • w ≠ 0) :
    D.Y.Gap (fun i => Window.wave (D.off i) (m • v + n • w))
      (Real.sqrt (max 0 (1 - ‖m • v + n • w‖ ^ 2))) 0 :=
  nonzero_gap hx h D (Submodule.mem_span_pair.mpr ⟨m, n, rfl⟩) hne

/-- The quotient of two distinct reciprocal markings has the gap required
for joint sampling. Either label may be zero. -/
theorem cross_gap {r s : Plane} (hr : r ∈ Submodule.span ℤ ({v, w} : Set Plane))
    (hs : s ∈ Submodule.span ℤ ({v, w} : Set Plane)) (hne : r ≠ s) :
    D.Y.Gap (fun i => Window.wave (D.off i) r * conj (Window.wave (D.off i) s))
      (Real.sqrt (max 0 (1 - ‖r - s‖ ^ 2))) 0 := by
  simpa only [MatrixProduct.wave_sub] using
    nonzero_gap hx h D (Submodule.sub_mem _ hr hs) (sub_ne_zero.mpr hne)

end Coefficients

end MarkedGaps.Horizontal
