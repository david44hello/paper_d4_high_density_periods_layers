-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Window

@[expose] public section
noncomputable section
namespace MarkedGaps.LensIntegral

set_option autoImplicit false

open MeasureTheory Metric Set

/-!
# Integration against the area of overlap

The difference variable is `z = x - y`, so the second window is translated
by `z`. Compactness of the closures gives absolute integrability throughout.
The identities hold for every continuous real-valued function, including
all nonnegative continuous functions.
-/

/-- Each inner integral exists for every fixed first argument. -/
theorem integrableOn_sub_right {F : Set Plane} (bF : Bornology.IsBounded F)
    {f : Plane → ℝ} (hf : Continuous f) (x : Plane) :
    IntegrableOn (fun y => f (x - y)) F := by
  have hc : Continuous (fun y : Plane => f (x - y)) :=
    hf.comp (continuous_const.sub continuous_id)
  exact (hc.continuousOn.integrableOn_compact bF.isCompact_closure).mono_set
    subset_closure

/-- Absolute integrability of the kernel in the coordinates `(x,z)`.
Its support is contained in the image of the product of the two compact
closures under the continuous map `(x,y) ↦ (x,x-y)`. -/
theorem integrable_overlap_kernel {E F : Set Plane}
    (hE : IsOpen E) (hF : IsOpen F)
    (bE : Bornology.IsBounded E) (bF : Bornology.IsBounded F)
    {f : Plane → ℝ} (hf : Continuous f) :
    Integrable
      ({p : Plane × Plane | p.1 ∈ E ∧ p.1 - p.2 ∈ F}.indicator
        (fun p => f p.2))
      ((volume : Measure Plane).prod (volume : Measure Plane)) := by
  let S : Set (Plane × Plane) := {p | p.1 ∈ E ∧ p.1 - p.2 ∈ F}
  let T : Plane × Plane → Plane × Plane := fun p => (p.1, p.1 - p.2)
  have hd : Continuous (fun p : Plane × Plane => p.1 - p.2) :=
    continuous_fst.sub continuous_snd
  have hS : MeasurableSet S :=
    ((hE.preimage continuous_fst).inter (hF.preimage hd)).measurableSet
  have hT : Continuous T := continuous_fst.prodMk hd
  have hK : IsCompact (T '' (closure E ×ˢ closure F)) :=
    (bE.isCompact_closure.prod bF.isCompact_closure).image hT
  have hsub : S ⊆ T '' (closure E ×ˢ closure F) := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    refine ⟨(x, x - z), ⟨subset_closure hx, subset_closure hz⟩, ?_⟩
    change (x, x - (x - z)) = (x, z)
    rw [sub_sub_cancel]
  have hc : Continuous (fun p : Plane × Plane => f p.2) :=
    hf.comp continuous_snd
  have hi : IntegrableOn (fun p : Plane × Plane => f p.2)
      (T '' (closure E ×ˢ closure F))
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    hc.continuousOn.integrableOn_compact hK
  exact (hi.mono_set hsub).integrable_indicator hS

/-- Fubini's theorem for the difference variable, with integrability of
both resulting outer integrands. -/
theorem integrable_and_integral_sub {E F : Set Plane}
    (hE : IsOpen E) (hF : IsOpen F)
    (bE : Bornology.IsBounded E) (bF : Bornology.IsBounded F)
    {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => ∫ y in F, f (x - y)) E ∧
    Integrable (fun z : Plane =>
      volume.real (E ∩ {x | x - z ∈ F}) * f z) ∧
    (∫ x in E, ∫ y in F, f (x - y)) =
      ∫ z : Plane, volume.real (E ∩ {x | x - z ∈ F}) * f z := by
  let S : Set (Plane × Plane) := {p | p.1 ∈ E ∧ p.1 - p.2 ∈ F}
  let k : Plane × Plane → ℝ := S.indicator (fun p => f p.2)
  have hi : Integrable k
      ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    integrable_overlap_kernel hE hF bE bF hf
  have left : (fun x : Plane => ∫ z : Plane, k (x, z)) =
      E.indicator (fun x => ∫ y in F, f (x - y)) := by
    funext x
    let g : Plane → ℝ := fun z => k (x, z)
    have hg : (∫ y : Plane, g (x - y)) = ∫ z : Plane, g z := by
      rw [integral_sub_left_eq_self]
    refine hg.symm.trans ?_
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, ← integral_indicator hF.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change S.indicator (fun p : Plane × Plane => f p.2) (x,x-y) = _
      by_cases hy : y ∈ F
      · have hxy : (x,x-y) ∈ S := ⟨hx,by simpa only [sub_sub_cancel] using hy⟩
        rw [Set.indicator_of_mem hxy,Set.indicator_of_mem hy]
      · have hxy : (x,x-y) ∉ S := fun hh => hy (by simpa only [sub_sub_cancel] using hh.2)
        rw [Set.indicator_of_notMem hxy,Set.indicator_of_notMem hy]
    · simp [g, k, S, Set.indicator, hx]
  have right : (fun z : Plane => ∫ x : Plane, k (x, z)) =
      (fun z : Plane => volume.real (E ∩ {x | x - z ∈ F}) * f z) := by
    funext z
    have hc : Continuous (fun x : Plane => x - z) :=
      continuous_id.sub continuous_const
    have hm : MeasurableSet (E ∩ {x | x - z ∈ F}) :=
      (hE.inter (hF.preimage hc)).measurableSet
    change (∫ x : Plane,
      (E ∩ {x | x - z ∈ F}).indicator (fun _ => f z) x) = _
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
  rw [← integrable_indicator_iff hE.measurableSet,
    ← integral_indicator hE.measurableSet, ← left, ← right]
  exact ⟨hi.integral_prod_left, hi.integral_prod_right,
    (integral_prod k hi).symm.trans (integral_prod_symm k hi)⟩

/-- Integration over two bounded open windows against a function of
their difference equals integration against the area of their overlap. -/
theorem integral_sub_eq_integral_overlap {E F : Set Plane}
    (hE : IsOpen E) (hF : IsOpen F)
    (bE : Bornology.IsBounded E) (bF : Bornology.IsBounded F)
    {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x in E, ∫ y in F, f (x - y)) =
      ∫ z : Plane, volume.real (E ∩ {x | x - z ∈ F}) * f z :=
  (integrable_and_integral_sub hE hF bE bF hf).2.2

/-- Absolute integrability of the overlap area multiplied by the test. -/
theorem integrable_overlap {E F : Set Plane}
    (hE : IsOpen E) (hF : IsOpen F)
    (bE : Bornology.IsBounded E) (bF : Bornology.IsBounded F)
    {f : Plane → ℝ} (hf : Continuous f) :
    Integrable (fun z : Plane =>
      volume.real (E ∩ {x | x - z ∈ F}) * f z) :=
  (integrable_and_integral_sub hE hF bE bF hf).2.1

/-- Translation of the second open disk by the difference variable. -/
theorem sub_mem_ball_zero (z : Plane) (s : ℝ) :
    {x : Plane | x - z ∈ ball (0 : Plane) s} = ball z s := by
  ext x
  rw [mem_ofPred_eq, mem_ball, dist_zero_right, mem_ball, dist_eq_norm]

/-- The disk overlap integrand is absolutely integrable for all real
radii, including the cases in which a disk is empty. -/
theorem integrable_ball_overlap (r s : ℝ)
    {f : Plane → ℝ} (hf : Continuous f) :
    Integrable (fun z : Plane =>
      volume.real (ball (0 : Plane) r ∩ ball z s) * f z) := by
  simpa only [sub_mem_ball_zero] using
    (integrable_overlap
      (E := ball (0 : Plane) r) (F := ball (0 : Plane) s)
      isOpen_ball isOpen_ball isBounded_ball isBounded_ball hf)

/-- The lens integral identity for two open disks centered at zero.
After the change of variables the second disk has center `z`. -/
theorem integral_sub_balls (r s : ℝ)
    {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x in ball (0 : Plane) r, ∫ y in ball (0 : Plane) s, f (x - y)) =
      ∫ z : Plane, volume.real (ball (0 : Plane) r ∩ ball z s) * f z := by
  simpa only [sub_mem_ball_zero] using
    (integral_sub_eq_integral_overlap
      (E := ball (0 : Plane) r) (F := ball (0 : Plane) s)
      isOpen_ball isOpen_ball isBounded_ball isBounded_ball hf)

end MarkedGaps.LensIntegral
