-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Fields
public import MarkedGaps.AngleResidual
public import MarkedGaps.Concentration

/-!
# Sharpness gives small sampled residuals
Version 1.10. The test agrees with the angular average on the contact circle and vanishes at and beyond the outer radius.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.AverageError
open Filter MeasureTheory Metric Set Real CircleAverage AngleResidual Residual Planar Fields
open scoped ComplexConjugate Topology

variable {X : Marked} {u h s : ℝ} {f : ℝ → ℂ} {C : ℝ} {φ : Test}

def Compatible (h s : ℝ) (φ : Test) (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ (∃ C, ∀ θ, ‖f θ‖ ≤ C) ∧
  (∀ ξ, ‖ξ‖ = h → φ ξ = multiplier s f ξ) ∧
  (∀ ξ, 1/2 + s ≤ ‖ξ‖ → φ ξ = 0)

private theorem integrable_field {q : Plane → ℂ} (hq : Measurable q)
    (hC : ∀ ξ, ‖q ξ‖ ≤ C) (hzero : ∀ ξ, 1 ≤ ‖ξ‖ → q ξ = 0)
    {c : X.Site → ℂ} (hc : Summable c) (i : X.Site) :
    Integrable (fun ξ => q ξ * Window.amp X X.mark c ξ * conj (Window.wave (X.pos i) ξ)) := by
  have ha := WindowLimit.continuous_amp X X.unit hc
  have hw := WindowLimit.continuous_wave (X.pos i)
  have h1 : IntegrableOn (fun ξ => Window.amp X X.mark c ξ * conj (Window.wave (X.pos i) ξ))
      (closedBall 0 1) := (ha.mul hw.star).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h2 : IntegrableOn (fun ξ => q ξ * (Window.amp X X.mark c ξ * conj (Window.wave (X.pos i) ξ)))
      (closedBall 0 1) := Integrable.bdd_mul h1 hq.aestronglyMeasurable (ae_of_all _ hC)
  have he := h2.integrable_indicator measurableSet_closedBall
  refine he.congr (ae_of_all _ fun ξ => ?_)
  dsimp only
  by_cases hξ : ξ ∈ closedBall (0:Plane) 1
  · rw [indicator_of_mem hξ,mul_assoc]
  · have hξ' : 1 < ‖ξ‖ := by simpa using hξ
    rw [indicator_of_notMem hξ,hzero ξ hξ'.le,zero_mul,zero_mul]

private theorem norm_sq_three (x y z : ℂ) :
    ‖x-z‖^2 ≤ 2 * (‖x-y‖^2 + ‖y-z‖^2) := by
  have hle := norm_sub_le_norm_sub_add_norm_sub x y z
  nlinarith [sq_nonneg (‖x-y‖-‖y-z‖),pow_le_pow_left₀ (norm_nonneg _) hle 2]

private theorem test_bound (φ : Test) : ∃ D : ℝ, ∀ ξ, ‖φ ξ‖ ≤ D := by
  obtain ⟨D,hD⟩ := φ.decay 0 0
  exact ⟨D, fun ξ => by simpa using hD.2 ξ⟩

private theorem field_error {c : X.Site → ℂ} (hc : Window.Normalized X u c)
    (hs : 0 < s) (hs' : s ≤ 1/2) (hf : Continuous f) (hf' : ∀ θ, ‖f θ‖ ≤ C)
    (hφ : ∀ ξ, 1/2+s ≤ ‖ξ‖ → φ ξ = 0) (i : X.Site) :
    field X X.mark c u φ i - field X X.mark c u (multiplier s f) i =
    field X X.mark c u (fun ξ => φ ξ - multiplier s f ξ) i := by
  obtain ⟨D,hD⟩ := test_bound φ
  have hi := integrable_field φ.continuous.measurable (fun ξ => hD ξ)
    (fun ξ h => hφ ξ (by linarith)) hc.1 i
  have hj := integrable_field (measurable_multiplier s hf.measurable) (norm_multiplier_le s hf')
    (fun ξ h => multiplier_eq_zero hs.le (by linarith)) hc.1 i
  unfold field
  rw [← mul_sub,← integral_sub hi hj]
  simp only [sub_mul]

def Weighted (X : Marked) (u h s : ℝ) (ψ : ℕ → ℕ) : Prop :=
    ∀ (φ : Test) (f : ℝ → ℂ), Compatible h s φ f →
      ∀ (I : ℕ → Finset X.Site),
      Tendsto (fun n => ∑ i ∈ I n,
        ‖field X X.mark (coeff X (ψ n)) u φ i -
          (∫ θ, f θ ∂angles) * coeff X (ψ n) i * X.mark i‖ ^ 2)
        atTop (𝓝 0)

theorem weighted_of_limit (hp : Peak X u h s) {ψ : ℕ → ℕ} {μ : Measure Plane}
    [IsFiniteMeasure μ] (hψ : Tendsto ψ atTop atTop)
    (hl : WeakLimit.LocalLimit (spec X u X.mark ∘ ψ) μ)
    (hsupp : ∀ᵐ ξ ∂μ, ‖ξ‖ = h ∨ 1/2+s ≤ ‖ξ‖)
    (hsat : (∫ θ, μ.real (Moving.diskAt s θ) ∂angles) = 1) : Weighted X u h s ψ := by
  let η := spec X u X.mark ∘ ψ
  have hgap := hp.admissible.2.1
  have hi : ∀ n, IsLocallyFiniteMeasure (η n) := fun n => local_finite hgap X.unit (ψ n)
  have he := width_zero.comp hψ
  have hg : ∀ n, ∀ᵐ ξ ∂η n, h - width (ψ n) ≤ ‖ξ‖ :=
    fun n => Bessel.gap (width_pos (ψ n)) hp.admissible.2.2
  have hav := Concentration.tendsto_disk_average (η := η) hl hp.inner hp.outer hp.radius hp.small he hg
  rw [hsat] at hav
  rintro φ f ⟨hf,⟨C,hC⟩,heq,hout⟩ I
  let g := fun ξ => φ ξ - multiplier s f ξ
  have hg0 : Tendsto (fun n => ∫ ξ, ‖g ξ‖ ^ 2 ∂η n) atTop (𝓝 0) :=
    Concentration.tendsto_multiplier_error hl hp.inner hp.outer hp.radius hp.small he hg hsupp
      (Concentration.integrable_angles hf) (fun _ _ => φ.continuous.continuousAt) heq hout
  have hlim := ((hg0.const_mul ((coverCount:ℝ)*u)).add
    (((tendsto_const_nhds (x := (1:ℝ))).sub hav).const_mul (C^2*u))).const_mul 2
  rw [sub_self,mul_zero,mul_zero,add_zero,mul_zero] at hlim
  refine squeeze_zero (fun n => Finset.sum_nonneg (fun i _ => sq_nonneg _)) (fun n => ?_) hlim
  obtain ⟨D,hD⟩ := test_bound φ
  have hgb : ∀ ξ, ‖g ξ‖ ≤ D+C := fun ξ => (norm_sub_le _ _).trans
    (add_le_add (hD ξ) (norm_multiplier_le s hC ξ))
  have hgs : Function.support g ⊆ ball 0 1 := by
    intro ξ hξ
    apply mem_ball_zero_iff.mpr
    by_contra! h
    have h' : 1/2+s ≤ ‖ξ‖ := by linarith [hp.small]
    exact hξ (by simp [g,hout ξ h',multiplier_eq_zero hp.radius.le h'])
  have hc := normal hgap (ψ n)
  have h1 := field_le hp.positive hgap hc X.unit
    (φ.continuous.measurable.sub (measurable_multiplier s hf.measurable)) ⟨_,hgb⟩ hgs (I n)
  have h2 := AngleResidual.residual_le hp.radius hp.small hf hC hp.positive hgap hc X.unit (I n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show (0:ℝ) ≤ 2 by norm_num))
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hstep := norm_sq_three (field X X.mark (coeff X (ψ n)) u φ i)
    (field X X.mark (coeff X (ψ n)) u (multiplier s f) i)
    ((∫ θ, f θ ∂angles)*coeff X (ψ n) i*X.mark i)
  rw [field_error hc hp.radius hp.small hf hC hout] at hstep
  exact hstep

theorem weighted_error (hp : Peak X u h s) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Weighted X u h s ψ := by
  obtain ⟨ψ,μ,hψ,hμ,hl,hsupp,hsat⟩ := hp.witness
  exact ⟨ψ,hψ,weighted_of_limit hp hψ.tendsto_atTop hl hsupp hsat⟩

/-- At u = 1 and h = 1/√2, each sequence of indices tending to infinity admits
a refinement with decay. The refinement may depend on the configuration. -/
theorem square_subsequence (hx : X.Admissible 1 (1/√2)) (p : ℕ → ℕ)
    (hp : Tendsto p atTop atTop) :
    ∃ q : ℕ → ℕ, Tendsto (p ∘ q) atTop atTop ∧ Weighted X 1 (1/√2) (1/2) (p ∘ q) := by
  obtain ⟨h₀,h₁⟩ := Radial.one_div_sqrt_two_mem
  have hgap := hx.2.1
  have hi : ∀ n, IsLocallyFiniteMeasure ((spec X 1 X.mark ∘ p) n) := fun n =>
    local_finite hgap X.unit (p n)
  obtain ⟨q,μ,hq,hμ,_,hl⟩ := WeakLimit.exists_localLimit (spec X 1 X.mark ∘ p)
    (fun n => cap zero_lt_one hgap X.unit (p n))
  have ht := hp.comp hq.tendsto_atTop
  have hb : Spectral.Band μ (1/√2) :=
    ⟨hl.ae_gap (by linarith) (width_zero.comp ht) (fun n => Bessel.gap (width_pos (p (q n))) hx.2.2),
      hl.halfDisks (fun n => cap zero_lt_one hgap X.unit (p (q n)))⟩
  have hone : π/4 + Moving.gainAt μ (1/2) ≤ 1 :=
    le_of_tendsto (tendsto_const_nhds.add (Spectral.tendsto_gain hl le_rfl))
      (Eventually.of_forall fun n => Projections.one zero_lt_one hgap
        (normal hgap (p (q n))) X.unit (by norm_num) le_rfl)
  have hg : ∀ᵐ r ∂Moving.radial μ, 1/√2 ≤ r := ae_map_norm_ge μ hb.support
  have hf := Spectral.two_disk hb h₀ hone
  obtain ⟨_,hs,he,_⟩ := Radial.square_equality le_rfl h₁ hg hf (Spectral.angular hb)
  refine ⟨q,ht,weighted_of_limit (peak_square hx) ht hl ?_ ((integral_G_eq μ).symm.trans hs)⟩
  have ha := ae_of_ae_map (μ := μ) (f := fun x : Plane => ‖x‖) (by fun_prop) he
  filter_upwards [ha] with ξ hξ
  exact or_iff_not_imp_right.mpr (fun h => hξ (by linarith))

end MarkedGaps.AverageError
