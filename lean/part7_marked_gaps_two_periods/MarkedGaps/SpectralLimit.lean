-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Overlap
public import MarkedGaps.WeakLimit

/-!
# Simultaneous limits of three spectral measures
Version 1.00. Only overlaps and masses of bounded open sets enter the limit. The lost radius goes to zero.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Spectral
open MeasureTheory Metric Filter Real WeakLimit Moving
open scoped Topology

/-- The three-projection estimate before the last overlap is removed. -/
structure Approx (μ ν ρ : Measure Plane) (h k e u ε : ℝ) : Prop where
  first : ∀ᵐ x ∂μ, h - ε ≤ ‖x‖
  second : ∀ᵐ x ∂ν, k - ε ≤ ‖x‖
  diff : ∀ᵐ x ∂ρ, e - ε ≤ ‖x‖
  cap₁ : ∀ z, μ.real (ball z (1/2)) ≤ 1
  cap₂ : ∀ z, ν.real (ball z (1/2)) ≤ 1
  cap₃ : ∀ z, ρ.real (ball z (1/2)) ≤ 1
  joint : Joint.Bessel μ ρ k
  one : ∀ s, 0 ≤ s → s ≤ 1/2 → π/4 + gainAt μ s ≤ u
  two : ∀ s t, 0 ≤ s → s ≤ 1/2 → 0 ≤ t → t ≤ 1/2 → s+t ≤ e →
    π/4 + (gainAt μ s + gainAt ν t) ≤ u
  small : ∀ s t, 0 ≤ s → s ≤ 1/2 → 0 ≤ t → t ≤ 1/2 →
    Fits s h → Fits t k →
    π * ((1/2)^2 + s^2 + t^2) - (∫ ξ, overlap s t ξ ∂ρ) -
      (∫ ξ, overlap (1/2) t ξ ∂ν) ≤ u

variable {a b c : ℕ → Measure Plane} {μ ν ρ : Measure Plane} {h k e u : ℝ} {ε : ℕ → ℝ}

theorem tendsto_overlap (ha : LocalLimit a μ) {s t : ℝ} (hs : s ≤ 1/2) (ht : t ≤ 1/2) :
    Tendsto (fun n => ∫ ξ, overlap s t ξ ∂a n) atTop (𝓝 (∫ ξ, overlap s t ξ ∂μ)) :=
  ha.1 _ (overlap_continuous _ _) (overlap_support hs ht)

theorem tendsto_gain (ha : LocalLimit a μ) {s : ℝ} (hs : s ≤ 1/2) :
    Tendsto (fun n => gainAt (a n) s) atTop (𝓝 (gainAt μ s)) :=
  tendsto_const_nhds.sub (tendsto_overlap ha le_rfl hs)

theorem omitted {s : ℝ} (hs : Fits s k) (hk : ∀ᵐ x ∂ν, k ≤ ‖x‖) :
    (∫ ξ, overlap (1/2) s ξ ∂ν) = 0 := by
  rcases hs with rfl|hs
  · simp [overlap]
  · exact integral_eq_zero_of_ae (hk.mono fun _ hx => disjoint_overlap (hs.trans hx))

theorem estimates_of_limits [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    [∀ n, IsLocallyFiniteMeasure (a n)] [∀ n, IsLocallyFiniteMeasure (c n)]
    (hh : h ≤ 2) (hk : k ≤ 2) (he : e ≤ 2)
    (hε : Tendsto ε atTop (𝓝 0)) (ha : LocalLimit a μ) (hb : LocalLimit b ν)
    (hc : LocalLimit c ρ) (d : ∀ n, Approx (a n) (b n) (c n) h k e u (ε n)) :
    Estimates (μ.restrict (ball 0 2)) ν (ρ.restrict (ball 0 2)) h k e u := by
  have hg := hb.ae_gap hk hε (fun n => (d n).second)
  refine ⟨⟨ha.restrict.ae_gap hh hε (fun n => (d n).first),
      ha.restrict.halfDisks (fun n => (d n).cap₁)⟩,
    ⟨hg,hb.halfDisks (fun n => (d n).cap₂)⟩,
    ⟨hc.restrict.ae_gap he hε (fun n => (d n).diff),
      hc.restrict.halfDisks (fun n => (d n).cap₃)⟩,?_,?_,?_,?_⟩
  · intro E F hE hF bE bF dE dF hcross
    exact ha.joint_le_restrict hc hE hF bE bF (Eventually.of_forall fun n =>
      (d n).joint E F hE hF bE bF dE dF hcross)
  · intro s hs hs'
    exact le_of_tendsto (tendsto_const_nhds.add (tendsto_gain ha.restrict hs'))
      (Eventually.of_forall fun n => (d n).one s hs hs')
  · intro s t hs hs' ht ht' hst
    exact le_of_tendsto (tendsto_const_nhds.add
      ((tendsto_gain ha.restrict hs').add (tendsto_gain hb ht')))
      (Eventually.of_forall fun n => (d n).two s t hs hs' ht ht' hst)
  · intro s t hs hs' ht ht' h₁ h₂
    have hlim := ((tendsto_const_nhds (x := π * ((1/2)^2 + s^2 + t^2))).sub
      (tendsto_overlap hc.restrict hs' ht')).sub (tendsto_overlap hb le_rfl ht')
    rw [omitted h₂ hg,sub_zero] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall fun n => (d n).small s t hs hs' ht ht' h₁ h₂)

theorem simultaneous [∀ n, IsLocallyFiniteMeasure (a n)] [∀ n, IsLocallyFiniteMeasure (b n)]
    [∀ n, IsLocallyFiniteMeasure (c n)]
    (hh : h ≤ 2) (hk : k ≤ 2) (he : e ≤ 2) (hε : Tendsto ε atTop (𝓝 0))
    (d : ∀ n, Approx (a n) (b n) (c n) h k e u (ε n)) :
    ∃ (φ : ℕ → ℕ) (μ ν ρ : Measure Plane), StrictMono φ ∧
      IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧ IsFiniteMeasure ρ ∧
      LocalLimit (a ∘ φ) μ ∧ LocalLimit (b ∘ φ) ν ∧ LocalLimit (c ∘ φ) ρ ∧
      Estimates μ ν ρ h k e u := by
  obtain ⟨p,μ,hp,hm,_,ha⟩ := exists_localLimit a (fun n => (d n).cap₁)
  have : ∀ n, IsLocallyFiniteMeasure ((b ∘ p) n) :=
    fun n => inferInstanceAs (IsLocallyFiniteMeasure (b (p n)))
  obtain ⟨q,ν,hq,hn,_,hb⟩ := exists_localLimit (b ∘ p) (fun n => (d (p n)).cap₂)
  have : ∀ n, IsLocallyFiniteMeasure ((c ∘ (p ∘ q)) n) :=
    fun n => inferInstanceAs (IsLocallyFiniteMeasure (c (p (q n))))
  obtain ⟨r,ρ,hr,ho,_,hc⟩ := exists_localLimit (c ∘ (p ∘ q)) (fun n => (d (p (q n))).cap₃)
  let φ := p ∘ q ∘ r
  have hφ : StrictMono φ := hp.comp (hq.comp hr)
  have ha' : LocalLimit (a ∘ φ) μ := (ha.comp hq).comp hr
  have hb' : LocalLimit (b ∘ φ) ν := hb.comp hr
  have hc' : LocalLimit (c ∘ φ) ρ := hc
  have haI : ∀ n, IsLocallyFiniteMeasure ((a ∘ φ) n) :=
    fun n => inferInstanceAs (IsLocallyFiniteMeasure (a (φ n)))
  have hcI : ∀ n, IsLocallyFiniteMeasure ((c ∘ φ) n) :=
    fun n => inferInstanceAs (IsLocallyFiniteMeasure (c (φ n)))
  exact ⟨φ, μ.restrict (ball 0 2), ν, ρ.restrict (ball 0 2), hφ, inferInstance,hn,inferInstance,
    ha'.restrict,hb',hc'.restrict,
    estimates_of_limits hh hk he (hε.comp hφ.tendsto_atTop) ha' hb' hc' (fun n => d (φ n))⟩

end MarkedGaps.Spectral
