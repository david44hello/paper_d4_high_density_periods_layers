-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalDirection
public import FourierGaps.LayerLimit
public import FourierGaps.LayerSeries
public import FourierGaps.GapWitness

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter
open scoped Topology InnerProductSpace Classical

namespace Layers

/-- One occurrence suffices to choose a common unit normal and encode
all the translated layers in the compact family. -/
private theorem encode_translated_of_site (X : Config) (t : E4)
    (u U : ℝ) (N : ℕ → ℕ) (x : X.Site)
    (hl : Layers X u) (hu : u ≤ U)
    (hN : ∀ j : ℕ, ((X.translate t).window j).card ≤ N j) :
    ∃ (v : E4) (F : Family),
      u ∈ Set.Icc (0 : ℝ) U ∧ ‖v‖ = 1 ∧ InBounds N U F ∧
      Valid N u v F ∧ Represents F (X.translate t) := by
  obtain ⟨I, p, b, e, hi, hpar, hb⟩ := hl
  let i₀ := (e.symm x).1
  have hp : 0 < 2 * u :=
    (LayerFrame.covol_pos (hi i₀).1).trans_eq (hi i₀).2
  have hu₀ : 0 < u := by linarith only [hp]
  obtain ⟨v, hv, he⟩ := frame_normal (hi i₀).1
  have hn (i : I) (y : E4)
      (hy : y ∈ Submodule.span ℝ (Set.range (b i))) :
      ⟪v, y⟫_ℝ = 0 := by
    rw [hpar i i₀] at hy
    exact (Set.ext_iff.mp he y).mp hy
  have hpos (i : I) (n : Z3) :
      (X.translate t).pos (e (i, n)) = p i + t + shift (b i) n := by
    change X.pos (e (i, n)) + t = _
    rw [hb, add_right_comm]
  obtain ⟨F, hF, hval, hrep⟩ :=
    encode (X := X.translate t) (u := u) (U := U) (v := v) (N := N)
      (fun i => p i + t) b e hpos hi hn hu hN
  exact ⟨v, F, ⟨hu₀.le, hu⟩, hv, hF, hval, hrep⟩

/-- The geometric extraction in Section 7.5. A nonempty vague limit
of translated parallel lattice layers with bounded common covolumes
is itself a family of parallel lattice layers. Along a subsequence
the covolumes converge to the positive common covolume of the limit.
The shapes and origins may vary independently between layers. -/
theorem subseq_of_vague (U : ℝ) (u : ℕ → ℝ)
    (X : ℕ → Config) (t : ℕ → E4) (Z : Config)
    (hu : ∀ k : ℕ, u k ≤ U)
    (hl : ∀ k : ℕ, Layers (X k) (u k))
    (hv : Config.Vague (fun k => (X k).translate (t k)) Z)
    (hne : Nonempty Z.Site) :
    ∃ (s : ℕ → ℕ) (a : ℝ),
      StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 a) ∧
      0 < a ∧ a ≤ U ∧ Layers Z a := by
  obtain ⟨r, _, hsites⟩ := hv.eventually_site hne
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hsites
  let j : ℕ → ℕ := fun k => k + k₀
  have hj : StrictMono j := by
    intro m n hmn
    change m + k₀ < n + k₀
    omega
  let Y : ℕ → Config := fun k => (X (j k)).translate (t (j k))
  have hv' : Config.Vague Y Z := hv.comp hj.tendsto_atTop
  obtain ⟨N, hN⟩ := uniform_counts hv'
  have hh (k : ℕ) :
      ∃ (v : E4) (F : Family),
        u (j k) ∈ Set.Icc (0 : ℝ) U ∧ ‖v‖ = 1 ∧ InBounds N U F ∧
        Valid N (u (j k)) v F ∧ Represents F (Y k) := by
    have hwindow : ((Y k).window r).Nonempty :=
      hk₀ (j k) (Nat.le_add_left k₀ k)
    obtain ⟨x, _⟩ := hwindow
    exact encode_translated_of_site (X (j k)) (t (j k)) (u (j k)) U N x
      (hl (j k)) (hu (j k)) (hN k)
  choose v F hI hn hi ha hr using hh
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := U)).prod
    ((isCompact_sphere (0 : E4) 1).prod (compact_family N U))
  obtain ⟨⟨a, w, G⟩, hG, s, hs, hlim⟩ :=
    hcompact.tendsto_subseq (x := fun k => (u (j k), v k, F k))
      (fun k => ⟨hI k, by simpa [Metric.mem_sphere] using hn k, hi k⟩)
  have hu' : Tendsto (u ∘ (j ∘ s)) atTop (𝓝 a) :=
    (continuous_fst.tendsto _).comp hlim
  have hw : Tendsto (v ∘ s) atTop (𝓝 w) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have ht : Tendsto (F ∘ s) atTop (𝓝 G) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hval : Valid N a w G :=
    valid_limit hw hu' ht (fun k => ha (s k))
  have hfinite : LocalFiniteness :=
    fun p b hb R => layer_finite p (b := b) hb R
  have hseries : SeriesLimit := @layer_series_limit
  have hrep : Represents G Z :=
    identify hfinite hseries (hv'.comp hs.tendsto_atTop) ht hval
      (u := u ∘ (j ∘ s)) (v := v ∘ s)
      (fun k => ha (s k)) (fun k => hr (s k))
  have hw₁ : ‖w‖ = 1 := by
    have hm : w ∈ Metric.sphere (0 : E4) 1 := hG.2.1
    simpa [Metric.mem_sphere] using hm
  obtain ⟨z⟩ := hne
  obtain ⟨e, he⟩ := hrep
  have ha₀ : 0 < a := hval.pos (e.symm z).1.property
  exact ⟨j ∘ s, a, hj.comp hs, hu', ha₀, hG.1.2,
    unpack hval hw₁ ⟨e, he⟩⟩

end Layers

/-- Density-free geometric layer closure. The unit gap supplies a site
of the limit, and vague convergence supplies sites of the approximants
in a fixed bounded window eventually. -/
theorem layerClosure_without_density (U : ℝ)
    (X : ℕ → Config) (t : ℕ → E4) (Z : Config)
    (hx : ∀ k : ℕ, ∃ u : ℝ, 0 < u ∧ u ≤ U ∧ Layers (X k) u)
    (hv : Config.Vague (fun k => (X k).translate (t k)) Z)
    (hg : Z.UnitGap) :
    ∃ a : ℝ, 0 < a ∧ a ≤ U ∧ Layers Z a := by
  choose u _hu hU hl using hx
  obtain ⟨_, a, _, _, ha, haU, hZ⟩ :=
    Layers.subseq_of_vague U u X t Z hU hl hv (gap_site hg)
  exact ⟨a, ha, haU, hZ⟩

/-- Section 7.5. Parallel lattice layers of common covolume
`2 * u k ≤ 2 * U < 4` converge along a subsequence to whole parallel
layers of common positive covolume `2 * a`, with multiplicities.
The translation-bounded unit-gap limit is rigid by Proposition 3.
No density condition is imposed on the approximating configurations. -/
theorem sharpLayerClosure (U : ℝ) (hU : 2 * U < 4)
    (u : ℕ → ℝ) (X : ℕ → Config) (t : ℕ → E4) (Z : Config)
    (hu : ∀ k : ℕ, 2 * u k ≤ 2 * U)
    (hl : ∀ k : ℕ, Layers (X k) (u k))
    (hv : Config.Vague (fun k => (X k).translate (t k)) Z)
    (hb : Z.TranslationBounded) (hg : Z.UnitGap) :
    ∃ (s : ℕ → ℕ) (a : ℝ),
      StrictMono s ∧ Tendsto (u ∘ s) atTop (𝓝 a) ∧
      0 < a ∧ a ≤ U ∧ Layers Z a ∧ Z.Rigid := by
  have hu' (k : ℕ) : u k ≤ U := by
    linarith only [hu k]
  obtain ⟨s, a, hs, ht, ha, haU, hZ⟩ :=
    Layers.subseq_of_vague U u X t Z hu' hl hv (gap_site hg)
  have ha₂ : a < 2 := by linarith only [haU, hU]
  exact ⟨s, a, hs, ht, ha, haU, hZ,
    varying_classification Z a ha ha₂ hZ hb hg⟩

end FourierGaps
