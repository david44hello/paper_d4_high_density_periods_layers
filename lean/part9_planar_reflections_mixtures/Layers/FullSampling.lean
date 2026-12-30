-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.ScalarLift
public import Layers.FiniteNorm
public import Layers.Windows

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open FourierTransform MeasureTheory Sampling ContinuousLinearMap
open scoped InnerProduct ComplexConjugate SchwartzMap ENNReal

namespace MarkTests

/-- Full weighted scalar sampling in Z II. The product clause is the
Fourier convolution formula for smooth interior approximations. There
is no selected set, family of marks or diffraction limit in these data. -/
structure FullSample {X : Config} (D : PlanarLayerDecomp X) where
  A : Set E2 → ScalarSpace →L[ℂ] ScalarSamples D.Layer
  contraction : ∀ G, Region G → ∀ f, ‖A G f‖ ≤ ‖f‖
  smooth : ∀ {G J}, Region G → Region J → ∀ {d}, Cross G J (radius d) →
    ∀ f g, ∃ a b : ℕ → ScalarSpace, Tendsto (fun n => A G (a n)) atTop (𝓝 (A G f)) ∧
      Tendsto (fun n => A J (b n)) atTop (𝓝 (A J g)) ∧
      ∀ n, ∃ φ : 𝓢(E2,ℂ), Test d φ ∧
        ∀ i, A J (b n) i * conj (A G (a n) i) =
          (𝓕 φ) (D.transverse i) / ((area2 (D.basis i) / 2 : ℝ) : ℂ)
  diagonal : ∀ r : ℝ, 0 < r → r ≤ 1/2 → ∀ i,
    ‖(A (disk r)).adjoint (lp.single 2 i (1:ℂ))‖ ^ 2 = π * r ^ 2 / (area2 (D.basis i)/2)
  finite : ∀ G, Region G → ∀ w : Finset D.Layer, w.Nonempty →
    ∀ u : ℝ, (∀ i ∈ w, area2 (D.basis i) / 2 = u) → ∀ m : D.Layer → ℂ,
      sectionMeasure D.transverse u w m G =
        ENNReal.ofReal (‖(A G).adjoint (scalarWindow w m)‖ ^ 2 / w.card)

def ZFullSample : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 → Nonempty (FullSample D)

variable {X : Config} {D : PlanarLayerDecomp X} {P : Type}
    (S : FullSample D) (e : P ↪ D.Layer) {u : ℝ}
    (hu : 0 < u) (he : ∀ p, area2 (D.basis (e p)) / 2 = u)

def FullSample.project (S : FullSample D) (e : P ↪ D.Layer) {u : ℝ}
    (hu : 0 < u) (he : ∀ p, area2 (D.basis (e p)) / 2 = u) :
    ScalarSampling (D.transverse ∘ e) u ScalarSpace where
  positive := hu
  A G := restrictSamples e ∘L S.A G
  contract G hG f := (project_bound e (S.A G f)).trans (S.contraction G hG f)
  pairing := by
    intro G J hG hJ d hc m hm hg f g
    obtain ⟨a,b,ha,hb,ht⟩ := S.smooth hG hJ hc f g
    let L := restrictSamples e
    apply pairing_limit (u := u) hm hg ((L.continuous.tendsto _).comp ha)
      ((L.continuous.tendsto _).comp hb)
    intro n
    obtain ⟨φ,hφ,hp⟩ := ht n
    refine ⟨φ,hφ,fun j => ?_⟩
    change S.A J (b n) (e j) * conj (S.A G (a n) (e j)) =
      (𝓕 φ) (D.transverse (e j)) / (u:ℂ)
    rw [hp,he]
  diagonal := by
    intro r hr hr' p
    rw [restrict_single, S.diagonal r hr hr',he]

include hu he in
theorem FullSample.section_eq (S : FullSample D)
    (G : Set E2) (hG : Region G) (w : Finset P) (hw : w.Nonempty) (m : P → ℂ) :
    sectionMeasure (D.transverse ∘ e) u w m G =
      ENNReal.ofReal (‖((S.project e hu he).A G).adjoint (scalarWindow w m)‖ ^ 2 / w.card) := by
  let M := Function.extend e m (fun _ => (0:ℂ))
  have hm (p) : M (e p) = m p := e.injective.extend_apply _ _ _
  have hc (j) (hj : j ∈ w.map e) : area2 (D.basis j)/2 = u := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hj
    exact he p
  have ht := S.finite G hG (w.map e) (by simpa using hw) u hc M
  simp only [sectionMeasure,scalarWindow,Finset.sum_map,Finset.card_map,hm,map_sum] at ht
  have hlin : (S.project e hu he).A G = restrictSamples e ∘L S.A G := rfl
  rw [hlin]
  simp only [sectionMeasure,Function.comp_apply,scalarWindow,map_sum,restrict_single]
  exact ht

def FullSample.sections (S : FullSample D) (e : P ↪ D.Layer) {u : ℝ}
    (hu : 0 < u) (he : ∀ p, area2 (D.basis (e p)) / 2 = u)
    (W : ShortPair.Windows (D.transverse ∘ e)) : Sections (S.project e hu he) where
  w := W.S
  nonempty := W.ne
  localFinite n := sectionMeasure_locallyFinite _ u (W.S n)
  adjoint G hG n := FullSample.section_eq e hu he S G hG (W.S n) (W.ne n)
  testNorm f hc hs hf n := finite_testNorm _ hu _ (W.ne n) f hc hs hf

end MarkTests
end Layers
