-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Assembly

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open MeasureTheory Sampling ContinuousLinearMap
open scoped ENNReal InnerProduct

/-- Local weak compactness on the plane, in the form used in Z II.
There is only one sequence, with no marks, operators or gap hypothesis. -/
def VagueCompactness : Prop :=
  ∀ (μ : ℕ → Measure E2), (∀ n, IsLocallyFiniteMeasure (μ n)) →
    (∀ n c, μ n (Metric.ball c (1/2)) ≤ 4) →
    ∃ (s : ℕ → ℕ) (η : Measure E2), StrictMono s ∧ IsLocallyFiniteMeasure η ∧
      VagueLimit atTop (μ ∘ s) η

theorem finite_common_limit (hc : VagueCompactness) {I : Type}
    (μ : I → ℕ → Measure E2) (hμ : ∀ i n, IsLocallyFiniteMeasure (μ i n))
    (hb : ∀ i n c, μ i n (Metric.ball c (1/2)) ≤ 4) (F : Finset I) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i ∈ F, ∃ η, IsLocallyFiniteMeasure η ∧
      VagueLimit atTop (μ i ∘ s) η := by
  induction F using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨s,hs,hlim⟩ := ih
    obtain ⟨t,η,ht,hη,hv⟩ := hc (μ i ∘ s) (fun n => hμ i (s n)) (fun n => hb i (s n))
    refine ⟨s ∘ t, hs.comp ht, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hm
    · exact ⟨η,hη,hv⟩
    obtain ⟨ν,hν,hv'⟩ := hlim j hm
    exact ⟨ν,hν, fun f hf hfc => (hv' f hf hfc).comp ht.tendsto_atTop⟩

namespace MarkTests

deriving instance Fintype for Edge
deriving instance Fintype for Kind

variable {P : Type} {pos : P → E2} {u : ℝ} {S : ScalarSampling pos u ScalarSpace}

theorem scalar_window_sq (w : Finset P) (m : P → ℂ) :
    ‖scalarWindow w m‖ ^ 2 = ∑ q ∈ w, ‖m q‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [show ⟪scalarWindow w m, scalarWindow w m⟫_ℂ = ∑ q ∈ w, ⟪scalarWindow w m,
      (lp.single 2 q (m q) : ScalarSamples P)⟫_ℂ from inner_sum w _ _, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have he : scalarWindow w m q = m q := by simp [scalarWindow,Pi.single_apply,hq]
  rw [lp.inner_single_right,he,inner_self_eq_norm_sq]

theorem bound_four (D : Sections S) (m : P → ℂ) (hm : ∀ q, ‖m q‖ ≤ 2)
    (n : ℕ) (c : E2) : sectionMeasure pos u (D.w n) m (Metric.ball c (1/2)) ≤ 4 := by
  have hr := ball_region c (le_refl ((1:ℝ)/2))
  rw [D.adjoint _ hr]
  have hb := adjoint_sq_le _ (S.contract _ hr) (scalarWindow (D.w n) m)
  rw [scalar_window_sq] at hb
  have hn := (D.nonempty n).card_pos
  have h4 := Finset.sum_le_sum (s := D.w n) fun q _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hm q) 2
  have hh := (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < (D.w n).card)).mpr
    ((hb.trans h4).trans (show (∑ _ ∈ D.w n, (2:ℝ)^2) ≤ 4 * (D.w n).card from by
      rw [Finset.sum_const,nsmul_eq_mul]; exact le_of_eq (by ring)))
  simpa using ENNReal.ofReal_le_ofReal hh

def Sections.subseq (D : Sections S) (k : ℕ → ℕ) : Sections S where
  w := D.w ∘ k
  nonempty n := D.nonempty (k n)
  localFinite n := D.localFinite (k n)
  adjoint G hG n := D.adjoint G hG (k n)
  testNorm f hc hs hb n := D.testNorm f hc hs hb (k n)

theorem common_sections (hc : VagueCompactness) (D : Sections S)
    {I : Type} [Fintype I] (m : I → P → ℂ) (hb : ∀ i q, ‖m i q‖ ≤ 2) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∃ η, IsLocallyFiniteMeasure η ∧
      VagueLimit atTop (fun n => sectionMeasure pos u ((D.subseq s).w n) (m i)) η := by
  obtain ⟨s,hs,h⟩ := finite_common_limit hc
    (fun i n => sectionMeasure pos u (D.w n) (m i))
    (fun i n => D.localFinite n (m i)) (fun i => bound_four D (m i) (hb i)) Finset.univ
  exact ⟨s,hs,fun i => h i (Finset.mem_univ _)⟩

end MarkTests
end Layers
