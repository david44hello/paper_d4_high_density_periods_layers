-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Reduction
public import Layers.Gains
public import Layers.Leakage
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open Integer InnerProductGeometry Set MeasureTheory

/-- The measurement in the square test, averaged over the signs.
No gap at e is imposed on this measure. -/
def SquareMeasurement (e p : ℝ) : Prop :=
  ∃ μ : Measure E2, μ {a | ‖a‖ < 0.40} ≠ ⊤ ∧
    μ.real {a | ‖a‖ < e} ≤ p ∧
    μ.real {a | e ≤ ‖a‖ ∧ ‖a‖ < 0.40} ≤ 0.26 * (e / 0.25) ^ 3 ∧
    0.33 * π - 1 ≤ ∫ a, Endpoint.squareOverlap ‖a‖ ∂μ

def Observations (u x y z p : ℝ) : Prop :=
  ScalarTests u x y z p ∧
    (y ≤ 52/100 → 15/16 ≤ z → SquareMeasurement (√(max 0 (1-z))) p)

variable {u x y z θ₀ θ₁ θ₂ d₀ d₁ d₂ : ℝ}

/-- A continuous loss may be replaced by its infimal limit, without taking
a limit of the chosen frames or choosing a common diffraction across ε. -/
theorem gain_limit
    (ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ScalarTests u x y z (Endpoint.loss (d₀+ε) (d₁+ε) (d₂+ε))) :
    ScalarTests u x y z (Endpoint.loss d₀ d₁ d₂) := by
  obtain ⟨_,h⟩ := ht.exists
  refine ⟨h.ordinary,h.single,?_,?_⟩
  · intro s hs hhalf he hh hk
    rw [sub_le_iff_le_add]
    apply Endpoint.loss_limit (F := fun p => u + π * s ^ 2 * p) (by fun_prop)
    exact ht.mono fun ε hε => sub_le_iff_le_add.mp (hε.second s hs hhalf he hh hk)
  · intro s t he ht' hts hs hk hst hhalf
    rw [sub_le_iff_le_add]
    apply Endpoint.loss_limit (F := fun p => u + π * (min s t) ^ 2 * p) (by fun_prop)
    exact ht.mono fun ε hε => sub_le_iff_le_add.mp (hε.third s t he ht' hts hs hk hst hhalf)

theorem triangle_excess_bound {p : ℝ} (S : Shape u x y z)
    (hy : z ≤ 2 / 3 + 1 / 1000) (ht : ScalarTests u x y z p) :
    triExcess (2/3-x,2/3-y,2/3-z) ≤ π * (√(max 0 (1-z))/2)^2 * p := by
  have he : 0 < 1 - z := by linarith
  have hs := ht.second (√(max 0 (1-z))/2) (by positivity)
    (by
      rw [max_eq_right he.le,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
      exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [S.half,S.xy,S.yz]⟩)
    (by linarith)
    ((le_sqrt (by norm_num) (by linarith [S.xy,S.yz])).mpr (by linarith [S.xy,S.yz]))
    ((le_sqrt (by norm_num) (by linarith [S.yz])).mpr (by linarith [S.yz]))
  have hu : 0 < u := lt_of_lt_of_le (by positivity) S.large
  simp only [triExcess, sub_sub_cancel]
  rw [(Endpoint.determinant_forms S.det).1, Real.sqrt_sq (by positivity : 0 ≤ 1/u),
    one_div_one_div]
  linarith only [hs]

theorem scalene_contradiction (hA : YAngleBound) (hD : YDiskBound)
    (hP : YPairBound) (hY : YDerivatives) (ok : Integer.check = true)
    (S : Shape u x y z) (hxz : x < z) (T : TriangleData x y z θ₀ θ₁ θ₂)
    (c₀ : CornerData θ₀ d₀) (c₁ : CornerData θ₁ d₁) (c₂ : CornerData θ₂ d₂)
    (ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Observations u x y z (Endpoint.loss (d₀+ε) (d₁+ε) (d₂+ε))) :
    False := by
  have hp : 0 ≤ Endpoint.loss d₀ d₁ d₂ := by
    unfold Endpoint.loss
    linarith [cos_le_one d₀,cos_le_one d₁,cos_le_one d₂]
  have hcases := section6_retained ok S.half.le S.xy S.yz S.acute.le S.large S.cap
    S.product hD hP (gain_limit (ht.mono fun _ h => h.1)) hp
    (fun {_} h hi ho {_} hv => h.leakage_spec hA hi ho S.xy S.yz S.acute.le
      c₀ c₁ c₂ T.cot₀ T.cot₁ T.cot₂ hv)
  rcases hcases with ⟨hx,hz⟩ | ⟨hy,hz⟩
  · apply Endpoint.triangular_exclusion hx S.xCap hz S.xy S.yz hxz T.icc₀ T.icc₁ T.icc₂
      T.cos₀ T.cos₁ T.cos₂ ⟨c₀.nonneg,c₀.third⟩ ⟨c₁.nonneg,c₁.third⟩
      ⟨c₂.nonneg,c₂.third⟩ hY.1
    · intro t ht
      have hb (w : ℝ) (h₁ : x ≤ w) (h₂ : w ≤ z) : |t * (2/3-w)| ≤ 1/1000 := by
        rw [abs_mul,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
          (abs_le.mpr ⟨by linarith,by linarith⟩)
      exact hY.2 _ _ _ (hb x le_rfl hxz.le) (hb y S.xy S.yz) (hb z hxz.le le_rfl)
    · exact ht.mono fun _ h => triangle_excess_bound S hz h.1
  · let e := √(max 0 (1-z))
    have hu : 0 < u := lt_of_lt_of_le (by positivity) S.large
    obtain ⟨he,he',_,hT,_⟩ := Endpoint.square_of_gain S.half S.xy hy hz S.acute.le hu
      S.cap S.det (e := e) rfl (S.single (by linarith [S.xy]))
    have hze : 1-z ≤ e^2 := by
      unfold e
      rw [Real.sq_sqrt (le_max_left _ _)]
      exact le_max_right _ _
    exact Endpoint.square_exclusion S.half.le S.xy hze he he' hT T.cos₀
      ⟨T.icc₀.1,c₀.hi.le⟩ T.sum ⟨c₀.nonneg,c₀.half⟩ ⟨c₁.nonneg,c₁.quarter⟩
      ⟨c₂.nonneg,c₂.quarter⟩ (r := fun a : E2 => ‖a‖) measurable_norm norm_nonneg
      (ht.mono fun _ h => h.2 hy hz)

end Layers
