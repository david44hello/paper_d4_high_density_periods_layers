-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# Mixed layers and the endpoint of the shortest squared lengths

In §9 of *Reflections and mixtures*, the index type contains only the layers
of area greater than `√3`. Each `u i` is half an area and `x i` is a squared
shortest reciprocal length. The bound on the effective coefficient must
also cover smaller layers, which may carry the same label.
-/

@[expose] public section
noncomputable section

namespace Layers.Mixed

open Filter
open scoped Topology

variable {I : Type*}

/-- The single-label input from Z, Part II and Part IV §4. The cutoff ensures
`x i - 1/2 ≤ 0.078`. The threshold on `C` covers all the unindexed layers. -/
def SingleLabelBound (u x : I → ℝ) : Prop :=
  ∀ i, x i ≤ 0.578 → ∀ C : ℝ, Real.sqrt 3 / 2 ≤ C → (∀ j, u j ≤ C) →
    ∃ U : ℝ, U ≤ C ∧ 1 - 1.33 * (x i - 1 / 2) ≤ U

/- For the scalar estimate, write the denominator of the lens bound as
`π/2 + t`. Then `sin t = 2a`. The inequality `t ≤ tan t` for nonnegative
`t` gives enough precision on this interval without a series expansion. -/
private theorem lens_angle_bound {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.078)
    (ht : t < Real.pi / 2) (hs : Real.sin t = 2 * a) (hc : 0 ≤ Real.cos t) :
    (1 - 1.33 * a) * (Real.pi / 2 + t) ≤ Real.pi / 2 * Real.cos t := by
  have hsq := Real.sin_sq_add_cos_sq t
  rw [hs] at hsq
  have hc₀ : 0.987 ≤ Real.cos t := by nlinarith only [ha, ha', hc, hsq]
  have hc₁ : 1 - 2.02 * a ^ 2 ≤ Real.cos t := by
    linarith only [hsq, sq_nonneg a,
      mul_nonneg (sub_nonneg.mpr hc₀) (sub_nonneg.mpr (Real.cos_le_one t))]
  have ht' : t ≤ 2.03 * a := by
    rcases le_total t 0 with ht₀ | ht₀
    · exact ht₀.trans (by positivity)
    have htan := Real.le_tan ht₀ ht
    rw [Real.tan_eq_sin_div_cos, hs,
      le_div_iff₀ (by linarith only [hc₀] : 0 < Real.cos t)] at htan
    linarith only [htan, mul_le_mul_of_nonneg_left hc₀ ht₀, ha]
  have hden : Real.pi / 2 + t ≤ Real.pi / 2 * (1 + 1.3 * a) := by
    linarith only [ht', ha, mul_le_mul_of_nonneg_right Real.pi_gt_d2.le ha]
  have hnum : (1 - 1.33 * a) * (1 + 1.3 * a) ≤ Real.cos t := by
    nlinarith only [ha, ha', hc₁]
  calc
    _ ≤ (1 - 1.33 * a) * (Real.pi / 2 * (1 + 1.3 * a)) :=
      mul_le_mul_of_nonneg_left hden (by linarith only [ha'])
    _ = Real.pi / 2 * ((1 - 1.33 * a) * (1 + 1.3 * a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnum (by positivity)

/-- The exact single-label lower bound displayed in §9 implies the
linear estimate used in `SingleLabelBound` on the full cutoff interval. -/
theorem linear_le_lens {x : ℝ} (hx : 1 / 2 ≤ x) (hmax : x ≤ 0.578) :
    1 - 1.33 * (x - 1 / 2) ≤
      Real.pi * Real.sqrt (x * (1 - x)) / (2 * Real.arcsin (Real.sqrt x)) := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hx₁ : x < 1 := by linarith only [hmax]
  have hr : Real.sqrt x < 1 := by simpa using Real.sqrt_lt_sqrt hx₀.le hx₁
  have hp : 0 < Real.arcsin (Real.sqrt x) := by
    simpa using Real.arcsin_lt_arcsin (by norm_num : (-1 : ℝ) ≤ 0)
      (Real.sqrt_pos.2 hx₀) hr.le
  have hsin := Real.sin_arcsin (by linarith only [Real.sqrt_nonneg x] : -1 ≤ Real.sqrt x) hr.le
  let t := 2 * Real.arcsin (Real.sqrt x) - Real.pi / 2
  have ht : t < Real.pi / 2 := by
    dsimp [t]
    linarith only [Real.arcsin_lt_pi_div_two.mpr hr]
  have hs : Real.sin t = 2 * (x - 1 / 2) := by
    dsimp [t]
    rw [Real.sin_sub_pi_div_two, Real.cos_two_mul', hsin, Real.cos_arcsin,
      Real.sq_sqrt hx₀.le, Real.sq_sqrt (sub_nonneg.mpr hx₁.le)]
    ring
  have hc : Real.cos t = 2 * Real.sqrt (x * (1 - x)) := by
    dsimp [t]
    rw [Real.cos_sub_pi_div_two, Real.sin_two_mul, hsin, Real.cos_arcsin,
      Real.sq_sqrt hx₀.le, Real.sqrt_mul hx₀.le]
    ring
  have h := lens_angle_bound (sub_nonneg.mpr hx) (by linarith only [hmax]) ht hs
    (by rw [hc]; positivity)
  rw [hc] at h
  dsimp [t] at h
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.arcsin (Real.sqrt x))]
  linarith only [h]

/-- Use the exact lens estimate for the selected occurrences of each label. -/
theorem SingleLabelBound.of_lens {u x : I → ℝ} (hx : ∀ i, 1 / 2 < x i)
    (h : ∀ i, x i ≤ 0.578 → ∀ C : ℝ, Real.sqrt 3 / 2 ≤ C → (∀ j, u j ≤ C) →
      ∃ U : ℝ, U ≤ C ∧
        Real.pi * Real.sqrt (x i * (1 - x i)) / (2 * Real.arcsin (Real.sqrt (x i))) ≤ U) :
    SingleLabelBound u x := by
  intro i hi C hC hu
  obtain ⟨U, hU, hlens⟩ := h i hi C hC hu
  exact ⟨U, hU, (linear_le_lens (hx i).le hi).trans hlens⟩

theorem inv_sqrt_three_lt_cutoff : 1 / Real.sqrt 3 < 0.578 := by
  rw [div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- Even at the largest admissible squared length the common bound covers
every layer of area at most `√3`. -/
theorem small_layer_lt_bound {m : ℝ} (hm : m ≤ 1 / Real.sqrt 3) :
    Real.sqrt 3 / 2 < 1 - 1.5 * (m - 1 / 2) := by
  have hs : Real.sqrt 3 < 1.75 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [hs, hm, inv_sqrt_three_lt_cutoff]

/-- The reciprocal bound for a rectangle (or any layer meeting the same
inequality) implies both parts of the more general criterion in §9. -/
theorem criterion_of_reciprocal {u x : ℝ} (hu : Real.sqrt 3 / 2 < u)
    (hu₁ : u ≤ 1) (hx : x ≤ 1 / (2 * u)) :
    x ≤ 1 / 2 + (1 - u) / 1.5 ∧ x ≤ 1 / Real.sqrt 3 := by
  have hs : (1.5 : ℝ) < Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hlarge : 1.5 < 2 * u := by linarith only [hs, hu]
  refine ⟨hx.trans ?_, hx.trans ?_⟩
  · have hu₀ : 0 < u := by linarith only [hlarge]
    calc
      1 / (2 * u) = 1 / 2 + (1 - u) / (2 * u) := by
        field_simp
        ring
      _ ≤ _ := add_le_add le_rfl
        (div_le_div_of_nonneg_left (sub_nonneg.mpr hu₁) (by norm_num) hlarge.le)
  · exact one_div_le_one_div_of_le (by positivity) (by linarith only [hu])

variable [Nonempty I] {u x : I → ℝ}

/-- The infimum over large layers gives a common upper bound for the
effective coefficient. Applying Z at every such layer gives a new lower
bound on the entire range of `x`, hence also on its infimum. Once the
criterion and Z are given, no further hypotheses on `u` are needed. -/
theorem iInf_eq_half (hx : ∀ i, 1 / 2 < x i) (hmax : ∀ i, x i ≤ 1 / Real.sqrt 3)
    (hcrit : ∀ i, x i ≤ 1 / 2 + (1 - u i) / 1.5) (hZ : SingleLabelBound u x) :
    (⨅ i, x i) = 1 / 2 := by
  let m := ⨅ i, x i
  have hlow : 1 / 2 ≤ m := le_ciInf fun i => (hx i).le
  have hb : BddBelow (Set.range x) := ⟨1 / 2, by
    rintro _ ⟨i, rfl⟩
    exact (hx i).le⟩
  have hm (i : I) : m ≤ x i := ciInf_le hb i
  let C := 1 - 1.5 * (m - 1 / 2)
  have hsmall : Real.sqrt 3 / 2 ≤ C := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (small_layer_lt_bound ((hm i).trans (hmax i))).le
  have hlarge (i : I) : u i ≤ C := by
    have hi := hcrit i
    rw [← sub_le_iff_le_add', le_div_iff₀ (by norm_num : (0 : ℝ) < 1.5)] at hi
    dsimp [C]
    linarith only [hm i, hi]
  -- The ratio of the two slopes is 150/133 > 1.
  have hnew : 1 / 2 + 150 / 133 * (m - 1 / 2) ≤ m := by
    apply le_ciInf
    intro i
    obtain ⟨U, hU, hlabel⟩ :=
      hZ i ((hmax i).trans inv_sqrt_three_lt_cutoff.le) C hsmall hlarge
    dsimp [C] at hU
    linarith only [hU, hlabel]
  exact le_antisymm (show m ≤ 1 / 2 by linarith only [hnew]) hlow

/-- A sequence of actual large layers for the endpoint compactness step. -/
theorem exists_tendsto_half (hx : ∀ i, 1 / 2 < x i) (hmax : ∀ i, x i ≤ 1 / Real.sqrt 3)
    (hcrit : ∀ i, x i ≤ 1 / 2 + (1 - u i) / 1.5) (hZ : SingleLabelBound u x) :
    ∃ s : ℕ → I, Tendsto (fun n => x (s n)) atTop (𝓝 (1 / 2)) := by
  have hnear (n : ℕ) : ∃ i, x i < 1 / 2 + 1 / ((n : ℝ) + 1) := by
    apply exists_lt_of_ciInf_lt
    rw [iInf_eq_half hx hmax hcrit hZ]
    exact lt_add_of_pos_right _ (by positivity)
  choose s hs using hnear
  refine ⟨s, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (hx (s n)).le) (fun n => (hs n).le)⟩
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
    tendsto_one_div_add_atTop_nhds_zero_nat

end Layers.Mixed

end
