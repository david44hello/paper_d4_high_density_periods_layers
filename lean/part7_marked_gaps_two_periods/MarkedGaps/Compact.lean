-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace MarkedGaps.Compact

open Filter Topology
open scoped InnerProductSpace

abbrev V := EuclideanSpace ℝ (Fin 4)

/-- Area of the parallelogram in the plane of the two periods. -/
def area (a b : V) : ℝ := Real.sqrt (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2)

private theorem det_gram_pair (a b : V) :
    (Matrix.gram ℝ ![a, b]).det = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  rw [Matrix.det_fin_two]
  change ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ - ⟪a, b⟫_ℝ * ⟪b, a⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b, sq ⟪a, b⟫_ℝ]

theorem area_pos_iff {a b : V} : 0 < area a b ↔ LinearIndependent ℝ ![a, b] := by
  rw [area, Real.sqrt_pos, ← det_gram_pair]
  exact ⟨fun h => Matrix.linearIndependent_of_det_gram_ne_zero h.ne',
    fun h => (Matrix.posDef_gram_of_linearIndependent h).det_pos⟩

theorem area_sq (a b : V) :
    area a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 := by
  rw [area, ← det_gram_pair]
  exact Real.sq_sqrt (Matrix.posSemidef_gram ℝ ![a, b]).det_nonneg

theorem area_comm (a b : V) : area a b = area b a := by
  unfold area
  rw [mul_comm, real_inner_comm a b]

theorem area_add_right (a b : V) : area a (b + a) = area a b := by
  unfold area
  rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm b a]
  congr 1
  ring

theorem area_sub_right (a b : V) : area a (b - a) = area a b := by
  simpa using (area_add_right a (b - a)).symm

private theorem span_add_right (a b : V) :
    Submodule.span ℤ ({a, b + a} : Set V) = Submodule.span ℤ ({a, b} : Set V) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> apply Set.pair_subset
  · exact Submodule.subset_span (by simp)
  · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · have h : b + a ∈ Submodule.span ℤ ({a, b + a} : Set V) := Submodule.subset_span (by simp)
    simpa using Submodule.sub_mem _ h (show a ∈ Submodule.span ℤ ({a, b + a} : Set V) from
      Submodule.subset_span (by simp))

private theorem span_sub_right (a b : V) :
    Submodule.span ℤ ({a, b - a} : Set V) = Submodule.span ℤ ({a, b} : Set V) := by
  simpa using (span_add_right a (b - a)).symm

/-- Extend a real independent pair to a basis of the ambient space. Its integer span
contains the period lattice, so bounded subsets of that lattice are finite. -/
private theorem finite_bounded_periods {a b : V} (hi : LinearIndependent ℝ ![a, b]) (R : ℝ) :
    (Metric.closedBall (0 : V) R ∩ (Submodule.span ℤ ({a, b} : Set V) : Set V)).Finite := by
  let B := Module.Basis.extend hi.linearIndepOn_id
  have := Module.Finite.finite_basis B
  have hsub : ({a, b} : Set V) ⊆ Set.range B := by
    rw [show Set.range B = _ from Module.Basis.range_extend hi.linearIndepOn_id]
    apply Set.Subset.trans _ (hi.linearIndepOn_id.subset_extend _)
    exact Set.pair_subset ⟨0, rfl⟩ ⟨1, rfl⟩
  refine (ZSpan.setFinite_inter B (Metric.isBounded_closedBall (x := (0 : V)) (r := R))).subset ?_
  exact fun _ h => ⟨h.1, Submodule.span_mono hsub h.2⟩

/-- A minimum exists because we can restrict the search to the initial sublevel set. -/
private theorem exists_minimal_pair {a b : V} (hi : LinearIndependent ℝ ![a, b]) :
    ∃ x y : V, Submodule.span ℤ ({x, y} : Set V) = Submodule.span ℤ ({a, b} : Set V) ∧
      area x y = area a b ∧ ‖x‖ ≤ ‖y‖ ∧
      ∀ u v : V, Submodule.span ℤ ({u, v} : Set V) = Submodule.span ℤ ({a, b} : Set V) →
        area u v = area a b → ‖x‖ + ‖y‖ ≤ ‖u‖ + ‖v‖ := by
  let R := ‖a‖ + ‖b‖
  let S : Set (V × V) := {p |
    Submodule.span ℤ ({p.1, p.2} : Set V) = Submodule.span ℤ ({a, b} : Set V) ∧
    area p.1 p.2 = area a b ∧ ‖p.1‖ + ‖p.2‖ ≤ R}
  have hf : S.Finite := by
    have h := finite_bounded_periods hi R
    refine (h.prod h).subset ?_
    rintro ⟨x, y⟩ ⟨hs, _, hR⟩
    change ‖x‖ + ‖y‖ ≤ R at hR
    have hm : ({x, y} : Set V) ⊆ Submodule.span ℤ ({a, b} : Set V) := by
      rw [← hs]
      exact Submodule.subset_span
    obtain ⟨hx, hy⟩ := Set.pair_subset_iff.mp hm
    refine ⟨⟨?_, hx⟩, ⟨?_, hy⟩⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using
        (le_add_of_nonneg_right (norm_nonneg y)).trans hR
    · simpa only [Metric.mem_closedBall, dist_zero_right] using
        (le_add_of_nonneg_left (norm_nonneg x)).trans hR
  obtain ⟨⟨x, y⟩, ⟨hs, hA, hR⟩, hmin⟩ := Set.exists_min_image S
    (fun p => ‖p.1‖ + ‖p.2‖) hf ⟨(a, b), rfl, rfl, le_rfl⟩
  have hmin' : ∀ u v : V,
      Submodule.span ℤ ({u, v} : Set V) = Submodule.span ℤ ({a, b} : Set V) →
      area u v = area a b → ‖x‖ + ‖y‖ ≤ ‖u‖ + ‖v‖ := by
    intro u v huv huv'
    by_cases h : ‖u‖ + ‖v‖ ≤ R
    · exact hmin (u, v) ⟨huv, huv', h⟩
    · exact le_trans hR (le_of_not_ge h)
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact ⟨x, y, hs, hA, h, hmin'⟩
  · refine ⟨y, x, ?_, (area_comm y x).trans hA, h, ?_⟩
    · rw [Set.pair_comm]
      exact hs
    · rw [add_comm ‖y‖]
      exact hmin'

/-- A reduced basis of the same rank-two lattice. The ambient subgroup need not be discrete. -/
theorem exists_reduced_basis {P : AddSubgroup V} {a b : V}
    (ha : a ∈ P) (hb : b ∈ P) (hi : LinearIndependent ℝ ![a, b]) :
    ∃ x y : V, x ∈ P ∧ y ∈ P ∧ LinearIndependent ℝ ![x, y] ∧
      Submodule.span ℤ ({x, y} : Set V) = Submodule.span ℤ ({a, b} : Set V) ∧
      area x y = area a b ∧ ‖x‖ ≤ ‖y‖ ∧ |⟪x, y⟫_ℝ| ≤ ‖x‖ ^ 2 / 2 := by
  obtain ⟨x, y, hs, hA, hxy, hmin⟩ := exists_minimal_pair hi
  have hP : Submodule.span ℤ ({x, y} : Set V) ≤ P.toIntSubmodule := by
    rw [hs]
    exact Submodule.span_le.mpr (Set.pair_subset ha hb)
  have hi' : LinearIndependent ℝ ![x, y] := area_pos_iff.mp (hA.symm ▸ area_pos_iff.mpr hi)
  refine ⟨x, y, hP (Submodule.subset_span (by simp)), hP (Submodule.subset_span (by simp)),
    hi', hs, hA, hxy, ?_⟩
  -- Both unit shears preserve the span and area, so neither shortens the second vector.
  have hp : ‖y‖ ≤ ‖y + x‖ := le_of_add_le_add_left
    (hmin x (y + x) ((span_add_right x y).trans hs) ((area_add_right x y).trans hA))
  have hm : ‖y‖ ≤ ‖y - x‖ := le_of_add_le_add_left
    (hmin x (y - x) ((span_sub_right x y).trans hs) ((area_sub_right x y).trans hA))
  have hp' := pow_le_pow_left₀ (norm_nonneg y) hp 2
  have hm' := pow_le_pow_left₀ (norm_nonneg y) hm 2
  rw [norm_add_sq_real] at hp'
  rw [norm_sub_sq_real] at hm'
  rw [real_inner_comm y x, abs_le]
  constructor <;> linarith only [hp', hm']

/-- The first vector of a reduced basis is shortest in the lattice generated by the pair. -/
theorem reduced_first_shortest {x y : V} (hxy : ‖x‖ ≤ ‖y‖)
    (hdot : |⟪x, y⟫_ℝ| ≤ ‖x‖ ^ 2 / 2) {v : V}
    (hv : v ∈ Submodule.span ℤ ({x, y} : Set V)) (hne : v ≠ 0) : ‖x‖ ≤ ‖v‖ := by
  obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp hv
  have hint : 1 ≤ m ^ 2 + n ^ 2 - |m * n| := by
    have hpos : 0 < m ^ 2 + n ^ 2 := by
      by_cases hm : m = 0
      · have hn : n ≠ 0 := fun h => hne (by simp [hm, h])
        positivity
      · positivity
    have hlt : 0 < m ^ 2 + n ^ 2 - |m * n| := by
      rw [sub_pos, abs_lt]
      constructor <;> linarith only [hpos, sq_nonneg (m - n), sq_nonneg (m + n)]
    exact hlt
  have hcoef : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 - |(m : ℝ) * n| := by
    exact_mod_cast hint
  have hcross : -((m : ℝ) * n * ⟪x, y⟫_ℝ) ≤ |(m : ℝ) * n| * (‖x‖ ^ 2 / 2) := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hdot (abs_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Int.cast_smul_eq_zsmul ℝ,
    ← Int.cast_smul_eq_zsmul ℝ, norm_add_sq_real, real_inner_smul_left, inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linarith only [hcross, mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 2) (sq_nonneg (n : ℝ))]

/-- The Gram determinant controls the product of the two lengths for a reduced basis. -/
theorem reduced_area_sq {x y : V} (hxy : ‖x‖ ≤ ‖y‖)
    (hdot : |⟪x, y⟫_ℝ| ≤ ‖x‖ ^ 2 / 2) :
    3 * (‖x‖ * ‖y‖) ^ 2 ≤ 4 * area x y ^ 2 := by
  have hd := pow_le_pow_left₀ (abs_nonneg _) hdot 2
  rw [sq_abs] at hd
  have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy 2)
    (sq_nonneg ‖x‖)
  rw [area_sq]
  linarith only [hd, hn]

/-- A lower bound for the first length prevents collapse of the area and
bounds the longer vector in terms of the area. -/
theorem reduced_bounds {x y : V} {c : ℝ} (hc : 0 < c) (hx : c ≤ ‖x‖)
    (hxy : ‖x‖ ≤ ‖y‖) (hdot : |⟪x, y⟫_ℝ| ≤ ‖x‖ ^ 2 / 2) :
    c ^ 2 / 2 ≤ area x y ∧ ‖y‖ ≤ 2 * area x y / c := by
  have hprod : ‖x‖ * ‖y‖ ≤ 2 * area x y := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by unfold area; positivity)
    linarith only [reduced_area_sq hxy hdot, sq_nonneg (‖x‖ * ‖y‖)]
  have hy := (mul_le_mul_of_nonneg_right hx (norm_nonneg y)).trans hprod
  constructor
  · have h := (mul_le_mul_of_nonneg_left (hx.trans hxy) hc.le).trans hy
    linarith only [h]
  · exact (le_div_iff₀ hc).mpr (by rwa [mul_comm])

theorem tendsto_area {x y : ℕ → V} {a b : V} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun j => area (x j) (y j)) atTop (𝓝 (area a b)) :=
  (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt

/-- Compactness for reduced pairs. A single subsequence in the product keeps the
two vectors together. The eventual lower area bound passes to its limit. -/
private theorem reduced_subsequence {x y : ℕ → V} {A : ℕ → ℝ} {L c : ℝ}
    (hA : Tendsto A atTop (𝓝 L)) (hc : 0 < c)
    (hx : ∀ᶠ j in atTop, c ≤ ‖x j‖)
    (hxy : ∀ j, ‖x j‖ ≤ ‖y j‖) (hdot : ∀ j, |⟪x j, y j⟫_ℝ| ≤ ‖x j‖ ^ 2 / 2)
    (hub : ∀ j, area (x j) (y j) ≤ A j) :
    ∃ (φ : ℕ → ℕ) (a b : V), StrictMono φ ∧
      Tendsto (x ∘ φ) atTop (𝓝 a) ∧ Tendsto (y ∘ φ) atTop (𝓝 b) ∧
      c ^ 2 / 2 ≤ area a b ∧ area a b ≤ L := by
  have hbounds := hx.mono fun j hj => reduced_bounds hc hj (hxy j) (hdot j)
  let R := 2 * (L + 1) / c
  have hball : ∀ᶠ j in atTop, (x j, y j) ∈ Metric.closedBall (0 : V × V) R := by
    filter_upwards [hbounds, hA.eventually_le_const (show L < L + 1 by linarith)] with j hj h
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    change max ‖x j‖ ‖y j‖ ≤ R
    rw [max_eq_right (hxy j)]
    exact hj.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hub j).trans h) (by norm_num)) hc.le)
  obtain ⟨p, _, φ, hφ, ht⟩ := (isCompact_closedBall (0 : V × V) R).tendsto_subseq'
    (x := fun j => (x j, y j)) hball.frequently
  have ha : Tendsto (x ∘ φ) atTop (𝓝 p.1) := ht.fst_nhds
  have hb : Tendsto (y ∘ φ) atTop (𝓝 p.2) := ht.snd_nhds
  have hlim := tendsto_area ha hb
  exact ⟨φ, p.1, p.2, hφ, ha, hb,
    ge_of_tendsto hlim (hφ.tendsto_atTop.eventually (hbounds.mono fun _ h => h.1)),
    le_of_tendsto_of_tendsto' hlim (hA.comp hφ.tendsto_atTop) (fun n => hub (φ n))⟩

/-- For any converging sequence of area bounds, extract converging bases of the
prescribed period lattices. All sampled lattices and their areas are preserved exactly. -/
theorem period_compactness_of_tendsto (P : ℕ → AddSubgroup V)
    (u v : ℕ → V) {A : ℕ → ℝ} {L : ℝ} (hA : Tendsto A atTop (𝓝 L))
    (hp : ∀ j, u j ∈ P j ∧ v j ∈ P j ∧ LinearIndependent ℝ ![u j, v j] ∧
      area (u j) (v j) ≤ A j)
    {c : ℝ} (hc : 0 < c)
    (hmin : ∀ᶠ j in atTop, ∀ w ∈ P j, w ≠ 0 → c ≤ ‖w‖) :
    ∃ (φ : ℕ → ℕ) (x y : ℕ → V) (a b : V), StrictMono φ ∧
      (∀ n, x n ∈ P (φ n) ∧ y n ∈ P (φ n) ∧ LinearIndependent ℝ ![x n, y n] ∧
        Submodule.span ℤ ({x n, y n} : Set V) = Submodule.span ℤ ({u (φ n), v (φ n)} : Set V) ∧
        area (x n) (y n) = area (u (φ n)) (v (φ n))) ∧
      Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 b) ∧
      LinearIndependent ℝ ![a, b] ∧ c ^ 2 / 2 ≤ area a b ∧ area a b ≤ L := by
  choose x y hx hy hi hs heq hxy hdot using fun j =>
    exists_reduced_basis (hp j).1 (hp j).2.1 (hp j).2.2.1
  have hlow : ∀ᶠ j in atTop, c ≤ ‖x j‖ :=
    hmin.mono fun j hj => hj (x j) (hx j) ((hi j).ne_zero 0)
  have hub : ∀ j, area (x j) (y j) ≤ A j :=
    fun j => (heq j).trans_le (hp j).2.2.2
  obtain ⟨φ, a, b, hφ, ha, hb, hlo, hhi⟩ := reduced_subsequence hA hc hlow hxy hdot hub
  exact ⟨φ, x ∘ φ, y ∘ φ, a, b, hφ,
    fun n => ⟨hx (φ n), hy (φ n), hi (φ n), hs (φ n), heq (φ n)⟩,
    ha, hb, area_pos_iff.mp (lt_of_lt_of_le (by positivity) hlo), hlo, hhi⟩

/-- Period compactness in four dimensions for area bounds tending to two. -/
theorem period_compactness (P : ℕ → AddSubgroup V)
    (hp : ∀ j, ∃ a b : V, a ∈ P j ∧ b ∈ P j ∧ LinearIndependent ℝ ![a, b] ∧
      area a b ≤ 2 + 1 / ((j : ℝ) + 1))
    {c : ℝ} (hc : 0 < c)
    (hmin : ∀ᶠ j in atTop, ∀ v ∈ P j, v ≠ 0 → c ≤ ‖v‖) :
    ∃ (φ : ℕ → ℕ) (x y : ℕ → V) (a b : V), StrictMono φ ∧
      (∀ n, x n ∈ P (φ n) ∧ y n ∈ P (φ n)) ∧
      Tendsto x atTop (𝓝 a) ∧ Tendsto y atTop (𝓝 b) ∧
      LinearIndependent ℝ ![a, b] ∧ area a b ≤ 2 := by
  choose u v hu hv hi hub using hp
  have hlim : Tendsto (fun j : ℕ => 2 + 1 / ((j : ℝ) + 1)) atTop (𝓝 2) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, x, y, a, b, hφ, hmem, ha, hb, hab, _, harea⟩ :=
    period_compactness_of_tendsto P u v hlim (fun j => ⟨hu j, hv j, hi j, hub j⟩) hc hmin
  exact ⟨φ, x, y, a, b, hφ, fun n => ⟨(hmem n).1, (hmem n).2.1⟩, ha, hb, hab, harea⟩

end MarkedGaps.Compact
