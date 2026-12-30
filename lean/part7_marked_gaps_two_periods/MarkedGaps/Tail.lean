-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.UrysohnsLemma
public import MarkedGaps.Foundation

/-!
# Uniform bounds for translated Schwartz sums

Version 1.20. Assume a common bound on counts with multiplicity in open unit disks.
A fourth power of decay suffices for summability on the plane. An additional
power controls truncation uniformly over centers and configurations.

The first moment bounds errors from replacing a window by its value at the
center. Applying the zeroth moment to the derivative gives a uniform
Lipschitz bound. Consequently vague convergence of the marked configurations
preserves the Fourier gaps and gives locally uniform convergence of the sums.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.Tail

open Filter
open scoped SchwartzMap Topology

/-- A specified witness for `Marked.TranslationBounded`. -/
abbrev UnitBound (X : Marked) (N : ℕ) : Prop :=
  ∀ t : Plane, (((X.translate t).finite 1).toFinset).card ≤ N

variable {X : Marked} {N : ℕ}

/-! ### Counting occurrences -/

private def center (R : ℝ) (p : ℕ × ℕ) : Plane :=
  WithLp.toLp 2 ![(p.1 : ℝ) + 1 / 2 - R, (p.2 : ℝ) + 1 / 2 - R]

/-- The midpoint of a unit square is at distance strictly less than one
even from its corners. Shift the grid by `(-R, -R)` to use natural indices. -/
private theorem cover {R : ℝ} (y : Plane) (hy : ‖y‖ ≤ R) :
    ∃ p ∈ Finset.range (⌊2 * R⌋₊ + 1) ×ˢ Finset.range (⌊2 * R⌋₊ + 1),
      ‖y - center R p‖ < 1 := by
  let k (j : Fin 2) := ⌊y j + R⌋₊
  have hcoord (j : Fin 2) : -R ≤ y j ∧ y j ≤ R := by
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y j).trans hy
  have hmem (j : Fin 2) : k j ∈ Finset.range (⌊2 * R⌋₊ + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (by linarith [(hcoord j).2] : y j + R ≤ 2 * R)
  have hsq (j : Fin 2) : (y j - ((k j : ℝ) + 1 / 2 - R))^2 ≤ 1 / 4 := by
    have hl : (k j : ℝ) ≤ y j + R := Nat.floor_le (by linarith [(hcoord j).1])
    have hu : y j + R < (k j : ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)]
  refine ⟨(k 0, k 1), Finset.mem_product.mpr ⟨hmem 0, hmem 1⟩, ?_⟩
  have hs : ‖y - center R (k 0, k 1)‖ ^ 2 ≤ 1 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (y 0 - ((k 0 : ℝ) + 1 / 2 - R))^2 + (y 1 - ((k 1 : ℝ) + 1 / 2 - R))^2 ≤ _
    linarith only [hsq 0, hsq 1]
  nlinarith only [hs]

/-- Uniform count on any finite set of occurrences in a closed ball. -/
theorem card_finset_le (hN : UnitBound X N) (x : Plane) {R : ℝ} (hR : 0 ≤ R)
    (s : Finset X.Site) (hs : ∀ i ∈ s, ‖X.pos i - x‖ ≤ R) :
    (s.card : ℝ) ≤ 4 * N * (R + 1)^2 := by
  classical
  let m := ⌊2 * R⌋₊ + 1
  let grid := Finset.range m ×ˢ Finset.range m
  let ball (p : ℕ × ℕ) : Finset X.Site :=
    ((X.translate (-x - center R p)).finite 1).toFinset
  have hsub : s ⊆ grid.biUnion ball := by
    intro i hi
    obtain ⟨p, hp, hy⟩ := cover _ (hs i hi)
    refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
    apply ((X.translate (-x - center R p)).finite 1).mem_toFinset.mpr
    change ‖X.pos i + (-x - center R p)‖ < 1
    simpa only [sub_eq_add_neg, add_assoc] using hy
  have hcard : s.card ≤ m * m * N := calc
    s.card ≤ (grid.biUnion ball).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ grid, (ball p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ grid, N := Finset.sum_le_sum fun p _ => hN (-x - center R p)
    _ = m * m * N := by simp [grid, Finset.card_product]
  have hm : (m : ℝ) ≤ 2 * (R + 1) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 * R by positivity)]
  calc
    (s.card : ℝ) ≤ (m : ℝ) * m * N := by exact_mod_cast hcard
    _ ≤ (2 * (R + 1)) * (2 * (R + 1)) * N := by gcongr
    _ = 4 * N * (R + 1)^2 := by ring

/-- The open ball of radius `R` about an arbitrary point `x`. -/
theorem card_le (hN : UnitBound X N) (x : Plane) {R : ℝ} (hR : 0 < R) :
    ((((X.translate (-x)).finite R).toFinset.card : ℕ) : ℝ) ≤ 4 * N * (R + 1)^2 := by
  refine card_finset_le hN x hR.le _ fun i hi => ?_
  have hi' : ‖X.pos i + -x‖ < R := ((X.translate (-x)).finite R).mem_toFinset.mp hi
  exact hi'.le

theorem card_origin_le (hN : UnitBound X N) {R : ℝ} (hR : 0 < R) :
    ((X.finite R).toFinset.card : ℝ) ≤ 4 * N * (R + 1)^2 := by
  refine card_finset_le hN 0 hR.le _ fun i hi => ?_
  rw [sub_zero]
  exact (show ‖X.pos i‖ < R from (X.finite R).mem_toFinset.mp hi).le

/-! ### Uniform absolute convergence

Group an arbitrary finite sum by the floors of its radii, as in
`FourierGaps.SchwartzLimit`. The estimate for each group uses only
the count on the surrounding ball.
-/

private theorem summable_sq :
    Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have ht := (summable_nat_add_iff 1
    (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)).mpr hs
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using ht

private theorem shell_le (hN : UnitBound X N) (x : Plane)
    {g : Plane → ℝ} (hg : ∀ y, 0 ≤ g y)
    {B : ℝ} (hB : 0 ≤ B) (hdec : ∀ y, (1 + ‖y‖)^4 * g y ≤ B)
    (j : ℕ) (s : Finset X.Site) (hs : ∀ i ∈ s, ⌊‖X.pos i - x‖⌋₊ = j) :
    ∑ i ∈ s, g (X.pos i - x) ≤ 16 * N * B * (1 / (1 + (j : ℝ))^2) := by
  have hc : (s.card : ℝ) ≤ 4 * N * (2 * (1 + (j : ℝ)))^2 := by
    have h : ∀ i ∈ s, ‖X.pos i - x‖ ≤ (j : ℝ) + 1 := by
      intro i hi
      rw [← hs i hi]
      exact (Nat.lt_floor_add_one _).le
    refine (card_finset_le hN x (by positivity : 0 ≤ (j : ℝ) + 1) s h).trans ?_
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp (i : X.Site) (hi : i ∈ s) :
      g (X.pos i - x) ≤ B / (1 + (j : ℝ))^4 := by
    have hj : (j : ℝ) ≤ ‖X.pos i - x‖ := by
      rw [← hs i hi]
      exact Nat.floor_le (norm_nonneg _)
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ (hdec (X.pos i - x))
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by gcongr) 4) (hg _)
  calc
    ∑ i ∈ s, g (X.pos i - x) ≤ ∑ _i ∈ s, B / (1 + (j : ℝ))^4 :=
      Finset.sum_le_sum hp
    _ = (s.card : ℝ) * (B / (1 + (j : ℝ))^4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * N * (2 * (1 + (j : ℝ)))^2 * (B / (1 + (j : ℝ))^4) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 16 * N * B * (1 / (1 + (j : ℝ))^2) := by
      have hj : 0 < 1 + (j : ℝ) := by positivity
      field_simp
      ring

/-- A common fourth-power decay bound works for every translate, without
any smoothness requirement or choice of enumeration. -/
theorem summable_of_decay (hN : UnitBound X N) (x : Plane)
    {g : Plane → ℝ} (hg : ∀ y, 0 ≤ g y)
    {B : ℝ} (hdec : ∀ y, (1 + ‖y‖)^4 * g y ≤ B) :
    Summable (fun i : X.Site => g (X.pos i - x)) ∧
      (∑' i : X.Site, g (X.pos i - x)) ≤
        16 * N * B * ∑' j : ℕ, (1 : ℝ) / (1 + (j : ℝ))^2 := by
  have hB : 0 ≤ B := (mul_nonneg (by positivity) (hg 0)).trans (hdec 0)
  let q (j : ℕ) := 16 * N * B * (1 / (1 + (j : ℝ))^2)
  have hq : Summable q := summable_sq.mul_left _
  have hsum (s : Finset X.Site) : ∑ i ∈ s, g (X.pos i - x) ≤ ∑' j, q j := by
    let k (i : X.Site) := ⌊‖X.pos i - x‖⌋₊
    calc
      ∑ i ∈ s, g (X.pos i - x) =
          ∑ j ∈ s.image k, ∑ i ∈ s.filter (fun i => k i = j), g (X.pos i - x) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := k)
          (fun i hi => Finset.mem_image_of_mem k hi)]
      _ ≤ ∑ j ∈ s.image k, q j := by
        refine Finset.sum_le_sum fun j _ => shell_le hN x hg hB hdec j _ ?_
        exact fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑' j, q j := hq.sum_le_tsum _ fun j _ => by unfold q; positivity
  have hs := summable_of_sum_le (fun i => hg (X.pos i - x)) hsum
  refine ⟨hs, (hs.tsum_le_of_sum_le hsum).trans_eq ?_⟩
  exact tsum_mul_left

section Moments

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All polynomial moments of a translated Schwartz sample have a common
bound depending only on the moment, the function and the unit count. -/
theorem uniform_moment (N k : ℕ) (f : 𝓢(Plane, F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Marked, UnitBound X N → ∀ x : Plane,
      Summable (fun i : X.Site => (1 + ‖X.pos i - x‖)^k * ‖f (X.pos i - x)‖) ∧
      (∑' i : X.Site, (1 + ‖X.pos i - x‖)^k * ‖f (X.pos i - x)‖) ≤ C := by
  let B : ℝ := 2 ^ (4 + k) *
    ((Finset.Iic (4 + k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  let g (y : Plane) := (1 + ‖y‖)^k * ‖f y‖
  have hg (y : Plane) : 0 ≤ g y := by unfold g; positivity
  have hdec (y : Plane) : (1 + ‖y‖)^4 * g y ≤ B := by
    unfold g B
    rw [← mul_assoc, ← pow_add]
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4 + k, 0))
        (k := 4 + k) (n := 0) le_rfl le_rfl f y)
  have hB : 0 ≤ B := (mul_nonneg (by positivity) (hg 0)).trans (hdec 0)
  refine ⟨16 * N * B * ∑' j : ℕ, (1 : ℝ) / (1 + (j : ℝ))^2,
    mul_nonneg (by positivity) (tsum_nonneg fun j => by positivity), ?_⟩
  exact fun _ hN x => summable_of_decay hN x hg hdec

theorem summable_moment (hX : X.TranslationBounded) (k : ℕ) (f : 𝓢(Plane, F)) (x : Plane) :
    Summable (fun i : X.Site => (1 + ‖X.pos i - x‖)^k * ‖f (X.pos i - x)‖) := by
  obtain ⟨N, hN⟩ := hX
  obtain ⟨_, _, hb⟩ := uniform_moment N k f
  exact (hb X hN x).1

theorem summable_moment_tail (hX : X.TranslationBounded) (k : ℕ) (f : 𝓢(Plane, F))
    (x : Plane) (R : ℝ) :
    Summable (fun i : X.Site => if R ≤ ‖X.pos i - x‖ then
      (1 + ‖X.pos i - x‖)^k * ‖f (X.pos i - x)‖ else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (summable_moment hX k f x)
  · intro i
    split <;> positivity
  · intro i
    split
    · exact le_rfl
    · positivity

/-- Truncation beyond radius `R` loses at most a factor `(1 + R)⁻¹`
times the bound for the next higher moment. -/
theorem uniform_moment_tail_le (N k : ℕ) (f : 𝓢(Plane, F)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Marked, UnitBound X N → ∀ (x : Plane) (R : ℝ), 0 ≤ R →
      (∑' i : X.Site, if R ≤ ‖X.pos i - x‖ then
        (1 + ‖X.pos i - x‖)^k * ‖f (X.pos i - x)‖ else 0) ≤ C / (1 + R) := by
  obtain ⟨C, hC, hb⟩ := uniform_moment N (k + 1) f
  refine ⟨C, hC, fun X hN x R hR => ?_⟩
  obtain ⟨hs, hle⟩ := hb X hN x
  rw [le_div_iff₀ (by positivity), mul_comm, ← tsum_mul_left]
  refine Real.tsum_le_of_sum_le (fun i => ?_) ?_
  · dsimp
    split <;> positivity
  intro s
  refine le_trans (Finset.sum_le_sum ?_) ((hs.sum_le_tsum s (fun i _ => by positivity)).trans hle)
  intro i _
  split
  · rw [pow_succ', mul_assoc]
    gcongr
  · rw [mul_zero]
    positivity

/-- The radius in this tail estimate depends only on `N`, `k`, `f` and `ε`. -/
theorem uniform_moment_tail (N k : ℕ) (f : 𝓢(Plane, F)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ X : Marked, UnitBound X N → ∀ x : Plane,
      (∑' i : X.Site, if R ≤ ‖X.pos i - x‖ then
        (1 + ‖X.pos i - x‖)^k * ‖f (X.pos i - x)‖ else 0) < ε := by
  obtain ⟨C, _, hb⟩ := uniform_moment_tail_le N k f
  have ht : Tendsto (fun R : ℝ => C / (1 + R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hε)] with R hR h
  exact fun X hN x => (hb X hN x R hR).trans_lt h

/-- Uniform convergence of all moment tails, with both configuration and
center varying in the domain of uniformity. -/
theorem tendstoUniformlyOn_moment_tail (N k : ℕ) (f : 𝓢(Plane, F)) :
    TendstoUniformlyOn
      (fun (R : ℝ) (p : Marked × Plane) => ∑' i : p.1.Site, if R ≤ ‖p.1.pos i - p.2‖ then
        (1 + ‖p.1.pos i - p.2‖)^k * ‖f (p.1.pos i - p.2)‖ else 0)
      (fun _ => 0) atTop {p | UnitBound p.1 N} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [uniform_moment_tail N k f hε] with R hR p hp
  rw [dist_zero_left, Real.norm_of_nonneg (tsum_nonneg fun i => by split <;> positivity)]
  exact hR p.1 hp p.2

end Moments

/-! ### Zeroth and first moments for complex tests -/

theorem summable_weighted (hX : X.TranslationBounded) (f : 𝓢(Plane, ℂ)) (x : Plane) :
    Summable (fun i : X.Site => (1 + ‖X.pos i - x‖) * ‖f (X.pos i - x)‖) := by
  simpa only [pow_one] using summable_moment hX 1 f x

theorem summable_norm (hX : X.TranslationBounded) (f : 𝓢(Plane, ℂ)) (x : Plane) :
    Summable (fun i : X.Site => ‖f (X.pos i - x)‖) := by
  simpa only [pow_zero, one_mul] using summable_moment hX 0 f x

theorem uniform_weighted (N : ℕ) (f : 𝓢(Plane, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Marked, UnitBound X N → ∀ x : Plane,
      (∑' i : X.Site, (1 + ‖X.pos i - x‖) * ‖f (X.pos i - x)‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := uniform_moment N 1 f
  refine ⟨C, hC, fun X hN x => ?_⟩
  simpa only [pow_one] using (hb X hN x).2

theorem uniform_norm (N : ℕ) (f : 𝓢(Plane, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Marked, UnitBound X N → ∀ x : Plane,
      (∑' i : X.Site, ‖f (X.pos i - x)‖) ≤ C := by
  obtain ⟨C, hC, hb⟩ := uniform_moment N 0 f
  refine ⟨C, hC, fun X hN x => ?_⟩
  simpa only [pow_zero, one_mul] using (hb X hN x).2

theorem uniform_tail (N : ℕ) (f : 𝓢(Plane, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ X : Marked, UnitBound X N → ∀ x : Plane,
      (∑' i : X.Site, if R ≤ ‖X.pos i - x‖ then ‖f (X.pos i - x)‖ else 0) < ε := by
  simpa only [pow_zero, one_mul] using uniform_moment_tail N 0 f hε

theorem uniform_weighted_tail (N : ℕ) (f : 𝓢(Plane, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ X : Marked, UnitBound X N → ∀ x : Plane,
      (∑' i : X.Site, if R ≤ ‖X.pos i - x‖ then
        (1 + ‖X.pos i - x‖) * ‖f (X.pos i - x)‖ else 0) < ε := by
  simpa only [pow_one] using uniform_moment_tail N 1 f hε

/-! ### Windows and variation of the center -/

theorem summable_mul (hX : X.TranslationBounded) {w : X.Site → ℂ}
    (hw : ∀ i, ‖w i‖ ≤ 1) (f : 𝓢(Plane, ℂ)) (x : Plane) :
    Summable (fun i : X.Site => w i * f (X.pos i - x)) := by
  refine (summable_norm hX f x).of_norm_bounded fun i => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i)

/-- Any finite set containing all occurrences in the open ball gives a
uniform approximation, even for coefficients chosen separately at each site. -/
theorem uniform_truncation (N : ℕ) (f : 𝓢(Plane, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ X : Marked, UnitBound X N → ∀ (w : X.Site → ℂ),
      (∀ i, ‖w i‖ ≤ 1) → ∀ (x : Plane) (s : Finset X.Site),
      (∀ i, ‖X.pos i - x‖ < R → i ∈ s) →
      ‖(∑' i : X.Site, w i * f (X.pos i - x)) -
        (∑ i ∈ s, w i * f (X.pos i - x))‖ < ε := by
  classical
  filter_upwards [uniform_tail N f hε] with R hR X hN w hw x s hs
  have hX : X.TranslationBounded := ⟨N, hN⟩
  let g (i : X.Site) := if i ∈ s then w i * f (X.pos i - x) else 0
  have hz (i : X.Site) (hi : i ∉ s) : g i = 0 := ite_eq_right hi
  have he : ∑' i, g i = ∑ i ∈ s, w i * f (X.pos i - x) := by
    rw [tsum_eq_sum hz]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left hi
  have ht : Summable (fun i : X.Site =>
      if R ≤ ‖X.pos i - x‖ then ‖f (X.pos i - x)‖ else 0) := by
    simpa only [pow_zero, one_mul] using summable_moment_tail hX 0 f x R
  rw [← he, ← (summable_mul hX hw f x).tsum_sub (summable_of_ne_finset_zero hz)]
  refine lt_of_le_of_lt (tsum_of_norm_bounded ht.hasSum ?_) (hR X hN x)
  intro i
  by_cases hi : i ∈ s
  · simp only [g, ite_eq_left hi, sub_self, norm_zero]
    split <;> positivity
  · have hle := le_of_not_gt (mt (hs i) hi)
    rw [hz i hi, sub_zero, ite_eq_left hle, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i)

/-- Replacing a Lipschitz window by its value at the center costs at most
a constant times its Lipschitz bound. The window itself need not be bounded. -/
theorem uniform_window_error (N : ℕ) (f : 𝓢(Plane, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Marked, UnitBound X N → ∀ w : X.Site → ℂ,
      (∀ i, ‖w i‖ ≤ 1) → ∀ (b : Plane → ℂ) (L : ℝ), 0 ≤ L →
      (∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖) → ∀ x : Plane,
      Summable (fun i : X.Site => b (X.pos i) * w i * f (X.pos i - x)) ∧
      ‖(∑' i : X.Site, b (X.pos i) * w i * f (X.pos i - x)) -
        b x * (∑' i : X.Site, w i * f (X.pos i - x))‖ ≤ L * C := by
  obtain ⟨C, hC, hb⟩ := uniform_weighted N f
  refine ⟨C, hC, fun X hN w hw b L hL hLip x => ?_⟩
  have hX : X.TranslationBounded := ⟨N, hN⟩
  let u (i : X.Site) := b (X.pos i) * w i * f (X.pos i - x)
  let v (i : X.Site) := b x * (w i * f (X.pos i - x))
  let g (i : X.Site) := (1 + ‖X.pos i - x‖) * ‖f (X.pos i - x)‖
  have herr (i : X.Site) : ‖u i - v i‖ ≤ L * g i := by
    unfold u v g
    rw [← mul_assoc (b x), ← sub_mul, ← sub_mul, norm_mul, norm_mul]
    calc
      _ ≤ L * ‖X.pos i - x‖ * 1 * ‖f (X.pos i - x)‖ := by
        gcongr
        · apply hLip
        · apply hw
      _ ≤ _ := by
        rw [mul_one, mul_assoc]
        gcongr
        exact le_add_of_nonneg_left zero_le_one
  have hg : Summable g := summable_weighted hX f x
  have hdiff : Summable (fun i => u i - v i) := (hg.mul_left L).of_norm_bounded herr
  have hv : Summable v := (summable_mul hX hw f x).mul_left (b x)
  have hu : Summable u := by simpa only [sub_add_cancel] using hdiff.add hv
  refine ⟨hu, ?_⟩
  rw [← tsum_mul_left, ← hu.tsum_sub hv]
  exact (tsum_of_norm_bounded (hg.hasSum.mul_left L) herr).trans
    (mul_le_mul_of_nonneg_left (hb X hN x) hL)

/-- The sums with bounded coefficients have a common Lipschitz bound. Apply
the mean value theorem to finite sums before passing to the limit. -/
theorem uniform_lipschitz (N : ℕ) (f : 𝓢(Plane, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Marked, UnitBound X N → ∀ w : X.Site → ℂ,
      (∀ i, ‖w i‖ ≤ 1) → ∀ x y : Plane,
      ‖(∑' i : X.Site, w i * f (X.pos i - x)) -
        (∑' i : X.Site, w i * f (X.pos i - y))‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C, hC, hb⟩ := uniform_moment N 0 (SchwartzMap.fderivCLM ℝ Plane ℂ f)
  refine ⟨C, hC, fun X hN w hw x y => ?_⟩
  have hs := summable_mul (X := X) ⟨N, hN⟩ hw f
  refine le_of_tendsto' (((hs x).hasSum.sub (hs y).hasSum).norm) ?_
  intro s
  rw [Finset.sum_sub_distrib]
  let D (z : Plane) := ∑ i ∈ s, w i • (-fderiv ℝ f (X.pos i - z))
  have hd (z : Plane) :
      HasFDerivAt (fun t => ∑ i ∈ s, w i * f (X.pos i - t)) (D z) z := by
    unfold D
    apply HasFDerivAt.fun_sum
    intro i _
    have h := (f.differentiable (X.pos i - z)).hasFDerivAt
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id] using
      (h.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub (X.pos i))).const_mul (w i)
  have hD (z : Plane) : ‖D z‖ ≤ C := by
    have h : Summable (fun i : X.Site => ‖fderiv ℝ f (X.pos i - z)‖) ∧
        (∑' i : X.Site, ‖fderiv ℝ f (X.pos i - z)‖) ≤ C := by
      simpa only [pow_zero, one_mul, SchwartzMap.fderivCLM_apply] using hb X hN z
    refine le_trans (norm_sum_le _ _) ?_
    refine (Finset.sum_le_sum ?_).trans
      ((h.1.sum_le_tsum s (fun _ _ => norm_nonneg _)).trans h.2)
    intro i _
    rw [norm_smul, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw i)
  exact (convex_univ : Convex ℝ (Set.univ : Set Plane)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt) (fun z _ => hD z) (Set.mem_univ y) (Set.mem_univ x)

theorem continuous_sum (hX : X.TranslationBounded) {w : X.Site → ℂ}
    (hw : ∀ i, ‖w i‖ ≤ 1) (f : 𝓢(Plane, ℂ)) :
    Continuous (fun x : Plane => ∑' i : X.Site, w i * f (X.pos i - x)) := by
  obtain ⟨N, hN⟩ := hX
  obtain ⟨C, hC, hb⟩ := uniform_lipschitz N f
  have hLip : LipschitzWith ⟨C, hC⟩
      (fun x : Plane => ∑' i : X.Site, w i * f (X.pos i - x)) :=
    lipschitzWith_iff_norm_sub_le.mpr (hb X hN w hw)
  exact hLip.continuous

/-! ### Passing to a marked vague limit -/

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {Z : ι → Marked} {Y : Marked}

/-- A vague limit inherits the same upper bound on counts in open unit balls. A compactly
supported test can equal one on the finitely many limit occurrences inside
the ball and vanish outside it, including on its boundary. -/
theorem unitBound_of_tendsto (hZ : ∀ n, UnitBound (Z n) N)
    (hv : ∀ g : Plane × ℂ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => Marked.test g (Z n)) l (𝓝 (Marked.test g Y))) :
    UnitBound Y N := by
  intro t
  let S (X : Marked) : Finset X.Site := ((X.translate t).finite 1).toFinset
  let U := {p : Plane × ℂ | ‖p.1 + t‖ < 1}
  have hopen : IsOpen U := isOpen_lt (continuous_fst.add continuous_const).norm continuous_const
  let K := (fun i => (Y.pos i, Y.mark i)) '' (↑(S Y) : Set Y.Site)
  have hk : IsCompact K := ((S Y).finite_toSet.image _).isCompact
  have hsub : K ⊆ U := by
    rintro _ ⟨i, hi, rfl⟩
    exact ((Y.translate t).finite 1).mem_toFinset.mp hi
  obtain ⟨g, hg, hz, hgk, hgb⟩ := exists_continuous_one_zero_of_isCompact hk
    hopen.isClosed_compl (Set.disjoint_left.mpr fun _ h h' => h' (hsub h))
  have he (X : Marked) : Marked.test g X = ∑ i ∈ S X, g (X.pos i, X.mark i) := by
    refine tsum_eq_sum fun i hi => hz ?_
    exact fun h => hi (((X.translate t).finite 1).mem_toFinset.mpr h)
  have hle (n : ι) : Marked.test g (Z n) ≤ (N : ℝ) := by
    rw [he]
    calc
      _ ≤ ∑ _i ∈ S (Z n), (1 : ℝ) := Finset.sum_le_sum fun i _ => (hgb _).2
      _ = ((S (Z n)).card : ℝ) := by simp
      _ ≤ N := by exact_mod_cast (show (S (Z n)).card ≤ N from hZ n t)
  have hcount : Marked.test g Y = ((S Y).card : ℝ) := by
    rw [he]
    have h1 (i : Y.Site) (hi : i ∈ S Y) : g (Y.pos i, Y.mark i) = 1 :=
      hg (Set.mem_image_of_mem _ hi)
    rw [Finset.sum_congr rfl h1]
    simp
  have h := le_of_tendsto' (hv g g.continuous hgk) hle
  rw [hcount] at h
  exact_mod_cast (show ((S Y).card : ℝ) ≤ N from h)

private theorem summable_compact (X : Marked) {g : Plane × ℂ → ℂ}
    (hk : HasCompactSupport g) :
    Summable (fun i : X.Site => g (X.pos i, X.mark i)) := by
  obtain ⟨R, hR⟩ := hk.isCompact.exists_bound_of_continuousOn
    (f := fun p : Plane × ℂ => p.1) continuous_fst.continuousOn
  refine summable_of_ne_finset_zero (s := (X.finite (R + 1)).toFinset) ?_
  intro i hi
  apply image_eq_zero_of_notMem_tsupport
  intro hp
  exact hi ((X.finite (R + 1)).mem_toFinset.mpr
    ((hR (X.pos i, X.mark i) hp).trans_lt (lt_add_one R)))

omit [l.NeBot] in
/-- Real tests on marked configurations also give convergence for complex tests. -/
theorem tendsto_compact
    (hv : ∀ g : Plane × ℂ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => Marked.test g (Z n)) l (𝓝 (Marked.test g Y)))
    {g : Plane × ℂ → ℂ} (hg : Continuous g) (hk : HasCompactSupport g) :
    Tendsto (fun n => ∑' i : (Z n).Site, g ((Z n).pos i, (Z n).mark i)) l
      (𝓝 (∑' i : Y.Site, g (Y.pos i, Y.mark i))) := by
  let S (X : Marked) := ∑' i : X.Site, g (X.pos i, X.mark i)
  have hre (X : Marked) : (S X).re = Marked.test (Complex.re ∘ g) X :=
    Complex.re_tsum (summable_compact X hk)
  have him (X : Marked) : (S X).im = Marked.test (Complex.im ∘ g) X :=
    Complex.im_tsum (summable_compact X hk)
  have hr : Tendsto (fun n => (S (Z n)).re) l (𝓝 (S Y).re) := by
    simp only [hre]
    exact hv _ (Complex.continuous_re.comp hg) (hk.comp_left Complex.zero_re)
  have hi : Tendsto (fun n => (S (Z n)).im) l (𝓝 (S Y).im) := by
    simp only [him]
    exact hv _ (Complex.continuous_im.comp hg) (hk.comp_left Complex.zero_im)
  simpa only [Complex.re_add_im] using hr.ofReal.add (hi.ofReal.mul_const Complex.I)

/-- Approximate by one compactly supported test for all configurations
with this count bound. The cutoff includes the whole circle of marks. -/
private theorem approx_compact (N : ℕ) {w : ℂ → ℂ} (hw : Continuous w)
    (hu : ∀ z : ℂ, ‖z‖ = 1 → ‖w z‖ ≤ 1) (f : 𝓢(Plane, ℂ)) (x : Plane)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Plane × ℂ → ℂ, Continuous g ∧ HasCompactSupport g ∧
      ∀ X : Marked, UnitBound X N →
        dist (∑' i : X.Site, w (X.mark i) * f (X.pos i - x))
          (∑' i : X.Site, g (X.pos i, X.mark i)) < ε := by
  obtain ⟨R, hR⟩ := (uniform_tail N f hε).exists
  have hK := (isCompact_closedBall x R).prod (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨χ, hχ, _, hχk, hχb⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty _)
  let F (p : Plane × ℂ) := w p.2 * f (p.1 - x)
  have hF : Continuous F := (hw.comp continuous_snd).mul
    (f.continuous.comp (continuous_fst.sub continuous_const))
  refine ⟨fun p => χ p • F p, χ.continuous.smul hF, hχk.smul_right (f' := F), ?_⟩
  intro X hN
  have hs := summable_mul (X := X) ⟨N, hN⟩ (w := fun i => w (X.mark i))
    (fun i => hu _ (X.unit i)) f x
  let t (i : X.Site) := if R ≤ ‖X.pos i - x‖ then ‖f (X.pos i - x)‖ else 0
  have ht : Summable t := by
    simpa only [pow_zero, one_mul] using summable_moment_tail (X := X) ⟨N, hN⟩ 0 f x R
  have hg : HasCompactSupport (fun p => χ p • F p) := hχk.smul_right (f' := F)
  rw [dist_eq_norm, ← hs.tsum_sub (summable_compact X hg)]
  refine lt_of_le_of_lt (tsum_of_norm_bounded ht.hasSum ?_) (hR X hN x)
  intro i
  let p := (X.pos i, X.mark i)
  change ‖F p - χ p • F p‖ ≤ t i
  unfold t
  split
  · have he : F p - χ p • F p = (1 - χ p) • F p := by rw [sub_smul, one_smul]
    have h : 0 ≤ 1 - χ p := sub_nonneg.mpr (hχb p).2
    rw [he, norm_smul, Real.norm_of_nonneg h]
    refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχb p).1)).trans ?_
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu _ (X.unit i))
  · rename_i hi
    have he : χ p = 1 := hχ (show p ∈ Metric.closedBall x R ×ˢ Metric.closedBall (0 : ℂ) 1 from
      ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (not_le.mp hi).le),
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (X.unit i).le)⟩)
    simp [he]

/-- Under a common bound on counts in unit disks, marked vague convergence
implies convergence of translated Schwartz sums even along converging centers.
Use the identity weight for marked sums or the constant one for ordinary sums. -/
theorem tendsto_sum (hZ : ∀ n, UnitBound (Z n) N)
    (hv : ∀ g : Plane × ℂ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => Marked.test g (Z n)) l (𝓝 (Marked.test g Y)))
    {w : ℂ → ℂ} (hw : Continuous w) (hu : ∀ z : ℂ, ‖z‖ = 1 → ‖w z‖ ≤ 1)
    (f : 𝓢(Plane, ℂ)) {x : ι → Plane} {y : Plane} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun n => ∑' i : (Z n).Site, w ((Z n).mark i) * f ((Z n).pos i - x n)) l
      (𝓝 (∑' i : Y.Site, w (Y.mark i) * f (Y.pos i - y))) := by
  let S (X : Marked) (a : Plane) := ∑' i : X.Site, w (X.mark i) * f (X.pos i - a)
  have hfixed : Tendsto (fun n => S (Z n) y) l (𝓝 (S Y y)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hε3 : 0 < ε / 3 := by positivity
    obtain ⟨g, hg, hk, he⟩ := approx_compact N hw hu f y hε3
    let T (X : Marked) := ∑' i : X.Site, g (X.pos i, X.mark i)
    have ht : Tendsto (fun n => T (Z n)) l (𝓝 (T Y)) := tendsto_compact hv hg hk
    filter_upwards [Metric.tendsto_nhds.mp ht _ hε3] with n hn
    have h₁ : dist (S (Z n) y) (T (Z n)) < ε / 3 := he _ (hZ n)
    have h₂ : dist (S Y y) (T Y) < ε / 3 := he _ (unitBound_of_tendsto hZ hv)
    change dist (T (Z n)) (T Y) < ε / 3 at hn
    change dist (S (Z n) y) (S Y y) < ε
    rw [dist_comm] at h₂
    linarith only [h₁, hn, h₂, dist_triangle (S (Z n) y) (T (Z n)) (T Y),
      dist_triangle (S (Z n) y) (T Y) (S Y y)]
  obtain ⟨C, _, hLip⟩ := uniform_lipschitz N f
  have hmove : Tendsto (fun n => S (Z n) (x n) - S (Z n) y) l (𝓝 0) := by
    have ht : Tendsto (fun n => C * ‖x n - y‖) l (𝓝 0) := by
      simpa using (hx.sub_const y).norm.const_mul C
    exact squeeze_zero_norm (fun n => hLip _ (hZ n) (fun i => w ((Z n).mark i))
      (fun i => hu _ ((Z n).unit i)) (x n) y) ht
  simpa only [sub_add_cancel, zero_add] using hmove.add hfixed

/-- With commonly bounded unit-disk counts and marked vague convergence, the
translated fields converge uniformly on each compact set of centers. -/
theorem tendstoLocallyUniformly_sum (hZ : ∀ n, UnitBound (Z n) N)
    (hv : ∀ g : Plane × ℂ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => Marked.test g (Z n)) l (𝓝 (Marked.test g Y)))
    {w : ℂ → ℂ} (hw : Continuous w) (hu : ∀ z : ℂ, ‖z‖ = 1 → ‖w z‖ ≤ 1)
    (f : 𝓢(Plane, ℂ)) :
    TendstoLocallyUniformly
      (fun n x => ∑' i : (Z n).Site, w ((Z n).mark i) * f ((Z n).pos i - x))
      (fun x => ∑' i : Y.Site, w (Y.mark i) * f (Y.pos i - x)) l := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_
  have hc := continuous_sum (X := Y) ⟨N, unitBound_of_tendsto hZ hv⟩
    (w := fun i => w (Y.mark i)) (fun i => hu _ (Y.unit i)) f
  have h₂ : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have ht := tendsto_sum (Z := fun p : ι × Plane => Z p.1)
    (fun p => hZ p.1) (fun g hg hk => (hv g hg hk).comp tendsto_fst) hw hu f h₂
  exact (((hc.tendsto x).comp h₂).prodMk_nhds ht).mono_right (nhds_le_uniformity _)

open FourierTransform

/-- Fourier gap identities pass to marked vague limits under a common unit count. -/
theorem gap_of_tendsto (hZ : ∀ n, UnitBound (Z n) N)
    (hv : ∀ g : Plane × ℂ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => Marked.test g (Z n)) l (𝓝 (Marked.test g Y)))
    {w : ℂ → ℂ} (hw : Continuous w) (hu : ∀ z : ℂ, ‖z‖ = 1 → ‖w z‖ ≤ 1)
    {r : ℝ} {mass : ℂ} (hgap : ∀ n, (Z n).Gap (fun i => w ((Z n).mark i)) r mass) :
    Y.Gap (fun i => w (Y.mark i)) r mass := by
  intro f hk hs
  have ht := tendsto_sum hZ hv hw hu (𝓕 f) (tendsto_const_nhds (x := (0 : Plane)))
  simp only [sub_zero] at ht
  have he (n : ι) : (∑' i : (Z n).Site, w ((Z n).mark i) * (𝓕 f) ((Z n).pos i)) =
      mass * f 0 := (hgap n f hk hs).tsum_eq
  simp only [he] at ht
  have hY : Y.TranslationBounded := ⟨N, unitBound_of_tendsto hZ hv⟩
  have hsum := (summable_mul hY (w := fun i => w (Y.mark i))
    (fun i => hu _ (Y.unit i)) (𝓕 f) 0).hasSum
  simp only [sub_zero] at hsum
  rwa [tendsto_nhds_unique tendsto_const_nhds ht]

theorem admissible_of_tendsto (hZ : ∀ n, UnitBound (Z n) N)
    (hv : ∀ g : Plane × ℂ → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => Marked.test g (Z n)) l (𝓝 (Marked.test g Y)))
    {u h : ℝ} (ha : ∀ n, (Z n).Admissible u h) : Y.Admissible u h := by
  refine ⟨⟨N, unitBound_of_tendsto hZ hv⟩, ?_, ?_⟩
  · exact gap_of_tendsto hZ hv (w := fun _ => 1) continuous_const (by simp)
      (fun n => (ha n).2.1)
  · exact gap_of_tendsto hZ hv (w := id) continuous_id (fun _ hz => hz.le)
      (fun n => (ha n).2.2)

end Limits

end MarkedGaps.Tail
