-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

/-!
# Counting in balls
Version 1.00. Use the bounded fundamental cell to compare populations with inner and outer volumes.
-/

@[expose] public section
noncomputable section

namespace FourierGaps
open D4GaussianOptimality MeasureTheory Filter Real
open scoped Topology ENNReal Classical

private theorem d4FundDomain_tile :
    (⋃ v : D4, (fun x => (v : E4) + x) '' d4FundDomain) = Set.univ ∧
    Pairwise (fun u v : D4 => Disjoint ((fun x => (u : E4) + x) '' d4FundDomain)
      ((fun x => (v : E4) + x) '' d4FundDomain)) := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by simp [finrank_euclideanSpace]
  let B : Module.Basis (Fin 4) ℝ E4 := basisOfLinearIndependentOfCardEqFinrank linearIndependent_d4BasisVec hcard
  have hBi : ∀ i : Fin 4, B i = d4BasisVec i := fun i => by simp [B]
  have hbasis_D4 : ∀ n : Fin 4 → ℤ, (∑ i : Fin 4, (n i : ℝ) • d4BasisVec i) ∈ D4 := by
    intro n
    rw [isPeriodicWith_D4.2.2.2]
    exact ⟨0, by simp, n, by rw [zero_add]; rfl⟩
  have hD4_int : ∀ v ∈ D4, ∃ n : Fin 4 → ℤ, v = ∑ i : Fin 4, (n i : ℝ) • d4BasisVec i := by
    intro v hv
    obtain ⟨f, hf, n, he⟩ := (Set.ext_iff.mp isPeriodicWith_D4.2.2.2 v).mp hv
    rw [Finset.mem_singleton] at hf
    rw [hf, zero_add] at he
    exact ⟨n, he⟩
  constructor
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let c : Fin 4 → ℝ := fun i => B.repr x i
    let n : Fin 4 → ℤ := fun i => ⌊c i⌋
    let t : Fin 4 → ℝ := fun i => c i - (n i : ℝ)
    refine ⟨⟨∑ i : Fin 4, (n i : ℝ) • d4BasisVec i, hbasis_D4 n⟩,
      ∑ i : Fin 4, t i • d4BasisVec i, ⟨t, fun i => ⟨Int.fract_nonneg (c i), Int.fract_lt_one (c i)⟩, rfl⟩, ?_⟩
    have hx : x = ∑ i : Fin 4, c i • d4BasisVec i := by
      simpa only [c, hBi] using (B.sum_repr x).symm
    dsimp only
    rw [← Finset.sum_add_distrib, hx]
    refine Finset.sum_congr rfl fun i _ => by rw [← add_smul]; dsimp [t]; ring_nf
  · intro u v huv
    rw [Set.disjoint_left]
    rintro x ⟨y₁, ⟨t₁, ht₁, rfl⟩, h1⟩ ⟨y₂, ⟨t₂, ht₂, rfl⟩, h2⟩
    rcases hD4_int u.1 u.2 with ⟨nu, hnu⟩
    rcases hD4_int v.1 v.2 with ⟨nv, hnv⟩
    have heq : ∑ i : Fin 4, ((nu i : ℝ) + t₁ i) • B i = ∑ i : Fin 4, ((nv i : ℝ) + t₂ i) • B i := by
      simp_rw [hBi, add_smul, Finset.sum_add_distrib, ← hnu, ← hnv]
      exact h1.trans h2.symm
    have hcoeff : ∀ i : Fin 4, (nu i : ℝ) + t₁ i = (nv i : ℝ) + t₂ i := fun i => by
      have := congrArg (fun z => B.repr z i) heq
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at this
      simp only [map_add, map_smul, B.repr_self, add_apply, smul_apply,
        smul_eq_mul, Finsupp.single_apply] at this
      fin_cases i <;> simpa using this
    have hn_eq : nu = nv := by
      funext i
      have hi := hcoeff i
      have h1a := ht₁ i; have h2a := ht₂ i
      have hlt1 : ((nu i - nv i : ℤ) : ℝ) < 1 := by push_cast; linarith
      have hgt1 : (-1 : ℝ) < ((nu i - nv i : ℤ) : ℝ) := by push_cast; linarith
      have hlt1' : nu i - nv i < 1 := by exact_mod_cast hlt1
      have hgt1' : -1 < nu i - nv i := by exact_mod_cast hgt1
      omega
    exact huv (Subtype.ext (by rw [hnu, hnv, hn_eq]))

private theorem d4FundDomain_measurableSet : MeasurableSet d4FundDomain := by
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by simp [finrank_euclideanSpace]
  let B : Module.Basis (Fin 4) ℝ E4 := basisOfLinearIndependentOfCardEqFinrank linearIndependent_d4BasisVec hcard
  have hBi : ∀ i : Fin 4, B i = d4BasisVec i := fun i => by simp [B]
  have heq : d4FundDomain = ⋂ i : Fin 4, {x : E4 | 0 ≤ B.repr x i ∧ B.repr x i < 1} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, d4FundDomain, latticeFundDomain]
    constructor
    · rintro ⟨t, ht, rfl⟩ i
      have hrep : B.repr (∑ j : Fin 4, t j • d4BasisVec j) i = t i := by
        simp_rw [← hBi]
        rw [Fin.sum_univ_four]
        simp only [map_add, map_smul, B.repr_self, add_apply, smul_apply,
          smul_eq_mul, Finsupp.single_apply]
        fin_cases i <;> simp
      rw [hrep]; exact ht i
    · intro hx
      refine ⟨fun i => B.repr x i, hx, ?_⟩
      simpa only [hBi] using (B.sum_repr x).symm
  rw [heq]
  refine MeasurableSet.iInter fun i => ?_
  let f : E4 → ℝ := fun x => B.repr x i
  have hf : Continuous f := by
    have hlin : Continuous (B.equivFun : E4 →ₗ[ℝ] (Fin 4 → ℝ)) := LinearMap.continuous_of_finiteDimensional _
    exact (continuous_apply i).comp hlin
  exact (measurableSet_le measurable_const hf.measurable).inter (measurableSet_lt hf.measurable measurable_const)



/-- Volume scaling of Euclidean balls in `E4`. -/
private lemma volume_ball_e4_kernel (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : E4) r)).toReal =
      r ^ 4 * (volume (Metric.ball (0 : E4) 1)).toReal := by
  rw [InnerProductSpace.volume_ball (0 : E4) r, InnerProductSpace.volume_ball (0 : E4) 1]
  have hdim : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
  rw [hdim]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

private lemma volume_ball1_e4_kernel_pos : 0 < (volume (Metric.ball (0 : E4) 1)).toReal := by
  have hne0 : volume (Metric.ball (0 : E4) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
  have hneTop : volume (Metric.ball (0 : E4) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  exact ENNReal.toReal_pos hne0 hneTop


private def radius : ℝ := ∑ i, ‖d4BasisVec i‖

private theorem radius_nonneg : 0 ≤ radius := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

private theorem norm_le_radius {x : E4} (hx : x ∈ d4FundDomain) : ‖x‖ ≤ radius := by
  obtain ⟨t, ht, rfl⟩ := hx
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (ht i).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (ht i).2.le

private def tile (v : D4) : Set E4 := (fun x => (v : E4) + x) '' d4FundDomain

private lemma tile_volume (v : D4) : volume (tile v) = 2 := by
  refine Eq.trans ?_ volume_d4FundDomain
  simp [tile, Set.image_add_left]

private theorem volume_tiles (s : Finset D4) :
    volume (⋃ v ∈ s, tile v) = s.card * (2 : ℝ≥0∞) := by
  have hd : Set.PairwiseDisjoint (s : Set D4) tile :=
    fun _ _ _ _ h => d4FundDomain_tile.2 h
  have hm : ∀ v ∈ s, MeasurableSet (tile v) := by
    intro v _
    rw [tile, Set.image_add_left]
    exact d4FundDomain_measurableSet.preimage (by fun_prop)
  rw [measure_biUnion_finset hd hm]
  simp [tile_volume]

private theorem checkerboard_count_bounds (r : ℝ) :
    volume.real (Metric.ball (0 : E4) (r - radius)) ≤ (checkerboard.window r).card * (2 : ℝ) ∧
    (checkerboard.window r).card * (2 : ℝ) ≤ volume.real (Metric.ball (0 : E4) (r + radius)) := by
  let S : Finset D4 := checkerboard.window r
  have he (v : D4) : v ∈ S ↔ ‖(v : E4)‖ < r := Config.mem_window (X := checkerboard)
  have hlo : Metric.ball (0 : E4) (r - radius) ⊆ ⋃ v ∈ S, tile v := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    obtain ⟨v, y, hy, heq⟩ := Set.mem_iUnion.mp
      (show x ∈ ⋃ v : D4, (fun z => (v : E4) + z) '' d4FundDomain by
        rw [d4FundDomain_tile.1]; trivial)
    have hv : v ∈ S := by
      apply (he v).mpr
      have hxy : (v : E4) = x - y := by rw [← heq, add_sub_cancel_right]
      calc
        ‖(v : E4)‖ = ‖x - y‖ := congrArg norm hxy
        _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < r := by linarith [norm_le_radius hy]
    exact Set.mem_iUnion₂.mpr ⟨v, hv, y, hy, heq⟩
  have hhi : (⋃ v ∈ S, tile v) ⊆ Metric.ball (0 : E4) (r + radius) := by
    intro x hx
    obtain ⟨v, hv, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ((he v).mp hv) (norm_le_radius hy))
  have hm : volume.real (⋃ v ∈ S, tile v) = (S.card : ℝ) * 2 := by
    rw [measureReal_def, volume_tiles, ENNReal.toReal_mul]
    simp
  change _ ≤ (S.card : ℝ) * 2 ∧ (S.card : ℝ) * 2 ≤ _
  rw [← hm]
  exact ⟨measureReal_mono hlo (by rw [volume_tiles]; finiteness),
    measureReal_mono hhi measure_ball_lt_top.ne⟩

theorem ball_volume_ratio (s : ℝ) :
    Tendsto (fun r : ℝ => volume.real (Metric.ball (0 : E4) (r + s)) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 1) := by
  have hr : Tendsto (fun r : ℝ => 1 + s / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := s) |>.div_atTop tendsto_id)
  have hl := hr.pow 4
  rw [one_pow] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-s)] with r hr0 hrs
  simp only [measureReal_def, volume_ball_e4_kernel _ hr0.le,
    volume_ball_e4_kernel (r + s) (by linarith : 0 ≤ r + s)]
  have hV := volume_ball1_e4_kernel_pos
  field_simp

theorem checkerboard_density : checkerboard.HalfDensity := by
  have hl := (ball_volume_ratio (-radius)).div_const (2 : ℝ)
  have hu := (ball_volume_ratio radius).div_const (2 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards with r
    rw [← sub_eq_add_neg]
    have h := div_le_div_of_nonneg_right (checkerboard_count_bounds r).1
      (measureReal_nonneg (μ := volume) (s := Metric.ball (0 : E4) r))
    change _ / _ / 2 ≤ _
    convert div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2) using 1
    ring
  · filter_upwards with r
    have h := div_le_div_of_nonneg_right (checkerboard_count_bounds r).2
      (measureReal_nonneg (μ := volume) (s := Metric.ball (0 : E4) r))
    convert div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2) using 1
    ring

theorem Config.HalfDensity.count_ratio {X : Config} (h : X.HalfDensity) (R : ℝ) :
    Tendsto (fun r : ℝ => ((X.window (r - R)).card : ℝ) / (X.window r).card)
      atTop (𝓝 1) := by
  unfold Config.HalfDensity at h
  have hr : Tendsto (fun r : ℝ => r + -R) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b + R)] with r hr
    linarith
  have ht := ((h.comp hr).mul (ball_volume_ratio (-R))).div h (by norm_num)
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop R] with r hr0 hrR
  have hv (x : ℝ) (hx : 0 < x) : 0 < volume.real (Metric.ball (0 : E4) x) := by
    exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hx)).ne'
      measure_ball_lt_top.ne
  have h1 := hv r hr0
  have h2 := hv (r + -R) (by linarith)
  simp only [Pi.div_apply, sub_eq_add_neg]
  rw [div_mul_div_cancel₀ h2.ne', div_div_div_cancel_right₀ h1.ne']

end FourierGaps
