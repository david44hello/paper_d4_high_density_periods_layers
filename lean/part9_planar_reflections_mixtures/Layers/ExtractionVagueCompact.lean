-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Vague

@[expose] public section
noncomputable section

namespace Layers.Extraction.VagueCompact
open D4GaussianOptimality FourierGaps Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Topology ENNReal Classical

/-- Two vague limits of the same sequence of configurations have the same sites and multiplicities. -/
theorem vague_unique_equiv {Z : ℕ → Config} {Y₁ Y₂ : Config}
    (h1 : Config.Vague Z Y₁) (h2 : Config.Vague Z Y₂) :
    ∃ e : Y₁.Site ≃ Y₂.Site, ∀ i, Y₁.pos i = Y₂.pos (e i) := by
  have hmult : ∀ x : E4, ({i : Y₁.Site | Y₁.pos i = x}).ncard = ({j : Y₂.Site | Y₂.pos j = x}).ncard := by
    intro x
    let S₁ := (Y₁.window (‖x‖ + 1)).filter (fun i => Y₁.pos i ≠ x)
    let S₂ := (Y₂.window (‖x‖ + 1)).filter (fun j => Y₂.pos j ≠ x)
    -- Find `r ∈ (0, 1)` isolating `x` from all points in `S₁ ∪ S₂`
    have hr_ex : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        (∀ i ∈ S₁, r ≤ ‖Y₁.pos i - x‖) ∧ (∀ j ∈ S₂, r ≤ ‖Y₂.pos j - x‖) := by
      let D : Finset ℝ := ({1} : Finset ℝ) ∪ (S₁.image fun i => ‖Y₁.pos i - x‖) ∪
        (S₂.image fun j => ‖Y₂.pos j - x‖)
      have hD_ne : D.Nonempty := ⟨1, by simp [D]⟩
      refine ⟨D.min' hD_ne, ?_, ?_, ?_, ?_⟩
      · rw [Finset.lt_min'_iff]
        intro d hd
        simp only [D, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hd
        rcases hd with (rfl | ⟨i, hi, rfl⟩) | ⟨j, hj, rfl⟩
        · exact zero_lt_one
        · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hi).2)
        · exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2)
      · exact Finset.min'_le D 1 (by simp [D])
      · intro i hi
        refine Finset.min'_le D _ ?_
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
      · intro j hj
        refine Finset.min'_le D _ ?_
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    obtain ⟨r, hr_pos, hr_le1, hS1, hS2⟩ := hr_ex
    let f : E4 → ℝ := fun y => max 0 (1 - ‖y - x‖ / r)
    have hf_cont : Continuous f :=
      continuous_const.max (continuous_const.sub ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const r))
    have hf_supp : HasCompactSupport f := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (‖x‖ + 1)) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
      have hge : r ≤ ‖y - x‖ := by
        have := norm_add_le (y - x) x; simp only [sub_add_cancel] at this; linarith
      have : 1 ≤ ‖y - x‖ / r := (one_le_div hr_pos).mpr hge
      exact max_eq_left (by linarith)
    have heval : ∀ (W : Config) (hW : ∀ i ∈ (W.window (‖x‖ + 1)).filter (fun i => W.pos i ≠ x),
        r ≤ ‖W.pos i - x‖),
        (∑' i : W.Site, f (W.pos i)) = (({i : W.Site | W.pos i = x}).ncard : ℝ) := by
      intro W hW
      have hsub_fin : {i : W.Site | W.pos i = x}.Finite :=
        (W.finite (‖x‖ + 1)).subset fun i hi => by change ‖W.pos i‖ < ‖x‖ + 1; rw [hi]; linarith
      rw [tsum_eq_sum (s := hsub_fin.toFinset)]
      · have hsum1 : ∑ i ∈ hsub_fin.toFinset, f (W.pos i) = ∑ _i ∈ hsub_fin.toFinset, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi => by
            have hix : W.pos i = x := (Set.Finite.mem_toFinset hsub_fin).mp hi
            simp [f, hix]
        rw [hsum1, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hsub_fin]
      · intro i hi
        have hne : W.pos i ≠ x := fun h => hi ((Set.Finite.mem_toFinset hsub_fin).mpr h)
        by_cases hwin : i ∈ W.window (‖x‖ + 1)
        · have hge := hW i (Finset.mem_filter.mpr ⟨hwin, hne⟩)
          have : 1 ≤ ‖W.pos i - x‖ / r := (one_le_div hr_pos).mpr hge
          exact max_eq_left (by linarith)
        · have hge1 : ‖x‖ + 1 ≤ ‖W.pos i‖ := le_of_not_gt fun h => hwin (Config.mem_window.mpr h)
          have hge : r ≤ ‖W.pos i - x‖ := by
            have := norm_add_le (W.pos i - x) x; simp only [sub_add_cancel] at this; linarith
          have : 1 ≤ ‖W.pos i - x‖ / r := (one_le_div hr_pos).mpr hge
          exact max_eq_left (by linarith)
    have hlim_eq : (∑' i : Y₁.Site, f (Y₁.pos i)) = ∑' j : Y₂.Site, f (Y₂.pos j) :=
      tendsto_nhds_unique (h1 f hf_cont hf_supp) (h2 f hf_cont hf_supp)
    rw [heval Y₁ hS1, heval Y₂ hS2] at hlim_eq
    exact_mod_cast hlim_eq
  -- Build fiberwise bijections and glue along `Equiv.sigmaFiberEquiv`!
  have hfib : ∀ x : E4, Nonempty ({i : Y₁.Site // Y₁.pos i = x} ≃ {j : Y₂.Site // Y₂.pos j = x}) := by
    intro x
    have hf1 : {i : Y₁.Site | Y₁.pos i = x}.Finite :=
      (Y₁.finite (‖x‖ + 1)).subset fun i hi => by change ‖Y₁.pos i‖ < ‖x‖ + 1; rw [hi]; linarith
    have hf2 : {j : Y₂.Site | Y₂.pos j = x}.Finite :=
      (Y₂.finite (‖x‖ + 1)).subset fun j hj => by change ‖Y₂.pos j‖ < ‖x‖ + 1; rw [hj]; linarith
    let : Fintype {i : Y₁.Site // Y₁.pos i = x} := hf1.fintype
    let : Fintype {j : Y₂.Site // Y₂.pos j = x} := hf2.fintype
    have hc1 : Fintype.card {i : Y₁.Site // Y₁.pos i = x} = ({i : Y₁.Site | Y₁.pos i = x}).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hf1]
      exact (Set.Finite.card_toFinset hf1).symm
    have hc2 : Fintype.card {j : Y₂.Site // Y₂.pos j = x} = ({j : Y₂.Site | Y₂.pos j = x}).ncard := by
      rw [Set.ncard_eq_toFinset_card _ hf2]
      exact (Set.Finite.card_toFinset hf2).symm
    exact ⟨Fintype.equivOfCardEq (by rw [hc1, hc2, hmult x])⟩
  let eFib : ∀ x : E4, {i : Y₁.Site // Y₁.pos i = x} ≃ {j : Y₂.Site // Y₂.pos j = x} :=
    fun x => Classical.choice (hfib x)
  let e : Y₁.Site ≃ Y₂.Site :=
    (Equiv.sigmaFiberEquiv Y₁.pos).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv Y₂.pos))
  refine ⟨e, fun i => ?_⟩
  change Y₁.pos i = Y₂.pos (eFib (Y₁.pos i) ⟨i, rfl⟩).1
  exact (eFib (Y₁.pos i) ⟨i, rfl⟩).2.symm

/-- Pushforward of a `Config` by a linear isometry equivalence `O : E4 ≃ₗᵢ[ℝ] E4`. -/
def mapIsom (X : Config) (O : E4 ≃ₗᵢ[ℝ] E4) : Config where
  Site := X.Site
  pos i := O (X.pos i)
  finite r := by
    convert X.finite r using 1
    ext i; simp [O.norm_map]

private lemma tendsto_sum_fin4 {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    {f : Fin 4 → ℕ → α} {a : Fin 4 → α} (hf : ∀ i, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k => ∑ i : Fin 4, f i k) atTop (𝓝 (∑ i : Fin 4, a i)) := by
  simp_rw [Fin.sum_univ_four]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

/-- Compactness of `O(4)`: every sequence of linear isometries of `E4` has a convergent subsequence. -/
theorem orthogonal_subseq_compact (O : ℕ → (E4 ≃ₗᵢ[ℝ] E4)) :
    ∃ (φ : ℕ → ℕ) (O_lim : E4 ≃ₗᵢ[ℝ] E4), StrictMono φ ∧
      ∀ x : E4, Tendsto (fun k => O (φ k) x) atTop (𝓝 (O_lim x)) := by
  let std : Fin 4 → E4 := fun i => WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0)
  let seq : ℕ → (Fin 4 → E4) := fun k i => O k (std i)
  have hmem : ∀ k, seq k ∈ Set.pi Set.univ (fun _ : Fin 4 => Metric.closedBall (0 : E4) 1) := by
    intro k i _
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [seq]; rw [LinearIsometryEquiv.norm_map]
    have hsq : ‖std i‖ ^ 2 = 1 := by
      simp [std, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    nlinarith [hsq, norm_nonneg (std i)]
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin 4 => Metric.closedBall (0 : E4) 1)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨v, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  have hv_tend : ∀ i : Fin 4, Tendsto (fun k => O (φ k) (std i)) atTop (𝓝 (v i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp hφ_tend
  have hlin : ∀ x : E4, x = ∑ i : Fin 4, x i • std i := fun x => by
    ext j; simp [std, Finset.sum_apply]
  let f : E4 →ₗ[ℝ] E4 :=
    { toFun := fun x => ∑ i : Fin 4, x i • v i
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
  have hf_tend : ∀ x : E4, Tendsto (fun k => O (φ k) x) atTop (𝓝 (f x)) := fun x => by
    have hrew : ∀ k, O (φ k) x = ∑ i : Fin 4, x i • O (φ k) (std i) := fun k => by
      conv_lhs => rw [hlin x]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => map_smul _ _ _
    simp_rw [hrew]
    exact tendsto_sum_fin4 fun i => (hv_tend i).const_smul (x i)
  have hf_norm : ∀ x : E4, ‖f x‖ = ‖x‖ := fun x => by
    have h1 : Tendsto (fun k => ‖O (φ k) x‖) atTop (𝓝 ‖f x‖) :=
      (continuous_norm.tendsto (f x)).comp (hf_tend x)
    have h2 : (fun k => ‖O (φ k) x‖) = fun _ => ‖x‖ := funext fun k => (O (φ k)).norm_map x
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  let L : E4 →ₗᵢ[ℝ] E4 := ⟨f, hf_norm⟩
  have hsurj : Function.Surjective L := by
    have hinj : Function.Injective L.toLinearMap := L.injective
    exact LinearMap.injective_iff_surjective.mp hinj
  let O_lim : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.ofSurjective L hsurj
  exact ⟨φ, O_lim, hφ_mono, hf_tend⟩

/-- Pointwise convergence `O k → O_lim` of linear isometries preserves vague convergence under `mapIsom`. -/
theorem vague_mapIsom_tendsto {Z : ℕ → Config} {Y : Config}
    {O : ℕ → (E4 ≃ₗᵢ[ℝ] E4)} {O_lim : E4 ≃ₗᵢ[ℝ] E4}
    (hV : Config.Vague Z Y)
    (hO : ∀ x : E4, Tendsto (fun k => O k x) atTop (𝓝 (O_lim x))) :
    Config.Vague (fun k => mapIsom (Z k) (O k).symm) (mapIsom Y O_lim.symm) := by
  -- First note `(O k).symm x → O_lim.symm x` pointwise because `‖O_k⁻¹ x - O_lim⁻¹ x‖ = ‖x - O_k (O_lim⁻¹ x)‖ → 0`!
  have hO_symm : ∀ x : E4, Tendsto (fun k => (O k).symm x) atTop (𝓝 (O_lim.symm x)) := fun x => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := Metric.tendsto_nhds.mp (hO (O_lim.symm x)) ε hε
    filter_upwards [h] with k hk
    rw [dist_eq_norm, ← (O k).norm_map ((O k).symm x - O_lim.symm x), map_sub,
      (O k).apply_symm_apply, norm_sub_rev]
    simpa [dist_eq_norm, O_lim.apply_symm_apply] using hk
  -- Operator norm bound `‖(O k).symm x - O_lim.symm x‖ ≤ M_k * ‖x‖` with `M_k → 0`!
  let std : Fin 4 → E4 := fun i => WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0)
  let M : ℕ → ℝ := fun k => ∑ i : Fin 4, ‖(O k).symm (std i) - O_lim.symm (std i)‖
  have hM_tend : Tendsto M atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin 4, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_sum_fin4 fun i => ?_
    have h : Tendsto (fun k => ‖(O k).symm (std i) - O_lim.symm (std i)‖) atTop
        (𝓝 ‖O_lim.symm (std i) - O_lim.symm (std i)‖) :=
      ((hO_symm (std i)).sub tendsto_const_nhds).norm
    simpa only [sub_self, norm_zero] using h
  have hM_bound : ∀ k (x : E4), ‖(O k).symm x - O_lim.symm x‖ ≤ M k * ‖x‖ := fun k x => by
    have hlin : x = ∑ i : Fin 4, x i • std i := by ext j; simp [std, Finset.sum_apply]
    have hsub : (O k).symm x - O_lim.symm x = ∑ i : Fin 4, x i • ((O k).symm (std i) - O_lim.symm (std i)) := by
      conv_lhs => rw [hlin]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_sub]
    rw [hsub]
    calc ‖∑ i : Fin 4, x i • ((O k).symm (std i) - O_lim.symm (std i))‖
        ≤ ∑ i : Fin 4, ‖x i • ((O k).symm (std i) - O_lim.symm (std i))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 4, ‖x‖ * ‖(O k).symm (std i) - O_lim.symm (std i)‖ :=
          Finset.sum_le_sum fun i _ => by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) (norm_nonneg _)
      _ = M k * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]
  -- Apply vague convergence directly on each compactly supported `f : E4 → ℝ`!
  intro f hf hfc
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hr_pos : 0 < max 1 r := lt_of_lt_of_le zero_lt_one (le_max_left 1 r)
  set R : ℝ := max 1 r
  have hz : ∀ x : E4, R ≤ ‖x‖ → f x = 0 := fun x hx => by
    apply image_eq_zero_of_notMem_tsupport; intro hxs
    have hlt := Metric.mem_ball.mp (hr hxs); rw [dist_zero_right] at hlt
    linarith [le_max_right (1 : ℝ) r]
  have hV_lim : Config.Vague (fun k => mapIsom (Z k) O_lim.symm) (mapIsom Y O_lim.symm) := by
    intro g hg hgc
    exact hV (g ∘ O_lim.symm) (hg.comp O_lim.symm.continuous) (hgc.comp_homeomorph O_lim.symm.toHomeomorph)
  obtain ⟨C, hC, hcount⟩ := vague_window_bound hV_lim R
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hhalf : 0 < η / 2 := half_pos hη
  let a : ℝ := (η / 2) / C
  have ha : 0 < a := div_pos hhalf hC
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) a ha
  have hM_small : ∀ᶠ k in atTop, M k * R < δ := by
    have h := hM_tend.mul_const R; rw [zero_mul] at h
    exact h.eventually_lt tendsto_const_nhds hδ
  have htest := Metric.tendsto_nhds.mp (hV_lim f hf hfc) (η / 2) hhalf
  filter_upwards [hcount, hM_small, htest] with k hk hMk hfk
  have hsum_eq1 : (∑' i : (Z k).Site, f ((O k).symm ((Z k).pos i))) =
      ∑ i ∈ (mapIsom (Z k) O_lim.symm).window R, f ((O k).symm ((Z k).pos i)) := by
    refine tsum_eq_sum fun i hi => hz _ ?_
    rw [(O k).symm.norm_map]
    have h1 : R ≤ ‖O_lim.symm ((Z k).pos i)‖ := le_of_not_gt fun h => hi (Config.mem_window.mpr h)
    rwa [O_lim.symm.norm_map] at h1
  have hsum_eq2 : (∑' i : (Z k).Site, f (O_lim.symm ((Z k).pos i))) =
      ∑ i ∈ (mapIsom (Z k) O_lim.symm).window R, f (O_lim.symm ((Z k).pos i)) := by
    refine tsum_eq_sum fun i hi => hz _ (le_of_not_gt fun h => hi (Config.mem_window.mpr h))
  have herr : dist (∑' i : (Z k).Site, f ((O k).symm ((Z k).pos i)))
      (∑' i : (Z k).Site, f (O_lim.symm ((Z k).pos i))) ≤
      (((mapIsom (Z k) O_lim.symm).window R).card : ℝ) * a := by
    rw [hsum_eq1, hsum_eq2]
    calc dist (∑ i ∈ (mapIsom (Z k) O_lim.symm).window R, f ((O k).symm ((Z k).pos i)))
            (∑ i ∈ (mapIsom (Z k) O_lim.symm).window R, f (O_lim.symm ((Z k).pos i)))
        ≤ ∑ _i ∈ (mapIsom (Z k) O_lim.symm).window R, a := by
          refine dist_sum_sum_le_of_le _ fun i hi => (hu ?_).le
          rw [dist_eq_norm]
          have hnorm : ‖(Z k).pos i‖ < R := by
            have := Config.mem_window.mp hi; simpa [mapIsom, O_lim.symm.norm_map] using this
          have hMnn : 0 ≤ M k := Finset.sum_nonneg fun _ _ => norm_nonneg _
          exact lt_of_le_of_lt (hM_bound k ((Z k).pos i))
            (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm.le hMnn) hMk)
      _ = (((mapIsom (Z k) O_lim.symm).window R).card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod : (((mapIsom (Z k) O_lim.symm).window R).card : ℝ) * a < η / 2 := by
    calc (((mapIsom (Z k) O_lim.symm).window R).card : ℝ) * a < C * a := mul_lt_mul_of_pos_right hk ha
      _ = η / 2 := by rw [mul_comm C a]; exact div_mul_cancel₀ (η / 2) hC.ne'
  have htri := dist_triangle (∑' i : (mapIsom (Z k) (O k).symm).Site, f ((mapIsom (Z k) (O k).symm).pos i))
    (∑' i : (mapIsom (Z k) O_lim.symm).Site, f ((mapIsom (Z k) O_lim.symm).pos i))
    (∑' i : (mapIsom Y O_lim.symm).Site, f ((mapIsom Y O_lim.symm).pos i))
  have herr' : dist (∑' i : (mapIsom (Z k) (O k).symm).Site, f ((mapIsom (Z k) (O k).symm).pos i))
      (∑' i : (mapIsom (Z k) O_lim.symm).Site, f ((mapIsom (Z k) O_lim.symm).pos i)) < η / 2 :=
    herr.trans_lt hprod
  linarith [htri, herr', hfk]

end Layers.Extraction.VagueCompact
