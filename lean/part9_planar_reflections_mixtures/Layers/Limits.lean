-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions

@[expose] public section
noncomputable section

namespace Layers
open Filter
open scoped Topology InnerProductSpace

/-- Convergence of the lattices as sets, independent of the choice of frames.
Every limiting point can be approximated, and no subsequence produces extra points. -/
structure Tracks (seq : ℕ → Frame2) (b : Frame2) : Prop where
  lower : ∀ x ∈ Lattice2 b, ∃ y : ℕ → E2, (∀ n, y n ∈ Lattice2 (seq n)) ∧
    Tendsto y atTop (𝓝 x)
  upper : ∀ (s : ℕ → ℕ), StrictMono s → ∀ (y : ℕ → E2) (x : E2),
    (∀ n, y n ∈ Lattice2 (seq (s n))) → Tendsto y atTop (𝓝 x) → x ∈ Lattice2 b

theorem Tracks.subseq {f : ℕ → Frame2} {b : Frame2} (hf : Tracks f b)
    {s : ℕ → ℕ} (hs : StrictMono s) : Tracks (f ∘ s) b where
  lower x hx := by
    obtain ⟨y, hy, hlim⟩ := hf.lower x hx
    exact ⟨y ∘ s, fun n => hy (s n), hlim.comp hs.tendsto_atTop⟩
  upper t ht := hf.upper (s ∘ t) (hs.comp ht)

private theorem tendsto_apply₂ {T : ℕ → E2 →L[ℝ] E2} {U : E2 →L[ℝ] E2}
    {y : ℕ → E2} {x : E2} (hT : Tendsto T atTop (𝓝 U)) (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => T n (y n)) atTop (𝓝 (U x)) := by
  have h : Continuous (fun p : (E2 →L[ℝ] E2) × E2 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (h.tendsto (U, x)).comp (hT.prodMk_nhds hy)

/-- A sequence of orthogonal maps has a subsequence converging in operator norm.
The limit preserves norms and is surjective by finite dimensionality. -/
private theorem orthogonal_subseq (R : ℕ → E2 ≃ₗᵢ[ℝ] E2) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ U : E2 ≃ₗᵢ[ℝ] E2,
      Tendsto (fun n => (R (s n)).toLinearIsometry.toContinuousLinearMap) atTop
        (𝓝 U.toLinearIsometry.toContinuousLinearMap) := by
  let A (n : ℕ) := (R n).toLinearIsometry.toContinuousLinearMap
  have hA (n : ℕ) : A n ∈ Metric.closedBall (0 : E2 →L[ℝ] E2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (R n).norm_toContinuousLinearMap.le
  obtain ⟨T, _, s, hs, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hA
  have hn (x : E2) : ‖T x‖ = ‖x‖ := by
    have htx : Tendsto (fun n => R (s n) x) atTop (𝓝 (T x)) :=
      tendsto_apply₂ ht (tendsto_const_nhds (x := x))
    apply tendsto_nhds_unique htx.norm
    simp only [LinearIsometryEquiv.norm_map]
    exact tendsto_const_nhds
  let I : E2 →ₗᵢ[ℝ] E2 := ⟨T.toLinearMap, hn⟩
  exact ⟨s, hs, I.toLinearIsometryEquiv rfl, ht⟩

/-- Pull back a convergent sequence by the moving orthogonal maps. Measuring
the distance after applying each map avoids a second subsequence extraction. -/
private theorem tendsto_orthogonal_symm {R : ℕ → E2 ≃ₗᵢ[ℝ] E2} {U : E2 ≃ₗᵢ[ℝ] E2}
    (hR : Tendsto (fun n => (R n).toLinearIsometry.toContinuousLinearMap) atTop
      (𝓝 U.toLinearIsometry.toContinuousLinearMap))
    {y : ℕ → E2} {x : E2} (hy : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun n => (R n).symm (y n)) atTop (𝓝 (U.symm x)) := by
  have hx : Tendsto (fun n => R n (U.symm x)) atTop (𝓝 (U (U.symm x))) :=
    tendsto_apply₂ hR (tendsto_const_nhds (x := U.symm x))
  rw [U.apply_symm_apply] at hx
  have hd := hy.dist hx
  rw [dist_self] at hd
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine hd.congr fun n => ?_
  rw [← (R n).isometry.dist_eq ((R n).symm (y n)) (U.symm x), (R n).apply_symm_apply]

/-- Congruence under the full orthogonal group passes to tracked lattice limits. -/
theorem congruent_limit {f g : ℕ → Frame2} {b c : Frame2} (hf : Tracks f b)
    (hg : Tracks g c) (h : ∀ n, Congruent (f n) (g n)) : Congruent b c := by
  unfold Congruent at h
  choose R hR using h
  obtain ⟨s, hs, U, hU⟩ := orthogonal_subseq R
  refine ⟨U, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hlim⟩ := hg.lower x hx
    refine ⟨U.symm x, ?_, U.apply_symm_apply x⟩
    refine hf.upper s hs (fun n => (R (s n)).symm (y (s n))) _ ?_
      (tendsto_orthogonal_symm (R := R ∘ s) (U := U) hU (hlim.comp hs.tendsto_atTop))
    intro n
    have hym := hy (s n)
    rw [hR] at hym
    obtain ⟨z, hz, he⟩ := hym
    rwa [← he, (R (s n)).symm_apply_apply]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hlim⟩ := hf.lower x hx
    refine hg.upper s hs (fun n => R (s n) (y (s n))) _ ?_
      (tendsto_apply₂ hU (hlim.comp hs.tendsto_atTop))
    intro n
    rw [hR]
    exact ⟨y (s n), hy (s n), rfl⟩

/-- Dual coordinates recover the integer coefficients of points in the moving
lattice. They vary continuously near the independent limiting frame, and the
integers are closed in the reals. -/
private theorem mem_lattice2_of_tendsto {f : ℕ → Frame2} {b : Frame2}
    (hf : Tendsto f atTop (𝓝 b)) (hb : LinearIndependent ℝ b)
    {y : ℕ → E2} {x : E2} (hy : ∀ n, y n ∈ Lattice2 (f n))
    (hx : Tendsto y atTop (𝓝 x)) : x ∈ Lattice2 b := by
  have hd := det2_ne_zero_of_indep hb
  have hdet : Tendsto (fun n => det2 (f n)) atTop (𝓝 (det2 b)) := by
    have h : Continuous det2 := by unfold det2; fun_prop
    exact (h.tendsto b).comp hf
  have hdual (i : Fin 2) :
      Tendsto (fun n => dualBasis2 (f n) i) atTop (𝓝 (dualBasis2 b i)) := by
    have hc (j k : Fin 2) : Tendsto (fun n => f n j k) atTop (𝓝 (b j k)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).tendsto _).comp
        (tendsto_pi_nhds.mp hf j)
    suffices h : Tendsto (fun n => (dualBasis2 (f n) i).ofLp) atTop
        (𝓝 (dualBasis2 b i).ofLp) from
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp h
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact (hc 1 1).div hdet hd
    · exact (hc 1 0).neg.div hdet hd
    · exact (hc 0 1).neg.div hdet hd
    · exact (hc 0 0).div hdet hd
  choose m hm using (show ∀ n, ∃ z, shift2 (f n) z = y n from hy)
  have hcoef (i : Fin 2) : Tendsto (fun n => (m n i : ℝ)) atTop
      (𝓝 ⟪dualBasis2 b i, x⟫_ℝ) := by
    refine ((hdual i).inner (𝕜 := ℝ) hx).congr' ?_
    filter_upwards [hdet.eventually_ne hd] with n hn
    have hpair := (dualBasis2_spec (f n) (indep_of_det2_ne_zero hn)).2.2.2
    rw [← hm n]
    fin_cases i <;> simp [shift2, inner_add_right, inner_smul_right, hpair]
  have hint (i : Fin 2) : ∃ z : ℤ, (z : ℝ) = ⟪dualBasis2 b i, x⟫_ℝ :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto (hcoef i)
      (Eventually.of_forall fun n => ⟨m n i, rfl⟩)
  choose z hz using hint
  have hi (i : Fin 2) : Tendsto (fun n => (m n i : ℝ) • f n i) atTop
      (𝓝 ((z i : ℝ) • b i)) := by
    rw [hz i]
    exact (hcoef i).smul (tendsto_pi_nhds.mp hf i)
  exact ⟨z, tendsto_nhds_unique ((hi 0).add (hi 1)) (hx.congr fun n => (hm n).symm)⟩

/-- Convergence of frames to an independent frame implies tracking of the lattices.
Only the limiting frame needs to be independent. -/
theorem tracks_of_tendsto {f : ℕ → Frame2} {b : Frame2} (hf : Tendsto f atTop (𝓝 b))
    (hb : LinearIndependent ℝ b) : Tracks f b where
  lower := by
    rintro _ ⟨z, rfl⟩
    refine ⟨fun n => shift2 (f n) z, fun n => ⟨z, rfl⟩, ?_⟩
    exact ((tendsto_pi_nhds.mp hf 0).const_smul (z 0 : ℝ)).add
      ((tendsto_pi_nhds.mp hf 1).const_smul (z 1 : ℝ))
  upper s hs _ _ hy hx := mem_lattice2_of_tendsto (hf.comp hs.tendsto_atTop) hb hy hx

end Layers
