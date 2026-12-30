-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import FourierGaps.Normalization
import all FourierGaps.PeriodicEnergy

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter
open scoped Classical SchwartzMap Topology

variable {X : Config}

/-- Every real Schwartz kernel is absolutely summable on the occurrences
of a periodic configuration about any fixed center. -/
theorem summable_real_schwartz_row (P : Presentation X)
    (f : 𝓢(E4, ℝ)) (y : E4) :
    Summable (fun j : X.Site => f (X.pos j - y)) :=
  summable_row P (SchwartzMap.postcompCLM Complex.ofRealCLM f)
    (g := fun x : E4 => f x) (fun _ => rfl) y

private theorem signed_motif_fraction (P : Presentation X)
    (hd : X.HalfDensity) (i : Fin P.size) :
    Tendsto (fun r : ℝ =>
      ((P.motifWindow i r).card : ℝ) / (X.window r).card)
      atTop (𝓝 ((P.size : ℝ)⁻¹)) := by
  simpa only [sub_zero] using periodic_motif_fraction P hd i 0

/-- Assemble the limits of the contributions of the individual labels. -/
private theorem signed_ball_assemble (P : Presentation X)
    (g : E4 → ℝ) (w : ℝ → X.Site → ℝ)
    (hw : ∀ i : Fin P.size,
      Tendsto (fun r : ℝ =>
        ((X.window r).card : ℝ)⁻¹ *
          ∑ v ∈ P.motifWindow i r, w r v)
        atTop (𝓝 ((P.size : ℝ)⁻¹ *
          ∑' j : X.Site, g (X.pos j - P.motif i)))) :
    Tendsto (fun r : ℝ =>
      ((X.window r).card : ℝ)⁻¹ * ∑ v ∈ X.window r, w r v)
      atTop (𝓝 (P.rows g)) := by
  have ht : Tendsto (fun r : ℝ =>
      ∑ i : Fin P.size, ((X.window r).card : ℝ)⁻¹ *
        ∑ v ∈ P.motifWindow i r, w r v)
      atTop (𝓝 (P.rows g)) := by
    unfold Presentation.rows
    rw [Finset.mul_sum]
    exact tendsto_finsetSum Finset.univ (fun i _ => hw i)
  simpa only [← Finset.mul_sum, P.sum_motifWindow] using ht

/-- Averaging complete rows over the occurrences in a centered ball
recovers the average over one period. The row includes its center. -/
theorem periodic_complete_rows_tendsto (P : Presentation X)
    (hd : X.HalfDensity) (g : E4 → ℝ) :
    Tendsto (fun r : ℝ =>
      ((X.window r).card : ℝ)⁻¹ *
        ∑ v ∈ X.window r, ∑' j : X.Site, g (X.pos j - X.pos v))
      atTop (𝓝 (P.rows g)) := by
  refine signed_ball_assemble P g
    (fun _ v => ∑' j : X.Site, g (X.pos j - X.pos v)) ?_
  intro i
  have ht := (signed_motif_fraction P hd i).mul_const
    (∑' j : X.Site, g (X.pos j - P.motif i))
  refine ht.congr ?_
  intro r
  rw [periodic_normalized_constant]
  refine congrArg (fun t : ℝ => ((X.window r).card : ℝ)⁻¹ * t) ?_
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨e, he⟩ := periodic_row_permutation P i v
    ((P.mem_motifWindow i r v).mp hv).2
  rw [← e.tsum_eq (fun j : X.Site => g (X.pos j - X.pos v))]
  exact tsum_congr fun j => congrArg g (he j).symm

/-- Centers carrying label `i` for which displacement `d` stays in
the same centered ball. -/
private def signedPairCenters (P : Presentation X) (i : Fin P.size)
    (d : E4) (r : ℝ) : Finset X.Site :=
  (P.motifWindow i r).filter fun v => ‖d + X.pos v‖ < r

private theorem signed_pair_fraction_bounds (P : Presentation X)
    (i : Fin P.size) (d : E4) (r : ℝ) :
    0 ≤ ((signedPairCenters P i d r).card : ℝ) / (X.window r).card ∧
    ((signedPairCenters P i d r).card : ℝ) / (X.window r).card ≤ 1 := by
  have hsub : signedPairCenters P i d r ⊆ X.window r := by
    intro v hv
    unfold signedPairCenters Presentation.motifWindow at hv
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (Nat.cast_nonneg _)⟩

/-- For each fixed displacement the fraction of centers lost at the
boundary tends to zero. -/
private theorem signed_pair_fraction_tendsto (P : Presentation X)
    (hd : X.HalfDensity) (i : Fin P.size) (d : E4) :
    Tendsto (fun r : ℝ =>
      ((signedPairCenters P i d r).card : ℝ) / (X.window r).card)
      atTop (𝓝 ((P.size : ℝ)⁻¹)) := by
  have hin (r : ℝ) :
      P.motifWindow i (r - ‖d‖) ⊆ signedPairCenters P i d r := by
    intro v hv
    obtain ⟨hpos, hlabel⟩ := (P.mem_motifWindow i (r - ‖d‖) v).mp hv
    unfold signedPairCenters
    refine Finset.mem_filter.mpr ⟨(P.mem_motifWindow i r v).mpr
      ⟨hpos.trans_le (sub_le_self r (norm_nonneg d)), hlabel⟩, ?_⟩
    rw [add_comm d (X.pos v)]
    exact (norm_add_le (X.pos v) d).trans_lt (lt_sub_iff_add_lt.mp hpos)
  have hout (r : ℝ) :
      signedPairCenters P i d r ⊆ P.motifWindow i r :=
    Finset.filter_subset _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (periodic_motif_fraction P hd i ‖d‖)
    (signed_motif_fraction P hd i) ?_ ?_
  · intro r
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (hin r))) (Nat.cast_nonneg _)
  · intro r
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (hout r))) (Nat.cast_nonneg _)

/-- Reindex the finite pairs of a fixed center label by the occurrences
in its complete motif row. Each displacement is weighted by the number
of centers for which both ends belong to the ball. -/
private theorem signed_pair_sum_eq (P : Presentation X)
    (g : E4 → ℝ) (i : Fin P.size)
    (hs : Summable (fun j : X.Site => g (X.pos j - P.motif i)))
    (r : ℝ) :
    (∑' j : X.Site,
      ((signedPairCenters P i (X.pos j - P.motif i) r).card : ℝ) /
        (X.window r).card * g (X.pos j - P.motif i)) =
      ((X.window r).card : ℝ)⁻¹ *
        ∑ v ∈ P.motifWindow i r,
          ∑ k ∈ X.window r, g (X.pos k - X.pos v) := by
  let d : X.Site → E4 := fun j => X.pos j - P.motif i
  let F : X.Site → X.Site → ℝ := fun v j =>
    if ‖d j + X.pos v‖ < r then g (d j) else 0
  have hF (v : X.Site) : Summable (F v) := by
    refine Summable.of_norm_bounded hs.norm ?_
    intro j
    change ‖(if ‖d j + X.pos v‖ < r then g (d j) else 0)‖ ≤ ‖g (d j)‖
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hcount (j : X.Site) :
      ((signedPairCenters P i (d j) r).card : ℝ) / (X.window r).card *
          g (d j) =
        ((X.window r).card : ℝ)⁻¹ *
          ∑ v ∈ P.motifWindow i r, F v j := by
    simp only [periodic_normalized_constant, signedPairCenters,
      Finset.sum_filter, F]
  have hrow (v : X.Site) (hv : v ∈ P.motifWindow i r) :
      (∑' j : X.Site, F v j) =
        ∑ k ∈ X.window r, g (X.pos k - X.pos v) := by
    obtain ⟨e, he⟩ := periodic_row_permutation P i v
      ((P.mem_motifWindow i r v).mp hv).2
    let G : X.Site → ℝ := fun k =>
      if ‖X.pos k‖ < r then g (X.pos k - X.pos v) else 0
    have hFG (j : X.Site) : F v j = G (e j) := by
      dsimp only [F, G, d]
      simp only [← he j, sub_add_cancel]
    calc
      (∑' j : X.Site, F v j) = ∑' j : X.Site, G (e j) :=
        tsum_congr hFG
      _ = ∑' k : X.Site, G k := e.tsum_eq G
      _ = ∑ k ∈ X.window r, G k := by
        refine tsum_eq_sum (s := X.window r) ?_
        intro k hk
        have hk' : ¬ ‖X.pos k‖ < r :=
          fun h => hk (Config.mem_window.mpr h)
        exact ite_eq_right hk'
      _ = ∑ k ∈ X.window r, g (X.pos k - X.pos v) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        exact ite_eq_left (Config.mem_window.mp hk)
  rw [tsum_congr hcount, tsum_mul_left,
    Summable.tsum_finsetSum (s := P.motifWindow i r) (f := F)
      (fun v _ => hF v)]
  exact congrArg (fun t : ℝ => ((X.window r).card : ℝ)⁻¹ * t)
    (Finset.sum_congr rfl hrow)

/-- Absolute summability of the motif rows suffices for convergence of
the signed interaction in centered balls. Both ends of each ordered
pair lie in the ball, and the diagonal is retained. -/
theorem periodic_signed_balls_of_summable (P : Presentation X)
    (hd : X.HalfDensity) (g : E4 → ℝ)
    (hs : ∀ i : Fin P.size,
      Summable (fun j : X.Site => g (X.pos j - P.motif i))) :
    Tendsto (fun r : ℝ =>
      ((X.window r).card : ℝ)⁻¹ *
        ∑ v ∈ X.window r, ∑ j ∈ X.window r, g (X.pos j - X.pos v))
      atTop (𝓝 (P.rows g)) := by
  refine signed_ball_assemble P g
    (fun r v => ∑ j ∈ X.window r, g (X.pos j - X.pos v)) ?_
  intro i
  let d : X.Site → E4 := fun j => X.pos j - P.motif i
  have ht : Tendsto (fun r : ℝ =>
      ∑' j : X.Site,
        ((signedPairCenters P i (d j) r).card : ℝ) / (X.window r).card *
          g (d j))
      atTop (𝓝 ((P.size : ℝ)⁻¹ * ∑' j : X.Site, g (d j))) := by
    rw [← tsum_mul_left]
    refine tendsto_tsum_of_dominated_convergence (hs i).norm ?_ ?_
    · intro j
      exact (signed_pair_fraction_tendsto P hd i (d j)).mul_const (g (d j))
    · filter_upwards with r j
      obtain ⟨hn, hu⟩ := signed_pair_fraction_bounds P i (d j) r
      rw [norm_mul, Real.norm_of_nonneg hn]
      exact mul_le_of_le_one_left (norm_nonneg _) hu
  exact ht.congr (fun r => signed_pair_sum_eq P g i (hs i) r)

/-- The centered-ball energy per occurrence of an arbitrary real Schwartz
kernel converges to the complete periodic row average, including self.
Coincident occurrences retain their full multiplicities. -/
theorem periodic_signed_balls (P : Presentation X)
    (hd : X.HalfDensity) (f : 𝓢(E4, ℝ)) :
    Tendsto (fun r : ℝ =>
      ((X.window r).card : ℝ)⁻¹ *
        ∑ v ∈ X.window r, ∑ j ∈ X.window r, f (X.pos j - X.pos v))
      atTop (𝓝 (P.rows f)) :=
  periodic_signed_balls_of_summable P hd (fun x : E4 => f x)
    (fun i => summable_real_schwartz_row P f (P.motif i))

/-- The same limit for a real kernel supplied with its complex Schwartz
representative, as in the normalization of the signed interaction. -/
theorem periodic_signed_balls_of_complex (P : Presentation X)
    (hd : X.HalfDensity) (f : 𝓢(E4, ℂ)) (g : E4 → ℝ)
    (hg : ∀ x : E4, f x = (g x : ℂ)) :
    Tendsto (fun r : ℝ =>
      ((X.window r).card : ℝ)⁻¹ *
        ∑ v ∈ X.window r, ∑ j ∈ X.window r, g (X.pos j - X.pos v))
      atTop (𝓝 (P.rows g)) :=
  periodic_signed_balls_of_summable P hd g
    (fun i => summable_row P f hg (P.motif i))

end FourierGaps
