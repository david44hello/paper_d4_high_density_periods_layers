-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PeriodicCounting
public import FourierGaps.LatticePoisson
public import FourierGaps.Density

/-!
# Gaussian energy of periodic configurations

The finite pair sums retain the diagonal until the window average has
been computed. All reindexings act on occurrences, so repeated motif
positions contribute with their full multiplicity.
-/

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter MeasureTheory
open scoped Topology Classical

/-! ## Summability of Gaussian rows -/

private def periodicEntry (X : Config) (a : ℝ) (x : E4) (j : X.Site) : ℝ :=
  Real.exp (-a * ‖X.pos j - x‖ ^ 2)

private theorem periodicEntry_nonneg (X : Config) (a : ℝ) (x : E4)
    (j : X.Site) : 0 ≤ periodicEntry X a x j :=
  Real.exp_nonneg _

/-- A Gaussian row is summable about every center in space. -/
private theorem periodicEntry_summable {X : Config} (P : Presentation X)
    (a : ℝ) (ha : 0 < a) (x : E4) :
    Summable (periodicEntry X a x) := by
  let f : Fin P.size × (Fin 4 → ℤ) → ℝ :=
    fun p => periodicEntry X a x (P.label p)
  have hf (p : Fin P.size × (Fin 4 → ℤ)) : 0 ≤ f p :=
    periodicEntry_nonneg X a x (P.label p)
  rw [← P.label.summable_iff]
  change Summable f
  rw [summable_prod_of_nonneg hf]
  refine ⟨?_, (hasSum_fintype _).summable⟩
  intro i
  have hs := summable_lattice_schwartz P.basis P.independent
    (gaussianSchwartz a ha) (P.motif i - x)
  refine hs.norm.congr ?_
  intro n
  change ‖gaussianSchwartz a ha (P.motif i - x + latticeShift P.basis n)‖ =
    Real.exp (-a * ‖X.pos (P.label (i, n)) - x‖ ^ 2)
  rw [gaussianSchwartz_apply, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), P.sites i n]
  rw [show P.motif i + latticeShift P.basis n - x =
    P.motif i - x + latticeShift P.basis n by abel]

/-! ## Frequencies of motif labels in shifted windows -/

/-- Each motif label in a window with a fixed inward shift accounts
asymptotically for the reciprocal of the motif size. -/
private theorem periodic_motif_fraction {X : Config} (P : Presentation X)
    (hd : X.HalfDensity) (i : Fin P.size) (R : ℝ) :
    Tendsto (fun r : ℝ =>
      ((P.motifWindow i (r - R)).card : ℝ) / (X.window r).card)
      atTop (𝓝 ((P.size : ℝ)⁻¹)) := by
  let D : ℝ := volume.real (latticeFundDomain P.basis)
  let V : ℝ → ℝ := fun r => volume.real (Metric.ball (0 : E4) r)
  have hD : 0 < D := P.volume_real_pos
  have hV (r : ℝ) : 0 ≤ V r :=
    measureReal_nonneg (μ := volume) (s := Metric.ball (0 : E4) r)
  have hm : 0 < (P.size : ℝ) := by
    exact_mod_cast P.size_pos hd
  have hl := (ball_volume_ratio (-R - P.cellRadius)).div_const D
  have hu := (ball_volume_ratio (-R + P.cellRadius)).div_const D
  have hc : Tendsto (fun r : ℝ =>
      ((P.motifWindow i (r - R)).card : ℝ) / V r)
      atTop (𝓝 (1 / D)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
    · intro r
      change V (r + (-R - P.cellRadius)) / V r / D ≤
        ((P.motifWindow i (r - R)).card : ℝ) / V r
      rw [show r + (-R - P.cellRadius) = r - R - P.cellRadius by ring,
        div_le_iff₀ hD, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (P.motif_count_bounds i (r - R)).1 (hV r)
    · intro r
      change ((P.motifWindow i (r - R)).card : ℝ) / V r ≤
        V (r + (-R + P.cellRadius)) / V r / D
      rw [show r + (-R + P.cellRadius) = r - R + P.cellRadius by ring,
        le_div_iff₀ hD, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (P.motif_count_bounds i (r - R)).2 (hV r)
  have hw : Tendsto (fun r : ℝ => ((X.window r).card : ℝ) / V r)
      atTop (𝓝 ((P.size : ℝ) / D)) :=
    P.density_tendsto
  have ht := hc.div hw (div_pos hm hD).ne'
  rw [div_div_div_cancel_right₀ hD.ne', one_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hv : 0 < V r :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
      measure_ball_lt_top.ne
  change ((P.motifWindow i (r - R)).card : ℝ) / V r /
      (((X.window r).card : ℝ) / V r) =
    ((P.motifWindow i (r - R)).card : ℝ) / (X.window r).card
  rw [div_div_div_cancel_right₀ hv.ne']

/-! ## Translation of labelled rows -/

/-- Translation by the period coordinate of an occurrence permutes all
occurrences and identifies its displacements with the corresponding
motif row. -/
private theorem periodic_row_permutation {X : Config} (P : Presentation X)
    (i : Fin P.size) (v : X.Site) (hv : (P.label.symm v).1 = i) :
    ∃ e : X.Site ≃ X.Site, ∀ j : X.Site,
      X.pos (e j) - X.pos v = X.pos j - P.motif i := by
  obtain ⟨n, rfl⟩ : ∃ n : Fin 4 → ℤ, P.label (i, n) = v := by
    refine ⟨(P.label.symm v).2, ?_⟩
    rw [← hv]
    exact P.label.apply_symm_apply v
  let τ : Equiv.Perm (Fin P.size × (Fin 4 → ℤ)) :=
    { toFun := fun p => (p.1, p.2 + n)
      invFun := fun p => (p.1, p.2 - n)
      left_inv := by
        rintro ⟨k, m⟩
        change (k, m + n - n) = (k, m)
        rw [add_sub_cancel_right]
      right_inv := by
        rintro ⟨k, m⟩
        change (k, m - n + n) = (k, m)
        rw [sub_add_cancel] }
  refine ⟨P.label.symm.trans (τ.trans P.label), ?_⟩
  intro j
  obtain ⟨⟨k, m⟩, rfl⟩ := P.label.surjective j
  change X.pos (P.label (τ (P.label.symm (P.label (k, m))))) -
      X.pos (P.label (i, n)) =
    X.pos (P.label (k, m)) - P.motif i
  rw [P.label.symm_apply_apply]
  have hτ : τ (k, m) = (k, m + n) := rfl
  have hadd : latticeShift P.basis (m + n) =
      latticeShift P.basis m + latticeShift P.basis n := by
    simp only [latticeShift, Pi.add_apply, Int.cast_add, add_smul,
      Finset.sum_add_distrib]
  rw [hτ, P.sites k (m + n), P.sites i n, P.sites k m, hadd]
  abel

/-- The finite Gaussian row, including the diagonal whenever its center
belongs to the window. -/
private def periodicWindowRow (X : Config) (a r : ℝ) (v : X.Site) : ℝ :=
  ∑ j ∈ X.window r, periodicEntry X a (X.pos v) j

private theorem periodicWindowRow_nonneg (X : Config) (a r : ℝ)
    (v : X.Site) : 0 ≤ periodicWindowRow X a r v :=
  Finset.sum_nonneg fun j _ => periodicEntry_nonneg X a (X.pos v) j

/-- The complete motif row bounds every finite row with the same label. -/
private theorem periodicWindowRow_upper {X : Config} (P : Presentation X)
    (a : ℝ) (ha : 0 < a) (r : ℝ) (i : Fin P.size)
    (v : X.Site) (hv : v ∈ P.motifWindow i r) :
    periodicWindowRow X a r v ≤
      ∑' j : X.Site, periodicEntry X a (P.motif i) j := by
  obtain ⟨e, he⟩ := periodic_row_permutation P i v
    ((P.mem_motifWindow i r v).mp hv).2
  calc
    periodicWindowRow X a r v ≤
        ∑' j : X.Site, periodicEntry X a (X.pos v) j :=
      (periodicEntry_summable P a ha (X.pos v)).sum_le_tsum
        (X.window r) (fun j _ => periodicEntry_nonneg X a (X.pos v) j)
    _ = ∑' j : X.Site, periodicEntry X a (P.motif i) j := by
      rw [← e.tsum_eq (periodicEntry X a (X.pos v))]
      refine tsum_congr fun j => ?_
      exact congrArg (fun w : E4 => Real.exp (-a * ‖w‖ ^ 2)) (he j)

/-- All displacements in a prescribed finite part of a motif row occur
in every corresponding row whose center is sufficiently far inside the
window. -/
private theorem periodicWindowRow_lower {X : Config} (P : Presentation X)
    (a r : ℝ) (i : Fin P.size) (t : Finset X.Site) (R : ℝ)
    (ht : ∀ j ∈ t, ‖X.pos j - P.motif i‖ ≤ R)
    (v : X.Site) (hv : v ∈ P.motifWindow i (r - R)) :
    (∑ j ∈ t, periodicEntry X a (P.motif i) j) ≤
      periodicWindowRow X a r v := by
  obtain ⟨hpos, hlabel⟩ := (P.mem_motifWindow i (r - R) v).mp hv
  obtain ⟨e, he⟩ := periodic_row_permutation P i v hlabel
  have hsub : t.map e.toEmbedding ⊆ X.window r := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    apply Config.mem_window.mpr
    change ‖X.pos (e j)‖ < r
    have hnorm : ‖X.pos (e j)‖ - ‖X.pos v‖ ≤
        ‖X.pos (e j) - X.pos v‖ :=
      norm_sub_norm_le (X.pos (e j)) (X.pos v)
    rw [he j] at hnorm
    linarith only [hnorm, hpos, ht j hj]
  unfold periodicWindowRow
  calc
    (∑ j ∈ t, periodicEntry X a (P.motif i) j) =
        ∑ j ∈ t.map e.toEmbedding, periodicEntry X a (X.pos v) j := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun w : E4 => Real.exp (-a * ‖w‖ ^ 2)) (he j).symm
    _ ≤ ∑ j ∈ X.window r, periodicEntry X a (X.pos v) j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j _ _ => periodicEntry_nonneg X a (X.pos v) j)

/-! ## Contributions of individual motif labels -/

/-- The contribution of one label to the normalized window sum. -/
private def periodicPart {X : Config} (P : Presentation X)
    (a : ℝ) (i : Fin P.size) (r : ℝ) : ℝ :=
  ((X.window r).card : ℝ)⁻¹ *
    ∑ v ∈ P.motifWindow i r, periodicWindowRow X a r v

private theorem periodic_normalized_constant {ι : Type}
    (s : Finset ι) (d c : ℝ) :
    (s.card : ℝ) / d * c = d⁻¹ * (∑ _v ∈ s, c) := by
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    mul_comm (s.card : ℝ) (d⁻¹), mul_assoc]

private theorem periodicPart_upper {X : Config} (P : Presentation X)
    (a : ℝ) (ha : 0 < a) (r : ℝ) (i : Fin P.size) :
    periodicPart P a i r ≤
      ((P.motifWindow i r).card : ℝ) / (X.window r).card *
        (∑' j : X.Site, periodicEntry X a (P.motif i) j) := by
  unfold periodicPart
  rw [periodic_normalized_constant]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun v hv =>
    periodicWindowRow_upper P a ha r i v hv

private theorem periodicPart_lower {X : Config} (P : Presentation X)
    (a r : ℝ) (i : Fin P.size) (t : Finset X.Site) (R : ℝ)
    (hR : 0 ≤ R) (ht : ∀ j ∈ t, ‖X.pos j - P.motif i‖ ≤ R) :
    ((P.motifWindow i (r - R)).card : ℝ) / (X.window r).card *
        (∑ j ∈ t, periodicEntry X a (P.motif i) j) ≤
      periodicPart P a i r := by
  have hsub : P.motifWindow i (r - R) ⊆ P.motifWindow i r := by
    intro v hv
    obtain ⟨hpos, hlabel⟩ := (P.mem_motifWindow i (r - R) v).mp hv
    exact (P.mem_motifWindow i r v).mpr
      ⟨lt_of_lt_of_le hpos (sub_le_self r hR), hlabel⟩
  unfold periodicPart
  rw [periodic_normalized_constant]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  calc
    (∑ _v ∈ P.motifWindow i (r - R),
        ∑ j ∈ t, periodicEntry X a (P.motif i) j) ≤
        ∑ v ∈ P.motifWindow i (r - R), periodicWindowRow X a r v := by
      refine Finset.sum_le_sum fun v hv => ?_
      exact periodicWindowRow_lower P a r i t R ht v hv
    _ ≤ ∑ v ∈ P.motifWindow i r, periodicWindowRow X a r v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun v _ _ => periodicWindowRow_nonneg X a r v)

/-- The contribution of a label converges to its complete row weighted
by the reciprocal of the motif size. -/
private theorem periodicPart_tendsto {X : Config} (P : Presentation X)
    (hd : X.HalfDensity) (a : ℝ) (ha : 0 < a) (i : Fin P.size) :
    Tendsto (periodicPart P a i) atTop
      (𝓝 ((P.size : ℝ)⁻¹ *
        (∑' j : X.Site, periodicEntry X a (P.motif i) j))) := by
  let f : X.Site → ℝ := periodicEntry X a (P.motif i)
  have hs : Tendsto (fun t : Finset X.Site => ∑ j ∈ t, f j)
      atTop (𝓝 (∑' j : X.Site, f j)) :=
    (periodicEntry_summable P a ha (P.motif i)).hasSum
  have hpartial := hs.const_mul ((P.size : ℝ)⁻¹)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨t, ht⟩ := ((tendsto_order.mp hpartial).1 b hb).exists
    have hbt : b < (P.size : ℝ)⁻¹ * (∑ j ∈ t, f j) := ht
    let R : ℝ := ∑ j ∈ t, ‖X.pos j - P.motif i‖
    have hR : 0 ≤ R := by
      unfold R
      exact Finset.sum_nonneg fun j _ => norm_nonneg (X.pos j - P.motif i)
    have htR (j : X.Site) (hj : j ∈ t) :
        ‖X.pos j - P.motif i‖ ≤ R := by
      unfold R
      exact Finset.single_le_sum
        (f := fun k : X.Site => ‖X.pos k - P.motif i‖)
        (fun k _ => norm_nonneg (X.pos k - P.motif i)) hj
    have hl : Tendsto (fun r : ℝ =>
        ((P.motifWindow i (r - R)).card : ℝ) / (X.window r).card *
          (∑ j ∈ t, f j))
        atTop (𝓝 ((P.size : ℝ)⁻¹ * (∑ j ∈ t, f j))) :=
      (periodic_motif_fraction P hd i R).mul tendsto_const_nhds
    filter_upwards [(tendsto_order.mp hl).1 b hbt] with r hr
    exact lt_of_lt_of_le hr (periodicPart_lower P a r i t R hR htR)
  · intro b hb
    have hfrac : Tendsto (fun r : ℝ =>
        ((P.motifWindow i r).card : ℝ) / (X.window r).card)
        atTop (𝓝 ((P.size : ℝ)⁻¹)) := by
      simpa only [sub_zero] using periodic_motif_fraction P hd i 0
    have hu : Tendsto (fun r : ℝ =>
        ((P.motifWindow i r).card : ℝ) / (X.window r).card *
          (∑' j : X.Site, f j))
        atTop (𝓝 ((P.size : ℝ)⁻¹ * (∑' j : X.Site, f j))) :=
      hfrac.mul tendsto_const_nhds
    filter_upwards [(tendsto_order.mp hu).2 b hb] with r hr
    exact lt_of_le_of_lt (periodicPart_upper P a ha r i) hr

/-! ## The diagonal and the limiting energy -/

/-- In a nonempty window the normalized diagonal contributes exactly one.
Only equality of occurrence indices is used to remove it. -/
private theorem periodic_diagonal (X : Config) (a r : ℝ)
    (hn : 0 < (X.window r).card) :
    ((X.window r).card : ℝ)⁻¹ *
        (∑ v ∈ X.window r, periodicWindowRow X a r v) =
      X.finiteEnergy a r + 1 := by
  let s : Finset X.Site := X.window r
  have hc : 0 < (s.card : ℝ) := by
    exact_mod_cast hn
  have heq : (∑ v ∈ s, periodicWindowRow X a r v) =
      ∑ v ∈ s, ((∑ j ∈ s.erase v, periodicEntry X a (X.pos v) j) + 1) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hone : periodicEntry X a (X.pos v) v = 1 := by
      simp [periodicEntry]
    change (∑ j ∈ s, periodicEntry X a (X.pos v) j) =
      (∑ j ∈ s.erase v, periodicEntry X a (X.pos v) j) + 1
    rw [← Finset.add_sum_erase s (periodicEntry X a (X.pos v)) hv,
      hone, add_comm]
  change (s.card : ℝ)⁻¹ * (∑ v ∈ s, periodicWindowRow X a r v) =
    (s.card : ℝ)⁻¹ *
      (∑ v ∈ s, ∑ j ∈ s.erase v, periodicEntry X a (X.pos v) j) + 1
  rw [heq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_add, inv_mul_cancel₀ hc.ne']

/-- The finite energies converge in the reals. -/
private theorem periodic_finiteEnergy_tendsto {X : Config}
    (P : Presentation X) (hd : X.HalfDensity) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun r : ℝ => X.finiteEnergy a r) atTop
      (𝓝 (P.rows (fun v => Real.exp (-a * ‖v‖ ^ 2)) - 1)) := by
  have hfull : Tendsto
      (fun r : ℝ => ∑ i : Fin P.size, periodicPart P a i r)
      atTop (𝓝 (P.rows (fun v => Real.exp (-a * ‖v‖ ^ 2)))) := by
    unfold Presentation.rows
    rw [Finset.mul_sum]
    exact tendsto_finsetSum Finset.univ
      (fun i _ => periodicPart_tendsto P hd a ha i)
  have hsub := hfull.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine hsub.congr' ?_
  let i₀ : Fin P.size := ⟨0, P.size_pos hd⟩
  let v₀ : X.Site := P.label (i₀, 0)
  filter_upwards [eventually_gt_atTop ‖X.pos v₀‖] with r hr
  have hn : 0 < (X.window r).card :=
    Finset.card_pos.mpr ⟨v₀, Config.mem_window.mpr hr⟩
  change (∑ i : Fin P.size, periodicPart P a i r) - 1 =
    X.finiteEnergy a r
  unfold periodicPart
  rw [← Finset.mul_sum, P.sum_motifWindow r (periodicWindowRow X a r),
    periodic_diagonal X a r hn, add_sub_cancel_right]

/-- The Gaussian row average includes at least the unit diagonal. -/
theorem periodic_row_ge_one {X : Config} (P : Presentation X)
    (hd : X.HalfDensity) (a : ℝ) (ha : 0 < a) :
    1 ≤ P.rows (fun v => Real.exp (-a * ‖v‖ ^ 2)) := by
  apply sub_nonneg.mp
  refine ge_of_tendsto (periodic_finiteEnergy_tendsto P hd a ha) ?_
  filter_upwards with r
  unfold Config.finiteEnergy
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Real.exp_nonneg _)

/-- The energy of a periodic configuration is its complete Gaussian
row average with the unit diagonal removed. -/
theorem periodic_energy {X : Config} (P : Presentation X)
    (hd : X.HalfDensity) (a : ℝ) (ha : 0 < a) :
    X.energy a =
      ENNReal.ofReal (P.rows (fun v => Real.exp (-a * ‖v‖ ^ 2)) - 1) := by
  have hreal := periodic_finiteEnergy_tendsto P hd a ha
  have hlim : Tendsto
      (fun r : ℝ => ENNReal.ofReal (X.finiteEnergy a r))
      atTop
      (𝓝 (ENNReal.ofReal (P.rows (fun v => Real.exp (-a * ‖v‖ ^ 2)) - 1))) :=
    (ENNReal.continuous_ofReal.tendsto
      (P.rows (fun v => Real.exp (-a * ‖v‖ ^ 2)) - 1)).comp hreal
  unfold Config.energy
  exact hlim.liminf_eq

end FourierGaps
