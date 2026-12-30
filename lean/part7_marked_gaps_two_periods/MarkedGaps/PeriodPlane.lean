-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic
public import MarkedGaps.Transfer
public import MarkedGaps.Foundation
public import MarkedGaps.Determinant

/-!
# Two periods and their reciprocal plane
Version 1.00. Reduce the direct lattice, invert its Gram matrix and split the ambient
space into orthogonal horizontal and transverse planes.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.PeriodPlane

open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

section Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Direct basis `p,q` of area `A` and reduced reciprocal basis `v,w` in the same plane.
The pairings use cycle frequencies. -/
structure ReducedPair (A : ℝ) (p q v w : E) : Prop where
  area_pos : 0 < A
  vp : ⟪v, p⟫_ℝ = 1
  vq : ⟪v, q⟫_ℝ = 0
  wp : ⟪w, p⟫_ℝ = 0
  wq : ⟪w, q⟫_ℝ = 1
  span_eq : Submodule.span ℝ ({v, w} : Set E) = Submodule.span ℝ ({p, q} : Set E)
  direct_gram : ‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 = A ^ 2
  reciprocal_gram : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2 = 1 / A ^ 2
  norm_le : ‖v‖ ≤ ‖w‖
  inner_nonneg : 0 ≤ ⟪v, w⟫_ℝ
  inner_le : ⟪v, w⟫_ℝ ≤ ‖v‖ ^ 2 / 2

private theorem finrank_pair {p q : E} (h : LinearIndependent ℝ ![p, q]) :
    Module.finrank ℝ (Submodule.span ℝ ({p, q} : Set E)) = 2 := by
  rw [← Matrix.range_cons_cons_empty p q ![], finrank_span_eq_card h, Fintype.card_fin]

namespace ReducedPair

variable {A : ℝ} {p q v w : E} (h : ReducedPair A p q v w)

include h

theorem direct_independent : LinearIndependent ℝ ![p, q] := by
  rw [linearIndependent_fin2]
  change q ≠ 0 ∧ ∀ c : ℝ, c • q ≠ p
  constructor
  · intro hq
    simpa [hq] using h.wq
  · intro c hc
    simpa [← hc, inner_smul_right, h.vq] using h.vp

theorem reciprocal_independent : LinearIndependent ℝ ![v, w] := by
  rw [linearIndependent_fin2]
  change w ≠ 0 ∧ ∀ c : ℝ, c • w ≠ v
  constructor
  · intro hw
    simpa [hw] using h.wq
  · intro c hc
    simpa [← hc, real_inner_smul_left, h.wp] using h.vp

theorem norm_pos : 0 < ‖v‖ := by
  apply norm_pos_iff.mpr
  intro hv
  simpa [hv] using h.vp

theorem ordered :
    ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ ‖v - w‖ ^ 2 ∧ ‖v - w‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_sub_sq_real]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) h.norm_le 2, by linarith only [h.inner_le],
    by linarith only [h.inner_nonneg]⟩

/-- The determinant in Part IV, with area measured in the direct plane. -/
theorem determinant :
    4 * ‖v‖ ^ 2 * ‖w‖ ^ 2 - (‖v‖ ^ 2 + ‖w‖ ^ 2 - ‖v - w‖ ^ 2) ^ 2 = 4 / A ^ 2 := by
  rw [norm_sub_sq_real]
  linear_combination 4 * h.reciprocal_gram

/-- The same determinant with the nonnegative part and density normalization. -/
theorem det :
    Determinant.det (‖v‖ ^ 2) (‖w‖ ^ 2) (‖v - w‖ ^ 2) = 1 / (A / 2) ^ 2 := by
  refine Determinant.det_eq_inv_sq ?_ ?_ ⟨h.inner_nonneg, h.inner_le⟩
  · rw [h.reciprocal_gram]
    ring
  · rw [norm_sub_sq_real]
    ring

/-- The reciprocal pair reads off the coefficients of a horizontal displacement. -/
theorem direct_expansion {t : E} (ht : t ∈ Submodule.span ℝ ({p, q} : Set E)) :
    ⟪v, t⟫_ℝ • p + ⟪w, t⟫_ℝ • q = t := by
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp ht
  simp [inner_add_right, inner_smul_right, h.vp, h.vq, h.wp, h.wq]

/-- The two periods read off the coefficients of a horizontal frequency. -/
theorem reciprocal_expansion {t : E} (ht : t ∈ Submodule.span ℝ ({p, q} : Set E)) :
    ⟪t, p⟫_ℝ • v + ⟪t, q⟫_ℝ • w = t := by
  rw [← h.span_eq] at ht
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp ht
  simp [inner_add_left, real_inner_smul_left, h.vp, h.vq, h.wp, h.wq]

/-- The integer span of the reciprocal basis consists of exactly the horizontal
frequencies integral on the two direct periods. -/
theorem mem_reciprocal_iff {t : E} :
    t ∈ Submodule.span ℤ ({v, w} : Set E) ↔
      t ∈ Submodule.span ℝ ({p, q} : Set E) ∧
        (∃ m : ℤ, ⟪t, p⟫_ℝ = m) ∧ (∃ n : ℤ, ⟪t, q⟫_ℝ = n) := by
  constructor
  · intro ht
    refine ⟨h.span_eq ▸ Submodule.span_subset_span ℤ ℝ _ ht, ?_⟩
    obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp ht
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩ <;>
      simp [← Int.cast_smul_eq_zsmul ℝ, inner_add_left, real_inner_smul_left, h.vp, h.vq, h.wp, h.wq]
  · rintro ⟨ht, ⟨m, hm⟩, ⟨n, hn⟩⟩
    refine Submodule.mem_span_pair.mpr ⟨m, n, ?_⟩
    simpa only [hm, hn, Int.cast_smul_eq_zsmul] using h.reciprocal_expansion ht

end ReducedPair

private theorem integral_span_iff {p q t : E} :
    (∀ z ∈ Submodule.span ℤ ({p, q} : Set E), ∃ m : ℤ, ⟪t, z⟫_ℝ = m) ↔
      (∃ m : ℤ, ⟪t, p⟫_ℝ = m) ∧ (∃ n : ℤ, ⟪t, q⟫_ℝ = n) := by
  constructor
  · intro h
    exact ⟨h p (Submodule.subset_span (by simp)), h q (Submodule.subset_span (by simp))⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ z hz
    obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp hz
    exact ⟨m * i + n * j, by
      simp [← Int.cast_smul_eq_zsmul ℝ, inner_add_right, inner_smul_right, hi, hj]⟩

end Pair

/-- A horizontal isometry reflects the reduced-pair identities. -/
theorem ReducedPair.of_isometry {A : ℝ} {p q v w : Plane} {ih : Plane →ₗᵢ[ℝ] E4}
    (h : ReducedPair A (ih p) (ih q) (ih v) (ih w)) : ReducedPair A p q v w := by
  obtain ⟨hA, hvp, hvq, hwp, hwq, hs, hg, hg', hle, hnonneg, hdot⟩ := h
  simp only [ih.inner_map_map, ih.norm_map] at hvp hvq hwp hwq hg hg' hle hnonneg hdot
  refine ⟨hA, hvp, hvq, hwp, hwq, ?_, hg, hg', hle, hnonneg, hdot⟩
  apply Submodule.map_injective_of_injective (f := ih.toLinearMap) ih.injective
  simp only [Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
  exact hs

theorem ReducedPair.direct_span_top {A : ℝ} {p q v w : Plane} (h : ReducedPair A p q v w) :
    Submodule.span ℝ ({p, q} : Set Plane) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_pair h.direct_independent, finrank_euclideanSpace_fin]

theorem ReducedPair.reciprocal_span_top {A : ℝ} {p q v w : Plane} (h : ReducedPair A p q v w) :
    Submodule.span ℝ ({v, w} : Set Plane) = ⊤ :=
  h.span_eq.trans h.direct_span_top

/-- The direct pair generates precisely the originally specified period lattice. -/
structure ReducedPeriods (X : Config) (a b p q v w : E4) : Prop
    extends ReducedPair (area a b) p q v w where
  period_p : IsPeriod X p
  period_q : IsPeriod X q
  lattice : Submodule.span ℤ ({p, q} : Set E4) = Submodule.span ℤ ({a, b} : Set E4)

namespace ReducedPeriods

variable {X : Config} {a b p q v w : E4} (h : ReducedPeriods X a b p q v w)

include h

theorem direct_area : area p q = area a b := by
  exact (congrArg Real.sqrt h.direct_gram).trans (Real.sqrt_sq h.area_pos.le)

theorem reciprocal_area : area v w = 1 / area a b := by
  change Real.sqrt _ = _
  rw [h.reciprocal_gram, show 1 / area a b ^ 2 = (1 / area a b) ^ 2 by rw [div_pow, one_pow],
    Real.sqrt_sq (div_nonneg zero_le_one h.area_pos.le)]

theorem horizontal :
    Submodule.span ℝ ({p, q} : Set E4) = Submodule.span ℝ ({a, b} : Set E4) := by
  rw [← Submodule.span_span_of_tower ℤ ℝ, h.lattice, Submodule.span_span_of_tower]

theorem reciprocal_span :
    Submodule.span ℝ ({v, w} : Set E4) = Submodule.span ℝ ({a, b} : Set E4) :=
  h.span_eq.trans h.horizontal

/-- Intrinsic description of the reciprocal lattice of the original two periods. -/
theorem reciprocal_iff {t : E4} :
    t ∈ Submodule.span ℤ ({v, w} : Set E4) ↔
      t ∈ Submodule.span ℝ ({a, b} : Set E4) ∧
        ∀ z ∈ Submodule.span ℤ ({a, b} : Set E4), ∃ m : ℤ, ⟪t, z⟫_ℝ = m := by
  rw [h.toReducedPair.mem_reciprocal_iff, h.horizontal, ← h.lattice, integral_span_iff]

theorem shortest {t : E4} (ht : t ∈ Submodule.span ℤ ({v, w} : Set E4)) (hne : t ≠ 0) :
    ‖v‖ ≤ ‖t‖ :=
  Compact.reduced_first_shortest h.norm_le (by rw [abs_of_nonneg h.inner_nonneg]; exact h.inner_le)
    ht hne

end ReducedPeriods

private theorem span_neg_left (p q : E4) :
    Submodule.span ℤ ({-p, q} : Set E4) = Submodule.span ℤ ({p, q} : Set E4) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> apply Set.pair_subset
  · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)
  · have hp : -p ∈ Submodule.span ℤ ({-p, q} : Set E4) := Submodule.subset_span (by simp)
    exact (Submodule.neg_mem_iff _).mp hp
  · exact Submodule.subset_span (by simp)

/-- Put the shorter direct vector second. Choose the sign of the other so that
the off-diagonal entry of the inverse Gram matrix is nonnegative. -/
private theorem exists_direct {X : Config} {a b : E4}
    (ha : IsPeriod X a) (hb : IsPeriod X b) (hA : 0 < area a b) :
    ∃ p q : E4, IsPeriod X p ∧ IsPeriod X q ∧
      Submodule.span ℤ ({p, q} : Set E4) = Submodule.span ℤ ({a, b} : Set E4) ∧
      area p q = area a b ∧ ‖q‖ ≤ ‖p‖ ∧ 0 ≤ -⟪p, q⟫_ℝ ∧ -⟪p, q⟫_ℝ ≤ ‖q‖ ^ 2 / 2 := by
  obtain ⟨x, y, hx, hy, _, hs, harea, hle, hd⟩ :=
    Compact.exists_reduced_basis (P := periodGroup X) ha hb (Compact.area_pos_iff.mp hA)
  have hs' : Submodule.span ℤ ({y, x} : Set E4) = Submodule.span ℤ ({a, b} : Set E4) := by
    rwa [Set.pair_comm]
  have harea' : area y x = area a b := (Compact.area_comm y x).trans harea
  rw [real_inner_comm y x] at hd
  rcases le_total ⟪y, x⟫_ℝ 0 with h | h
  · exact ⟨y, x, hy, hx, hs', harea', hle, neg_nonneg.mpr h, (neg_le_abs _).trans hd⟩
  · refine ⟨-y, x, (periodGroup X).neg_mem hy, hx, (span_neg_left y x).trans hs', ?_,
      by rwa [norm_neg], ?_⟩
    · simpa only [area, norm_neg, inner_neg_left, neg_sq] using harea'
    · rw [inner_neg_left, neg_neg]
      exact ⟨h, (le_abs_self _).trans hd⟩

/-- First row of the inverse Gram matrix, applied to the direct basis. -/
private def dual (A : ℝ) (p q : E4) : E4 :=
  (A ^ 2)⁻¹ • (‖q‖ ^ 2 • p - ⟪p, q⟫_ℝ • q)

private theorem dual_mem (A : ℝ) (p q : E4) :
    dual A p q ∈ Submodule.span ℝ ({p, q} : Set E4) :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

private theorem dual_inner (A : ℝ) (p q t : E4) :
    ⟪dual A p q, t⟫_ℝ = (‖q‖ ^ 2 * ⟪t, p⟫_ℝ - ⟪p, q⟫_ℝ * ⟪t, q⟫_ℝ) / A ^ 2 := by
  rw [real_inner_comm, dual, inner_smul_right, inner_sub_right, inner_smul_right,
    inner_smul_right, div_eq_inv_mul]

private theorem dual_pairings {A : ℝ} {p q : E4} (hA : 0 < A) (hpq : area p q = A) :
    ⟪dual A p q, p⟫_ℝ = 1 ∧ ⟪dual A p q, q⟫_ℝ = 0 := by
  have hg : ‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 = A ^ 2 :=
    (Compact.area_sq p q).symm.trans (congrArg (· ^ 2) hpq)
  constructor
  · rw [dual_inner, real_inner_self_eq_norm_sq, mul_comm, ← sq, hg, div_self (by positivity)]
  · rw [dual_inner, real_inner_self_eq_norm_sq, real_inner_comm q p, mul_comm, sub_self, zero_div]

private theorem dual_norm_sq {A : ℝ} {p q : E4} (hA : 0 < A) (hpq : area p q = A) :
    ‖dual A p q‖ ^ 2 = ‖q‖ ^ 2 / A ^ 2 := by
  obtain ⟨hv, hv'⟩ := dual_pairings hA hpq
  rw [← real_inner_self_eq_norm_sq, dual_inner, hv, hv', mul_one, mul_zero, sub_zero]

private theorem reduce_dual {A : ℝ} {p q : E4} (hA : 0 < A) (hpq : area p q = A)
    (hlen : ‖q‖ ≤ ‖p‖) (hsign : 0 ≤ -⟪p, q⟫_ℝ) (hdot : -⟪p, q⟫_ℝ ≤ ‖q‖ ^ 2 / 2) :
    ReducedPair A p q (dual A p q) (dual A q p) := by
  have hqp : area q p = A := (Compact.area_comm q p).trans hpq
  obtain ⟨hvp, hvq⟩ := dual_pairings hA hpq
  obtain ⟨hwq, hwp⟩ := dual_pairings hA hqp
  have hv := dual_norm_sq hA hpq
  have hw := dual_norm_sq hA hqp
  have hvw : ⟪dual A p q, dual A q p⟫_ℝ = -⟪p, q⟫_ℝ / A ^ 2 := by
    rw [dual_inner, hwp, hwq, mul_zero, mul_one, zero_sub]
  have hg : ‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2 = A ^ 2 :=
    (Compact.area_sq p q).symm.trans (congrArg (· ^ 2) hpq)
  have hg' : ‖dual A p q‖ ^ 2 * ‖dual A q p‖ ^ 2 -
      ⟪dual A p q, dual A q p⟫_ℝ ^ 2 = 1 / A ^ 2 := by
    rw [hv, hw, hvw, div_pow, neg_sq, div_mul_div_comm, mul_comm (‖q‖ ^ 2),
      ← sq (A ^ 2), ← sub_div, hg]
    field_simp
  refine ⟨hA, hvp, hvq, hwp, hwq, ?_, hg, hg', ?_, ?_, ?_⟩
  · have hi : LinearIndependent ℝ ![dual A p q, dual A q p] := by
      apply Compact.area_pos_iff.mp
      rw [Compact.area, hg']
      positivity
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      exact Set.pair_subset (dual_mem A p q) (by rw [Set.pair_comm]; exact dual_mem A q p)
    · rw [finrank_pair hi, finrank_pair (Compact.area_pos_iff.mp (hA.trans_eq hpq.symm))]
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hv, hw]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlen 2) (sq_nonneg _)
  · rw [hvw]
    exact div_nonneg hsign (sq_nonneg _)
  · rw [hvw, hv, div_right_comm]
    exact div_le_div_of_nonneg_right hdot (sq_nonneg _)

/-- Reduced reciprocal vectors and their dual direct periods in the original space. -/
theorem exists_reduced_periods {X : Config} {a b : E4}
    (ha : IsPeriod X a) (hb : IsPeriod X b) (hA : 0 < area a b) :
    ∃ p q v w : E4, ReducedPeriods X a b p q v w := by
  obtain ⟨p, q, hp, hq, hs, hpq, hlen, hsign, hdot⟩ := exists_direct ha hb hA
  exact ⟨p, q, _, _, reduce_dual hA hpq hlen hsign hdot, hp, hq, hs⟩

/-- Isometric copies of the coordinate planes with prescribed horizontal range. -/
structure OrthogonalPlanes (a b : E4) (ih iv : Plane →ₗᵢ[ℝ] E4) : Prop where
  horizontal : Set.range ih = (Submodule.span ℝ ({a, b} : Set E4) : Set E4)
  transverse : Set.range iv = ((Submodule.span ℝ ({a, b} : Set E4))ᗮ : Set E4)

namespace OrthogonalPlanes

variable {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4} (h : OrthogonalPlanes a b ih iv)

include h

theorem orthogonal (x y : Plane) : ⟪ih x, iv y⟫_ℝ = 0 := by
  have hx := Set.mem_range_self (f := ih) x
  have hy := Set.mem_range_self (f := iv) y
  rw [h.horizontal] at hx
  rw [h.transverse] at hy
  exact (Submodule.mem_orthogonal _ _).mp hy _ hx

theorem jointly_onto (t : E4) : ∃ x y : Plane, ih x + iv y = t := by
  obtain ⟨u, hu, z, hz, rfl⟩ :=
    (Submodule.span ℝ ({a, b} : Set E4)).exists_add_mem_mem_orthogonal t
  obtain ⟨x, rfl⟩ : u ∈ Set.range ih := h.horizontal.symm ▸ hu
  obtain ⟨y, rfl⟩ : z ∈ Set.range iv := h.transverse.symm ▸ hz
  exact ⟨x, y, rfl⟩

theorem inner_add (x y x' y' : Plane) :
    ⟪ih x + iv y, ih x' + iv y'⟫_ℝ = ⟪x, x'⟫_ℝ + ⟪y, y'⟫_ℝ := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (ih x') (iv y),
    h.orthogonal, h.orthogonal, ih.inner_map_map, iv.inner_map_map, add_zero, zero_add]

theorem norm_sq_add (x y : Plane) : ‖ih x + iv y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using h.inner_add x y x y

theorem add_eq_add_iff (x y x' y' : Plane) :
    ih x + iv y = ih x' + iv y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro he
    have hzero : ih (x - x') + iv (y - y') = 0 := by
      rw [map_sub, map_sub, sub_add_sub_comm, he, sub_self]
    have hn := h.norm_sq_add (x - x') (y - y')
    rw [hzero, norm_zero, zero_pow (by decide)] at hn
    simpa [sub_eq_zero] using
      (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hn.symm
  · rintro ⟨rfl, rfl⟩
    rfl

end OrthogonalPlanes

private theorem exists_plane_isometry (S : Submodule ℝ E4) (hS : Module.finrank ℝ S = 2) :
    ∃ i : Plane →ₗᵢ[ℝ] E4, Set.range i = (S : Set E4) := by
  let e : Plane ≃ₗᵢ[ℝ] S :=
    ((stdOrthonormalBasis ℝ S).reindex (finCongr hS)).repr.symm
  refine ⟨S.subtypeₗᵢ.comp e.toLinearIsometry, ?_⟩
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact (e x).property
  · intro ht
    exact ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩

theorem exists_orthogonal_planes {a b : E4} (hA : 0 < area a b) :
    ∃ ih iv : Plane →ₗᵢ[ℝ] E4, OrthogonalPlanes a b ih iv := by
  let S := Submodule.span ℝ ({a, b} : Set E4)
  have hs : Module.finrank ℝ S = 2 := finrank_pair (Compact.area_pos_iff.mp hA)
  have ht : Module.finrank ℝ Sᗮ = 2 := by
    have hdim := S.finrank_add_finrank_orthogonal
    rw [hs, finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨ih, hh⟩ := exists_plane_isometry S hs
  obtain ⟨iv, hv⟩ := exists_plane_isometry Sᗮ ht
  exact ⟨ih, iv, hh, hv⟩

/-- Product coordinates for the two periods. All four basis vectors are given in
horizontal coordinates, with their images certified in the original configuration. -/
structure Coordinates (X : Config) (a b : E4) (ih iv : Plane →ₗᵢ[ℝ] E4)
    (p q v w : Plane) : Prop extends OrthogonalPlanes a b ih iv, ReducedPair (area a b) p q v w where
  ambient : ReducedPeriods X a b (ih p) (ih q) (ih v) (ih w)

namespace Coordinates

variable {X : Config} {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4} {p q v w : Plane}
  (h : Coordinates X a b ih iv p q v w)

include h

theorem reciprocal_iff {t : Plane} :
    t ∈ Submodule.span ℤ ({v, w} : Set Plane) ↔
      ∀ z ∈ Submodule.span ℤ ({a, b} : Set E4), ∃ m : ℤ, ⟪ih t, z⟫_ℝ = m := by
  rw [h.toReducedPair.mem_reciprocal_iff, h.toReducedPair.direct_span_top,
    ← h.ambient.lattice, integral_span_iff, ih.inner_map_map, ih.inner_map_map]
  simp

theorem shortest {t : Plane} (ht : t ∈ Submodule.span ℤ ({v, w} : Set Plane)) (hne : t ≠ 0) :
    ‖v‖ ≤ ‖t‖ := by
  rw [← ih.norm_map v, ← ih.norm_map t]
  apply h.ambient.shortest _ ((map_ne_zero_iff ih ih.injective).mpr hne)
  obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.mp ht
  exact Submodule.mem_span_pair.mpr ⟨m, n, by rw [map_add, map_zsmul, map_zsmul]⟩

end Coordinates

/-- The reduction works with any fixed orthogonal coordinates adapted to the periods. -/
theorem exists_coordinates_of_planes {X : Config} {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4}
    (ha : IsPeriod X a) (hb : IsPeriod X b) (hA : 0 < area a b)
    (h : OrthogonalPlanes a b ih iv) :
    ∃ p q v w : Plane, Coordinates X a b ih iv p q v w := by
  obtain ⟨p', q', v', w', h'⟩ := exists_reduced_periods ha hb hA
  have hpq : ({p', q'} : Set E4) ⊆ Set.range ih := by
    rw [h.horizontal, ← h'.horizontal]
    exact Submodule.subset_span
  have hvw : ({v', w'} : Set E4) ⊆ Set.range ih := by
    rw [h.horizontal, ← h'.reciprocal_span]
    exact Submodule.subset_span
  obtain ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩ := Set.pair_subset_iff.mp hpq
  obtain ⟨⟨v, rfl⟩, ⟨w, rfl⟩⟩ := Set.pair_subset_iff.mp hvw
  exact ⟨p, q, v, w, h, ReducedPair.of_isometry h'.toReducedPair, h'⟩

/-- Two independent periods determine an orthogonal product decomposition with a
reduced horizontal reciprocal basis and a dual basis of the given period lattice. -/
theorem exists_coordinates {X : Config} {a b : E4}
    (ha : IsPeriod X a) (hb : IsPeriod X b) (hA : 0 < area a b) :
    ∃ (ih iv : Plane →ₗᵢ[ℝ] E4) (p q v w : Plane), Coordinates X a b ih iv p q v w := by
  obtain ⟨ih, iv, h⟩ := exists_orthogonal_planes hA
  exact ⟨ih, iv, exists_coordinates_of_planes ha hb hA h⟩

end MarkedGaps.PeriodPlane
