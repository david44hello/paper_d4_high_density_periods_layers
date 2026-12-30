-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open Filter
open scoped Topology InnerProductSpace Classical

private def meanShiftAverage {E H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (T : E → H ≃ₗᵢ[ℝ] H) (s : Finset E) :
    H →ₗ[ℝ] H where
  toFun u := (s.card : ℝ)⁻¹ • ∑ x ∈ s, T x u
  map_add' u v := by
    simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' a u := by
    simp only [LinearIsometryEquiv.map_smul, ← Finset.smul_sum]
    exact smul_comm ((s.card : ℝ)⁻¹) a (∑ x ∈ s, T x u)

private theorem norm_scaled_shift_sum_le {E H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (T : E → H ≃ₗᵢ[ℝ] H) (s : Finset E)
    (m : ℕ) (u : H) :
    ‖(m : ℝ)⁻¹ • ∑ x ∈ s, T x u‖ ≤ ((s.card : ℝ) / m) * ‖u‖ := by
  have hm : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  rw [norm_smul, Real.norm_of_nonneg hm, div_eq_mul_inv,
    mul_comm (s.card : ℝ) ((m : ℝ)⁻¹), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hm
  simpa only [LinearIsometryEquiv.norm_map, Finset.sum_const, nsmul_eq_mul]
    using norm_sum_le s (fun x => T x u)

-- Translation identifies the two interior sums, leaving only the boundaries.
private theorem shift_sum_cancel {E H : Type} [AddCommGroup E] [AddCommGroup H]
    (s : Finset E) (y : E) (f : E → H) :
    (∑ x ∈ s, f (x + y)) - (∑ x ∈ s, f x) =
      (∑ x ∈ s.filter (fun x => x + y ∉ s), f (x + y)) -
      (∑ x ∈ s.filter (fun x => x + (-y) ∉ s), f x) := by
  have hr (x : E) : x + y + (-y) = x := by
    rw [add_assoc, add_neg_cancel, add_zero]
  have hl (x : E) : x + (-y) + y = x := by
    rw [add_assoc, neg_add_cancel, add_zero]
  have hcommon :
      (∑ x ∈ s.filter (fun x => x + y ∈ s), f (x + y)) =
      (∑ x ∈ s.filter (fun x => x + (-y) ∈ s), f x) := by
    refine Finset.sum_bij' (fun x _ => x + y) (fun x _ => x + (-y))
      ?_ ?_ (fun x _ => hr x) (fun x _ => hl x) (fun _ _ => rfl)
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx₂, by simpa only [hr] using hx₁⟩
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx₂, by simpa only [hl] using hx₁⟩
  rw [← Finset.sum_filter_add_sum_filter_not s
        (fun x => x + y ∈ s) (fun x => f (x + y)),
      ← Finset.sum_filter_add_sum_filter_not s
        (fun x => x + (-y) ∈ s) f,
      hcommon, add_sub_add_left_eq_sub]

private theorem norm_meanShiftAverage_difference_le {E H : Type}
    [AddCommGroup E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : E → H ≃ₗᵢ[ℝ] H)
    (ht : ∀ x y u, T (x + y) u = T x (T y u))
    (s : Finset E) (y : E) (u : H) :
    ‖meanShiftAverage T s (T y u - u)‖ ≤
      ((((s.filter fun x => x + y ∉ s).card : ℝ) / s.card) +
       (((s.filter fun x => x + (-y) ∉ s).card : ℝ) / s.card)) * ‖u‖ := by
  change ‖(s.card : ℝ)⁻¹ • (∑ x ∈ s, T x (T y u - u))‖ ≤ _
  simp only [map_sub, ← ht, Finset.sum_sub_distrib]
  rw [shift_sum_cancel s y (fun x => T x u), smul_sub, add_mul]
  refine (norm_sub_le _ _).trans ?_
  exact add_le_add
    (norm_scaled_shift_sum_le (fun x => T (x + y))
      (s.filter fun x => x + y ∉ s) s.card u)
    (norm_scaled_shift_sum_le T
      (s.filter fun x => x + (-y) ∉ s) s.card u)

-- The subspace of vectors whose averages converge to zero.
private def meanShiftNullSpace {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : ℕ → H →ₗ[ℝ] H) : Submodule ℝ H where
  carrier := {u | Tendsto (fun n => A n u) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun n => A n 0) atTop (𝓝 0)
    simp only [map_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro u v hu hv
    change Tendsto (fun n => A n u) atTop (𝓝 0) at hu
    change Tendsto (fun n => A n v) atTop (𝓝 0) at hv
    change Tendsto (fun n => A n (u + v)) atTop (𝓝 0)
    simpa only [map_add, add_zero] using hu.add hv
  smul_mem' := by
    intro a u hu
    change Tendsto (fun n => A n u) atTop (𝓝 0) at hu
    change Tendsto (fun n => A n (a • u)) atTop (𝓝 0)
    simpa only [map_smul, smul_zero] using hu.const_smul a

private theorem isClosed_meanShiftNullSpace {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (A : ℕ → H →ₗ[ℝ] H)
    (hA : ∀ n u, ‖A n u‖ ≤ ‖u‖) :
    IsClosed (meanShiftNullSpace A : Set H) := by
  apply isClosed_of_closure_subset
  intro u hu
  change Tendsto (fun n => A n u) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v, hv, huv⟩ :=
    Metric.mem_closure_iff.mp hu (ε / 2) (half_pos hε)
  change Tendsto (fun n => A n v) atTop (𝓝 0) at hv
  filter_upwards [Metric.tendsto_nhds.mp hv (ε / 2) (half_pos hε)] with n hn
  have hd : dist (A n u) (A n v) ≤ dist u v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hA n (u - v)
  calc
    dist (A n u) 0 ≤ dist (A n u) (A n v) + dist (A n v) 0 :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hd huv) hn
    _ = ε := add_halves ε

theorem mean_shift {E H : Type} [AddCommGroup E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E → H ≃ₗᵢ[ℝ] H)
    (ht : ∀ x y u, T (x + y) u = T x (T y u))
    (S : ℕ → Finset E) (hs : ∀ n, (S n).Nonempty)
    (hb : ∀ y : E, Tendsto (fun n =>
      (((S n).filter fun x => x + y ∉ S n).card : ℝ) / (S n).card) atTop (𝓝 0)) :
    ∃ P : H →L[ℝ] H, (∀ x u, T x (P u) = P u) ∧ (∀ x u, P (T x u) = P u) ∧
      (∀ u v, ⟪P u, v - P v⟫_ℝ = 0) ∧
      (∀ u, Tendsto (fun n => ((S n).card : ℝ)⁻¹ • ∑ x ∈ S n, T x u)
        atTop (𝓝 (P u))) := by
  let A : ℕ → H →ₗ[ℝ] H := fun n => meanShiftAverage T (S n)
  have hcard (n : ℕ) : 0 < ((S n).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hs n))
  have hA (n : ℕ) (u : H) : ‖A n u‖ ≤ ‖u‖ := by
    have h := norm_scaled_shift_sum_le T (S n) (S n).card u
    rw [div_self (hcard n).ne', one_mul] at h
    exact h

  let K : Submodule ℝ H := meanShiftNullSpace A
  have hclosed : IsClosed (K : Set H) := isClosed_meanShiftNullSpace A hA
  let : CompleteSpace K := hclosed.isComplete.completeSpace_coe

  -- Both boundary fractions tend to zero.
  have hdiff (y : E) (u : H) : T y u - u ∈ K := by
    change Tendsto (fun n => meanShiftAverage T (S n) (T y u - u))
      atTop (𝓝 0)
    refine squeeze_zero_norm
      (fun n => norm_meanShiftAverage_difference_le T ht (S n) y u) ?_
    simpa only [zero_add, zero_mul] using
      ((hb y).add (hb (-y))).mul_const ‖u‖

  -- Project onto the orthogonal complement of K.
  let P : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - K.starProjection
  have hres (u : H) : u - P u ∈ K := by
    change u - (u - K.starProjection u) ∈ K
    rw [sub_sub_cancel]
    exact K.starProjection_apply_mem u
  have horth (u v : H) (hv : v ∈ K) : ⟪P u, v⟫_ℝ = 0 := by
    exact Submodule.starProjection_inner_eq_zero (K := K) u v hv

  -- An isometry whose displacement is orthogonal to the vector fixes it.
  have hfix (x : E) (u : H) : T x (P u) = P u := by
    have h := horth u (T x (P u) - P u) (hdiff x (P u))
    rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at h
    have hz : ‖P u - T x (P u)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, h, (T x).norm_map]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

  have hinv (x : E) (u : H) : P (T x u) = P u := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    change (T x u - u) - K.starProjection (T x u - u) = 0
    exact sub_eq_zero.mpr
      ((Submodule.starProjection_eq_self_iff (K := K)).mpr (hdiff x u)).symm

  refine ⟨P, hfix, hinv, fun u v => horth u (v - P v) (hres v), ?_⟩
  intro u
  have havg (n : ℕ) : A n (P u) = P u := by
    change ((S n).card : ℝ)⁻¹ • (∑ x ∈ S n, T x (P u)) = P u
    simp only [hfix, Finset.sum_const]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (hcard n).ne', one_smul]
  have hz := hres u
  change Tendsto (fun n => A n (u - P u)) atTop (𝓝 0) at hz
  change Tendsto (fun n => A n u) atTop (𝓝 (P u))
  simpa only [map_sub, havg, sub_add_cancel, zero_add] using
    hz.add_const (P u)

end FourierGaps
