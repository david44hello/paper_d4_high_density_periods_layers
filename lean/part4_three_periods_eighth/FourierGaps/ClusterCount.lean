-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SiteTransport

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

variable {X : Config}

def Config.cluster (X : Config) (θ R : ℝ) (i : X.Site) : Finset X.Site :=
  (X.window (‖X.pos i‖ + R + 1)).filter fun j =>
    ¬ X.Visible θ j ∧ dist (X.pos i) (X.pos j) ≤ R

theorem Config.mem_cluster {θ R : ℝ} {i j : X.Site} :
    j ∈ X.cluster θ R i ↔ ¬ X.Visible θ j ∧ dist (X.pos i) (X.pos j) ≤ R := by
  rw [Config.cluster, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨Config.window_of_near h.2, h⟩⟩

def Config.mass (X : Config) (θ : ℝ) (i : X.Site) : ℝ :=
  if X.Visible θ i then 0 else ((X.cluster θ (1/4) i).card : ℝ)

theorem Config.mass_pos (X : Config) (θ : ℝ) {i : X.Site} (hi : ¬ X.Visible θ i) :
    0 < X.mass θ i := by
  have hmem : i ∈ X.cluster θ (1/4) i := by
    refine Config.mem_cluster.mpr ⟨hi, ?_⟩
    rw [dist_self]
    norm_num
  rw [Config.mass, ite_eq_right hi]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hmem⟩)

theorem Presentation.cluster_shift (P : Presentation X) (θ R : ℝ) (i : Fin P.size)
    (m : Fin 4 → ℤ) :
    (X.cluster θ R (P.label (i,m))).card = (X.cluster θ R (P.label (i,0))).card := by
  obtain ⟨e, hpos, hlabel⟩ := P.perm_shift m
  have hcenter : e (P.label (i,0)) = P.label (i,m) := by
    rw [hlabel i 0, zero_add]
  have hvis (j : X.Site) : X.Visible θ (e j) ↔ X.Visible θ j := by
    obtain ⟨⟨k, n⟩, rfl⟩ := P.label.surjective j
    rw [hlabel k n]
    exact (P.visible_shift θ k (n + m)).trans (P.visible_shift θ k n).symm
  have hmem (j : X.Site) :
      j ∈ X.cluster θ R (P.label (i,0)) ↔
        e j ∈ X.cluster θ R (P.label (i,m)) := by
    rw [Config.mem_cluster, Config.mem_cluster, hvis j, ← hcenter,
      hpos (P.label (i,0)), hpos j, dist_add_right]
  symm
  refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
  · intro j hj
    exact (hmem j).mp hj
  · intro j _ k _ hjk
    exact e.injective hjk
  · intro j hj
    obtain ⟨k, rfl⟩ := e.surjective j
    exact ⟨k, (hmem k).mpr hj, rfl⟩

theorem Presentation.mass_shift (P : Presentation X) (θ : ℝ) (i : Fin P.size)
    (m : Fin 4 → ℤ) :
    X.mass θ (P.label (i,m)) = X.mass θ (P.label (i,0)) := by
  simp only [Config.mass, P.visible_shift θ i m, P.cluster_shift θ (1/4) i m]

theorem Config.mass_reciprocal (X : Config) (θ : ℝ) (x : E4) (F : Finset X.Site)
    (hF : ∀ i ∈ F, dist x (X.pos i) < 1/8) :
    (∑ i ∈ F, (X.mass θ i)⁻¹) ≤ 1 := by
  let S : Finset X.Site := F.filter fun i => ¬ X.Visible θ i
  have hsum :
      (∑ i ∈ F, (X.mass θ i)⁻¹) = ∑ i ∈ S, (X.mass θ i)⁻¹ := by
    symm
    apply Finset.sum_subset (show S ⊆ F from Finset.filter_subset _ _)
    intro i hi hni
    have hv : X.Visible θ i := by
      by_contra hinv
      exact hni (Finset.mem_filter.mpr ⟨hi, hinv⟩)
    rw [Config.mass, ite_eq_left hv, inv_zero]
  rw [hsum]
  by_cases hS : S.Nonempty
  · have hpos : 0 < (S.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    calc
      (∑ i ∈ S, (X.mass θ i)⁻¹) ≤ ∑ _i ∈ S, (S.card : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ∈ F ∧ ¬ X.Visible θ i := Finset.mem_filter.mp hi
        have hsub : S ⊆ X.cluster θ (1/4) i := by
          intro j hj
          have hj' : j ∈ F ∧ ¬ X.Visible θ j := Finset.mem_filter.mp hj
          refine Config.mem_cluster.mpr ⟨hj'.2, ?_⟩
          calc
            dist (X.pos i) (X.pos j) ≤ dist (X.pos i) x + dist x (X.pos j) :=
              dist_triangle (X.pos i) x (X.pos j)
            _ ≤ 1/4 := by
              rw [dist_comm (X.pos i) x]
              linarith [hF i hi'.1, hF j hj'.1]
        have hm : (S.card : ℝ) ≤ X.mass θ i := by
          rw [Config.mass, ite_eq_right hi'.2]
          exact Nat.cast_le.mpr (Finset.card_le_card hsub)
        simpa only [one_div] using one_div_le_one_div_of_le hpos hm
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact zero_le_one

end FourierGaps
