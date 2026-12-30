-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.StrainForm
public import D4GaussianOptimality.Proofs.MatchedCharts

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality
open scoped Classical InnerProductSpace

set_option autoImplicit false

private theorem star_inner_of_close (a b c d : ↥(d4Shell 1))
    (h : |‖a.val - b.val‖ - ‖c.val - d.val‖| ≤ 4 / 1000) :
    ⟪a.val, b.val⟫_ℝ = ⟪c.val, d.val⟫_ℝ := by
  have hsq (r : ↥(d4Shell 1)) : ‖r.val‖ ^ 2 = 2 := by
    simpa using (mem_d4Shell_iff.mp r.property).2
  have hbound (r : ↥(d4Shell 1)) : ‖r.val‖ ≤ 2 := by
    nlinarith only [hsq r, sq_nonneg (‖r.val‖ - 2)]
  have hsum : ‖a.val - b.val‖ + ‖c.val - d.val‖ ≤ 8 := by
    linarith only [norm_sub_le a.val b.val, norm_sub_le c.val d.val,
      hbound a, hbound b, hbound c, hbound d]
  have hgap : |‖a.val - b.val‖ ^ 2 - ‖c.val - d.val‖ ^ 2| < 1 := by
    rw [sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg (a.val - b.val))
        (norm_nonneg (c.val - d.val)))]
    calc
      _ ≤ 8 * (4 / 1000 : ℝ) :=
        mul_le_mul hsum h (abs_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  have heven (r s : ↥(d4Shell 1)) :
      ∃ m : ℕ, ‖r.val - s.val‖ ^ 2 = 2 * (m : ℝ) := by
    apply d4_norm_sq_even
    change r.val - s.val ∈ checkerGroup
    exact checkerGroup.sub_mem (mem_d4Shell_iff.mp r.property).1
      (mem_d4Shell_iff.mp s.property).1
  obtain ⟨m, hm⟩ := heven a b
  obtain ⟨n, hn⟩ := heven c d
  rw [hm, hn, abs_lt] at hgap
  have hmn : m < n + 1 := by
    have hreal : (m : ℝ) < (n : ℝ) + 1 := by
      linarith only [hgap.2]
    exact_mod_cast hreal
  have hnm : n < m + 1 := by
    have hreal : (n : ℝ) < (m : ℝ) + 1 := by
      linarith only [hgap.1]
    exact_mod_cast hreal
  have heq : m = n := by omega
  have hdist : ‖a.val - b.val‖ ^ 2 = ‖c.val - d.val‖ ^ 2 := by
    rw [hm, hn, heq]
  rw [norm_sub_sq_real, norm_sub_sq_real, hsq a, hsq b, hsq c, hsq d] at hdist
  linarith only [hdist]

private theorem star_map_D4 (U : E4 ≃ₗᵢ[ℝ] E4)
    (hroot : ∀ r : ↥(d4Shell 1), U r.val ∈ D4)
    (v : E4) (hv : v ∈ D4) : U v ∈ D4 := by
  obtain ⟨f, hf, n, he⟩ := (Set.ext_iff.mp isPeriodicWith_D4.2.2.2 v).mp hv
  rw [Finset.mem_singleton] at hf
  rw [hf, zero_add] at he
  change v = ∑ i : Fin 4, (n i : ℝ) • d4BasisVec i at he
  change U v ∈ checkerGroup
  rw [he, map_sum]
  apply checkerGroup.sum_mem
  intro i _
  rw [map_smul, Int.cast_smul_eq_zsmul]
  apply checkerGroup.zsmul_mem
  exact hroot (d4BasisRoot i)

theorem star_agreement (φ ψ : ↥(d4Shell 1) → E4) (p : E4)
    (O Q : E4 ≃ₗᵢ[ℝ] E4) (he : Set.range φ = Set.range ψ)
    (hp : ∀ r, ‖(φ r - p) - O r.val‖ ≤ 1/1000)
    (hq : ∀ r, ‖(ψ r - p) - Q r.val‖ ≤ 1/1000) :
    ∃ U : E4 ≃ₗᵢ[ℝ] E4, (∀ v, U v ∈ D4 ↔ v ∈ D4) ∧
      ∀ r : ↥(d4Shell 1), ∃ s : ↥(d4Shell 1), U r.val = s.val ∧ φ r = ψ s := by
  have hmatch (r : ↥(d4Shell 1)) : ∃ s : ↥(d4Shell 1), ψ s = φ r := by
    have hr : φ r ∈ Set.range ψ := by
      rw [← he]
      exact Set.mem_range_self r
    exact hr
  choose σ hσ using hmatch
  have hclose (r : ↥(d4Shell 1)) :
      ‖Q (σ r).val - O r.val‖ ≤ 2 / 1000 := by
    have hqr := hq (σ r)
    rw [hσ r] at hqr
    have hid : Q (σ r).val - O r.val =
        ((φ r - p) - O r.val) - ((φ r - p) - Q (σ r).val) := by
      abel
    rw [hid]
    apply le_trans (norm_sub_le _ _)
    linarith only [hp r, hqr]
  have hinner : ∀ r s : ↥(d4Shell 1),
      ⟪(σ r).val, (σ s).val⟫_ℝ = ⟪r.val, s.val⟫_ℝ := by
    intro r s
    have hid : Q ((σ r).val - (σ s).val) - O (r.val - s.val) =
        (Q (σ r).val - O r.val) - (Q (σ s).val - O s.val) := by
      rw [map_sub, map_sub]
      abel
    have herr : ‖Q ((σ r).val - (σ s).val) - O (r.val - s.val)‖ ≤
        4 / 1000 := by
      rw [hid]
      apply le_trans (norm_sub_le _ _)
      linarith only [hclose r, hclose s]
    have hdist := (abs_norm_sub_norm_le _ _).trans herr
    rw [Q.norm_map, O.norm_map] at hdist
    exact star_inner_of_close (σ r) (σ s) r s hdist
  obtain ⟨U, hU⟩ := linearIsometry_of_root_isometry σ hinner
  have hinj : Function.Injective σ := by
    intro r s hrs
    apply Subtype.ext
    apply U.injective
    rw [hU r, hU s, hrs]
  have hsurj : Function.Surjective σ := Finite.surjective_of_injective hinj
  have hfwd (r : ↥(d4Shell 1)) : U r.val ∈ D4 := by
    rw [hU r]
    exact (mem_d4Shell_iff.mp (σ r).property).1
  have hbwd (s : ↥(d4Shell 1)) : U.symm s.val ∈ D4 := by
    obtain ⟨r, rfl⟩ := hsurj s
    rw [← hU r, U.symm_apply_apply]
    exact (mem_d4Shell_iff.mp r.property).1
  refine ⟨U, ?_, fun r => ⟨σ r, hU r, (hσ r).symm⟩⟩
  intro v
  constructor
  · intro hv
    have hv' := star_map_D4 U.symm hbwd (U v) hv
    rw [U.symm_apply_apply] at hv'
    exact hv'
  · exact star_map_D4 U hfwd v

end FourierGaps
