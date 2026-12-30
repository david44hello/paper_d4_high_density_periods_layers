-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.GramLimit

/-!
# Compactness of joint second moments
Version 1.00. The Hilbert spaces in the sequence may vary. Each coordinate needs only
its own bound, with no common radius for all windows.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter
open scoped Topology InnerProductSpace Classical

theorem gram_subsequence {I : Type} [Countable I] {H : ℕ → Type}
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    (U : ∀ n, I → H n) (b : I → ℝ) (hb : ∀ n i, ‖U n i‖ ≤ b i) :
    ∃ (s : ℕ → ℕ) (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (_ : CompleteSpace G) (V : I → G), StrictMono s ∧
        (∀ i, ‖V i‖ ≤ b i) ∧
        (∀ i j, Tendsto (fun n => ⟪U (s n) i, U (s n) j⟫_ℝ) atTop (𝓝 ⟪V i, V j⟫_ℝ)) := by
  let A (n : ℕ) (p : I × I) := ⟪U n p.1, U n p.2⟫_ℝ
  let K (p : I × I) := Set.Icc (-(b p.1 * b p.2)) (b p.1 * b p.2)
  have hc : IsCompact (Set.univ.pi K) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have ha (n : ℕ) : A n ∈ Set.univ.pi K := by
    intro p _
    exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hb n p.1) (hb n p.2) (norm_nonneg _) ((norm_nonneg _).trans (hb n p.1))))
  obtain ⟨B, hB, s, hmono, ht⟩ := hc.tendsto_subseq ha
  let M (i j : I) := B (i, j)
  have hl (i j : I) : Tendsto (fun n => ⟪U (s n) i, U (s n) j⟫_ℝ) atTop (𝓝 (M i j)) :=
    tendsto_pi_nhds.mp ht (i, j)
  have hsym (i j : I) : M i j = M j i :=
    tendsto_nhds_unique (hl i j) ((hl j i).congr (fun _ => real_inner_comm _ _))
  have hpsd (F : Finset I) (a : I → ℝ) : 0 ≤ ∑ i ∈ F, ∑ j ∈ F, a i * a j * M i j := by
    refine ge_of_tendsto (tendsto_finsetSum F fun i _ =>
      tendsto_finsetSum F fun j _ => (hl i j).const_mul (a i * a j)) ?_
    filter_upwards with n
    have h := real_inner_self_nonneg (x := ∑ i ∈ F, a i • U (s n) i)
    simp only [sum_inner, inner_sum, real_inner_smul_left, inner_smul_right,
      Finset.mul_sum, ← mul_assoc] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    exact congrArg (fun a' : ℝ => a i * a j * a') (real_inner_comm _ _)
  obtain ⟨G, hG, hi, hcomp, V, hv⟩ := gram_realization M hsym hpsd
  refine ⟨s, G, hG, hi, hcomp, V, hmono, fun i => ?_, fun i j => by rw [hv]; exact hl i j⟩
  have hsq : ‖V i‖ ^ 2 ≤ b i * b i := by
    rw [← real_inner_self_eq_norm_sq, hv]
    exact (hB (i, i) (Set.mem_univ _)).2
  nlinarith [(norm_nonneg _).trans (hb 0 i), norm_nonneg (V i)]

end FourierGaps
