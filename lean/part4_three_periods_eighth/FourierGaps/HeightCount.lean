-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical

/-- Subtracting the integer parts of the frame coordinates leaves
a representative of norm at most three times the frame bound. -/
private theorem height_shift_bound {b : Frame} {q : E4} {M : ℝ}
    (hq : q ∈ Submodule.span ℝ (Set.range b)) (hm : ‖b‖ ≤ M) :
    ∃ n : Fin 3 → ℤ, ‖q + shift b n‖ ≤ 3 * M := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] E4 :=
    { toFun := fun c => ∑ j : Fin 3, c j • b j
      map_add' := by
        intro c d
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        change (∑ j : Fin 3, (r * c j) • b j) =
          r • (∑ j : Fin 3, c j • b j)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_smul r (c j) (b j) }
  have hspan : Submodule.span ℝ (Set.range b) ≤ LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine ⟨fun k => if k = j then 1 else 0, ?_⟩
    change (∑ k : Fin 3, (if k = j then (1 : ℝ) else 0) • b k) = b j
    simp [ite_smul]
  obtain ⟨c, hc⟩ := hspan hq
  change (∑ j : Fin 3, c j • b j) = q at hc
  let n : Fin 3 → ℤ := fun j => -⌊c j⌋
  refine ⟨n, ?_⟩
  have hres : q + shift b n = ∑ j : Fin 3, Int.fract (c j) • b j := by
    rw [← hc, shift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change c j • b j + ((-⌊c j⌋ : ℤ) : ℝ) • b j =
      (c j - (⌊c j⌋ : ℝ)) • b j
    rw [Int.cast_neg, sub_eq_add_neg, add_smul]
  rw [hres]
  calc
    ‖∑ j : Fin 3, Int.fract (c j) • b j‖
        ≤ ∑ j : Fin 3, ‖Int.fract (c j) • b j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, M := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg (c j))]
      exact (mul_le_of_le_one_left (norm_nonneg (b j))
        (Int.fract_lt_one (c j)).le).trans ((norm_le_pi_norm b j).trans hm)
    _ = 3 * M := by simp

/-- A finite cover by open unit balls gives a uniform bound on
the occurrences in every translate of a fixed closed ball. -/
private theorem height_ball_sites {X : Config} (ht : X.TranslationBounded)
    (R : ℝ) :
    ∃ N : ℕ, ∀ y : E4, ∃ s : Finset X.Site, s.card ≤ N ∧
      ∀ a : X.Site, ‖X.pos a - y‖ ≤ R → a ∈ s := by
  obtain ⟨K, hK⟩ := ht
  obtain ⟨A, _, hA, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : E4) R) (show (0 : ℝ) < 1 from zero_lt_one)
  refine ⟨hA.toFinset.card * K, ?_⟩
  intro y
  let W : E4 → Finset X.Site :=
    fun z => (X.translate (-y + -z)).window 1
  refine ⟨hA.toFinset.biUnion W, ?_, ?_⟩
  · calc
      (hA.toFinset.biUnion W).card ≤ ∑ z ∈ hA.toFinset, (W z).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ hA.toFinset, K :=
        Finset.sum_le_sum fun z _ => hK (-y + -z)
      _ = hA.toFinset.card * K := by simp
  · intro a ha
    have ha' : X.pos a - y ∈ Metric.closedBall (0 : E4) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ha
    obtain ⟨z, hz, hball⟩ := Set.mem_iUnion₂.mp (hcover ha')
    refine Finset.mem_biUnion.mpr ⟨z, (Set.Finite.mem_toFinset hA).mpr hz, ?_⟩
    refine (Config.mem_window (X := X.translate (-y + -z))
      (r := 1) (i := a)).mpr ?_
    change ‖X.pos a + (-y + -z)‖ < 1
    rw [Metric.mem_ball, dist_eq_norm] at hball
    simpa only [sub_eq_add_neg, add_assoc] using hball

/-- Uniformly bounded normal frames and translation boundedness of the
configuration imply translation boundedness of the labelled heights. -/
theorem heights_tb {I : Type} {X : Config} {v : E4} {p : I → E4}
    {b : I → Frame} {M : ℝ}
    (e : I × (Fin 3 → ℤ) ≃ X.Site)
    (he : ∀ i n, X.pos (e (i,n)) = p i + shift (b i) n)
    (ht : X.TranslationBounded) (h : ∀ i, NormalFrame v (b i))
    (hm : ∀ i, ‖b i‖ ≤ M) :
    LineTB (fun i => ⟪v,p i⟫_ℝ) := by
  obtain ⟨N, hN⟩ := height_ball_sites ht (3 * M + 1)
  refine ⟨N, ?_⟩
  intro x
  obtain ⟨s, hs, hmem⟩ := hN (x • v)
  let label : X.Site → I := fun a => (e.symm a).1
  refine ⟨s.image label, ?_, ?_⟩
  · exact le_trans Finset.card_image_le hs
  · intro i hi
    obtain ⟨hv, hb, ho⟩ := h i
    have horth : ⟪v, horizontal v (p i)⟫_ℝ = 0 := by
      simp only [horizontal, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_self]
    have hspan : horizontal v (p i) ∈ Submodule.span ℝ (Set.range (b i)) :=
      (Set.ext_iff.mp (frame_span_eq_of_normal hb hv ho)
        (horizontal v (p i))).mpr horth
    obtain ⟨n, hn⟩ := height_shift_bound hspan (hm i)
    refine Finset.mem_image.mpr ⟨e (i,n), ?_, ?_⟩
    · apply hmem
      rw [he i n]
      have hdecomp : p i + shift (b i) n - x • v =
          (horizontal v (p i) + shift (b i) n) +
            (⟪v,p i⟫_ℝ - x) • v := by
        rw [horizontal, sub_smul]
        abel
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add hn ?_)
      rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
      exact hi
    · simp [label]

end FourierGaps
