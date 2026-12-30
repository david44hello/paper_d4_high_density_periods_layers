-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic
public import MarkedGaps.PeriodPlane

/-!
# Occurrences modulo two periods
Version 1.00. Keep every occurrence in a half-open horizontal parallelogram
and count its transverse projection with multiplicity.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.Orbits

open FourierGaps D4GaussianOptimality
open scoped InnerProductSpace

/-- A transverse list of representatives together with the labelling of all their
horizontal translates. Both index types distinguish coincident occurrences. -/
structure Decomposition (X : Config) (ih iv : Plane →ₗᵢ[ℝ] E4) (p q : Plane) where
  Y : Marked
  off : Y.Site → Plane
  label : (Y.Site × (ℤ × ℤ)) ≃ X.Site
  positions : ∀ (i : Y.Site) (m n : ℤ), X.pos (label (i,m,n)) =
    ih (off i + (m : ℝ) • p + (n : ℝ) • q) + iv (Y.pos i)
  bounded : Y.TranslationBounded
  off_bound : ∀ i, ‖off i‖ ≤ ‖p‖ + ‖q‖

variable {X : Config} {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4} {p q v w : Plane}

private theorem mem_translate_window {i : X.Site} {t : E4} {r : ℝ} :
    i ∈ (X.translate t).window r ↔ ‖X.pos i + t‖ < r :=
  Config.mem_window (X := X.translate t)

/-- One finite cover of a closed ball works for every translate of the configuration. -/
private theorem uniform_windows (hX : X.TranslationBounded) (r : ℝ) :
    ∃ N : ℕ, ∀ t : E4, ((X.translate t).window r).card ≤ N := by
  classical
  obtain ⟨N, hN⟩ := hX
  obtain ⟨s, _, hs⟩ := (isCompact_closedBall (0 : E4) r).elim_nhds_subcover
    (fun x => Metric.ball x 1) (fun _ _ => Metric.ball_mem_nhds _ zero_lt_one)
  refine ⟨s.card * N, fun t => ?_⟩
  let cover : E4 → Finset X.Site := fun x => (X.translate (t - x)).window 1
  have hc := Finset.card_biUnion_le_card_mul s cover N (fun x _ => hN (t - x))
  refine le_trans (Finset.card_le_card (t := s.biUnion cover) ?_) hc
  intro i hi
  have hi' : ‖X.pos i + t‖ < r := mem_translate_window.mp hi
  have hmem : X.pos i + t ∈ Metric.closedBall (0 : E4) r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hi'.le
  obtain ⟨x, hx, hball⟩ := Set.mem_iUnion₂.mp (hs hmem)
  refine Finset.mem_biUnion.mpr ⟨x, hx, mem_translate_window.mpr ?_⟩
  rw [← add_sub_assoc, ← dist_eq_norm]
  exact Metric.mem_ball.mp hball

/-- A bounded horizontal offset turns any transverse unit window into a subset of
a fixed-radius ambient window, with the same injection on occurrences. -/
private theorem transverse_bounded (hX : X.TranslationBounded) {Y : Marked}
    {f : Y.Site → X.Site} (hf : Function.Injective f) {R : ℝ}
    (hle : ∀ i t, ‖X.pos (f i) + iv t‖ ≤ R + ‖Y.pos i + t‖) :
    Y.TranslationBounded := by
  obtain ⟨N, hN⟩ := uniform_windows hX (R + 1)
  refine ⟨N, fun t => le_trans ?_ (hN (iv t))⟩
  refine Finset.card_le_card_of_injOn f ?_ hf.injOn
  intro i hi
  have hi' : ‖Y.pos i + t‖ < 1 := (Set.Finite.mem_toFinset _).mp hi
  exact mem_translate_window.mpr ((hle i t).trans_lt (by gcongr))

/-- Each permutation carries the zero cell bijectively to its own cell. No group
law on permutations of sites at the same position is needed. -/
private theorem label_bijective {I : Type} (cell : I → ℤ × ℤ)
    (σ : ℤ × ℤ → Equiv.Perm I) (hσ : ∀ z i, cell (σ z i) = cell i + z) :
    Function.Bijective (fun z : {i // cell i = 0} × (ℤ × ℤ) => σ z.2 z.1.val) := by
  constructor
  · rintro ⟨i, m⟩ ⟨j, n⟩ hij
    change σ m i.val = σ n j.val at hij
    have hmn := congrArg cell hij
    rw [hσ, hσ, i.property, j.property, zero_add, zero_add] at hmn
    subst n
    exact Prod.ext (Subtype.ext ((σ m).injective hij)) rfl
  · intro j
    obtain ⟨i, hi⟩ := (σ (cell j)).surjective j
    have h := hσ (cell j) i
    rw [hi] at h
    have hi0 : cell i = 0 := add_right_cancel (h.symm.trans (zero_add _).symm)
    exact ⟨(⟨i, hi0⟩, cell j), hi⟩

/-- Cell indices are the integer parts of the two horizontal coefficients. -/
private def cell (v w t : E4) : ℤ × ℤ := (⌊⟪v, t⟫_ℝ⌋, ⌊⟪w, t⟫_ℝ⌋)

private def shift (p q : E4) (z : ℤ × ℤ) : E4 :=
  (z.1 : ℝ) • p + (z.2 : ℝ) • q

private theorem shift_period (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (z : ℤ × ℤ) : IsPeriod X (shift (ih p) (ih q) z) := by
  let P := (periodGroup X).toIntSubmodule
  rw [shift, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  exact P.add_mem (P.smul_mem z.1 h.ambient.period_p) (P.smul_mem z.2 h.ambient.period_q)

private theorem cell_shift (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (t : E4) (z : ℤ × ℤ) :
    cell (ih v) (ih w) (t + shift (ih p) (ih q) z) = cell (ih v) (ih w) t + z := by
  ext <;> simp only [cell, shift, inner_add_right, inner_smul_right, h.ambient.vp,
    h.ambient.vq, h.ambient.wp, h.ambient.wq, mul_one, mul_zero, add_zero, zero_add,
    Int.floor_add_intCast, Prod.fst_add, Prod.snd_add]

private theorem norm_smul_le_of_floor_zero {x : ℝ} (hx : ⌊x⌋ = 0) (u : Plane) :
    ‖x • u‖ ≤ ‖u‖ := by
  obtain ⟨hx₀, hx₁⟩ := Int.floor_eq_zero_iff.mp hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx₀]
  exact mul_le_of_le_one_left (norm_nonneg _) hx₁.le

/-- In the zero cell both coefficients in the direct basis belong to [0,1). -/
private theorem representative (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (t : E4) (ht : cell (ih v) (ih w) t = 0) :
    ∃ x y : Plane, t = ih x + iv y ∧ ‖x‖ ≤ ‖p‖ + ‖q‖ := by
  obtain ⟨x, y, rfl⟩ := h.jointly_onto t
  refine ⟨x, y, rfl, ?_⟩
  simp only [cell, inner_add_right, h.orthogonal, add_zero, ih.inner_map_map] at ht
  have hx : x ∈ Submodule.span ℝ ({p, q} : Set Plane) := by
    rw [h.direct_span_top]
    exact Submodule.mem_top
  rw [← h.direct_expansion hx]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_smul_le_of_floor_zero (congrArg Prod.fst ht) p)
    (norm_smul_le_of_floor_zero (congrArg Prod.snd ht) q))

/-- Use the sites whose horizontal coefficients have floor zero as representatives.
The marks start at one, ready for any choice of reciprocal frequency. -/
theorem exists_decomposition_one (hX : X.TranslationBounded)
    (h : PeriodPlane.Coordinates X a b ih iv p q v w) :
    ∃ D : Decomposition X ih iv p q, ∀ i, D.Y.mark i = 1 := by
  let c (i : X.Site) := cell (ih v) (ih w) (X.pos i)
  let I := {i // c i = 0}
  choose off pos hpos hoff using fun i : I => representative h (X.pos i.val) i.property
  have hle (i : I) (t : Plane) :
      ‖X.pos i.val + iv t‖ ≤ ‖p‖ + ‖q‖ + ‖pos i + t‖ := by
    rw [hpos i, add_assoc, ← map_add]
    refine (norm_add_le _ _).trans ?_
    rw [ih.norm_map, iv.norm_map]
    exact add_le_add_left (hoff i) _
  let Y : Marked := {
    Site := I
    pos := pos
    mark := fun _ => 1
    unit := fun _ => norm_one
    finite := by
      intro r
      refine ((X.finite (‖p‖ + ‖q‖ + r)).preimage (f := (Subtype.val : I → X.Site))
        Subtype.val_injective.injOn).subset ?_
      intro i hi
      change ‖pos i‖ < r at hi
      change ‖X.pos i.val‖ < ‖p‖ + ‖q‖ + r
      have hi' := hle i 0
      rw [map_zero, add_zero, add_zero] at hi'
      exact hi'.trans_lt (by gcongr)
  }
  have hb : Y.TranslationBounded :=
    transverse_bounded (Y := Y) (iv := iv) (f := (Subtype.val : I → X.Site))
      hX Subtype.val_injective hle
  have hper := shift_period h
  unfold IsPeriod at hper
  choose σ hσ using hper
  have hc (z : ℤ × ℤ) (i : X.Site) : c (σ z i) = c i + z := by
    unfold c
    rw [hσ, cell_shift h]
  let e : I × (ℤ × ℤ) ≃ X.Site := Equiv.ofBijective _ (label_bijective c σ hc)
  refine ⟨⟨Y, off, e, ?_, hb, hoff⟩, fun _ => rfl⟩
  intro i m n
  change X.pos (σ (m, n) i.val) =
    ih (off i + (m : ℝ) • p + (n : ℝ) • q) + iv (pos i)
  rw [hσ, hpos]
  simp only [shift, map_add, map_smul]
  abel

/-- Every translation-bounded configuration with the given period coordinates
admits a translation-bounded transverse list, counting all multiplicities. -/
theorem exists_decomposition (hX : X.TranslationBounded)
    (h : PeriodPlane.Coordinates X a b ih iv p q v w) :
    Nonempty (Decomposition X ih iv p q) := by
  obtain ⟨D, _⟩ := exists_decomposition_one hX h
  exact ⟨D⟩

end MarkedGaps.Orbits
