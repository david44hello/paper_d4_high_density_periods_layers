-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices
public import FourierGaps.LayerBounds

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality
open scoped InnerProductSpace Classical

set_option autoImplicit false

/-- A bound on the unit window gives a lower bound on every nonzero
shift of a layer centered at the origin. -/
private theorem unit_window_shift_bound (X : Config) (N : ℕ)
    (hN : (X.window 1).card ≤ N) (b : Frame) (hi : LinearIndependent ℝ b)
    (e : (Fin 3 → ℤ) ↪ X.Site) (he : ∀ n, X.pos (e n) = shift b n)
    (m : Fin 3 → ℤ) (hm : m ≠ 0) :
    1 / ((N : ℝ) + 1) ≤ ‖shift b m‖ := by
  have hn : shift b m ≠ 0 := by
    intro h
    have hzero : shift b 0 = 0 := by simp [shift]
    exact hm (PeriodOrbits.shift_injective b hi (h.trans hzero.symm))
  let z : ℕ → Fin 3 → ℤ := fun k i => (k : ℤ) * m i
  have hz (k : ℕ) : shift b (z k) = (k : ℝ) • shift b m := by
    simp [z, shift, Finset.smul_sum, mul_smul]
  have hzi : Function.Injective z := by
    intro k l h
    have hkl : (k : ℝ) • shift b m = (l : ℝ) • shift b m := by
      rw [← hz k, ← hz l, h]
    exact_mod_cast smul_left_injective ℝ hn hkl
  apply le_of_not_gt
  intro hlt
  have hmul : ((N : ℝ) + 1) * ‖shift b m‖ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mp hlt
  have hcard : N + 1 ≤ (X.window 1).card := by
    rw [← Finset.card_range (N + 1)]
    refine Finset.card_le_card_of_injOn (e ∘ z) ?_ (e.injective.comp hzi).injOn
    intro k hk
    have hk' : (k : ℝ) < (N : ℝ) + 1 := by
      exact_mod_cast Finset.mem_range.mp hk
    apply Config.mem_window.mpr
    rw [Function.comp_apply, he (z k), hz k, norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact (mul_le_mul_of_nonneg_right hk'.le (norm_nonneg (shift b m))).trans_lt hmul
  exact (Nat.not_succ_le_self N) (hcard.trans hN)

/-- Translation boundedness permits uniformly bounded period bases
for all the parallel layers, preserving every labelled occurrence. -/
theorem bounded_layers {X : Config} {u : ℝ} (hu : 0 < u) (hl : Layers X u)
    (ht : X.TranslationBounded) (hne : Nonempty X.Site) :
    ∃ (I : Type) (p : I → E4) (b : I → Frame) (e : I × (Fin 3 → ℤ) ≃ X.Site)
      (v : E4) (M : ℝ), ‖v‖ = 1 ∧ 0 < M ∧ (∀ i, NormalFrame v (b i)) ∧
      (∀ i, covol (b i) = 2 * u) ∧ (∀ i, ‖b i‖ ≤ M) ∧
      ∀ i n, X.pos (e (i,n)) = p i + shift (b i) n := by
  obtain ⟨I, p, b, e, hi, hpar, he⟩ := hl
  obtain ⟨N, hN⟩ := ht
  obtain ⟨x⟩ := hne
  -- Choose a unit normal to the common span.
  let i₀ : I := (e.symm x).1
  obtain ⟨v, hv, hspan⟩ := frame_normal (hi i₀).1
  have hn (i : I) (y : E4) (hy : y ∈ Submodule.span ℝ (Set.range (b i))) :
      ⟪v, y⟫_ℝ = 0 := by
    rw [hpar i i₀] at hy
    exact (Set.ext_iff.mp hspan y).mp hy
  -- The same separation constant works at every layer origin.
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by
    unfold δ
    positivity
  have hs (i : I) (m : Fin 3 → ℤ) (hm : m ≠ 0) :
      δ ≤ ‖shift (b i) m‖ := by
    let Y : Config := X.translate (-(p i))
    let f : (Fin 3 → ℤ) ↪ Y.Site :=
      ⟨fun n => e (i,n), fun _ _ h => (Prod.mk.inj (e.injective h)).2⟩
    have hf (n : Fin 3 → ℤ) : Y.pos (f n) = shift (b i) n := by
      change X.pos (e (i,n)) + -(p i) = shift (b i) n
      rw [he i n, add_right_comm, add_neg_cancel, zero_add]
    exact unit_window_shift_bound Y N (hN (-(p i))) (b i) (hi i).1 f hf m hm
  -- Reduce each basis while keeping its covolume and shift range.
  let M : ℝ := 32 * (2 * u) ^ 2 / δ ^ 4 + 1
  have hM : 0 < M := by
    unfold M
    positivity
  have hrep (i : I) :
      ∃ d : Frame, LayerFrame.Same (b i) d ∧ ‖d‖ ≤ M := by
    obtain ⟨d, hd, hbound, _⟩ :=
      LayerFrame.compact_representative (b := b i) (δ := δ) (C := 2 * u)
        LayerFrame.goodVolume hδ (hs i) (hi i).1 (hi i).2.le
    exact ⟨d, hd, hbound⟩
  choose d hd hbound using hrep
  have hvol (i : I) : covol (d i) = 2 * u :=
    (hd i).1.trans (hi i).2
  have hnormal (i : I) : NormalFrame v (d i) := by
    have hpos : 0 < covol (d i) := by
      rw [hvol i]
      exact mul_pos (by norm_num) hu
    refine ⟨hv, LayerFrame.independent hpos, ?_⟩
    intro j
    apply hn i
    have hmem := LayerFrame.mem (d i) j
    rw [(hd i).2] at hmem
    obtain ⟨m, hm⟩ := hmem
    rw [← hm]
    unfold shift
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (m k : ℝ)
      (Submodule.subset_span (Set.mem_range_self k))
  -- Reindex the integer coordinates independently in each layer.
  choose σ hσ using fun i => LayerFrame.same_equiv (hi i).1 (hd i)
  let D : I × (Fin 3 → ℤ) ≃ I × (Fin 3 → ℤ) :=
    { toFun := fun z => (z.1, σ z.1 z.2)
      invFun := fun z => (z.1, (σ z.1).symm z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  refine ⟨I, p, d, D.trans e, v, M, hv, hM, hnormal, hvol, hbound, ?_⟩
  intro i n
  change X.pos (e (i, σ i n)) = p i + shift (d i) n
  rw [he i (σ i n), hσ i n]

end FourierGaps
