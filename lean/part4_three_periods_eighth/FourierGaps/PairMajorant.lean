-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open scoped Classical

theorem pair_majorant {X : Type} {m : ℕ}
    (F : Fin m → X → ℝ) (B : ℕ → Fin m → X → ℝ) (W : ℕ → ℝ) (K : ℝ)
    (hw : ∀ n, 0 ≤ W n)
    (hs : Summable (fun n => W n * (8 * (n : ℝ) + 1) ^ 4))
    (hb : ∀ n i x, 0 ≤ B n i x)
    (ht : ∀ n i, Summable (B n i))
    (hm : ∀ n, (∑ i, ∑' x, B n i x) ≤ (8 * (n : ℝ) + 1) ^ 4 * K)
    (hf : ∀ i x, |F i x| ≤ ∑' n, W n * B n i x) :
    (∀ i, Summable (F i)) ∧
    (∑ i, ∑' x, |F i x|) ≤ (∑' n, W n * (8 * (n : ℝ) + 1) ^ 4) * K := by
  let b : ℕ → Fin m × X → ℝ := fun n p => B n p.1 p.2
  have hb0 (n : ℕ) : ∀ p, 0 ≤ b n p :=
    fun p => hb n p.1 p.2
  have hbs (n : ℕ) : Summable (b n) := by
    refine (summable_prod_of_nonneg (hb0 n)).mpr ⟨?_, ?_⟩
    · exact ht n
    · exact (hasSum_fintype _).summable
  have hb_sum (n : ℕ) :
      (∑' p, b n p) = ∑ i, ∑' x, B n i x := by
    rw [(hbs n).tsum_prod, tsum_fintype]
  let G : ℕ × (Fin m × X) → ℝ := fun p => W p.1 * b p.1 p.2
  have hG0 : ∀ p, 0 ≤ G p :=
    fun p => mul_nonneg (hw p.1) (hb0 p.1 p.2)
  have hrow (n : ℕ) :
      HasSum (fun p : Fin m × X => G (n, p)) (W n * (∑' p, b n p)) :=
    (hbs n).hasSum.mul_left (W n)
  let S : ℕ → ℝ := fun n => ∑' p : Fin m × X, G (n, p)
  have hS0 : ∀ n, 0 ≤ S n :=
    fun n => tsum_nonneg (fun p => hG0 (n, p))
  have hS_le (n : ℕ) :
      S n ≤ W n * (8 * (n : ℝ) + 1) ^ 4 * K := by
    calc
      S n = W n * (∑' p, b n p) := (hrow n).tsum_eq
      _ = W n * (∑ i, ∑' x, B n i x) := by rw [hb_sum n]
      _ ≤ W n * ((8 * (n : ℝ) + 1) ^ 4 * K) :=
        mul_le_mul_of_nonneg_left (hm n) (hw n)
      _ = W n * (8 * (n : ℝ) + 1) ^ 4 * K :=
        (mul_assoc _ _ _).symm
  have hmajor := hs.hasSum.mul_right K
  have hS : Summable S :=
    Summable.of_nonneg_of_le hS0 hS_le hmajor.summable
  have hG : Summable G := by
    refine (summable_prod_of_nonneg hG0).mpr ⟨?_, hS⟩
    exact fun n => (hrow n).summable
  let e := Equiv.prodComm (Fin m × X) ℕ
  let H : (Fin m × X) × ℕ → ℝ := G ∘ e
  have hH : Summable H :=
    hG.comp_injective e.injective
  have hH0 : ∀ p, 0 ≤ H p :=
    fun p => hG0 (e p)
  let D : Fin m × X → ℝ := fun p => ∑' n : ℕ, H (p, n)
  have hD : Summable D :=
    ((summable_prod_of_nonneg hH0).mp hH).2
  have hD0 : ∀ p, 0 ≤ D p :=
    fun p => tsum_nonneg (fun n => hH0 (p, n))
  have hDi : ∀ i : Fin m, Summable (fun x : X => D (i, x)) :=
    ((summable_prod_of_nonneg hD0).mp hD).1
  have hFD (i : Fin m) (x : X) : |F i x| ≤ D (i, x) :=
    hf i x
  have hAbs (i : Fin m) : Summable (fun x => |F i x|) :=
    Summable.of_nonneg_of_le (fun x => abs_nonneg (F i x)) (hFD i) (hDi i)
  refine ⟨?_, ?_⟩
  · intro i
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using hAbs i
  · calc
      (∑ i, ∑' x, |F i x|) ≤ ∑ i, ∑' x, D (i, x) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact (hAbs i).tsum_le_tsum (hFD i) (hDi i)
      _ = ∑' p, D p := by
        rw [hD.tsum_prod, tsum_fintype]
      _ = ∑' p, H p := hH.tsum_prod.symm
      _ = ∑' p, G p := e.tsum_eq G
      _ = ∑' n, S n := hG.tsum_prod
      _ ≤ ∑' n : ℕ, W n * (8 * (n : ℝ) + 1) ^ 4 * K :=
        hS.tsum_le_tsum hS_le hmajor.summable
      _ = (∑' n, W n * (8 * (n : ℝ) + 1) ^ 4) * K :=
        hmajor.tsum_eq

end FourierGaps
