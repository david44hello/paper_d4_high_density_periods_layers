-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.MomentSplit
public import FourierGaps.MomentSeries
public import FourierGaps.MomentGrowth
public import FourierGaps.AverageBounds
public import FourierGaps.AffineEvaluation
public import FourierGaps.StationaryEvaluation

/-!
# The lower bound on a limiting strain field
Version 1.00. Separate the invariant part and approximate the remaining observations
by stationary fields. The summability estimate is uniform along this approximation.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Classical InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def energyForm (T : ℝ) (V : Field4 L H) :=
  strainForm T V (observeD plusEnd minusEnd V)

theorem sum_split {T : ℝ} (ht : T₀ ≤ T) {B : ℝ} {m : ℕ} (hb : 0 < B)
    {V U : Field4 L H} {W : ℕ → Field4 L H}
    (hs : Summable (strainTerm T U))
    (hv : Summable (strainTerm T V))
    (hw : ∀ n, PolynomialData (reflected (W n)) (longSq (W n)) B m)
    (hd : Tendsto (fun n => observeD plusEnd minusEnd (W n)) atTop
      (𝓝 (observeD plusEnd minusEnd V - observeD plusEnd minusEnd U)))
    (hl : ∀ v, Tendsto (fun n => longSq (W n) v) atTop (𝓝 (longSq V v - longSq U v)))
    (hm : ∀ u v, Tendsto (fun n => doubleSq (W n) u v) atTop
      (𝓝 (doubleSq V u v - doubleSq U u v))) :
    Tendsto (fun n => energyForm T (W n)) atTop (𝓝 (energyForm T V - energyForm T U)) := by
  have h := weighted_limit ht hb.le
    (f := fun n => reflected (W n)) (g := fun n => longSq (W n)) hw
    (p := fun v => reflected V v - reflected U v)
    (q := fun v => longSq V v - longSq U v) (reflected_limit hm) hl
  have he (v : L) :
      weightedData T (fun v => reflected V v - reflected U v)
        (fun v => longSq V v - longSq U v) v = strainTerm T V v - strainTerm T U v := by
    unfold weightedData strainTerm
    ring
  rw [tsum_congr he, hv.tsum_sub hs] at h
  have hfull := h.sub ((hd.div_const 24).const_mul (pStar T))
  unfold energyForm strainForm
  rw [sub_sub_sub_comm, ← mul_sub, ← sub_div]
  exact hfull

theorem strain_field_estimate :
    ∃ c : ℝ, 0 < c ∧ ∀ T ≥ T₀, ∀ {H : Type} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H]
      (S : L → H ≃ₗᵢ[ℝ] H) (V : Field4 L H),
      (∀ x y u, S (x + y) u = S x (S y u)) → V 0 = 0 →
      SecondCovariant S V → LongCovariant S V → CellCovariant plusEnd minusEnd S V →
      (∀ n, RootSymmetry (stationarize (avgBall n) V)) →
      ∀ (C : ℝ) (k : ℕ), 0 < C → FieldBound V C k →
        c * longRoots V ≤ energyForm T V := by
  obtain ⟨a, ha, hstat⟩ := stationary_evaluation
  obtain ⟨b, hb, hadd⟩ := additive_evaluation
  let c := min a b
  refine ⟨c, lt_min ha hb, ?_⟩
  intro T ht H _ _ _ S V hS hz h₂ h₁ hc hsym C k hC hV
  obtain ⟨U, W, hW, hu, hs, hl, ho⟩ := observation_split S hS V hz h₂ h₁
  obtain ⟨huSum, haU⟩ := hadd T ht U hu
  obtain ⟨B, m, hB, hg⟩ := term_growth C k hC
  have hvSum : Summable (strainTerm T V) :=
    weighted_summable (f := reflected V) (g := longSq V) (m := m) hB.le (hg V hV) ht
  obtain ⟨D, l, hD, hg'⟩ := split_term_growth C k hC
  have hw (n : ℕ) : PolynomialData (reflected (W n)) (longSq (W n)) D l := by
    rw [hW]
    exact hg' V _ hV (h₁.average_le n) (h₂.average_le n)
  have hlong := longSq_split h₁ hl ho
  have he := sum_split ht hD huSum hvSum hw (observeD_split hc hl ho)
    hlong (doubleSq_split h₂ hl ho)
  have hr : Tendsto (fun n => longRoots (W n)) atTop (𝓝 (longRoots V - longRoots U)) := by
    unfold longRoots
    rw [← Finset.sum_sub_distrib]
    exact tendsto_finsetSum roots4 fun v _ => hlong v
  have hnonneg (F : Field4 L H) : 0 ≤ longRoots F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrem : c * (longRoots V - longRoots U) ≤ energyForm T V - energyForm T U := by
    apply le_of_tendsto_of_tendsto (hr.const_mul c) he
    filter_upwards with n
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hnonneg (W n))).trans
      (hstat T ht _ (hs n) (by rw [hW]; exact hsym n))
  have hua : c * longRoots U ≤ energyForm T U :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (hnonneg U)).trans haU
  linarith

end FourierGaps
