-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Slices

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open Filter
open scoped SchwartzMap Topology Classical

private theorem lineWeight_int_summable :
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) := by
  have hp : Summable (fun n : ℕ => 1 / (n : ℝ) ^ ((2 : ℕ) : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
    simpa only [Real.rpow_natCast] using hp
  have hshift : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)).mpr hs
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    refine (summable_nat_add_iff 1
      (f := fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹)).mp ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hshift
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_add_of_nonneg_left zero_le_one)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp [sq]⟩

private theorem lineWeight_le (u v : ℝ) (huv : |u - v| ≤ 1) :
    (1 + u ^ 2)⁻¹ ≤ 3 * (1 + v ^ 2)⁻¹ := by
  have hd : (u - v) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg (u - v)) huv 2
  rw [← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hd, sq_nonneg (2 * u - v), sq_nonneg u]

theorem LineTB.weights {ι : Type} {p : ι → ℝ} (h : LineTB p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, Summable (fun i => (1 + (p i - x)^2)⁻¹) ∧
      (∑' i, (1 + (p i - x)^2)⁻¹) ≤ C := by
  obtain ⟨N, hN⟩ := h
  let q : ℤ → ℝ := fun k => (N : ℝ) * (3 * (1 + (k : ℝ) ^ 2)⁻¹)
  have hq : Summable q :=
    (lineWeight_int_summable.mul_left 3).mul_left (N : ℝ)
  have hq0 (k : ℤ) : 0 ≤ q k := by
    unfold q
    positivity
  let M : ℝ := ∑' k : ℤ, q k
  have hM : 0 ≤ M := tsum_nonneg hq0
  refine ⟨M + 1, add_pos_of_nonneg_of_pos hM zero_lt_one, ?_⟩
  intro x
  let f : ι → ℝ := fun i => (1 + (p i - x) ^ 2)⁻¹
  let b : ι → ℤ := fun i => ⌊p i - x⌋
  have hfiber (k : ℤ) (t : Finset ι) (ht : ∀ i ∈ t, b i = k) :
      (∑ i ∈ t, f i) ≤ q k := by
    have hnear (i : ι) (hi : i ∈ t) :
        |p i - x - (k : ℝ)| ≤ 1 := by
      rw [← ht i hi]
      change |p i - x - (⌊p i - x⌋ : ℝ)| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (p i - x)))]
      linarith only [Int.lt_floor_add_one (p i - x)]
    obtain ⟨u, hu, hcover⟩ := hN (x + (k : ℝ))
    have hsub : t ⊆ u := by
      intro i hi
      apply hcover i
      rw [sub_add_eq_sub_sub]
      exact hnear i hi
    have hcard : (t.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans hu
    calc
      (∑ i ∈ t, f i) ≤ ∑ _i ∈ t, 3 * (1 + (k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun i hi =>
          lineWeight_le (p i - x) (k : ℝ) (hnear i hi)
      _ = (t.card : ℝ) * (3 * (1 + (k : ℝ) ^ 2)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q k := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hbound (s : Finset ι) : (∑ i ∈ s, f i) ≤ M := by
    have hmaps : ∀ i ∈ s, b i ∈ s.image b :=
      fun i hi => Finset.mem_image_of_mem b hi
    calc
      (∑ i ∈ s, f i) =
          ∑ k ∈ s.image b, ∑ i ∈ s.filter (fun i => b i = k), f i := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := b) hmaps]
      _ ≤ ∑ k ∈ s.image b, q k := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine hfiber k (s.filter (fun i => b i = k)) ?_
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      _ ≤ M := hq.sum_le_tsum (s.image b) (fun k _ => hq0 k)
  have hf0 (i : ι) : 0 ≤ f i := by
    unfold f
    positivity
  have hf : Summable f := summable_of_sum_le hf0 (c := M) hbound
  refine ⟨hf, ?_⟩
  have hlim : Tendsto (fun s : Finset ι => ∑ i ∈ s, f i)
      atTop (𝓝 (∑' i, f i)) := hf.hasSum
  have htotal : (∑' i, f i) ≤ M :=
    le_of_tendsto hlim (Eventually.of_forall hbound)
  exact htotal.trans (le_add_of_nonneg_right zero_le_one)

theorem LineTB.test {ι : Type} {p : ι → ℝ} (h : LineTB p) (φ : 𝓢(ℝ, ℂ)) :
    Summable (fun i => ‖φ (p i)‖) := by
  obtain ⟨_, _, hw⟩ := h.weights
  have hs : Summable (fun i => (1 + (p i) ^ 2)⁻¹) := by
    simpa only [sub_zero] using (hw 0).1
  let B : ℝ := (2 : ℝ) ^ 2 *
    ((Finset.Iic (2, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) φ
  have hdec (t : ℝ) : (1 + ‖t‖) ^ 2 * ‖φ t‖ ≤ B := by
    unfold B
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0)
        le_rfl le_rfl φ t)
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _)
    (fun i => ?_) (hs.mul_left B)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ (hdec (p i))
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (φ (p i)))
  rw [Real.norm_eq_abs]
  nlinarith only [sq_abs (p i), abs_nonneg (p i)]

end FourierGaps
