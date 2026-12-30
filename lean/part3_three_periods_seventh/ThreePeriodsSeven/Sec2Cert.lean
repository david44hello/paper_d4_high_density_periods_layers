-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Sec2Sampling
public import ThreePeriodsSeven.Sec2Superbase
public import ThreePeriodsSeven.Sec2CertSound
public import ThreePeriodsSeven.Cert.Range0
public import ThreePeriodsSeven.Cert.Range1
public import ThreePeriodsSeven.Cert.Range2
public import ThreePeriodsSeven.Cert.Range3
public import ThreePeriodsSeven.Cert.Range4
public import ThreePeriodsSeven.Cert.Range5
public import FourierGaps.HermiteThree

/-!
# Section 2: Proof of Equation (1) `‖x‖² < 1 - (u/2 - 1/2)²` for `√6 ≤ u ≤ √7`
Version 1.00. Combines the 3D Hermite bound (`√6 ≤ u ≤ 5/2`), the obtuse superbase
reduction (`Sec2Superbase`), variable-width sampling (`Sec2Sampling`), and the
six pure-Nat kernel certificates (`Cert.Range0..5`) via `checkCert_sound`.
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps Real CertCore
open scoped InnerProductSpace Matrix Classical

/-- Three-dimensional Hermite bounds for a shortest nonzero horizontal reciprocal vector `x`. -/
theorem hermite_three_bounds {v : E4} {b : Frame} {u : ℝ}
    (hu6 : 6 ≤ u ^ 2) (hu0 : 0 < u)
    (hn : NormalFrame v b) (hv : covol b = 2 * u)
    {x : E4} (_hx : x ∈ spectrum3 v b) (hm : MinLength (spectrum3 v b) ‖x‖) :
    ‖x‖ ^ 6 ≤ 1 / (2 * u ^ 2) ∧
    ‖x‖ ^ 2 < 7 / 16 ∧
    (u ≤ 5 / 2 → ‖x‖ ^ 2 < 1 - (u / 2 - 1 / 2) ^ 2) ∧
    (5 / 2 ≤ u → ‖x‖ ^ 2 < 431 / 1000) := by
  obtain ⟨hr_norm, hr_vol, hr_range, _⟩ := reciprocal_frame hn
  have hm_rec : MinLength (Set.range (shift (reciprocal v b))) ‖x‖ := hr_range ▸ hm
  have h6 := hermite_three hr_norm.2.1 hm_rec
  rw [hr_vol, hv] at h6
  have h6' : ‖x‖ ^ 6 ≤ 1 / (2 * u ^ 2) := by
    have hinv : 2 * ((2 * u)⁻¹) ^ 2 = 1 / (2 * u ^ 2) := by field_simp
    linarith only [h6, hinv]
  have h12 : ‖x‖ ^ 6 ≤ 1 / 12 := by
    have : 1 / (2 * u ^ 2) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hu6]
    exact h6'.trans this
  have hlt716 : ‖x‖ ^ 2 < 7 / 16 := by
    by_contra! hge
    have hpow : (7 / 16 : ℝ) ^ 3 ≤ (‖x‖ ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    have hcube : (‖x‖ ^ 2) ^ 3 = ‖x‖ ^ 6 := by ring
    linarith only [h12, hpow, hcube]
  refine ⟨h6', hlt716, ?_, ?_⟩
  · intro hu5
    have h1 : (u / 2 - 1 / 2) ^ 2 ≤ (5 / 4 - 1 / 2 : ℝ) ^ 2 := by
      have hnn : 0 ≤ u / 2 - 1 / 2 := by nlinarith only [hu6, hu0]
      nlinarith only [hu5, hnn]
    linarith only [hlt716, h1]
  · intro hu5
    have hu25 : (25 / 4 : ℝ) ≤ u ^ 2 := by nlinarith only [hu5]
    have h25 : ‖x‖ ^ 6 ≤ 2 / 25 := by
      have : 1 / (2 * u ^ 2) ≤ 2 / 25 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hu25]
      exact h6'.trans this
    by_contra! hge
    have hpow : (431 / 1000 : ℝ) ^ 3 ≤ (‖x‖ ^ 2) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    have hcube : (‖x‖ ^ 2) ^ 3 = ‖x‖ ^ 6 := by ring
    linarith only [h25, hpow, hcube]

private lemma ndiffSq_cast (a b : Nat) :
    (ndiffSq a b : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold ndiffSq
  split_ifs with h
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    change (((b - a) * (b - a) : Nat) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2
    rw [Nat.cast_mul, Nat.cast_sub hle]; ring
  · have hgt : b < a := Nat.lt_of_not_ge fun hle => by simp [Nat.ble_eq_true_of_le hle] at h
    change (((a - b) * (a - b) : Nat) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2
    rw [Nat.cast_mul, Nat.cast_sub hgt.le]; ring

private def labInt (a : Nat) : Fin 4 → ℤ :=
  let (c0, c1, c2) := labCoord a
  fun i => match i with
    | 0 => (c0 : ℤ) - 1
    | 1 => (c1 : ℤ) - 1
    | 2 => (c2 : ℤ) - 1
    | 3 => 0

private def labVec (w : Fin 4 → E4) (a : Nat) : E4 :=
  ∑ i : Fin 4, (labInt a i : ℝ) • w i

private lemma labVec_mem (w : Fin 4 → E4) (a : Nat) :
    labVec w a ∈ Set.range (shift (fun i : Fin 3 => w (Fin.castSucc i))) := by
  refine ⟨fun i => labInt a (Fin.castSucc i), ?_⟩
  simp only [labVec, shift, Fin.sum_univ_four, Fin.sum_univ_three, labInt,
    Int.cast_zero, zero_smul, add_zero]
  rfl

private lemma labVec_ne_of_ne {w : Fin 4 → E4}
    (hi : LinearIndependent ℝ (fun i : Fin 3 => w (Fin.castSucc i)))
    {a b : Nat} (ha : a < 15) (hb : b < 15) (hne : a ≠ b) :
    labVec w a ≠ labVec w b := by
  intro heq
  have hinj := PeriodOrbits.shift_injective (fun i : Fin 3 => w (Fin.castSucc i)) hi
  have h1 : shift (fun i : Fin 3 => w (Fin.castSucc i)) (fun i => labInt a (Fin.castSucc i)) =
      labVec w a := by
    simp only [labVec, shift, Fin.sum_univ_four, Fin.sum_univ_three, labInt,
      Int.cast_zero, zero_smul, add_zero]; rfl
  have h2 : shift (fun i : Fin 3 => w (Fin.castSucc i)) (fun i => labInt b (Fin.castSucc i)) =
      labVec w b := by
    simp only [labVec, shift, Fin.sum_univ_four, Fin.sum_univ_three, labInt,
      Int.cast_zero, zero_smul, add_zero]; rfl
  have hcoords := hinj (h1.trans (heq.trans h2.symm))
  rcases hca : labCoord a with ⟨a0, a1, a2⟩
  rcases hcb : labCoord b with ⟨b0, b1, b2⟩
  have hcs0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
  have hcs1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have hcs2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  have hc0 : a0 = b0 := by
    have h0 := congrFun hcoords 0
    simp only [labInt, hca, hcb, hcs0] at h0; omega
  have hc1 : a1 = b1 := by
    have h1' := congrFun hcoords 1
    simp only [labInt, hca, hcb, hcs1] at h1'; omega
  have hc2 : a2 = b2 := by
    have h2' := congrFun hcoords 2
    simp only [labInt, hca, hcb, hcs2] at h2'; omega
  have hpair : labCoord a = labCoord b := by rw [hca, hcb, hc0, hc1, hc2]
  have : ∀ x y : Fin 15, labCoord x.1 = labCoord y.1 → x = y := by decide
  exact hne (congrArg Fin.val (this ⟨a, ha⟩ ⟨b, hb⟩ hpair))

private lemma labVec_sub_norm_sq (w : Fin 4 → E4) (hsum : w 0 + w 1 + w 2 + w 3 = 0)
    (a b : Nat) :
    ‖labVec w a - labVec w b‖ ^ 2 =
      pairDistReal a b (fun e => match e with
        | 0 => -⟪w 0, w 1⟫_ℝ | 1 => -⟪w 0, w 2⟫_ℝ | 2 => -⟪w 0, w 3⟫_ℝ
        | 3 => -⟪w 1, w 2⟫_ℝ | 4 => -⟪w 1, w 3⟫_ℝ | 5 => -⟪w 2, w 3⟫_ℝ) := by
  have hsub : labVec w a - labVec w b =
      ∑ i : Fin 4, ((labInt a i - labInt b i : ℤ) : ℝ) • w i := by
    simp only [labVec, Int.cast_sub, sub_smul, Finset.sum_sub_distrib]
  rw [hsub, norm_sq_eq_formReal w hsum (fun i => labInt a i - labInt b i)]
  simp only [formReal, pairDistReal, pairCost, ndiffSq_cast, labInt]
  push_cast
  ring

private lemma cut_eq_labVec (w : Fin 4 → E4) (hsum : w 0 + w 1 + w 2 + w 3 = 0)
    (j : Nat) (hj1 : 1 ≤ j) (hj7 : j ≤ 7) :
    cutReal j (fun e => match e with
        | 0 => -⟪w 0, w 1⟫_ℝ | 1 => -⟪w 0, w 2⟫_ℝ | 2 => -⟪w 0, w 3⟫_ℝ
        | 3 => -⟪w 1, w 2⟫_ℝ | 4 => -⟪w 1, w 3⟫_ℝ | 5 => -⟪w 2, w 3⟫_ℝ) =
      ‖labVec w j‖ ^ 2 := by
  have h0 : labVec w 0 = 0 := by
    simp [labVec, labInt, labCoord, Fin.sum_univ_four]
  have hsq := labVec_sub_norm_sq w hsum j 0
  rw [h0, sub_zero] at hsq
  rw [hsq]
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cutReal, pairDistReal, pairCost, labCoord, ndiffSq]

private lemma fin4_cases' {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i <;> assumption

private lemma fin6_cases' {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro i; fin_cases i <;> assumption

/-- Permute a 4-vector superbase by any bijection `σ : Equiv.Perm (Fin 4)` while preserving
zero sum, lattice generation, and covolume. -/
private lemma superbase_perm {b : Frame} (w : Fin 4 → E4)
    (hsum : w 0 + w 1 + w 2 + w 3 = 0)
    (hsame : LayerFrame.Same b (fun i : Fin 3 => w (Fin.castSucc i)))
    (σ : Equiv.Perm (Fin 4)) :
    let w' : Fin 4 → E4 := fun i => w (σ i)
    w' 0 + w' 1 + w' 2 + w' 3 = 0 ∧
    LayerFrame.Same b (fun i : Fin 3 => w' (Fin.castSucc i)) := by
  intro w'
  have hsum' : w' 0 + w' 1 + w' 2 + w' 3 = 0 := by
    have h1 : ∑ i : Fin 4, w' i = ∑ i : Fin 4, w i := Equiv.sum_comp σ w
    simp only [Fin.sum_univ_four] at h1
    rw [h1, hsum]
  have hw_mem : ∀ m : Fin 4, w m ∈ Set.range (shift (fun i : Fin 3 => w (Fin.castSucc i))) := by
    intro m; fin_cases m
    · exact LayerFrame.mem _ 0
    · exact LayerFrame.mem _ 1
    · exact LayerFrame.mem _ 2
    · have h3 : w 3 = -(w 0 + w 1 + w 2) := eq_neg_of_add_eq_zero_right hsum
      change w 3 ∈ _; rw [h3]; exact ⟨fun _ => -1, by simp [shift, Fin.sum_univ_three, add_assoc]⟩
  have hw'_mem : ∀ m : Fin 4, w' m ∈ Set.range (shift (fun i : Fin 3 => w' (Fin.castSucc i))) := by
    intro m; fin_cases m
    · exact LayerFrame.mem _ 0
    · exact LayerFrame.mem _ 1
    · exact LayerFrame.mem _ 2
    · have h3 : w' 3 = -(w' 0 + w' 1 + w' 2) := eq_neg_of_add_eq_zero_right hsum'
      change w' 3 ∈ _; rw [h3]; exact ⟨fun _ => -1, by simp [shift, Fin.sum_univ_three, add_assoc]⟩
  have hrange : Set.range (shift (fun i : Fin 3 => w' (Fin.castSucc i))) = Set.range (shift b) := by
    rw [← hsame.2]
    apply Set.Subset.antisymm
    · rintro _ ⟨m, rfl⟩
      rw [shift, Fin.sum_univ_three]
      obtain ⟨n0, hn0⟩ := hw_mem (σ 0); obtain ⟨n1, hn1⟩ := hw_mem (σ 1); obtain ⟨n2, hn2⟩ := hw_mem (σ 2)
      refine ⟨fun t => m 0 * n0 t + m 1 * n1 t + m 2 * n2 t, ?_⟩
      simp only [shift] at hn0 hn1 hn2 ⊢
      simp only [Int.cast_add, Int.cast_mul, add_smul, mul_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, hn0, hn1, hn2]
      rfl
    · rintro _ ⟨m, rfl⟩
      rw [shift, Fin.sum_univ_three]
      obtain ⟨n0, hn0⟩ := hw'_mem (σ.symm 0); obtain ⟨n1, hn1⟩ := hw'_mem (σ.symm 1); obtain ⟨n2, hn2⟩ := hw'_mem (σ.symm 2)
      simp only [w', Equiv.apply_symm_apply] at hn0 hn1 hn2
      refine ⟨fun t => m 0 * n0 t + m 1 * n1 t + m 2 * n2 t, ?_⟩
      simp only [shift, w'] at hn0 hn1 hn2 ⊢
      simp only [Int.cast_add, Int.cast_mul, add_smul, mul_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, hn0, hn1, hn2]
      rfl
  have hdet_eq : detReal (fun e => match e with
      | 0 => -⟪w' 0, w' 1⟫_ℝ | 1 => -⟪w' 0, w' 2⟫_ℝ | 2 => -⟪w' 0, w' 3⟫_ℝ
      | 3 => -⟪w' 1, w' 2⟫_ℝ | 4 => -⟪w' 1, w' 3⟫_ℝ | 5 => -⟪w' 2, w' 3⟫_ℝ) =
      detReal (fun e => match e with
      | 0 => -⟪w 0, w 1⟫_ℝ | 1 => -⟪w 0, w 2⟫_ℝ | 2 => -⟪w 0, w 3⟫_ℝ
      | 3 => -⟪w 1, w 2⟫_ℝ | 4 => -⟪w 1, w 3⟫_ℝ | 5 => -⟪w 2, w 3⟫_ℝ) := by
    have hswap : ∀ (a b : Fin 4) (u : Fin 4 → E4),
        detReal (fun e => match e with
          | 0 => -⟪u (Equiv.swap a b 0), u (Equiv.swap a b 1)⟫_ℝ
          | 1 => -⟪u (Equiv.swap a b 0), u (Equiv.swap a b 2)⟫_ℝ
          | 2 => -⟪u (Equiv.swap a b 0), u (Equiv.swap a b 3)⟫_ℝ
          | 3 => -⟪u (Equiv.swap a b 1), u (Equiv.swap a b 2)⟫_ℝ
          | 4 => -⟪u (Equiv.swap a b 1), u (Equiv.swap a b 3)⟫_ℝ
          | 5 => -⟪u (Equiv.swap a b 2), u (Equiv.swap a b 3)⟫_ℝ) =
        detReal (fun e => match e with
          | 0 => -⟪u 0, u 1⟫_ℝ | 1 => -⟪u 0, u 2⟫_ℝ | 2 => -⟪u 0, u 3⟫_ℝ
          | 3 => -⟪u 1, u 2⟫_ℝ | 4 => -⟪u 1, u 3⟫_ℝ | 5 => -⟪u 2, u 3⟫_ℝ) := by
      intro a b u
      have u10 : ⟪u 1, u 0⟫_ℝ = ⟪u 0, u 1⟫_ℝ := real_inner_comm (u 0) (u 1)
      have u20 : ⟪u 2, u 0⟫_ℝ = ⟪u 0, u 2⟫_ℝ := real_inner_comm (u 0) (u 2)
      have u30 : ⟪u 3, u 0⟫_ℝ = ⟪u 0, u 3⟫_ℝ := real_inner_comm (u 0) (u 3)
      have u21 : ⟪u 2, u 1⟫_ℝ = ⟪u 1, u 2⟫_ℝ := real_inner_comm (u 1) (u 2)
      have u31 : ⟪u 3, u 1⟫_ℝ = ⟪u 1, u 3⟫_ℝ := real_inner_comm (u 1) (u 3)
      have u32 : ⟪u 3, u 2⟫_ℝ = ⟪u 2, u 3⟫_ℝ := real_inner_comm (u 2) (u 3)
      revert a b
      refine fin4_cases' ?_ ?_ ?_ ?_ <;> refine fin4_cases' ?_ ?_ ?_ ?_ <;>
        (apply sub_eq_zero.mp; simp only [Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          detReal, u10, u20, u30, u21, u31, u32]; ring)
    suffices hgen : ∀ (τ : Equiv.Perm (Fin 4)) (u : Fin 4 → E4),
        detReal (fun e => match e with
          | 0 => -⟪u (τ 0), u (τ 1)⟫_ℝ | 1 => -⟪u (τ 0), u (τ 2)⟫_ℝ | 2 => -⟪u (τ 0), u (τ 3)⟫_ℝ
          | 3 => -⟪u (τ 1), u (τ 2)⟫_ℝ | 4 => -⟪u (τ 1), u (τ 3)⟫_ℝ | 5 => -⟪u (τ 2), u (τ 3)⟫_ℝ) =
        detReal (fun e => match e with
          | 0 => -⟪u 0, u 1⟫_ℝ | 1 => -⟪u 0, u 2⟫_ℝ | 2 => -⟪u 0, u 3⟫_ℝ
          | 3 => -⟪u 1, u 2⟫_ℝ | 4 => -⟪u 1, u 3⟫_ℝ | 5 => -⟪u 2, u 3⟫_ℝ) by
      exact hgen σ w
    intro τ
    refine Equiv.Perm.swap_induction_on τ (fun u => rfl) (fun f a b _ ih u => ?_)
    have hstep := hswap a b (fun i => u (f i))
    simpa only [Equiv.Perm.coe_mul, Function.comp_apply] using (ih (fun i => u (Equiv.swap a b i))).trans (hswap a b u)
  have hcovol' : covol (fun i : Fin 3 => w' (Fin.castSucc i)) = covol b := by
    rw [← hsame.1, covol, covol]
    congr 1
    rw [gram_det_eq_detReal w' hsum', gram_det_eq_detReal w hsum]
    exact hdet_eq
  exact ⟨hsum', hcovol', hrange⟩

private def permMax : Fin 6 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 1 3
  | 3 => Equiv.swap 0 2
  | 4 => Equiv.swap 0 3
  | 5 => Equiv.swap 0 2 * Equiv.swap 1 3

/-- Relabel an obtuse superbase so `x 0` is maximal among all 6 edges and `x 1` is maximal
among `{x 1, x 2, x 3, x 4}`. -/
private lemma exists_ordered_obtuse_superbase {b : Frame} (hi : LinearIndependent ℝ b)
    {r₀ : ℝ} (hm : MinLength (Set.range (shift b)) r₀) :
    ∃ w : Fin 4 → E4,
      w 0 + w 1 + w 2 + w 3 = 0 ∧
      LayerFrame.Same b (fun i : Fin 3 => w (Fin.castSucc i)) ∧
      let x : Fin 6 → ℝ := fun e => match e with
        | 0 => -⟪w 0, w 1⟫_ℝ | 1 => -⟪w 0, w 2⟫_ℝ | 2 => -⟪w 0, w 3⟫_ℝ
        | 3 => -⟪w 1, w 2⟫_ℝ | 4 => -⟪w 1, w 3⟫_ℝ | 5 => -⟪w 2, w 3⟫_ℝ
      (∀ e : Fin 6, 0 ≤ x e) ∧
      x 1 ≤ x 0 ∧ x 2 ≤ x 1 ∧ x 3 ≤ x 1 ∧ x 4 ≤ x 1 ∧ x 5 ≤ x 0 := by
  obtain ⟨w0, hsum0, hsame0, hobt0⟩ := exists_obtuse_superbase b hi hm
  let pairVal (u : Fin 4 → E4) (e : Fin 6) : ℝ := match e with
    | 0 => -⟪u 0, u 1⟫_ℝ | 1 => -⟪u 0, u 2⟫_ℝ | 2 => -⟪u 0, u 3⟫_ℝ
    | 3 => -⟪u 1, u 2⟫_ℝ | 4 => -⟪u 1, u 3⟫_ℝ | 5 => -⟪u 2, u 3⟫_ℝ
  -- Step 1: maximize `pairVal w0 e` over `e : Fin 6`, permute max edge to `(0, 1)`.
  obtain ⟨eMax, _, heMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6)) (pairVal w0) Finset.univ_nonempty
  obtain ⟨hsum1, hsame1⟩ := superbase_perm w0 hsum0 hsame0 (permMax eMax)
  let w1 : Fin 4 → E4 := fun i => w0 (permMax eMax i)
  have hobt1 : ∀ i j : Fin 4, i ≠ j → ⟪w1 i, w1 j⟫_ℝ ≤ 0 := fun i j hij =>
    hobt0 (permMax eMax i) (permMax eMax j) (fun h => hij ((permMax eMax).injective h))
  have hmax1 : ∀ e : Fin 6, pairVal w1 e ≤ pairVal w1 0 := by
    have h0 : ∀ em : Fin 6, pairVal (fun i => w0 (permMax em i)) 0 = pairVal w0 em := by
      refine fin6_cases' ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [permMax, pairVal, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
          Function.comp_apply, Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          real_inner_comm (w0 2) (w0 1), real_inner_comm (w0 3) (w0 1)]
    have hmem : ∀ (em e : Fin 6), ∃ e0 : Fin 6, pairVal (fun i => w0 (permMax em i)) e = pairVal w0 e0 := by
      have hpair : ∀ (a b : Fin 4), a ≠ b → ∃ e0 : Fin 6, -⟪w0 a, w0 b⟫_ℝ = pairVal w0 e0 := by
        refine fin4_cases' ?_ ?_ ?_ ?_ <;> refine fin4_cases' ?_ ?_ ?_ ?_ <;> intro hab
        · exact absurd rfl hab
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨0, by simp [pairVal, real_inner_comm (w0 0) (w0 1)]⟩
        · exact absurd rfl hab
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨1, by simp [pairVal, real_inner_comm (w0 0) (w0 2)]⟩
        · exact ⟨3, by simp [pairVal, real_inner_comm (w0 1) (w0 2)]⟩
        · exact absurd rfl hab
        · exact ⟨5, rfl⟩
        · exact ⟨2, by simp [pairVal, real_inner_comm (w0 0) (w0 3)]⟩
        · exact ⟨4, by simp [pairVal, real_inner_comm (w0 1) (w0 3)]⟩
        · exact ⟨5, by simp [pairVal, real_inner_comm (w0 2) (w0 3)]⟩
        · exact absurd rfl hab
      intro em e
      fin_cases e
      · exact hpair _ _ (fun h => by have := (permMax em).injective h; contradiction)
      · exact hpair _ _ (fun h => by have := (permMax em).injective h; contradiction)
      · exact hpair _ _ (fun h => by have := (permMax em).injective h; contradiction)
      · exact hpair _ _ (fun h => by have := (permMax em).injective h; contradiction)
      · exact hpair _ _ (fun h => by have := (permMax em).injective h; contradiction)
      · exact hpair _ _ (fun h => by have := (permMax em).injective h; contradiction)
    intro e
    change pairVal (fun i => w0 (permMax eMax i)) e ≤ pairVal (fun i => w0 (permMax eMax i)) 0
    rw [h0 eMax]
    obtain ⟨e0, he0⟩ := hmem eMax e
    rw [he0]; exact heMax e0 (Finset.mem_univ _)
  -- Step 2: among `{1, 2, 3, 4}`, move the max to `1` while fixing `{0, 1}` as a pair!
  let inc : Finset (Fin 6) := {1, 2, 3, 4}
  obtain ⟨eInc, heInc_mem, heInc⟩ := Finset.exists_max_image inc (pairVal w1) (by decide)
  let σ2 : Equiv.Perm (Fin 4) := match eInc with
    | 1 => 1
    | 2 => Equiv.swap 2 3
    | 3 => Equiv.swap 0 1
    | 4 => Equiv.swap 0 1 * Equiv.swap 2 3
    | _ => 1
  obtain ⟨hsum2, hsame2⟩ := superbase_perm w1 hsum1 hsame1 σ2
  let w2 : Fin 4 → E4 := fun i => w1 (σ2 i)
  have hobt2 : ∀ i j : Fin 4, i ≠ j → ⟪w2 i, w2 j⟫_ℝ ≤ 0 := fun i j hij =>
    hobt1 (σ2 i) (σ2 j) (fun h => hij (σ2.injective h))
  have h14 : eInc = 1 ∨ eInc = 2 ∨ eInc = 3 ∨ eInc = 4 := by
    simpa [inc] using heInc_mem
  have hm_1 : pairVal w1 1 ≤ pairVal w1 0 := hmax1 1
  have hm_2 : pairVal w1 2 ≤ pairVal w1 0 := hmax1 2
  have hm_3 : pairVal w1 3 ≤ pairVal w1 0 := hmax1 3
  have hm_4 : pairVal w1 4 ≤ pairVal w1 0 := hmax1 4
  have hm_5 : pairVal w1 5 ≤ pairVal w1 0 := hmax1 5
  have hi_1 : pairVal w1 1 ≤ pairVal w1 eInc := heInc 1 (by decide)
  have hi_2 : pairVal w1 2 ≤ pairVal w1 eInc := heInc 2 (by decide)
  have hi_3 : pairVal w1 3 ≤ pairVal w1 eInc := heInc 3 (by decide)
  have hi_4 : pairVal w1 4 ≤ pairVal w1 eInc := heInc 4 (by decide)
  refine ⟨w2, hsum2, hsame2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; fin_cases e <;> simp [hobt2]
  all_goals
    rcases h14 with rfl | rfl | rfl | rfl <;>
      simp only [w2, σ2, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        real_inner_comm (w1 0) (w1 1), real_inner_comm (w1 2) (w1 3)] <;>
      simp only [pairVal] at hm_1 hm_2 hm_3 hm_4 hm_5 hi_1 hi_2 hi_3 hi_4 <;>
      assumption

/-- Section 2 main theorem: Equation (1) holds for all `√6 ≤ u ≤ √7`. -/
theorem first_vector_eq1 {X : Config} {u : ℝ} (D : Stack X u) (b : Frame)
    (hfix : ∀ i, D.b i = b) (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    {x : E4} (hx : x ∈ spectrum3 D.v b) (hm : MinLength (spectrum3 D.v b) ‖x‖) :
    ‖x‖ ^ 2 < 1 - (u / 2 - 1 / 2) ^ 2 := by
  have hneI : Nonempty D.I := by
    obtain ⟨site⟩ := gap_site hg
    exact ⟨(D.e.symm site).1⟩
  obtain ⟨i₀⟩ := hneI
  have hnorm_b : NormalFrame D.v b := by
    have := D.normal i₀; rwa [hfix i₀] at this
  have hvol_b : covol b = 2 * u := by
    have := D.vol i₀; rwa [hfix i₀] at this
  obtain ⟨_, _, hle5, _⟩ := hermite_three_bounds hu6 hu0 hnorm_b hvol_b hx hm
  by_cases hu5 : u ≤ 5 / 2
  · exact hle5 hu5
  push Not at hu5
  -- Now `5/2 < u ≤ √7 < 2.645752`. Assume Eq. (1) fails and derive a contradiction via Cert.Range0..5!
  by_contra! hfail
  obtain ⟨hr_norm, hr_vol, hr_range, _⟩ := reciprocal_frame hnorm_b
  have hm_rec : MinLength (Set.range (shift (reciprocal D.v b))) ‖x‖ := hr_range ▸ hm
  obtain ⟨w, hsum, hsame, hnn, ho1, ho2, ho3, ho4, ho5⟩ :=
    exists_ordered_obtuse_superbase hr_norm.2.1 hm_rec
  let xv : Fin 6 → ℝ := fun e => match e with
    | 0 => -⟪w 0, w 1⟫_ℝ | 1 => -⟪w 0, w 2⟫_ℝ | 2 => -⟪w 0, w 3⟫_ℝ
    | 3 => -⟪w 1, w 2⟫_ℝ | 4 => -⟪w 1, w 3⟫_ℝ | 5 => -⟪w 2, w 3⟫_ℝ
  have hli_w : LinearIndependent ℝ (fun i : Fin 3 => w (Fin.castSucc i)) :=
    LayerFrame.independent (hsame.1.symm ▸ LayerFrame.covol_pos hr_norm.2.1)
  have hdet_eq : detReal xv = 1 / (4 * u ^ 2) := by
    have h1 : covol (fun i : Fin 3 => w (Fin.castSucc i)) = 1 / (2 * u) := by
      rw [hsame.1, hr_vol, hvol_b, one_div]
    have h2 : covol (fun i : Fin 3 => w (Fin.castSucc i)) ^ 2 = detReal xv := by
      rw [covol, Real.sq_sqrt]
      · exact gram_det_eq_detReal w hsum
      · rw [gram_det_eq_detReal w hsum]
        unfold detReal
        have h0 := hnn 0; have h1' := hnn 1; have h2' := hnn 2
        have h3 := hnn 3; have h4 := hnn 4; have h5 := hnn 5
        positivity
    rw [← h2, h1]; field_simp; ring
  have hcut_lb : ∀ j : Nat, 1 ≤ j → j ≤ 7 → 1 - (u / 2 - 1 / 2) ^ 2 ≤ cutReal j xv := by
    intro j hj1 hj7
    rw [cut_eq_labVec w hsum j hj1 hj7]
    have hmem : labVec w j ∈ spectrum3 D.v b := by
      rw [← hr_range, ← hsame.2]; exact labVec_mem w j
    have hne : labVec w j ≠ 0 := by
      have h0 : labVec w 0 = 0 := by simp [labVec, labInt, labCoord, Fin.sum_univ_four]
      rw [← h0]
      exact labVec_ne_of_ne hli_w (by omega) (by norm_num) (by omega)
    have hmin := hm.2 _ hmem hne
    have hsq : ‖x‖ ^ 2 ≤ ‖labVec w j‖ ^ 2 := pow_le_pow_left₀ hm.1.le hmin 2
    linarith only [hfail, hsq]
  have hu_ub : u < 2645752 / 1000000 := by
    have h7 : u ^ 2 < (2645752 / 1000000 : ℝ) ^ 2 := by nlinarith only [hu7]
    nlinarith only [h7, hu0]
  have hcut_const : ∀ j : Nat, 1 ≤ j → j ≤ 7 → (0.322671 : ℝ) ≤ cutReal j xv := by
    intro j hj1 hj7
    have h1 := hcut_lb j hj1 hj7
    have h2 : (0.322671 : ℝ) ≤ 1 - (u / 2 - 1 / 2) ^ 2 := by nlinarith only [hu5, hu_ub]
    linarith only [h1, h2]
  have hdet_04 : detReal xv ≤ 0.04 := by
    rw [hdet_eq]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hu5]
  have hedge : ∀ e : Fin 6, xv e < 0.55 :=
    superbase_edge_lt xv hnn
      (hcut_const 1 (by norm_num) (by norm_num))
      (hcut_const 2 (by norm_num) (by norm_num))
      (hcut_const 3 (by norm_num) (by norm_num))
      (hcut_const 4 (by norm_num) (by norm_num))
      (hcut_const 5 (by norm_num) (by norm_num))
      (hcut_const 6 (by norm_num) (by norm_num))
      (hcut_const 7 (by norm_num) (by norm_num))
      hdet_04
  have hbox0 : (⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ : Box).Holds xv := by
    have hM : (M : ℝ) = 1000000 := by norm_num [M]
    have hlo : ∀ e : Fin 6, ((0 : Nat) : ℝ) ≤ (M : ℝ) * xv e := fun e => by
      rw [Nat.cast_zero]; exact mul_nonneg (by positivity) (hnn e)
    have hhi : ∀ e : Fin 6, (M : ℝ) * xv e ≤ ((550000 : Nat) : ℝ) := fun e => by
      have := hedge e; rw [hM]; push_cast; linarith
    exact ⟨⟨hlo 0, hhi 0⟩, ⟨hlo 1, hhi 1⟩, ⟨hlo 2, hhi 2⟩,
           ⟨hlo 3, hhi 3⟩, ⟨hlo 4, hhi 4⟩, ⟨hlo 5, hhi 5⟩⟩
  -- Helper: check any range `[L0/M, U0/M]` given `cert_ok`!
  have run_range : ∀ (L0 U0 lam Jmax Jmin : Nat) (c : Cert),
      0 < (L0 : ℝ) →
      (L0 : ℝ) / (M : ℝ) ≤ u → u ≤ (U0 : ℝ) / (M : ℝ) →
      (lam : ℝ) ≤ (M : ℝ) * (1 - ((U0 : ℝ) / (M : ℝ) / 2 - 1 / 2) ^ 2) →
      (M : ℝ) ^ 3 / (4 * ((L0 : ℝ) / (M : ℝ)) ^ 2) ≤ (Jmax : ℝ) →
      (Jmin : ℝ) ≤ (M : ℝ) ^ 3 / (4 * ((U0 : ℝ) / (M : ℝ)) ^ 2) →
      checkCert U0 lam Jmax Jmin ⟨0,0,0,0,0,0,550000,550000,550000,550000,550000,550000⟩ c = true →
      False := by
    intro L0 U0 lam Jmax Jmin c hL0pos hL hU hlam hJmax hJmin hcert
    have hvalid : ValidPoint U0 lam Jmax Jmin xv := by
      refine ⟨hnn, ho1, ho2, ho3, ho4, ho5, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hj7
        have h1 := hcut_lb j hj1 hj7
        have h2 : 1 - ((U0 : ℝ) / (M : ℝ) / 2 - 1 / 2) ^ 2 ≤ 1 - (u / 2 - 1 / 2) ^ 2 := by
          nlinarith only [hU, hu5]
        have hM : (0 : ℝ) ≤ (M : ℝ) := by positivity
        nlinarith only [hlam, h1, h2, hM]
      · rw [hdet_eq]
        have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
        have hLpos : 0 < (L0 : ℝ) / (M : ℝ) := div_pos hL0pos hMpos
        have hsq : ((L0 : ℝ) / (M : ℝ)) ^ 2 ≤ u ^ 2 := by nlinarith only [hL, hLpos]
        have hle : (M : ℝ) ^ 3 * (1 / (4 * u ^ 2)) ≤ (M : ℝ) ^ 3 / (4 * ((L0 : ℝ) / (M : ℝ)) ^ 2) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hsq])
        exact hle.trans hJmax
      · rw [hdet_eq]
        have hsq : u ^ 2 ≤ ((U0 : ℝ) / (M : ℝ)) ^ 2 := by nlinarith only [hU, hu0]
        have hle : (M : ℝ) ^ 3 / (4 * ((U0 : ℝ) / (M : ℝ)) ^ 2) ≤ (M : ℝ) ^ 3 * (1 / (4 * u ^ 2)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hsq])
        exact hJmin.trans hle
      · intro ps hpm hnodup hpair
        let eps : List (E4 × ℝ) := ps.map (fun p => (labVec w p.1, p.2))
        have hmem_e : ∀ p ∈ eps, p.1 ∈ spectrum3 D.v b ∧ 0 < p.2 ∧ p.2 ≤ 1 := by
          intro p hp
          obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hq15, hq0, hq1⟩ := hpm q hqm
          exact ⟨hr_range ▸ hsame.2 ▸ labVec_mem w q.1, hq0, hq1⟩
        have hnodup_e : (eps.map Prod.fst).Nodup := by
          have hmap : eps.map Prod.fst = (ps.map Prod.fst).map (labVec w) := by
            simp [eps, List.map_map, Function.comp_def]
          rw [hmap]
          refine List.Nodup.map_on ?_ hnodup
          intro a ha b hb heq
          obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
          obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hb
          by_contra hne
          exact labVec_ne_of_ne hli_w (hpm pa hpa).1 (hpm pb hpb).1 hne heq
        have hpair_e : eps.Pairwise (fun p q => ‖p.1 - q.1‖ < 1 ∧ (p.2 + q.2) ^ 2 ≤ 4 * (1 - ‖p.1 - q.1‖ ^ 2)) := by
          refine List.Pairwise.map _ ?_ hpair
          intro p q ⟨hd, hsq⟩
          dsimp only
          have hnorm_eq : ‖labVec w p.1 - labVec w q.1‖ ^ 2 = pairDistReal p.1 q.1 xv :=
            labVec_sub_norm_sq w hsum p.1 q.1
          rw [hnorm_eq]
          refine ⟨by nlinarith only [hd, hnorm_eq, norm_nonneg (labVec w p.1 - labVec w q.1)], hsq⟩
        have hsum_e := variable_width_sampling D b hfix hu0 ht hg eps hmem_e hnodup_e hpair_e
        have hmap_snd : eps.map Prod.snd = ps.map Prod.snd := by
          simp [eps, List.map_map, Function.comp_def]
        rw [hmap_snd] at hsum_e
        exact hsum_e.trans hU
    exact checkCert_sound hvalid c _ hbox0 hcert
  -- Dispatch to the 6 certified ranges covering `[2.500, 2.645752]`!
  by_cases h0 : u ≤ 2550000 / 1000000
  · exact run_range 2500000 2550000 399375 40000000000000000 38446751249519415 certRange0
      (by norm_num) (by norm_num [M]; linarith) (by norm_num [M]; linarith)
      (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) certRange0_ok
  by_cases h1 : u ≤ 2600000 / 1000000
  · exact run_range 2550000 2600000 360000 38446751249519416 36982248520710059 certRange1
      (by norm_num) (by norm_num [M]; linarith) (by norm_num [M]; linarith)
      (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) certRange1_ok
  by_cases h2 : u ≤ 2625000 / 1000000
  · exact run_range 2600000 2625000 339843 36982248520710060 36281179138321995 certRange2
      (by norm_num) (by norm_num [M]; linarith) (by norm_num [M]; linarith)
      (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) certRange2_ok
  by_cases h3 : u ≤ 2638000 / 1000000
  · exact run_range 2625000 2638000 329239 36281179138321996 35924474683591596 certRange3
      (by norm_num) (by norm_num [M]; linarith) (by norm_num [M]; linarith)
      (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) certRange3_ok
  by_cases h4 : u ≤ 2643000 / 1000000
  · exact run_range 2638000 2643000 325137 35924474683591597 35788680154990752 certRange4
      (by norm_num) (by norm_num [M]; linarith) (by norm_num [M]; linarith)
      (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) certRange4_ok
  exact run_range 2643000 2645752 322875 35788680154990753 35714267114785196 certRange5
    (by norm_num) (by norm_num [M]; linarith) (by norm_num [M]; linarith)
    (by norm_num [M]) (by norm_num [M]) (by norm_num [M]) certRange5_ok

end ThreePeriodsSeven
