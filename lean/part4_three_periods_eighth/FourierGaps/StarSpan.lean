-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Grid
public import FourierGaps.RootOrbit

@[expose] public section

noncomputable section

namespace FourierGaps

open D4GaussianOptimality
open scoped InnerProductSpace

set_option autoImplicit false

private def starPair (i j : Fin 4) (a b : ℝ) : E4 :=
  EuclideanSpace.single i a + EuclideanSpace.single j b

private theorem starPair_apply (i j : Fin 4) (a b : ℝ) (k : Fin 4) :
    starPair i j a b k =
      (if k = i then a else 0) + (if k = j then b else 0) := by
  simp [starPair, EuclideanSpace.single, eq_comm]

private theorem star_abs_one (a : ℝ) :
    |a| = 1 ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro ha
    rcases le_total 0 a with h | h
    · left
      rw [abs_of_nonneg h] at ha
      exact ha
    · right
      rw [abs_of_nonpos h] at ha
      linarith
  · rintro (rfl | rfl) <;> simp

private theorem star_vector_eq (v z : E4) :
    v = z ↔ ∀ k : Fin 4, v k = z k := by
  constructor
  · rintro rfl k
    rfl
  · intro h
    ext k
    exact h k

private theorem star_root_iff (v : E4) :
    v ∈ D4Roots ↔
      ∃ i j : Fin 4, i ≠ j ∧
        ∃ a b : ℝ, |a| = 1 ∧ |b| = 1 ∧ v = starPair i j a b := by
  constructor
  · intro hv
    obtain ⟨i,j,hij,hs⟩ := root_sq_pair v hv
    have ha (k : Fin 4) (h : k = i ∨ k = j) : |v k| = 1 := by
      have ht := hs k
      rw [ite_eq_left h] at ht
      exact (star_abs_one _).mpr (sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans (one_pow _).symm))
    refine ⟨i,j,hij,v i,v j,ha _ (Or.inl rfl),ha _ (Or.inr rfl), ?_⟩
    apply (star_vector_eq _ _).mpr
    intro k
    rw [starPair_apply]
    by_cases h : k = i
    · subst k; simp [hij]
    by_cases h' : k = j
    · subst k; simp [hij.symm]
    have hz := sq_eq_zero_iff.mp (show v k ^ 2 = 0 by simpa [h,h'] using hs k)
    simp [h,h',hz]
  · rintro ⟨i,j,hij,a,b,ha,hb,rfl⟩
    constructor
    · obtain ⟨z, hz, he⟩ : ∃ z : ℤ, a = z ∧ (z = 1 ∨ z = -1) := by
        rcases (star_abs_one _).mp ha with rfl|rfl
        · exact ⟨1, by norm_num, Or.inl rfl⟩
        · exact ⟨-1, by norm_num, Or.inr rfl⟩
      obtain ⟨w, hw, hw'⟩ : ∃ w : ℤ, b = w ∧ (w = 1 ∨ w = -1) := by
        rcases (star_abs_one _).mp hb with rfl|rfl
        · exact ⟨1, by norm_num, Or.inl rfl⟩
        · exact ⟨-1, by norm_num, Or.inr rfl⟩
      refine ⟨fun k => (if k = i then z else 0) + (if k = j then w else 0), ?_, ?_⟩
      · intro k
        rw [starPair_apply, hz, hw]
        simp
      · rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rcases he with rfl|rfl <;> rcases hw' with rfl|rfl <;> decide
    · rw [EuclideanSpace.norm_sq_eq]
      have hx (k : Fin 4) : ‖starPair i j a b k‖ ^ 2 =
          (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0) := by
        rw [starPair_apply, Real.norm_eq_abs]
        by_cases h : k = i
        · subst k; simp [hij, ha]
        by_cases h' : k = j
        · subst k; simp [hij.symm, hb]
        simp [h,h']
      simp only [hx, Finset.sum_add_distrib]
      norm_num

private theorem star_signed_root (i j : Fin 4) (hij : i ≠ j)
    (a b : ℝ) (ha : |a| = 1) (hb : |b| = 1) :
    starPair i j a b ∈ D4Roots := by
  exact (star_root_iff (starPair i j a b)).mpr
    ⟨i, j, hij, a, b, ha, hb, rfl⟩

private theorem starPair_inner (i j : Fin 4) (a b : ℝ) (z : E4) :
    ⟪starPair i j a b, z⟫_ℝ = a * z i + b * z j := by
  unfold starPair
  rw [inner_add_left]
  simp [PiLp.inner_apply, EuclideanSpace.single, ite_mul, mul_comm]

private theorem starPair_norm_sq (i j : Fin 4) (hij : i ≠ j)
    (a b : ℝ) (ha : |a| = 1) (hb : |b| = 1) :
    ‖starPair i j a b‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, starPair_inner,
    starPair_apply, starPair_apply]
  simp only [ite_eq_right hij, ite_eq_right hij.symm, add_zero, zero_add]
  rcases (star_abs_one a).mp ha with rfl | rfl <;>
    rcases (star_abs_one b).mp hb with rfl | rfl <;> norm_num

private theorem star_spare_index (p q : Fin 4) :
    ∃ k : Fin 4, k ≠ 0 ∧ k ≠ p ∧ k ≠ q := by
  by_contra! hn
  have h1 := hn 1 (by decide)
  have h2 := hn 2 (by decide)
  have h3 := hn 3 (by decide)
  omega

private theorem star_midpoint (u v B : ℝ)
    (hp : |u + v| ≤ B) (hm : |u - v| ≤ B) :
    |u| ≤ B := by
  have hp' := abs_le.mp hp
  have hm' := abs_le.mp hm
  apply abs_le.mpr
  constructor
  · linarith only [hp'.1, hm'.1]
  · linarith only [hp'.2, hm'.2]

private theorem star_other_coordinate (u v s B : ℝ)
    (hs : |s| = 1) (hu : |u| ≤ B) (huv : |u + s * v| ≤ B) :
    |v| ≤ 2 * B := by
  have hu' := abs_le.mp hu
  have huv' := abs_le.mp huv
  have hv : |s * v| ≤ 2 * B := by
    apply abs_le.mpr
    constructor
    · linarith only [hu'.2, huv'.1]
    · linarith only [hu'.1, huv'.2]
  simpa only [abs_mul, hs, one_mul] using hv

theorem star_span (w : E4) (hw : w ∈ D4Roots) (x : E4) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ u : E4, u ∈ D4Roots → w 0 < u 0 → ‖w - u‖ ^ 2 ≤ 4 →
      |⟪u,x⟫_ℝ| ≤ B)
    (hw0 : w 0 ≤ 0) : ∀ i, |x i| ≤ 2 * B := by
  obtain ⟨p, q, hpq, a, b, ha, hb', hwrep⟩ := (star_root_iff w).mp hw
  have hw2 : ‖w‖ ^ 2 = 2 := by
    rw [hwrep]
    exact starPair_norm_sq p q hpq a b ha hb'
  have hp : |w p| = 1 := by
    rw [hwrep, starPair_apply]
    simpa [hpq] using ha
  have hq : |w q| = 1 := by
    rw [hwrep, starPair_apply]
    simpa [hpq.symm] using hb'
  have hoff (j : Fin 4) (hjp : j ≠ p) (hjq : j ≠ q) :
      w j = 0 := by
    rw [hwrep, starPair_apply]
    simp [hjp, hjq]
  have hlower (j : Fin 4) : -1 ≤ w j := by
    have hj : |w j| ≤ 1 := by
      by_cases hjp : j = p
      · subst j
        exact hp.le
      by_cases hjq : j = q
      · subst j
        exact hq.le
      rw [hoff j hjp hjq, abs_zero]
      exact zero_le_one
    exact (abs_le.mp hj).1
  obtain ⟨k, hk, hkp, hkq⟩ := star_spare_index p q
  have hwk : w k = 0 := hoff k hkp hkq
  have proj (i j : Fin 4) (hij : i ≠ j)
      (s t : ℝ) (hs : |s| = 1) (ht : |t| = 1)
      (hfirst : w 0 <
        (if (0 : Fin 4) = i then s else 0) +
        (if (0 : Fin 4) = j then t else 0))
      (hdot : 0 ≤ s * w i + t * w j) :
      |s * x i + t * x j| ≤ B := by
    have hu : starPair i j s t ∈ D4Roots :=
      star_signed_root i j hij s t hs ht
    have hu0 : w 0 < starPair i j s t 0 := by
      rw [starPair_apply]
      exact hfirst
    have hdist : ‖w - starPair i j s t‖ ^ 2 ≤ 4 := by
      rw [norm_sub_sq_real, hw2, starPair_norm_sq i j hij s t hs ht,
        real_inner_comm, starPair_inner]
      linarith only [hdot]
    have hx := h (starPair i j s t) hu hu0 hdist
    rw [starPair_inner] at hx
    exact hx
  have center (i : Fin 4) (s : ℝ) (hs : |s| = 1) (hik : i ≠ k)
      (hfirst : w 0 < (if (0 : Fin 4) = i then s else 0))
      (hdot : 0 ≤ s * w i) :
      |s * x i| ≤ B := by
    have hpair (t : ℝ) (ht : |t| = 1) :
        |s * x i + t * x k| ≤ B := by
      apply proj i k hik s t hs ht
      · simpa only [ite_eq_right hk.symm, add_zero] using hfirst
      · simpa only [hwk, mul_zero, add_zero] using hdot
    apply star_midpoint (s * x i) (x k) B
    · simpa only [one_mul] using hpair 1 (by simp)
    · simpa only [neg_one_mul, sub_eq_add_neg] using hpair (-1) (by simp)
  rcases eq_or_lt_of_le hw0 with hzero | hneg
  · have hc : |1 * x 0| ≤ B := by
      apply center 0 1 (by simp) hk.symm
      · simp [hzero]
      · simp [hzero]
    intro j
    by_cases hj : j = 0
    · subst j
      rw [one_mul] at hc
      linarith only [hc, hb]
    obtain ⟨t, ht, htj⟩ : ∃ t : ℝ, |t| = 1 ∧ 0 ≤ t * w j := by
      rcases le_total 0 (w j) with hj' | hj'
      · exact ⟨1, by simp, by simpa using hj'⟩
      · exact ⟨-1, by simp, by simpa using hj'⟩
    apply star_other_coordinate (1 * x 0) (x j) t B ht hc
    apply proj 0 j (Ne.symm hj) 1 t (by simp) ht
    · simp [hzero, Ne.symm hj]
    · simpa only [hzero, mul_zero, zero_add] using htj
  · obtain ⟨i, hi, hwi⟩ :
        ∃ i : Fin 4, i ≠ 0 ∧ |w i| = 1 := by
      by_cases hp0 : p = 0
      · exact ⟨q, fun hq0 => hpq (hp0.trans hq0.symm), hq⟩
      · exact ⟨p, hp0, hp⟩
    have hik : i ≠ k := by
      intro he
      rw [he, hwk, abs_zero] at hwi
      exact zero_ne_one hwi
    have hsq : w i * w i = 1 := by
      rw [← sq, ← sq_abs, hwi, one_pow]
    have hc : |w i * x i| ≤ B := by
      apply center i (w i) hwi hik
      · simpa only [ite_eq_right hi.symm] using hneg
      · rw [hsq]
        exact zero_le_one
    intro j
    by_cases hj : j = i
    · subst j
      rw [abs_mul, hwi, one_mul] at hc
      linarith only [hc, hb]
    apply star_other_coordinate (w i * x i) (x j) 1 B (by simp) hc
    apply proj i j (Ne.symm hj) (w i) 1 hwi (by simp)
    · rw [ite_eq_right hi.symm]
      split <;> linarith only [hneg]
    · rw [hsq, one_mul]
      linarith only [hlower j]

end FourierGaps
