-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Enclosure
public import MarkedGaps.GainRound
public import MarkedGaps.PairRound
public import MarkedGaps.BoxesRounding
public import MarkedGaps.Square
public import MarkedGaps.Triangle

/-!
# The geometric localization
Version 1.00. Pass from the three real disk inequalities to the two possible reduced bases, including both boundary cases.
-/
@[expose] public section
noncomputable section

namespace MarkedGaps.Geometry
open Boxes Real

/-- The three disk tests before rounding. A disk with negative estimated
gain may be omitted. The third test includes the one-disk alternative. -/
structure Gains (x y z u : ℝ) : Prop where
  single : π/4 + Lens.optionalL (1/2) (√(1-x)) ≤ u
  double : ∀ s : ℝ, 0 ≤ s → 2*s ≤ Square.e z →
    π/4 + (Lens.optionalL s (√(1-x)) + Lens.optionalL s (√(1-y))) ≤ u
  pair : ∀ s t : ℝ, 0 ≤ t → t ≤ s →
    s ≤ max 0 (√(1-x) - 1/2) → t ≤ max 0 (√(1-y) - 1/2) →
    π/4 + max (π*s^2) (π*s^2 + π*t^2 - PairRound.cost s t (Square.e z)) ≤ u

private theorem hm : 0 < (M : ℝ) := by norm_num [M]

private theorem cast_half : ((M/2 : ℕ) : ℝ) / M = 1/2 := by norm_num [M]

private theorem angle_bound (n d : ℕ) (hd : 0 < d) :
    (M : ℝ) * arctan ((n : ℝ) / d) ≤ angle n d := by
  rw [mul_comm]
  exact angle_upper n d hd

private theorem height_le {x : ℝ} {v : ℕ} (hv : x * M ≤ (v : ℝ)) :
    ((M-v : ℕ) : ℝ) / M ≤ (√(1-x))^2 := by
  by_cases h : v ≤ M
  · rw [Nat.cast_sub h,div_le_iff₀ hm]
    have hs : 1-x ≤ √(1-x)^2 := by
      rcases le_total 0 (1-x) with h|h
      · exact (Real.sq_sqrt h).symm.le
      · exact h.trans (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hs hm.le]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_div]
    exact sq_nonneg _

private theorem rounded_gain {x : ℝ} {v : ℕ} (hv : x * M ≤ (v : ℝ))
    {m : ℕ} (h : m ≤ M/2) :
    (gain (M-v) m : ℝ)/M ≤ Lens.optionalL ((m:ℝ)/M) (√(1-x)) := by
  have hs : (m:ℝ)/M ≤ 1/2 := (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr h) hm.le).trans_eq cast_half
  exact (GainRound.gain_le_optionalL angle_bound _ _ h).trans
    (Lens.optionalL_mono_sq (div_nonneg (Nat.cast_nonneg _) hm.le) hs (sqrt_nonneg _) (height_le hv))

private theorem root_le {v : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hv : (v:ℝ)/M ≤ r^2) : (rt (M*v):ℝ)/M ≤ r := by
  rw [div_le_iff₀ hm]
  refine (rt_le _).trans (Real.sqrt_le_iff.mpr ⟨mul_nonneg hr hm.le, ?_⟩)
  rw [Nat.cast_mul,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp hv) hm.le]

private theorem spacing {B : Box} {x y z : ℝ} (hin : B.Contains x y z) :
    (B.E:ℝ)/M ≤ Square.e z := by
  apply root_le (sqrt_nonneg _)
  rw [Real.sq_sqrt (le_max_left _ _)]
  by_cases h : B.zu ≤ M
  · rw [Nat.cast_sub h,div_le_iff₀ hm]
    have hz := hin.2.2.2.2.2
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right 0 (1-z)) hm.le]
  · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div]
    exact le_max_left _ _

private theorem radius {x : ℝ} {v : ℕ} (hv : x * M ≤ (v : ℝ)) :
    ((rt (M*(M-v)) - M/2 : ℕ) : ℝ) / M ≤ max 0 (√(1-x) - 1/2) := by
  by_cases h : M/2 ≤ rt (M*(M-v))
  · rw [Nat.cast_sub h,sub_div,cast_half]
    exact le_max_of_le_right (sub_le_sub_right
      (root_le (sqrt_nonneg _) (height_le hv)) _)
  · simp only [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div]
    exact le_max_left _ _

theorem rounded {x y z u : ℝ} (g : Gains x y z u) (B : Box) (hb : B.Valid)
    (hin : B.Contains x y z) :
    π/4 + (B.single : ℝ)/M ≤ u ∧ π/4 + (B.double : ℝ)/M ≤ u ∧
    π/4 + (B.pair : ℝ)/M ≤ u := by
  have hE := spacing hin
  obtain ⟨_,hx,_,hy,_,_⟩ := hin
  have hEM : B.E ≤ M := by
    unfold Box.E
    rw [rt_eq]
    exact (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left M (Nat.sub_le M B.zu))).trans_eq
      (Nat.sqrt_eq M)
  have hd : B.E / 2 ≤ M / 2 := Nat.div_le_div_right hEM
  refine ⟨?_,?_,?_⟩
  · have h := rounded_gain hx (le_refl (M/2))
    rw [cast_half] at h
    exact (add_le_add_right h _).trans g.single
  · rw [Box.double,Nat.cast_add,add_div]
    have hs : 2 * ((↑(B.E/2 : ℕ) : ℝ) / M) ≤ Square.e z := by
      have h : (2:ℝ) * (↑(B.E/2 : ℕ) : ℝ) ≤ B.E := by exact_mod_cast Nat.mul_div_le B.E 2
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right h hm.le).trans hE
    exact (add_le_add_right (add_le_add (rounded_gain hx hd) (rounded_gain hy hd)) _).trans
      (g.double _ (div_nonneg (Nat.cast_nonneg _) hm.le) hs)
  · let m := rt (M*B.H) - M/2
    let n := rt (M*B.K) - M/2
    have hnm : n ≤ m := by
      apply Nat.sub_le_sub_right
      rw [rt_eq,rt_eq]
      exact Nat.sqrt_le_sqrt (Nat.mul_le_mul_left M (Nat.sub_le_sub_left hb.2.2.1 _))
    let s := (m:ℝ)/M
    let t := (n:ℝ)/M
    have hst : t ≤ s := div_le_div_of_nonneg_right (Nat.cast_le.mpr hnm) hm.le
    have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hm.le
    refine le_trans ?_ (g.pair s t ht hst (radius hx) (radius hy))
    apply add_le_add_right
    refine (PairRound.pairGain_le angle_bound m n B.E hnm).trans ?_
    exact max_le_max le_rfl (sub_le_sub_left
      (PairRound.cost_antitoneOn s t (show 0 ≤ (B.E:ℝ)/M from
        div_nonneg (Nat.cast_nonneg _) hm.le) (sqrt_nonneg _) hE) _)

theorem regions {x y z u : ℝ}
    (hx : 1/2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x+y)
    (hu : 0 < u) (hu' : u ≤ 1) (hmin : √3/2 ≤ u)
    (hd : Determinant.det x y z = 1/u^2) (g : Gains x y z u) :
    Hex x y z ∨ Boxes.Square y z :=
  Enclosure.localize hx hxy hyz hz hu hu' hmin hd (rounded g)

/-- The full endpoint dichotomy under the real disk and sector bounds. -/
theorem endpoints {x y z u : ℝ}
    (hx : 1/2 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x+y)
    (hu : 0 < u) (hu' : u ≤ 1) (hmin : √3/2 ≤ u)
    (hd : Determinant.det x y z = 1/u^2) (g : Gains x y z u)
    (hδ : 0 ≤ Square.δ x u) (hs : Square.DiffractionBounds x y z u) :
    (x = 2/3 ∧ y = 2/3 ∧ z = 2/3 ∧ u = √3/2) ∨
    (x = 1/2 ∧ y = 1/2 ∧ z = 1 ∧ u = 1) := by
  rcases regions hx hxy hyz hz hu hu' hmin hd g with ⟨ax,ay,az⟩|⟨by',bz⟩
  · left
    refine Triangle.triangle_endpoint_of_inv_sq (by linarith only [ax]) (by linarith only [ay])
      (by linarith only [az]) hxy hyz hmin hd ?_
    have hpair := g.double (Square.e z/2) (by unfold Square.e; positivity) (by linarith)
    have hL (t : ℝ) (ht : |t-2/3| ≤ 1/1000) :
        Triangle.L (Square.e z/2) (√(1-t)) ≤ Lens.optionalL (Square.e z/2) (√(1-t)) := by
      have h : 1/2 ≤ √(1-t) := Real.le_sqrt_of_sq_le (by linarith [(abs_le.mp ht).2])
      rw [Lens.optionalL,ite_eq_left h]
      exact le_max_right _ _
    rw [add_assoc]
    exact (add_le_add_right (add_le_add (hL _ ax) (hL _ ay)) _).trans hpair
  · right
    unfold Determinant.det at hd
    rw [max_eq_right (by linarith : 0 ≤ x+y-z)] at hd
    exact Square.square_endpoint hx hxy (by linarith) bz hz hu hu' hd hδ hs

end MarkedGaps.Geometry
