-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ObservationData
public import FourierGaps.ChartDisplacement
public import FourierGaps.StarBounds

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

private theorem cover_parity_adjustment (s : ℤ) (a : ℝ) (ha : |a| ≤ 1 / 2) :
    ∃ d : ℤ, Even (s + d) ∧ (a - (d : ℝ)) ^ 2 ≤ (1 - |a|) ^ 2 := by
  rcases Int.even_or_odd s with he | ⟨m, hm⟩
  · refine ⟨0, by simpa only [add_zero] using he, ?_⟩
    rw [Int.cast_zero, sub_zero, ← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg a) (by linarith only [ha]) 2
  · by_cases h : 0 ≤ a
    · refine ⟨1, ⟨m + 1, by omega⟩, ?_⟩
      rw [Int.cast_one, abs_of_nonneg h]
      exact le_of_eq (by ring)
    · refine ⟨-1, ⟨m, by omega⟩, ?_⟩
      rw [Int.cast_neg, Int.cast_one, abs_of_neg (lt_of_not_ge h)]
      exact le_of_eq (by ring)

-- Round each coordinate and repair parity at a largest rounding error.
theorem lattice_cover_one (x : E4) : ∃ v : L, ‖x - v.val‖ ≤ 1 := by
  let n : Fin 4 → ℤ := fun i => ⌊x i + 1 / 2⌋
  let r : Fin 4 → ℝ := fun i => x i - (n i : ℝ)
  have hhalf (i : Fin 4) : |r i| ≤ 1 / 2 := by
    have hlo : (n i : ℝ) ≤ x i + 1 / 2 := Int.floor_le (x i + 1 / 2)
    have hhi : x i + 1 / 2 < (n i : ℝ) + 1 :=
      Int.lt_floor_add_one (x i + 1 / 2)
    dsimp only [r]
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun i => |r i|) Finset.univ_nonempty
  obtain ⟨d, he, hd⟩ :=
    cover_parity_adjustment (∑ i : Fin 4, n i) (r k) (hhalf k)
  let z : Fin 4 → ℤ := fun i => n i + (if i = k then d else 0)
  have hsum : (∑ i : Fin 4, z i) = (∑ i : Fin 4, n i) + d := by
    simp only [z, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hz : intVec z ∈ D4 := by
    refine ⟨z, fun _ => rfl, ?_⟩
    rw [hsum]
    exact he
  have hterm (i : Fin 4) :
      ‖(x - intVec z) i‖ ^ 2 ≤
        |r k| ^ 2 + (if i = k then 1 - 2 * |r k| else 0) := by
    rw [Real.norm_eq_abs, sq_abs]
    change (x i - (z i : ℝ)) ^ 2 ≤ _
    by_cases hi : i = k
    · subst i
      have hzk : (z k : ℝ) = (n k : ℝ) + (d : ℝ) := by simp [z]
      rw [hzk, sub_add_eq_sub_sub, ite_eq_left rfl]
      change (r k - (d : ℝ)) ^ 2 ≤ |r k| ^ 2 + (1 - 2 * |r k|)
      exact hd.trans_eq (by ring)
    · have hzi : z i = n i := by simp [z, hi]
      rw [hzi, ite_eq_right hi, add_zero]
      change r i ^ 2 ≤ |r k| ^ 2
      rw [← sq_abs (r i)]
      exact pow_le_pow_left₀ (abs_nonneg (r i)) (hk i (Finset.mem_univ i)) 2
  have hsq : ‖x - intVec z‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin 4, ‖(x - intVec z) i‖ ^ 2
          ≤ ∑ i : Fin 4, (|r k| ^ 2 + (if i = k then 1 - 2 * |r k| else 0)) :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * |r k| ^ 2 + (1 - 2 * |r k|) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        norm_num [Finset.sum_ite_eq']
      _ ≤ 1 := by
        nlinarith only [mul_le_mul_of_nonneg_right (hhalf k) (abs_nonneg (r k))]
  have hnorm := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg (x - intVec z)), Real.sqrt_one] at hnorm
  exact ⟨⟨intVec z, hz⟩, hnorm⟩

theorem Atlas.link_cover {X : Config} {θ R : ℝ} (A : Atlas X θ) {i : X.Site}
    (hr : 2 ≤ R) (hi : X.Reliable θ R i) (g : latticeAut)
    (j : X.Site) (hj : X.Visible θ j) (hnear : dist (X.pos j) (X.pos i) ≤ R - 1) :
    ∃ (v : L) (f : latticeAut), ‖v.val‖ ≤ R ∧ A.Link v i g j f := by
  obtain ⟨v, hv⟩ :=
    lattice_cover_one ((A.rotation i g).symm (X.pos j - X.pos i))
  have hclose : ‖X.pos j - X.pos i - A.axes i g v‖ ≤ 1 := by
    rw [← A.rotation_axes i g v,
      ← (A.rotation i g).symm.norm_map
        (X.pos j - X.pos i - A.rotation i g v.val),
      map_sub, LinearIsometryEquiv.symm_apply_apply]
    exact hv
  have hlen : ‖v.val‖ ≤ R := by
    have htri := norm_sub_le (X.pos j - X.pos i)
      (X.pos j - X.pos i - A.axes i g v)
    rw [sub_sub_cancel, A.axes_norm i g v] at htri
    rw [dist_eq_norm] at hnear
    linarith only [htri, hnear, hclose]
  obtain ⟨k, f, e, _, _⟩ :=
    A.reliable_link (R := R) (by linarith only [hr]) hi g v hlen
  have hdist : dist (X.pos j) (X.pos k) ≤ 1 + 1 / 10 := by
    have heq : X.pos j - X.pos k =
        (X.pos j - X.pos i - A.axes i g v) -
        (X.pos k - X.pos i - A.axes i g v) := by abel
    rw [dist_eq_norm, heq]
    exact (norm_sub_le _ _).trans (add_le_add hclose e.forward)
  have hkj : k = j := by
    by_contra hne
    have hs : θ ≤ 1 / 10000000 := A.small.trans (by norm_num)
    obtain ⟨t, ht, hg⟩ := hj
    obtain ⟨F, _, hF, hfar⟩ := star_distances A.pos hs j t ht hg
    by_cases hk : k ∈ F
    · have hroot : (13 : ℝ) / 10 < Real.sqrt 2 := by
        apply Real.lt_sqrt_of_sq_lt
        norm_num
      linarith only [hdist, (abs_lt.mp (hF k hk)).1, hroot, hs]
    · linarith only [hdist, hfar k hne hk, hs]
  subst k
  exact ⟨v, f, hlen, e⟩

theorem Atlas.link_inj {X : Config} {θ : ℝ} {A : Atlas X θ} {i j : X.Site}
    {g f h : latticeAut} {v w : L} (e : A.Link v i g j f) (e' : A.Link w i g j h) :
    v = w := by
  have he : v.val + A.delta i g v = w.val + A.delta i g w :=
    e.actual.trans e'.actual.symm
  have hsmall : ‖v.val - w.val‖ ≤ 1 / 10 + 1 / 10 := by
    rw [← add_sub_add_right_eq_sub v.val w.val (A.delta i g v),
      he, add_sub_add_left_eq_sub]
    exact (norm_sub_le (A.delta i g w) (A.delta i g v)).trans
      (add_le_add (A.delta_bound i g w) (A.delta_bound i g v))
  obtain ⟨m, hm⟩ := d4_norm_sq_even (v.val - w.val)
    (d4_sub_mem v.property w.property)
  have hm1 : (m : ℝ) < 1 := by
    linarith only [hm, pow_le_pow_left₀ (norm_nonneg (v.val - w.val)) hsmall 2]
  have hm0 : m = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hm1))
  rw [hm0, Nat.cast_zero, mul_zero] at hm
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hm)))

end FourierGaps
