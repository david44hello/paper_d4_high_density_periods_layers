-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Shared
import Layers.Integer
import Layers.Prior.Lens

noncomputable section
namespace Layers.Integer
open MarkedGaps
open scoped Real

private theorem scale_pos : 0 < (M : ℝ) := by norm_num [M]

private theorem pi_lower : (Pi : ℝ) ≤ M * π := by
  norm_num [Pi, M]
  linarith only [Real.pi_gt_d20]

private theorem floor_le (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ((n / d : ℤ) : ℝ) ≤ (n : ℝ) / d := by
  apply (le_div_iff₀ (show 0 < (d : ℝ) by exact_mod_cast hd)).mpr
  exact_mod_cast Int.ediv_mul_le n hd.ne'

/-- The triangle term rounds down at scale M, while the common angle numerator
rounds up at scale M squared. -/
private theorem root_bounds {rad : ℤ} {x : ℝ} (hx : 0 ≤ x)
    (he : (rad : ℝ) = ((M : ℝ) ^ 2 * x) ^ 2) :
    ((rt rad / M : ℤ) : ℝ) ≤ M * x ∧ (M : ℝ) ^ 2 * x ≤ ((rt rad + 1 : ℤ) : ℝ) := by
  have hr : 0 ≤ (rad : ℝ) := he.symm ▸ sq_nonneg _
  obtain ⟨hc, hl, hu⟩ := rt_spec (show 0 ≤ rad by exact_mod_cast hr)
  have hn := mul_nonneg (sq_nonneg (M : ℝ)) hx
  unfold sq at hl hu
  constructor
  · refine (floor_le _ (show 0 < M by norm_num [M])).trans ?_
    rw [div_le_iff₀ scale_pos, show (M : ℝ) * x * M = (M : ℝ) ^ 2 * x by ring]
    apply (sq_le_sq₀ (by exact_mod_cast hc) hn).mp
    rw [← he, pow_two]
    exact_mod_cast hl
  · have hc' : 0 ≤ rt rad + 1 := by omega
    apply (sq_le_sq₀ hn (by exact_mod_cast hc')).mp
    rw [← he, pow_two]
    exact_mod_cast hu.le

/-- Apply the scale comparison of Y to the positive quotient branch.
Both successful angle calls use the same rounded numerator. -/
private theorem quotient_le (h : YAngleBound) {s t : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 1 / 2 ≤ t) (ho : t < 1 / 2 + s)
    {a b rad A B : ℤ}
    (ha : (a : ℝ) = (M : ℝ) ^ 2 * Lens.a s t)
    (hb : (b : ℝ) = (M : ℝ) ^ 2 * Lens.b s t)
    (he : (rad : ℝ) = ((M : ℝ) ^ 2 * Lens.c s t) ^ 2)
    (hA : angle (rt rad + 1) a = some A) (hB : angle (rt rad + 1) b = some B)
    (hn : 0 < 2 * (rt rad / M) - A) (hB' : 0 < B) :
    ((Pi * (2 * (rt rad / M) - A) / (4 * B) : ℤ) : ℝ) ≤ M * Lens.L s t := by
  obtain ⟨hl, hu⟩ := root_bounds (Lens.c_pos hs hs' ht ho).le he
  have hM := sq_pos_of_pos scale_pos
  have ha' : 0 < (a : ℝ) := by rw [ha]; exact mul_pos hM (Lens.a_pos hs hs' ht)
  have hb' : 0 < (b : ℝ) := by rw [hb]; exact mul_pos hM (Lens.b_pos hs ht)
  have hu' : 0 ≤ rt rad + 1 := add_nonneg (Int.natCast_nonneg _) zero_le_one
  have hα := h hu' (by exact_mod_cast ha') hA
  have hβ := h hu' (by exact_mod_cast hb') hB
  rw [ha] at hα
  rw [hb] at hβ
  refine (floor_le _ (mul_pos (by norm_num) hB')).trans ?_
  rw [Int.cast_mul, Int.cast_mul (4 : ℤ), Int.cast_ofNat]
  refine Lens.scaled_overlap_le_L hs hs' ht ho scale_pos pi_lower hl hu hα hβ ?_ ?_
  · exact_mod_cast hn.le
  · rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]

/-- The integer coordinates are exact at scale M squared. The strict overlap
test also puts the rounded height inside the lens annulus. -/
private theorem rounded_gain_le (h : YAngleBound) {J m g : ℤ} {s t : ℝ}
    (hJ : M / 4 ≤ J) (hm : 0 < m) (hov : J * M < sq (m + M / 2))
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 1 / 2 ≤ t)
    (hms : (m : ℝ) = M * s) (hJt : ((J * M : ℤ) : ℝ) = (M : ℝ) ^ 2 * t ^ 2)
    (hg : gain J m = some g) : (g : ℝ) ≤ M * max 0 (Lens.L s t) := by
  have ho : t < 1 / 2 + s := by
    have hi := (Int.cast_lt (R := ℝ)).mpr hov
    have hh : ((M / 2 : ℤ) : ℝ) = (M : ℝ) / 2 := by norm_num [M]
    unfold sq at hi
    rw [hJt, Int.cast_mul, Int.cast_add, hh, hms,
      show (M : ℝ) * s + M / 2 = M * (1 / 2 + s) by ring, ← pow_two, mul_pow,
      mul_lt_mul_iff_right₀ (sq_pos_of_pos scale_pos)] at hi
    exact (sq_lt_sq₀ (by linarith only [ht]) (by positivity)).mp hi
  let a := J * M + S / 4 - sq m
  let b := J * M - S / 4 + sq m
  have hq : ((S / 4 : ℤ) : ℝ) = (M : ℝ) ^ 2 / 4 := by norm_num [S, M]
  have ha : (a : ℝ) = (M : ℝ) ^ 2 * Lens.a s t := by
    unfold a
    rw [Int.cast_sub, Int.cast_add, hJt, hq, sq, Int.cast_mul, hms, Lens.a]
    ring
  have hb : (b : ℝ) = (M : ℝ) ^ 2 * Lens.b s t := by
    unfold b
    rw [Int.cast_add, Int.cast_sub, hJt, hq, sq, Int.cast_mul, hms, Lens.b]
    ring
  have he : ((J * M * S - sq a : ℤ) : ℝ) = ((M : ℝ) ^ 2 * Lens.c s t) ^ 2 := by
    rw [Int.cast_sub, Int.cast_mul, hJt, sq, Int.cast_mul, ha, S, Int.cast_mul,
      mul_pow, Lens.c_sq hs hs' ht ho]
    ring
  simp only [gain, ite_eq_right (not_or.mpr ⟨hJ.not_gt, hm.ne'⟩), ite_eq_right hov.not_ge] at hg
  simp [guard, Option.bind_eq_some_iff] at hg
  obtain ⟨_, A, hA, B, hB, hg⟩ := hg
  split at hg
  · cases hg
    rw [Int.cast_zero]
    exact mul_nonneg scale_pos.le (le_max_left _ _)
  rename_i hn
  split at hg
  · rename_i hB'
    cases hg
    exact (quotient_le h hs hs' ht ho ha hb he hA hB (sub_pos.mpr (lt_of_not_ge hn)) hB').trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) scale_pos.le)
  · cases hg

/-- The disk lower bound follows from the angle upper bound alone. Evaluate
the integer routine at the rounded height, then use monotonicity up to r. -/
public theorem yDiskBound (h : YAngleBound) : YDiskBound := by
  intro J m g r hJ _ hm hm' hov hr hJr hg
  let s := radius m
  let t := Real.sqrt ((J : ℝ) / M)
  have hs : 0 < s := div_pos (by exact_mod_cast hm) scale_pos
  have hs' : s ≤ 1 / 2 := by
    apply (div_le_iff₀ scale_pos).mpr
    have hl := (Int.cast_le (R := ℝ)).mpr hm'
    norm_num [M] at hl ⊢
    exact hl
  have hq : 1 / 4 ≤ (J : ℝ) / M := by
    apply (le_div_iff₀ scale_pos).mpr
    have hl := (Int.cast_le (R := ℝ)).mpr hJ
    norm_num [M] at hl ⊢
    exact hl
  have ht : 1 / 2 ≤ t := Real.le_sqrt_of_sq_le (by linarith only [hq])
  have hms : (m : ℝ) = M * s := (mul_div_cancel₀ _ scale_pos.ne').symm
  have hJt : ((J * M : ℤ) : ℝ) = (M : ℝ) ^ 2 * t ^ 2 := by
    rw [Int.cast_mul, show t ^ 2 = (J : ℝ) / M from
      Real.sq_sqrt (by linarith only [hq]), pow_two, mul_assoc, mul_div_cancel₀ _ scale_pos.ne',
      mul_comm]
  have hmono : Lens.L s t ≤ Lens.L s r :=
    Lens.L_mono_sq hs hs' hq (by linarith only [hr])
      ((div_le_iff₀ scale_pos).mpr (by rwa [mul_comm]))
  have heq : gainL s r = Lens.L s r := by
    rw [gainL, ite_eq_right (not_or.mpr ⟨hs.not_ge, hr.not_gt⟩)]
    rfl
  change (g : ℝ) ≤ M * max 0 (gainL s r)
  rw [heq]
  exact (rounded_gain_le h hJ hm hov hs hs' ht hms hJt hg).trans
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl hmono) scale_pos.le)

end Layers.Integer
