-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ThreePeriodsSeven.Defs
public import ThreePeriodsSeven.Sec2Cert
public import ThreePeriodsSeven.Sec3TwinHeights
public import ThreePeriodsSeven.Sec4SecondGen
public import FourierGaps.FinalDirection
public import FourierGaps.PeriodLimit

/-!
# Section 5: The last direction and proof of Theorem 1
Version 1.00. Proves the spacing and area bounds `d > 1/2`, `V² < 3p/16` from Section 4's
length bound `b² + c² < C(u)`, handles both distinct and repeated height progressions, and
assembles Theorem 1 (`period_classification_seven`) for `0 < u ≤ √7`.
-/
@[expose] public section
noncomputable section

namespace ThreePeriodsSeven

open D4GaussianOptimality FourierGaps Line Real
open scoped InnerProductSpace Classical ComplexConjugate Matrix

/-- Section 5 spacing and area bounds: `d > 1/2` and `V² < 3p/16` from `d² > p - C(u)/4`. -/
private lemma last_spacing_seven {u V d : ℝ}
    (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (hd : 0 < d) (hV : 0 < V) (he : 2 * u * V * d = 1)
    (hl_lo : u ≤ 5 / 2 → 1 - u ^ 2 / 16 < d ^ 2 + 91 / 400)
    (hl_hi : 5 / 2 ≤ u → 1 - u ^ 2 / 16 < d ^ 2 + 892 / 4000) :
    1 / 2 < d ∧ V ^ 2 < 3 * (1 - u ^ 2 / 16) / 16 := by
  have he2 : (2 * u * V * d) ^ 2 = 1 := by rw [he, one_pow]
  by_cases hu5 : u ≤ 5 / 2
  · have hu25 : u ^ 2 ≤ 25 / 4 := by nlinarith only [hu5, hu0]
    have hd2 : 1 - u ^ 2 / 16 - 91 / 400 < d ^ 2 := by linarith only [hl_lo hu5]
    have hmin : 0 < 1 - u ^ 2 / 16 - 91 / 400 := by linarith only [hu25]
    constructor
    · apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hd.le).mp
      linarith only [hd2, hu25]
    · have hpoly : 4 < 3 * u ^ 2 * (1 - u ^ 2 / 16) * (1 - u ^ 2 / 16 - 91 / 400) := by
        have h1 : (39 / 64 : ℝ) ≤ 1 - u ^ 2 / 16 := by linarith only [hu25]
        have h2 : (39 / 64 - 91 / 400 : ℝ) ≤ 1 - u ^ 2 / 16 - 91 / 400 := by linarith only [hu25]
        have hp1 : (0 : ℝ) ≤ 39 / 64 := by norm_num
        have hp2 : (0 : ℝ) ≤ 39 / 64 - 91 / 400 := by norm_num
        have hm1 : 3 * 6 * (39 / 64 : ℝ) ≤ 3 * u ^ 2 * (1 - u ^ 2 / 16) := by nlinarith only [hu6, h1, hp1]
        have hm2 : (3 * 6 * (39 / 64 : ℝ)) * (39 / 64 - 91 / 400) ≤
            (3 * u ^ 2 * (1 - u ^ 2 / 16)) * (1 - u ^ 2 / 16 - 91 / 400) := by
          nlinarith only [hm1, h2, hp2]
        linarith only [hm2]
      have hscale := mul_lt_mul_of_pos_left hd2 (by positivity : 0 < 16 * u ^ 2 * V ^ 2)
      refine lt_of_mul_lt_mul_right ?_ (mul_pos (by positivity : 0 < 16 * u ^ 2) hmin).le
      linear_combination hscale + 4 * he2 + hpoly
  · push Not at hu5
    have hu25 : 25 / 4 ≤ u ^ 2 := by nlinarith only [hu5]
    have hd2 : 1 - u ^ 2 / 16 - 892 / 4000 < d ^ 2 := by linarith only [hl_hi hu5.le]
    have hmin : 0 < 1 - u ^ 2 / 16 - 892 / 4000 := by linarith only [hu7]
    constructor
    · apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hd.le).mp
      linarith only [hd2, hu7]
    · set t := u ^ 2
      have hconc : 0 ≤ (t - 25 / 4) * (7 - t) * (16 * (2 - 892 / 4000 : ℝ) - (t + 53 / 4)) := by
        have h1 : 0 ≤ t - 25 / 4 := sub_nonneg.mpr hu25
        have h2 : 0 ≤ 7 - t := sub_nonneg.mpr hu7
        have h3 : 0 ≤ 16 * (2 - 892 / 4000 : ℝ) - (t + 53 / 4) := by linarith only [hu7]
        positivity
      have hid : 3 * t * (1 - t / 16) * (1 - t / 16 - 892 / 4000 : ℝ) -
          (4 / 3 * (7 - t) * (3 * (25 / 4 : ℝ) * (1 - (25 / 4) / 16) * (1 - (25 / 4) / 16 - 892 / 4000)) +
           4 / 3 * (t - 25 / 4) * (3 * (7 : ℝ) * (1 - 7 / 16) * (1 - 7 / 16 - 892 / 4000))) =
          3 * (t - 25 / 4) * (7 - t) * (16 * (2 - 892 / 4000 : ℝ) - (t + 53 / 4)) / 256 := by ring
      have hpoly : 4 < 3 * t * (1 - t / 16) * (1 - t / 16 - 892 / 4000 : ℝ) := by
        nlinarith only [hid, hconc, hu25, hu7]
      have hscale := mul_lt_mul_of_pos_left hd2 (by positivity : 0 < 16 * u ^ 2 * V ^ 2)
      refine lt_of_mul_lt_mul_right ?_ (mul_pos (by positivity : 0 < 16 * u ^ 2) hmin).le
      linear_combination hscale + 4 * he2 + hpoly

/-- Generalization of `FourierGaps.reduced_sign_bounds` from `u² ≤ 6` to `u² ≤ 7`. -/
private lemma reduced_sign_bounds_seven {p q : E4} {u : ℝ}
    (hu : 2 ≤ u) (hu7 : u ^ 2 ≤ 7) (hm : 1 - u ^ 2 / 16 ≤ ‖p‖ ^ 2)
    (hpq : ‖p‖ ≤ ‖q‖) (ha : |2 * ⟪p, q⟫_ℝ| ≤ ‖p‖ ^ 2)
    (hg : gramTwo p q < 3 * (1 - u ^ 2 / 16) / 4) :
    ‖p‖ ^ 2 < 1 - (u / 2) ^ 2 / 16 ∧ ‖q‖ ^ 2 < 1 - (u / 2) ^ 2 / 16 := by
  have hs : 0 < ‖p‖ ^ 2 := by linarith only [hm, hu7]
  have hu4 : (2 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
  have hle := pow_le_pow_left₀ (norm_nonneg p) hpq 2
  have hangle := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hangle
  unfold gramTwo at hg
  have hbound : ‖p‖ ^ 2 * ‖q‖ ^ 2 < 3 * (1 - u ^ 2 / 16) / 4 + (‖p‖ ^ 2) ^ 2 / 4 := by
    linarith only [hg, hangle]
  have hs1 : ‖p‖ ^ 2 ≤ 1 := by
    apply (sq_le_sq₀ hs.le zero_le_one).mp
    linarith only [hbound, mul_le_mul_of_nonneg_left hle hs.le, hu4]
  have hprod := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 3 - ‖p‖ ^ 2 by linarith only [hs1])
  have hq : ‖q‖ ^ 2 < 1 - (u / 2) ^ 2 / 16 := by
    refine lt_of_mul_lt_mul_left ?_ hs.le
    linear_combination hbound + hprod / 4
  exact ⟨hle.trans_lt hq, hq⟩

/-- Generalization of `DoubleStack.aligned_basis` from `u² ≤ 6` to `u² ≤ 7`. -/
private lemma aligned_basis_seven {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    {P : DoubleStack D b} {x y : E4}
    (hu : 2 ≤ u) (hu7 : u ^ 2 ≤ 7) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : P.τ = 0)
    (h1 : P.aligned (x + y)) (h2 : P.aligned (x - y))
    (hlo : 0 < gramTwo x y) (hhi : gramTwo x y < 3 * (1 - u ^ 2 / 16) / 16) :
    ∃ p q, binaryPlane p q = binaryPlane (x + y) (x - y) ∧
      P.aligned p ∧ P.aligned q ∧ ∃ a c, P.signal p a ∧ P.signal q c := by
  have he : gramTwo (x + y) (x - y) = 4 * gramTwo x y := by
    rw [gramTwo, gramTwo, norm_add_sq_real, norm_sub_sq_real, inner_add_left,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    ring
  have hr : 0 < 1 - u ^ 2 / 16 := by linarith only [hu7]
  have hlow : ∀ z ∈ binaryPlane (x + y) (x - y), z ≠ 0 → Real.sqrt (1 - u ^ 2 / 16) ≤ ‖z‖ :=
    fun z hz hn => Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
      DoubleStack.aligned_lower hu ht hg hp (DoubleStack.aligned_plane h1 h2 hz) hn⟩
  obtain ⟨p, q, hspan, he', hp0, hq0, hle, ha⟩ :=
    binary_reduce (Real.sqrt_pos.mpr hr) (by rw [he]; positivity) hlow
  have hap := DoubleStack.aligned_plane h1 h2 (show p ∈ binaryPlane (x + y) (x - y) from by
    rw [← hspan]; exact ⟨1, 0, by simp⟩)
  have haq := DoubleStack.aligned_plane h1 h2 (show q ∈ binaryPlane (x + y) (x - y) from by
    rw [← hspan]; exact ⟨0, 1, by simp⟩)
  obtain ⟨hl1, hl2⟩ := reduced_sign_bounds_seven hu hu7 (DoubleStack.aligned_lower hu ht hg hp hap hp0)
    hle ha (by rw [he', he]; linarith only [hhi])
  obtain ⟨s, hs⟩ := P.aligned_signal hu ht hg hp hap hp0 hl1
  obtain ⟨t, ht'⟩ := P.aligned_signal hu ht hg hp haq hq0 hl2
  exact ⟨p, q, hspan, hap, haq, s, t, hs, ht'⟩

private lemma seven_plane_labels {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    {P : DoubleStack D b} {x y z : E4} (r : SevenPlane P x y z) :
    spectrum3 D.v b = Set.range (shift ![x, y, z]) ∧
    x ∈ spectrum3 D.v b ∧ y ∈ spectrum3 D.v b ∧ z ∈ spectrum3 D.v b := by
  have heq : spectrum3 D.v b = Set.range (shift ![x, y, z]) := by
    rw [r.same.2, (reciprocal_frame P.normal).2.2.1]
  refine ⟨heq, ?_, ?_, ?_⟩ <;> rw [heq]
  · exact LayerFrame.mem _ 0
  · exact LayerFrame.mem _ 1
  · exact LayerFrame.mem _ 2

private lemma seven_plane_long {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    {P : DoubleStack D b} {x y z : E4} (r : SevenPlane P x y z)
    (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (hl : 1 - u ^ 2 / 16 ≤ ‖z‖ ^ 2) :
    ∃ ξ, NormalIndex D.v x y z ξ ∧ ‖ξ‖ < 2 ∧ gramTwo x y < 3 * (1 - u ^ 2 / 16) / 16 := by
  obtain ⟨ξ, hn, he⟩ := normal_index r.normal
  have hξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hn.nonzero
  have hV : 0 < Real.sqrt (gramTwo x y) := by
    rw [← he]; exact mul_pos (LayerFrame.covol_pos r.normal.2.1) hξ
  have hshadow := normal_index_shadow r.normal hn he r.angle
  have hvol : 2 * u * Real.sqrt (gramTwo x y) * (1 / ‖ξ‖) = 1 := by
    rw [← he, r.volume, one_div, one_div, ← mul_assoc (2 * u),
      mul_inv_cancel₀ (by positivity), one_mul, mul_inv_cancel₀ hξ.ne']
  obtain ⟨hd, hg⟩ := last_spacing_seven hu6 hu7 hu0 (one_div_pos.mpr hξ) hV hvol
    (fun hle => by linarith only [hl, r.reduced, hshadow, r.total_lo hle])
    (fun hge => by linarith only [hl, r.reduced, hshadow, r.total_hi hge])
  rw [Real.sq_sqrt (Real.sqrt_pos.mp hV).le] at hg
  refine ⟨ξ, hn, ?_, hg⟩
  linarith only [(lt_div_iff₀ hξ).mp hd]

/-- Section 5 distinct heights (`0 < P.τ`) for `√6 ≤ u ≤ √7`. -/
private lemma distinct_seven {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    {P : DoubleStack D b} {x y z : E4} (r : SevenPlane P x y z)
    (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : 0 < P.τ) :
    X.Rigid := by
  have hu : 2 ≤ u := by nlinarith only [hu6, hu0]
  obtain ⟨hlabels, _, _, h3⟩ := seven_plane_labels r
  obtain ⟨hx_coh, hy_coh⟩ := r.distinct_phase hp
  obtain ⟨a, hx⟩ := DoubleStack.coherent_signal hx_coh
  obtain ⟨c, hy⟩ := DoubleStack.coherent_signal hy_coh
  have hz_coh : P.coherent z := by
    rcases lt_or_ge (‖z‖ ^ 2) (1 - u ^ 2 / 16) with hl | hl
    · exact P.short_coherent hu ht hg hp h3 (r.normal.2.1.ne_zero 2) hl
    · obtain ⟨ξ, h, hξ, _⟩ := seven_plane_long r hu6 hu7 hu0 hl
      refine ⟨h3, joint_single (P.seq_unit z false) (P.seq_unit z true) ?_⟩
      intro t s ht' hs'
      obtain ⟨d, hd⟩ := DoubleStack.wave_kernel hu ht hg hp r.normal r.volume h hξ hx hy h3 ht'
      obtain ⟨e, he⟩ := DoubleStack.wave_kernel hu ht hg hp r.normal r.volume h hξ hx hy h3 hs'
      exact hd.unique he hu0 r.normal h hξ
  obtain ⟨t, hz⟩ := DoubleStack.coherent_signal hz_coh
  let B := modeBasis D.v (u / 2) x y z a c t
  have hshort (w) (hw : w ∈ shortSet B) : phase4 P.offset w = -1 := by
    obtain ⟨p, s, hs, rfl⟩ := DoubleStack.signal_full hx hy hz hw.1
    exact DoubleStack.short_signal hu ht hg hs hw.2.1 hw.2.2
  obtain ⟨hall, d, hd, hv, hm, he⟩ := adjusted_kernel r.normal hu0 r.volume hshort
  obtain ⟨hiB, hvB⟩ := mode_quarter r.normal hu0 r.volume a c t
  obtain ⟨w, hw⟩ := quarter_short hiB hvB
  have hdual := coset_dual he hall ⟨w, hw.1, hshort w hw⟩
  have hr := P.orbit_pair hu0 (a := B) (orbit4_mem B 0) (DoubleStack.mode_step hu0 hx hy hz)
    (P.mode_horizontal a c t hlabels)
  refine rigid_of_dual (P.pair_injective hu0 hp) hd hm hv.le (a := P.point 0 false) ?_
  apply Set.ext
  intro p
  have hh : p ∈ Set.range X.pos ↔ p - P.point 0 false ∈ dual4 d := by
    rw [hr, hdual, DoubleStack.offset, sub_sub_sub_cancel_right]
  rw [hh]
  exact ⟨fun h => ⟨_, h, add_sub_cancel _ _⟩, fun ⟨w', hw', h⟩ => by rwa [← h, add_sub_cancel_left]⟩

/-- Section 5 clash for `SevenPlane` (identical to `DoubleStack.clash`, no `ReducedThree` needed). -/
private lemma clash_seven {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    {P : DoubleStack D b} {x y z ξ p q : E4} {a c s t : ℝ}
    (r : SevenPlane P x y z) (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hp : P.τ = 0) (h : NormalIndex D.v x y z ξ) (hξ : ‖ξ‖ < 2)
    (hs : binaryPlane p q = binaryPlane (x + y) (x - y))
    (hap : P.aligned p) (haq : P.aligned q) (hsp : P.signal p a) (hsq : P.signal q c)
    (h1 : Wave (P.sumSeq z) t) (h2 : Wave (P.sumSeq (z + x)) s) : False := by
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨⟨hn, hv⟩, ⟨hn', hv'⟩, hex⟩ := splice_frame r.normal hs
  obtain ⟨_, hxl, _, hzl⟩ := seven_plane_labels r
  have hzero (w) (hw : w ∈ binaryPlane p q) : ⟪ξ, w⟫_ℝ = 0 := by
    rw [hs] at hw; obtain ⟨i, j, rfl⟩ := hw
    simp [inner_add_right, inner_sub_right, real_inner_smul_right, h.2.1, h.2.2.1]
  have hi : NormalIndex D.v p q z ξ :=
    ⟨h.1, hzero p ⟨1, 0, by simp⟩, hzero q ⟨0, 1, by simp⟩, h.2.2.2⟩
  have hi' : NormalIndex D.v p q (z + x) ξ :=
    ⟨hi.1, hi.2.1, hi.2.2.1, by rw [inner_add_right, h.2.2.2, h.2.1, add_zero]⟩
  obtain ⟨hd, hdv⟩ := mode_basis hn (half_pos hu0) a c t
  obtain ⟨he, hev⟩ := mode_basis hn' (half_pos hu0) a c s
  rw [hv, r.volume] at hdv
  rw [hv', r.volume] at hev
  have hv2 : u / 2 * (2 * (1 / (2 * u))) = 1 / 2 := by field_simp
  have hmd := DoubleStack.coincident_min hu ht hg hp hi hξ hsp hsq hap haq hzl h1
  have hme := DoubleStack.coincident_min hu ht hg hp hi' hξ hsp hsq hap haq (spectrum3_add hzl hxl) h2
  have heq := next_section hd he hmd hme (hdv.trans hv2) (hev.trans hv2) h.nonzero hξ
    (hi.dual _ _ _ _) (hi'.dual _ _ _ _) (fun w hw =>
      ⟨fun hm => center_equal hi hm hw, fun hm => center_equal hi' hm hw⟩)
  have hm : raiseMode D.v (u / 2) (z + x) s ∈ orbit4 (modeBasis D.v (u / 2) p q z a c t) := by
    rw [heq]; exact orbit4_mem _ 3
  have hb := mode_incompatible hn hi hi'.2.2.2 (hn'.2.2 2) hm
  rw [add_sub_cancel_left] at hb
  exact hex hb

/-- Section 5 repeated heights (`P.τ = 0`) for `√6 ≤ u ≤ √7`. -/
private lemma repeated_seven {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    {P : DoubleStack D b} {x y z : E4} (r : SevenPlane P x y z)
    (hu6 : 6 ≤ u ^ 2) (hu7 : u ^ 2 ≤ 7) (hu0 : 0 < u)
    (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : P.τ = 0) :
    X.Rigid := by
  have hu : 2 ≤ u := by nlinarith only [hu6, hu0]
  obtain ⟨hlabels, hxl, hyl, hzl⟩ := seven_plane_labels r
  obtain ⟨hx, hy⟩ := r.repeated_sign hp
  have h1 : P.sameSign x := ⟨hxl, -1, Or.inr rfl, fun n => by rw [neg_one_mul, hx]⟩
  have h2 : P.sameSign y := ⟨hyl, -1, Or.inr rfl, fun n => by rw [neg_one_mul, hy]⟩
  have h3 : P.sameSign z := by
    refine ⟨hzl, ?_⟩
    rcases lt_or_ge (‖z‖ ^ 2) (1 - u ^ 2 / 16) with hl | hl
    · refine ⟨-1, Or.inr rfl, fun n => ?_⟩
      rw [neg_one_mul]
      exact eq_neg_of_add_eq_zero_right (P.short_cancel hu ht hg hp hzl (r.normal.2.1.ne_zero 2) hl n)
    obtain ⟨ξ, h, hξ, hsmall⟩ := seven_plane_long r hu6 hu7 hu0 hl
    obtain ⟨ha, hc⟩ := DoubleStack.negative_pair hxl hyl hx hy
    have hpos : 0 < gramTwo x y := by
      rw [gramTwo, ← shadow_gram]
      exact mul_pos (pow_pos (norm_pos_iff.mpr (r.normal.2.1.ne_zero 0)) 2)
        (pow_pos (norm_pos_iff.mpr r.proj) 2)
    obtain ⟨p, q, hs, hap, haq, a, c, hsp, hsq⟩ :=
      aligned_basis_seven hu hu7 ht hg hp ha hc hpos hsmall
    by_cases hw : ∃ t, Wave (P.sumSeq z) t
    · obtain ⟨t, ht'⟩ := hw
      have hno : ∀ s, ¬ Wave (P.sumSeq (z + x)) s :=
        fun _ hs' => clash_seven r hu ht hg hp h hξ hs hap haq hsp hsq ht' hs'
      refine ⟨1, Or.inl rfl, fun n => ?_⟩
      have he := absent_zero hno n
      rw [DoubleStack.sumSeq, P.seq_add, P.seq_add, hx, mul_neg, ← sub_eq_add_neg, ← sub_mul] at he
      rw [one_mul, eq_comm]
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (phase4_nz _ _))
    · refine ⟨-1, Or.inr rfl, fun n => ?_⟩
      rw [neg_one_mul]
      exact eq_neg_of_add_eq_zero_right (absent_zero (not_exists.mp hw) n)
  have hall (w) (hw : w ∈ spectrum3 D.v b) : P.sameSign w := by
    rw [hlabels] at hw
    obtain ⟨m, rfl⟩ := hw
    rw [shift, Fin.sum_univ_three]
    exact DoubleStack.sameSign_add
      (DoubleStack.sameSign_add (DoubleStack.sameSign_mul h1 (m 0)) (DoubleStack.sameSign_mul h2 (m 1)))
      (DoubleStack.sameSign_mul h3 (m 2))
  obtain ⟨h0, hd, he⟩ := P.offset_period hp ⟨x, hxl, hx 0⟩ hall
  exact varying_classification X (u / 2) (half_pos hu0) (by nlinarith only [hu7, hu0])
    (P.reindex_period h0 hd he) ht hg

/-- Existence of a shortest nonzero horizontal reciprocal vector in `spectrum3 v b`. -/
private lemma exists_shortest_spectrum3 {v : E4} {b : Frame} (hb : NormalFrame v b) :
    ∃ x ∈ spectrum3 v b, MinLength (spectrum3 v b) ‖x‖ := by
  let c : Frame := reciprocal v b
  obtain ⟨hc, _, hrange, _⟩ := reciprocal_frame hb
  have hi : LinearIndependent ℝ c := hc.2.1
  obtain ⟨z, _, hz⟩ := basis_dual_minimum hb.independent
  have hsep (m : Fin 3 → ℤ) (hm : m ≠ 0) : ‖z‖ ≤ ‖shift c m‖ := by
    have hmem : shift c m ∈ spectrum3 v b := by rw [← hrange]; exact ⟨m, rfl⟩
    apply hz.2 (shift c m) (spectrum3_dual hmem)
    intro he; apply hm; apply PeriodOrbits.shift_injective c hi; rw [he]; simp [shift]
  let S : Set E4 := {x | x ∈ Set.range (shift c) ∧ x ≠ 0 ∧ ‖x‖ ≤ ‖c 0‖}
  have hS : S.Finite := by
    refine (LayerFrame.separated_finite hz.1 hsep ‖c 0‖).subset ?_
    intro x hx; refine ⟨hx.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.2
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image S (fun y : E4 => ‖y‖) hS
    ⟨c 0, LayerFrame.mem c 0, hi.ne_zero 0, le_rfl⟩
  rw [← hrange]
  refine ⟨x, hx.1, norm_pos_iff.mpr hx.2.1, fun y hy hy0 => ?_⟩
  rcases le_total ‖y‖ ‖c 0‖ with h | h
  · exact hmin y ⟨hy, hy0, h⟩
  · exact hx.2.2.trans h

/-- Theorem 1: three-period unit-gap rigidity through covolume `2√7` given `PlanarBravaisClassification`. -/
theorem period_classification_seven_proof (hK : PlanarBravaisClassification) :
    PeriodClassificationSeven := by
  intro Y u hu0 h2u hp ht hg
  have hu_le7 : u ≤ Real.sqrt 7 := by linarith only [h2u]
  by_cases hu6 : u ≤ Real.sqrt 6
  · exact periods_at_endpoint varying_classification period_classification hu0 hu6 hp ht hg
  push Not at hu6
  have hu6_sq : 6 ≤ u ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg 6) hu6.le 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at h
  have hu7_sq : u ^ 2 ≤ 7 := by
    have h := pow_le_pow_left₀ hu0.le hu_le7 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)] at h
  have hu2 : 2 ≤ u := by nlinarith only [hu6_sq, hu0]
  obtain ⟨D, b, hfix⟩ := Stack.fixed hp
  have hneI : Nonempty D.I := by
    obtain ⟨site⟩ := gap_site hg; exact ⟨(D.e.symm site).1⟩
  obtain ⟨i₀⟩ := hneI
  have hnorm_b : NormalFrame D.v b := by have := D.normal i₀; rwa [hfix i₀] at this
  have hvol_b : covol b = 2 * u := by have := D.vol i₀; rwa [hfix i₀] at this
  obtain ⟨x, hx, hm⟩ := exists_shortest_spectrum3 hnorm_b
  have heq1 := first_vector_eq1 D b hfix hu6_sq hu7_sq hu0 ht hg hx hm
  obtain ⟨P⟩ := double_stack_of_bound hu2 D b hfix ht hg hx (norm_pos_iff.mp hm.1) heq1
  rcases first_lower_or_rigid P hu2 hu7_sq ht hg hK hx hm with hblo | hrig
  · obtain ⟨_, hbhi, _, hbhi5⟩ := hermite_three_bounds hu6_sq hu0 hnorm_b hvol_b hx hm
    obtain ⟨y, z, r⟩ := second_gen_seven P hu6_sq hu7_sq hu0 ht hg hx hm hblo hbhi.le
      (fun h5 => (hbhi5 h5).le)
    rcases P.lower.eq_or_lt with hτ0 | hτpos
    · exact repeated_seven r hu6_sq hu7_sq hu0 ht hg hτ0.symm
    · exact distinct_seven r hu6_sq hu7_sq hu0 ht hg hτpos
  · exact hrig

end ThreePeriodsSeven
