-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Defs
public import HeightTransforms.Section2.HeightInterp
public import HeightTransforms.Section3.LatticeLemma
public import HeightTransforms.Section4.SmallB
public import HeightTransforms.Section4.DistinctSecond
public import HeightTransforms.Section4.DoubleSecond
public import HeightTransforms.Section5.SpacingAndArea
public import FourierGaps.Assembly
import all FourierGaps.ShortestLabel

/-!
# Section 5: Final direction and Theorem 1 (`ThreePeriodsEighth`)

Combines:
- `u < 2`: G Proposition 3 (`FourierGaps.varying_classification`),
- `2 ≤ u ≤ √6`: G Proposition 4 (`FourierGaps.period_classification`),
- `√6 ≤ u ≤ √8`:
  1. Section 3 (`lattice_triangle_lemma_proof` + `pair_and_triangle_twins`)
     produces a `DoubleStack D b`.
  2. If `b < R/2`, Section 4 (`parallelPlaneLattice_of_small_b`) + `K_PartII_Planes`
     yields `X.Rigid`.
  3. If `b ≥ R/2`, Section 4 (`distinct_second_generator` / `double_second_generator`)
     recovers the second generator on a primitive plane `v₁, v₂`, and Section 5
     (`last_spacing_eighth`, `repeated_area_eighth`, `reduced_sign_bounds_eighth`)
     together with G's `WaveKernel`, `Distinct`, `Coincident`, `FinalDirection`,
     and `varying_classification` proves `X.Rigid`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section5

set_option autoImplicit false

open D4GaussianOptimality FourierGaps FourierGaps.Line Real
open HeightTransforms.Section2 HeightTransforms.Section3 HeightTransforms.Section4
open scoped InnerProductSpace Matrix Classical

/-- Section 3 consequence (`ForcingTwoProgressions`): for `√6 ≤ u ≤ √8`, a
translation-bounded unit-gap configuration with three horizontal periods of
covolume `2u` has heights forming `DoubleStack D b` (two progressions of step `2/u`). -/
theorem double_stack_eighth {X : Config} {u : ℝ}
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (hp : ThreePeriods X u) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    ∃ (D : Stack X u) (b : Frame), Nonempty (DoubleStack D b) := by
  obtain ⟨D, b, hb⟩ := Stack.fixed hp
  have hi : Nonempty D.I := by
    by_contra! he
    obtain ⟨i⟩ := gap_site hg
    exact he.false (D.e.symm i).1
  obtain ⟨i⟩ := hi
  have hn : NormalFrame D.v b := hb i ▸ D.normal i
  have hvol : covol b = 2 * u := (congrArg covol (hb i)).symm.trans (D.vol i)
  obtain ⟨v₁, hv₁, hmin, _⟩ := Progression.shortest_in_spectrum hn
  have hv₁0 : v₁ ≠ 0 := norm_pos_iff.mp hmin.1
  have hcrit := lattice_triangle_lemma_proof u hu1 hu2 D.v b hn hvol v₁ hv₁ hv₁0
    (fun w hw hw0 => hmin.2 w hw hw0)
  have hu_gt2 : 2 < u := by
    have : (2 : ℝ) < Real.sqrt 6 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hu_lt3 : u < 3 := by
    have : Real.sqrt 8 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  obtain ⟨t, τ, hτ, hτ', e, he⟩ :=
    pair_and_triangle_twins hu_gt2 hu_lt3 ht hg D b hb hv₁ hv₁0 hcrit
  exact ⟨D, b, ⟨⟨hb, t, τ, hτ, hτ', e, he⟩⟩⟩

/-- Section 5 distinct-height final lift for `√6 ≤ u ≤ √8` given coherent modes
on the first two generators `v₁, v₂` of a primitive plane. -/
theorem distinct_final_eighth {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b)
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : 0 < P.τ)
    {x y z : E4} (hn : NormalFrame D.v ![x, y, z])
    (hspec : spectrum3 D.v b = Set.range (shift ![x, y, z]))
    (hvol : covol ![x, y, z] = 1 / (2 * u))
    (hx : P.coherent x) (hy : P.coherent y)
    (hred : ‖z‖ ^ 2 < 1 - u ^ 2 / 16 ∨
      ∃ ξ, NormalIndex D.v x y z ξ ∧ ‖ξ‖ < 2) :
    X.Rigid := by
  have hu : 2 ≤ u := by
    have : (2 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hu0 : 0 < u := by linarith
  have hzl : z ∈ spectrum3 D.v b := by rw [hspec]; exact LayerFrame.mem _ 2
  obtain ⟨a, hax⟩ := DoubleStack.coherent_signal hx
  obtain ⟨c, hcy⟩ := DoubleStack.coherent_signal hy
  have hcz : P.coherent z := by
    rcases hred with hl | ⟨ξ, h, hξ⟩
    · exact P.short_coherent hu ht hg hp hzl (hn.2.1.ne_zero 2) hl
    · refine ⟨hzl, joint_single (P.seq_unit z false) (P.seq_unit z true) ?_⟩
      intro t s ht' hs'
      obtain ⟨d, hd⟩ := DoubleStack.wave_kernel hu ht hg hp hn hvol h hξ hax hcy hzl ht'
      obtain ⟨e, he⟩ := DoubleStack.wave_kernel hu ht hg hp hn hvol h hξ hax hcy hzl hs'
      exact hd.unique he hu0 hn h hξ
  obtain ⟨t, htz⟩ := DoubleStack.coherent_signal hcz
  let B := modeBasis D.v (u / 2) x y z a c t
  have hshort (w) (hw : w ∈ shortSet B) : phase4 P.offset w = -1 := by
    obtain ⟨p, s, hs, rfl⟩ := DoubleStack.signal_full hax hcy htz hw.1
    exact DoubleStack.short_signal hu ht hg hs hw.2.1 hw.2.2
  obtain ⟨hall, d, hd, hv, hm, he⟩ := adjusted_kernel hn hu0 hvol hshort
  obtain ⟨hiB, hvB⟩ := mode_quarter hn hu0 hvol a c t
  obtain ⟨w, hw⟩ := quarter_short hiB hvB
  have hdual := coset_dual he hall ⟨w, hw.1, hshort w hw⟩
  have hr := P.orbit_pair hu0 (a := B) (orbit4_mem B 0) (DoubleStack.mode_step hu0 hax hcy htz)
    (P.mode_horizontal a c t hspec)
  refine rigid_of_dual (P.pair_injective hu0 hp) hd hm hv.le (a := P.point 0 false) ?_
  apply Set.ext
  intro p
  have hh : p ∈ Set.range X.pos ↔ p - P.point 0 false ∈ dual4 d := by
    rw [hr, hdual, DoubleStack.offset, sub_sub_sub_cancel_right]
  rw [hh]
  constructor
  · exact fun h => ⟨_, h, add_sub_cancel _ _⟩
  · rintro ⟨w', hw', rfl⟩
    rwa [add_sub_cancel_left]

/-- Generalization of `DoubleStack.aligned_basis` from `u² ≤ 6` to `u² ≤ 8`. -/
private theorem aligned_basis_eighth {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    {P : DoubleStack D b} {x y : E4}
    (hu : 2 ≤ u) (hu8 : u ^ 2 ≤ 8) (ht : X.TranslationBounded)
    (hg : X.UnitGap) (hp : P.τ = 0)
    (h1 : P.aligned (x + y)) (h2 : P.aligned (x - y))
    (hlo : 0 < gramTwo x y) (hhi : gramTwo x y < 3 * (1 - u ^ 2 / 16) / 16) :
    ∃ p q, binaryPlane p q = binaryPlane (x + y) (x - y) ∧
      P.aligned p ∧ P.aligned q ∧ ∃ a c, P.signal p a ∧ P.signal q c := by
  have he : gramTwo (x + y) (x - y) = 4 * gramTwo x y := by
    rw [gramTwo, gramTwo, norm_add_sq_real, norm_sub_sq_real, inner_add_left,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    ring
  have hr : 0 < 1 - u ^ 2 / 16 := by linarith only [hu8]
  have hlow : ∀ z ∈ binaryPlane (x + y) (x - y), z ≠ 0 → Real.sqrt (1 - u ^ 2 / 16) ≤ ‖z‖ :=
    fun z hz hn => Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
      DoubleStack.aligned_lower hu ht hg hp (DoubleStack.aligned_plane h1 h2 hz) hn⟩
  obtain ⟨p, q, hspan, he', hp0, hq0, hle, ha⟩ :=
    binary_reduce (Real.sqrt_pos.mpr hr) (by rw [he]; positivity) hlow
  have hap := DoubleStack.aligned_plane h1 h2 (show p ∈ binaryPlane (x + y) (x - y) from by
    rw [← hspan]; exact ⟨1, 0, by simp⟩)
  have haq := DoubleStack.aligned_plane h1 h2 (show q ∈ binaryPlane (x + y) (x - y) from by
    rw [← hspan]; exact ⟨0, 1, by simp⟩)
  obtain ⟨hl1, hl2⟩ := reduced_sign_bounds_eighth hu hu8
    (DoubleStack.aligned_lower hu ht hg hp hap hp0) hle ha
    (by rw [he', he]; linarith only [hhi])
  obtain ⟨s, hs⟩ := P.aligned_signal hu ht hg hp hap hp0 hl1
  obtain ⟨t, ht'⟩ := P.aligned_signal hu ht hg hp haq hq0 hl2
  exact ⟨p, q, hspan, hap, haq, s, t, hs, ht'⟩

/-- Generalization of `DoubleStack.clash` without `ReducedThree`. -/
private theorem clash_eighth {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    {P : DoubleStack D b} {x y z ξ p q : E4} {a c s t : ℝ}
    (hu : 2 ≤ u) (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : P.τ = 0)
    (hn : NormalFrame D.v ![x, y, z]) (hvol : covol ![x, y, z] = 1 / (2 * u))
    (hxl : x ∈ spectrum3 D.v b) (hzl : z ∈ spectrum3 D.v b)
    (h : NormalIndex D.v x y z ξ) (hξ : ‖ξ‖ < 2)
    (hs : binaryPlane p q = binaryPlane (x + y) (x - y))
    (hap : P.aligned p) (haq : P.aligned q) (hsp : P.signal p a) (hsq : P.signal q c)
    (h1 : Wave (P.sumSeq z) t) (h2 : Wave (P.sumSeq (z + x)) s) : False := by
  have hu0 : 0 < u := by linarith only [hu]
  obtain ⟨⟨hn', hv⟩, ⟨hn'', hv'⟩, hex⟩ := splice_frame hn hs
  have hzero (w) (hw : w ∈ binaryPlane p q) : ⟪ξ, w⟫_ℝ = 0 := by
    rw [hs] at hw
    obtain ⟨i, j, rfl⟩ := hw
    simp [inner_add_right, inner_sub_right, real_inner_smul_right, h.2.1, h.2.2.1]
  have hi : NormalIndex D.v p q z ξ :=
    ⟨h.1, hzero p ⟨1, 0, by simp⟩, hzero q ⟨0, 1, by simp⟩, h.2.2.2⟩
  have hi' : NormalIndex D.v p q (z + x) ξ :=
    ⟨hi.1, hi.2.1, hi.2.2.1, by rw [inner_add_right, h.2.2.2, h.2.1, add_zero]⟩
  obtain ⟨hd, hdv⟩ := mode_basis hn' (half_pos hu0) a c t
  obtain ⟨he, hev⟩ := mode_basis hn'' (half_pos hu0) a c s
  rw [hv, hvol] at hdv
  rw [hv', hvol] at hev
  have hv2 : u / 2 * (2 * (1 / (2 * u))) = 1 / 2 := by field_simp
  have hmd := DoubleStack.coincident_min hu ht hg hp hi hξ hsp hsq hap haq hzl h1
  have hme := DoubleStack.coincident_min hu ht hg hp hi' hξ hsp hsq hap haq
    (spectrum3_add hzl hxl) h2
  have heq := next_section hd he hmd hme (hdv.trans hv2) (hev.trans hv2) h.nonzero hξ
    (hi.dual _ _ _ _) (hi'.dual _ _ _ _) (fun w hw =>
      ⟨fun hm => center_equal hi hm hw, fun hm => center_equal hi' hm hw⟩)
  have hm : raiseMode D.v (u / 2) (z + x) s ∈ orbit4 (modeBasis D.v (u / 2) p q z a c t) := by
    rw [heq]
    exact orbit4_mem _ 3
  have hb := mode_incompatible hn' hi hi'.2.2.2 (hn''.2.2 2) hm
  rw [add_sub_cancel_left] at hb
  exact hex hb

/-- Helper: repeated-height final lift when BOTH `x` and `y` have sign `-1`. -/
private theorem repeated_final_neg {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b)
    (hu : 2 ≤ u) (hu8 : u ^ 2 ≤ 8)
    (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : P.τ = 0)
    {x y z : E4} (hn : NormalFrame D.v ![x, y, z])
    (hspec : spectrum3 D.v b = Set.range (shift ![x, y, z]))
    (hvol : covol ![x, y, z] = 1 / (2 * u))
    (hx : ∀ n, P.seq x true n = -P.seq x false n)
    (hy : ∀ n, P.seq y true n = -P.seq y false n)
    (hred : ‖z‖ ^ 2 < 1 - u ^ 2 / 16 ∨
      ∃ ξ, NormalIndex D.v x y z ξ ∧ ‖ξ‖ < 2 ∧ gramTwo x y < 3 * (1 - u ^ 2 / 16) / 16) :
    X.Rigid := by
  have hu0 : 0 < u := by linarith only [hu]
  have hxl : x ∈ spectrum3 D.v b := by rw [hspec]; exact LayerFrame.mem _ 0
  have hyl : y ∈ spectrum3 D.v b := by rw [hspec]; exact LayerFrame.mem _ 1
  have hzl : z ∈ spectrum3 D.v b := by rw [hspec]; exact LayerFrame.mem _ 2
  have h3 : P.sameSign z := by
    refine ⟨hzl, ?_⟩
    rcases hred with hl | ⟨ξ, h, hξ, hsmall⟩
    · refine ⟨-1, Or.inr rfl, fun n => ?_⟩
      rw [neg_one_mul]
      exact eq_neg_of_add_eq_zero_right (P.short_cancel hu ht hg hp hzl (hn.2.1.ne_zero 2) hl n)
    · obtain ⟨ha, hc⟩ := DoubleStack.negative_pair hxl hyl hx hy
      have hpos : 0 < gramTwo x y := by
        obtain ⟨_, _, he⟩ := normal_index hn
        have hξ' : 0 < ‖ξ‖ := norm_pos_iff.mpr h.nonzero
        have hpos_sqrt : 0 < Real.sqrt (gramTwo x y) := by
          obtain ⟨ξ₀, hn₀, he₀⟩ := normal_index hn
          rw [← he₀]
          exact mul_pos (LayerFrame.covol_pos hn.2.1) (norm_pos_iff.mpr hn₀.nonzero)
        exact Real.sqrt_pos.mp hpos_sqrt
      obtain ⟨p, q, hs, hap, haq, a, c, hsp, hsq⟩ :=
        aligned_basis_eighth hu hu8 ht hg hp ha hc hpos hsmall
      by_cases hw : ∃ t, Wave (P.sumSeq z) t
      · obtain ⟨t, ht'⟩ := hw
        have hno : ∀ s, ¬ Wave (P.sumSeq (z + x)) s :=
          fun _ hs' => clash_eighth hu ht hg hp hn hvol hxl hzl h hξ hs hap haq hsp hsq ht' hs'
        refine ⟨1, Or.inl rfl, fun n => ?_⟩
        have he := absent_zero hno n
        rw [DoubleStack.sumSeq, DoubleStack.seq_add, DoubleStack.seq_add, hx, mul_neg,
          ← sub_eq_add_neg, ← sub_mul] at he
        rw [one_mul, eq_comm]
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (phase4_nz _ _))
      · refine ⟨-1, Or.inr rfl, fun n => ?_⟩
        rw [neg_one_mul]
        exact eq_neg_of_add_eq_zero_right (absent_zero (not_exists.mp hw) n)
  have h1 : P.sameSign x := ⟨hxl, -1, Or.inr rfl, fun n => by rw [neg_one_mul, hx]⟩
  have h2 : P.sameSign y := ⟨hyl, -1, Or.inr rfl, fun n => by rw [neg_one_mul, hy]⟩
  have hall (w) (hw : w ∈ spectrum3 D.v b) : P.sameSign w := by
    rw [hspec] at hw
    obtain ⟨m, rfl⟩ := hw
    rw [shift, Fin.sum_univ_three]
    exact DoubleStack.sameSign_add
      (DoubleStack.sameSign_add (DoubleStack.sameSign_mul h1 (m 0))
        (DoubleStack.sameSign_mul h2 (m 1)))
      (DoubleStack.sameSign_mul h3 (m 2))
  obtain ⟨h0, hd, he⟩ := P.offset_period hp ⟨x, hxl, hx 0⟩ hall
  exact varying_classification X (u / 2) (half_pos hu0) (by nlinarith only [hu8])
    (P.reindex_period h0 hd he) ht hg

/-- Section 5 repeated-height final lift for `√6 ≤ u ≤ √8` given sign characters
on the first two generators `x, y` of a primitive plane with `x` negative and
area bound `gramTwo x y < 3 * (1 - u²/16) / 16` when `‖z‖² ≥ 1 - u²/16`. -/
theorem repeated_final_eighth {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (P : DoubleStack D b)
    (hu1 : Real.sqrt 6 ≤ u) (hu2 : u ≤ Real.sqrt 8)
    (ht : X.TranslationBounded) (hg : X.UnitGap) (hp : P.τ = 0)
    {x y z : E4} (hn : NormalFrame D.v ![x, y, z])
    (hspec : spectrum3 D.v b = Set.range (shift ![x, y, z]))
    (hvol : covol ![x, y, z] = 1 / (2 * u))
    (hx : ∀ n, P.seq x true n = -P.seq x false n)
    (hy : P.sameSign y)
    (hred : ‖z‖ ^ 2 < 1 - u ^ 2 / 16 ∨
      ∃ ξ, NormalIndex D.v x y z ξ ∧ ‖ξ‖ < 2 ∧ gramTwo x y < 3 * (1 - u ^ 2 / 16) / 16) :
    X.Rigid := by
  have hu : 2 ≤ u := by
    have : (2 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hu8 : u ^ 2 ≤ 8 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ u) hu2 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at this
  obtain ⟨_, r, hr1 | hrm1, hyr⟩ := hy
  · -- `y` has sign `+1`; shear `y' = y + x` so BOTH `x` and `y'` have sign `-1`!
    have hsame : LayerFrame.Same ![x, y, z] ![x, y + x, z] := by
      have hspan : Set.range (shift ![x, y, z]) = Set.range (shift ![x, y + x, z]) := by
        ext w
        constructor
        · rintro ⟨m, rfl⟩
          refine ⟨![m 0 - m 1, m 1, m 2], ?_⟩
          simp [shift, Fin.sum_univ_three, sub_smul, smul_add]
        · rintro ⟨m, rfl⟩
          refine ⟨![m 0 + m 1, m 1, m 2], ?_⟩
          simp [shift, Fin.sum_univ_three, add_smul, smul_add]
          abel
      have hcov : covol ![x, y + x, z] = covol ![x, y, z] := by
        unfold covol
        congr 1
        rw [Matrix.det_fin_three, Matrix.det_fin_three]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          inner_add_left, inner_add_right, real_inner_comm]
        ring
      exact ⟨hcov, hspan.symm⟩
    have hn' : NormalFrame D.v ![x, y + x, z] := normal_same hn hsame
    have hspec' : spectrum3 D.v b = Set.range (shift ![x, y + x, z]) := hspec.trans hsame.2.symm
    have hvol' : covol ![x, y + x, z] = 1 / (2 * u) := hsame.1.trans hvol
    have hy' : ∀ n, P.seq (y + x) true n = -P.seq (y + x) false n := by
      intro n
      rw [DoubleStack.seq_add, DoubleStack.seq_add, hyr n, hr1, one_mul, hx n]
      ring
    have hgram' : gramTwo x (y + x) = gramTwo x y := by
      unfold gramTwo
      rw [norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
      ring
    have hred' : ‖z‖ ^ 2 < 1 - u ^ 2 / 16 ∨
        ∃ ξ, NormalIndex D.v x (y + x) z ξ ∧ ‖ξ‖ < 2 ∧
          gramTwo x (y + x) < 3 * (1 - u ^ 2 / 16) / 16 := by
      rcases hred with hl | ⟨ξ, h, hξ, hsmall⟩
      · exact Or.inl hl
      · refine Or.inr ⟨ξ, ⟨h.1, h.2.1, ?_, h.2.2.2⟩, hξ, by rwa [hgram']⟩
        rw [inner_add_right, h.2.2.1, h.2.1, add_zero]
    exact repeated_final_neg P hu hu8 ht hg hp hn' hspec' hvol' hx hy' hred'
  · -- `y` already has sign `-1`!
    have hy' : ∀ n, P.seq y true n = -P.seq y false n := by
      intro n; rw [hyr n, hrm1, neg_one_mul]
    exact repeated_final_neg P hu hu8 ht hg hp hn hspec hvol hx hy' hred

/-- **Theorem 1** (`HeightTransforms.ThreePeriodsEighth`): every translation-bounded
unit-gap configuration with three independent periods of covolume `2u ≤ 2√8` is
congruent to `D₄`, conditional on `K_PartII_Planes` (K, Part II). -/
theorem three_periods_eighth_proof : ThreePeriodsEighth := by
  intro hK X u hu0 hu8 hp ht hg
  have hu8' : u ≤ Real.sqrt 8 := by linarith
  rcases lt_or_ge u 2 with hlt2 | hge2
  · exact varying_classification X u hu0 hlt2 hp.layers ht hg
  rcases le_or_gt u (Real.sqrt 6) with hle6 | hgt6
  · exact period_classification X u hge2 hle6 hp ht hg
  have hu6 : Real.sqrt 6 ≤ u := hgt6.le
  obtain ⟨D, b, ⟨P⟩⟩ := double_stack_eighth hu6 hu8' hp ht hg
  obtain ⟨x, hx, hmin, hbx⟩ := Progression.shortest_in_spectrum P.normal
  rw [P.volume] at hbx
  have hx0 : x ≠ 0 := norm_pos_iff.mp hmin.1
  have hu6_sq : (6 : ℝ) ≤ u ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg 6) hu6 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at this
  have hu8_sq : u ^ 2 ≤ 8 := by
    have := pow_le_pow_left₀ hu0.le hu8' 2
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at this
  have hbx_le : 2 * u ^ 2 * (‖x‖ ^ 2) ^ 3 ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * u) ^ 2)).mp hbx
    nlinarith only [h1]
  have hb_top : ‖x‖ ^ 2 ≤ 7 / 16 := by
    by_contra! hgt
    have hpow : (7 / 16 : ℝ) ^ 3 < (‖x‖ ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    have : (1 : ℝ) < 2 * u ^ 2 * (‖x‖ ^ 2) ^ 3 := by nlinarith only [hu6_sq, hpow]
    linarith only [this, hbx_le]
  rcases lt_or_ge ‖x‖ (Real.sqrt (1 - u ^ 2 / 16) / 2) with hsmall_b | hge_b
  · exact hK X (parallelPlaneLattice_of_small_b P hu6 hu8' ht hg hx hx0
      (fun w hw hw0 => hmin.2 w hw hw0) hsmall_b) ht hg
  -- `b ≥ R / 2`: construct reduced primitive plane `(x, y)` and third generator `z`
  obtain ⟨hr, hv, hspec_rec, _⟩ := reciprocal_frame P.normal
  rw [P.volume, ← one_div] at hv
  rw [← hspec_rec] at hx hmin
  obtain ⟨y₀, hy₀, hy₀_nz, hy₀_red, hy₀_min, _, _, _, _⟩ := frame_minimum hr.2.1 hx hmin
  -- Flip sign of `y₀` if needed so `0 ≤ ⟪y, x⟫_ℝ`
  have hflip : ∃ y : E4, y ∈ Set.range (shift (reciprocal D.v b)) ∧
      shadow x y ≠ 0 ∧
      ‖y‖ ^ 2 ≤ ‖shadow x y‖ ^ 2 + ‖x‖ ^ 2 / 4 ∧
      (∀ w ∈ Set.range (shift (reciprocal D.v b)), shadow x w ≠ 0 → ‖shadow x y‖ ≤ ‖shadow x w‖) ∧
      0 ≤ ⟪y, x⟫_ℝ := by
    rcases le_or_gt 0 ⟪y₀, x⟫_ℝ with hpos | hneg
    · exact ⟨y₀, hy₀, hy₀_nz, hy₀_red, hy₀_min, hpos⟩
    · refine ⟨-y₀, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨m, rfl⟩ := hy₀
        refine ⟨-m, ?_⟩
        simp [shift, Fin.sum_univ_three]
      · rwa [shadow_neg, neg_ne_zero]
      · simpa only [norm_neg, shadow_neg] using hy₀_red
      · intro w hw hw0
        simpa only [shadow_neg, norm_neg] using hy₀_min w hw hw0
      · rw [inner_neg_left]; linarith
  obtain ⟨y, hy, hy_nz, hy_red, hy_min, hy_inn_nonneg⟩ := hflip
  obtain ⟨z, hz_same, _, hz_red, hz_ang1, hz_ang2⟩ := frame_partner hr.2.1 hx hmin hy hy_nz
    (fun w hw hw0 => by
      have h1 := hy_min w hw hw0
      have hpos : 0 < ‖shadow x w‖ := norm_pos_iff.mpr hw0
      linarith only [h1, hpos])
  have hn_xyz : NormalFrame D.v ![x, y, z] := normal_same hr hz_same
  have hvol_xyz : covol ![x, y, z] = 1 / (2 * u) := hz_same.1.trans hv
  have hspec_xyz : spectrum3 D.v b = Set.range (shift ![x, y, z]) := by
    rw [← hspec_rec, ← hz_same.2]
  have hy_spec : y ∈ spectrum3 D.v b := by rw [← hspec_rec]; exact hy
  have hx_spec : x ∈ spectrum3 D.v b := by rw [← hspec_rec]; exact hx
  have hy0 : y ≠ 0 := shadow_ne_label hy_nz
  -- Projection norm identity: `‖y‖² = ‖shadow x y‖² + (⟪y, x⟫ / ‖x‖)²`
  have hpyth : ‖y‖ ^ 2 = ‖shadow x y‖ ^ 2 + (⟪y, x⟫_ℝ / ‖x‖) ^ 2 := by
    have hsh : shadow x y = y - (⟪x, y⟫_ℝ / ‖x‖ ^ 2) • x := rfl
    rw [hsh, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
      real_inner_comm x y]
    have hxpos : ‖x‖ ≠ 0 := hmin.1.ne'
    rw [mul_pow, sq_abs]
    field_simp
    ring
  have hy_inn_hi : 2 * ⟪y, x⟫_ℝ ≤ ‖x‖ ^ 2 := by
    have hsq : (⟪y, x⟫_ℝ / ‖x‖) ^ 2 ≤ (‖x‖ / 2) ^ 2 := by linarith only [hy_red, hpyth]
    have hle : ⟪y, x⟫_ℝ / ‖x‖ ≤ ‖x‖ / 2 := by
      nlinarith only [hsq, hy_inn_nonneg, hmin.1]
    have := (div_le_iff₀ hmin.1).mp hle
    linarith only [this]
  -- Planar Hermite bound: `‖shadow x y‖² ≤ 1 / (√3 u ‖x‖)`
  have hz_mem : z ∈ Set.range (shift (reciprocal D.v b)) :=
    hz_same.2 ▸ LayerFrame.mem ![x, y, z] 2
  have hz_sh_nz : shadow x z ≠ 0 := by
    intro h0
    have htri := reduced_triangle hn_xyz hx0 hvol_xyz
    rw [h0, norm_zero, inner_zero_right] at htri
    have : (1 / (2 * u)) ^ 2 = 0 := by linarith
    have hpos : (0 : ℝ) < (1 / (2 * u)) ^ 2 := by positivity
    linarith
  have hcy_le_cz : ‖shadow x y‖ ≤ ‖shadow x z‖ := hy_min z hz_mem hz_sh_nz
  have hcap : ‖shadow x y‖ ^ 2 ≤ 1 / (Real.sqrt 3 * u * ‖x‖) := by
    have hcap' := cap_of_reduced hu0 hmin.1 (norm_pos_iff.mpr hy_nz) hcy_le_cz
      (reduced_triangle hn_xyz hx0 hvol_xyz)
      (by rw [abs_of_nonneg (mul_nonneg (by norm_num) hz_ang1)]; exact hz_ang2)
    simpa [cap, mul_assoc, mul_comm, mul_left_comm] using hcap'
  have hc_hi : ‖y‖ ^ 2 - (⟪y, x⟫_ℝ / ‖x‖) ^ 2 ≤ 1 / (Real.sqrt 3 * u * ‖x‖) := by
    linarith only [hpyth, hcap]
  -- Spacing and area bounds when `‖z‖² ≥ 1 - u²/16`
  have hlong_props : ‖z‖ ^ 2 < 1 - u ^ 2 / 16 ∨
      ∃ ξ, NormalIndex D.v x y z ξ ∧ ‖ξ‖ < 2 ∧ gramTwo x y < 3 * (1 - u ^ 2 / 16) / 16 := by
    rcases lt_or_ge (‖z‖ ^ 2) (1 - u ^ 2 / 16) with hl | hl
    · exact Or.inl hl
    · obtain ⟨ξ, hξ_idx, hξ_eq⟩ := normal_index hn_xyz
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_idx.nonzero
      have hshadow_z := normal_index_shadow hn_xyz hξ_idx hξ_eq
        (by rw [abs_of_nonneg (mul_nonneg (by norm_num) hz_ang1)]; exact hz_ang2)
      have h4p : 4 * (1 - u ^ 2 / 16) ≤ 4 * (1 / ‖ξ‖) ^ 2 + ‖x‖ ^ 2 + ‖shadow x y‖ ^ 2 := by
        linarith only [hl, hz_red, hshadow_z]
      have hb_lo8 : 1 / Real.sqrt 8 ≤ ‖x‖ := by
        have h1 : (1 / Real.sqrt 8) ^ 2 ≤ (Real.sqrt (1 - u ^ 2 / 16) / 2) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
            div_pow, Real.sq_sqrt (by linarith only [hu8_sq])]
          linarith only [hu8_sq]
        have h2 : 1 / Real.sqrt 8 ≤ Real.sqrt (1 - u ^ 2 / 16) / 2 := by
          nlinarith only [h1, Real.sqrt_nonneg 8, Real.sqrt_nonneg (1 - u ^ 2 / 16)]
        linarith only [h2, hge_b]
      have ⟨_, hd_gt⟩ := last_spacing_eighth hu6 hu8' hb_lo8 hb_top (norm_nonneg _) hcap
        (one_div_pos.mpr hξ_pos) h4p
      have hξ_lt2 : ‖ξ‖ < 2 := by
        have := (lt_div_iff₀ hξ_pos).mp hd_gt
        linarith only [this]
      -- `gramTwo x y = (‖x‖ * ‖shadow x y‖)²` and `1 / ‖ξ‖ = 1 / (2 u ‖x‖ ‖shadow x y‖)`
      have hgram_eq : gramTwo x y = (‖x‖ * ‖shadow x y‖) ^ 2 := by
        rw [gramTwo, ← shadow_gram, mul_pow]
      have hξ_inv : 1 / ‖ξ‖ = 1 / (2 * u * (‖x‖ * ‖shadow x y‖)) := by
        have hprod : (1 / (2 * u)) * ‖ξ‖ = ‖x‖ * ‖shadow x y‖ := by
          rw [← hvol_xyz, hξ_eq, hgram_eq, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        have hpos_bc : 0 < ‖x‖ * ‖shadow x y‖ := mul_pos hmin.1 (norm_pos_iff.mpr hy_nz)
        field_simp at hprod ⊢
        linarith only [hprod]
      have hred_c : 3 * ‖x‖ ^ 2 / 4 ≤ ‖shadow x y‖ ^ 2 := by
        have hxy : ‖x‖ ≤ ‖y‖ := hmin.2 y hy hy0
        have hxy2 : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
        linarith only [hxy2, hy_red]
      have harea := repeated_area_eighth hu6 hu8' hmin.1 (norm_pos_iff.mpr hy_nz) hred_c hcap
        (by rwa [← hξ_inv])
      exact Or.inr ⟨ξ, hξ_idx, hξ_lt2, by rwa [hgram_eq]⟩
  -- Split on `P.τ = 0` vs `P.τ > 0`
  rcases P.lower.eq_or_lt with hτ0 | hτpos
  · have hx_neg : ∀ n, P.seq x true n = -P.seq x false n := fun n =>
      eq_neg_of_add_eq_zero_right (P.short_cancel hge2 ht hg hτ0.symm hx_spec hx0
        (by linarith only [hb_top, hu8_sq]) n)
    have hy_sign := double_second_generator P hu6 hu8' ht hg hτ0.symm hx_spec hx0 hy_spec hy0
      hge_b hb_top hy_inn_nonneg hy_inn_hi hc_hi
    exact repeated_final_eighth P hu6 hu8' ht hg hτ0.symm hn_xyz hspec_xyz hvol_xyz
      hx_neg hy_sign hlong_props
  · have hx_coh := P.short_coherent hge2 ht hg hτpos hx_spec hx0
      (by linarith only [hb_top, hu8_sq])
    have hy_coh := distinct_second_generator P hu6 hu8' ht hg hτpos hx_spec hx0 hy_spec hy0
      hge_b hb_top hy_inn_nonneg hy_inn_hi hc_hi
    have hred_d : ‖z‖ ^ 2 < 1 - u ^ 2 / 16 ∨ ∃ ξ, NormalIndex D.v x y z ξ ∧ ‖ξ‖ < 2 := by
      rcases hlong_props with hl | ⟨ξ, h, hξ, _⟩
      · exact Or.inl hl
      · exact Or.inr ⟨ξ, h, hξ⟩
    exact distinct_final_eighth P hu6 hu8' ht hg hτpos hn_xyz hspec_xyz hvol_xyz
      hx_coh hy_coh hred_d

end HeightTransforms.Section5
