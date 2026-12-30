-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.PlacementRecovery

/-!
# Sections 7.1 & 7.2: Classification of Lattice-Indexed Planes up to Density `δ_*`

Proves that any translation-bounded `UnitGap` configuration projecting into a translate of a
planar lattice of point density `≤ δ_*` is congruent to `D₄`:
1. `dual_lattice_min_ge_one` + `lattice2_covol_ge_alpha` gives `α ≤ δ ≤ δ_*`.
2. `covering_radius_bound_7_1` + `fiber_gap_of_covering` + `planar_density_lower_bound` +
   `cubic_exclusion_7_1` forces `δ = α` (handled by `rigid_of_triangular_transverse`) or `δ = δ_*`.
3. At `δ = δ_*`, `covering_radius_equality_7_1` + `simultaneous_layers_triangular` +
   `modulated_spectrum_exclusion` + `modulated_spectrum_two_points` + `irrational_cStar_phase`
   yields a contradiction via elementary unit-circle algebra (no Kronecker density needed).
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology Classical

/-- Rescale every site position of a planar configuration `N` by a positive factor `r > 0`. -/
private def scaleConfig2 (N : Config2) {r : ℝ} (hr : 0 < r) : Config2 where
  Site := N.Site
  pos i := r • N.pos i
  finite R := by
    refine (N.finite (R / r)).subset fun i hi => ?_
    change ‖r • N.pos i‖ < R at hi
    change ‖N.pos i‖ < R / r
    rw [norm_smul, Real.norm_of_nonneg hr.le] at hi
    exact (lt_div_iff₀ hr).mpr (by linarith)

private theorem scaleConfig2_translationBounded {N : Config2} {r : ℝ} (hr : 0 < r)
    (hb : N.TranslationBounded) : (scaleConfig2 N hr).TranslationBounded := by
  obtain ⟨M, hM⟩ := hb
  let K : ℕ := Nat.ceil (1 / r) + 1
  let G : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))
  refine ⟨G.card * M, fun t => ?_⟩
  let u : E2 := r⁻¹ • t
  have hsub : ((scaleConfig2 N hr).translate t).window 1 ⊆
      G.biUnion fun p => (N.translate (u - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1 := by
    intro i hi
    have hnorm0 := Config2.mem_window.mp hi
    have hnorm : ‖r • N.pos i + t‖ < 1 := hnorm0
    have hdist : ‖N.pos i + u‖ < 1 / r := by
      have h1 : r • (N.pos i + u) = r • N.pos i + t := by
        dsimp only [u]; rw [smul_add, smul_inv_smul₀ hr.ne']
      have h2 : r * ‖N.pos i + u‖ < 1 := by
        have hns : ‖r • (N.pos i + u)‖ = r * ‖N.pos i + u‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr.le]
        rw [← hns, h1]; exact hnorm
      exact (lt_div_iff₀ hr).mpr (by linarith)
    let w : E2 := N.pos i + u
    let p0 : ℤ := ⌊w 0 + 1 / 2⌋
    let p1 : ℤ := ⌊w 1 + 1 / 2⌋
    refine Finset.mem_biUnion.mpr ⟨(p0, p1), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩
      · have hw0 : |w 0| ≤ 1 / r := by
          have := PiLp.norm_apply_le w 0
          rw [Real.norm_eq_abs] at this; exact this.trans hdist.le
        have hK : 1 / r + 1 ≤ (K : ℝ) := by
          dsimp only [K]; push_cast; linarith [Nat.le_ceil (1 / r)]
        constructor
        · exact Int.le_floor.mpr (by rw [Int.cast_neg, Int.cast_natCast]; linarith [(abs_le.mp hw0).1])
        · exact Int.floor_le_iff.mpr (by rw [Int.cast_natCast]; linarith [(abs_le.mp hw0).2])
      · have hw1 : |w 1| ≤ 1 / r := by
          have := PiLp.norm_apply_le w 1
          rw [Real.norm_eq_abs] at this; exact this.trans hdist.le
        have hK : 1 / r + 1 ≤ (K : ℝ) := by
          dsimp only [K]; push_cast; linarith [Nat.le_ceil (1 / r)]
        constructor
        · exact Int.le_floor.mpr (by rw [Int.cast_neg, Int.cast_natCast]; linarith [(abs_le.mp hw1).1])
        · exact Int.floor_le_iff.mpr (by rw [Int.cast_natCast]; linarith [(abs_le.mp hw1).2])
    · refine Config2.mem_window.mpr ?_
      change ‖N.pos i + (u - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])‖ < 1
      have hdiff : N.pos i + (u - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]) =
          w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)] := by dsimp only [w]; abel
      rw [hdiff]
      have h0 : |w 0 - (p0 : ℝ)| ≤ 1 / 2 := by
        have h1 : (p0 : ℝ) ≤ w 0 + 1 / 2 := Int.floor_le _
        have h2 : w 0 + 1 / 2 < (p0 : ℝ) + 1 := Int.lt_floor_add_one _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h1 : |w 1 - (p1 : ℝ)| ≤ 1 / 2 := by
        have h1' : (p1 : ℝ) ≤ w 1 + 1 / 2 := Int.floor_le _
        have h2' : w 1 + 1 / 2 < (p1 : ℝ) + 1 := Int.lt_floor_add_one _
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : ‖w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]‖ ^ 2 ≤ 1 / 2 := by
        rw [norm_sq_e2]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2]
      nlinarith [norm_nonneg (w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])]
  calc
    (((scaleConfig2 N hr).translate t).window 1).card
        ≤ (G.biUnion fun p => (N.translate (u - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ p ∈ G, ((N.translate (u - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ G, M := Finset.sum_le_sum fun p _ => hM _
    _ = G.card * M := by simp

private theorem scaleConfig2_unitGap {N : Config2} {r ρ : ℝ} (hr : 0 < r)
    (hg : N.PlanarGapRadius r ρ) :
    (PlanarWeighted.ofConfig2 (scaleConfig2 N hr)).UnitGap (ρ / r ^ 2) := by
  intro f hfc hfs
  let sm : E2 →L[ℝ] E2 := r⁻¹ • ContinuousLinearMap.id ℝ E2
  have hsm_apply (x : E2) : sm x = r⁻¹ • x := rfl
  have hsm_anti : AntilipschitzWith ‖r‖₊ (sm : E2 → E2) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, hsm_apply, hsm_apply, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hr, coe_nnNorm, Real.norm_of_nonneg hr.le]
    field_simp [hr.ne']; rfl
  let g0 : 𝓢(E2, ℂ) := SchwartzMap.compCLMOfAntilipschitz (𝕜 := ℝ) sm.hasTemperateGrowth hsm_anti f
  let g : 𝓢(E2, ℂ) := (((r ^ 2)⁻¹ : ℝ) : ℂ) • g0
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) r) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    push Not at hx
    have hnorm : 1 ≤ ‖r⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      have : r⁻¹ * r < r⁻¹ * ‖x‖ := mul_lt_mul_of_pos_left hx (inv_pos.mpr hr)
      rw [inv_mul_cancel₀ hr.ne'] at this; exact this.le
    have hfx : f (r⁻¹ • x) = 0 := by
      by_contra hne
      have hmem := hfs (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      linarith
    simp [g, g0, hsm_apply, hfx]
  have hg_tsupp : tsupport g ⊆ Metric.ball (0 : E2) r := by
    have hclosed : IsClosed ((r • ·) '' tsupport f) :=
      (hfc.isCompact.image (continuous_const_smul r)).isClosed
    have hsub1 : Function.support g ⊆ (r • ·) '' tsupport f := by
      intro x hx
      have hfx : f (r⁻¹ • x) ≠ 0 := by
        intro h0; exact hx (by simp [g, g0, hsm_apply, h0])
      exact ⟨r⁻¹ • x, subset_tsupport _ hfx, smul_inv_smul₀ hr.ne' x⟩
    refine (closure_minimal hsub1 hclosed).trans ?_
    rintro _ ⟨u, hu, rfl⟩
    have hmem := hfs hu
    rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have hFg (y : E2) : (𝓕 g) y = (𝓕 f) (r • y) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hmap : Measure.map (fun x : E2 => r⁻¹ • x) volume = ENNReal.ofReal (r ^ 2) • volume := by
      have hfin : Module.finrank ℝ E2 = 2 := by simp [E2]
      have h := Measure.map_addHaar_smul (μ := (volume : Measure E2)) (r := r⁻¹) (inv_ne_zero hr.ne')
      rw [hfin] at h
      convert h using 2
      rw [inv_pow, inv_inv, abs_of_pos (sq_pos_of_pos hr)]
    have hchg : (∫ u : E2, Real.fourierChar (-⟪u, r • y⟫_ℝ) • f u ∂(Measure.map (fun x : E2 => r⁻¹ • x) volume)) =
        ∫ x : E2, Real.fourierChar (-⟪r⁻¹ • x, r • y⟫_ℝ) • f (r⁻¹ • x) := by
      refine MeasureTheory.integral_map (by fun_prop) ?_
      have h1 : Continuous (fun u : E2 => Real.fourierChar (-⟪u, r • y⟫_ℝ)) :=
        Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))
      exact (h1.smul f.continuous).aestronglyMeasurable
    have hin (x : E2) : ⟪r⁻¹ • x, r • y⟫_ℝ = ⟪x, y⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right]; simp [hr.ne']
    have hsimp : (∫ x : E2, Real.fourierChar (-⟪x, y⟫_ℝ) • g x) =
        (((r ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x : E2, Real.fourierChar (-⟪r⁻¹ • x, r • y⟫_ℝ) • f (r⁻¹ • x) := by
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext x
      rw [hin x]
      change Real.fourierChar (-⟪x, y⟫_ℝ) • ((((r ^ 2)⁻¹ : ℝ) : ℂ) * f (r⁻¹ • x)) = _
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hsimp, ← hchg, hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg r)]
    simp only [Complex.real_smul]
    rw [← mul_assoc]
    have hmul : (((r ^ 2)⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (sq_pos_of_pos hr).ne', Complex.ofReal_one]
    rw [hmul, one_mul]
  have hsum := hg g hg_supp hg_tsupp
  have heq_fn : (fun i : N.Site => (𝓕 g) (N.pos i)) =
      fun i : (scaleConfig2 N hr).Site =>
        ((PlanarWeighted.ofConfig2 (scaleConfig2 N hr)).w i : ℂ) * (𝓕 f) ((scaleConfig2 N hr).pos i) := by
    funext i
    simp [PlanarWeighted.ofConfig2, scaleConfig2, hFg]
  have hg0 : ((ρ : ℂ) * g 0) = ((ρ / r ^ 2 : ℝ) : ℂ) * f 0 := by
    change (ρ : ℂ) * ((((r ^ 2)⁻¹ : ℝ) : ℂ) * f (r⁻¹ • 0)) = _
    rw [smul_zero]; push_cast; ring
  rw [heq_fn, hg0] at hsum
  exact hsum

/-- Elementary unit-circle algebra (Section 7.2, zero Kronecker density):
if `‖z‖ = 1` has infinite order (`z^m ≠ 1` for `m ≠ 0`) and `‖A z^k + B z^{-k}‖ ∈ {0, 1}` for
all `k : ℤ`, then `A = 0 ∨ B = 0`. -/
private theorem unit_circle_zero_or_one_pure {z A B : ℂ}
    (hz : ‖z‖ = 1) (hord : ∀ m : ℤ, m ≠ 0 → z ^ m ≠ 1)
    (hval : ∀ k : ℤ, ‖A * z ^ k + B * z ^ (-k)‖ = 0 ∨ ‖A * z ^ k + B * z ^ (-k)‖ = 1) :
    A = 0 ∨ B = 0 := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hA, hB⟩
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; norm_num at hz
  have hzc : starRingEnd ℂ z = z⁻¹ := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hzc_zpow (k : ℤ) : starRingEnd ℂ (z ^ k) = z ^ (-k) := by
    rw [map_zpow₀, hzc, inv_zpow', zpow_neg]
  let t : ℂ := z ^ (2 : ℤ)
  have ht0 : t ≠ 0 := zpow_ne_zero 2 hz0
  have ht_pow (k : ℤ) : t ^ k = z ^ (2 * k) := by dsimp only [t]; rw [← zpow_mul]
  let w : ℂ := A * starRingEnd ℂ B
  have hw0 : w ≠ 0 := mul_ne_zero hA (by simpa using hB)
  have hwc0 : starRingEnd ℂ w ≠ 0 := by simpa using hw0
  let p : ℂ := ((‖A‖ ^ 2 + ‖B‖ ^ 2 : ℝ) : ℂ)
  let q : ℤ → ℂ := fun k => p + w * t ^ k + starRingEnd ℂ w * t ^ (-k)
  have hq_eq (k : ℤ) : q k = ((‖A * z ^ k + B * z ^ (-k)‖ ^ 2 : ℝ) : ℂ) := by
    have hnsq : ((‖A * z ^ k + B * z ^ (-k)‖ ^ 2 : ℝ) : ℂ) =
        (A * z ^ k + B * z ^ (-k)) * starRingEnd ℂ (A * z ^ k + B * z ^ (-k)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnsq, map_add, map_mul, map_mul, hzc_zpow k, hzc_zpow (-k), neg_neg]
    have hA2 : A * starRingEnd ℂ A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hB2 : B * starRingEnd ℂ B = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : z ^ k * z ^ (-k) = 1 := by rw [← zpow_add₀ hz0, add_neg_cancel, zpow_zero]
    have h2 : z ^ (-k) * z ^ k = 1 := by rw [← zpow_add₀ hz0, neg_add_cancel, zpow_zero]
    have h3 : z ^ k * z ^ k = t ^ k := by rw [ht_pow, ← zpow_add₀ hz0]; congr 1; ring
    have h4 : z ^ (-k) * z ^ (-k) = t ^ (-k) := by rw [ht_pow, ← zpow_add₀ hz0]; congr 1; ring
    dsimp only [q, p, w]
    rw [map_mul, starRingEnd_self_apply, Complex.ofReal_add, ← hA2, ← hB2]
    linear_combination -A * starRingEnd ℂ A * h1 - B * starRingEnd ℂ B * h2 -
      A * starRingEnd ℂ B * h3 - B * starRingEnd ℂ A * h4
  have hq01 (k : ℤ) : q k = 0 ∨ q k = 1 := by
    rw [hq_eq k]
    rcases hval k with h0 | h1
    · left; rw [h0]; simp
    · right; rw [h1]; simp
  -- If `q a = q b` for `a ≠ b`, then `w = conj w * t ^ (-(a + b))`.
  have heq_imp {a b : ℤ} (hab : a ≠ b) (hqab : q a = q b) :
      w = starRingEnd ℂ w * t ^ (-(a + b)) := by
    have hsub : w * (t ^ a - t ^ b) + starRingEnd ℂ w * (t ^ (-a) - t ^ (-b)) = 0 := by
      dsimp only [q] at hqab; linear_combination hqab
    have hinv_diff : t ^ (-a) - t ^ (-b) = -(t ^ (-(a + b)) * (t ^ a - t ^ b)) := by
      have h1 : t ^ (-(a + b)) * t ^ a = t ^ (-b) := by
        rw [← zpow_add₀ ht0]; congr 1; ring
      have h2 : t ^ (-(a + b)) * t ^ b = t ^ (-a) := by
        rw [← zpow_add₀ ht0]; congr 1; ring
      linear_combination h1 - h2
    rw [hinv_diff] at hsub
    have hfac : (w - starRingEnd ℂ w * t ^ (-(a + b))) * (t ^ a - t ^ b) = 0 := by
      linear_combination hsub
    have htdiff : t ^ a - t ^ b ≠ 0 := by
      intro h0
      have htab : t ^ a = t ^ b := sub_eq_zero.mp h0
      have hpow1 : t ^ (a - b) = 1 := by
        rw [zpow_sub₀ ht0, htab, div_self (zpow_ne_zero b ht0)]
      rw [ht_pow] at hpow1
      exact hord (2 * (a - b)) (by omega) hpow1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right htdiff)
  -- Three distinct indices `a, b, c` with `q a = q b = q c` immediately contradict `hord`!
  have hno_triple {a b c : ℤ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (h1 : q a = q b) (h2 : q a = q c) : False := by
    have hw1 := heq_imp hab h1
    have hw2 := heq_imp hac h2
    have hteq : t ^ (-(a + b)) = t ^ (-(a + c)) := mul_left_cancel₀ hwc0 (hw1.symm.trans hw2)
    have hpow1 : t ^ (c - b) = 1 := by
      have : t ^ (-(a + b)) / t ^ (-(a + c)) = 1 := by rw [hteq, div_self (zpow_ne_zero _ ht0)]
      rw [← zpow_sub₀ ht0] at this
      convert this using 2; ring
    rw [ht_pow] at hpow1
    exact hord (2 * (c - b)) (by omega) hpow1
  -- Pigeonhole on `k = 0, 1, 2, 3, 4`!
  let S : Finset ℤ := {0, 1, 2, 3, 4}
  let S0 : Finset ℤ := S.filter (fun k => q k = 0)
  let S1 : Finset ℤ := S.filter (fun k => ¬q k = 0)
  have hsum_card : S0.card + S1.card = 5 := by
    dsimp only [S0, S1]
    rw [Finset.card_filter_add_card_filter_not]
    decide
  have hge3 : 3 ≤ S0.card ∨ 3 ≤ S1.card := by omega
  rcases hge3 with h0 | h1
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < S0.card)
    have qa : q a = 0 := (Finset.mem_filter.mp ha).2
    have qb : q b = 0 := (Finset.mem_filter.mp hb).2
    have qc : q c = 0 := (Finset.mem_filter.mp hc).2
    exact hno_triple hab hac hbc (qa.trans qb.symm) (qa.trans qc.symm)
  · obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < S1.card)
    have qa : q a = 1 := (hq01 a).resolve_left (Finset.mem_filter.mp ha).2
    have qb : q b = 1 := (hq01 b).resolve_left (Finset.mem_filter.mp hb).2
    have qc : q c = 1 := (hq01 c).resolve_left (Finset.mem_filter.mp hc).2
    exact hno_triple hab hac hbc (qa.trans qb.symm) (qa.trans qc.symm)

/-- Section 7.2: exclude the endpoint `covol2 (dualBasis2 b) = deltaStar` by deriving a
contradiction from simultaneous triangular horizontal averaging, covering-radius equality, and
an irrational-angle infinite-order character on the transverse lattice. -/
private theorem exclude_cStar_endpoint
    (hPack : PlanarPackingCert)
    {X' : Config} {b : Fin 2 → E2}
    (hbX' : X'.TranslationBounded) (hgX' : X'.UnitGap)
    (hb : LinearIndependent ℝ b)
    (hproj' : ∀ i : X'.Site, ∃ n : Fin 2 → ℤ, projY (X'.pos i) = shift2 b n)
    (hΛ_min : ∀ m : Fin 2 → ℤ, m ≠ 0 → 1 ≤ ‖shift2 (dualBasis2 b) m‖)
    (hδ_eq : covol2 (dualBasis2 b) = deltaStar) :
    False := by
  let Λ : Fin 2 → E2 := dualBasis2 b
  have hΛ_lin : LinearIndependent ℝ Λ := dualBasis2_linIndep hb
  have hΛ_cov : covol2 Λ = (covol2 b)⁻¹ := covol2_dualBasis2 hb
  have hcStar_pos : 0 < cStar := by
    unfold cStar
    have : (3 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hcStar_sq : 1 - deltaStar ^ 2 = cStar ^ 2 := by
    unfold deltaStar cStar
    have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  let d : ℝ := Real.sqrt (1 / (2 * (1 + cStar)))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = 1 / (2 * (1 + cStar)) := Real.sq_sqrt (by positivity)
  have hd_lt1 : d < 1 := by
    have hlt : d ^ 2 < 1 := by rw [hd_sq, div_lt_one (by positivity)]; linarith
    nlinarith
  have hcov_d : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 Λ m‖ ≤ d := by
    intro η
    obtain ⟨m, hm⟩ := covering_radius_bound_7_1 hΛ_lin hΛ_min (hδ_eq.le) η
    have hc_eq : Real.sqrt (1 - covol2 Λ ^ 2) = cStar := by
      rw [show covol2 Λ = deltaStar from hδ_eq, hcStar_sq, Real.sqrt_sq hcStar_pos.le]
    rw [hc_eq] at hm
    exact ⟨m, by nlinarith [norm_nonneg (η - shift2 Λ m), hd_sq]⟩
  let r : ℝ := Real.sqrt (1 - d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hsat : (covol2 b)⁻¹ * (1 - d ^ 2) = 1 / Real.sqrt 3 := by
    rw [← hΛ_cov, show covol2 Λ = deltaStar from hδ_eq, hd_sq]
    have hroot : 6 * cStar ^ 2 + 3 * cStar - 1 = 0 := by
      unfold cStar
      have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hsq : (deltaStar * (1 - 1 / (2 * (1 + cStar)))) ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have h1 : deltaStar ^ 2 = 1 - cStar ^ 2 := by linarith
      rw [h1]
      have h1c : 1 + cStar ≠ 0 := by linarith
      field_simp [h1c]
      linear_combination (1 + cStar) * (1 - 2 * cStar) * hroot
    have hlhs_nn : 0 ≤ deltaStar * (1 - 1 / (2 * (1 + cStar))) := by
      have : 0 ≤ 1 - 1 / (2 * (1 + cStar)) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      exact mul_nonneg (Real.sqrt_nonneg _) this
    nlinarith [show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]
  obtain ⟨xseq, X_lim, H, t, _, hb_lim, hg_lim, hproj_lim, hfib_lim⟩ :=
    simultaneous_layers_triangular hPack hbX' hgX' hb hproj' hd_pos.le hd_lt1 hcov_d hsat
  obtain ⟨H0d, hH0d_tri, hH0d_range⟩ := (hfib_lim 0).1.dual
  have hm_eq : 2 / (Real.sqrt 3 * (2 / Real.sqrt 3 / r)) = r := by
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3ne, hr_pos.ne']
  have hH0d_tri' : IsTriangularLattice2 H0d r := by
    have h' : IsTriangularLattice2 H0d (2 / (Real.sqrt 3 * (2 / Real.sqrt 3 / r))) := hH0d_tri
    rwa [hm_eq] at h'
  let ξ₁ : E2 := H0d 0
  let ξ₂ : E2 := H0d 1
  let ξ₃ : E2 := -(ξ₁ + ξ₂)
  have hξ₁_norm : ‖ξ₁‖ = r := hH0d_tri'.2.1
  have hξ₂_norm : ‖ξ₂‖ = r := hH0d_tri'.2.2.1
  have hξ₃_norm : ‖ξ₃‖ = r := by
    have hsq : ‖ξ₃‖ ^ 2 = r ^ 2 := by
      dsimp only [ξ₃]; rw [norm_neg, norm_add_sq_real, hH0d_tri'.2.1, hH0d_tri'.2.2.1, hH0d_tri'.2.2.2]
      ring
    nlinarith only [hsq, norm_nonneg ξ₃, hr_pos]
  have hξ₁_mem : ξ₁ ∈ Set.range (shift2 (dualBasis2 (H 0))) := by
    rw [← hH0d_range]; exact ⟨![1, 0], by simp [shift2, ξ₁]⟩
  have hξ₂_mem : ξ₂ ∈ Set.range (shift2 (dualBasis2 (H 0))) := by
    rw [← hH0d_range]; exact ⟨![0, 1], by simp [shift2, ξ₂]⟩
  have hξ₃_mem : ξ₃ ∈ Set.range (shift2 (dualBasis2 (H 0))) := by
    rw [← hH0d_range]; exact ⟨![-1, -1], by simp [shift2, ξ₃, ξ₁, ξ₂]; abel⟩
  by_cases hex : ∃ x : E2, ∀ m : Fin 2 → ℤ, 1 / (2 * (1 + cStar)) ≤ ‖x - shift2 Λ m‖ ^ 2
  · obtain ⟨Λ', hΛ'_lin, hΛ'_range, hΛ'0, hΛ'1, hΛ'in, hfar⟩ :=
      covering_radius_equality_7_1 hΛ_lin hΛ_min hδ_eq hex
    let ζ : E2 := (1 / (2 * (1 + cStar))) • (Λ' 0 + Λ' 1)
    let b' : Fin 2 → E2 := dualBasis2 Λ'
    have hb'_lin : LinearIndependent ℝ b' := dualBasis2_linIndep hΛ'_lin
    have hdual_b' : dualBasis2 b' = Λ' := dualBasis2_dualBasis2 hΛ'_lin
    have hrange_b : Set.range (shift2 b') = Set.range (shift2 b) :=
      shift2_range_eq_of_dual_range_eq hb'_lin hb (by rw [hdual_b']; exact hΛ'_range)
    have hsh_inj {b₀ : Fin 2 → E2} (hb₀ : LinearIndependent ℝ b₀) : Function.Injective (shift2 b₀) := by
      intro n m hnm
      have h0 : shift2 b₀ (n - m) = 0 := by
        have : shift2 b₀ (n - m) = shift2 b₀ n - shift2 b₀ m := by simp [shift2]; module
        rw [this, hnm, sub_self]
      have hlin := Fintype.linearIndependent_iff.mp hb₀ (fun i => ((n - m) i : ℝ))
        (by simpa [shift2, Fin.sum_univ_two] using h0)
      funext i
      have : ((n i - m i : ℤ) : ℝ) = 0 := by simpa using hlin i
      have : n i - m i = 0 := Int.cast_eq_zero.mp this
      omega
    have hex_eB (n : Fin 2 → ℤ) : ∃ m : Fin 2 → ℤ, shift2 b' n = shift2 b m := by
      have : shift2 b' n ∈ Set.range (shift2 b) := by rw [← hrange_b]; exact ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := this; exact ⟨m, hm.symm⟩
    choose toB htoB using hex_eB
    have htoB_bij : Function.Bijective toB := by
      constructor
      · intro n₁ n₂ h
        exact hsh_inj hb'_lin (by rw [htoB n₁, htoB n₂, h])
      · intro m
        have : shift2 b m ∈ Set.range (shift2 b') := by rw [hrange_b]; exact ⟨m, rfl⟩
        obtain ⟨n, hn⟩ := this
        exact ⟨n, hsh_inj hb (by rw [← htoB n, hn])⟩
    let eB : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.ofBijective toB htoB_bij
    have heB_eq (n : Fin 2 → ℤ) : shift2 b' n = shift2 b (eB n) := htoB n
    have heB0 : eB 0 = 0 := hsh_inj hb (by rw [← heB_eq 0]; simp [shift2])
    let θ : ℝ := 1 / (2 * (1 + cStar))
    have hθ_irr : Irrational θ := irrational_cStar_phase
    have h2ζ : (2 : ℝ) • ζ ∉ Set.range (shift2 (dualBasis2 b')) := by
      rw [hdual_b']
      rintro ⟨m, hm⟩
      have h0 := congrArg (fun v : E2 => ⟪v, b' 0⟫_ℝ) hm
      have hleft : ⟪shift2 Λ' m, b' 0⟫_ℝ = (m 0 : ℝ) := by
        unfold shift2; rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp only [RCLike.conj_to_real, b', dualBasis2_inner hΛ'_lin]; norm_num
      have hright : ⟪(2 : ℝ) • ζ, b' 0⟫_ℝ = 2 * θ := by
        dsimp only [ζ, θ]
        rw [inner_smul_left, inner_smul_left, inner_add_left]
        simp only [RCLike.conj_to_real, b', dualBasis2_inner hΛ'_lin]; norm_num
      rw [hleft, hright] at h0
      exact hθ_irr ⟨(m 0 : ℚ) / 2, by push_cast; linarith⟩
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = 1 := by
      have : (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      dsimp only [z]; rw [this, Complex.norm_exp_ofReal_mul_I]
    have hz_ord : ∀ m : ℤ, m ≠ 0 → z ^ m ≠ 1 := by
      intro m hm hpow
      have hexp : z ^ m = Complex.exp (((m : ℝ) * θ : ℝ) * (2 * Real.pi * Complex.I)) := by
        dsimp only [z]; rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
      rw [hexp, Complex.exp_eq_one_iff] at hpow
      obtain ⟨k, hk⟩ := hpow
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
        exact mul_ne_zero this Complex.I_ne_zero
      have hkeq : (((m : ℝ) * θ : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
        apply mul_right_cancel₀ h2piI
        simpa [mul_assoc] using hk
      have hreal : (m : ℝ) * θ = (k : ℝ) := Complex.ofReal_injective hkeq
      have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact hθ_irr ⟨(k : ℚ) / (m : ℚ), by push_cast; field_simp [hm0]; linarith⟩
    have hpure (ξ : E2) (hξ_norm : ‖ξ‖ = r) (hξ_mem : ξ ∈ Set.range (shift2 (dualBasis2 (H 0)))) :
        ∃ (c_ξ : ℂ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
          ∀ n : Fin 2 → ℤ,
            (ξ ∈ Set.range (shift2 (dualBasis2 (H (eB n)))) ∧
              Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ)) =
                c_ξ * Complex.exp ((ε : ℂ) * (2 * Real.pi * Complex.I * (⟪ζ, shift2 b' n⟫_ℝ : ℂ)))) := by
      let a : (Fin 2 → ℤ) → ℂ := fun m =>
        if ξ ∈ Set.range (shift2 (dualBasis2 (H m))) then
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t m⟫_ℝ : ℂ))
        else 0
      let a' : (Fin 2 → ℤ) → ℂ := fun n => a (eB n)
      have ha'_bd : ∃ M : ℝ, ∀ n, ‖a' n‖ ≤ M := by
        refine ⟨1, fun n => ?_⟩
        dsimp only [a', a]
        split
        · have : (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ)) =
              ((-2 * Real.pi * ⟪ξ, t (eB n)⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        · simp
      have ha'_spec : ∀ φ : 𝓢(E2, ℂ), HasCompactSupport φ →
          (∀ η ∈ tsupport φ, ∀ m : Fin 2 → ℤ,
            η ≠ ζ + shift2 (dualBasis2 b') m ∧ η ≠ -ζ + shift2 (dualBasis2 b') m) →
          HasSum (fun n : Fin 2 → ℤ => a' n * (𝓕 φ) (shift2 b' n)) 0 := by
        intro φ hφc hφs
        have hcov_strict : ∀ η ∈ tsupport φ, ∃ m : Fin 2 → ℤ, ‖η - shift2 Λ m‖ < d := by
          intro η hη
          by_contra hall
          push Not at hall
          have hfar_η : ∀ m : Fin 2 → ℤ, 1 / (2 * (1 + cStar)) ≤ ‖η - shift2 Λ' m‖ ^ 2 := by
            intro m
            have hmem : shift2 Λ' m ∈ Set.range (shift2 Λ) := by rw [← hΛ'_range]; exact ⟨m, rfl⟩
            obtain ⟨k, hk⟩ := hmem
            rw [← hk, ← hd_sq]
            have := hall k
            nlinarith [norm_nonneg (η - shift2 Λ k), hd_pos]
          obtain ⟨m, hm⟩ := hfar η hfar_η
          have hne := hφs η hη m
          rw [hdual_b'] at hne
          rcases hm with h1 | h2
          · exact hne.1 h1
          · exact hne.2 h2
        have hsum_orig := modulated_spectrum_exclusion hb_lim hg_lim hb hd_pos hd_lt1 H t
          hproj_lim hfib_lim ξ hξ_norm φ hφc hcov_strict
        have hcomp := (Equiv.hasSum_iff eB).mpr hsum_orig
        convert hcomp using 1
        funext n; simp [a', a, heB_eq n]
      obtain ⟨A, B, hAB⟩ := modulated_spectrum_two_points hb'_lin h2ζ ha'_bd ha'_spec
      have hχ_k (k : ℤ) :
          Complex.exp (2 * Real.pi * Complex.I * (⟪ζ, shift2 b' ![k, 0]⟫_ℝ : ℂ)) = z ^ k := by
        have hin : ⟪ζ, shift2 b' ![k, 0]⟫_ℝ = (k : ℝ) * θ := by
          dsimp only [ζ, θ]; unfold shift2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_smul, add_zero,
            inner_smul_left, inner_smul_right, inner_add_left, RCLike.conj_to_real,
            b', dualBasis2_inner hΛ'_lin]
          norm_num
        rw [hin]; dsimp only [z]; rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
      have hχ_neg_k (k : ℤ) :
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, shift2 b' ![k, 0]⟫_ℝ : ℂ)) = z ^ (-k) := by
        have hin : ⟪ζ, shift2 b' ![k, 0]⟫_ℝ = (k : ℝ) * θ := by
          dsimp only [ζ, θ]; unfold shift2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_smul, add_zero,
            inner_smul_left, inner_smul_right, inner_add_left, RCLike.conj_to_real,
            b', dualBasis2_inner hΛ'_lin]
          norm_num
        rw [hin]; dsimp only [z]; rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
      have hval_k (k : ℤ) : ‖A * z ^ k + B * z ^ (-k)‖ = 0 ∨ ‖A * z ^ k + B * z ^ (-k)‖ = 1 := by
        have heq := hAB ![k, 0]
        rw [hχ_k k, hχ_neg_k k] at heq
        rw [← heq]
        dsimp only [a', a]
        split
        · right
          have : (-2 * Real.pi * Complex.I * (⟪ξ, t (eB ![k, 0])⟫_ℝ : ℂ)) =
              ((-2 * Real.pi * ⟪ξ, t (eB ![k, 0])⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        · left; simp
      have h0_norm : ‖a' 0‖ = 1 := by
        dsimp only [a', a]; rw [heB0, ite_eq_left hξ_mem]
        have : (-2 * Real.pi * Complex.I * (⟪ξ, t 0⟫_ℝ : ℂ)) =
            ((-2 * Real.pi * ⟪ξ, t 0⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rcases unit_circle_zero_or_one_pure hz_norm hz_ord hval_k with hA0 | hB0
      · refine ⟨B, -1, Or.inr rfl, fun n => ?_⟩
        have hn := hAB n
        rw [hA0, zero_mul, zero_add] at hn
        have hB_norm : ‖B‖ = 1 := by
          have h0 := hAB 0
          rw [hA0, zero_mul, zero_add] at h0
          simp only [shift2, Pi.zero_apply, Int.cast_zero, zero_smul, add_zero, inner_zero_right,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
          rw [← h0]; exact h0_norm
        have han_ne : a' n ≠ 0 := by
          rw [hn]; refine mul_ne_zero (fun h => by rw [h, norm_zero] at hB_norm; norm_num at hB_norm)
            (Complex.exp_ne_zero _)
        have hmem : ξ ∈ Set.range (shift2 (dualBasis2 (H (eB n)))) := by
          by_contra hnot; exact han_ne (by dsimp only [a', a]; exact ite_eq_right hnot)
        refine ⟨hmem, ?_⟩
        have heq : a' n = Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ)) := by
          dsimp only [a', a]; exact ite_eq_left hmem
        rw [← heq, hn]; congr 2; push_cast; ring
      · refine ⟨A, 1, Or.inl rfl, fun n => ?_⟩
        have hn := hAB n
        rw [hB0, zero_mul, add_zero] at hn
        have hA_norm : ‖A‖ = 1 := by
          have h0 := hAB 0
          rw [hB0, zero_mul, add_zero] at h0
          simp only [shift2, Pi.zero_apply, Int.cast_zero, zero_smul, add_zero, inner_zero_right,
            Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
          rw [← h0]; exact h0_norm
        have han_ne : a' n ≠ 0 := by
          rw [hn]; refine mul_ne_zero (fun h => by rw [h, norm_zero] at hA_norm; norm_num at hA_norm)
            (Complex.exp_ne_zero _)
        have hmem : ξ ∈ Set.range (shift2 (dualBasis2 (H (eB n)))) := by
          by_contra hnot; exact han_ne (by dsimp only [a', a]; exact ite_eq_right hnot)
        refine ⟨hmem, ?_⟩
        have heq : a' n = Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ)) := by
          dsimp only [a', a]; exact ite_eq_left hmem
        rw [← heq, hn]; congr 2; push_cast; ring
    obtain ⟨c₁, ε₁, hε₁, h1⟩ := hpure ξ₁ hξ₁_norm hξ₁_mem
    obtain ⟨c₂, ε₂, hε₂, h2⟩ := hpure ξ₂ hξ₂_norm hξ₂_mem
    obtain ⟨c₃, ε₃, hε₃, h3⟩ := hpure ξ₃ hξ₃_norm hξ₃_mem
    have hprod (n : Fin 2 → ℤ) :
        c₁ * c₂ * c₃ *
          Complex.exp (((ε₁ + ε₂ + ε₃ : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (⟪ζ, shift2 b' n⟫_ℝ : ℂ))) = 1 := by
      have he1 := (h1 n).2
      have he2 := (h2 n).2
      have he3 := (h3 n).2
      have hsum_exp :
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t (eB n)⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₂, t (eB n)⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₃, t (eB n)⟫_ℝ : ℂ)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        have hξsum : ⟪ξ₁, t (eB n)⟫_ℝ + ⟪ξ₂, t (eB n)⟫_ℝ + ⟪ξ₃, t (eB n)⟫_ℝ = 0 := by
          dsimp only [ξ₃]; rw [inner_neg_left, inner_add_left]; ring
        have harg : -2 * Real.pi * Complex.I * (⟪ξ₁, t (eB n)⟫_ℝ : ℂ) +
            -2 * Real.pi * Complex.I * (⟪ξ₂, t (eB n)⟫_ℝ : ℂ) +
            -2 * Real.pi * Complex.I * (⟪ξ₃, t (eB n)⟫_ℝ : ℂ) = 0 := by
          have : ((⟪ξ₁, t (eB n)⟫_ℝ + ⟪ξ₂, t (eB n)⟫_ℝ + ⟪ξ₃, t (eB n)⟫_ℝ : ℝ) : ℂ) = 0 := by
            rw [hξsum, Complex.ofReal_zero]
          push_cast at this
          linear_combination -2 * Real.pi * Complex.I * this
        rw [harg, Complex.exp_zero]
      rw [he1, he2, he3] at hsum_exp
      rw [← hsum_exp]
      have hexp_mul :
          Complex.exp (((ε₁ + ε₂ + ε₃ : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (⟪ζ, shift2 b' n⟫_ℝ : ℂ))) =
          Complex.exp ((ε₁ : ℂ) * (2 * Real.pi * Complex.I * (⟪ζ, shift2 b' n⟫_ℝ : ℂ))) *
          Complex.exp ((ε₂ : ℂ) * (2 * Real.pi * Complex.I * (⟪ζ, shift2 b' n⟫_ℝ : ℂ))) *
          Complex.exp ((ε₃ : ℂ) * (2 * Real.pi * Complex.I * (⟪ζ, shift2 b' n⟫_ℝ : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_mul]; ring
    have hc123 : c₁ * c₂ * c₃ = 1 := by
      have h0 := hprod 0
      simp only [shift2, Pi.zero_apply, Int.cast_zero, zero_smul, add_zero, inner_zero_right,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h0
      exact h0
    have h10 := hprod ![1, 0]
    rw [hc123, one_mul] at h10
    have hin10 : ⟪ζ, shift2 b' ![1, 0]⟫_ℝ = θ := by
      dsimp only [ζ, θ]; unfold shift2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
        one_smul, zero_smul, add_zero, inner_smul_left, inner_add_left, RCLike.conj_to_real,
        b', dualBasis2_inner hΛ'_lin]
      norm_num
    rw [hin10] at h10
    have hz_pow : z ^ (ε₁ + ε₂ + ε₃) = 1 := by
      dsimp only [z]; rw [← Complex.exp_intCast_mul]; exact h10
    have hne_odd : ε₁ + ε₂ + ε₃ ≠ 0 := by rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;> omega
    exact hz_ord (ε₁ + ε₂ + ε₃) hne_odd hz_pow
  · push Not at hex
    have hcov_strict : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 Λ m‖ < d := by
      intro η
      obtain ⟨m, hm⟩ := hex η
      refine ⟨m, ?_⟩
      rw [← hd_sq] at hm
      nlinarith [norm_nonneg (η - shift2 Λ m), hd_pos]
    have hmin_d : ∀ m : Fin 2 → ℤ, m ≠ 0 → d ≤ ‖shift2 Λ m‖ := fun m hm =>
      hd_lt1.le.trans (hΛ_min m hm)
    obtain ⟨g, hgc, hgs, _, hgF⟩ := cardinal_test_2d hb hd_pos hmin_d hcov_strict
    have hspec := modulated_spectrum_exclusion hb_lim hg_lim hb hd_pos hd_lt1 H t
      hproj_lim hfib_lim ξ₁ hξ₁_norm g hgc (fun η _ => hcov_strict η)
    have hsum_single : HasSum (fun n : Fin 2 → ℤ =>
        (if ξ₁ ∈ Set.range (shift2 (dualBasis2 (H n))) then
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t n⟫_ℝ : ℂ))
        else 0) * (𝓕 g) (shift2 b n))
        (Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t 0⟫_ℝ : ℂ))) := by
      have h0 : HasSum (fun n : Fin 2 → ℤ => if n = 0 then
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t 0⟫_ℝ : ℂ)) else 0)
          (Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t 0⟫_ℝ : ℂ))) := hasSum_ite_eq 0 _
      convert h0 using 1
      funext n
      rw [hgF n]
      by_cases hn : n = 0
      · subst hn; simp [hξ₁_mem]
      · simp [hn]
    have hzero : Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t 0⟫_ℝ : ℂ)) = 0 :=
      hsum_single.unique hspec
    exact Complex.exp_ne_zero _ hzero

/-- **Sections 7.1 & 7.2 classification theorem:**
any translation-bounded `UnitGap` configuration projecting into a translate of a planar lattice
of point density `(covol2 b)⁻¹ ≤ deltaStar` is congruent to `D₄`. -/
theorem rigid_of_lattice_transverse
    (hPack : PlanarPackingCert) (hBall : OneBallRigidity)
    {X : Config} {b : Fin 2 → E2} {t₀ : E2}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hb : LinearIndependent ℝ b)
    (hdens : (covol2 b)⁻¹ ≤ deltaStar)
    (hproj : ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (X.pos i) = t₀ + shift2 b n) :
    X.Rigid := by
  -- Step 1: Translate `X` by `-combine2 0 t₀` so `t₀ = 0`.
  let X' : Config := X.translate (-combine2 0 t₀)
  have hbX' : X'.TranslationBounded := hbX.translate (-combine2 0 t₀)
  have hgX' : X'.UnitGap := hgX.translate (-combine2 0 t₀)
  have hproj' : ∀ i : X'.Site, ∃ n : Fin 2 → ℤ, projY (X'.pos i) = shift2 b n := by
    intro i
    obtain ⟨n, hn⟩ := hproj i
    refine ⟨n, ?_⟩
    change projY (X.pos i + -combine2 0 t₀) = shift2 b n
    have hpy : projY (X.pos i + -combine2 0 t₀) = projY (X.pos i) - t₀ := by
      ext j; fin_cases j <;> simp [projY, combine2, sub_eq_add_neg]
    rw [hpy, hn]; abel
  -- Suffices to prove `X'.Rigid`.
  suffices hrig' : X'.Rigid by
    have h1 := hrig'.translate (combine2 0 t₀)
    have heq : X'.translate (combine2 0 t₀) = X := by
      dsimp only [X']; rw [Config.translate_add, neg_add_cancel, Config.translate_zero]
    rwa [heq] at h1
  -- Step 2: Dual lattice `Λ = dualBasis2 b` has `min ≥ 1` and `α ≤ covol2 Λ ≤ δ_*`.
  let Λ : Fin 2 → E2 := dualBasis2 b
  have hΛ_lin : LinearIndependent ℝ Λ := dualBasis2_linIndep hb
  have hΛ_cov : covol2 Λ = (covol2 b)⁻¹ := covol2_dualBasis2 hb
  have hΛ_min : ∀ m : Fin 2 → ℤ, m ≠ 0 → 1 ≤ ‖shift2 Λ m‖ :=
    dual_lattice_min_ge_one hbX' hgX' hb hproj'
  have hα_le : alpha ≤ covol2 Λ := lattice2_covol_ge_alpha hΛ_lin hΛ_min
  have hΛ_le : covol2 Λ ≤ deltaStar := by rw [hΛ_cov]; exact hdens
  -- Step 3: Covering radius bound (5) + fiber gap + planar density lower bound + cubic exclusion.
  let c : ℝ := Real.sqrt (1 - covol2 Λ ^ 2)
  have hcStar_pos : 0 < cStar := by
    unfold cStar
    have : (3 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hcStar_sq : 1 - deltaStar ^ 2 = cStar ^ 2 := by
    unfold deltaStar cStar
    have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    rw [Real.sq_sqrt (by positivity)]; nlinarith
  have hcov_pos : 0 < covol2 Λ := covol2_pos_of_linIndep hΛ_lin
  have hcov_lt1 : covol2 Λ < 1 := by
    refine hΛ_le.trans_lt ?_
    unfold deltaStar; rw [Real.sqrt_lt' (by norm_num)]
    have : Real.sqrt 33 < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hc_sq : c ^ 2 = 1 - covol2 Λ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hc1 : cStar ≤ c := by
    have hsq : cStar ^ 2 ≤ c ^ 2 := by rw [hc_sq, ← hcStar_sq]; nlinarith
    nlinarith
  have hc2 : c ≤ 1 / 2 := by
    have hα_sq : alpha ^ 2 = 3 / 4 := by unfold alpha; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    have hsq : c ^ 2 ≤ (1 / 2) ^ 2 := by rw [hc_sq]; nlinarith [show alpha ^ 2 ≤ covol2 Λ ^ 2 by nlinarith [show 0 < alpha by unfold alpha; positivity]]
    nlinarith
  let d : ℝ := Real.sqrt (1 / (2 * (1 + c)))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = 1 / (2 * (1 + c)) := Real.sq_sqrt (by positivity)
  have hd_lt1 : d < 1 := by
    have hlt : d ^ 2 < 1 := by
      rw [hd_sq, div_lt_one (by positivity)]; linarith
    nlinarith
  have hcov_d : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 Λ m‖ ≤ d := by
    intro η
    obtain ⟨m, hm⟩ := covering_radius_bound_7_1 hΛ_lin hΛ_min hΛ_le η
    exact ⟨m, by nlinarith [norm_nonneg (η - shift2 Λ m), hd_sq]⟩
  have hfib := fiber_gap_of_covering hbX' hgX' hb hproj' hd_pos.le hd_lt1 hcov_d
  let r : ℝ := Real.sqrt (1 - d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  -- Apply `planar_density_lower_bound` to the rescaled 0-fiber!
  have hρ_pos : 0 < ((1 / 2 : ℝ) * covol2 b) / r ^ 2 := by
    have : 0 < covol2 b := covol2_pos_of_linIndep hb
    positivity
  have hdens_lb : alpha ≤ ((1 / 2 : ℝ) * covol2 b) / r ^ 2 :=
    planar_density_lower_bound hPack hρ_pos
      (scaleConfig2_translationBounded hr_pos (hfib 0).1)
      (scaleConfig2_unitGap hr_pos (hfib 0).2)
  have hineq : Real.sqrt (1 - c ^ 2) * (1 - 1 / (2 * (1 + c))) ≤ 1 / Real.sqrt 3 := by
    have hsqrt_eq : Real.sqrt (1 - c ^ 2) = covol2 Λ := by
      have : 1 - c ^ 2 = covol2 Λ ^ 2 := by linarith
      rw [this, Real.sqrt_sq hcov_pos.le]
    rw [hsqrt_eq, ← hd_sq, ← hr_sq, hΛ_cov]
    have hb_pos : 0 < covol2 b := covol2_pos_of_linIndep hb
    have h1 := (le_div_iff₀ (sq_pos_of_pos hr_pos)).mp hdens_lb
    unfold alpha at h1
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3pos : (0 : ℝ) < Real.sqrt 3 := by positivity
    rw [le_div_iff₀ h3pos]
    have h2 : (covol2 b)⁻¹ * r ^ 2 * Real.sqrt 3 * covol2 b ≤ 1 * covol2 b := by
      have : (covol2 b)⁻¹ * r ^ 2 * Real.sqrt 3 * covol2 b = Real.sqrt 3 * r ^ 2 := by
        field_simp [hb_pos.ne']
      rw [this]; linarith
    nlinarith
  rcases cubic_exclusion_7_1 hc1 hc2 hineq with hc_half | hc_star
  · -- Case A: `c = 1 / 2`, so `covol2 Λ = α` and `P = shift2 b` is triangular of minimum `2 / √3`!
    have hcov_α : covol2 Λ = alpha := by
      have hsq : covol2 Λ ^ 2 = alpha ^ 2 := by
        unfold alpha; rw [div_pow, Real.sq_sqrt (by norm_num)]
        rw [hc_half] at hc_sq; linarith
      nlinarith [show 0 < alpha by unfold alpha; positivity]
    obtain ⟨Λ', hΛ'_tri, hΛ'_range⟩ := lattice2_covol_eq_alpha_triangular hΛ_lin hΛ_min hcov_α
    obtain ⟨b', hb'_tri, hb'_range⟩ := hΛ'_tri.dual
    have hb'_tri' : IsTriangularLattice2 b' (2 / Real.sqrt 3) := by
      simpa [mul_one] using hb'_tri
    -- Show `Set.range (shift2 b') = Set.range (shift2 b)` via duality.
    have hrange_eq : Set.range (shift2 b') = Set.range (shift2 b) := by
      rw [hb'_range]
      exact shift2_range_eq_of_dual_range_eq (dualBasis2_linIndep hΛ'_tri.linIndep) hb
        (by rw [dualBasis2_dualBasis2 hΛ'_tri.linIndep]; exact hΛ'_range)
    have hproj'' : ∀ i : X'.Site, ∃ n : Fin 2 → ℤ, projY (X'.pos i) = shift2 b' n := by
      intro i
      obtain ⟨n, hn⟩ := hproj' i
      have hmem : shift2 b n ∈ Set.range (shift2 b') := by rw [hrange_eq]; exact ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := hmem
      exact ⟨m, by rw [hn, hm]⟩
    exact rigid_of_triangular_transverse hPack hBall hbX' hgX' hb'_tri' hproj''
  · -- Case B: `c = cStar` (Section 7.2 — derive a contradiction!).
    exfalso
    have hδ_eq : covol2 Λ = deltaStar := by
      have hsq : covol2 Λ ^ 2 = deltaStar ^ 2 := by rw [hc_star] at hc_sq; linarith
      have hd_nn : 0 ≤ deltaStar := Real.sqrt_nonneg _
      nlinarith
    exact exclude_cStar_endpoint hPack hbX' hgX' hb hproj' hΛ_min hδ_eq

end PlanarProj
