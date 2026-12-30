-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.PlanarSaturation

/-!
# Sections 4, 5, 7.1, 7.2: Fiber Fourier Gaps, Simultaneous Triangular Layers, and Two-Point Spectrum

Shared Fourier-analytic engine for lattice-indexed horizontal layers:
1. `dual_lattice_min_ge_one`: a unit-gap configuration over `P = shift2 b` forces `min(P^*) ≥ 1`.
2. `cardinal_test_2d`: smooth band-limited cardinal interpolant `g` with `(𝓕 g)(shift2 b n) = δ_{n,0}`.
3. `fiber_gap_of_covering`: every horizontal fiber `μ_n` has planar gap of radius `r = √(1 - d²)`
   and intensity `1 / (2 δ)` (where `δ = (covol2 b)⁻¹`).
4. `simultaneous_layers_triangular`: at the saturation equality `(covol2 b)⁻¹ * (1 - d²) = 1 / √3`,
   a single horizontal translation sequence yields a vague limit whose every fiber is a translated
   triangular lattice of minimum `(2 / √3) / r`.
5. `modulated_spectrum_exclusion` & `modulated_spectrum_two_points`: elementary smooth-bump
   characterization `a_n = A χ(n) + B conj(χ(n))` without torus distribution theory.
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology Classical

/-- The horizontal fiber of `X` over transverse lattice point `shift2 b n`. -/
def horizFiber (X : Config) (b : Fin 2 → E2) (n : Fin 2 → ℤ) : Config2 where
  Site := {i : X.Site // projY (X.pos i) = shift2 b n}
  pos i := projX (X.pos i.val)
  finite r := by
    have hsub : {i : {i : X.Site // projY (X.pos i) = shift2 b n} | ‖projX (X.pos i.val)‖ < r} ⊆
        (Subtype.val : {i : X.Site // projY (X.pos i) = shift2 b n} → X.Site) ⁻¹'
          {j : X.Site | ‖X.pos j‖ < r + ‖shift2 b n‖ + 1} := by
      intro i hi
      change ‖projX (X.pos i.val)‖ < r at hi
      change ‖X.pos i.val‖ < r + ‖shift2 b n‖ + 1
      have hsq : ‖X.pos i.val‖ ^ 2 = ‖projX (X.pos i.val)‖ ^ 2 + ‖projY (X.pos i.val)‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, projX, projY]
        ring
      rw [i.property] at hsq
      have hle : ‖X.pos i.val‖ ≤ ‖projX (X.pos i.val)‖ + ‖shift2 b n‖ := by
        nlinarith [norm_nonneg (X.pos i.val), norm_nonneg (projX (X.pos i.val)),
          norm_nonneg (shift2 b n)]
      linarith
    exact ((X.finite _).preimage Subtype.val_injective.injOn).subset hsub

/-! ### Shared Geometry, Measure, and Schwartz Helpers -/

private def e4ProdEquiv' : E2 × E2 ≃ᵐ E4 :=
  { toFun := fun p => combine2 p.1 p.2
    invFun := fun v => (projX v, projY v)
    left_inv := fun ⟨x, y⟩ => Prod.ext (by ext j; fin_cases j <;> simp [projX, combine2])
      (by ext j; fin_cases j <;> simp [projY, combine2])
    right_inv := fun v => by ext j; fin_cases j <;> simp [combine2, projX, projY]
    measurable_toFun := by
      have hc : Continuous (fun p : E2 × E2 => combine2 p.1 p.2) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
          fin_cases j
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd)
      exact hc.measurable
    measurable_invFun := by
      have hcX : Continuous projX :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
          fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
      have hcY : Continuous projY :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
          fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
      exact (hcX.prodMk hcY).measurable }

private theorem measurePreserving_e4ProdEquiv' :
    MeasurePreserving e4ProdEquiv' volume volume := by
  let L : WithLp 2 (E2 × E2) ≃ₗᵢ[ℝ] E4 :=
    { toLinearEquiv :=
        { toFun := fun p => combine2 p.fst p.snd
          invFun := fun v => WithLp.toLp 2 (projX v, projY v)
          map_add' := fun a b => by ext j; fin_cases j <;> simp [combine2]
          map_smul' := fun c a => by ext j; fin_cases j <;> simp [combine2]
          left_inv := fun a => by
            apply WithLp.ofLp_injective 2
            exact Prod.ext (by ext j; fin_cases j <;> simp [projX, combine2])
              (by ext j; fin_cases j <;> simp [projY, combine2])
          right_inv := fun v => by ext j; fin_cases j <;> simp [combine2, projX, projY] }
      norm_map' := fun a => by
        have hsq : ‖combine2 a.fst a.snd‖ ^ 2 = ‖a‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
            EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_four, Fin.sum_univ_two, combine2, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]; ring
        change ‖combine2 a.fst a.snd‖ = ‖a‖
        nlinarith [norm_nonneg (combine2 a.fst a.snd), norm_nonneg a] }
  exact L.measurePreserving.comp (WithLp.volume_preserving_toLp E2 E2)

private theorem prodSchwartz4' (ψ g : 𝓢(E2, ℂ))
    (hψc : HasCompactSupport ψ) (hgc : HasCompactSupport g) :
    ∃ F : 𝓢(E4, ℂ),
      HasCompactSupport F ∧
      (∀ z : E4, F z = ψ (projX z) * g (projY z)) ∧
      (∀ z : E4, (𝓕 F) z = (𝓕 ψ) (projX z) * (𝓕 g) (projY z)) := by
  let projX_clm : E4 →L[ℝ] E2 :=
    LinearMap.toContinuousLinearMap
      { toFun := projX
        map_add' := fun u v => by ext j; fin_cases j <;> simp [projX]
        map_smul' := fun c u => by ext j; fin_cases j <;> simp [projX] }
  let projY_clm : E4 →L[ℝ] E2 :=
    LinearMap.toContinuousLinearMap
      { toFun := projY
        map_add' := fun u v => by ext j; fin_cases j <;> simp [projY]
        map_smul' := fun c u => by ext j; fin_cases j <;> simp [projY] }
  let f : E4 → ℂ := fun z => ψ (projX z) * g (projY z)
  have hf_supp : HasCompactSupport f := by
    obtain ⟨R1, hR1⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E2)
    obtain ⟨R2, hR2⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : E2)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (max R1 0 + max R2 0 + 1)) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz; push Not at hz
    have hsq : ‖z‖ ^ 2 = ‖projX z‖ ^ 2 + ‖projY z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, projX, projY, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
    have htri : ‖z‖ ≤ ‖projX z‖ + ‖projY z‖ := by
      nlinarith [norm_nonneg z, norm_nonneg (projX z), norm_nonneg (projY z)]
    have hor : R1 < ‖projX z‖ ∨ R2 < ‖projY z‖ := by
      by_contra hall; push Not at hall
      linarith [le_max_left R1 0, le_max_left R2 0]
    rcases hor with hx | hy
    · have h0 : ψ (projX z) = 0 := by
        by_contra hne; have hm := hR1 (subset_tsupport _ hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hm; linarith
      simp [f, h0]
    · have h0 : g (projY z) = 0 := by
        by_contra hne; have hm := hR2 (subset_tsupport _ hne)
        rw [Metric.mem_closedBall, dist_zero_right] at hm; linarith
      simp [f, h0]
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((ψ.smooth ⊤).comp projX_clm.contDiff).mul ((g.smooth ⊤).comp projY_clm.contDiff)
  let F : 𝓢(E4, ℂ) := hf_supp.toSchwartzMap hf_smooth
  refine ⟨F, hf_supp, fun _ => rfl, fun z => ?_⟩
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  rw [← measurePreserving_e4ProdEquiv'.integral_comp' (g := fun w : E4 => Real.fourierChar (-⟪w, z⟫_ℝ) • F w)]
  have hrew : (fun p : E2 × E2 => Real.fourierChar (-⟪e4ProdEquiv' p, z⟫_ℝ) • F (e4ProdEquiv' p)) =
      fun p : E2 × E2 =>
        (Real.fourierChar (-⟪p.1, projX z⟫_ℝ) • ψ p.1) * (Real.fourierChar (-⟪p.2, projY z⟫_ℝ) • g p.2) := by
    funext ⟨u, v⟩
    have hpx : projX (combine2 u v) = u := by ext j; fin_cases j <;> simp [projX, combine2]
    have hpy : projY (combine2 u v) = v := by ext j; fin_cases j <;> simp [projY, combine2]
    have hin : ⟪combine2 u v, z⟫_ℝ = ⟪u, projX z⟫_ℝ + ⟪v, projY z⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, inner_e2, inner_e2]
      simp [combine2, projX, projY, dotProduct, Fin.sum_univ_four]; ring
    change Real.fourierChar (-⟪combine2 u v, z⟫_ℝ) • (ψ (projX (combine2 u v)) * g (projY (combine2 u v))) = _
    rw [hpx, hpy, hin, neg_add, AddChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul, Circle.coe_mul,
      Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul]
    ring
  rw [hrew, Measure.volume_eq_prod]
  exact MeasureTheory.integral_prod_mul
    (f := fun u : E2 => Real.fourierChar (-⟪u, projX z⟫_ℝ) • ψ u)
    (g := fun v : E2 => Real.fourierChar (-⟪v, projY z⟫_ℝ) • g v)

private theorem shift2_injective_of_linIndep {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    Function.Injective (shift2 b) := by
  intro n m hnm
  have h0 : ∑ i : Fin 2, ((n - m) i : ℝ) • b i = 0 := by
    rw [Fin.sum_univ_two]; change shift2 b (n - m) = 0
    have : shift2 b (n - m) = shift2 b n - shift2 b m := by simp [shift2]; module
    rw [this, hnm, sub_self]
  have hlin := Fintype.linearIndependent_iff.mp hb _ h0
  funext i; have : ((n i - m i : ℤ) : ℝ) = 0 := by simpa using hlin i
  have : n i - m i = 0 := Int.cast_eq_zero.mp this; omega

/-- Linear bijection `E2 ≃L[ℝ] E2` sending standard basis vectors to `b 0, b 1`. -/
private def basisCLE2 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) : E2 ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => v 0 • b 0 + v 1 • b 1
      invFun := fun x => WithLp.toLp 2 ![⟪x, dualBasis2 b 0⟫_ℝ, ⟪x, dualBasis2 b 1⟫_ℝ]
      map_add' := fun u v => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun c u => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
      left_inv := fun v => by
        ext j; fin_cases j <;>
          simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, dualBasis2_inner hb] <;> norm_num
      right_inv := fun x => by
        have hd := det2_ne_zero_of_linIndep (dualBasis2_linIndep hb)
        let w := (⟪x, dualBasis2 b 0⟫_ℝ • b 0 + ⟪x, dualBasis2 b 1⟫_ℝ • b 1) - x
        have hw0 : ⟪w, dualBasis2 b 0⟫_ℝ = 0 := by
          simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            dualBasis2_inner hb]; norm_num
        have hw1 : ⟪w, dualBasis2 b 1⟫_ℝ = 0 := by
          simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
            dualBasis2_inner hb]; norm_num
        have e0 : w 0 * dualBasis2 b 0 0 + w 1 * dualBasis2 b 0 1 = 0 := by simpa [inner_e2] using hw0
        have e1 : w 0 * dualBasis2 b 1 0 + w 1 * dualBasis2 b 1 1 = 0 := by simpa [inner_e2] using hw1
        have h0 : w 0 * det2 (dualBasis2 b) = 0 := by
          unfold det2; linear_combination dualBasis2 b 1 1 * e0 - dualBasis2 b 0 1 * e1
        have h1 : w 1 * det2 (dualBasis2 b) = 0 := by
          unfold det2; linear_combination -dualBasis2 b 1 0 * e0 + dualBasis2 b 0 0 * e1
        exact sub_eq_zero.mp (by ext i; fin_cases i <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hd) }

private theorem det_basisCLE2 {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    |LinearMap.det ((basisCLE2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2)| = covol2 b := by
  let eb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix eb, Matrix.det_fin_two, covol2_eq_abs_det2]
  have h00 : LinearMap.toMatrix eb eb ((basisCLE2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 0 0 = b 0 0 := by
    simp [LinearMap.toMatrix_apply, basisCLE2, eb]
  have h01 : LinearMap.toMatrix eb eb ((basisCLE2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 0 1 = b 1 0 := by
    simp [LinearMap.toMatrix_apply, basisCLE2, eb]
  have h10 : LinearMap.toMatrix eb eb ((basisCLE2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 1 0 = b 0 1 := by
    simp [LinearMap.toMatrix_apply, basisCLE2, eb]
  have h11 : LinearMap.toMatrix eb eb ((basisCLE2 hb : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 1 1 = b 1 1 := by
    simp [LinearMap.toMatrix_apply, basisCLE2, eb]
  rw [h00, h01, h10, h11]; unfold det2; congr 1; ring

private theorem shift2_lower_bound {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : Fin 2 → ℤ, c * ((|n 0| : ℝ) + (|n 1| : ℝ)) ≤ ‖shift2 b n‖ := by
  let T := basisCLE2 hb
  let Tinv : E2 →L[ℝ] E2 := T.symm.toContinuousLinearMap
  have hnorm_pos : 0 < ‖Tinv‖ + 1 := by positivity
  refine ⟨(2 * (‖Tinv‖ + 1))⁻¹, by positivity, fun n => ?_⟩
  let v : E2 := WithLp.toLp 2 ![(n 0 : ℝ), (n 1 : ℝ)]
  have hTv : T v = shift2 b n := by simp [T, basisCLE2, v, shift2]
  have hv_le : ‖v‖ ≤ ‖Tinv‖ * ‖shift2 b n‖ := by
    have := Tinv.le_opNorm (shift2 b n)
    change ‖T.symm (shift2 b n)‖ ≤ ‖Tinv‖ * ‖shift2 b n‖ at this
    rwa [← hTv, T.symm_apply_apply] at this
  have h0 : |(n 0 : ℝ)| ≤ ‖v‖ := by
    have := PiLp.norm_apply_le v 0; simpa [v, Real.norm_eq_abs] using this
  have h1 : |(n 1 : ℝ)| ≤ ‖v‖ := by
    have := PiLp.norm_apply_le v 1; simpa [v, Real.norm_eq_abs] using this
  have hsum : (|(n 0 : ℝ)| + |(n 1 : ℝ)|) ≤ 2 * (‖Tinv‖ + 1) * ‖shift2 b n‖ := by
    nlinarith [norm_nonneg (shift2 b n)]
  rw [inv_mul_le_iff₀ (by positivity)]
  simpa [Int.cast_abs] using hsum

private theorem summable_lattice_norm_schwartz {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    (g : 𝓢(E2, ℂ)) : Summable (fun n : Fin 2 → ℤ => ‖g (shift2 b n)‖) := by
  obtain ⟨c, hc_pos, hc⟩ := shift2_lower_bound hb
  obtain ⟨C0, hC0⟩ := g.decay' 0 0
  obtain ⟨C4, hC4⟩ := g.decay' 4 0
  let C : ℝ := max 0 (C0 + C4)
  have hdec (x : E2) : ‖g x‖ ≤ C / (1 + ‖x‖ ^ 4) := by
    have h0 : ‖g x‖ ≤ C0 := by have := hC0 x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
    have h4 : ‖x‖ ^ 4 * ‖g x‖ ≤ C4 := by have := hC4 x; rw [norm_iteratedFDeriv_zero] at this; exact this
    rw [le_div_iff₀ (by positivity)]
    exact (by linarith : ‖g x‖ * (1 + ‖x‖ ^ 4) ≤ C0 + C4).trans (le_max_right 0 _)
  have hsumZ : Summable (fun k : ℤ => ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) := by
    have hN : Summable (fun k : ℕ => ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) := by
      have h1 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (h1.add (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℕ => if k = 0 then (1 : ℝ) else 0)
          fun k hk => ite_eq_right (fun h => hk (Finset.mem_singleton.mpr h))))
      by_cases hk : k = 0
      · simp [hk]
      · simp only [ite_eq_right hk, add_zero]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hk)) (by linarith)
    refine summable_of_sum_le (fun _ => by positivity)
      (c := 2 * ∑' k : ℕ, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) fun F => ?_
    let K : ℕ := F.sup Int.natAbs + 1
    let S1 : Finset ℤ := (Finset.range K).image Int.ofNat
    let S2 : Finset ℤ := (Finset.range K).image fun k : ℕ => -(k : ℤ)
    have hsub : F ⊆ S1 ∪ S2 := by
      intro k hk
      have hlt : k.natAbs < K := by have := Finset.le_sup (f := Int.natAbs) hk; omega
      by_cases h0 : 0 ≤ k
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_range.mpr hlt, Int.natAbs_of_nonneg h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_range.mpr hlt,
          by cases k with | ofNat n => omega | negSucc n => simp [Int.natAbs]; omega⟩)
    have hS1 : (∑ k ∈ S1, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) ≤ ∑' k : ℕ, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image (fun _ _ _ _ h => Int.ofNat.inj h)]
      simpa using hN.sum_le_tsum (Finset.range K) fun _ _ => by positivity
    have hS2 : (∑ k ∈ S2, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) ≤ ∑' k : ℕ, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      simpa using hN.sum_le_tsum (Finset.range K) fun _ _ => by positivity
    have hun : (∑ k ∈ S1 ∪ S2, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) ≤
        (∑ k ∈ S1, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) + ∑ k ∈ S2, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ := by
      have := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun k : ℤ => ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹)
      have hnn : 0 ≤ ∑ k ∈ S1 ∩ S2, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (by linarith)
  let e2 : (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun n => (n 0, n 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun n => by funext i; fin_cases i <;> rfl }
  have hprod : Summable (fun p : ℤ × ℤ => (4 * C / min 1 (c ^ 4)) * (((1 : ℝ) + (p.1 : ℝ) ^ 2)⁻¹ * ((1 : ℝ) + (p.2 : ℝ) ^ 2)⁻¹)) :=
    (hsumZ.mul_of_nonneg hsumZ (fun _ => by positivity) (fun _ => by positivity)).mul_left _
  rw [← Equiv.summable_iff e2]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ⟨a, b'⟩ => ?_) hprod
  have h1 := hdec (shift2 b ![a, b'])
  have h2 := hc ![a, b']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have hab_nn : 0 ≤ (|a| : ℝ) + (|b'| : ℝ) := by positivity
  have hpow4 : (1 + (a : ℝ) ^ 2) * (1 + (b' : ℝ) ^ 2) ≤ 4 * (1 + ((|a| : ℝ) + (|b'| : ℝ)) ^ 4) := by
    have ha : (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := (sq_abs (a : ℝ)).symm
    have hb2 : (b' : ℝ) ^ 2 = |(b' : ℝ)| ^ 2 := (sq_abs (b' : ℝ)).symm
    rw [ha, hb2]
    have hx : (0 : ℝ) ≤ (|a| : ℝ) := by positivity
    have hy : (0 : ℝ) ≤ (|b'| : ℝ) := by positivity
    have hsq1 : (|a| : ℝ) ^ 2 ≤ 1 + (|a| : ℝ) ^ 4 := by nlinarith [sq_nonneg ((|a| : ℝ) ^ 2 - 1)]
    have hsq2 : (|b'| : ℝ) ^ 2 ≤ 1 + (|b'| : ℝ) ^ 4 := by nlinarith [sq_nonneg ((|b'| : ℝ) ^ 2 - 1)]
    have hcross : 2 * (|a| : ℝ) ^ 2 * (|b'| : ℝ) ^ 2 ≤ (|a| : ℝ) ^ 4 + (|b'| : ℝ) ^ 4 := by
      nlinarith [sq_nonneg ((|a| : ℝ) ^ 2 - (|b'| : ℝ) ^ 2)]
    have hexp : ((|a| : ℝ) + (|b'| : ℝ)) ^ 4 =
        (|a| : ℝ) ^ 4 + 4 * (|a| : ℝ) ^ 3 * (|b'| : ℝ) + 6 * (|a| : ℝ) ^ 2 * (|b'| : ℝ) ^ 2 +
        4 * (|a| : ℝ) * (|b'| : ℝ) ^ 3 + (|b'| : ℝ) ^ 4 := by ring
    nlinarith [pow_nonneg hx 3, pow_nonneg hy 3, mul_nonneg (pow_nonneg hx 3) hy, mul_nonneg hx (pow_nonneg hy 3)]
  have hnorm4 : min 1 (c ^ 4) * (1 + ((|a| : ℝ) + (|b'| : ℝ)) ^ 4) ≤ 1 + ‖shift2 b ![a, b']‖ ^ 4 := by
    have hmin1 : min 1 (c ^ 4) ≤ 1 := min_le_left _ _
    have hmin2 : min 1 (c ^ 4) ≤ c ^ 4 := min_le_right _ _
    have hle4 : (c * ((|a| : ℝ) + (|b'| : ℝ))) ^ 4 ≤ ‖shift2 b ![a, b']‖ ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg hc_pos.le hab_nn) h2 4
    rw [mul_pow] at hle4
    nlinarith [pow_nonneg hab_nn 4]
  have hmin_pos : 0 < min 1 (c ^ 4) := lt_min zero_lt_one (pow_pos hc_pos 4)
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hpos1 : (0 : ℝ) < (1 + (a : ℝ) ^ 2) * (1 + (b' : ℝ) ^ 2) := by positivity
  rw [← mul_inv, mul_comm _ (((1 : ℝ) + (a : ℝ) ^ 2) * ((1 : ℝ) + (b' : ℝ) ^ 2))⁻¹,
    mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hpos1]
  have hC0' : 0 ≤ C := le_max_left 0 _
  have hcomb : min 1 (c ^ 4) * ((1 + (a : ℝ) ^ 2) * (1 + (b' : ℝ) ^ 2)) ≤
      4 * (1 + ‖shift2 b ![a, b']‖ ^ 4) := by nlinarith
  have := mul_le_mul_of_nonneg_left hcomb (div_nonneg hC0' hmin_pos.le)
  have hrew : C / min 1 (c ^ 4) * (min 1 (c ^ 4) * ((1 + (a : ℝ) ^ 2) * (1 + (b' : ℝ) ^ 2))) =
      C * ((1 + (a : ℝ) ^ 2) * (1 + (b' : ℝ) ^ 2)) := by field_simp [hmin_pos.ne']
  rw [hrew] at this
  have hrew2 : 4 * C / min 1 (c ^ 4) * (1 + ‖shift2 b ![a, b']‖ ^ 4) =
      C / min 1 (c ^ 4) * (4 * (1 + ‖shift2 b ![a, b']‖ ^ 4)) := by ring
  linarith

/-! ### 1. Dual Lattice Minimum ≥ 1 -/

/-- If `X` is translation-bounded with `UnitGap` and projects into `P = shift2 b`, then the dual
lattice `Λ = P^*` has minimum nonzero vector length at least `1`. -/
theorem dual_lattice_min_ge_one {X : Config} {b : Fin 2 → E2}
    (_hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hb : LinearIndependent ℝ b)
    (hproj : ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (X.pos i) = shift2 b n) :
    ∀ m : Fin 2 → ℤ, m ≠ 0 → 1 ≤ ‖shift2 (dualBasis2 b) m‖ := by
  intro m hm
  by_contra hlt; push Not at hlt
  let η₀ : E2 := shift2 (dualBasis2 b) m
  have hη₀_ne : η₀ ≠ 0 := by
    intro h0
    have h0' : shift2 (dualBasis2 b) m = shift2 (dualBasis2 b) 0 := by simpa [η₀, shift2] using h0
    exact hm (shift2_injective_of_linIndep (dualBasis2_linIndep hb) h0')
  have hη₀_pos : 0 < ‖η₀‖ := norm_pos_iff.mpr hη₀_ne
  let r : ℝ := min ((1 - ‖η₀‖) / 2) (‖η₀‖ / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
  obtain ⟨φ, hφc, hφs, hφ0, _, _⟩ := positive_probe_4d hr_pos
  let c4 : E4 := combine2 0 η₀
  have hc4_norm : ‖c4‖ = ‖η₀‖ := by
    have hsq : ‖c4‖ ^ 2 = ‖η₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, c4, combine2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg c4, norm_nonneg η₀]
  let ψ_fn : E4 → ℂ := fun z => φ (z - c4)
  have hψ_supp : HasCompactSupport ψ_fn := by
    refine HasCompactSupport.intro (isCompact_closedBall c4 r) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz; push Not at hz
    dsimp only [ψ_fn]
    by_contra hne; have hmem := hφs (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right] at hmem; linarith
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ_fn :=
    (φ.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  let ψ : 𝓢(E4, ℂ) := hψ_supp.toSchwartzMap hψ_smooth
  have hψ_tsupp : tsupport ψ ⊆ Metric.ball (0 : E4) 1 := by
    have hclosed : IsClosed (Metric.closedBall c4 r) := Metric.isClosed_closedBall
    refine (closure_minimal (t := Metric.closedBall c4 r) (fun z hz => ?_) hclosed).trans fun z hz => ?_
    · by_contra hnot; rw [Metric.mem_closedBall, dist_eq_norm] at hnot; push Not at hnot
      apply hz; change φ (z - c4) = 0
      by_contra hne; have hmem := hφs (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_zero_right] at hmem; linarith
    · rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖z‖ ≤ ‖z - c4‖ + ‖c4‖ :=
        calc ‖z‖ = ‖(z - c4) + c4‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - c4‖ + ‖c4‖ := norm_add_le _ _
      have hr1 : r ≤ (1 - ‖η₀‖) / 2 := min_le_left _ _
      linarith
  have hψ0 : ψ 0 = 0 := by
    change φ (0 - c4) = 0
    by_contra hne; have hmem := hφs (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right, zero_sub, norm_neg, hc4_norm] at hmem
    have hr2 : r ≤ ‖η₀‖ / 2 := min_le_right _ _
    linarith
  have hFψ (z : E4) : (𝓕 ψ) z = Real.fourierChar (-⟪c4, z⟫_ℝ) • (𝓕 φ) z := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hmp : MeasurePreserving (MeasurableEquiv.addRight c4) volume volume :=
      measurePreserving_add_right volume c4
    rw [← hmp.integral_comp' (g := fun w : E4 => Real.fourierChar (-⟪w, z⟫_ℝ) • ψ w)]
    rw [Circle.smul_def, smul_eq_mul, ← MeasureTheory.integral_const_mul]
    congr 1; funext u
    change Real.fourierChar (-⟪u + c4, z⟫_ℝ) • φ (u + c4 - c4) =
      (Real.fourierChar (-⟪c4, z⟫_ℝ) : ℂ) * (Real.fourierChar (-⟪u, z⟫_ℝ) • φ u)
    rw [add_sub_cancel_right, inner_add_left, neg_add, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, Circle.coe_mul]
    ring
  have hFψ_on_X (i : X.Site) : (𝓕 ψ) (X.pos i) = (𝓕 φ) (X.pos i) := by
    rw [hFψ]
    obtain ⟨n, hn⟩ := hproj i
    have hin : ⟪c4, X.pos i⟫_ℝ = ⟪η₀, shift2 b n⟫_ℝ := by
      rw [← hn, EuclideanSpace.inner_eq_star_dotProduct, inner_e2]
      simp [c4, combine2, projY, dotProduct, Fin.sum_univ_four]; ring
    have hint : ∃ k : ℤ, ⟪c4, X.pos i⟫_ℝ = (k : ℝ) := by
      rw [hin, real_inner_comm]; exact ⟨_, shift2_inner_dual hb n m⟩
    obtain ⟨k, hk⟩ := hint
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, hk]
    have harg : ((2 * Real.pi * -(k : ℝ) : ℝ) : ℂ) * Complex.I =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, one_mul]
  have hφs1 : tsupport φ ⊆ Metric.ball (0 : E4) 1 :=
    hφs.trans (Metric.ball_subset_ball (by have := min_le_left ((1 - ‖η₀‖) / 2) (‖η₀‖ / 2); linarith))
  have h1 := hgX φ hφc hφs1
  have h2 := hgX ψ hψ_supp hψ_tsupp
  rw [hφ0, mul_one] at h1
  rw [hψ0, mul_zero] at h2
  have h2' : HasSum (fun i : X.Site => (𝓕 φ) (X.pos i)) 0 := h2.congr_fun fun i => (hFψ_on_X i).symm
  have hcontr := h1.unique h2'
  norm_num at hcontr

/-! ### 2. Smooth Band-Limited Cardinal Interpolant -/

/-- General band-limited cardinal interpolant (without requiring `s ≤ min Λ`, used both for
`cardinal_test_2d` and for `modulated_spectrum_two_points`). -/
private theorem cardinal_test_2d_general {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    {s : ℝ} (hs : 0 < s)
    (hcov : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 (dualBasis2 b) m‖ < s) :
    ∃ g : 𝓢(E2, ℂ),
      HasCompactSupport g ∧
      tsupport g ⊆ Metric.ball (0 : E2) s ∧
      (∀ η : E2, (g η).im = 0 ∧ 0 ≤ (g η).re) ∧
      ((∀ m : Fin 2 → ℤ, m ≠ 0 → s ≤ ‖shift2 (dualBasis2 b) m‖) → g 0 = (covol2 b : ℂ)) ∧
      ∀ n : Fin 2 → ℤ, (𝓕 g) (shift2 b n) = if n = 0 then 1 else 0 := by
  let Λ := dualBasis2 b
  have hΛ_lin : LinearIndependent ℝ Λ := dualBasis2_linIndep hb
  let TΛ := basisCLE2 hΛ_lin
  -- Step 1: Compactness of closed fundamental parallelogram `K_Λ = TΛ '' [0, 1]²` gives `s' < s` covering `ℝ²`!
  let Qcl : Set E2 := WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
  have hQcl_comp : IsCompact Qcl :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have hKΛ_comp : IsCompact (TΛ '' Qcl) := hQcl_comp.image TΛ.continuous
  have hs'_ex : ∃ s' : ℝ, 0 < s' ∧ s' < s ∧ ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 Λ m‖ < s' := by
    -- Open cover of `TΛ '' Qcl` by `U_{m, r} = Metric.ball (shift2 Λ m) r` for `0 < r < s`!
    let U : (Fin 2 → ℤ) × {r : ℝ // 0 < r ∧ r < s} → Set E2 :=
      fun p => Metric.ball (shift2 Λ p.1) p.2.1
    have hcov_K : TΛ '' Qcl ⊆ ⋃ p, U p := by
      intro η _
      obtain ⟨m, hm⟩ := hcov η
      let r := max (s / 2) ((‖η - shift2 Λ m‖ + s) / 2)
      refine Set.mem_iUnion.mpr ⟨(m, ⟨r, by positivity, max_lt (by linarith) (by linarith)⟩), ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨F, hF⟩ := hKΛ_comp.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov_K
    let s' : ℝ := max (s / 2) (F.sup' (by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0mem : (0 : E2) ∈ TΛ '' Qcl := ⟨0, ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩, by ext j; fin_cases j <;> rfl⟩, map_zero TΛ⟩
      have := hF h0mem; simp [hempty] at this) (fun p => p.2.1))
    have hs'_pos : 0 < s' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hs'_lt : s' < s := max_lt (by linarith) (Finset.sup'_lt_iff _ |>.mpr fun p _ => p.2.2.2)
    refine ⟨s', hs'_pos, hs'_lt, fun η => ?_⟩
    -- Reduce `η` mod `Λ` into `TΛ '' Qcl`!
    let α := TΛ.symm η
    let k : Fin 2 → ℤ := ![⌊α 0⌋, ⌊α 1⌋]
    let frac : E2 := WithLp.toLp 2 ![α 0 - (⌊α 0⌋ : ℝ), α 1 - (⌊α 1⌋ : ℝ)]
    have hfrac_mem : frac ∈ Qcl := ⟨![α 0 - (⌊α 0⌋ : ℝ), α 1 - (⌊α 1⌋ : ℝ)], fun j _ => by
      fin_cases j
      · simp only [Set.mem_Icc]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · simp only [Set.mem_Icc]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    have hη_split : η = shift2 Λ k + TΛ frac := by
      have h1 : TΛ α = shift2 Λ k + TΛ frac := by
        change α 0 • Λ 0 + α 1 • Λ 1 = ((⌊α 0⌋ : ℝ) • Λ 0 + (⌊α 1⌋ : ℝ) • Λ 1) +
          ((α 0 - (⌊α 0⌋ : ℝ)) • Λ 0 + (α 1 - (⌊α 1⌋ : ℝ)) • Λ 1)
        module
      rw [← h1, TΛ.apply_symm_apply]
    obtain ⟨p, hpF, hpin⟩ := Set.mem_iUnion₂.mp (hF ⟨frac, hfrac_mem, rfl⟩)
    refine ⟨k + p.1, ?_⟩
    have hdiff : η - shift2 Λ (k + p.1) = TΛ frac - shift2 Λ p.1 := by
      rw [hη_split]; have : shift2 Λ (k + p.1) = shift2 Λ k + shift2 Λ p.1 := by simp [shift2]; module
      rw [this]; abel
    rw [hdiff]
    have h1 : ‖TΛ frac - shift2 Λ p.1‖ < p.2.1 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hpin
    have h2 : p.2.1 ≤ s' := le_trans (Finset.le_sup' (fun q : (Fin 2 → ℤ) × {r : ℝ // 0 < r ∧ r < s} => q.2.1) hpF) (le_max_right _ _)
    linarith
  obtain ⟨s', hs'_pos, hs'_lt, hcov'⟩ := hs'_ex
  let s₁ : ℝ := (s' + s) / 2
  have hs₁_gt : s' < s₁ := by dsimp only [s₁]; linarith
  have hs₁_lt : s₁ < s := by dsimp only [s₁]; linarith
  let cut : ContDiffBump (0 : ℝ) :=
    { rIn := s' ^ 2
      rOut := s₁ ^ 2
      rIn_pos := sq_pos_of_pos hs'_pos
      rIn_lt_rOut := by nlinarith }
  let φ : E2 → ℝ := fun η => cut (‖η‖ ^ 2)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (cut.contDiff (n := ⊤)).comp (contDiff_id.norm_sq ℝ)
  have hφ_nn (η : E2) : 0 ≤ φ η := cut.nonneg
  have hφ_one {η : E2} (hη : ‖η‖ ≤ s') : φ η = 1 :=
    cut.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖η‖)]
      exact pow_le_pow_left₀ (norm_nonneg η) hη 2)
  have hφ_zero {η : E2} (hη : s₁ ≤ ‖η‖) : φ η = 0 :=
    cut.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖η‖)]
      exact pow_le_pow_left₀ (by linarith) hη 2)
  -- Step 2: Periodized denominator `S(η) = ∑' m, φ(η - shift2 Λ m)` is locally finite, smooth, `Λ`-periodic, and `≥ 1`!
  obtain ⟨cΛ, hcΛ_pos, hcΛ⟩ := shift2_lower_bound hΛ_lin
  have hloc_fin (R : ℝ) : ∃ F : Finset (Fin 2 → ℤ),
      ∀ (η : E2) (m : Fin 2 → ℤ), ‖η‖ ≤ R → m ∉ F → φ (η - shift2 Λ m) = 0 := by
    let K : ℕ := Nat.ceil ((R + s₁) / cΛ) + 1
    let G : Finset (ℤ × ℤ) := (Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))
    refine ⟨G.image (fun p => ![p.1, p.2]), fun η m hηR hmF => ?_⟩
    apply hφ_zero
    by_contra hlt; push Not at hlt
    have hnm : ‖shift2 Λ m‖ < R + s₁ := by
      have htri : ‖shift2 Λ m‖ ≤ ‖η - shift2 Λ m‖ + ‖η‖ :=
        calc ‖shift2 Λ m‖ = ‖-(η - shift2 Λ m) + η‖ := by abel_nf
          _ ≤ ‖-(η - shift2 Λ m)‖ + ‖η‖ := norm_add_le _ _
          _ = ‖η - shift2 Λ m‖ + ‖η‖ := by rw [norm_neg]
      linarith
    have hbd := (hcΛ m).trans hnm.le
    have hsum_le : (|m 0| : ℝ) + (|m 1| : ℝ) ≤ (R + s₁) / cΛ := (le_div_iff₀' hcΛ_pos).mpr hbd
    have hK : (R + s₁) / cΛ < (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil ((R + s₁) / cΛ)]
    have hm0 : -(K : ℤ) ≤ m 0 ∧ m 0 ≤ (K : ℤ) := by
      have : (|m 0| : ℝ) < (K : ℝ) := by linarith [show (0 : ℝ) ≤ (|m 1| : ℝ) by positivity]
      have : |m 0| ≤ (K : ℤ) := by
        have h' : ((|m 0| : ℤ) : ℝ) < ((K : ℤ) : ℝ) := by exact_mod_cast this
        have : |m 0| < (K : ℤ) := by exact_mod_cast h'
        omega
      exact abs_le.mp this
    have hm1 : -(K : ℤ) ≤ m 1 ∧ m 1 ≤ (K : ℤ) := by
      have : (|m 1| : ℝ) < (K : ℝ) := by linarith [show (0 : ℝ) ≤ (|m 0| : ℝ) by positivity]
      have : |m 1| ≤ (K : ℤ) := by
        have h' : ((|m 1| : ℤ) : ℝ) < ((K : ℤ) : ℝ) := by exact_mod_cast this
        have : |m 1| < (K : ℤ) := by exact_mod_cast h'
        omega
      exact abs_le.mp this
    apply hmF
    refine Finset.mem_image.mpr ⟨(m 0, m 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm0, Finset.mem_Icc.mpr hm1⟩, ?_⟩
    funext j; fin_cases j <;> rfl
  let S : E2 → ℝ := fun η => ∑' m : Fin 2 → ℤ, φ (η - shift2 Λ m)
  have hS_eq_fin (R : ℝ) : ∃ F : Finset (Fin 2 → ℤ),
      ∀ η : E2, ‖η‖ ≤ R → S η = ∑ m ∈ F, φ (η - shift2 Λ m) := by
    obtain ⟨F, hF⟩ := hloc_fin R
    exact ⟨F, fun η hη => tsum_eq_sum fun m hm => hF η m hη hm⟩
  have hS_ge1 (η : E2) : 1 ≤ S η := by
    obtain ⟨m, hm⟩ := hcov' η
    obtain ⟨F, hF⟩ := hloc_fin ‖η‖
    have hsum : Summable (fun k : Fin 2 → ℤ => φ (η - shift2 Λ k)) :=
      summable_of_ne_finset_zero (s := F) fun k hk => hF η k le_rfl hk
    calc (1 : ℝ) = φ (η - shift2 Λ m) := (hφ_one hm.le).symm
      _ ≤ S η := hsum.le_tsum m fun _ _ => hφ_nn _
  have hS_smooth : ContDiff ℝ (⊤ : ℕ∞) S := by
    rw [contDiff_iff_contDiffAt]; intro η₀
    obtain ⟨F, hF⟩ := hS_eq_fin (‖η₀‖ + 1)
    have hsm_fin : ContDiff ℝ (⊤ : ℕ∞) (fun η : E2 => ∑ m ∈ F, φ (η - shift2 Λ m)) :=
      ContDiff.sum fun m _ => hφ_smooth.comp (contDiff_id.sub contDiff_const)
    refine hsm_fin.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds η₀ zero_lt_one] with η hη
    rw [Metric.mem_ball, dist_eq_norm] at hη
    have hle : ‖η‖ ≤ ‖η₀‖ + 1 :=
      calc ‖η‖ = ‖(η - η₀) + η₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖η - η₀‖ + ‖η₀‖ := norm_add_le _ _
        _ ≤ ‖η₀‖ + 1 := by linarith
    exact hF η hle
  have hS_per (η : E2) (k : Fin 2 → ℤ) : S (η + shift2 Λ k) = S η := by
    dsimp only [S]
    let e := Equiv.addLeft k
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun m => ?_
    have : (η + shift2 Λ k) - shift2 Λ (k + m) = η - shift2 Λ m := by
      have hadd : shift2 Λ (k + m) = shift2 Λ k + shift2 Λ m := by simp [shift2]; module
      rw [hadd]; abel
    change φ ((η + shift2 Λ k) - shift2 Λ (k + m)) = _
    rw [this]
  -- Step 3: Build `g : 𝓢(E2, ℂ)` via `g η = covol2 b * (φ η / S η)`!
  let g_real : E2 → ℝ := fun η => covol2 b * (φ η / S η)
  let g_fn : E2 → ℂ := fun η => (g_real η : ℂ)
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g_fn :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hφ_smooth.div hS_smooth fun η => by linarith [hS_ge1 η]))
  have hg_supp : HasCompactSupport g_fn := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) s₁) fun η hη => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hη; push Not at hη
    simp [g_fn, g_real, hφ_zero hη.le]
  let g : 𝓢(E2, ℂ) := hg_supp.toSchwartzMap hg_smooth
  have hg_tsupp : tsupport g ⊆ Metric.ball (0 : E2) s := by
    refine (closure_minimal (t := Metric.closedBall (0 : E2) s₁) (fun η hη => ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball hs₁_lt)
    by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right] at hnot; push Not at hnot
    apply hη; change g_fn η = 0; simp [g_fn, g_real, hφ_zero hnot.le]
  have hg_real_nn (η : E2) : (g η).im = 0 ∧ 0 ≤ (g η).re := by
    change ((g_real η : ℂ)).im = 0 ∧ 0 ≤ ((g_real η : ℂ)).re
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact mul_nonneg (covol2_pos_of_linIndep hb).le (div_nonneg (hφ_nn η) (by linarith [hS_ge1 η]))
  have hg0 : (∀ m : Fin 2 → ℤ, m ≠ 0 → s ≤ ‖shift2 Λ m‖) → g 0 = (covol2 b : ℂ) := by
    intro hmin
    have hS0 : S 0 = 1 := by
      dsimp only [S]; rw [tsum_eq_single (0 : Fin 2 → ℤ)]
      · simp [shift2, hφ_one (by rw [norm_zero]; exact hs'_pos.le)]
      · intro m hm
        apply hφ_zero; rw [zero_sub, norm_neg]; exact (hmin m hm).trans' hs₁_lt.le
    change ((covol2 b * (φ 0 / S 0) : ℝ) : ℂ) = _
    rw [hS0, hφ_one (by rw [norm_zero]; exact hs'_pos.le), div_one, mul_one]
  -- Step 4: Fold `(𝓕 g)(shift2 b n)` onto the fundamental parallelogram `P_Λ = TΛ '' [0, 1)²`!
  have hFg (n : Fin 2 → ℤ) : (𝓕 g) (shift2 b n) = if n = 0 then 1 else 0 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    let Q0 : Set E2 := WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)
    let PΛ : Set E2 := TΛ '' Q0
    have hQ0_meas : MeasurableSet Q0 :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.measurableSet_image.mpr
        (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    have hPΛ_meas : MeasurableSet PΛ :=
      TΛ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hQ0_meas
    -- Bound on `PΛ`: `∀ η ∈ PΛ, ‖η‖ ≤ ‖Λ 0‖ + ‖Λ 1‖`.
    have hPΛ_bd : ∀ η ∈ PΛ, ‖η‖ ≤ ‖Λ 0‖ + ‖Λ 1‖ := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have h0 : 0 ≤ a 0 ∧ a 0 < 1 := by simpa using ha 0 (Set.mem_univ _)
      have h1 : 0 ≤ a 1 ∧ a 1 < 1 := by simpa using ha 1 (Set.mem_univ _)
      change ‖a 0 • Λ 0 + a 1 • Λ 1‖ ≤ _
      calc ‖a 0 • Λ 0 + a 1 • Λ 1‖ ≤ ‖a 0 • Λ 0‖ + ‖a 1 • Λ 1‖ := norm_add_le _ _
        _ = a 0 * ‖Λ 0‖ + a 1 * ‖Λ 1‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.1, Real.norm_of_nonneg h1.1]
        _ ≤ 1 * ‖Λ 0‖ + 1 * ‖Λ 1‖ := by nlinarith [norm_nonneg (Λ 0), norm_nonneg (Λ 1)]
        _ = ‖Λ 0‖ + ‖Λ 1‖ := by ring
    -- Choose finite `F` covering ALL `m` where `(shift2 Λ m + PΛ) ∩ ball 0 s₁ ≠ ∅`!
    obtain ⟨F0, hF0⟩ := hloc_fin (‖Λ 0‖ + ‖Λ 1‖)
    let F : Finset (Fin 2 → ℤ) := F0.image (fun m => -m)
    -- Every `x ∈ tsupport g` lies in `shift2 Λ m + PΛ` for a UNIQUE `m ∈ F`!
    have htile_disj : Pairwise (Function.onFun Disjoint fun m : Fin 2 → ℤ => (fun η => shift2 Λ m + η) '' PΛ) := by
      intro m₁ m₂ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
      rintro _ ⟨η₁, ⟨_, ⟨a₁, ha₁, rfl⟩, rfl⟩, rfl⟩ ⟨η₂, ⟨_, ⟨a₂, ha₂, rfl⟩, rfl⟩, heq⟩
      have hT_eq : TΛ (WithLp.toLp 2 fun j => (m₁ j : ℝ) + a₁ j) = TΛ (WithLp.toLp 2 fun j => (m₂ j : ℝ) + a₂ j) := by
        change ((m₁ 0 : ℝ) + a₁ 0) • Λ 0 + ((m₁ 1 : ℝ) + a₁ 1) • Λ 1 =
          ((m₂ 0 : ℝ) + a₂ 0) • Λ 0 + ((m₂ 1 : ℝ) + a₂ 1) • Λ 1
        have h1 : shift2 Λ m₁ + (a₁ 0 • Λ 0 + a₁ 1 • Λ 1) = shift2 Λ m₂ + (a₂ 0 • Λ 0 + a₂ 1 • Λ 1) := heq.symm
        unfold shift2 at h1; rw [add_smul, add_smul, add_smul, add_smul]; rw [← add_assoc, ← add_assoc]
        -- Group terms
        have lhs_eq : (m₁ 0 : ℝ) • Λ 0 + a₁ 0 • Λ 0 + (m₁ 1 : ℝ) • Λ 1 + a₁ 1 • Λ 1 =
            ((m₁ 0 : ℝ) • Λ 0 + (m₁ 1 : ℝ) • Λ 1) + (a₁ 0 • Λ 0 + a₁ 1 • Λ 1) := by abel
        have rhs_eq : (m₂ 0 : ℝ) • Λ 0 + a₂ 0 • Λ 0 + (m₂ 1 : ℝ) • Λ 1 + a₂ 1 • Λ 1 =
            ((m₂ 0 : ℝ) • Λ 0 + (m₂ 1 : ℝ) • Λ 1) + (a₂ 0 • Λ 0 + a₂ 1 • Λ 1) := by abel
        rw [lhs_eq, rhs_eq]; exact h1
      have hinj := TΛ.injective hT_eq
      apply hne; funext j
      have hj := congrArg (fun v : E2 => v j) hinj
      have h1 : 0 ≤ a₁ j ∧ a₁ j < 1 := by simpa using ha₁ j (Set.mem_univ _)
      have h2 : 0 ≤ a₂ j ∧ a₂ j < 1 := by simpa using ha₂ j (Set.mem_univ _)
      have hdiff : ((m₁ j - m₂ j : ℤ) : ℝ) = a₂ j - a₁ j := by push_cast; linarith
      have hlt1 : -1 < ((m₁ j - m₂ j : ℤ) : ℝ) ∧ ((m₁ j - m₂ j : ℤ) : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have hltZ : (-1 : ℤ) < m₁ j - m₂ j ∧ m₁ j - m₂ j < 1 := ⟨by exact_mod_cast hlt1.1, by exact_mod_cast hlt1.2⟩
      omega
    have hsupp_in : Function.support (fun x : E2 => Real.fourierChar (-⟪x, shift2 b n⟫_ℝ) • g x) ⊆
        ⋃ m ∈ F, (fun η => shift2 Λ m + η) '' PΛ := by
      intro x hx
      have hgx : g x ≠ 0 := fun h0 => hx (by simp [h0])
      have hφx : φ x ≠ 0 := fun h0 => hgx (by change ((covol2 b * (φ x / S x) : ℝ) : ℂ) = 0; simp [h0])
      let α := TΛ.symm x
      let m : Fin 2 → ℤ := ![⌊α 0⌋, ⌊α 1⌋]
      let frac : E2 := WithLp.toLp 2 ![α 0 - (⌊α 0⌋ : ℝ), α 1 - (⌊α 1⌋ : ℝ)]
      have hη_mem : TΛ frac ∈ PΛ := ⟨frac, ⟨![α 0 - (⌊α 0⌋ : ℝ), α 1 - (⌊α 1⌋ : ℝ)], fun j _ => by
        fin_cases j
        · simp only [Set.mem_Ico]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        · simp only [Set.mem_Ico]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩, rfl⟩
      have hx_eq : shift2 Λ m + TΛ frac = x := by
        have h1 : TΛ α = shift2 Λ m + TΛ frac := by
          change α 0 • Λ 0 + α 1 • Λ 1 = ((⌊α 0⌋ : ℝ) • Λ 0 + (⌊α 1⌋ : ℝ) • Λ 1) +
            ((α 0 - (⌊α 0⌋ : ℝ)) • Λ 0 + (α 1 - (⌊α 1⌋ : ℝ)) • Λ 1)
          module
        rw [← h1, TΛ.apply_symm_apply]
      have hmF : m ∈ F := by
        have hnmF0 : -m ∈ F0 := by
          by_contra hnot
          have h0 := hF0 (TΛ frac) (-m) (hPΛ_bd _ hη_mem) hnot
          have heq : TΛ frac - shift2 Λ (-m) = x := by
            have : shift2 Λ (-m) = -shift2 Λ m := by simp [shift2]; module
            rw [this, sub_neg_eq_add, add_comm, hx_eq]
          rw [heq] at h0; exact hφx h0
        exact Finset.mem_image.mpr ⟨-m, hnmF0, neg_neg m⟩
      exact Set.mem_iUnion₂.mpr ⟨m, hmF, TΛ frac, hη_mem, hx_eq⟩
    let integr : E2 → ℂ := fun x => Real.fourierChar (-⟪x, shift2 b n⟫_ℝ) • g x
    have hint : Integrable integr volume := by
      refine (g.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul g.continuous).aestronglyMeasurable
      · dsimp only [integr]; rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    have hmeas_tile (m : Fin 2 → ℤ) : MeasurableSet ((fun η => shift2 Λ m + η) '' PΛ) :=
      (MeasurableEquiv.addLeft (shift2 Λ m)).measurableEmbedding.measurableSet_image.mpr hPΛ_meas
    -- Integral over `E2` = integral over `⋃ m ∈ F, shift2 Λ m + PΛ` = `∑ m ∈ F, ∫_{PΛ} integr (shift2 Λ m + η)`!
    have hfold : (∫ x : E2, integr x) = ∑ m ∈ F, ∫ η in PΛ, integr (shift2 Λ m + η) := by
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ m ∈ F, (fun η => shift2 Λ m + η) '' PΛ)
        fun x hx => by by_contra hne; exact hx (hsupp_in hne)]
      rw [MeasureTheory.integral_biUnion_finset F (fun m _ => hmeas_tile m)
        (fun m₁ _ m₂ _ hne => htile_disj hne) (fun m _ => hint.integrableOn)]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hpre : (fun η => shift2 Λ m + η) '' PΛ = (fun x => -shift2 Λ m + x) ⁻¹' PΛ := by
        ext x; simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨η, hη, rfl⟩; simpa using hη
        · intro hx'; exact ⟨-shift2 Λ m + x, hx', by abel⟩
      have hmp : MeasurePreserving (MeasurableEquiv.addLeft (shift2 Λ m)) volume volume :=
        measurePreserving_add_left volume (shift2 Λ m)
      have hchg := hmp.setIntegral_preimage_emb (MeasurableEquiv.addLeft (shift2 Λ m)).measurableEmbedding
        integr ((fun η => shift2 Λ m + η) '' PΛ)
      have hpre2 : (MeasurableEquiv.addLeft (shift2 Λ m)) ⁻¹' ((fun η => shift2 Λ m + η) '' PΛ) = PΛ := by
        ext η; simp [MeasurableEquiv.addLeft]
      rw [hpre2] at hchg; exact hchg.symm
    -- Simplify `integr (shift2 Λ m + η)` using `Λ`-periodicity of `fourierChar (-⟪·, shift2 b n⟫)` and `S`!
    have hper_int (m : Fin 2 → ℤ) (η : E2) :
        integr (shift2 Λ m + η) =
          (Real.fourierChar (-⟪η, shift2 b n⟫_ℝ) • ((covol2 b : ℂ))) * ((φ (η - shift2 Λ (-m)) / S η : ℝ) : ℂ) := by
      dsimp only [integr]
      have hchar : Real.fourierChar (-⟪shift2 Λ m + η, shift2 b n⟫_ℝ) = Real.fourierChar (-⟪η, shift2 b n⟫_ℝ) := by
        rw [inner_add_left, neg_add, AddChar.map_add_eq_mul]
        have hint_k : ⟪shift2 Λ m, shift2 b n⟫_ℝ = ((n 0 * m 0 + n 1 * m 1 : ℤ) : ℝ) := by
          rw [real_inner_comm]; exact shift2_inner_dual hb n m
        have h1 : Real.fourierChar (-⟪shift2 Λ m, shift2 b n⟫_ℝ) = 1 := by
          apply Subtype.ext; rw [Real.fourierChar_apply, Circle.coe_one, hint_k]
          have harg : ((2 * Real.pi * -((n 0 * m 0 + n 1 * m 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
              ((-(n 0 * m 0 + n 1 * m 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
        rw [h1, one_mul]
      have hSm : S (shift2 Λ m + η) = S η := by rw [add_comm, hS_per]
      have hφm : φ (shift2 Λ m + η) = φ (η - shift2 Λ (-m)) := by
        have : shift2 Λ (-m) = -shift2 Λ m := by simp [shift2]; module
        rw [this, sub_neg_eq_add, add_comm]
      rw [hchar]
      change Real.fourierChar (-⟪η, shift2 b n⟫_ℝ) • ((covol2 b * (φ (shift2 Λ m + η) / S (shift2 Λ m + η)) : ℝ) : ℂ) = _
      rw [hSm, hφm, Complex.ofReal_mul, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring
    have hint_m (m : Fin 2 → ℤ) : IntegrableOn (fun η : E2 => integr (shift2 Λ m + η)) PΛ volume := by
      have hcont : Continuous (fun η : E2 => integr (shift2 Λ m + η)) :=
        ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul g.continuous).comp
          (continuous_const.add continuous_id)
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (‖Λ 0‖ + ‖Λ 1‖))).mono_set fun η hη => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hPΛ_bd η hη
    rw [hfold, ← MeasureTheory.integral_finsetSum F fun m _ => hint_m m]
    have hsum_on_PΛ : Set.EqOn (fun η : E2 => ∑ m ∈ F, integr (shift2 Λ m + η))
        (fun η : E2 => (covol2 b : ℂ) * (Real.fourierChar (-⟪η, shift2 b n⟫_ℝ) : ℂ)) PΛ := by
      intro η hη
      simp_rw [hper_int]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]
      have hsum_φ : (∑ m ∈ F, φ (η - shift2 Λ (-m)) / S η) = 1 := by
        rw [← Finset.sum_div]
        have hF_eq : (∑ m ∈ F, φ (η - shift2 Λ (-m))) = ∑ k ∈ F0, φ (η - shift2 Λ k) := by
          dsimp only [F]
          rw [Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
          refine Finset.sum_congr rfl fun k _ => by rw [neg_neg]
        have hS_fin : S η = ∑ k ∈ F0, φ (η - shift2 Λ k) :=
          tsum_eq_sum fun k hk => hF0 η k (hPΛ_bd η hη) hk
        rw [hF_eq, ← hS_fin]
        exact div_self (by linarith [hS_ge1 η])
      rw [hsum_φ, Complex.ofReal_one, mul_one, Circle.smul_def, smul_eq_mul]; ring
    rw [MeasureTheory.setIntegral_congr_fun hPΛ_meas hsum_on_PΛ, MeasureTheory.integral_const_mul]
    -- Change of variables `η = TΛ (toLp 2 ![t₀, t₁])` on `[0, 1)²`!
    have hchg_PΛ : (∫ η in PΛ, (Real.fourierChar (-⟪η, shift2 b n⟫_ℝ) : ℂ)) =
        (covol2 Λ : ℂ) * ∫ t : Fin 2 → ℝ in Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1,
          (Real.fourierChar (-((t 0 * (n 0 : ℝ) + t 1 * (n 1 : ℝ)))) : ℂ) := by
      have h1 : (∫ η in PΛ, (Real.fourierChar (-⟪η, shift2 b n⟫_ℝ) : ℂ)) =
          |LinearMap.det ((TΛ : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2)| •
            ∫ u in Q0, (Real.fourierChar (-⟪TΛ u, shift2 b n⟫_ℝ) : ℂ) := by
        have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hQ0_meas
          (fun x _ => TΛ.hasFDerivAt.hasFDerivWithinAt) TΛ.injective.injOn
          (fun η => (Real.fourierChar (-⟪η, shift2 b n⟫_ℝ) : ℂ))
        change (∫ η in PΛ, (Real.fourierChar (-⟪η, shift2 b n⟫_ℝ) : ℂ)) =
          ∫ u in Q0, |LinearMap.det ((TΛ : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2)| •
            (Real.fourierChar (-⟪TΛ u, shift2 b n⟫_ℝ) : ℂ) at hchg
        rw [hchg, MeasureTheory.integral_smul]
      rw [h1, det_basisCLE2 hΛ_lin, Complex.real_smul]
      congr 1
      have hmp := (PiLp.volume_preserving_toLp (Fin 2))
      have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) ⁻¹' Q0 = Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1 := by
        ext t; simp only [Set.mem_preimage, Set.mem_image, Q0]
        exact ⟨fun ⟨x, hx, hEq⟩ => (WithLp.toLp_injective 2 hEq) ▸ hx, fun ht => ⟨t, ht, rfl⟩⟩
      have h2 := hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
        (fun u : E2 => (Real.fourierChar (-⟪TΛ u, shift2 b n⟫_ℝ) : ℂ)) Q0
      rw [hpre] at h2; rw [← h2]
      refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun t _ => ?_
      congr 2; congr 1
      change ⟪t 0 • Λ 0 + t 1 • Λ 1, (n 0 : ℝ) • b 0 + (n 1 : ℝ) • b 1⟫_ℝ = _
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real, real_inner_comm (b 0) (Λ 0), real_inner_comm (b 1) (Λ 0),
        real_inner_comm (b 0) (Λ 1), real_inner_comm (b 1) (Λ 1), Λ, dualBasis2_inner hb]
      norm_num
    rw [hchg_PΛ, ← mul_assoc, ← Complex.ofReal_mul]
    have hcov_prod : covol2 b * covol2 Λ = 1 := by
      rw [covol2_dualBasis2 hb]; exact mul_inv_cancel₀ (covol2_pos_of_linIndep hb).ne'
    rw [hcov_prod, Complex.ofReal_one, one_mul]
    -- Evaluate `∫_{[0,1)²} e^{-2πi (t 0 * n 0 + t 1 * n 1)} dt = if n = 0 then 1 else 0`!
    have h1d (k : ℤ) : (∫ x in Set.Ico (0 : ℝ) 1, (Real.fourierChar (-(x * (k : ℝ))) : ℂ)) = if k = 0 then 1 else 0 := by
      by_cases hk : k = 0
      · subst hk; simp
      · rw [ite_eq_right hk]
        have hcc : (∫ x in Set.Ico (0 : ℝ) 1, (Real.fourierChar (-(x * (k : ℝ))) : ℂ)) =
            ∫ x in (0 : ℝ)..(1 : ℝ), Complex.exp ((-2 * Real.pi * Complex.I * (k : ℂ)) * (x : ℂ)) := by
          rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Ico_eq_integral_Ioo]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun x _ => ?_
          rw [Real.fourierChar_apply]; congr 1; push_cast; ring
        rw [hcc]
        let c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ)
        have hc_ne : c ≠ 0 := by
          dsimp only [c]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero)
            (Int.cast_ne_zero.mpr hk)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (f' := fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (a := 0) (b := 1)
          (fun x _ => by
            have hd1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c x := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
            have hd2 := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hd1
            simpa [mul_div_cancel_right₀ _ hc_ne] using hd2.div_const c)
          (Continuous.intervalIntegrable (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)) _ _)
        rw [hftc, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        have hexp1 : Complex.exp c = 1 := by
          have : c = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by dsimp only [c]; push_cast; ring
          rw [this, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
        rw [hexp1, sub_self]
    -- Factor the 2D integral on `Fin 2 → ℝ` into the product of two 1D integrals!
    let eFin2 : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
    have hmp2 : MeasurePreserving eFin2 volume volume :=
      (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
    have hpre2 : eFin2 ⁻¹' (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) =
        Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
      ext ⟨x, y⟩; simp [eFin2, MeasurableEquiv.finTwoArrow, Fin.forall_fin_two]
    have hfac := hmp2.setIntegral_preimage_emb eFin2.measurableEmbedding
      (fun t : Fin 2 → ℝ => (Real.fourierChar (-(t 0 * (n 0 : ℝ) + t 1 * (n 1 : ℝ))) : ℂ))
      (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)
    rw [hpre2] at hfac; rw [← hfac]
    have hrew2 : (fun p : ℝ × ℝ => (Real.fourierChar (-(eFin2 p 0 * (n 0 : ℝ) + eFin2 p 1 * (n 1 : ℝ))) : ℂ)) =
        fun p : ℝ × ℝ => (Real.fourierChar (-(p.1 * (n 0 : ℝ))) : ℂ) * (Real.fourierChar (-(p.2 * (n 1 : ℝ))) : ℂ) := by
      funext ⟨x, y⟩
      have h0 : eFin2 (x, y) 0 = x := rfl
      have h1 : eFin2 (x, y) 1 = y := rfl
      rw [h0, h1, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    rw [hrew2, Measure.volume_eq_prod]
    rw [MeasureTheory.setIntegral_prod_mul
      (f := fun x : ℝ => (Real.fourierChar (-(x * (n 0 : ℝ))) : ℂ))
      (g := fun y : ℝ => (Real.fourierChar (-(y * (n 1 : ℝ))) : ℂ)), h1d (n 0), h1d (n 1)]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [ite_eq_right hn]
      have hor : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
        by_contra hall; push Not at hall; apply hn; funext j; fin_cases j <;> [exact hall.1; exact hall.2]
      rcases hor with h | h <;> simp [h]
  exact ⟨g, hg_supp, hg_tsupp, hg_real_nn, hg0, hFg⟩

/-- **Smooth band-limited cardinal test (Section 4 & 7.1):**
if every point of `ℝ²` lies at distance `< s` from `Λ = P^*`, there exists `g ∈ C_c^∞(B_s(0))`
with `g 0 = covol2 b` and `(𝓕 g)(shift2 b n) = δ_{n,0}` for all `n : Fin 2 → ℤ`. -/
theorem cardinal_test_2d {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    {s : ℝ} (hs : 0 < s)
    (hmin : ∀ m : Fin 2 → ℤ, m ≠ 0 → s ≤ ‖shift2 (dualBasis2 b) m‖)
    (hcov : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 (dualBasis2 b) m‖ < s) :
    ∃ g : 𝓢(E2, ℂ),
      HasCompactSupport g ∧
      tsupport g ⊆ Metric.ball (0 : E2) s ∧
      g 0 = (covol2 b : ℂ) ∧
      ∀ n : Fin 2 → ℤ, (𝓕 g) (shift2 b n) = if n = 0 then 1 else 0 := by
  obtain ⟨g, hgc, hgs, _, hg0, hFg⟩ := cardinal_test_2d_general hb hs hcov
  exact ⟨g, hgc, hgs, hg0 hmin, hFg⟩

/-! ### 3. Fiber Fourier Gap from Dual Covering Radius -/

/-- **Section 4 & 7.1 fiber Fourier gap:**
if `Λ = P^*` has covering radius `≤ d < 1`, then every horizontal fiber `horizFiber X b n`
is translation-bounded and obeys `PlanarGapRadius r ((1/2) * covol2 b)` with `r = √(1 - d²)`. -/
theorem fiber_gap_of_covering {X : Config} {b : Fin 2 → E2} {d : ℝ}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hb : LinearIndependent ℝ b)
    (hproj : ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (X.pos i) = shift2 b n)
    (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hcov : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 (dualBasis2 b) m‖ ≤ d) :
    ∀ n : Fin 2 → ℤ,
      (horizFiber X b n).TranslationBounded ∧
      (horizFiber X b n).PlanarGapRadius (Real.sqrt (1 - d ^ 2)) ((1 / 2 : ℝ) * covol2 b) := by
  have hdual_min := dual_lattice_min_ge_one hbX hgX hb hproj
  intro n
  constructor
  · obtain ⟨MX, hMX⟩ := hbX
    refine ⟨MX, fun u => ?_⟩
    let t4 : E4 := combine2 u (-shift2 b n)
    have hsub : (((horizFiber X b n).translate u).window 1).image Subtype.val ⊆ (X.translate t4).window 1 := by
      intro i hi; obtain ⟨⟨i', hi'⟩, hmem, rfl⟩ := Finset.mem_image.mp hi
      refine Config.mem_window.mpr ?_
      have hlt := Config2.mem_window.mp hmem
      change ‖projX (X.pos i') + u‖ < 1 at hlt
      have hsq : ‖X.pos i' + t4‖ ^ 2 = ‖projX (X.pos i') + u‖ ^ 2 + ‖projY (X.pos i') - shift2 b n‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Fin.sum_univ_two, t4, combine2, projX, projY,
          PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Real.norm_eq_abs, sq_abs]; ring
      rw [hi', sub_self, norm_zero, zero_pow (by norm_num), add_zero] at hsq
      change ‖X.pos i' + t4‖ < 1
      nlinarith [norm_nonneg (X.pos i' + t4), norm_nonneg (projX (X.pos i') + u)]
    rw [← Finset.card_image_of_injective (((horizFiber X b n).translate u).window 1) Subtype.val_injective]
    exact (Finset.card_le_card hsub).trans (hMX t4)
  · intro f hfc hfs
    let r : ℝ := Real.sqrt (1 - d ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
    have hr_sq : r ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (by nlinarith)
    -- Shrink `tsupport f ⊆ ball 0 r'` for `0 < r' < r`!
    have hr'_ex : ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ tsupport f ⊆ Metric.ball (0 : E2) r' := by
      by_cases hne : (tsupport f).Nonempty
      · obtain ⟨x₀, hx₀, hmax⟩ := hfc.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
        have hlt : ‖x₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hfs hx₀
        refine ⟨(‖x₀‖ + r) / 2, by linarith [norm_nonneg x₀], by linarith, fun x hx => ?_⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖x‖ ≤ ‖x₀‖ := hmax hx
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨r / 2, by positivity, by linarith, by rw [hne]; exact Set.empty_subset _⟩
    obtain ⟨r', hr'_pos, hr'_lt, hfs'⟩ := hr'_ex
    let s : ℝ := Real.sqrt (1 - r' ^ 2)
    have hs_sq : s ^ 2 = 1 - r' ^ 2 := Real.sq_sqrt (by nlinarith)
    have hs_gt_d : d < s := by nlinarith [Real.sqrt_nonneg (1 - r' ^ 2)]
    have hs_pos : 0 < s := by linarith
    have hs_lt1 : s < 1 := by nlinarith [Real.sqrt_nonneg (1 - r' ^ 2)]
    obtain ⟨g, hgc, hgs, hg0, hFg⟩ := cardinal_test_2d hb hs_pos
      (fun m hm => hs_lt1.le.trans (hdual_min m hm))
      (fun η => let ⟨m, hm⟩ := hcov η; ⟨m, hm.trans_lt hs_gt_d⟩)
    obtain ⟨F, hFc, hF_eq, hFF_eq⟩ := prodSchwartz4' f g hfc hgc
    have hFs : tsupport F ⊆ Metric.ball (0 : E4) 1 := by
      have hclosed : IsClosed ((projX ⁻¹' tsupport f) ∩ (projY ⁻¹' tsupport g)) := by
        have hcX : Continuous projX :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
        have hcY : Continuous projY :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
        exact (isClosed_tsupport f |>.preimage hcX).inter (isClosed_tsupport g |>.preimage hcY)
      refine (closure_minimal (t := (projX ⁻¹' tsupport f) ∩ (projY ⁻¹' tsupport g)) (fun z hz => ?_) hclosed).trans ?_
      · have hne : f (projX z) * g (projY z) ≠ 0 := by rwa [← hF_eq z]
        exact ⟨subset_tsupport _ (left_ne_zero_of_mul hne), subset_tsupport _ (right_ne_zero_of_mul hne)⟩
      · rintro z ⟨hx, hy⟩
        have hfx : ‖projX z‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hfs' hx
        have hgy : ‖projY z‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hgs hy
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖z‖ ^ 2 = ‖projX z‖ ^ 2 + ‖projY z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_four, Fin.sum_univ_two, projX, projY, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg z, norm_nonneg (projX z), norm_nonneg (projY z)]
    -- Apply `hgX` translated by `-combine2 0 (shift2 b n)` to `F`!
    have hgap := (hgX.translate (-combine2 0 (shift2 b n))) F hFc hFs
    have hF0 : F 0 = f 0 * (covol2 b : ℂ) := by
      have h0X : projX (0 : E4) = 0 := by ext j; fin_cases j <;> simp [projX]
      have h0Y : projY (0 : E4) = 0 := by ext j; fin_cases j <;> simp [projY]
      rw [hF_eq 0, h0X, h0Y, hg0]
    rw [hF0] at hgap
    have hsum_val : (1 / 2 : ℂ) * (f 0 * (covol2 b : ℂ)) = (((1 / 2 : ℝ) * covol2 b : ℝ) : ℂ) * f 0 := by
      push_cast; ring
    rw [hsum_val] at hgap
    -- Restrict the `HasSum` to the subtype `{i : X.Site // projY (X.pos i) = shift2 b n}` since all other terms vanish!
    have hzero_out (i : X.Site) (hi : projY (X.pos i) ≠ shift2 b n) :
        (𝓕 F) ((X.translate (-combine2 0 (shift2 b n))).pos i) = 0 := by
      rw [hFF_eq]
      obtain ⟨m, hm⟩ := hproj i
      have hpy : projY (X.pos i + -combine2 0 (shift2 b n)) = shift2 b (m - n) := by
        have h1 : projY (X.pos i + -combine2 0 (shift2 b n)) = projY (X.pos i) - shift2 b n := by
          ext j; fin_cases j <;> simp [projY, combine2, sub_eq_add_neg]
        rw [h1, hm]; simp [shift2]; module
      have hne : m - n ≠ 0 := by
        intro h0; apply hi; rw [hm]
        have : m = n := sub_eq_zero.mp h0; rw [this]
      change (𝓕 f) _ * (𝓕 g) (projY (X.pos i + -combine2 0 (shift2 b n))) = 0
      rw [hpy, hFg (m - n), ite_eq_right hne, mul_zero]
    have hsub_hs := (hasSum_subtype_iff_of_support_subset (s := {i : X.Site | projY (X.pos i) = shift2 b n})
      (fun i hi => by by_contra hne; exact hi (hzero_out i hne))).mpr hgap
    refine hsub_hs.congr_fun fun i => ?_
    change (𝓕 f) (projX (X.pos i.val)) = (𝓕 F) (X.pos i.val + -combine2 0 (shift2 b n))
    symm
    rw [hFF_eq]
    have hpx : projX (X.pos i.val + -combine2 0 (shift2 b n)) = projX (X.pos i.val) := by
      ext j; fin_cases j <;> simp [projX, combine2]
    have hpy : projY (X.pos i.val + -combine2 0 (shift2 b n)) = shift2 b 0 := by
      have h1 : projY (X.pos i.val + -combine2 0 (shift2 b n)) = projY (X.pos i.val) - shift2 b n := by
        ext j; fin_cases j <;> simp [projY, combine2, sub_eq_add_neg]
      rw [h1, i.property, sub_self]; simp [shift2]
    rw [hpx, hpy, hFg 0, ite_eq_left rfl, mul_one]

/-! ### 4. Simultaneous Horizontal Averaging -/

/-- Rescaling a `Config2` by `r > 0` sends `PlanarGapRadius r ρ` to `UnitGap (ρ / r²)`. -/
private def scaleConfig2' {r : ℝ} (hr : 0 < r) (N : Config2) : Config2 where
  Site := N.Site
  pos i := r • N.pos i
  finite R := by
    refine (N.finite (R / r)).subset fun i hi => ?_
    change ‖r • N.pos i‖ < R at hi
    rw [norm_smul, Real.norm_of_nonneg hr.le] at hi
    exact (lt_div_iff₀' hr).mpr hi

private theorem scaleConfig2'_translationBounded {r : ℝ} (hr : 0 < r) {N : Config2}
    (hb : N.TranslationBounded) : (scaleConfig2' hr N).TranslationBounded := by
  obtain ⟨M, hM⟩ := hb
  let K : ℕ := Nat.ceil (r⁻¹) + 1
  let G : Finset (ℤ × ℤ) := (Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))
  refine ⟨G.card * M, fun t => ?_⟩
  have hsub : ((scaleConfig2' hr N).translate t).window 1 ⊆
      G.biUnion fun p => (N.translate (r⁻¹ • t - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1 := by
    intro i hi
    have hni : ‖N.pos i + r⁻¹ • t‖ < r⁻¹ := by
      have h1 := Config2.mem_window.mp hi
      change ‖r • N.pos i + t‖ < 1 at h1
      have heq : r • N.pos i + t = r • (N.pos i + r⁻¹ • t) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg hr.le] at h1
      have h1' : ‖N.pos i + r⁻¹ • t‖ < 1 / r := (lt_div_iff₀' hr).mpr (by linarith)
      rwa [one_div] at h1'
    let w : E2 := N.pos i + r⁻¹ • t
    let p0 : ℤ := ⌊w 0 + 1 / 2⌋; let p1 : ℤ := ⌊w 1 + 1 / 2⌋
    refine Finset.mem_biUnion.mpr ⟨(p0, p1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩
    · have hw0 : |w 0| ≤ r⁻¹ := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0) hni.le
      have hK : r⁻¹ + 1 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil (r⁻¹)]
      exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hw0).1]),
        Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hw0).2])⟩
    · have hw1 : |w 1| ≤ r⁻¹ := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1) hni.le
      have hK : r⁻¹ + 1 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil (r⁻¹)]
      exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hw1).1]),
        Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hw1).2])⟩
    · refine Config2.mem_window.mpr ?_
      change ‖N.pos i + (r⁻¹ • t - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])‖ < 1
      have : N.pos i + (r⁻¹ • t - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]) =
          w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)] := by dsimp only [w]; abel
      rw [this]
      have h0 : |w 0 - (p0 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [p0]; linarith [Int.floor_le (w.ofLp 0 + 1 / 2)],
        by dsimp only [p0]; linarith [Int.lt_floor_add_one (w.ofLp 0 + 1 / 2)]⟩
      have h1 : |w 1 - (p1 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [p1]; linarith [Int.floor_le (w.ofLp 1 + 1 / 2)],
        by dsimp only [p1]; linarith [Int.lt_floor_add_one (w.ofLp 1 + 1 / 2)]⟩
      have hsq : ‖w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]‖ ^ 2 ≤ 1 / 2 := by
        rw [norm_sq_e2]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2]
      nlinarith [norm_nonneg (w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])]
  calc (((scaleConfig2' hr N).translate t).window 1).card
      ≤ (G.biUnion fun p => (N.translate (r⁻¹ • t - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ G, ((N.translate (r⁻¹ • t - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ G, M := Finset.sum_le_sum fun p _ => hM _
    _ = G.card * M := by simp

private theorem scaleConfig2'_unitGap {r ρ : ℝ} (hr : 0 < r) {N : Config2}
    (hg : N.PlanarGapRadius r ρ) :
    (PlanarWeighted.ofConfig2 (scaleConfig2' hr N)).UnitGap (ρ / r ^ 2) := by
  intro f hfc hfs
  let S_inv : E2 →L[ℝ] E2 := r⁻¹ • ContinuousLinearMap.id ℝ E2
  have hS_anti : AntilipschitzWith ‖r‖₊ (S_inv : E2 → E2) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    change ‖x - y‖ ≤ ‖r‖ * ‖r⁻¹ • x - r⁻¹ • y‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    field_simp [hr.ne']; rfl
  let f_r : 𝓢(E2, ℂ) := SchwartzMap.compCLMOfAntilipschitz (𝕜 := ℝ) S_inv.hasTemperateGrowth hS_anti f
  have hfr_apply (x : E2) : f_r x = f (r⁻¹ • x) := rfl
  have hfr_supp : HasCompactSupport f_r := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) r) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx; push Not at hx
    rw [hfr_apply]; by_contra hne; have hm := hfs (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hm
    have : ‖x‖ < r := by rwa [inv_mul_lt_iff₀ hr, mul_one] at hm
    linarith
  have hfr_tsupp : tsupport f_r ⊆ Metric.ball (0 : E2) r := by
    have hclosed : IsClosed ((fun x : E2 => r • x) '' tsupport f) :=
      (hfc.isCompact.image (continuous_const_smul r)).isClosed
    refine (closure_minimal (t := (fun x : E2 => r • x) '' tsupport f) (fun x hx => ?_) hclosed).trans ?_
    · refine ⟨r⁻¹ • x, subset_tsupport _ (by simpa [hfr_apply] using hx), ?_⟩
      dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro _ ⟨u, hu, rfl⟩
      have hm := hfs hu; rw [Metric.mem_ball, dist_zero_right] at hm ⊢
      rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
  have hFfr (x : E2) : (𝓕 f_r) x = ((r ^ 2 : ℝ) : ℂ) * (𝓕 f) (r • x) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    let L : E2 ≃L[ℝ] E2 :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun u => r • u
          invFun := fun u => r⁻¹ • u
          map_add' := fun a b => smul_add r a b
          map_smul' := fun c a => by simp only [RingHom.id_apply]; rw [smul_comm]
          left_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          right_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] }
    have hdetL : |LinearMap.det (L : E2 →L[ℝ] E2).toLinearMap| = r ^ 2 := by
      let eb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix eb, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix eb eb (L : E2 →L[ℝ] E2).toLinearMap 0 0 = r := by simp [LinearMap.toMatrix_apply, L, eb]
      have h01 : LinearMap.toMatrix eb eb (L : E2 →L[ℝ] E2).toLinearMap 0 1 = 0 := by simp [LinearMap.toMatrix_apply, L, eb]
      have h10 : LinearMap.toMatrix eb eb (L : E2 →L[ℝ] E2).toLinearMap 1 0 = 0 := by simp [LinearMap.toMatrix_apply, L, eb]
      have h11 : LinearMap.toMatrix eb eb (L : E2 →L[ℝ] E2).toLinearMap 1 1 = r := by simp [LinearMap.toMatrix_apply, L, eb]
      rw [h00, h01, h10, h11, mul_zero, sub_zero, ← sq, abs_of_pos (sq_pos_of_pos hr)]
    have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun u _ => L.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn
      (fun w : E2 => Real.fourierChar (-⟪w, x⟫_ℝ) • f_r w)
    have himg : (L '' Set.univ) = Set.univ := Set.image_univ_of_surjective L.surjective
    rw [himg, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hchg
    change (∫ v : E2, Real.fourierChar (-⟪v, x⟫_ℝ) • f_r v) =
      ∫ u : E2, |LinearMap.det (L : E2 →L[ℝ] E2).toLinearMap| • Real.fourierChar (-⟪L u, x⟫_ℝ) • f_r (L u) at hchg
    rw [hdetL] at hchg
    rw [hchg, MeasureTheory.integral_smul, Complex.real_smul]
    congr 1; congr 1; funext u
    change Real.fourierChar (-⟪r • u, x⟫_ℝ) • f (r⁻¹ • (r • u)) =
      Real.fourierChar (-⟪u, r • x⟫_ℝ) • f u
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hgap := hg f_r hfr_supp hfr_tsupp
  have hfr0 : f_r 0 = f 0 := by rw [hfr_apply, smul_zero]
  rw [hfr0] at hgap
  have hmul := hgap.mul_left (((r ^ 2 : ℝ) : ℂ)⁻¹)
  have hr2_ne : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos hr).ne'
  refine (hmul.congr_fun fun i => ?_).trans_eq ?_
  · change ((1 : ℝ) : ℂ) * (𝓕 f) (r • N.pos i) = (((r ^ 2 : ℝ) : ℂ)⁻¹) * (𝓕 f_r) (N.pos i)
    rw [hFfr, inv_mul_cancel_left₀ hr2_ne, Complex.ofReal_one, one_mul]
  · rw [Complex.ofReal_div, div_eq_mul_inv, mul_left_comm, mul_assoc]

private theorem volume_ball_e2'' (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    have : (((2 : ℕ) : ℝ) / 2 + 1) = (1 : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, one_mul]
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private theorem planarWindowError_integrableOn_ball'
    (f : 𝓢(E2, ℂ)) (ρ : ℝ) (P : PlanarWeighted) (R s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t => planarWindowError f ρ P R t) (Metric.ball (0 : E2) s) volume := by
  let W : Finset P.N.Site := P.N.window (s + R)
  have hvol_ne : volume (Metric.ball (0 : E2) s) ≠ ⊤ := by
    rw [volume_ball_e2'' 0 hs.le]; exact ENNReal.ofReal_lt_top.ne
  have heq_on : Set.EqOn (fun t => planarWindowError f ρ P R t)
      (fun t => (∑ i ∈ W, (Metric.ball (P.N.pos i) R).indicator (fun _ => |P.w i - ρ / alpha|) t) +
        ∑ i ∈ W, ∑ j ∈ W.erase i, (Metric.ball (P.N.pos i) R ∩ Metric.ball (P.N.pos j) R).indicator
          (fun _ => ((𝓕 f) (P.N.pos i - P.N.pos j)).re) t)
      (Metric.ball (0 : E2) s) := by
    intro t ht
    let Wt : Finset P.N.Site := W.filter fun i => t ∈ Metric.ball (P.N.pos i) R
    have hWt_mem (i : (P.translate (-t)).N.Site) :
        i ∈ (P.translate (-t)).N.window R ↔ (i : P.N.Site) ∈ Wt := by
      let j : P.N.Site := i
      have h1 : i ∈ (P.translate (-t)).N.window R ↔ ‖P.N.pos j + -t‖ < R := Config2.mem_window
      have h2 : j ∈ Wt ↔ ‖P.N.pos j‖ < s + R ∧ ‖t - P.N.pos j‖ < R := by
        dsimp only [Wt]; rw [Finset.mem_filter, Config2.mem_window, Metric.mem_ball, dist_eq_norm]
      change i ∈ (P.translate (-t)).N.window R ↔ j ∈ Wt
      rw [h1, h2, ← sub_eq_add_neg, norm_sub_rev]
      constructor
      · intro h
        have htn : ‖t‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using ht
        refine ⟨?_, h⟩
        calc ‖P.N.pos j‖ = ‖(P.N.pos j - t) + t‖ := by rw [sub_add_cancel]
          _ ≤ ‖P.N.pos j - t‖ + ‖t‖ := norm_add_le _ _
          _ < s + R := by rw [norm_sub_rev]; linarith
      · exact fun ⟨_, h⟩ => h
    dsimp only; unfold planarWindowError
    have h1 : (∑ i ∈ (P.translate (-t)).N.window R, |P.w i - ρ / alpha|) =
        ∑ i ∈ W, (Metric.ball (P.N.pos i) R).indicator (fun _ => |P.w i - ρ / alpha|) t := by
      have hsame : (∑ i ∈ (P.translate (-t)).N.window R, |P.w i - ρ / alpha|) =
          ∑ i ∈ Wt, |P.w i - ρ / alpha| :=
        Finset.sum_bij (fun i _ => (i : P.N.Site))
          (fun i hi => (hWt_mem i).mp hi)
          (fun _ _ _ _ h => h)
          (fun i hi => ⟨i, (hWt_mem i).mpr hi, rfl⟩)
          (fun _ _ => rfl)
      rw [hsame, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by
        by_cases h : t ∈ Metric.ball (P.N.pos i) R <;> simp [Set.indicator, h]
    have h2 : (∑ i ∈ (P.translate (-t)).N.window R,
          ∑ j ∈ ((P.translate (-t)).N.window R).erase i,
            ((𝓕 f) (P.N.pos i - P.N.pos j)).re) =
        ∑ i ∈ W, ∑ j ∈ W.erase i,
          (Metric.ball (P.N.pos i) R ∩ Metric.ball (P.N.pos j) R).indicator
            (fun _ => ((𝓕 f) (P.N.pos i - P.N.pos j)).re) t := by
      have hsame : (∑ i ∈ (P.translate (-t)).N.window R,
            ∑ j ∈ ((P.translate (-t)).N.window R).erase i,
              ((𝓕 f) (P.N.pos i - P.N.pos j)).re) =
          ∑ i ∈ Wt, ∑ j ∈ Wt.erase i, ((𝓕 f) (P.N.pos i - P.N.pos j)).re :=
        Finset.sum_bij (fun i _ => (i : P.N.Site))
          (fun i hi => (hWt_mem i).mp hi)
          (fun _ _ _ _ h => h)
          (fun i hi => ⟨i, (hWt_mem i).mpr hi, rfl⟩)
          (fun i _ => Finset.sum_bij (fun j _ => (j : P.N.Site))
            (fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, (hWt_mem j).mp (Finset.mem_erase.mp hj).2⟩)
            (fun _ _ _ _ h => h)
            (fun j hj => ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, (hWt_mem j).mpr (Finset.mem_erase.mp hj).2⟩, rfl⟩)
            (fun _ _ => rfl))
      rw [hsame, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : t ∈ Metric.ball (P.N.pos i) R
      · rw [ite_eq_left hi]
        have herase : Wt.erase i = (W.erase i).filter fun j => t ∈ Metric.ball (P.N.pos j) R := by
          ext j; simp only [Wt, Finset.mem_erase, Finset.mem_filter]; tauto
        rw [herase, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by
          by_cases hj : t ∈ Metric.ball (P.N.pos j) R <;> simp [Set.indicator, hi, hj]
      · rw [ite_eq_right hi]
        symm; exact Finset.sum_eq_zero fun j _ => by simp [Set.indicator, hi]
    exact congrArg₂ (· + ·) h1 h2
  refine IntegrableOn.congr_fun ?_ heq_on.symm Metric.isOpen_ball.measurableSet
  refine IntegrableOn.add (MeasureTheory.integrable_finsetSum _ fun i _ =>
    (integrableOn_const hvol_ne).indicator Metric.isOpen_ball.measurableSet)
    (MeasureTheory.integrable_finsetSum _ fun i _ => MeasureTheory.integrable_finsetSum _ fun j _ =>
      (integrableOn_const hvol_ne).indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet)

/-- **Simultaneous horizontal averaging (Section 4 & 7.2):**
when `(covol2 b)⁻¹ * (1 - d²) = 1 / √3`, there is a sequence of horizontal translates of `X`
converging vaguely to `X∞` (still `TranslationBounded`, `UnitGap`, projecting into `shift2 b`)
such that EVERY fiber `horizFiber X∞ b n` is a translated triangular lattice of minimum
`(2 / √3) / √(1 - d²)`. -/
theorem simultaneous_layers_triangular
    (hPack : PlanarPackingCert)
    {X : Config} {b : Fin 2 → E2} {d : ℝ}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hb : LinearIndependent ℝ b)
    (hproj : ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (X.pos i) = shift2 b n)
    (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hcov : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 (dualBasis2 b) m‖ ≤ d)
    (hsat : (covol2 b)⁻¹ * (1 - d ^ 2) = 1 / Real.sqrt 3) :
    let r := Real.sqrt (1 - d ^ 2)
    ∃ (x : ℕ → E2) (X_lim : Config)
      (H : (Fin 2 → ℤ) → Fin 2 → E2) (t : (Fin 2 → ℤ) → E2),
      Config.Vague (fun k => X.translate (combine2 (x k) 0)) X_lim ∧
      X_lim.TranslationBounded ∧ X_lim.UnitGap ∧
      (∀ i : X_lim.Site, ∃ n : Fin 2 → ℤ, projY (X_lim.pos i) = shift2 b n) ∧
      (∀ n : Fin 2 → ℤ,
        IsTriangularLattice2 (H n) ((2 / Real.sqrt 3) / r) ∧
        ∃ e : (horizFiber X_lim b n).Site ≃ (Fin 2 → ℤ),
          ∀ i, (horizFiber X_lim b n).pos i = t n + shift2 (H n) (e i)) := by
  intro r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  have hα_pos : 0 < alpha := by unfold alpha; positivity
  have hρ_eq : ((1 / 2 : ℝ) * covol2 b) / r ^ 2 = alpha := by
    rw [hr_sq]; unfold alpha
    have hcov_pos : 0 < covol2 b := covol2_pos_of_linIndep hb
    have h1d_pos : 0 < 1 - d ^ 2 := by nlinarith
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have h1 : (1 - d ^ 2) * Real.sqrt 3 = covol2 b := by
      have := congrArg (fun z => z * covol2 b * Real.sqrt 3) hsat
      field_simp [hcov_pos.ne', h3ne] at this; linarith
    field_simp [h1d_pos.ne']; linarith
  obtain ⟨f, hf_real, _, hf0, hf_le, hF0, hF_nn, hF_zeros⟩ := hPack
  have hfib_gap := fiber_gap_of_covering hbX hgX hb hproj hd0 hd1 hcov
  let Pn (n : Fin 2 → ℤ) : PlanarWeighted := PlanarWeighted.ofConfig2 (scaleConfig2' hr_pos (horizFiber X b n))
  have hPn_tb (n : Fin 2 → ℤ) : (Pn n).N.TranslationBounded :=
    scaleConfig2'_translationBounded hr_pos (hfib_gap n).1
  have hPn_mb (n : Fin 2 → ℤ) : (Pn n).MassBounded := by
    obtain ⟨M, hM⟩ := hPn_tb n
    exact ⟨(M : ℝ), Nat.cast_nonneg M, fun t => by
      simpa [Pn, PlanarWeighted.ofConfig2] using (by exact_mod_cast hM t : ((((Pn n).N.translate t).window 1).card : ℝ) ≤ (M : ℝ))⟩
  have hPn_gap (n : Fin 2 → ℤ) : (Pn n).UnitGap alpha := by
    rw [← hρ_eq]; exact scaleConfig2'_unitGap hr_pos (hfib_gap n).2
  have hPn_avg (n : Fin 2 → ℤ) (R : ℝ) (hR : 0 < R) :
      Tendsto (fun s : ℝ =>
        (∫ t in Metric.ball (0 : E2) s, planarWindowError f alpha (Pn n) R t) / (Real.pi * s ^ 2))
        atTop (𝓝 0) :=
    planar_window_error_avg_zero_case2 hα_pos (hPn_tb n) (hPn_mb n) (hPn_gap n)
      (fun _ => by simp [Pn, PlanarWeighted.ofConfig2, div_self hα_pos.ne'])
      f hf_real hf0 hf_le hF0 hF_nn R hR
  let box (k : ℕ) : Finset (Fin 2 → ℤ) :=
    ((Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ))).image fun p => ![p.1, p.2]
  have hint_err (n : Fin 2 → ℤ) (R s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t : E2 => planarWindowError f alpha (Pn n) R t) (Metric.ball (0 : E2) s) volume :=
    planarWindowError_integrableOn_ball' f alpha (Pn n) R s hs
  have ht_ex (k : ℕ) : ∃ t0 : E2,
      (∑ n ∈ box k, planarWindowError f alpha (Pn n) ((k + 1 : ℕ) : ℝ) t0) < 1 / ((k : ℝ) + 1) := by
    have hsum_zero : Tendsto (fun s : ℝ =>
        (∫ t in Metric.ball (0 : E2) s, ∑ n ∈ box k, planarWindowError f alpha (Pn n) ((k + 1 : ℕ) : ℝ) t) /
          (Real.pi * s ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ =>
          ∑ n ∈ box k, (∫ t in Metric.ball (0 : E2) s, planarWindowError f alpha (Pn n) ((k + 1 : ℕ) : ℝ) t) /
            (Real.pi * s ^ 2)) atTop (𝓝 0) := by
        have hsum_ind : ∀ F : Finset (Fin 2 → ℤ),
            Tendsto (fun s : ℝ =>
              ∑ n ∈ F, (∫ t in Metric.ball (0 : E2) s, planarWindowError f alpha (Pn n) ((k + 1 : ℕ) : ℝ) t) /
                (Real.pi * s ^ 2)) atTop (𝓝 0) := by
          intro F; induction F using Finset.induction_on with
          | empty => simp
          | @insert m F hm ih =>
            simp_rw [Finset.sum_insert hm]
            simpa using (hPn_avg m ((k + 1 : ℕ) : ℝ) (by positivity)).add ih
        exact hsum_ind (box k)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [MeasureTheory.integral_finsetSum _ fun n _ => hint_err n ((k + 1 : ℕ) : ℝ) s hs, Finset.sum_div]
    obtain ⟨s, hs_lt, hs_pos⟩ :=
      ((hsum_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))).and
        (eventually_gt_atTop (0 : ℝ))).exists
    by_contra hall; push Not at hall
    have hge : (1 / ((k : ℝ) + 1)) * (Real.pi * s ^ 2) ≤
        ∫ t in Metric.ball (0 : E2) s, ∑ n ∈ box k, planarWindowError f alpha (Pn n) ((k + 1 : ℕ) : ℝ) t := by
      have hconst : (∫ _t in Metric.ball (0 : E2) s, (1 / ((k : ℝ) + 1))) =
          (1 / ((k : ℝ) + 1)) * (Real.pi * s ^ 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_ball_e2'' 0 hs_pos.le,
          ENNReal.toReal_ofReal (by positivity), mul_comm]
      rw [← hconst]
      exact MeasureTheory.setIntegral_mono_on
        (integrableOn_const (by rw [volume_ball_e2'' 0 hs_pos.le]; exact ENNReal.ofReal_lt_top.ne))
        (MeasureTheory.integrable_finsetSum _ fun n _ => hint_err n ((k + 1 : ℕ) : ℝ) s hs_pos)
        Metric.isOpen_ball.measurableSet fun t _ => hall t
    have := (div_lt_iff₀ (show (0 : ℝ) < Real.pi * s ^ 2 by positivity)).mp hs_lt
    linarith
  choose t_seq ht_seq using ht_ex
  obtain ⟨MX, hMX⟩ := hbX
  let x_raw (k : ℕ) : E2 := -(r⁻¹ • t_seq k)
  have hX_bd (j : ℕ) : ∃ B : ℕ, ∀ k : ℕ, ((X.translate (combine2 (x_raw k) 0)).window (j : ℝ)).card ≤ B := by
    refine ⟨Nat.ceil ((256 * ((MX : ℝ) + 1)) * (1 + (j : ℝ)) ^ 4), fun k => ?_⟩
    have htr : ∀ u : E4, (((X.translate (combine2 (x_raw k) 0)).translate u).window 1).card ≤ MX := by
      intro u; rw [Config.translate_add]; exact hMX _
    have hpoly := Config.TranslationBounded.poly_window_explicit (X := X.translate (combine2 (x_raw k) 0)) (N := MX) htr j
    exact_mod_cast hpoly.trans (Nat.le_ceil _)
  obtain ⟨s, X_lim, hs, hvX⟩ := vague_compact_counting hX_bd
  have hb_lim : X_lim.TranslationBounded :=
    Config.TranslationBounded.of_vague hvX (fun k u => by dsimp only [Function.comp_apply]; rw [Config.translate_add]; exact hMX _)
  have hg_lim : X_lim.UnitGap :=
    Config.UnitGap.of_vague hvX (fun k u => by dsimp only [Function.comp_apply]; rw [Config.translate_add]; exact hMX _)
      (fun k => hgX.translate _)
  obtain ⟨cb, hcb_pos, hcb⟩ := shift2_lower_bound hb
  have hproj_lim : ∀ i : X_lim.Site, ∃ n : Fin 2 → ℤ, projY (X_lim.pos i) = shift2 b n := by
    intro i; by_contra hnot; push Not at hnot
    let y : E2 := projY (X_lim.pos i)
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ n : Fin 2 → ℤ, δ ≤ dist (shift2 b n) y := by
      let K : ℕ := Nat.ceil ((‖y‖ + 1) / cb) + 1
      let F : Finset (Fin 2 → ℤ) :=
        ((Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))).image fun p => ![p.1, p.2]
      have hF_ne : F.Nonempty := ⟨0, Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩, by funext j; fin_cases j <;> rfl⟩⟩
      obtain ⟨n₀, _, hmin⟩ := F.exists_min_image (fun n => dist (shift2 b n) y) hF_ne
      refine ⟨min (1 / 2) (dist (shift2 b n₀) y), lt_min (by norm_num) (dist_pos.mpr (Ne.symm (hnot n₀))), fun n => ?_⟩
      by_cases hnF : n ∈ F
      · exact (min_le_right _ _).trans (hmin n hnF)
      · have hnorm_ge : ‖y‖ + 1 ≤ ‖shift2 b n‖ := by
          by_contra hlt; push Not at hlt
          have hbd := (hcb n).trans hlt.le
          have hsum_le : (|n 0| : ℝ) + (|n 1| : ℝ) ≤ (‖y‖ + 1) / cb := (le_div_iff₀' hcb_pos).mpr hbd
          have hK : (‖y‖ + 1) / cb < (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil ((‖y‖ + 1) / cb)]
          have hm0 : -(K : ℤ) ≤ n 0 ∧ n 0 ≤ (K : ℤ) := by
            have : (|n 0| : ℝ) < (K : ℝ) := by linarith [show (0 : ℝ) ≤ (|n 1| : ℝ) by positivity]
            have h' : |n 0| < (K : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using this : ((|n 0| : ℤ) : ℝ) < ((K : ℤ) : ℝ))
            exact abs_le.mp (by omega)
          have hm1 : -(K : ℤ) ≤ n 1 ∧ n 1 ≤ (K : ℤ) := by
            have : (|n 1| : ℝ) < (K : ℝ) := by linarith [show (0 : ℝ) ≤ (|n 0| : ℝ) by positivity]
            have h' : |n 1| < (K : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using this : ((|n 1| : ℤ) : ℝ) < ((K : ℤ) : ℝ))
            exact abs_le.mp (by omega)
          exact hnF (Finset.mem_image.mpr ⟨(n 0, n 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm0, Finset.mem_Icc.mpr hm1⟩, by funext j; fin_cases j <;> rfl⟩)
        have ht := dist_triangle (shift2 b n) y (0 : E2); simp only [dist_zero_right] at ht
        linarith [min_le_left (1 / 2) (dist (shift2 b n₀) y)]
    obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex
    let φ : E4 → ℝ := fun v => max 0 (1 - dist v (X_lim.pos i) / δ)
    have hφc : Continuous φ :=
      continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const δ))
    have hφs : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall (X_lim.pos i) δ) fun v hv => by
      rw [Metric.mem_closedBall] at hv; push Not at hv
      exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hv.le])
    have hge1 : (1 : ℝ) ≤ ∑' l : X_lim.Site, φ (X_lim.pos l) := by
      have hfin : (Function.support fun l : X_lim.Site => φ (X_lim.pos l)).Finite :=
        (X_lim.finite (‖X_lim.pos i‖ + δ + 1)).subset fun l hl => by
          change φ (X_lim.pos l) ≠ 0 at hl; change ‖X_lim.pos l‖ < ‖X_lim.pos i‖ + δ + 1
          have hlt : dist (X_lim.pos l) (X_lim.pos i) < δ := by
            by_contra hge; push Not at hge; exact hl (max_eq_left (by linarith [(one_le_div hδ_pos).mpr hge]))
          have ht := dist_triangle (X_lim.pos l) (X_lim.pos i) (0 : E4); simp only [dist_zero_right] at ht; linarith
      have hsum : Summable (fun l : X_lim.Site => φ (X_lim.pos l)) :=
        summable_of_ne_finset_zero (s := hfin.toFinset) fun l hl => by by_contra hne; exact hl (hfin.mem_toFinset.mpr hne)
      simpa [φ] using hsum.le_tsum i fun _ _ => le_max_left 0 _
    have hall0 (k : ℕ) : (∑' l : (X.translate (combine2 (x_raw (s k)) 0)).Site,
        φ ((X.translate (combine2 (x_raw (s k)) 0)).pos l)) = 0 := by
      have hfn : (fun l : (X.translate (combine2 (x_raw (s k)) 0)).Site =>
          φ ((X.translate (combine2 (x_raw (s k)) 0)).pos l)) = fun _ => 0 := by
        funext l; obtain ⟨n, hn⟩ := hproj l
        have hpy : projY (X.pos l + combine2 (x_raw (s k)) 0) = shift2 b n := by
          have : projY (X.pos l + combine2 (x_raw (s k)) 0) = projY (X.pos l) := by
            ext j; fin_cases j <;> simp [projY, combine2]
          rw [this, hn]
        have hdist_ge : δ ≤ dist (X.pos l + combine2 (x_raw (s k)) 0) (X_lim.pos i) := by
          have hproj_le : dist (projY (X.pos l + combine2 (x_raw (s k)) 0)) (projY (X_lim.pos i)) ≤
              dist (X.pos l + combine2 (x_raw (s k)) 0) (X_lim.pos i) := by
            rw [dist_eq_norm, dist_eq_norm]
            have hsq : ‖projY (X.pos l + combine2 (x_raw (s k)) 0) - projY (X_lim.pos i)‖ ^ 2 ≤
                ‖(X.pos l + combine2 (x_raw (s k)) 0) - X_lim.pos i‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              simp only [Fin.sum_univ_two, Fin.sum_univ_four, projY, PiLp.sub_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
              nlinarith [sq_nonneg ((X.pos l + combine2 (x_raw (s k)) 0) 0 - X_lim.pos i 0),
                sq_nonneg ((X.pos l + combine2 (x_raw (s k)) 0) 1 - X_lim.pos i 1)]
            nlinarith [norm_nonneg (projY (X.pos l + combine2 (x_raw (s k)) 0) - projY (X_lim.pos i)),
              norm_nonneg ((X.pos l + combine2 (x_raw (s k)) 0) - X_lim.pos i)]
          rw [hpy] at hproj_le; exact (hδ n).trans hproj_le
        change max 0 (1 - dist (X.pos l + combine2 (x_raw (s k)) 0) (X_lim.pos i) / δ) = 0
        exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hdist_ge])
      rw [hfn, tsum_zero]
    have ht0 := hvX φ hφc hφs
    have hconst0 : Tendsto (fun k : ℕ =>
        ∑' l : (X.translate (combine2 (x_raw (s k)) 0)).Site,
          φ ((X.translate (combine2 (x_raw (s k)) 0)).pos l)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k => (hall0 k).symm
    have h0 := tendsto_nhds_unique ht0 hconst0
    linarith
  have hfib_lim_gap := fiber_gap_of_covering hb_lim hg_lim hb hproj_lim hd0 hd1 hcov
  have hfib_tri (n : Fin 2 → ℤ) :
      ∃ (Hn : Fin 2 → E2) (tn : E2),
        IsTriangularLattice2 Hn ((2 / Real.sqrt 3) / r) ∧
        ∃ e : (horizFiber X_lim b n).Site ≃ (Fin 2 → ℤ),
          ∀ i, (horizFiber X_lim b n).pos i = tn + shift2 Hn (e i) := by
    let Qn : PlanarWeighted := PlanarWeighted.ofConfig2 (scaleConfig2' hr_pos (horizFiber X_lim b n))
    have hQn_tb : Qn.N.TranslationBounded := scaleConfig2'_translationBounded hr_pos (hfib_lim_gap n).1
    have hQn_mb : Qn.MassBounded := by
      obtain ⟨M, hM⟩ := hQn_tb
      exact ⟨(M : ℝ), Nat.cast_nonneg M, fun u => by
        simpa [Qn, PlanarWeighted.ofConfig2] using (by exact_mod_cast hM u : (((Qn.N.translate u).window 1).card : ℝ) ≤ (M : ℝ))⟩
    have hQn_gap : Qn.UnitGap alpha := by
      rw [← hρ_eq]; exact scaleConfig2'_unitGap hr_pos (hfib_lim_gap n).2
    have hv_n : PlanarWeighted.Vague (fun k => (Pn n).translate (-t_seq (s k))) Qn := by
      have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ m : Fin 2 → ℤ, m ≠ n → δ ≤ dist (shift2 b m) (shift2 b n) := by
        refine ⟨cb, hcb_pos, fun m hm => ?_⟩
        rw [dist_eq_norm]
        have hdiff : shift2 b m - shift2 b n = shift2 b (m - n) := by simp [shift2]; module
        rw [hdiff]
        have h1 : (1 : ℝ) ≤ (|(m - n) 0| : ℝ) + (|(m - n) 1| : ℝ) := by
          have hor : m 0 ≠ n 0 ∨ m 1 ≠ n 1 := by
            by_contra hall; push Not at hall; apply hm; funext j; fin_cases j <;> [exact hall.1; exact hall.2]
          rcases hor with h | h
          · have : (1 : ℤ) ≤ |m 0 - n 0| := Int.one_le_abs (sub_ne_zero.mpr h)
            have : (1 : ℝ) ≤ (|(m - n) 0| : ℝ) := by exact_mod_cast this
            linarith [show (0 : ℝ) ≤ (|(m - n) 1| : ℝ) by positivity]
          · have : (1 : ℤ) ≤ |m 1 - n 1| := Int.one_le_abs (sub_ne_zero.mpr h)
            have : (1 : ℝ) ≤ (|(m - n) 1| : ℝ) := by exact_mod_cast this
            linarith [show (0 : ℝ) ≤ (|(m - n) 0| : ℝ) by positivity]
        calc cb = cb * 1 := (mul_one cb).symm
          _ ≤ cb * ((|(m - n) 0| : ℝ) + (|(m - n) 1| : ℝ)) := mul_le_mul_of_nonneg_left h1 hcb_pos.le
          _ ≤ ‖shift2 b (m - n)‖ := hcb (m - n)
      obtain ⟨δ, hδ_pos, hδ⟩ := hsep
      have hv1 : Config2.Vague (fun k => ((Pn n).translate (-t_seq (s k))).N) Qn.N := by
        intro ψ hψc hψs
        let Φ : E4 → ℝ := fun v => ψ (r • projX v) * max 0 (1 - dist (projY v) (shift2 b n) / δ)
        have hcX : Continuous projX :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
        have hcY : Continuous projY :=
          (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
        have hΦc : Continuous Φ :=
          (hψc.comp (continuous_const_smul r |>.comp hcX)).mul
            (continuous_const.max (continuous_const.sub ((hcY.dist continuous_const).div_const δ)))
        have hΦs : HasCompactSupport Φ := by
          obtain ⟨R1, hR1⟩ := hψs.isCompact.isBounded.subset_closedBall (0 : E2)
          refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (max R1 0 / r + ‖shift2 b n‖ + δ + 1)) fun v hv => ?_
          rw [Metric.mem_closedBall, dist_zero_right] at hv; push Not at hv
          have hsq : ‖v‖ ^ 2 = ‖projX v‖ ^ 2 + ‖projY v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_four, Fin.sum_univ_two, projX, projY, Matrix.cons_val_zero,
              Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
          have htri : ‖v‖ ≤ ‖projX v‖ + ‖projY v‖ := by nlinarith [norm_nonneg v, norm_nonneg (projX v), norm_nonneg (projY v)]
          by_cases hy : δ ≤ dist (projY v) (shift2 b n)
          · simp [Φ, max_eq_left (by linarith [(one_le_div hδ_pos).mpr hy] : 1 - dist (projY v) (shift2 b n) / δ ≤ 0)]
          · push Not at hy
            have hy_bd : ‖projY v‖ < ‖shift2 b n‖ + δ := by
              have ht := dist_triangle (projY v) (shift2 b n) (0 : E2); simp only [dist_zero_right] at ht; linarith
            have hx_gt : max R1 0 / r < ‖projX v‖ := by linarith
            have hrx_gt : R1 < ‖r • projX v‖ := by
              rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
              have h1 := (div_lt_iff₀ hr_pos).mp hx_gt; linarith [le_max_left R1 0]
            have hψ0 : ψ (r • projX v) = 0 := by
              by_contra hne; have hm := hR1 (subset_tsupport _ hne)
              rw [Metric.mem_closedBall, dist_zero_right] at hm; linarith
            simp [Φ, hψ0]
        have hlim := hvX Φ hΦc hΦs
        have hlim_eq : (∑' i : X_lim.Site, Φ (X_lim.pos i)) = ∑' i : Qn.N.Site, ψ (Qn.N.pos i) := by
          have hsub_supp : Function.support (fun i : X_lim.Site => Φ (X_lim.pos i)) ⊆
              {i : X_lim.Site | projY (X_lim.pos i) = shift2 b n} := by
            intro i hi; by_contra hne; apply hi
            obtain ⟨m, hm⟩ := hproj_lim i
            have hmn : m ≠ n := fun h => hne (show projY (X_lim.pos i) = shift2 b n by rw [hm, h])
            have hd := hδ m hmn
            simp [Φ, hm, max_eq_left (by linarith [(one_le_div hδ_pos).mpr hd] : 1 - dist (shift2 b m) (shift2 b n) / δ ≤ 0)]
          rw [← tsum_subtype_eq_of_support_subset hsub_supp]
          refine tsum_congr fun i => ?_
          change ψ (r • projX (X_lim.pos i.val)) * max 0 (1 - dist (projY (X_lim.pos i.val)) (shift2 b n) / δ) =
            ψ (r • projX (X_lim.pos i.val))
          rw [i.property, dist_self, zero_div, sub_zero, max_eq_right zero_le_one, mul_one]
        have hk_eq (k : ℕ) : (∑' i : (X.translate (combine2 (x_raw (s k)) 0)).Site,
            Φ ((X.translate (combine2 (x_raw (s k)) 0)).pos i)) =
            ∑' i : ((Pn n).translate (-t_seq (s k))).N.Site, ψ (((Pn n).translate (-t_seq (s k))).N.pos i) := by
          have hsub_supp : Function.support (fun i : X.Site => Φ (X.pos i + combine2 (x_raw (s k)) 0)) ⊆
              {i : X.Site | projY (X.pos i) = shift2 b n} := by
            intro i hi; by_contra hne; apply hi
            obtain ⟨m, hm⟩ := hproj i
            have hmn : m ≠ n := fun h => hne (show projY (X.pos i) = shift2 b n by rw [hm, h])
            have hpy : projY (X.pos i + combine2 (x_raw (s k)) 0) = shift2 b m := by
              have : projY (X.pos i + combine2 (x_raw (s k)) 0) = projY (X.pos i) := by
                ext j; fin_cases j <;> simp [projY, combine2]
              rw [this, hm]
            have hd := hδ m hmn
            simp [Φ, hpy, max_eq_left (by linarith [(one_le_div hδ_pos).mpr hd] : 1 - dist (shift2 b m) (shift2 b n) / δ ≤ 0)]
          change (∑' i : X.Site, Φ (X.pos i + combine2 (x_raw (s k)) 0)) = _
          rw [← tsum_subtype_eq_of_support_subset hsub_supp]
          refine tsum_congr fun i => ?_
          have hpx : projX (X.pos i.val + combine2 (x_raw (s k)) 0) = projX (X.pos i.val) + x_raw (s k) := by
            ext j; fin_cases j <;> simp [projX, combine2]
          have hpy : projY (X.pos i.val + combine2 (x_raw (s k)) 0) = shift2 b n := by
            have : projY (X.pos i.val + combine2 (x_raw (s k)) 0) = projY (X.pos i.val) := by
              ext j; fin_cases j <;> simp [projY, combine2]
            rw [this, i.property]
          have hscale : r • (projX (X.pos i.val) + x_raw (s k)) = r • projX (X.pos i.val) + -t_seq (s k) := by
            dsimp only [x_raw]; rw [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          change ψ (r • projX (X.pos i.val + combine2 (x_raw (s k)) 0)) *
            max 0 (1 - dist (projY (X.pos i.val + combine2 (x_raw (s k)) 0)) (shift2 b n) / δ) =
            ψ (r • projX (X.pos i.val) + -t_seq (s k))
          rw [hpx, hpy, hscale, dist_self, zero_div, sub_zero, max_eq_right zero_le_one, mul_one]
        rw [hlim_eq] at hlim
        exact hlim.congr hk_eq
      exact ⟨hv1, fun ψ hψc hψs => by simpa [Pn, Qn, PlanarWeighted.translate, PlanarWeighted.ofConfig2] using hv1 ψ hψc hψs⟩
    have hQn_van (R : ℝ) (hR : 0 < R) :
        Tendsto (fun k => planarWindowError f alpha ((Pn n).translate (-t_seq (s k))) R 0) atTop (𝓝 0) := by
      have hnn (k : ℕ) : 0 ≤ planarWindowError f alpha ((Pn n).translate (-t_seq (s k))) R 0 := by
        unfold planarWindowError
        exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF_nn _).2)
      have hupper : ∀ᶠ k in atTop,
          planarWindowError f alpha ((Pn n).translate (-t_seq (s k))) R 0 ≤ 1 / ((s k : ℝ) + 1) := by
        let K0 : ℕ := max (Nat.ceil R + 1) (max (Int.natAbs (n 0)) (Int.natAbs (n 1)))
        refine Filter.eventually_atTop.mpr ⟨K0, fun k hk => ?_⟩
        have hsk_ge : K0 ≤ s k := hk.trans (hs.id_le k)
        have hn_box : n ∈ box (s k) := by
          refine Finset.mem_image.mpr ⟨(n 0, n 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩,
            by funext j; fin_cases j <;> rfl⟩
          · have : Int.natAbs (n 0) ≤ s k := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsk_ge; omega
          · have : Int.natAbs (n 1) ≤ s k := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hsk_ge; omega
        have hR_le : R ≤ ((s k + 1 : ℕ) : ℝ) := by
          have h1 : Nat.ceil R + 1 ≤ s k := (le_max_left _ _).trans hsk_ge
          have h2 : (Nat.ceil R : ℝ) + 1 ≤ (s k : ℝ) := by exact_mod_cast h1
          push_cast; linarith [Nat.le_ceil R]
        have hsub_w : (((Pn n).translate (-t_seq (s k))).translate (-0)).N.window R ⊆
            ((Pn n).translate (-t_seq (s k))).N.window ((s k + 1 : ℕ) : ℝ) := by
          intro i hi; refine Config2.mem_window.mpr ?_
          have h1 := Config2.mem_window.mp hi
          change ‖(Pn n).N.pos i + -t_seq (s k) + -0‖ < R at h1
          change ‖(Pn n).N.pos i + -t_seq (s k)‖ < ((s k + 1 : ℕ) : ℝ)
          simpa using h1.trans_le hR_le
        have hmono : planarWindowError f alpha ((Pn n).translate (-t_seq (s k))) R 0 ≤
            planarWindowError f alpha (Pn n) ((s k + 1 : ℕ) : ℝ) (t_seq (s k)) := by
          unfold planarWindowError
          refine add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_w fun _ _ _ => abs_nonneg _)
            ((Finset.sum_le_sum_of_subset_of_nonneg hsub_w fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => (hF_nn _).2).trans' ?_)
          refine Finset.sum_le_sum fun i hi => ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hsub_w)
            fun _ _ _ => (hF_nn _).2).trans_eq' ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          have : ((Pn n).N.pos i + -t_seq (s k)) - ((Pn n).N.pos j + -t_seq (s k)) = (Pn n).N.pos i - (Pn n).N.pos j := by abel
          simp [PlanarWeighted.translate, Config2.translate, this]
        have hsingle : planarWindowError f alpha (Pn n) ((s k + 1 : ℕ) : ℝ) (t_seq (s k)) ≤
            ∑ m ∈ box (s k), planarWindowError f alpha (Pn m) ((s k + 1 : ℕ) : ℝ) (t_seq (s k)) :=
          Finset.single_le_sum (f := fun m => planarWindowError f alpha (Pn m) ((s k + 1 : ℕ) : ℝ) (t_seq (s k)))
            (fun m _ => by
              unfold planarWindowError
              exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF_nn _).2)) hn_box
        exact (hmono.trans hsingle).trans (ht_seq (s k)).le
      have hinv0 : Tendsto (fun k => (1 : ℝ) / ((s k : ℝ) + 1)) atTop (𝓝 0) := by
        have hnat : Tendsto (fun k => ((s k : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop).atTop_add tendsto_const_nhds
        have hcomp : Tendsto (fun k => ((s k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hnat
        simpa only [one_div] using hcomp
      exact squeeze_zero' (Eventually.of_forall hnn) hupper hinv0
    have hQn_zero := zero_window_error_of_vague_tendsto hv_n f (by linarith) hF_nn hQn_van
    obtain ⟨y₀, b_r, e, htri_r, hpos_r, _⟩ :=
      triangular_of_zero_window_error hα_pos hQn_tb hQn_mb hQn_gap f hF0 hF_nn hF_zeros hQn_zero
    let Hn : Fin 2 → E2 := fun j => r⁻¹ • b_r j
    let tn : E2 := r⁻¹ • y₀
    refine ⟨Hn, tn, ?_, e, fun i => ?_⟩
    · refine ⟨by positivity, ?_, ?_, ?_⟩
      · dsimp only [Hn]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), htri_r.2.1]; ring
      · dsimp only [Hn]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), htri_r.2.2.1]; ring
      · dsimp only [Hn]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, htri_r.2.2.2]; ring
    · have h1 := hpos_r i
      change r • (horizFiber X_lim b n).pos i = y₀ + shift2 b_r (e i) at h1
      have h2 := congrArg (fun v : E2 => r⁻¹ • v) h1
      rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, smul_add] at h2
      rw [h2]; dsimp only [tn, Hn]; congr 1
      simp only [shift2, smul_add, smul_smul, mul_comm (r⁻¹)]; rfl
  choose H t hHt using hfib_tri
  exact ⟨fun k => x_raw (s k), X_lim, H, t, hvX, hb_lim, hg_lim, hproj_lim, hHt⟩

/-! ### 5. Modulated Spectrum Exclusion & Two-Point Characterization -/

/-- Smooth partition of unity peeling lemma: if `tsupport φ ⊆ ⋃ m ∈ F, Metric.ball (c m) (rad m)` with
`rad m > 0`, then `φ` decomposes as a finite sum `∑ m ∈ F, ψ m` of compactly supported Schwartz
functions with `tsupport (ψ m) ⊆ Metric.ball (c m) (rad m)`! -/
private theorem schwartz_partition_of_unity {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (c : ι → E2) (rad : ι → ℝ) (hrad : ∀ m ∈ F, 0 < rad m) :
    ∀ φ : 𝓢(E2, ℂ), HasCompactSupport φ →
      tsupport φ ⊆ ⋃ m ∈ F, Metric.ball (c m) (rad m) →
      ∃ ψ : ι → 𝓢(E2, ℂ),
        (∀ m ∈ F, HasCompactSupport (ψ m) ∧ tsupport (ψ m) ⊆ Metric.ball (c m) (rad m)) ∧
        (∀ x : E2, φ x = ∑ m ∈ F, ψ m x) ∧
        (∀ ξ : E2, (𝓕 φ) ξ = ∑ m ∈ F, (𝓕 (ψ m)) ξ) := by
  induction F using Finset.induction_on with
  | empty =>
    intro φ _ hsub
    refine ⟨fun _ => 0, fun _ h => by simp at h, fun x => ?_, fun ξ => ?_⟩
    · simp only [Finset.sum_empty]
      by_contra hne; have := hsub (subset_tsupport _ hne); simp at this
    · have hφ0 : φ = 0 := by ext x; by_contra hne; have := hsub (subset_tsupport _ hne); simp at this
      have hF0 : 𝓕 (0 : 𝓢(E2, ℂ)) = 0 := (SchwartzMap.fourierTransformCLM ℂ).map_zero
      rw [hφ0, hF0]; simp
  | @insert m₀ F' hm₀ ih =>
    intro φ hφc hsub
    let V : Set E2 := ⋃ m ∈ F', Metric.ball (c m) (rad m)
    have hV_open : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    let K : Set E2 := tsupport φ \ V
    have hK_comp : IsCompact K := hφc.isCompact.diff hV_open
    have hK_sub : K ⊆ Metric.ball (c m₀) (rad m₀) := by
      rintro x ⟨hx, hnotV⟩
      have hu := hsub hx
      simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop] at hu
      rcases hu with ⟨m, rfl | hmF', hball⟩
      · exact hball
      · exfalso; exact hnotV (Set.mem_iUnion₂.mpr ⟨m, hmF', hball⟩)
    have hr0 : 0 < rad m₀ := hrad m₀ (Finset.mem_insert_self m₀ F')
    have hr1_ex : ∃ r1 : ℝ, 0 < r1 ∧ r1 < rad m₀ ∧ K ⊆ Metric.ball (c m₀) r1 := by
      by_cases hne : K.Nonempty
      · obtain ⟨x₀, hx₀, hmax⟩ := hK_comp.exists_isMaxOn hne (continuous_id.dist (continuous_const (y := c m₀))).continuousOn
        have hlt : dist x₀ (c m₀) < rad m₀ := Metric.mem_ball.mp (hK_sub hx₀)
        refine ⟨(dist x₀ (c m₀) + rad m₀) / 2, by linarith [dist_nonneg (x := x₀) (y := c m₀)], by linarith, fun x hx => ?_⟩
        rw [Metric.mem_ball]
        have hle : dist x (c m₀) ≤ dist x₀ (c m₀) := hmax hx
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨rad m₀ / 2, by positivity, by linarith, by rw [hne]; exact Set.empty_subset _⟩
    obtain ⟨r1, hr1_pos, hr1_lt, hK_r1⟩ := hr1_ex
    let r2 : ℝ := (r1 + rad m₀) / 2
    let cut : ContDiffBump (0 : ℝ) :=
      { rIn := r1 ^ 2
        rOut := r2 ^ 2
        rIn_pos := sq_pos_of_pos hr1_pos
        rIn_lt_rOut := by dsimp only [r2]; nlinarith }
    let χ : E2 → ℂ := fun x => ((cut (‖x - c m₀‖ ^ 2) : ℝ) : ℂ)
    have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ :=
      Complex.ofRealCLM.contDiff.comp ((cut.contDiff (n := ⊤)).comp ((contDiff_id.sub contDiff_const).norm_sq ℝ))
    let f1 : E2 → ℂ := fun x => χ x * φ x
    let f2 : E2 → ℂ := fun x => (1 - χ x) * φ x
    have hf1_supp : HasCompactSupport f1 := hφc.mul_left
    have hf2_supp : HasCompactSupport f2 := hφc.mul_left
    let ψ₀ : 𝓢(E2, ℂ) := hf1_supp.toSchwartzMap (hχ_smooth.mul (φ.smooth ⊤))
    let φ' : 𝓢(E2, ℂ) := hf2_supp.toSchwartzMap ((contDiff_const.sub hχ_smooth).mul (φ.smooth ⊤))
    have hψ₀_tsupp : tsupport ψ₀ ⊆ Metric.ball (c m₀) (rad m₀) := by
      refine (closure_minimal (t := Metric.closedBall (c m₀) r2) (fun x hx => ?_) Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by dsimp only [r2]; linarith))
      by_contra hnot; rw [Metric.mem_closedBall, dist_eq_norm] at hnot; push Not at hnot
      apply hx; change χ x * φ x = 0
      have h0 : cut (‖x - c m₀‖ ^ 2) = 0 := cut.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (by dsimp only [r2]; linarith) hnot.le 2)
      simp [χ, h0]
    have hφ'_tsupp : tsupport φ' ⊆ V := by
      intro x hx; by_contra hnotV
      by_cases hxφ : x ∈ tsupport φ
      · have hxball : x ∈ Metric.ball (c m₀) r1 := hK_r1 ⟨hxφ, hnotV⟩
        have hzero_nbhd : ∀ y ∈ Metric.ball (c m₀) r1, φ' y = 0 := by
          intro y hy; rw [Metric.mem_ball, dist_eq_norm] at hy
          have hc1 : cut (‖y - c m₀‖ ^ 2) = 1 := cut.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) hy.le 2)
          change (1 - ((cut (‖y - c m₀‖ ^ 2) : ℝ) : ℂ)) * φ y = 0
          rw [hc1, Complex.ofReal_one, sub_self, zero_mul]
        have : x ∉ tsupport φ' := fun hx' => by
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.mp hx' (Metric.ball (c m₀) r1) (Metric.isOpen_ball.mem_nhds hxball)
          exact hy2 (hzero_nbhd y hy1)
        exact this hx
      · exact hxφ (closure_mono (fun y hy => by
          change (1 - χ y) * φ y ≠ 0 at hy; exact right_ne_zero_of_mul hy) hx)
    obtain ⟨ψ', hψ'_supp, hψ'_sum, hψ'_F⟩ := ih (fun m hm => hrad m (Finset.mem_insert_of_mem hm)) φ' hf2_supp hφ'_tsupp
    refine ⟨fun m => if m = m₀ then ψ₀ else ψ' m, fun m hm => ?_, fun x => ?_, fun ξ => ?_⟩
    · rcases Finset.mem_insert.mp hm with rfl | hm'
      · simp only [ite_true]; exact ⟨hf1_supp, hψ₀_tsupp⟩
      · have hne : m ≠ m₀ := fun h => hm₀ (h ▸ hm')
        simpa [hne] using hψ'_supp m hm'
    · rw [Finset.sum_insert hm₀]; simp only [ite_true]
      have hsum' : (∑ m ∈ F', (if m = m₀ then ψ₀ else ψ' m) x) = ∑ m ∈ F', ψ' m x :=
        Finset.sum_congr rfl fun m hm => by
          have hne : m ≠ m₀ := fun h => hm₀ (h ▸ hm); simp [hne]
      rw [hsum', ← hψ'_sum x]
      change φ x = χ x * φ x + (1 - χ x) * φ x; ring
    · have hsum_s : φ = ψ₀ + φ' := by
        ext x; change φ x = χ x * φ x + (1 - χ x) * φ x; ring
      rw [hsum_s, FourierTransform.fourier_add, add_apply, hψ'_F ξ, Finset.sum_insert hm₀]
      simp only [ite_true]
      congr 1; refine Finset.sum_congr rfl fun m hm => by
        have hne : m ≠ m₀ := fun h => hm₀ (h ▸ hm); simp [hne]

/-- Fixed-`δ` Poisson-sum annihilation step for `modulated_exclusion_single_ball`. -/
private theorem modulated_exclusion_delta_sum
    {X : Config} {b : Fin 2 → E2} {d : ℝ}
    (hgX : X.UnitGap) (hb : LinearIndependent ℝ b)
    (hd0 : 0 < d) (hd1 : d < 1)
    (H : (Fin 2 → ℤ) → Fin 2 → E2) (t : (Fin 2 → ℤ) → E2)
    (hproj : ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (X.pos i) = shift2 b n)
    (hfib : ∀ n : Fin 2 → ℤ,
      IsTriangularLattice2 (H n) ((2 / Real.sqrt 3) / Real.sqrt (1 - d ^ 2)) ∧
      ∃ e : (horizFiber X b n).Site ≃ (Fin 2 → ℤ),
        ∀ i, (horizFiber X b n).pos i = t n + shift2 (H n) (e i))
    (ξ : E2) (hξ : ‖ξ‖ = Real.sqrt (1 - d ^ 2))
    (d' : ℝ) (hd'0 : 0 < d') (hd' : d' < d)
    (φ₀ φ₁ : 𝓢(E2, ℂ)) (hφ₁_supp : HasCompactSupport φ₁)
    (hφ₁_tsupp : tsupport φ₁ ⊆ Metric.ball (0 : E2) d')
    (hFφ₁_eq : ∀ n : Fin 2 → ℤ, (𝓕 φ₁) (shift2 b n) = (𝓕 φ₀) (shift2 b n))
    (ψ : 𝓢(E2, ℂ)) (hψs : tsupport ψ ⊆ Metric.ball (0 : E2) 1)
    {Mψ : ℝ} (hMψ : 0 ≤ Mψ ∧ ∀ u : E2, ‖ψ u‖ ≤ Mψ)
    (δ : ℝ) (hδ0 : 0 < δ)
    (hδ_lt : δ < min (Real.sqrt (1 - d' ^ 2) - Real.sqrt (1 - d ^ 2)) (Real.sqrt (1 - d ^ 2) / 2)) :
    let cδ (n : Fin 2 → ℤ) : ℂ :=
      ∑' m : Fin 2 → ℤ,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪t n, shift2 (dualBasis2 (H n)) m⟫_ℝ : ℂ)) *
          ψ (δ⁻¹ • (shift2 (dualBasis2 (H n)) m - ξ))
    (∀ n : Fin 2 → ℤ, ‖cδ n‖ ≤ Mψ) ∧
    HasSum (fun n : Fin 2 → ℤ => cδ n * (𝓕 φ₀) (shift2 b n)) 0 := by
  intro cδ
  let r : ℝ := Real.sqrt (1 - d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  let ε₀ : ℝ := min (Real.sqrt (1 - d' ^ 2) - r) (r / 2)
  let cH : ℝ := (Real.sqrt 3 / 2) * ((2 / Real.sqrt 3) / r) ^ 2
  have hcH_pos : 0 < cH := by dsimp only [cH]; positivity
  have hcov_H (n : Fin 2 → ℤ) : covol2 (H n) = cH := (hfib n).1.covol
  have hψδ_supp : HasCompactSupport (fun u : E2 => ψ (δ⁻¹ • (u - ξ))) := by
    refine HasCompactSupport.intro (isCompact_closedBall ξ δ) fun u hu => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hu; push Not at hu
    by_contra hne; have hm := hψs (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le)] at hm
    have : ‖u - ξ‖ < δ := by rwa [inv_mul_lt_iff₀ hδ0, mul_one] at hm
    linarith
  obtain ⟨ψδ, hψδ_supp', hψδ_eq⟩ :
      ∃ ψδ : 𝓢(E2, ℂ), HasCompactSupport ψδ ∧ ∀ u, ψδ u = ψ (δ⁻¹ • (u - ξ)) :=
    ⟨hψδ_supp.toSchwartzMap ((ψ.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul δ⁻¹)),
      hψδ_supp, fun _ => rfl⟩
  have hψδ_tsupp : tsupport ψδ ⊆ Metric.ball (0 : E2) (Real.sqrt (1 - d' ^ 2)) := by
    refine (closure_minimal (t := Metric.closedBall ξ δ) (fun u hu => ?_) Metric.isClosed_closedBall).trans fun u hu => ?_
    · by_contra hnot; rw [Metric.mem_closedBall, dist_eq_norm] at hnot; push Not at hnot
      apply hu; rw [hψδ_eq u]
      by_contra hne; have hm := hψs (subset_tsupport _ hne)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le)] at hm
      have : ‖u - ξ‖ < δ := by rwa [inv_mul_lt_iff₀ hδ0, mul_one] at hm
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm] at hu; rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖u‖ ≤ ‖u - ξ‖ + ‖ξ‖ :=
        calc ‖u‖ = ‖(u - ξ) + ξ‖ := by rw [sub_add_cancel]
          _ ≤ ‖u - ξ‖ + ‖ξ‖ := norm_add_le _ _
      have hε1 : ε₀ ≤ Real.sqrt (1 - d' ^ 2) - r := min_le_left _ _
      linarith
  have hψδ0 : ψδ 0 = 0 := by
    rw [hψδ_eq 0]
    by_contra hne; have hm := hψs (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le),
      zero_sub, norm_neg, hξ] at hm
    have : r < δ := by rwa [inv_mul_lt_iff₀ hδ0, mul_one] at hm
    have hε2 : ε₀ ≤ r / 2 := min_le_right _ _
    linarith
  have huniq_dual (n : Fin 2 → ℤ) (m₁ m₂ : Fin 2 → ℤ)
      (h1 : ψ (δ⁻¹ • (shift2 (dualBasis2 (H n)) m₁ - ξ)) ≠ 0)
      (h2 : ψ (δ⁻¹ • (shift2 (dualBasis2 (H n)) m₂ - ξ)) ≠ 0) : m₁ = m₂ := by
    by_contra hne
    have hm1 : ‖shift2 (dualBasis2 (H n)) m₁ - ξ‖ < δ := by
      have hm := hψs (subset_tsupport _ h1)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le)] at hm
      rwa [inv_mul_lt_iff₀ hδ0, mul_one] at hm
    have hm2 : ‖shift2 (dualBasis2 (H n)) m₂ - ξ‖ < δ := by
      have hm := hψs (subset_tsupport _ h2)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ0.le)] at hm
      rwa [inv_mul_lt_iff₀ hδ0, mul_one] at hm
    have hdiff_lt : ‖shift2 (dualBasis2 (H n)) (m₁ - m₂)‖ < r := by
      have heq : shift2 (dualBasis2 (H n)) (m₁ - m₂) =
          (shift2 (dualBasis2 (H n)) m₁ - ξ) - (shift2 (dualBasis2 (H n)) m₂ - ξ) := by
        simp [shift2]; module
      rw [heq]
      have hε2 : ε₀ ≤ r / 2 := min_le_right _ _
      calc ‖(shift2 (dualBasis2 (H n)) m₁ - ξ) - (shift2 (dualBasis2 (H n)) m₂ - ξ)‖
          ≤ ‖shift2 (dualBasis2 (H n)) m₁ - ξ‖ + ‖shift2 (dualBasis2 (H n)) m₂ - ξ‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add hm1 hm2
        _ < r := by linarith
    obtain ⟨Hnd, hHnd_tri, hHnd_range⟩ := (hfib n).1.dual
    have hr_eq' : 2 / (Real.sqrt 3 * (2 / Real.sqrt 3 / r)) = r := by
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [h3ne, hr_pos.ne']
    rw [hr_eq'] at hHnd_tri
    have hmem : shift2 (dualBasis2 (H n)) (m₁ - m₂) ∈ Set.range (shift2 Hnd) := by
      rw [hHnd_range]; exact ⟨m₁ - m₂, rfl⟩
    obtain ⟨k, hk⟩ := hmem
    have hk_ne : k ≠ 0 := by
      intro h0; rw [h0] at hk; simp [shift2] at hk
      exact hne (sub_eq_zero.mp (shift2_injective_of_linIndep (dualBasis2_linIndep (hfib n).1.linIndep) (by simpa [shift2] using hk.symm)))
    have hge := hHnd_tri.min_norm hk_ne
    rw [hk] at hge; linarith
  have hcδ_bd (n : Fin 2 → ℤ) : ‖cδ n‖ ≤ Mψ := by
    by_cases hex : ∃ m : Fin 2 → ℤ, ψ (δ⁻¹ • (shift2 (dualBasis2 (H n)) m - ξ)) ≠ 0
    · obtain ⟨m, hm⟩ := hex
      have htsum : cδ n = Complex.exp (-2 * Real.pi * Complex.I * (⟪t n, shift2 (dualBasis2 (H n)) m⟫_ℝ : ℂ)) *
          ψ (δ⁻¹ • (shift2 (dualBasis2 (H n)) m - ξ)) := by
        dsimp only [cδ]; rw [tsum_eq_single m]
        intro m' hm'; by_contra hne
        exact hm' (huniq_dual n m' m (right_ne_zero_of_mul hne) hm)
      rw [htsum, norm_mul]
      have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪t n, shift2 (dualBasis2 (H n)) m⟫_ℝ : ℂ))‖ = 1 := by
        have : (-2 * Real.pi * Complex.I * (⟪t n, shift2 (dualBasis2 (H n)) m⟫_ℝ : ℂ)) =
            ((-2 * Real.pi * ⟪t n, shift2 (dualBasis2 (H n)) m⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, one_mul]; exact hMψ.2 _
    · push Not at hex
      have h0 : cδ n = 0 := by dsimp only [cδ]; simp_rw [hex, mul_zero]; exact tsum_zero
      rw [h0, norm_zero]; exact hMψ.1
  obtain ⟨Fδ, hFδc, hFδ_eq, hFFδ_eq⟩ := prodSchwartz4' ψδ φ₁ hψδ_supp' hφ₁_supp
  have hFδs : tsupport Fδ ⊆ Metric.ball (0 : E4) 1 := by
    have hclosed : IsClosed ((projX ⁻¹' tsupport ψδ) ∩ (projY ⁻¹' tsupport φ₁)) := by
      have hcX : Continuous projX :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
      have hcY : Continuous projY :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
      exact (isClosed_tsupport ψδ |>.preimage hcX).inter (isClosed_tsupport φ₁ |>.preimage hcY)
    refine (closure_minimal (t := (projX ⁻¹' tsupport ψδ) ∩ (projY ⁻¹' tsupport φ₁)) (fun z hz => ?_) hclosed).trans ?_
    · have hne : ψδ (projX z) * φ₁ (projY z) ≠ 0 := by rwa [← hFδ_eq z]
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hne), subset_tsupport _ (right_ne_zero_of_mul hne)⟩
    · rintro z ⟨hx, hy⟩
      have h1 : ‖projX z‖ < Real.sqrt (1 - d' ^ 2) := by simpa [Metric.mem_ball, dist_zero_right] using hψδ_tsupp hx
      have h2 : ‖projY z‖ < d' := by simpa [Metric.mem_ball, dist_zero_right] using hφ₁_tsupp hy
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖z‖ ^ 2 = ‖projX z‖ ^ 2 + ‖projY z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Fin.sum_univ_two, projX, projY, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
      have hsq' : Real.sqrt (1 - d' ^ 2) ^ 2 = 1 - d' ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith [norm_nonneg z, norm_nonneg (projX z), norm_nonneg (projY z)]
  have hFδ0 : Fδ 0 = 0 := by
    have h0X : projX (0 : E4) = 0 := by ext j; fin_cases j <;> simp [projX]
    rw [hFδ_eq 0, h0X, hψδ0, zero_mul]
  have hgap := hgX Fδ hFδc hFδs
  rw [hFδ0, mul_zero] at hgap
  let e_sig : (Σ n : Fin 2 → ℤ, (horizFiber X b n).Site) ≃ X.Site :=
    { toFun := fun p => p.2.val
      invFun := fun i => ⟨(hproj i).choose, ⟨i, (hproj i).choose_spec⟩⟩
      left_inv := fun ⟨n, ⟨i, hi⟩⟩ => by
        have hn : (hproj i).choose = n := shift2_injective_of_linIndep hb ((hproj i).choose_spec.symm.trans hi)
        cases hn; rfl
      right_inv := fun _ => rfl }
  have hsig := (Equiv.hasSum_iff e_sig).mpr hgap
  have hsum_n : HasSum (fun n : Fin 2 → ℤ => ∑' l : (horizFiber X b n).Site, (𝓕 Fδ) (X.pos l.val)) 0 :=
    hsig.sigma fun n => (hgap.summable.comp_injective Subtype.val_injective).hasSum
  have hfib_eval (n : Fin 2 → ℤ) :
      (∑' l : (horizFiber X b n).Site, (𝓕 Fδ) (X.pos l.val)) =
        (((cH : ℝ) : ℂ)⁻¹ * cδ n) * (𝓕 φ₀) (shift2 b n) := by
    obtain ⟨e, he⟩ := (hfib n).2
    have hpois := poisson_summation_2d (hfib n).1.linIndep (t n) ψδ
    rw [hcov_H n] at hpois
    have hpois_e := (Equiv.hasSum_iff e).mpr hpois
    have hmul_e := hpois_e.mul_right ((𝓕 φ₀) (shift2 b n))
    have hfn : (fun l : (horizFiber X b n).Site => (𝓕 Fδ) (X.pos l.val)) =
        fun l => (𝓕 ψδ) (t n + shift2 (H n) (e l)) * (𝓕 φ₀) (shift2 b n) := by
      funext l; rw [hFFδ_eq, l.property, hFφ₁_eq n]; congr 1
      have := he l; change (𝓕 ψδ) ((horizFiber X b n).pos l) = _; rw [this]
    rw [hfn]
    have htsum_e := hmul_e.tsum_eq
    simpa only [Function.comp_apply, hψδ_eq] using htsum_e
  have hsum_scaled : HasSum (fun n : Fin 2 → ℤ => (((cH : ℝ) : ℂ)⁻¹ * cδ n) * (𝓕 φ₀) (shift2 b n)) 0 :=
    hsum_n.congr_fun fun n => (hfib_eval n).symm
  have hsum_final := hsum_scaled.mul_left (cH : ℂ)
  rw [mul_zero] at hsum_final
  refine ⟨hcδ_bd, hsum_final.congr_fun fun n => ?_⟩
  have hcH_ne : (cH : ℂ) ≠ 0 := by exact_mod_cast hcH_pos.ne'
  field_simp [hcH_ne]

/-- Tail bound for a complex `tsum` dominated by a real summable function (avoids subtype `tsum`). -/
private theorem norm_tsum_sub_finset_sum_le'' {ι : Type*} [DecidableEq ι]
    {f : ι → ℂ} {g : ι → ℝ} (hf : Summable f) (hg : Summable g)
    (hfg : ∀ i, ‖f i‖ ≤ g i) (F : Finset ι) :
    ‖(∑' i, f i) - ∑ i ∈ F, f i‖ ≤ (∑' i, g i) - ∑ i ∈ F, g i := by
  have htf : Tendsto (fun S : Finset ι => ∑ i ∈ S, f i) atTop (𝓝 (∑' i, f i)) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hf.hasSum
  have ht : Tendsto (fun S : Finset ι => ‖(∑ i ∈ S, f i) - ∑ i ∈ F, f i‖) atTop
      (𝓝 ‖(∑' i, f i) - ∑ i ∈ F, f i‖) :=
    (htf.sub tendsto_const_nhds).norm
  refine le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨F, fun S hFS => ?_⟩)
  rw [← Finset.sum_sdiff hFS, add_sub_cancel_right]
  calc ‖∑ i ∈ S \ F, f i‖
      ≤ ∑ i ∈ S \ F, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S \ F, g i := Finset.sum_le_sum fun i _ => hfg i
    _ = (∑ i ∈ S, g i) - ∑ i ∈ F, g i := by rw [← Finset.sum_sdiff hFS]; ring
    _ ≤ (∑' i, g i) - ∑ i ∈ F, g i :=
        sub_le_sub_right (hg.sum_le_tsum S fun i _ => (norm_nonneg (f i)).trans (hfg i)) _

/-- Discrete dominated convergence for `∑' i, c k i * g i` without subtype `tsum`. -/
private theorem tendsto_tsum_mul_of_dom'' {ι : Type*} [DecidableEq ι]
    {c : ℕ → ι → ℂ} {a g : ι → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : Summable (fun i => ‖g i‖))
    (hbd : ∀ k i, ‖c k i‖ ≤ M)
    (ha : ∀ i, ‖a i‖ ≤ M)
    (hpt : ∀ i, Tendsto (fun k => c k i) atTop (𝓝 (a i))) :
    Tendsto (fun k => ∑' i, c k i * g i) atTop (𝓝 (∑' i, a i * g i)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let Mtot : ℝ := 2 * M + 1
  have hMtot_pos : 0 < Mtot := by dsimp only [Mtot]; linarith
  have htg : Tendsto (fun S : Finset ι => ∑ i ∈ S, ‖g i‖) atTop (𝓝 (∑' i, ‖g i‖)) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hg.hasSum
  obtain ⟨Ffin, hFfin⟩ := Metric.tendsto_atTop.mp htg (ε / (4 * Mtot)) (by positivity)
  have htail_lt : (∑' i, ‖g i‖) - ∑ i ∈ Ffin, ‖g i‖ < ε / (4 * Mtot) := by
    have h1 := hFfin Ffin Finset.Subset.rfl; rw [Real.dist_eq, abs_lt] at h1; linarith
  let Sfin : ℝ := ∑ i ∈ Ffin, ‖g i‖
  have hSfin_nn : 0 ≤ Sfin := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let η : ℝ := ε / (4 * (Sfin + 1))
  have hη_pos : 0 < η := by positivity
  have hev_fin : ∀ᶠ k in atTop, ∀ i ∈ Ffin, ‖c k i - a i‖ < η := by
    refine (Filter.eventually_all_finset Ffin).mpr fun i _ => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt i) η hη_pos
    exact Filter.eventually_atTop.mpr ⟨N, fun k hk => by simpa [dist_eq_norm] using hN k hk⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_fin
  refine ⟨K₀, fun k hk => ?_⟩
  have hk_fin := hK₀ k hk
  have hsum_ck : Summable (fun i => c k i * g i) :=
    Summable.of_norm_bounded (g := fun i => M * ‖g i‖) (hg.mul_left M) fun i => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd k i) (norm_nonneg _)
  have hsum_a : Summable (fun i => a i * g i) :=
    Summable.of_norm_bounded (g := fun i => M * ‖g i‖) (hg.mul_left M) fun i => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  have hsum_diff : Summable (fun i => (c k i - a i) * g i) :=
    (hsum_ck.sub hsum_a).congr fun i => by ring
  rw [dist_eq_norm, ← hsum_ck.tsum_sub hsum_a]
  have hrew : (∑' i, (c k i * g i - a i * g i)) = ∑' i, (c k i - a i) * g i :=
    tsum_congr fun i => by ring
  rw [hrew]
  have hsplit : (∑' i, (c k i - a i) * g i) =
      (∑ i ∈ Ffin, (c k i - a i) * g i) + ((∑' i, (c k i - a i) * g i) - ∑ i ∈ Ffin, (c k i - a i) * g i) := by
    ring
  rw [hsplit]
  have hnorm1 : ‖∑ i ∈ Ffin, (c k i - a i) * g i‖ < ε / 2 := by
    calc ‖∑ i ∈ Ffin, (c k i - a i) * g i‖
        ≤ ∑ i ∈ Ffin, ‖(c k i - a i) * g i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Ffin, η * ‖g i‖ := Finset.sum_le_sum fun i hi => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hk_fin i hi).le (norm_nonneg _)
      _ = η * Sfin := by rw [← Finset.mul_sum]
      _ < ε / 2 := by
          have : η * (Sfin + 1) = ε / 4 := by dsimp only [η]; field_simp [(show Sfin + 1 ≠ 0 by linarith)]
          nlinarith
  have hnorm2 : ‖(∑' i, (c k i - a i) * g i) - ∑ i ∈ Ffin, (c k i - a i) * g i‖ < ε / 4 := by
    have hle := norm_tsum_sub_finset_sum_le'' hsum_diff (hg.mul_left Mtot) (fun i => by
      rw [norm_mul]
      have hd : ‖c k i - a i‖ ≤ Mtot :=
        (norm_sub_le _ _).trans (by dsimp only [Mtot]; linarith [hbd k i, ha i])
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)) Ffin
    rw [tsum_mul_left, ← Finset.mul_sum, ← mul_sub] at hle
    have hmul := mul_lt_mul_of_pos_left htail_lt hMtot_pos
    have heq : Mtot * (ε / (4 * Mtot)) = ε / 4 := by field_simp [hMtot_pos.ne']
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Single-ball helper for `modulated_spectrum_exclusion`. -/
private theorem modulated_exclusion_single_ball
    {X : Config} {b : Fin 2 → E2} {d : ℝ}
    (hgX : X.UnitGap) (hb : LinearIndependent ℝ b)
    (hd0 : 0 < d) (hd1 : d < 1)
    (H : (Fin 2 → ℤ) → Fin 2 → E2) (t : (Fin 2 → ℤ) → E2)
    (hproj : ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (X.pos i) = shift2 b n)
    (hfib : ∀ n : Fin 2 → ℤ,
      IsTriangularLattice2 (H n) ((2 / Real.sqrt 3) / Real.sqrt (1 - d ^ 2)) ∧
      ∃ e : (horizFiber X b n).Site ≃ (Fin 2 → ℤ),
        ∀ i, (horizFiber X b n).pos i = t n + shift2 (H n) (e i))
    (ξ : E2) (hξ : ‖ξ‖ = Real.sqrt (1 - d ^ 2))
    (m₀ : Fin 2 → ℤ) (d' : ℝ) (hd'0 : 0 < d') (hd' : d' < d)
    (φ₀ : 𝓢(E2, ℂ)) (hφ₀c : HasCompactSupport φ₀)
    (hφ₀s : tsupport φ₀ ⊆ Metric.ball (shift2 (dualBasis2 b) m₀) d') :
    let a : (Fin 2 → ℤ) → ℂ := fun n =>
      if ξ ∈ Set.range (shift2 (dualBasis2 (H n))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t n⟫_ℝ : ℂ))
      else 0
    HasSum (fun n : Fin 2 → ℤ => a n * (𝓕 φ₀) (shift2 b n)) 0 := by
  intro a
  let Λ := dualBasis2 b
  let r : ℝ := Real.sqrt (1 - d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  let cΛ : E2 := shift2 Λ m₀
  have hφ₁_supp : HasCompactSupport (fun η : E2 => φ₀ (η + cΛ)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) d') fun η hη => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hη; push Not at hη
    by_contra hne; have hm := hφ₀s (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right] at hm; linarith
  obtain ⟨φ₁, hφ₁_supp, hφ₁_eq⟩ :
      ∃ φ₁ : 𝓢(E2, ℂ), HasCompactSupport φ₁ ∧ ∀ η, φ₁ η = φ₀ (η + cΛ) :=
    ⟨hφ₁_supp.toSchwartzMap ((φ₀.smooth ⊤).comp (contDiff_id.add contDiff_const)), hφ₁_supp, fun _ => rfl⟩
  have hφ₁_tsupp : tsupport φ₁ ⊆ Metric.ball (0 : E2) d' := by
    have hclosed : IsClosed ((fun η : E2 => η - cΛ) '' tsupport φ₀) :=
      (hφ₀c.isCompact.image (continuous_id.sub continuous_const)).isClosed
    refine (closure_minimal (t := (fun η : E2 => η - cΛ) '' tsupport φ₀) (fun η hη => ?_) hclosed).trans ?_
    · exact ⟨η + cΛ, subset_tsupport _ (Function.mem_support.mpr (by rw [← hφ₁_eq η]; exact hη)), add_sub_cancel_right η cΛ⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hm := hφ₀s hu; simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right, cΛ] using hm
  have hFφ₁_eq (n : Fin 2 → ℤ) : (𝓕 φ₁) (shift2 b n) = (𝓕 φ₀) (shift2 b n) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hmp : MeasurePreserving (MeasurableEquiv.addRight cΛ) volume volume :=
      measurePreserving_add_right volume cΛ
    rw [← hmp.integral_comp' (g := fun u : E2 => Real.fourierChar (-⟪u, shift2 b n⟫_ℝ) • φ₀ u)]
    congr 1; funext u
    rw [hφ₁_eq u]
    change Real.fourierChar (-⟪u, shift2 b n⟫_ℝ) • φ₀ (u + cΛ) =
      Real.fourierChar (-⟪u + cΛ, shift2 b n⟫_ℝ) • φ₀ (u + cΛ)
    congr 1
    rw [inner_add_left, neg_add, AddChar.map_add_eq_mul]
    have hint_k : ⟪cΛ, shift2 b n⟫_ℝ = ((n 0 * m₀ 0 + n 1 * m₀ 1 : ℤ) : ℝ) := by
      rw [real_inner_comm]; exact shift2_inner_dual hb n m₀
    have h1 : Real.fourierChar (-⟪cΛ, shift2 b n⟫_ℝ) = 1 := by
      apply Subtype.ext; rw [Real.fourierChar_apply, Circle.coe_one, hint_k]
      have harg : ((2 * Real.pi * -((n 0 * m₀ 0 + n 1 * m₀ 1 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
          ((-(n 0 * m₀ 0 + n 1 * m₀ 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [h1, mul_one]
  obtain ⟨ψ, hψc, hψs, hψ0, _, _⟩ := positive_probe_2d (r := 1) zero_lt_one
  obtain ⟨Mψ, hMψ⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : E2, ‖ψ u‖ ≤ M := by
    obtain ⟨C0, hC0⟩ := ψ.decay' 0 0
    exact ⟨max 0 C0, le_max_left 0 _, fun u => by
      have := hC0 u; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this.trans (le_max_right 0 _)⟩
  let ε₀ : ℝ := min (Real.sqrt (1 - d' ^ 2) - r) (r / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by
    have hlt : 1 - d ^ 2 < 1 - d' ^ 2 := by nlinarith
    have h1 : r < Real.sqrt (1 - d' ^ 2) := by
      dsimp only [r]; exact Real.sqrt_lt_sqrt (by nlinarith) hlt
    linarith) (by positivity)
  have hsum_δ := modulated_exclusion_delta_sum hgX hb hd0 hd1 H t hproj hfib ξ hξ d' hd'0 hd'
    φ₀ φ₁ hφ₁_supp hφ₁_tsupp hFφ₁_eq ψ hψs hMψ
  let δk (k : ℕ) : ℝ := ε₀ / ((k : ℝ) + 2)
  have hδk_pos (k : ℕ) : 0 < δk k := by dsimp only [δk]; positivity
  have hδk_lt (k : ℕ) : δk k < ε₀ := by dsimp only [δk]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hpt_lim (n : Fin 2 → ℤ) :
      Tendsto (fun k : ℕ =>
        ∑' m : Fin 2 → ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * (⟪t n, shift2 (dualBasis2 (H n)) m⟫_ℝ : ℂ)) *
            ψ ((δk k)⁻¹ • (shift2 (dualBasis2 (H n)) m - ξ))) atTop (𝓝 (a n)) := by
    dsimp only [a]
    by_cases hmem : ξ ∈ Set.range (shift2 (dualBasis2 (H n)))
    · rw [ite_eq_left hmem]
      obtain ⟨m₀, hm₀⟩ := hmem
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [tsum_eq_single m₀]
      · rw [hm₀, sub_self, smul_zero, hψ0, mul_one, real_inner_comm]
      · intro m' hm'
        by_contra hne
        have hm1 : ‖shift2 (dualBasis2 (H n)) m' - ξ‖ < δk k := by
          have hm := hψs (subset_tsupport _ (right_ne_zero_of_mul hne))
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδk_pos k).le)] at hm
          rwa [inv_mul_lt_iff₀ (hδk_pos k), mul_one] at hm
        rw [← hm₀] at hm1
        have hdiff_lt : ‖shift2 (dualBasis2 (H n)) (m' - m₀)‖ < r := by
          have heq : shift2 (dualBasis2 (H n)) (m' - m₀) =
              shift2 (dualBasis2 (H n)) m' - shift2 (dualBasis2 (H n)) m₀ := by simp [shift2]; module
          rw [heq]; have := (hδk_lt k).trans_le (min_le_right _ _); linarith
        obtain ⟨Hnd, hHnd_tri, hHnd_range⟩ := (hfib n).1.dual
        have hr_eq' : 2 / (Real.sqrt 3 * (2 / Real.sqrt 3 / r)) = r := by
          have h3ne : Real.sqrt 3 ≠ 0 := by positivity
          field_simp [h3ne, hr_pos.ne']
        rw [hr_eq'] at hHnd_tri
        obtain ⟨q, hq⟩ : shift2 (dualBasis2 (H n)) (m' - m₀) ∈ Set.range (shift2 Hnd) := by
          rw [hHnd_range]; exact ⟨m' - m₀, rfl⟩
        have hq_ne : q ≠ 0 := by
          intro h0; rw [h0] at hq; simp [shift2] at hq
          exact hm' (sub_eq_zero.mp (shift2_injective_of_linIndep (dualBasis2_linIndep (hfib n).1.linIndep) (by simpa [shift2] using hq.symm)))
        have := hHnd_tri.min_norm hq_ne; rw [hq] at this; linarith
    · rw [ite_eq_right hmem]
      obtain ⟨cH', hcH'_pos, hcH'⟩ := shift2_lower_bound (dualBasis2_linIndep (hfib n).1.linIndep)
      have hdist_pos : ∃ δn : ℝ, 0 < δn ∧ ∀ m : Fin 2 → ℤ, δn ≤ ‖shift2 (dualBasis2 (H n)) m - ξ‖ := by
        let K : ℕ := Nat.ceil ((‖ξ‖ + 1) / cH') + 1
        let F : Finset (Fin 2 → ℤ) :=
          ((Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))).image fun p => ![p.1, p.2]
        have hF_ne : F.Nonempty := ⟨0, Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), Finset.mem_Icc.mpr (by omega)⟩, by funext j; fin_cases j <;> rfl⟩⟩
        obtain ⟨m₀, _, hmin⟩ := F.exists_min_image (fun m => ‖shift2 (dualBasis2 (H n)) m - ξ‖) hF_ne
        have hne0 : 0 < ‖shift2 (dualBasis2 (H n)) m₀ - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hmem ⟨m₀, h⟩)
        refine ⟨min (1 / 2) ‖shift2 (dualBasis2 (H n)) m₀ - ξ‖, lt_min (by norm_num) hne0, fun m => ?_⟩
        by_cases hmF : m ∈ F
        · exact (min_le_right _ _).trans (hmin m hmF)
        · have hge : ‖ξ‖ + 1 ≤ ‖shift2 (dualBasis2 (H n)) m‖ := by
            by_contra hlt; push Not at hlt
            have hbd := (hcH' m).trans hlt.le
            have hsum_le : (|m 0| : ℝ) + (|m 1| : ℝ) ≤ (‖ξ‖ + 1) / cH' := (le_div_iff₀' hcH'_pos).mpr hbd
            have hK : (‖ξ‖ + 1) / cH' < (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil ((‖ξ‖ + 1) / cH')]
            have hm0 : -(K : ℤ) ≤ m 0 ∧ m 0 ≤ (K : ℤ) := by
              have : (|m 0| : ℝ) < (K : ℝ) := by linarith [show (0 : ℝ) ≤ (|m 1| : ℝ) by positivity]
              have h' : |m 0| < (K : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using this : ((|m 0| : ℤ) : ℝ) < ((K : ℤ) : ℝ))
              exact abs_le.mp (by omega)
            have hm1 : -(K : ℤ) ≤ m 1 ∧ m 1 ≤ (K : ℤ) := by
              have : (|m 1| : ℝ) < (K : ℝ) := by linarith [show (0 : ℝ) ≤ (|m 0| : ℝ) by positivity]
              have h' : |m 1| < (K : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using this : ((|m 1| : ℤ) : ℝ) < ((K : ℤ) : ℝ))
              exact abs_le.mp (by omega)
            exact hmF (Finset.mem_image.mpr ⟨(m 0, m 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm0, Finset.mem_Icc.mpr hm1⟩, by funext j; fin_cases j <;> rfl⟩)
          have htri : ‖shift2 (dualBasis2 (H n)) m‖ ≤ ‖shift2 (dualBasis2 (H n)) m - ξ‖ + ‖ξ‖ :=
            calc ‖shift2 (dualBasis2 (H n)) m‖ = ‖(shift2 (dualBasis2 (H n)) m - ξ) + ξ‖ := by rw [sub_add_cancel]
              _ ≤ ‖shift2 (dualBasis2 (H n)) m - ξ‖ + ‖ξ‖ := norm_add_le _ _
          linarith [min_le_left (1 / 2) ‖shift2 (dualBasis2 (H n)) m₀ - ξ‖]
      obtain ⟨δn, hδn_pos, hδn⟩ := hdist_pos
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (ε₀ / δn)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K₀, fun k hk => ?_⟩)
      have hδk_le : δk k < δn := by
        dsimp only [δk]; rw [div_lt_iff₀ (by positivity)]
        have h1 : ε₀ < (K₀ : ℝ) * δn := (div_lt_iff₀ hδn_pos).mp hK₀
        have h2 : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hfn : (fun m : Fin 2 → ℤ =>
          Complex.exp (-2 * Real.pi * Complex.I * (⟪t n, shift2 (dualBasis2 (H n)) m⟫_ℝ : ℂ)) *
            ψ ((δk k)⁻¹ • (shift2 (dualBasis2 (H n)) m - ξ))) = fun _ => 0 := by
        funext m; rw [mul_eq_zero]; right
        by_contra hne; have hm := hψs (subset_tsupport _ hne)
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hδk_pos k).le)] at hm
        have : ‖shift2 (dualBasis2 (H n)) m - ξ‖ < δk k := by rwa [inv_mul_lt_iff₀ (hδk_pos k), mul_one] at hm
        linarith [hδn m]
      dsimp only
      rw [hfn, tsum_zero]
  have hsum_Fφ₀ := summable_lattice_norm_schwartz hb (𝓕 φ₀)
  have ha_bd (n : Fin 2 → ℤ) : ‖a n‖ ≤ 1 := by
    dsimp only [a]; split
    · have : (-2 * Real.pi * Complex.I * (⟪ξ, t n⟫_ℝ : ℂ)) =
          ((-2 * Real.pi * ⟪ξ, t n⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · simp
  have hsum_a : Summable (fun n : Fin 2 → ℤ => a n * (𝓕 φ₀) (shift2 b n)) :=
    Summable.of_norm_bounded (g := fun n => ‖(𝓕 φ₀) (shift2 b n)‖) hsum_Fφ₀ fun n => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ha_bd n)
  have htsum0 : (∑' n : Fin 2 → ℤ, a n * (𝓕 φ₀) (shift2 b n)) = 0 := by
    let ck (k : ℕ) (n : Fin 2 → ℤ) : ℂ := ∑' m : Fin 2 → ℤ,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪t n, shift2 (dualBasis2 (H n)) m⟫_ℝ : ℂ)) *
        ψ ((δk k)⁻¹ • (shift2 (dualBasis2 (H n)) m - ξ))
    have htend : Tendsto (fun k : ℕ => ∑' n : Fin 2 → ℤ, ck k n * (𝓕 φ₀) (shift2 b n))
        atTop (𝓝 (∑' n : Fin 2 → ℤ, a n * (𝓕 φ₀) (shift2 b n))) :=
      tendsto_tsum_mul_of_dom'' (M := max Mψ 1) (le_trans zero_le_one (le_max_right _ _))
        hsum_Fφ₀ (fun k n => ((hsum_δ (δk k) (hδk_pos k) (hδk_lt k)).1 n).trans (le_max_left _ _))
        (fun n => (ha_bd n).trans (le_max_right _ _)) hpt_lim
    have htend0 : Tendsto (fun k : ℕ => ∑' n : Fin 2 → ℤ, ck k n * (𝓕 φ₀) (shift2 b n)) atTop (𝓝 0) := by
      have hzero (k : ℕ) : (∑' n : Fin 2 → ℤ, ck k n * (𝓕 φ₀) (shift2 b n)) = 0 :=
        (hsum_δ (δk k) (hδk_pos k) (hδk_lt k)).2.tsum_eq
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend htend0
  rw [← htsum0]; exact hsum_a.hasSum

/-- **Section 5 & 7.2 modulated spectral exclusion:**
for `X` with triangular fibers `H n + t n` of minimum `(2 / √3) / r` (`r = √(1 - d²)`) and any
dual vector `ξ` of norm `r`, the phase sequence `a n = 1_{ξ ∈ (H n)^*} e^{-2πi ⟨ξ, t n⟩}`
annihilates `𝓕 φ` on `P` whenever `tsupport φ` stays strictly inside `B_d(0) + Λ`. -/
theorem modulated_spectrum_exclusion
    {X : Config} {b : Fin 2 → E2} {d : ℝ}
    (_hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hb : LinearIndependent ℝ b)
    (hd0 : 0 < d) (hd1 : d < 1)
    (H : (Fin 2 → ℤ) → Fin 2 → E2) (t : (Fin 2 → ℤ) → E2)
    (hproj : ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (X.pos i) = shift2 b n)
    (hfib : ∀ n : Fin 2 → ℤ,
      IsTriangularLattice2 (H n) ((2 / Real.sqrt 3) / Real.sqrt (1 - d ^ 2)) ∧
      ∃ e : (horizFiber X b n).Site ≃ (Fin 2 → ℤ),
        ∀ i, (horizFiber X b n).pos i = t n + shift2 (H n) (e i))
    (ξ : E2) (hξ : ‖ξ‖ = Real.sqrt (1 - d ^ 2)) :
    let a : (Fin 2 → ℤ) → ℂ := fun n =>
      if ξ ∈ Set.range (shift2 (dualBasis2 (H n))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t n⟫_ℝ : ℂ))
      else 0
    ∀ φ : 𝓢(E2, ℂ), HasCompactSupport φ →
      (∀ η ∈ tsupport φ, ∃ m : Fin 2 → ℤ, ‖η - shift2 (dualBasis2 b) m‖ < d) →
      HasSum (fun n : Fin 2 → ℤ => a n * (𝓕 φ) (shift2 b n)) 0 := by
  intro a φ hφc hφs
  let Λ := dualBasis2 b
  have hsingle := modulated_exclusion_single_ball hgX hb hd0 hd1 H t hproj hfib ξ hξ
  let U : (Fin 2 → ℤ) × {r' : ℝ // 0 < r' ∧ r' < d} → Set E2 :=
    fun p => Metric.ball (shift2 Λ p.1) p.2.1
  have hcov : tsupport φ ⊆ ⋃ p, U p := by
    intro η hη
    obtain ⟨m, hm⟩ := hφs η hη
    let r' := max (d / 2) ((‖η - shift2 Λ m‖ + d) / 2)
    refine Set.mem_iUnion.mpr ⟨(m, ⟨r', by positivity, max_lt (by linarith) (by linarith)⟩), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨F, hF⟩ := hφc.isCompact.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  obtain ⟨ψ, hψ_supp, _, hψ_F⟩ := schwartz_partition_of_unity F (fun p => shift2 Λ p.1) (fun p => p.2.1)
    (fun p _ => p.2.2.1) φ hφc hF
  have hsum_F := hasSum_sum (s := F) fun p hp =>
    hsingle p.1 p.2.1 p.2.2.1 p.2.2.2 (ψ p) (hψ_supp p hp).1 (hψ_supp p hp).2
  rw [Finset.sum_const_zero] at hsum_F
  refine hsum_F.congr_fun fun n => ?_
  rw [hψ_F (shift2 b n), Finset.mul_sum]

/-- Key Fourier-analytic decay estimate for `φ_{p,r}(η) = φ(η) * χ(r⁻¹ • (η - p))` when `φ(p) = 0`:
`‖(𝓕 φ_{p,r})(ξ)‖ ≤ C * r³ / (1 + (r * ‖ξ‖)⁴)` uniformly for `r ∈ (0, 1]`! -/
private theorem fourier_localized_vanish_bound (φ χ : 𝓢(E2, ℂ))
    (_hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Metric.ball (0 : E2) 1)
    (p : E2) (hφp : φ p = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (φr : 𝓢(E2, ℂ)), (∀ η : E2, φr η = φ η * χ (r⁻¹ • (η - p))) →
        ∀ ξ : E2, ‖(𝓕 φr) ξ‖ ≤ C * r ^ 3 / (1 + (r * ‖ξ‖) ^ 4) := by
  let cut : ContDiffBump (0 : ℝ) :=
    { rIn := 1
      rOut := 4
      rIn_pos := zero_lt_one
      rIn_lt_rOut := by norm_num }
  let β : 𝓢(E2, ℂ) := radialBumpSchwartz2 cut
  have hβ_one {v : E2} (hv : ‖v‖ ≤ 1) : β v = 1 := by
    change ((cut (‖v‖ ^ 2) : ℝ) : ℂ) = 1
    rw [cut.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖v‖)]
      nlinarith [norm_nonneg v]), Complex.ofReal_one]
  let ψp_fn : E2 → ℂ := fun v => φ (p + v) * β v
  have hψp_supp : HasCompactSupport ψp_fn := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) 2) fun v hv => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hv; push Not at hv
    have h0 : cut (‖v‖ ^ 2) = 0 := cut.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖v‖)]; nlinarith)
    change φ (p + v) * ((cut (‖v‖ ^ 2) : ℝ) : ℂ) = 0; simp [h0]
  let ψp : 𝓢(E2, ℂ) := hψp_supp.toSchwartzMap (((φ.smooth ⊤).comp (contDiff_const.add contDiff_id)).mul (β.smooth ⊤))
  have hψp0 : ψp 0 = 0 := by change φ (p + 0) * β 0 = 0; rw [add_zero, hφp, zero_mul]
  have hψp_eq {v : E2} (hv : ‖v‖ ≤ 1) : ψp v = φ (p + v) := by
    change φ (p + v) * β v = φ (p + v); rw [hβ_one hv, mul_one]
  let F : 𝓢(E2, ℂ) := 𝓕 χ
  let G : 𝓢(E2, ℂ) := 𝓕 ψp
  obtain ⟨D0, hD0⟩ := F.decay' 0 1
  obtain ⟨D4, hD4⟩ := F.decay' 4 1
  let CF' : ℝ := max 0 (D0 + D4)
  have hCF'_nn : 0 ≤ CF' := le_max_left 0 _
  have hF_deriv (y : E2) : ‖fderiv ℝ F y‖ ≤ CF' / (1 + ‖y‖ ^ 4) := by
    have h0 : ‖fderiv ℝ F y‖ ≤ D0 := by
      have := hD0 y; rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at this; exact this
    have h4 : ‖y‖ ^ 4 * ‖fderiv ℝ F y‖ ≤ D4 := by
      have := hD4 y; rw [norm_iteratedFDeriv_one] at this; exact this
    rw [le_div_iff₀ (by positivity)]
    exact (by linarith : ‖fderiv ℝ F y‖ * (1 + ‖y‖ ^ 4) ≤ D0 + D4).trans (le_max_right 0 _)
  have hF_diff (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (ζ ω : E2) :
      ‖F (ζ - r • ω) - F ζ‖ ≤ 16 * CF' * r * ‖ω‖ * (1 + ‖ω‖ ^ 4) / (1 + ‖ζ‖ ^ 4) := by
    by_cases hsmall : r * ‖ω‖ ≤ ‖ζ‖ / 2
    · have hseg : ∀ y ∈ segment ℝ ζ (ζ - r • ω), ‖fderiv ℝ F y‖ ≤ 16 * CF' / (1 + ‖ζ‖ ^ 4) := by
        intro y hy
        obtain ⟨a, b', ha, hb', hab, rfl⟩ := hy
        have hyn : ‖ζ‖ / 2 ≤ ‖a • ζ + b' • (ζ - r • ω)‖ := by
          have heq : a • ζ + b' • (ζ - r • ω) = ζ - (b' * r) • ω := by
            have : a • ζ + b' • ζ = (a + b') • ζ := (add_smul a b' ζ).symm
            rw [smul_sub, ← add_sub_assoc, this, hab, one_smul, smul_smul]
          rw [heq]
          have htri : ‖ζ‖ ≤ ‖ζ - (b' * r) • ω‖ + ‖(b' * r) • ω‖ :=
            calc ‖ζ‖ = ‖(ζ - (b' * r) • ω) + (b' * r) • ω‖ := by rw [sub_add_cancel]
              _ ≤ ‖ζ - (b' * r) • ω‖ + ‖(b' * r) • ω‖ := norm_add_le _ _
          have hbr : ‖(b' * r) • ω‖ ≤ r * ‖ω‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hb' hr0.le), mul_assoc]
            exact mul_le_of_le_one_left (mul_nonneg hr0.le (norm_nonneg ω)) (by linarith)
          linarith
        refine (hF_deriv _).trans ?_
        have h4 : 1 + ‖ζ‖ ^ 4 ≤ 16 * (1 + ‖a • ζ + b' • (ζ - r • ω)‖ ^ 4) := by
          have := pow_le_pow_left₀ (by positivity) hyn 4
          rw [div_pow] at this; norm_num at this; linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h4 hCF'_nn; linarith
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := (F : E2 → ℂ))
        (s := segment ℝ ζ (ζ - r • ω))
        (fun y _ => (F.differentiableAt (x := y)))
        (fun y hy => hseg y hy)
        (convex_segment ζ (ζ - r • ω))
        (left_mem_segment ℝ ζ (ζ - r • ω)) (right_mem_segment ℝ ζ (ζ - r • ω))
      have hdist : ‖(ζ - r • ω) - ζ‖ = r * ‖ω‖ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le]
      rw [hdist] at hmvt
      refine hmvt.trans ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (show (0 : ℝ) ≤ 1 + ‖ζ‖ ^ 4 by positivity)
      have h1 : 1 ≤ 1 + ‖ω‖ ^ 4 := by linarith [pow_nonneg (norm_nonneg ω) 4]
      nlinarith [mul_nonneg hCF'_nn (mul_nonneg hr0.le (norm_nonneg ω))]
    · push Not at hsmall
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := (F : E2 → ℂ))
        (s := (Set.univ : Set E2))
        (fun y _ => (F.differentiableAt (x := y)))
        (fun y _ => (hF_deriv y).trans (div_le_self hCF'_nn (by linarith [pow_nonneg (norm_nonneg y) 4])))
        convex_univ (Set.mem_univ ζ) (Set.mem_univ (ζ - r • ω))
      have hdist : ‖(ζ - r • ω) - ζ‖ = r * ‖ω‖ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le]
      rw [hdist] at hmvt
      have hζ4 : 1 + ‖ζ‖ ^ 4 ≤ 16 * (1 + ‖ω‖ ^ 4) := by
        have h1 : ‖ζ‖ ≤ 2 * ‖ω‖ := by nlinarith [norm_nonneg ω]
        have h2 : ‖ζ‖ ^ 4 ≤ (2 * ‖ω‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg ζ) h1 4
        rw [mul_pow] at h2; norm_num at h2; linarith
      refine hmvt.trans ?_
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hζ4 (mul_nonneg hCF'_nn (mul_nonneg hr0.le (norm_nonneg ω)))
      linarith
  have hint_G_wt : Integrable (fun ω : E2 => ‖ω‖ * (1 + ‖ω‖ ^ 4) * ‖G ω‖) volume := by
    have h1 := (SchwartzMap.integrable_pow_mul volume G 1)
    have h5 := (SchwartzMap.integrable_pow_mul volume G 5)
    refine (h1.add h5).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.add_apply, pow_one]; ring
  let IG : ℝ := ∫ ω : E2, ‖ω‖ * (1 + ‖ω‖ ^ 4) * ‖G ω‖
  have hIG_nn : 0 ≤ IG := MeasureTheory.integral_nonneg fun ω => by positivity
  refine ⟨16 * CF' * IG, by positivity, fun r hr0 hr1 φr hφr ξ => ?_⟩
  have hchg : (𝓕 φr) ξ =
      ((r ^ 2 : ℝ) : ℂ) * (Real.fourierChar (-⟪p, ξ⟫_ℝ) : ℂ) *
        ∫ u : E2, Real.fourierChar (-⟪u, r • ξ⟫_ℝ) • (ψp (r • u) * χ u) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    let L : E2 ≃L[ℝ] E2 :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun u => r • u
          invFun := fun u => r⁻¹ • u
          map_add' := fun a b => smul_add r a b
          map_smul' := fun c a => by simp only [RingHom.id_apply]; rw [smul_comm]
          left_inv := fun u => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
          right_inv := fun u => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul] }
    have hdetL : |LinearMap.det (L : E2 →L[ℝ] E2).toLinearMap| = r ^ 2 := by
      let eb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix eb, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix eb eb (L : E2 →L[ℝ] E2).toLinearMap 0 0 = r := by simp [LinearMap.toMatrix_apply, L, eb]
      have h01 : LinearMap.toMatrix eb eb (L : E2 →L[ℝ] E2).toLinearMap 0 1 = 0 := by simp [LinearMap.toMatrix_apply, L, eb]
      have h10 : LinearMap.toMatrix eb eb (L : E2 →L[ℝ] E2).toLinearMap 1 0 = 0 := by simp [LinearMap.toMatrix_apply, L, eb]
      have h11 : LinearMap.toMatrix eb eb (L : E2 →L[ℝ] E2).toLinearMap 1 1 = r := by simp [LinearMap.toMatrix_apply, L, eb]
      rw [h00, h01, h10, h11, mul_zero, sub_zero, ← sq, abs_of_pos (sq_pos_of_pos hr0)]
    have hmp : MeasurePreserving (MeasurableEquiv.addLeft p) volume volume := measurePreserving_add_left volume p
    rw [← hmp.integral_comp' (g := fun η : E2 => Real.fourierChar (-⟪η, ξ⟫_ℝ) • φr η)]
    have hchg2 := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun u _ => L.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn
      (fun w : E2 => Real.fourierChar (-⟪p + w, ξ⟫_ℝ) • φr (p + w))
    have himg : (L '' Set.univ) = Set.univ := Set.image_univ_of_surjective L.surjective
    rw [himg, MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hchg2
    change (∫ w : E2, Real.fourierChar (-⟪p + w, ξ⟫_ℝ) • φr (p + w)) =
      ∫ u : E2, |LinearMap.det (L : E2 →L[ℝ] E2).toLinearMap| • Real.fourierChar (-⟪p + L u, ξ⟫_ℝ) • φr (p + L u) at hchg2
    rw [hdetL] at hchg2
    change (∫ w : E2, Real.fourierChar (-⟪p + w, ξ⟫_ℝ) • φr (p + w)) = _
    rw [hchg2, MeasureTheory.integral_smul, Complex.real_smul, mul_assoc]
    congr 1
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext u
    change Real.fourierChar (-⟪p + r • u, ξ⟫_ℝ) • φr (p + r • u) =
      (Real.fourierChar (-⟪p, ξ⟫_ℝ) : ℂ) * (Real.fourierChar (-⟪u, r • ξ⟫_ℝ) • (ψp (r • u) * χ u))
    rw [hφr, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul,
      inner_add_left, neg_add, AddChar.map_add_eq_mul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, Circle.coe_mul]
    by_cases hχ0 : χ u = 0
    · simp [hχ0]
    · have hu_lt1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hχs (subset_tsupport _ hχ0)
      have hru_le1 : ‖r • u‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg hr0.le]; nlinarith
      rw [hψp_eq hru_le1]; ring
  have hinv_ψp (v : E2) : ψp v = ∫ ω : E2, (Real.fourierChar (⟪v, ω⟫_ℝ) : ℂ) * G ω - G ω := by
    have hinv_eq : (𝓕⁻ G : 𝓢(E2, ℂ)) = ψp := FourierTransform.fourierInv_fourier_eq ψp
    have h1 : ψp v = ∫ ω : E2, Real.fourierChar (⟪v, ω⟫_ℝ) • G ω := by
      have := congrArg (fun H : 𝓢(E2, ℂ) => H v) hinv_eq
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq (G : E2 → ℂ) v] at this
      simpa only [real_inner_comm] using this.symm
    have h0 : (∫ ω : E2, G ω) = 0 := by
      have := congrArg (fun H : 𝓢(E2, ℂ) => H 0) hinv_eq
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq (G : E2 → ℂ) 0, hψp0] at this
      simpa using this
    have hint1 : Integrable (fun ω : E2 => (Real.fourierChar (⟪v, ω⟫_ℝ) : ℂ) * G ω) volume := by
      refine (G.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (continuous_const.inner continuous_id))).mul G.continuous).aestronglyMeasurable
      · rw [norm_mul, Circle.norm_coe, one_mul]
    rw [MeasureTheory.integral_sub hint1 (G.integrable (μ := volume)), h0, sub_zero, h1]
    congr 1
  have hfub :
      (∫ u : E2, Real.fourierChar (-⟪u, r • ξ⟫_ℝ) • (ψp (r • u) * χ u)) =
        ∫ ω : E2, (F (r • ξ - r • ω) - F (r • ξ)) * G ω := by
    have hrew1 (u : E2) :
        Real.fourierChar (-⟪u, r • ξ⟫_ℝ) • (ψp (r • u) * χ u) =
          ∫ ω : E2, (Real.fourierChar (-⟪u, r • ξ⟫_ℝ) • (((Real.fourierChar (⟪r • u, ω⟫_ℝ) : ℂ) - 1) * χ u)) * G ω := by
      rw [hinv_ψp (r • u), ← MeasureTheory.integral_mul_const, Circle.smul_def, smul_eq_mul,
        ← MeasureTheory.integral_const_mul]
      congr 1; funext ω; rw [Circle.smul_def, smul_eq_mul]; ring
    simp_rw [hrew1]
    have hint_prod : Integrable (Function.uncurry fun u ω : E2 =>
        (Real.fourierChar (-⟪u, r • ξ⟫_ℝ) • (((Real.fourierChar (⟪r • u, ω⟫_ℝ) : ℂ) - 1) * χ u)) * G ω)
        (volume.prod volume) := by
      have hprod_int : Integrable (fun p : E2 × E2 => 2 * (‖χ p.1‖ * ‖G p.2‖)) (volume.prod volume) :=
        ((χ.integrable (μ := volume)).norm.mul_prod (G.integrable (μ := volume)).norm).const_mul 2
      refine hprod_int.mono' ?_ (Eventually.of_forall fun ⟨u, ω⟩ => ?_)
      · have hc : Continuous (fun p : E2 × E2 =>
            (Real.fourierChar (-⟪p.1, r • ξ⟫_ℝ) • (((Real.fourierChar (⟪r • p.1, p.2⟫_ℝ) : ℂ) - 1) * χ p.1)) * G p.2) :=
          ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_fst.inner continuous_const))).smul
            (((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp ((continuous_const_smul r |>.comp continuous_fst).inner continuous_snd))).sub continuous_const).mul
              (χ.continuous.comp continuous_fst))).mul (G.continuous.comp continuous_snd)
        exact hc.aestronglyMeasurable
      · dsimp only [Function.uncurry]
        rw [norm_mul, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul]
        have h2 : ‖(Real.fourierChar (⟪r • u, ω⟫_ℝ) : ℂ) - 1‖ ≤ 2 := by
          calc ‖(Real.fourierChar (⟪r • u, ω⟫_ℝ) : ℂ) - 1‖
              ≤ ‖(Real.fourierChar (⟪r • u, ω⟫_ℝ) : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [Circle.norm_coe, norm_one]; norm_num
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [MeasureTheory.integral_integral_swap hint_prod]
    congr 1; funext ω
    rw [MeasureTheory.integral_mul_const]
    congr 1
    dsimp only [F]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hintA : Integrable (fun u : E2 => Real.fourierChar (-⟪u, r • ξ - r • ω⟫_ℝ) • χ u) volume := by
      refine (χ.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun u => ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul χ.continuous).aestronglyMeasurable
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    have hintB : Integrable (fun u : E2 => Real.fourierChar (-⟪u, r • ξ⟫_ℝ) • χ u) volume := by
      refine (χ.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun u => ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul χ.continuous).aestronglyMeasurable
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    rw [← MeasureTheory.integral_sub hintA hintB]
    congr 1; funext u
    rw [Circle.smul_def, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hchar : (Real.fourierChar (-⟪u, r • ξ - r • ω⟫_ℝ) : ℂ) =
        (Real.fourierChar (-⟪u, r • ξ⟫_ℝ) : ℂ) * (Real.fourierChar (⟪r • u, ω⟫_ℝ) : ℂ) := by
      rw [inner_sub_right, neg_sub, sub_eq_add_neg, add_comm, AddChar.map_add_eq_mul, Circle.coe_mul,
        inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_to_real]
    rw [hchar]; ring
  rw [hchg, hfub, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r),
    Circle.norm_coe, mul_one]
  have hnorm_int : ‖∫ ω : E2, (F (r • ξ - r • ω) - F (r • ξ)) * G ω‖ ≤
      16 * CF' * IG * r / (1 + (r * ‖ξ‖) ^ 4) := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm (μ := volume) (f := fun ω : E2 => (F (r • ξ - r • ω) - F (r • ξ)) * G ω)
    have hpt (ω : E2) : ‖(F (r • ξ - r • ω) - F (r • ξ)) * G ω‖ ≤
        (16 * CF' * r / (1 + (r * ‖ξ‖) ^ 4)) * (‖ω‖ * (1 + ‖ω‖ ^ 4) * ‖G ω‖) := by
      rw [norm_mul]
      have hfd := hF_diff r hr0 hr1 (r • ξ) ω
      rw [norm_smul, Real.norm_of_nonneg hr0.le] at hfd
      have := mul_le_mul_of_nonneg_right hfd (norm_nonneg (G ω))
      linarith [show 16 * CF' * r * ‖ω‖ * (1 + ‖ω‖ ^ 4) / (1 + (r * ‖ξ‖) ^ 4) * ‖G ω‖ =
        (16 * CF' * r / (1 + (r * ‖ξ‖) ^ 4)) * (‖ω‖ * (1 + ‖ω‖ ^ 4) * ‖G ω‖) by ring]
    have hint_lhs : Integrable (fun ω : E2 => ‖(F (r • ξ - r • ω) - F (r • ξ)) * G ω‖) volume := by
      refine (hint_G_wt.const_mul (16 * CF' * r / (1 + (r * ‖ξ‖) ^ 4))).mono' ?_ (Eventually.of_forall fun ω => ?_)
      · exact (((F.continuous.comp (continuous_const.sub (continuous_const_smul r))).sub continuous_const).mul G.continuous).norm.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt ω
    refine h1.trans ((MeasureTheory.integral_mono hint_lhs (hint_G_wt.const_mul _) hpt).trans_eq ?_)
    rw [MeasureTheory.integral_const_mul]; dsimp only [IG]; ring
  calc r ^ 2 * ‖∫ ω : E2, (F (r • ξ - r • ω) - F (r • ξ)) * G ω‖
      ≤ r ^ 2 * (16 * CF' * IG * r / (1 + (r * ‖ξ‖) ^ 4)) :=
        mul_le_mul_of_nonneg_left hnorm_int (sq_nonneg r)
    _ = 16 * CF' * IG * r ^ 3 / (1 + (r * ‖ξ‖) ^ 4) := by ring

/-- Lattice `r³ / (1 + (r ‖shift2 b n‖)⁴)` decay sum bound `≤ Clat * r` for `0 < r ≤ 1`. -/
private theorem lattice_r3_decay_sum {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) :
    ∃ Clat : ℝ, 0 ≤ Clat ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      Summable (fun n : Fin 2 → ℤ => r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) ∧
      (∑' n : Fin 2 → ℤ, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) ≤ Clat * r := by
  obtain ⟨cb, hcb_pos, hcb⟩ := shift2_lower_bound hb
  have hsum_nat : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 / (1 + (k : ℝ) ^ 4)) := by
    have h1 : Summable (fun k : ℕ => ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) := by
      have h2 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (h2.add (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℕ => if k = 0 then (1 : ℝ) else 0)
          fun k hk => ite_eq_right (fun h => hk (Finset.mem_singleton.mpr h))))
      by_cases hk : k = 0
      · simp [hk]
      · simp only [ite_eq_right hk, add_zero]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hk)) (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (h1.mul_left 10)
    rw [div_le_iff₀ (by positivity), mul_comm 10, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [sq_nonneg ((k : ℝ) - 1), sq_nonneg ((k : ℝ) ^ 2 - 1), pow_nonneg hk 3]
  let Slat := ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 / (1 + (k : ℝ) ^ 4)
  let C0 := (2 / cb + 3) ^ 2
  refine ⟨C0 * Slat, by positivity, fun r hr0 hr1 => ?_⟩
  have hfin_le (Ffin : Finset (Fin 2 → ℤ)) :
      (∑ n ∈ Ffin, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) ≤ C0 * Slat * r := by
    let K : ℕ := Ffin.sup (fun n => Nat.floor (r * ‖shift2 b n‖)) + 1
    let shell (k : ℕ) : Finset (Fin 2 → ℤ) :=
      Ffin.filter fun n => (k : ℝ) ≤ r * ‖shift2 b n‖ ∧ r * ‖shift2 b n‖ < ((k + 1 : ℕ) : ℝ)
    have hFsub : Ffin ⊆ (Finset.range K).biUnion shell := by
      intro n hn
      refine Finset.mem_biUnion.mpr ⟨Nat.floor (r * ‖shift2 b n‖), Finset.mem_range.mpr (by
        have := Finset.le_sup (f := fun n => Nat.floor (r * ‖shift2 b n‖)) hn; omega),
        Finset.mem_filter.mpr ⟨hn, Nat.floor_le (by positivity), by push_cast; exact Nat.lt_floor_add_one _⟩⟩
    have hsh_card (k : ℕ) : ((shell k).card : ℝ) ≤ C0 * ((k : ℝ) + 1) ^ 2 / r ^ 2 := by
      let M := Nat.ceil (((k : ℝ) + 1) / (r * cb))
      let Gm : Finset (Fin 2 → ℤ) :=
        ((Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))).image fun p => ![p.1, p.2]
      have hsub_m : shell k ⊆ Gm := by
        intro n hn
        have hlt : r * ‖shift2 b n‖ < (k : ℝ) + 1 := by
          simpa only [Nat.cast_add, Nat.cast_one] using (Finset.mem_filter.mp hn).2.2
        have hsum_le : (|n 0| : ℝ) + (|n 1| : ℝ) ≤ ((k : ℝ) + 1) / (r * cb) := by
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left (hcb n) hr0.le; linarith
        have hM : ((k : ℝ) + 1) / (r * cb) ≤ (M : ℝ) := Nat.le_ceil _
        have hm0 : -(M : ℤ) ≤ n 0 ∧ n 0 ≤ (M : ℤ) := by
          have : (|n 0| : ℝ) ≤ (M : ℝ) := by linarith [show (0 : ℝ) ≤ (|n 1| : ℝ) by positivity]
          have h' : |n 0| ≤ (M : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using this : ((|n 0| : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ))
          exact abs_le.mp h'
        have hm1 : -(M : ℤ) ≤ n 1 ∧ n 1 ≤ (M : ℤ) := by
          have : (|n 1| : ℝ) ≤ (M : ℝ) := by linarith [show (0 : ℝ) ≤ (|n 0| : ℝ) by positivity]
          have h' : |n 1| ≤ (M : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using this : ((|n 1| : ℤ) : ℝ) ≤ ((M : ℤ) : ℝ))
          exact abs_le.mp h'
        exact Finset.mem_image.mpr ⟨(n 0, n 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm0, Finset.mem_Icc.mpr hm1⟩, by funext j; fin_cases j <;> rfl⟩
      have hcard : (shell k).card ≤ (2 * M + 1) ^ 2 := by
        refine (Finset.card_le_card hsub_m).trans ((Finset.card_image_le).trans ?_)
        have hI : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by rw [Int.card_Icc]; omega
        simp [Finset.card_product, hI, sq]
      have hM_le : (2 * (M : ℝ) + 1) ≤ (2 / cb + 3) * (((k : ℝ) + 1) / r) := by
        have h1 : (M : ℝ) < ((k : ℝ) + 1) / (r * cb) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ ((k : ℝ) + 1) / r := by rw [le_div_iff₀ hr0]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have h3 : ((k : ℝ) + 1) / (r * cb) = (1 / cb) * (((k : ℝ) + 1) / r) := by ring
        have h4 : (2 / cb + 3) * (((k : ℝ) + 1) / r) = 2 * ((1 / cb) * (((k : ℝ) + 1) / r)) + 3 * (((k : ℝ) + 1) / r) := by ring
        linarith
      have hcard_r : ((shell k).card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 2 := by exact_mod_cast hcard
      calc ((shell k).card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ 2 := hcard_r
        _ ≤ ((2 / cb + 3) * (((k : ℝ) + 1) / r)) ^ 2 := pow_le_pow_left₀ (by positivity) hM_le 2
        _ = C0 * ((k : ℝ) + 1) ^ 2 / r ^ 2 := by dsimp only [C0]; ring
    have hsh_le (k : ℕ) : (∑ n ∈ shell k, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) ≤
        (C0 * r) * (((k : ℝ) + 1) ^ 2 / (1 + (k : ℝ) ^ 4)) := by
      calc (∑ n ∈ shell k, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4))
          ≤ ∑ _n ∈ shell k, r ^ 3 / (1 + (k : ℝ) ^ 4) := Finset.sum_le_sum fun n hn =>
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg k) (Finset.mem_filter.mp hn).2.1 4])
        _ = ((shell k).card : ℝ) * (r ^ 3 / (1 + (k : ℝ) ^ 4)) := by simp
        _ ≤ (C0 * ((k : ℝ) + 1) ^ 2 / r ^ 2) * (r ^ 3 / (1 + (k : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_right (hsh_card k) (by positivity)
        _ = (C0 * r) * (((k : ℝ) + 1) ^ 2 / (1 + (k : ℝ) ^ 4)) := by field_simp [hr0.ne']
    have hbi : (∑ n ∈ (Finset.range K).biUnion shell, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) ≤
        ∑ k ∈ Finset.range K, ∑ n ∈ shell k, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4) := by
      have haux : ∀ (s : Finset ℕ), (∑ n ∈ s.biUnion shell, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) ≤
          ∑ k ∈ s, ∑ n ∈ shell k, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hk]
          have hun := Finset.sum_union_inter (s₁ := shell k) (s₂ := s.biUnion shell)
            (f := fun n => r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4))
          have hnn : 0 ≤ ∑ n ∈ shell k ∩ s.biUnion shell, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
      exact haux (Finset.range K)
    calc (∑ n ∈ Ffin, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4))
        ≤ ∑ n ∈ (Finset.range K).biUnion shell, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4) :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.range K, ∑ n ∈ shell k, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4) := hbi
      _ ≤ ∑ k ∈ Finset.range K, (C0 * r) * (((k : ℝ) + 1) ^ 2 / (1 + (k : ℝ) ^ 4)) :=
          Finset.sum_le_sum fun k _ => hsh_le k
      _ ≤ ∑' k : ℕ, (C0 * r) * (((k : ℝ) + 1) ^ 2 / (1 + (k : ℝ) ^ 4)) :=
          (hsum_nat.mul_left _).sum_le_tsum _ fun _ _ => by positivity
      _ = C0 * Slat * r := by rw [tsum_mul_left]; dsimp only [Slat]; ring
  have hs' := summable_of_sum_le (fun _ => by positivity) hfin_le
  exact ⟨hs', hs'.tsum_le_of_sum_le hfin_le⟩

/-- Product of a compactly supported Schwartz function and a smooth function. -/
private theorem schwartz_mul_smooth (g : 𝓢(E2, ℂ)) (hgc : HasCompactSupport g)
    (f : E2 → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ ψ : 𝓢(E2, ℂ), HasCompactSupport ψ ∧ ∀ x : E2, ψ x = g x * f x := by
  have hsupp : HasCompactSupport (fun x => g x * f x) :=
    HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun x hx =>
      subset_tsupport _ (left_ne_zero_of_mul hx)
  exact ⟨hsupp.toSchwartzMap ((g.smooth ⊤).mul hf), hsupp, fun _ => rfl⟩

/-- Smooth bump equal to `1` on `B_{1/2}(0)` with compact support inside `B_1(0)`. -/
private theorem exists_unit_bump_schwartz2 :
    ∃ χ : 𝓢(E2, ℂ), HasCompactSupport χ ∧ tsupport χ ⊆ Metric.ball (0 : E2) 1 ∧
      ∀ {u : E2}, ‖u‖ ≤ 1 / 2 → χ u = 1 := by
  let cutχ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4
      rOut := 9 / 16
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨radialBumpSchwartz2 cutχ, ?_, ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (3 / 4)) fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hu; push Not at hu
    have h0 : cutχ (‖u‖ ^ 2) = 0 := cutχ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖u‖)]; dsimp only [cutχ]; nlinarith)
    change ((cutχ (‖u‖ ^ 2) : ℝ) : ℂ) = 0; simp [h0]
  · refine (closure_minimal (t := Metric.closedBall (0 : E2) (3 / 4)) (fun u hu => ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by norm_num))
    by_contra hnot; rw [Metric.mem_closedBall, dist_zero_right] at hnot; push Not at hnot
    apply hu; change ((cutχ (‖u‖ ^ 2) : ℝ) : ℂ) = 0
    have h0 : cutχ (‖u‖ ^ 2) = 0 := cutχ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖u‖)]; dsimp only [cutχ]; nlinarith)
    simp [h0]
  · intro u hu
    change ((cutχ (‖u‖ ^ 2) : ℝ) : ℂ) = 1
    rw [cutχ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖u‖)]
      dsimp only [cutχ]; nlinarith [norm_nonneg u]), Complex.ofReal_one]

/-- Finite lattice cover of `{±ζ} + Λ` inside a ball of radius `R`. -/
private theorem exists_finset_cover_pm_shift2
    {Λ : Fin 2 → E2} (hΛ : LinearIndependent ℝ Λ) (ζ : E2) (R : ℝ) :
    ∃ G : Finset (Fin 2 → ℤ),
      ∀ (η : E2) (m : Fin 2 → ℤ), ‖η‖ ≤ R → (η = ζ + shift2 Λ m ∨ η = -ζ + shift2 Λ m) → m ∈ G := by
  obtain ⟨cΛ, hcΛ_pos, hcΛ⟩ := shift2_lower_bound hΛ
  let K : ℕ := Nat.ceil ((max R 0 + ‖ζ‖ + 1) / cΛ) + 1
  let G : Finset (Fin 2 → ℤ) :=
    ((Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))).image fun p => ![p.1, p.2]
  refine ⟨G, fun η m hηR hor => ?_⟩
  have hηR' : ‖η‖ ≤ max R 0 := hηR.trans (le_max_left R 0)
  have hm_le : ‖shift2 Λ m‖ ≤ max R 0 + ‖ζ‖ := by
    rcases hor with rfl | rfl
    · calc ‖shift2 Λ m‖ = ‖(ζ + shift2 Λ m) - ζ‖ := by abel_nf
        _ ≤ ‖ζ + shift2 Λ m‖ + ‖ζ‖ := norm_sub_le _ _
        _ ≤ max R 0 + ‖ζ‖ := by linarith
    · calc ‖shift2 Λ m‖ = ‖(-ζ + shift2 Λ m) + ζ‖ := by abel_nf
        _ ≤ ‖-ζ + shift2 Λ m‖ + ‖ζ‖ := norm_add_le _ _
        _ ≤ max R 0 + ‖ζ‖ := by linarith
  have hbd := (hcΛ m).trans hm_le
  have hsum_le : (|m 0| : ℝ) + (|m 1| : ℝ) ≤ (max R 0 + ‖ζ‖) / cΛ := (le_div_iff₀' hcΛ_pos).mpr hbd
  have hK : (max R 0 + ‖ζ‖) / cΛ < (K : ℝ) := by
    dsimp only [K]; push_cast
    have h1 : (max R 0 + ‖ζ‖) / cΛ < (max R 0 + ‖ζ‖ + 1) / cΛ := div_lt_div_of_pos_right (by linarith) hcΛ_pos
    linarith [Nat.le_ceil ((max R 0 + ‖ζ‖ + 1) / cΛ)]
  have hm0 : -(K : ℤ) ≤ m 0 ∧ m 0 ≤ (K : ℤ) := by
    have : (|m 0| : ℝ) < (K : ℝ) := by linarith [show (0 : ℝ) ≤ (|m 1| : ℝ) by positivity]
    have h' : |m 0| < (K : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using this : ((|m 0| : ℤ) : ℝ) < ((K : ℤ) : ℝ))
    exact abs_le.mp (by omega)
  have hm1 : -(K : ℤ) ≤ m 1 ∧ m 1 ≤ (K : ℤ) := by
    have : (|m 1| : ℝ) < (K : ℝ) := by linarith [show (0 : ℝ) ≤ (|m 0| : ℝ) by positivity]
    have h' : |m 1| < (K : ℤ) := by exact_mod_cast (by simpa [Int.cast_abs] using this : ((|m 1| : ℤ) : ℝ) < ((K : ℤ) : ℝ))
    exact abs_le.mp (by omega)
  exact Finset.mem_image.mpr ⟨(m 0, m 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm0, Finset.mem_Icc.mpr hm1⟩, by funext j; fin_cases j <;> rfl⟩

/-- Smooth separation of a compactly supported Schwartz function `g` on two disjoint finite sets. -/
private theorem exists_smooth_cutoff_on_disjoint_finsets
    (Splus Sminus : Finset E2) (hdisj : Disjoint Splus Sminus)
    (g : 𝓢(E2, ℂ)) (hgc : HasCompactSupport g) :
    ∃ gPlus gMinus : 𝓢(E2, ℂ),
      HasCompactSupport gPlus ∧ HasCompactSupport gMinus ∧
      (∀ p ∈ Splus, gPlus p = g p ∧ gMinus p = 0) ∧
      (∀ p ∈ Sminus, gPlus p = 0 ∧ gMinus p = g p) ∧
      (∀ p : E2, g p = 0 → gPlus p = 0 ∧ gMinus p = 0) := by
  let Sall := Splus ∪ Sminus
  have hr_sep_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Sall, ∀ q ∈ Sall, p ≠ q → 2 * δ < dist p q := by
    let pairs := (Sall ×ˢ Sall).filter fun pq => pq.1 ≠ pq.2
    by_cases hne : pairs.Nonempty
    · obtain ⟨pq₀, hpq₀, hmin⟩ := pairs.exists_min_image (fun pq => dist pq.1 pq.2) hne
      have hpos : 0 < dist pq₀.1 pq₀.2 := dist_pos.mpr (Finset.mem_filter.mp hpq₀).2
      refine ⟨dist pq₀.1 pq₀.2 / 4, by positivity, fun p hp q hq hpq => ?_⟩
      have := hmin (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun p hp q hq hpq => ?_⟩
      exact absurd ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩⟩ hne
  obtain ⟨δs, hδs_pos, hδs⟩ := hr_sep_ex
  let cutβ : ContDiffBump (0 : ℝ) :=
    { rIn := (δs / 2) ^ 2
      rOut := δs ^ 2
      rIn_pos := by positivity
      rIn_lt_rOut := by nlinarith }
  let β0 : 𝓢(E2, ℂ) := radialBumpSchwartz2 cutβ
  let βp_fn : E2 → ℂ := fun η => ∑ p ∈ Splus, β0 (η - p)
  let βm_fn : E2 → ℂ := fun η => ∑ p ∈ Sminus, β0 (η - p)
  have hβp_sm : ContDiff ℝ (⊤ : ℕ∞) βp_fn :=
    ContDiff.sum fun p _ => (β0.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have hβm_sm : ContDiff ℝ (⊤ : ℕ∞) βm_fn :=
    ContDiff.sum fun p _ => (β0.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have hβ_eval (p : E2) (hp : p ∈ Sall) (T : Finset E2) (hT : T ⊆ Sall) :
      (∑ q ∈ T, β0 (p - q)) = if p ∈ T then 1 else 0 := by
    by_cases hpT : p ∈ T
    · rw [ite_eq_left hpT, Finset.sum_eq_single p]
      · change ((cutβ (‖p - p‖ ^ 2) : ℝ) : ℂ) = 1
        rw [sub_self, norm_zero, zero_pow (by norm_num),
          cutβ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_self]; exact cutβ.rIn_pos.le),
          Complex.ofReal_one]
      · intro q hq hqne
        have hgt := hδs p hp q (hT hq) hqne.symm
        rw [dist_eq_norm] at hgt
        have h0 : cutβ (‖p - q‖ ^ 2) = 0 := cutβ.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; dsimp only [cutβ]; nlinarith)
        change ((cutβ (‖p - q‖ ^ 2) : ℝ) : ℂ) = 0; simp [h0]
      · intro h; exact absurd hpT h
    · rw [ite_eq_right hpT]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqne : q ≠ p := fun h => hpT (h ▸ hq)
      have hgt := hδs p hp q (hT hq) hqne.symm
      rw [dist_eq_norm] at hgt
      have h0 : cutβ (‖p - q‖ ^ 2) = 0 := cutβ.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; dsimp only [cutβ]; nlinarith)
      change ((cutβ (‖p - q‖ ^ 2) : ℝ) : ℂ) = 0; simp [h0]
  obtain ⟨gPlus, hgPlus_supp, hgPlus_eq⟩ := schwartz_mul_smooth g hgc βp_fn hβp_sm
  obtain ⟨gMinus, hgMinus_supp, hgMinus_eq⟩ := schwartz_mul_smooth g hgc βm_fn hβm_sm
  refine ⟨gPlus, gMinus, hgPlus_supp, hgMinus_supp, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hpM : p ∉ Sminus := Finset.disjoint_left.mp hdisj hp
    constructor
    · rw [hgPlus_eq]; dsimp only [βp_fn]
      rw [hβ_eval p (Finset.mem_union_left _ hp) Splus Finset.subset_union_left, ite_eq_left hp, mul_one]
    · rw [hgMinus_eq]; dsimp only [βm_fn]
      rw [hβ_eval p (Finset.mem_union_left _ hp) Sminus Finset.subset_union_right, ite_eq_right hpM, mul_zero]
  · have hpP : p ∉ Splus := Finset.disjoint_right.mp hdisj hp
    constructor
    · rw [hgPlus_eq]; dsimp only [βp_fn]
      rw [hβ_eval p (Finset.mem_union_right _ hp) Splus Finset.subset_union_left, ite_eq_right hpP, mul_zero]
    · rw [hgMinus_eq]; dsimp only [βm_fn]
      rw [hβ_eval p (Finset.mem_union_right _ hp) Sminus Finset.subset_union_right, ite_eq_left hp, mul_one]
  · exact ⟨by rw [hgPlus_eq, hp, zero_mul], by rw [hgMinus_eq, hp, zero_mul]⟩

/-- Pointwise additivity of the Fourier transform on `𝓢(E2, ℂ)` via the Bochner integral. -/
private theorem schwartz_fourier_add_apply (φ₁ φ₂ : 𝓢(E2, ℂ)) (ξ : E2) :
    (𝓕 (φ₁ + φ₂)) ξ = (𝓕 φ₁) ξ + (𝓕 φ₂) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hint (φ : 𝓢(E2, ℂ)) : Integrable (fun u : E2 => Real.fourierChar (-⟪u, ξ⟫_ℝ) • φ u) volume :=
    (φ.integrable (μ := volume)).norm.mono'
      ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul φ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun u => by rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
  rw [← MeasureTheory.integral_add (hint φ₁) (hint φ₂)]
  congr 1; funext u
  rw [add_apply, smul_add]

/-- Pointwise scalar homogeneity of the Fourier transform on `𝓢(E2, ℂ)` via the Bochner integral. -/
private theorem schwartz_fourier_smul_apply (c : ℂ) (φ : 𝓢(E2, ℂ)) (ξ : E2) :
    (𝓕 (c • φ)) ξ = c * (𝓕 φ) ξ := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq,
    ← MeasureTheory.integral_const_mul]
  congr 1; funext u
  rw [smul_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Bounded lattice Fourier functional `L(ψ) = ∑' n, a n * (𝓕 ψ)(shift2 b n)`. -/
private def latticeFourierEval (b : Fin 2 → E2) (a : (Fin 2 → ℤ) → ℂ) (ψ : 𝓢(E2, ℂ)) : ℂ :=
  ∑' n : Fin 2 → ℤ, a n * (𝓕 ψ) (shift2 b n)

private theorem latticeFourierEval_summable {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    {a : (Fin 2 → ℤ) → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M) (ψ : 𝓢(E2, ℂ)) :
    Summable (fun n : Fin 2 → ℤ => a n * (𝓕 ψ) (shift2 b n)) :=
  Summable.of_norm_bounded (g := fun n => M * ‖(𝓕 ψ) (shift2 b n)‖)
    ((summable_lattice_norm_schwartz hb (𝓕 ψ)).mul_left M) fun n => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)

private theorem latticeFourierEval_add {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    {a : (Fin 2 → ℤ) → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M) (φ₁ φ₂ : 𝓢(E2, ℂ)) :
    latticeFourierEval b a (φ₁ + φ₂) = latticeFourierEval b a φ₁ + latticeFourierEval b a φ₂ := by
  dsimp only [latticeFourierEval]
  simp_rw [schwartz_fourier_add_apply, mul_add]
  exact (latticeFourierEval_summable hb hM φ₁).tsum_add (latticeFourierEval_summable hb hM φ₂)

private theorem latticeFourierEval_smul {b : Fin 2 → E2}
    {a : (Fin 2 → ℤ) → ℂ} (c : ℂ) (φ : 𝓢(E2, ℂ)) :
    latticeFourierEval b a (c • φ) = c * latticeFourierEval b a φ := by
  dsimp only [latticeFourierEval]
  simp_rw [schwartz_fourier_smul_apply, mul_left_comm (a _) c]
  exact tsum_mul_left

private theorem latticeFourierEval_sub {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    {a : (Fin 2 → ℤ) → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M) (u v : 𝓢(E2, ℂ)) :
    latticeFourierEval b a (u - v) = latticeFourierEval b a u - latticeFourierEval b a v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v, latticeFourierEval_add hb hM, latticeFourierEval_smul]; ring

private theorem latticeFourierEval_finset_sum {ι : Type*} [DecidableEq ι]
    {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    {a : (Fin 2 → ℤ) → ℂ} {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M)
    (T : Finset ι) (f : ι → 𝓢(E2, ℂ)) :
    latticeFourierEval b a (∑ p ∈ T, f p) = ∑ p ∈ T, latticeFourierEval b a (f p) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    dsimp only [latticeFourierEval]
    have h0 : (𝓕 (0 : 𝓢(E2, ℂ)) : 𝓢(E2, ℂ)) = 0 := map_zero _
    simp [h0]
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq, latticeFourierEval_add hb hM, ih, Finset.sum_insert hq]

/-- Order-0 vanishing helper for `modulated_spectrum_two_points`. -/
private theorem modulated_two_points_order0
    {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    {ζ : E2} {a : (Fin 2 → ℤ) → ℂ} (hbd : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M)
    (hspec : ∀ φ : 𝓢(E2, ℂ), HasCompactSupport φ →
      (∀ η ∈ tsupport φ, ∀ m : Fin 2 → ℤ,
        η ≠ ζ + shift2 (dualBasis2 b) m ∧ η ≠ -ζ + shift2 (dualBasis2 b) m) →
      HasSum (fun n : Fin 2 → ℤ => a n * (𝓕 φ) (shift2 b n)) 0)
    (φ : 𝓢(E2, ℂ)) (hφc : HasCompactSupport φ)
    (hvan : ∀ m : Fin 2 → ℤ, φ (ζ + shift2 (dualBasis2 b) m) = 0 ∧ φ (-ζ + shift2 (dualBasis2 b) m) = 0) :
    (∑' n : Fin 2 → ℤ, a n * (𝓕 φ) (shift2 b n)) = 0 := by
  obtain ⟨M, hM⟩ := hbd
  have hM_nn : 0 ≤ M := (norm_nonneg (a 0)).trans (hM 0)
  let Λ := dualBasis2 b
  have hΛ_lin : LinearIndependent ℝ Λ := dualBasis2_linIndep hb
  change latticeFourierEval b a φ = 0
  obtain ⟨Rφ, hRφ⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : E2)
  obtain ⟨G, hG⟩ := exists_finset_cover_pm_shift2 hΛ_lin ζ Rφ
  let S : Finset E2 := (G.image fun m => ζ + shift2 Λ m) ∪ (G.image fun m => -ζ + shift2 Λ m)
  have hS_cov : ∀ η ∈ tsupport φ, ∀ m : Fin 2 → ℤ,
      (η = ζ + shift2 Λ m ∨ η = -ζ + shift2 Λ m) → η ∈ S := by
    intro η hη m hor
    have hmG : m ∈ G := hG η m (by simpa [Metric.mem_closedBall, dist_zero_right] using hRφ hη) hor
    rcases hor with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmG)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmG)
  have hS_van : ∀ p ∈ S, φ p = 0 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1; exact (hvan m).1
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h2; exact (hvan m).2
  obtain ⟨χ, hχ_supp, hχ_tsupp, hχ_one⟩ := exists_unit_bump_schwartz2
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r₀ < dist p q := by
    let pairs := (S ×ˢ S).filter fun pq => pq.1 ≠ pq.2
    by_cases hne : pairs.Nonempty
    · obtain ⟨pq₀, hpq₀, hmin⟩ := pairs.exists_min_image (fun pq => dist pq.1 pq.2) hne
      have hpos : 0 < dist pq₀.1 pq₀.2 := dist_pos.mpr (Finset.mem_filter.mp hpq₀).2
      refine ⟨min 1 (dist pq₀.1 pq₀.2 / 4), lt_min zero_lt_one (by positivity), min_le_left _ _, fun p hp q hq hpq => ?_⟩
      have h1 : dist pq₀.1 pq₀.2 ≤ dist p q := hmin (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩)
      have h2 : min 1 (dist pq₀.1 pq₀.2 / 4) ≤ dist pq₀.1 pq₀.2 / 4 := min_le_right _ _
      linarith
    · refine ⟨1, zero_lt_one, le_rfl, fun p hp q hq hpq => ?_⟩
      exact absurd ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩⟩ hne
  obtain ⟨r₀, hr₀_pos, hr₀_le1, hr₀_sep⟩ := hr₀_ex
  have hCp (p : E2) (hp : p ∈ S) := fourier_localized_vanish_bound φ χ hχ_supp hχ_tsupp p (hS_van p hp)
  let Cmax : ℝ := ∑ p ∈ S, if hp : p ∈ S then (hCp p hp).choose else 0
  obtain ⟨Clat, hClat_nn, hClat⟩ := lattice_r3_decay_sum hb
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _))
  rw [zero_add]
  let r : ℝ := min (r₀ / 2) (ε / (2 * (M * Cmax * Clat + 1)))
  have hr_pos : 0 < r := by
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun p hp => by
      rw [dite_eq_left hp]; exact (hCp p hp).choose_spec.1
    exact lt_min (by positivity) (by positivity)
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (by linarith)
  have hr_le1 : r ≤ 1 := hr_lt.le.trans hr₀_le1
  have hφp_ex (p : E2) : ∃ ψ : 𝓢(E2, ℂ), HasCompactSupport ψ ∧ ∀ η, ψ η = φ η * χ (r⁻¹ • (η - p)) :=
    schwartz_mul_smooth φ hφc (fun η => χ (r⁻¹ • (η - p)))
      ((χ.smooth ⊤).comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹))
  choose φp hφp_supp hφp_eq using hφp_ex
  let φrest : 𝓢(E2, ℂ) := φ - ∑ p ∈ S, φp p
  have hφrest_apply (x : E2) : φrest x = φ x - ∑ p ∈ S, φ x * χ (r⁻¹ • (x - p)) := by
    dsimp only [φrest]
    rw [sub_apply]
    congr 1
    have hsum_ap : ∀ T : Finset E2, (∑ p ∈ T, φp p : 𝓢(E2, ℂ)) x = ∑ p ∈ T, φp p x := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
    rw [hsum_ap S]; exact Finset.sum_congr rfl fun p _ => hφp_eq p x
  have hφrest_supp : HasCompactSupport φrest :=
    HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun x hx => by
      refine subset_tsupport _ ?_
      intro h0; apply hx; rw [hφrest_apply x, h0]; simp
  have hφrest_miss : ∀ η ∈ tsupport φrest, ∀ m : Fin 2 → ℤ, η ≠ ζ + shift2 Λ m ∧ η ≠ -ζ + shift2 Λ m := by
    intro η hη m
    have hη_in : η ∈ tsupport φ := by
      have hsub : Function.support φrest ⊆ Function.support φ := by
        intro x hx; by_contra h0; apply hx
        rw [hφrest_apply x, Function.notMem_support.mp h0]; simp
      exact closure_mono hsub hη
    have hnot_in_S (hpS : η ∈ S) : False := by
      have hzero_nbhd : ∀ x ∈ Metric.ball η (r / 2), φrest x = 0 := by
        intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx
        rw [hφrest_apply x]
        rw [Finset.sum_eq_single η]
        · have h1 : χ (r⁻¹ • (x - η)) = 1 := hχ_one (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
            rw [inv_mul_le_iff₀ hr_pos]; linarith)
          rw [h1, mul_one, sub_self]
        · intro q hq hqne
          have hsep := hr₀_sep η hpS q hq hqne.symm
          have hgt : r < ‖x - q‖ := by
            have ht := dist_triangle η x q
            rw [dist_comm η x] at ht
            rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at ht
            rw [dist_eq_norm] at hsep
            linarith
          have h0 : χ (r⁻¹ • (x - q)) = 0 := by
            by_contra hne; have hm := hχ_tsupp (subset_tsupport _ hne)
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)] at hm
            have : ‖x - q‖ < r := by rwa [inv_mul_lt_iff₀ hr_pos, mul_one] at hm
            linarith
          rw [h0, mul_zero]
        · intro hnot; exact absurd hpS hnot
      have : η ∉ tsupport φrest := fun hη' => by
        obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.mp hη' (Metric.ball η (r / 2)) (Metric.ball_mem_nhds η (by positivity))
        exact hx2 (hzero_nbhd x hx1)
      exact this hη
    exact ⟨fun heq => hnot_in_S (hS_cov η hη_in m (Or.inl heq)),
      fun heq => hnot_in_S (hS_cov η hη_in m (Or.inr heq))⟩
  have hL_rest : latticeFourierEval b a φrest = 0 := (hspec φrest hφrest_supp hφrest_miss).tsum_eq
  have hL_sum_eq : latticeFourierEval b a φ = ∑ p ∈ S, latticeFourierEval b a (φp p) := by
    have hdecomp : φ = φrest + ∑ p ∈ S, φp p := (sub_add_cancel φ (∑ p ∈ S, φp p)).symm
    rw [hdecomp, latticeFourierEval_add hb hM, hL_rest, zero_add, latticeFourierEval_finset_sum hb hM S φp]
  rw [hL_sum_eq]
  have hbd_p (p : E2) (hp : p ∈ S) : ‖latticeFourierEval b a (φp p)‖ ≤ M * (hCp p hp).choose * (Clat * r) := by
    have hbound_n (n : Fin 2 → ℤ) :
        ‖a n * (𝓕 (φp p)) (shift2 b n)‖ ≤ M * (hCp p hp).choose * (r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) := by
      rw [norm_mul]
      have h1 := (hCp p hp).choose_spec.2 r hr_pos hr_le1 (φp p) (hφp_eq p) (shift2 b n)
      calc ‖a n‖ * ‖(𝓕 (φp p)) (shift2 b n)‖
          ≤ M * ((hCp p hp).choose * r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) :=
            mul_le_mul (hM n) h1 (norm_nonneg _) hM_nn
        _ = M * (hCp p hp).choose * (r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) := by ring
    obtain ⟨hsum_rhs, hbd_rhs⟩ := hClat r hr_pos hr_le1
    have hsum_norm : Summable (fun n : Fin 2 → ℤ => ‖a n * (𝓕 (φp p)) (shift2 b n)‖) :=
      (latticeFourierEval_summable hb hM (φp p)).norm
    have hle1 : ‖latticeFourierEval b a (φp p)‖ ≤ ∑' n : Fin 2 → ℤ, ‖a n * (𝓕 (φp p)) (shift2 b n)‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    have hle2 : (∑' n : Fin 2 → ℤ, ‖a n * (𝓕 (φp p)) (shift2 b n)‖) ≤
        ∑' n : Fin 2 → ℤ, M * (hCp p hp).choose * (r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) :=
      hsum_norm.tsum_le_tsum hbound_n (hsum_rhs.mul_left _)
    have heq3 : (∑' n : Fin 2 → ℤ, M * (hCp p hp).choose * (r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4))) =
        M * (hCp p hp).choose * ∑' n : Fin 2 → ℤ, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4) := tsum_mul_left
    have hle4 : M * (hCp p hp).choose * (∑' n : Fin 2 → ℤ, r ^ 3 / (1 + (r * ‖shift2 b n‖) ^ 4)) ≤
        M * (hCp p hp).choose * (Clat * r) :=
      mul_le_mul_of_nonneg_left hbd_rhs (mul_nonneg hM_nn (hCp p hp).choose_spec.1)
    linarith
  have hsum_le1 : ‖∑ p ∈ S, latticeFourierEval b a (φp p)‖ ≤ ∑ p ∈ S, ‖latticeFourierEval b a (φp p)‖ :=
    norm_sum_le S (fun p => latticeFourierEval b a (φp p))
  have hsum_le2 : (∑ p ∈ S, ‖latticeFourierEval b a (φp p)‖) ≤
      ∑ p ∈ S, (if hp : p ∈ S then (hCp p hp).choose else 0) * (M * (Clat * r)) :=
    Finset.sum_le_sum fun p hp => by rw [dite_eq_left hp]; linarith [hbd_p p hp]
  have hsum_eq3 : (∑ p ∈ S, (if hp : p ∈ S then (hCp p hp).choose else 0) * (M * (Clat * r))) =
      Cmax * (M * (Clat * r)) :=
    (Finset.sum_mul S (fun p => if hp : p ∈ S then (hCp p hp).choose else 0) (M * (Clat * r))).symm
  have hsum_le4 : Cmax * (M * (Clat * r)) ≤ ε := by
    have hr2 : r ≤ ε / (2 * (M * Cmax * Clat + 1)) := min_le_right _ _
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun p hp => by
      rw [dite_eq_left hp]; exact (hCp p hp).choose_spec.1
    have hmul : r * (2 * (M * Cmax * Clat + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hr2
    nlinarith
  linarith

/-- **Elementary two-point spectrum theorem (Section 5 & 7.2, zero distribution theory):**
a bounded sequence `a : (Fin 2 → ℤ) → ℂ` annihilating every smooth compactly supported test whose
support misses `{±ζ} + Λ` (where `2 • ζ ∉ Λ`) is a linear combination `A χ(n) + B conj(χ(n))`
where `χ(n) = exp(2πi ⟨ζ, shift2 b n⟩)`. -/
theorem modulated_spectrum_two_points
    {b : Fin 2 → E2} (hb : LinearIndependent ℝ b)
    {ζ : E2} (h2ζ : (2 : ℝ) • ζ ∉ Set.range (shift2 (dualBasis2 b)))
    {a : (Fin 2 → ℤ) → ℂ} (hbd : ∃ M : ℝ, ∀ n, ‖a n‖ ≤ M)
    (hspec : ∀ φ : 𝓢(E2, ℂ), HasCompactSupport φ →
      (∀ η ∈ tsupport φ, ∀ m : Fin 2 → ℤ,
        η ≠ ζ + shift2 (dualBasis2 b) m ∧ η ≠ -ζ + shift2 (dualBasis2 b) m) →
      HasSum (fun n : Fin 2 → ℤ => a n * (𝓕 φ) (shift2 b n)) 0) :
    ∃ A B : ℂ, ∀ n : Fin 2 → ℤ,
      a n = A * Complex.exp (2 * Real.pi * Complex.I * (⟪ζ, shift2 b n⟫_ℝ : ℂ)) +
            B * Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, shift2 b n⟫_ℝ : ℂ)) := by
  obtain ⟨M, hM⟩ := hbd
  let Λ := dualBasis2 b
  have hΛ_lin : LinearIndependent ℝ Λ := dualBasis2_linIndep hb
  have horder0 := modulated_two_points_order0 hb ⟨M, hM⟩ hspec
  let s_cov : ℝ := ‖Λ 0‖ + ‖Λ 1‖ + 1
  have hcov_s : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 Λ m‖ < s_cov := by
    intro η
    let TΛ := basisCLE2 hΛ_lin
    let α := TΛ.symm η
    let m : Fin 2 → ℤ := ![⌊α 0⌋, ⌊α 1⌋]
    refine ⟨m, ?_⟩
    have hdiff : η - shift2 Λ m = (α 0 - (⌊α 0⌋ : ℝ)) • Λ 0 + (α 1 - (⌊α 1⌋ : ℝ)) • Λ 1 := by
      have h1 : TΛ α = η := TΛ.apply_symm_apply η
      rw [← h1]; change (α 0 • Λ 0 + α 1 • Λ 1) - ((⌊α 0⌋ : ℝ) • Λ 0 + (⌊α 1⌋ : ℝ) • Λ 1) = _; module
    rw [hdiff]
    have h0 : 0 ≤ α 0 - (⌊α 0⌋ : ℝ) ∧ α 0 - (⌊α 0⌋ : ℝ) < 1 := ⟨Int.fract_nonneg (α 0), Int.fract_lt_one (α 0)⟩
    have h1 : 0 ≤ α 1 - (⌊α 1⌋ : ℝ) ∧ α 1 - (⌊α 1⌋ : ℝ) < 1 := ⟨Int.fract_nonneg (α 1), Int.fract_lt_one (α 1)⟩
    calc ‖(α 0 - (⌊α 0⌋ : ℝ)) • Λ 0 + (α 1 - (⌊α 1⌋ : ℝ)) • Λ 1‖
        ≤ ‖(α 0 - (⌊α 0⌋ : ℝ)) • Λ 0‖ + ‖(α 1 - (⌊α 1⌋ : ℝ)) • Λ 1‖ := norm_add_le _ _
      _ = (α 0 - (⌊α 0⌋ : ℝ)) * ‖Λ 0‖ + (α 1 - (⌊α 1⌋ : ℝ)) * ‖Λ 1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.1, Real.norm_of_nonneg h1.1]
      _ < s_cov := by dsimp only [s_cov]; nlinarith [norm_nonneg (Λ 0), norm_nonneg (Λ 1)]
  obtain ⟨g, hgc, hgs, _, _, hFg⟩ := cardinal_test_2d_general hb (by dsimp only [s_cov]; positivity) hcov_s
  obtain ⟨Gg, hGg⟩ := exists_finset_cover_pm_shift2 hΛ_lin ζ s_cov
  let Splus : Finset E2 := Gg.image fun m => ζ + shift2 Λ m
  let Sminus : Finset E2 := Gg.image fun m => -ζ + shift2 Λ m
  have hdisj : Disjoint Splus Sminus := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨m₂, _, heq⟩ := Finset.mem_image.mp hp2
    apply h2ζ
    refine ⟨m₂ - m₁, ?_⟩
    have h1 : (2 : ℝ) • ζ = shift2 Λ m₂ - shift2 Λ m₁ := by
      have : ζ + shift2 Λ m₁ = -ζ + shift2 Λ m₂ := heq.symm
      have : ζ + ζ = shift2 Λ m₂ - shift2 Λ m₁ := by
        calc ζ + ζ = (ζ + shift2 Λ m₁) - (-ζ + shift2 Λ m₂) + (shift2 Λ m₂ - shift2 Λ m₁) := by abel
          _ = shift2 Λ m₂ - shift2 Λ m₁ := by rw [this, sub_self, zero_add]
      rw [two_smul]; exact this
    rw [h1]; simp [shift2]; module
  obtain ⟨gPlus, gMinus, hgPlus_supp, hgMinus_supp, hg_on_plus, hg_on_minus, hg_on_zero⟩ :=
    exists_smooth_cutoff_on_disjoint_finsets Splus Sminus hdisj g hgc
  refine ⟨latticeFourierEval b a gPlus, latticeFourierEval b a gMinus, fun n => ?_⟩
  let χn : ℂ := Complex.exp (2 * Real.pi * Complex.I * (⟪ζ, shift2 b n⟫_ℝ : ℂ))
  let χn' : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, shift2 b n⟫_ℝ : ℂ))
  let exp_fn : E2 → ℂ := fun η => Complex.exp (2 * Real.pi * Complex.I * (⟪η, shift2 b n⟫_ℝ : ℂ))
  have hexp_sm : ContDiff ℝ (⊤ : ℕ∞) exp_fn :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)))
  obtain ⟨gn, hgn_supp, hgn_eq⟩ := schwartz_mul_smooth g hgc exp_fn hexp_sm
  have hL_gn : latticeFourierEval b a gn = a n := by
    have hFgn (k : Fin 2 → ℤ) : (𝓕 gn) (shift2 b k) = if k = n then 1 else 0 := by
      have h1 : (𝓕 gn) (shift2 b k) = (𝓕 g) (shift2 b (k - n)) := by
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
        congr 1; funext η
        rw [hgn_eq η]
        change Real.fourierChar (-⟪η, shift2 b k⟫_ℝ) • (g η * Complex.exp (2 * Real.pi * Complex.I * (⟪η, shift2 b n⟫_ℝ : ℂ))) =
          Real.fourierChar (-⟪η, shift2 b (k - n)⟫_ℝ) • g η
        rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
          Real.fourierChar_apply, Real.fourierChar_apply, mul_comm (g η), ← mul_assoc, ← Complex.exp_add]
        congr 2
        have hdiff : shift2 b (k - n) = shift2 b k - shift2 b n := by simp [shift2]; module
        rw [hdiff, inner_sub_right]; push_cast; ring
      rw [h1, hFg (k - n)]
      by_cases hkn : k = n
      · subst hkn; simp
      · have hne : k - n ≠ 0 := sub_ne_zero.mpr hkn
        simp [hkn, hne]
    dsimp only [latticeFourierEval]; simp_rw [hFgn]
    rw [tsum_eq_single n]
    · simp
    · intro k hk; simp [hk]
  let φn : 𝓢(E2, ℂ) := gn - χn • gPlus - χn' • gMinus
  have hφn_apply (η : E2) : φn η = g η * exp_fn η - χn * gPlus η - χn' * gMinus η := by
    dsimp only [φn]
    rw [sub_apply, sub_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, hgn_eq]
  have hφn_supp : HasCompactSupport φn :=
    HasCompactSupport.of_support_subset_isCompact hgc.isCompact fun η hη => by
      refine subset_tsupport _ ?_
      intro h0; apply hη
      rcases hg_on_zero η h0 with ⟨h1, h2⟩
      rw [hφn_apply, h0, h1, h2]; ring
  have hφn_van (m : Fin 2 → ℤ) : φn (ζ + shift2 Λ m) = 0 ∧ φn (-ζ + shift2 Λ m) = 0 := by
    have hexp_Λ : Complex.exp (2 * Real.pi * Complex.I * (⟪shift2 Λ m, shift2 b n⟫_ℝ : ℂ)) = 1 := by
      have hint_k : ⟪shift2 Λ m, shift2 b n⟫_ℝ = ((n 0 * m 0 + n 1 * m 1 : ℤ) : ℝ) := by
        rw [real_inner_comm]; exact shift2_inner_dual hb n m
      rw [hint_k, Complex.ofReal_intCast]
      have harg : (2 * Real.pi * Complex.I * ((n 0 * m 0 + n 1 * m 1 : ℤ) : ℂ)) =
          (((n 0 * m 0 + n 1 * m 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by ring
      rw [harg, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
    constructor
    · by_cases hg0 : g (ζ + shift2 Λ m) = 0
      · rcases hg_on_zero _ hg0 with ⟨h1, h2⟩
        rw [hφn_apply, hg0, h1, h2]; ring
      · have hp_lt : ‖ζ + shift2 Λ m‖ < s_cov := by simpa [Metric.mem_ball, dist_zero_right] using hgs (subset_tsupport _ hg0)
        have hpP : ζ + shift2 Λ m ∈ Splus := Finset.mem_image_of_mem _ (hGg _ m hp_lt.le (Or.inl rfl))
        rcases hg_on_plus _ hpP with ⟨h1, h2⟩
        rw [hφn_apply, h1, h2]
        dsimp only [exp_fn, χn]
        rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add, hexp_Λ, mul_one]; ring
    · by_cases hg0 : g (-ζ + shift2 Λ m) = 0
      · rcases hg_on_zero _ hg0 with ⟨h1, h2⟩
        rw [hφn_apply, hg0, h1, h2]; ring
      · have hp_lt : ‖-ζ + shift2 Λ m‖ < s_cov := by simpa [Metric.mem_ball, dist_zero_right] using hgs (subset_tsupport _ hg0)
        have hpM : -ζ + shift2 Λ m ∈ Sminus := Finset.mem_image_of_mem _ (hGg _ m hp_lt.le (Or.inr rfl))
        rcases hg_on_minus _ hpM with ⟨h1, h2⟩
        rw [hφn_apply, h1, h2]
        dsimp only [exp_fn, χn']
        rw [inner_add_left, inner_neg_left, Complex.ofReal_add, Complex.ofReal_neg, mul_add,
          Complex.exp_add, hexp_Λ, mul_one]
        have harg : 2 * Real.pi * Complex.I * -(⟪ζ, shift2 b n⟫_ℝ : ℂ) =
            -2 * Real.pi * Complex.I * (⟪ζ, shift2 b n⟫_ℝ : ℂ) := by ring
        rw [harg]; ring
  have h0 : latticeFourierEval b a φn = 0 := horder0 φn hφn_supp hφn_van
  dsimp only [φn] at h0
  rw [latticeFourierEval_sub hb hM, latticeFourierEval_sub hb hM, hL_gn,
    latticeFourierEval_smul, latticeFourierEval_smul] at h0
  linear_combination h0

end PlanarProj
