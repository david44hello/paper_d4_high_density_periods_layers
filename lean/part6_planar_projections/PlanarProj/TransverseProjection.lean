-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.PlanarSaturation

/-!
# Section 3: Transverse Projection and Reduction to Triangular Lattice Cosets

Constructs the horizontally averaged transverse atomic measure `ν` on `N` with `UnitGap (1/2)`,
and reduces both Case 1 (sparse transverse support) and Case 2 (parallel planar Bravais layers of
covolume ≤ √3) to a translated vague limit `X_∞` whose transverse projection lies in a triangular
lattice `P` of minimum `2 / √3` passing through `0`.
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology Classical

/-! ### Shared 4D Product Test and Horizontal Averaging Engine -/

/-- Measure-preserving identification `E2 × E2 ≃ᵐ E4` via `combine2`. -/
private def e4ProdEquiv : E2 × E2 ≃ᵐ E4 :=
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

private theorem measurePreserving_e4ProdEquiv :
    MeasurePreserving e4ProdEquiv volume volume := by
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
  have h1 : MeasurePreserving (WithLp.toLp 2 : E2 × E2 → WithLp 2 (E2 × E2)) volume volume :=
    WithLp.volume_preserving_toLp E2 E2
  have h2 : MeasurePreserving L volume volume := L.measurePreserving
  exact h2.comp h1

/-- Product of two compactly supported 2D Schwartz functions as a 4D Schwartz function,
whose 4D Fourier transform factors as `(𝓕 ψ) (projX z) * (𝓕 g) (projY z)`. -/
private theorem prodSchwartz4 (ψ g : 𝓢(E2, ℂ))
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
  have hmp := measurePreserving_e4ProdEquiv
  rw [← hmp.integral_comp' (g := fun w : E4 => Real.fourierChar (-⟪w, z⟫_ℝ) • F w)]
  have hrew : (fun p : E2 × E2 => Real.fourierChar (-⟪e4ProdEquiv p, z⟫_ℝ) • F (e4ProdEquiv p)) =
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

/-- Horizontal fiber of `X` at a transverse point `y : E2`. -/
private def fiberAt (X : Config) (y : E2) : Config2 where
  Site := {i : X.Site // projY (X.pos i) = y}
  pos i := projX (X.pos i.val)
  finite r := by
    refine ((X.finite (r + ‖y‖ + 1)).preimage Subtype.val_injective.injOn).subset fun i hi => ?_
    change ‖projX (X.pos i.val)‖ < r at hi
    change ‖X.pos i.val‖ < r + ‖y‖ + 1
    have hsq : ‖X.pos i.val‖ ^ 2 = ‖projX (X.pos i.val)‖ ^ 2 + ‖projY (X.pos i.val)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, projX, projY, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
    rw [i.property] at hsq
    have hle : ‖X.pos i.val‖ ≤ ‖projX (X.pos i.val)‖ + ‖y‖ := by
      nlinarith [norm_nonneg (X.pos i.val), norm_nonneg (projX (X.pos i.val)), norm_nonneg y]
    linarith

private theorem volume_ball_e2' (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    have : (((2 : ℕ) : ℝ) / 2 + 1) = (1 : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, one_mul]
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private theorem sum_biUnion_le_of_nonneg' {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- Elementary 5-line volume bound for the number of sites of a translation-bounded planar
configuration in an annulus `R₁ ≤ ‖pos l‖ < R₂`: at most `4 * M * ((R₂ + 1)² - (R₁ - 1)²)`. -/
private theorem annulus_card_le {C : Config2} {M : ℕ}
    (hM : ∀ u : E2, ((C.translate u).window 1).card ≤ M)
    {R₁ R₂ : ℝ} (h1 : 1 ≤ R₁) (h12 : R₁ ≤ R₂) :
    (((C.window R₂ \ C.window R₁).card : ℝ)) ≤
      4 * (M : ℝ) * ((R₂ + 1) ^ 2 - (R₁ - 1) ^ 2) := by
  let A : Finset C.Site := C.window R₂ \ C.window R₁
  let Ω : Set E2 := Metric.ball (0 : E2) (R₂ + 1) \ Metric.ball (0 : E2) (R₁ - 1)
  have hΩ_meas : MeasurableSet Ω := Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hΩ_vol : volume Ω = ENNReal.ofReal (Real.pi * ((R₂ + 1) ^ 2 - (R₁ - 1) ^ 2)) := by
    have hsub : Metric.ball (0 : E2) (R₁ - 1) ⊆ Metric.ball (0 : E2) (R₂ + 1) :=
      Metric.ball_subset_ball (by linarith)
    rw [MeasureTheory.measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet
      (by rw [volume_ball_e2' 0 (by linarith)]; exact ENNReal.ofReal_ne_top),
      volume_ball_e2' 0 (by linarith), volume_ball_e2' 0 (by linarith),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; ring
  have hball_sub (l : C.Site) (hl : l ∈ A) : Metric.ball (C.pos l) (1 / 2) ⊆ Ω := by
    rcases Finset.mem_sdiff.mp hl with ⟨h2, h1'⟩
    have hlt2 : ‖C.pos l‖ < R₂ := Config2.mem_window.mp h2
    have hge1 : R₁ ≤ ‖C.pos l‖ := le_of_not_gt fun h => h1' (Config2.mem_window.mpr h)
    intro z hz; rw [Metric.mem_ball, dist_eq_norm] at hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - C.pos l) + C.pos l‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - C.pos l‖ + ‖C.pos l‖ := norm_add_le _ _
        _ < R₂ + 1 := by linarith
    · rw [Metric.mem_ball, dist_zero_right]; push Not
      have htri : ‖C.pos l‖ ≤ ‖z - C.pos l‖ + ‖z‖ := by
        calc ‖C.pos l‖ = ‖-(z - C.pos l) + z‖ := by abel_nf
          _ ≤ ‖-(z - C.pos l)‖ + ‖z‖ := norm_add_le _ _
          _ = ‖z - C.pos l‖ + ‖z‖ := by rw [norm_neg]
      linarith
  have hint_ind (l : C.Site) : IntegrableOn ((Metric.ball (C.pos l) (1 / 2)).indicator (fun _ => (1 : ℝ))) Ω volume :=
    (integrableOn_const (by rw [hΩ_vol]; exact ENNReal.ofReal_lt_top.ne)).indicator Metric.isOpen_ball.measurableSet
  have hlhs : (A.card : ℝ) * (Real.pi / 4) =
      ∫ z in Ω, ∑ l ∈ A, (Metric.ball (C.pos l) (1 / 2)).indicator (fun _ => (1 : ℝ)) z := by
    rw [MeasureTheory.integral_finsetSum _ fun l _ => hint_ind l]
    have hterm (l : C.Site) (hl : l ∈ A) :
        (∫ z in Ω, (Metric.ball (C.pos l) (1 / 2)).indicator (fun _ => (1 : ℝ)) z) = Real.pi / 4 := by
      rw [MeasureTheory.setIntegral_indicator Metric.isOpen_ball.measurableSet,
        Set.inter_eq_right.mpr (hball_sub l hl), MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, volume_ball_e2' _ (by norm_num), ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hrhs : (∫ z in Ω, ∑ l ∈ A, (Metric.ball (C.pos l) (1 / 2)).indicator (fun _ => (1 : ℝ)) z) ≤
      (M : ℝ) * (Real.pi * ((R₂ + 1) ^ 2 - (R₁ - 1) ^ 2)) := by
    have hconst : (∫ _z in Ω, (M : ℝ)) = (M : ℝ) * (Real.pi * ((R₂ + 1) ^ 2 - (R₁ - 1) ^ 2)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hΩ_vol,
        ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (by nlinarith)), mul_comm]
    rw [← hconst]
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrable_finsetSum _ fun l _ => hint_ind l)
      (integrableOn_const (by rw [hΩ_vol]; exact ENNReal.ofReal_lt_top.ne)) hΩ_meas fun z _ => ?_
    have hsub_z : A.filter (fun l => z ∈ Metric.ball (C.pos l) (1 / 2)) ⊆ (C.translate (-z)).window 1 := by
      intro l hl
      have hz : dist z (C.pos l) < 1 / 2 := Metric.mem_ball.mp (Finset.mem_filter.mp hl).2
      refine Config2.mem_window.mpr ?_
      change ‖C.pos l + -z‖ < 1
      rw [← sub_eq_add_neg, norm_sub_rev, ← dist_eq_norm]; linarith
    have hsum_eq : (∑ l ∈ A, (Metric.ball (C.pos l) (1 / 2)).indicator (fun _ => (1 : ℝ)) z) =
        ((A.filter (fun l => z ∈ Metric.ball (C.pos l) (1 / 2))).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Set.indicator]
    rw [hsum_eq]
    exact_mod_cast (Finset.card_le_card hsub_z).trans (hM (-z))
  have hcomb : (A.card : ℝ) * (Real.pi / 4) ≤ (M : ℝ) * (Real.pi * ((R₂ + 1) ^ 2 - (R₁ - 1) ^ 2)) :=
    hlhs.trans_le hrhs
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Horizontal-averaging identity on a finite disk `B_R(0)`: integrating `X.UnitGap` on `F = ψ ⊗ g`
over horizontal shifts `x ∈ B_R(0)` yields `∑'_j wψ(j) (𝓕 g)(N₀.pos j) = (1/2) g 0`. -/
private theorem transverse_avg_smoothed_identity
    {X : Config} {N₀ : Config2}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hinjN : Function.Injective N₀.pos)
    (hproj : ∀ i : X.Site, ∃ j : N₀.Site, projY (X.pos i) = N₀.pos j)
    {ψ g : 𝓢(E2, ℂ)} {F : 𝓢(E4, ℂ)}
    (hFc : HasCompactSupport F) (hFs : tsupport F ⊆ Metric.ball (0 : E4) 1)
    (hF_eq : ∀ z : E4, F z = ψ (projX z) * g (projY z))
    (hFF_eq : ∀ z : E4, (𝓕 F) z = (𝓕 ψ) (projX z) * (𝓕 g) (projY z))
    (hψ0 : ψ 0 = 1) (hψF : ∀ u : E2, ((𝓕 ψ) u).im = 0 ∧ 0 ≤ ((𝓕 ψ) u).re)
    {R : ℝ} (hR : 0 < R) :
    HasSum
      (fun j : N₀.Site =>
        (((∑' l : (fiberAt X (N₀.pos j)).Site,
            ∫ x in Metric.ball (0 : E2) R, ((𝓕 ψ) ((fiberAt X (N₀.pos j)).pos l - x)).re) /
            (Real.pi * R ^ 2) : ℝ) : ℂ) * (𝓕 g) (N₀.pos j))
      ((1 / 2 : ℂ) * g 0) := by
  -- Step 1: Uniform summable majorant `M_i` on `X.Site` for `‖(𝓕 F)(X.pos i - combine2 x 0)‖` (`x ∈ B_R(0)`)!
  obtain ⟨MX, hMX⟩ := hbX
  obtain ⟨C0, hC0⟩ := (𝓕 F).decay' 0 0
  obtain ⟨C6, hC6⟩ := (𝓕 F).decay' 6 0
  let CF : ℝ := max 0 (C0 + C6)
  have hCF_nn : 0 ≤ CF := le_max_left 0 _
  have hFF_dec (z : E4) : ‖(𝓕 F) z‖ ≤ CF / (1 + ‖z‖ ^ 6) := by
    have h0 : ‖(𝓕 F) z‖ ≤ C0 := by have := hC0 z; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
    have h6 : ‖z‖ ^ 6 * ‖(𝓕 F) z‖ ≤ C6 := by have := hC6 z; rw [norm_iteratedFDeriv_zero] at this; exact this
    rw [le_div_iff₀ (by positivity)]
    exact (by linarith : ‖(𝓕 F) z‖ * (1 + ‖z‖ ^ 6) ≤ C0 + C6).trans (le_max_right 0 _)
  let Cdom : ℝ := 64 * CF * (1 + R) ^ 6
  have hCdom_nn : 0 ≤ Cdom := by dsimp only [Cdom]; positivity
  let Mfn (i : X.Site) : ℝ := Cdom / (1 + ‖X.pos i‖ ^ 6)
  have hMfn_dom (i : X.Site) (x : E2) (hx : x ∈ Metric.ball (0 : E2) R) :
      ‖(𝓕 F) (X.pos i - combine2 x 0)‖ ≤ Mfn i := by
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hc2 : ‖combine2 x 0‖ = ‖x‖ := by
      have hsq : ‖combine2 x 0‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Fin.sum_univ_two, combine2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg (combine2 x 0), norm_nonneg x]
    have htri : ‖X.pos i‖ ≤ ‖X.pos i - combine2 x 0‖ + R := by
      have h1 : ‖X.pos i‖ ≤ ‖X.pos i - combine2 x 0‖ + ‖combine2 x 0‖ :=
        calc ‖X.pos i‖ = ‖(X.pos i - combine2 x 0) + combine2 x 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖X.pos i - combine2 x 0‖ + ‖combine2 x 0‖ := norm_add_le _ _
      linarith
    have h1a : 1 + ‖X.pos i‖ ≤ (1 + R) * (1 + ‖X.pos i - combine2 x 0‖) := by
      nlinarith [norm_nonneg (X.pos i - combine2 x 0)]
    have hpow6 : 1 + ‖X.pos i‖ ^ 6 ≤ 64 * (1 + R) ^ 6 * (1 + ‖X.pos i - combine2 x 0‖ ^ 6) := by
      have hu : 0 ≤ ‖X.pos i - combine2 x 0‖ := norm_nonneg _
      have h1 : 1 + ‖X.pos i‖ ^ 6 ≤ (1 + ‖X.pos i‖) ^ 6 := by
        have hv := norm_nonneg (X.pos i)
        have : (1 + ‖X.pos i‖) ^ 6 - (1 + ‖X.pos i‖ ^ 6) =
            6 * ‖X.pos i‖ + 15 * ‖X.pos i‖ ^ 2 + 20 * ‖X.pos i‖ ^ 3 + 15 * ‖X.pos i‖ ^ 4 + 6 * ‖X.pos i‖ ^ 5 := by ring
        nlinarith [pow_nonneg hv 2, pow_nonneg hv 3, pow_nonneg hv 4, pow_nonneg hv 5]
      have h2 : (1 + ‖X.pos i‖) ^ 6 ≤ (1 + R) ^ 6 * (1 + ‖X.pos i - combine2 x 0‖) ^ 6 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1a 6
      have h3 : (1 + ‖X.pos i - combine2 x 0‖) ^ 6 ≤ 64 * (1 + ‖X.pos i - combine2 x 0‖ ^ 6) := by
        by_cases hle1 : ‖X.pos i - combine2 x 0‖ ≤ 1
        · have : (1 + ‖X.pos i - combine2 x 0‖) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
          nlinarith [pow_nonneg hu 6]
        · push Not at hle1
          have : (1 + ‖X.pos i - combine2 x 0‖) ^ 6 ≤ (2 * ‖X.pos i - combine2 x 0‖) ^ 6 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 6
          rw [mul_pow] at this; norm_num at this; nlinarith
      nlinarith [pow_nonneg (show 0 ≤ 1 + R by linarith) 6]
    refine (hFF_dec _).trans ?_
    dsimp only [Mfn, Cdom]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hpow6 hCF_nn
    linarith
  have hsum_M : Summable Mfn := by
    have hsum_nat : Summable (fun m : ℕ => ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) := by
      have h1 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
        (h1.add (summable_of_ne_finset_zero (s := {0}) (f := fun m : ℕ => if m = 0 then (1 : ℝ) else 0)
          fun m hm => ite_eq_right (fun h => hm (Finset.mem_singleton.mpr h))))
      by_cases hm : m = 0
      · simp [hm]
      · simp only [ite_eq_right hm, add_zero]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hm)) (by linarith)
    refine summable_of_sum_le (fun _ => by dsimp only [Mfn]; positivity)
      (c := 52000 * Cdom * ((MX : ℝ) + 1) * ∑' m : ℕ, ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) fun Ffin => ?_
    let K : ℕ := Ffin.sup (fun i => Nat.floor ‖X.pos i‖) + 1
    let shell (m : ℕ) : Finset X.Site := (X.window ((m + 1 : ℕ) : ℝ)).filter fun i => (m : ℝ) ≤ ‖X.pos i‖
    have hFsub : Ffin ⊆ (Finset.range K).biUnion shell := by
      intro i hi
      refine Finset.mem_biUnion.mpr ⟨Nat.floor ‖X.pos i‖, Finset.mem_range.mpr (by
        have := Finset.le_sup (f := fun i => Nat.floor ‖X.pos i‖) hi; omega),
        Finset.mem_filter.mpr ⟨Config.mem_window.mpr (by push_cast; exact Nat.lt_floor_add_one _),
          Nat.floor_le (norm_nonneg _)⟩⟩
    have hsh_le (m : ℕ) : (∑ i ∈ shell m, Mfn i) ≤ 52000 * Cdom * ((MX : ℝ) + 1) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
      have hpoly : ((X.window ((m + 1 : ℕ) : ℝ)).card : ℝ) ≤ (256 * ((MX : ℝ) + 1)) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 4 :=
        Config.TranslationBounded.poly_window_explicit (X := X) (N := MX) hMX (m + 1)
      calc (∑ i ∈ shell m, Mfn i)
          ≤ ∑ _i ∈ shell m, Cdom / (1 + (m : ℝ) ^ 6) := Finset.sum_le_sum fun i hi =>
            div_le_div_of_nonneg_left hCdom_nn (by positivity)
              (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg m) (Finset.mem_filter.mp hi).2 6])
        _ = ((shell m).card : ℝ) * (Cdom / (1 + (m : ℝ) ^ 6)) := by simp
        _ ≤ ((X.window ((m + 1 : ℕ) : ℝ)).card : ℝ) * (Cdom / (1 + (m : ℝ) ^ 6)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
        _ ≤ ((256 * ((MX : ℝ) + 1)) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 4) * (Cdom / (1 + (m : ℝ) ^ 6)) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ ≤ 52000 * Cdom * ((MX : ℝ) + 1) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
            have hrat : 256 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 4 / (1 + (m : ℝ) ^ 6) ≤ 52000 * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
              rw [div_le_iff₀ (by positivity), mul_assoc, mul_comm _ (1 + (m : ℝ) ^ 6),
                ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
              push_cast
              have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              have hpow (p : ℕ) (hp : p ≤ 6) : (m : ℝ) ^ p ≤ 1 + (m : ℝ) ^ 6 := by
                by_cases h1 : (m : ℝ) ≤ 1
                · linarith [pow_le_one₀ hm_nn h1 (n := p), pow_nonneg hm_nn 6]
                · push Not at h1; linarith [pow_le_pow_right₀ h1.le hp]
              have h1 := hpow 1 (by omega); have h2 := hpow 2 (by omega); have h3 := hpow 3 (by omega)
              have h4 := hpow 4 (by omega); have h5 := hpow 5 (by omega); have h6 := hpow 6 (by omega)
              simp only [pow_one] at h1
              have hexp : (1 + ((m : ℝ) + 1)) ^ 4 * (1 + (m : ℝ) ^ 2) =
                  (m : ℝ) ^ 6 + 8 * (m : ℝ) ^ 5 + 25 * (m : ℝ) ^ 4 + 40 * (m : ℝ) ^ 3 +
                    40 * (m : ℝ) ^ 2 + 32 * (m : ℝ) + 16 := by ring
              nlinarith
            have hrew : ((256 * ((MX : ℝ) + 1)) * (1 + ((m + 1 : ℕ) : ℝ)) ^ 4) * (Cdom / (1 + (m : ℝ) ^ 6)) =
                (Cdom * ((MX : ℝ) + 1)) * (256 * (1 + ((m + 1 : ℕ) : ℝ)) ^ 4 / (1 + (m : ℝ) ^ 6)) := by ring
            rw [hrew]
            have := mul_le_mul_of_nonneg_left hrat (mul_nonneg hCdom_nn (by positivity : (0 : ℝ) ≤ (MX : ℝ) + 1))
            linarith
    calc (∑ i ∈ Ffin, Mfn i)
        ≤ ∑ i ∈ (Finset.range K).biUnion shell, Mfn i :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by dsimp only [Mfn]; positivity
      _ ≤ ∑ m ∈ Finset.range K, ∑ i ∈ shell m, Mfn i :=
          sum_biUnion_le_of_nonneg' fun _ => by dsimp only [Mfn]; positivity
      _ ≤ ∑ m ∈ Finset.range K, 52000 * Cdom * ((MX : ℝ) + 1) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun m _ => hsh_le m
      _ ≤ ∑' m : ℕ, 52000 * Cdom * ((MX : ℝ) + 1) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ :=
          (hsum_nat.mul_left _).sum_le_tsum _ fun _ _ => by positivity
      _ = 52000 * Cdom * ((MX : ℝ) + 1) * ∑' m : ℕ, ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := tsum_mul_left
  -- Step 2: Integrate `X.UnitGap` over `x ∈ B_R(0)` via dominated convergence on `X.window m`!
  let Iterm (i : X.Site) : ℂ := ∫ x in Metric.ball (0 : E2) R, (𝓕 F) (X.pos i - combine2 x 0)
  have hint_i (i : X.Site) : IntegrableOn (fun x : E2 => (𝓕 F) (X.pos i - combine2 x 0)) (Metric.ball (0 : E2) R) volume := by
    have hc : Continuous (fun x : E2 => (𝓕 F) (X.pos i - combine2 x 0)) := by
      have hc2 : Continuous (fun x : E2 => combine2 x 0) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
          fin_cases j
          · exact PiLp.continuous_apply 2 _ 0
          · exact PiLp.continuous_apply 2 _ 1
          · exact continuous_const
          · exact continuous_const)
      exact (𝓕 F).continuous.comp (continuous_const.sub hc2)
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E2) R)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_ball_e2' 0 hR.le]; exact ENNReal.ofReal_lt_top⟩
  have hIterm_bd (i : X.Site) : ‖Iterm i‖ ≤ (Real.pi * R ^ 2) * Mfn i := by
    have h1 := MeasureTheory.norm_integral_le_of_norm_le_const (μ := volume.restrict (Metric.ball (0 : E2) R))
      (C := Mfn i) (f := fun x : E2 => (𝓕 F) (X.pos i - combine2 x 0))
      ((MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
        (Eventually.of_forall fun x hx => hMfn_dom i x hx))
    rw [Measure.real, Measure.restrict_apply_univ, volume_ball_e2' 0 hR.le,
      ENNReal.toReal_ofReal (by positivity), mul_comm] at h1
    exact h1
  have hsum_Iterm : Summable Iterm :=
    Summable.of_norm_bounded (g := fun i => (Real.pi * R ^ 2) * Mfn i) (hsum_M.mul_left _) hIterm_bd
  have hwin_lim (a : X.Site → ℂ) (ha : Summable a) :
      Tendsto (fun m : ℕ => ∑ i ∈ X.window (m : ℝ), a i) atTop (𝓝 (∑' i : X.Site, a i)) := by
    have hhs := ha.hasSum
    rw [HasSum, SummationFilter.unconditional_filter] at hhs
    refine hhs.comp ?_
    rw [Filter.tendsto_atTop]
    intro S
    refine Filter.eventually_atTop.mpr ⟨S.sup (fun i => Nat.floor ‖X.pos i‖) + 1, fun m hm i hi => Config.mem_window.mpr ?_⟩
    have hle : Nat.floor ‖X.pos i‖ + 1 ≤ m := by
      have := Finset.le_sup (f := fun i => Nat.floor ‖X.pos i‖) hi; omega
    have hlt : ‖X.pos i‖ < ((Nat.floor ‖X.pos i‖ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    exact hlt.trans_le (by exact_mod_cast hle)
  have hsum_Iterm_eq : HasSum Iterm (((Real.pi * R ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * g 0)) := by
    have h1 := hwin_lim Iterm hsum_Iterm
    have h2 : Tendsto (fun m : ℕ => ∫ x in Metric.ball (0 : E2) R, ∑ i ∈ X.window (m : ℝ), (𝓕 F) (X.pos i - combine2 x 0))
        atTop (𝓝 (∫ _x in Metric.ball (0 : E2) R, ((1 / 2 : ℂ) * g 0))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => ∑' i : X.Site, Mfn i) ?_ ?_ ?_ ?_
      · intro m
        exact (MeasureTheory.integrable_finsetSum _ fun i _ => hint_i i).aestronglyMeasurable
      · exact integrableOn_const (by rw [volume_ball_e2' 0 hR.le]; exact ENNReal.ofReal_lt_top.ne)
      · intro m
        exact (MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
          (Eventually.of_forall fun x hx => (norm_sum_le _ _).trans
            ((Finset.sum_le_sum fun i _ => hMfn_dom i x hx).trans
              (hsum_M.sum_le_tsum _ fun _ _ => by dsimp only [Mfn]; positivity)))
      · refine (MeasureTheory.ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (Eventually.of_forall fun x _ => ?_)
        have hgx := (hgX.translate (-combine2 x 0)) F hFc hFs
        have hF0 : F 0 = g 0 := by
          have h0X : projX (0 : E4) = 0 := by ext j; fin_cases j <;> simp [projX]
          have h0Y : projY (0 : E4) = 0 := by ext j; fin_cases j <;> simp [projY]
          rw [hF_eq 0, h0X, h0Y, hψ0, one_mul]
        rw [hF0] at hgx
        have hgx' : HasSum (fun i : X.Site => (𝓕 F) (X.pos i - combine2 x 0)) ((1 / 2 : ℂ) * g 0) :=
          hgx.congr_fun fun i => by simp [Config.translate, sub_eq_add_neg]
        have := hwin_lim _ hgx'.summable
        rwa [hgx'.tsum_eq] at this
    have h2' : Tendsto (fun m : ℕ => ∑ i ∈ X.window (m : ℝ), Iterm i) atTop
        (𝓝 (((Real.pi * R ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * g 0))) := by
      have hrhs : (∫ _x in Metric.ball (0 : E2) R, ((1 / 2 : ℂ) * g 0)) =
          ((Real.pi * R ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * g 0) := by
        rw [MeasureTheory.setIntegral_const, Measure.real, volume_ball_e2' 0 hR.le,
          ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
      rw [hrhs] at h2
      exact h2.congr fun m => MeasureTheory.integral_finsetSum _ fun i _ => hint_i i
    have heq := tendsto_nhds_unique h1 h2'
    rw [← heq]; exact hsum_Iterm.hasSum
  -- Step 3: Reindex `X.Site` by fibers `Σ j : N₀.Site, (fiberAt X (N₀.pos j)).Site` and divide by `π R²`!
  let e_fib : (Σ j : N₀.Site, (fiberAt X (N₀.pos j)).Site) ≃ X.Site :=
    { toFun := fun p => p.2.val
      invFun := fun i => ⟨(hproj i).choose, ⟨i, (hproj i).choose_spec⟩⟩
      left_inv := fun ⟨j, ⟨i, hi⟩⟩ => by
        have hj : (hproj i).choose = j := hinjN ((hproj i).choose_spec.symm.trans hi)
        cases hj; rfl
      right_inv := fun _ => rfl }
  have hsum_sig : HasSum (fun p : Σ j : N₀.Site, (fiberAt X (N₀.pos j)).Site => Iterm (e_fib p))
      (((Real.pi * R ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * g 0)) :=
    (Equiv.hasSum_iff e_fib).mpr hsum_Iterm_eq
  have hsum_j : HasSum (fun j : N₀.Site => ∑' l : (fiberAt X (N₀.pos j)).Site, Iterm l.val)
      (((Real.pi * R ^ 2 : ℝ) : ℂ) * ((1 / 2 : ℂ) * g 0)) :=
    hsum_sig.sigma fun j => (hsum_Iterm.comp_injective Subtype.val_injective).hasSum
  have hterm_j (j : N₀.Site) :
      (∑' l : (fiberAt X (N₀.pos j)).Site, Iterm l.val) =
      ((∑' l : (fiberAt X (N₀.pos j)).Site,
        ∫ x in Metric.ball (0 : E2) R, ((𝓕 ψ) ((fiberAt X (N₀.pos j)).pos l - x)).re : ℝ) : ℂ) *
        (𝓕 g) (N₀.pos j) := by
    have hI (l : (fiberAt X (N₀.pos j)).Site) :
        Iterm l.val = ((∫ x in Metric.ball (0 : E2) R, ((𝓕 ψ) ((fiberAt X (N₀.pos j)).pos l - x)).re : ℝ) : ℂ) *
          (𝓕 g) (N₀.pos j) := by
      dsimp only [Iterm]
      have hfn : (fun x : E2 => (𝓕 F) (X.pos l.val - combine2 x 0)) =
          fun x : E2 => Complex.ofRealCLM (((𝓕 ψ) ((fiberAt X (N₀.pos j)).pos l - x)).re) * (𝓕 g) (N₀.pos j) := by
        funext x; rw [hFF_eq]
        have hpx : projX (X.pos l.val - combine2 x 0) = (fiberAt X (N₀.pos j)).pos l - x := by
          ext m; fin_cases m <;> simp [fiberAt, projX, combine2]
        have hpy : projY (X.pos l.val - combine2 x 0) = N₀.pos j := by
          have : projY (X.pos l.val - combine2 x 0) = projY (X.pos l.val) := by
            ext m; fin_cases m <;> simp [projY, combine2]
          rw [this, l.property]
        rw [hpx, hpy, Complex.ofRealCLM_apply]
        congr 1; exact Complex.ext rfl (hψF _).1
      rw [hfn, MeasureTheory.integral_mul_const]
      congr 1
      have hint_re : IntegrableOn (fun x : E2 => ((𝓕 ψ) ((fiberAt X (N₀.pos j)).pos l - x)).re)
          (Metric.ball (0 : E2) R) volume :=
        ((Complex.continuous_re.comp ((𝓕 ψ).continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
      exact (ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_re)
    simp_rw [hI, tsum_mul_right]
    by_cases hg0 : (𝓕 g) (N₀.pos j) = 0
    · simp [hg0]
    · congr 1
      have hsum_I_j : Summable (fun l : (fiberAt X (N₀.pos j)).Site => Iterm l.val) :=
        hsum_Iterm.comp_injective Subtype.val_injective
      have hsum_c : Summable (fun l : (fiberAt X (N₀.pos j)).Site =>
          ((∫ x in Metric.ball (0 : E2) R, ((𝓕 ψ) ((fiberAt X (N₀.pos j)).pos l - x)).re : ℝ) : ℂ)) := by
        have h1 := hsum_I_j.mul_right ((𝓕 g) (N₀.pos j))⁻¹
        refine h1.congr fun l => ?_
        rw [hI l, mul_inv_cancel_right₀ hg0]
      have hsum_re : Summable (fun l : (fiberAt X (N₀.pos j)).Site =>
          ∫ x in Metric.ball (0 : E2) R, ((𝓕 ψ) ((fiberAt X (N₀.pos j)).pos l - x)).re) := by
        simpa [Complex.reCLM_apply] using Complex.reCLM.summable hsum_c
      exact (Complex.ofRealCLM.hasSum hsum_re.hasSum).tsum_eq
  -- Divide `hsum_j` by `(Real.pi * R ^ 2 : ℂ)`!
  have hpi_ne : ((Real.pi * R ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.pi * R ^ 2 ≠ 0)
  have hdiv := hsum_j.mul_left (((Real.pi * R ^ 2 : ℝ) : ℂ)⁻¹)
  rw [inv_mul_cancel_left₀ hpi_ne] at hdiv
  refine hdiv.congr_fun fun j => ?_
  rw [hterm_j j, Complex.ofReal_div]; ring

/-- Elementary 2D window bound from unit-disk bound `M` on any `Config2`:
`#(C.window R) ≤ M * (2 * R + 5)²` for `R ≥ 1`. -/
private theorem config2_disk_card_le {C : Config2} {M : ℕ}
    (hM : ∀ u : E2, ((C.translate u).window 1).card ≤ M)
    {R : ℝ} (hR : 1 ≤ R) :
    ((C.window R).card : ℝ) ≤ (M : ℝ) * (2 * R + 5) ^ 2 := by
  let K : ℕ := Nat.ceil R + 1
  let G : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))
  have hsub : C.window R ⊆
      G.biUnion fun p => (C.translate (-WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1 := by
    intro i hi
    have hni : ‖C.pos i‖ < R := Config2.mem_window.mp hi
    let w : E2 := C.pos i
    let p0 : ℤ := ⌊w 0 + 1 / 2⌋; let p1 : ℤ := ⌊w 1 + 1 / 2⌋
    refine Finset.mem_biUnion.mpr ⟨(p0, p1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩
    · have hw0 : |w 0| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0) hni.le
      have hK : R + 1 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil R]
      exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hw0).1]),
        Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hw0).2])⟩
    · have hw1 : |w 1| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 1) hni.le
      have hK : R + 1 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith [Nat.le_ceil R]
      exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hw1).1]),
        Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hw1).2])⟩
    · refine Config2.mem_window.mpr ?_
      change ‖w + -WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]‖ < 1
      rw [← sub_eq_add_neg]
      have h0 : |w 0 - (p0 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [p0]; linarith [Int.floor_le (w.ofLp 0 + 1 / 2)],
        by dsimp only [p0]; linarith [Int.lt_floor_add_one (w.ofLp 0 + 1 / 2)]⟩
      have h1 : |w 1 - (p1 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [p1]; linarith [Int.floor_le (w.ofLp 1 + 1 / 2)],
        by dsimp only [p1]; linarith [Int.lt_floor_add_one (w.ofLp 1 + 1 / 2)]⟩
      have hsq : ‖w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]‖ ^ 2 ≤ 1 / 2 := by
        rw [norm_sq_e2]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2]
      nlinarith [norm_nonneg (w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])]
  have hcard : (C.window R).card ≤ G.card * M :=
    calc (C.window R).card
        ≤ (G.biUnion fun p => (C.translate (-WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ G, ((C.translate (-WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ G, M := Finset.sum_le_sum fun p _ => hM _
      _ = G.card * M := by simp
  have hG_card : (G.card : ℝ) = (2 * (K : ℝ) + 1) ^ 2 := by
    have hI : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
    simp [G, Finset.card_product, hI, sq]
  have hK_lt : (K : ℝ) < R + 2 := by dsimp only [K]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ R)]
  have hcard_r : ((C.window R).card : ℝ) ≤ (G.card : ℝ) * (M : ℝ) := by exact_mod_cast hcard
  rw [hG_card] at hcard_r
  have hsq_le : (2 * (K : ℝ) + 1) ^ 2 ≤ (2 * R + 5) ^ 2 := by nlinarith
  nlinarith [Nat.cast_nonneg (α := ℝ) M]

/-- Summability of `‖h (C.pos j)‖` for any 2D Schwartz function `h` on a `TranslationBounded` `Config2`. -/
private theorem summable_schwartz_on_config2 {C : Config2} (hb : C.TranslationBounded) (h : 𝓢(E2, ℂ)) :
    Summable (fun j : C.Site => ‖h (C.pos j)‖) := by
  obtain ⟨C0, hC0⟩ := h.decay' 0 0
  obtain ⟨C6, hC6⟩ := h.decay' 6 0
  let B : ℝ := max 0 (C0 + C6)
  have hdecay (v : E2) : ‖h v‖ ≤ B / (1 + ‖v‖ ^ 6) := by
    have h0 : ‖h v‖ ≤ C0 := by have := hC0 v; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
    have h6 : ‖v‖ ^ 6 * ‖h v‖ ≤ C6 := by have := hC6 v; rw [norm_iteratedFDeriv_zero] at this; exact this
    rw [le_div_iff₀ (by positivity)]
    exact (by linarith : ‖h v‖ * (1 + ‖v‖ ^ 6) ≤ C0 + C6).trans (le_max_right 0 _)
  obtain ⟨MN, hMN⟩ := hb
  have hsum_nat : Summable (fun m : ℕ => ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) := by
    have h1 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
      (h1.add (summable_of_ne_finset_zero (s := {0}) (f := fun m : ℕ => if m = 0 then (1 : ℝ) else 0)
        fun m hm => ite_eq_right (fun h => hm (Finset.mem_singleton.mpr h))))
    by_cases hm : m = 0
    · simp [hm]
    · simp only [ite_eq_right hm, add_zero]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hm)) (by linarith)
  refine summable_of_sum_le (fun _ => norm_nonneg _)
    (c := 400 * B * (MN : ℝ) * ∑' m : ℕ, ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) fun Ffin => ?_
  let K : ℕ := Ffin.sup (fun j => Nat.floor ‖C.pos j‖) + 1
  let shell (m : ℕ) : Finset C.Site := (C.window ((m + 1 : ℕ) : ℝ)).filter fun j => (m : ℝ) ≤ ‖C.pos j‖
  have hFsub : Ffin ⊆ (Finset.range K).biUnion shell := by
    intro j hj
    refine Finset.mem_biUnion.mpr ⟨Nat.floor ‖C.pos j‖, Finset.mem_range.mpr (by
      have := Finset.le_sup (f := fun j => Nat.floor ‖C.pos j‖) hj; omega),
      Finset.mem_filter.mpr ⟨Config2.mem_window.mpr (by push_cast; exact Nat.lt_floor_add_one _),
        Nat.floor_le (norm_nonneg _)⟩⟩
  have hsh_le (m : ℕ) : (∑ j ∈ shell m, ‖h (C.pos j)‖) ≤
      400 * B * (MN : ℝ) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
    have hpoly : ((C.window ((m + 1 : ℕ) : ℝ)).card : ℝ) ≤ (MN : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2 :=
      config2_disk_card_le hMN (by push_cast; linarith)
    calc (∑ j ∈ shell m, ‖h (C.pos j)‖)
        ≤ ∑ _j ∈ shell m, B / (1 + (m : ℝ) ^ 6) := Finset.sum_le_sum fun j hj =>
          (hdecay _).trans (div_le_div_of_nonneg_left (le_max_left 0 _) (by positivity)
            (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg m) (Finset.mem_filter.mp hj).2 6]))
      _ = ((shell m).card : ℝ) * (B / (1 + (m : ℝ) ^ 6)) := by simp
      _ ≤ ((C.window ((m + 1 : ℕ) : ℝ)).card : ℝ) * (B / (1 + (m : ℝ) ^ 6)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
      _ ≤ ((MN : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2) * (B / (1 + (m : ℝ) ^ 6)) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ ≤ 400 * B * (MN : ℝ) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
          have hrat : (2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2 / (1 + (m : ℝ) ^ 6) ≤ 400 * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
            rw [div_le_iff₀ (by positivity), mul_assoc, mul_comm _ (1 + (m : ℝ) ^ 6),
              ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            push_cast
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            have hpow (p : ℕ) (hp : p ≤ 6) : (m : ℝ) ^ p ≤ 1 + (m : ℝ) ^ 6 := by
              by_cases h1 : (m : ℝ) ≤ 1
              · linarith [pow_le_one₀ hm_nn h1 (n := p), pow_nonneg hm_nn 6]
              · push Not at h1; linarith [pow_le_pow_right₀ h1.le hp]
            have h1 := hpow 1 (by omega); have h2 := hpow 2 (by omega)
            have h3 := hpow 3 (by omega); have h4 := hpow 4 (by omega)
            simp only [pow_one] at h1
            have hexp : (2 * ((m : ℝ) + 1) + 5) ^ 2 * (1 + (m : ℝ) ^ 2) =
                4 * (m : ℝ) ^ 4 + 28 * (m : ℝ) ^ 3 + 53 * (m : ℝ) ^ 2 + 28 * (m : ℝ) + 49 := by ring
            nlinarith
          have hrew : ((MN : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2) * (B / (1 + (m : ℝ) ^ 6)) =
              (B * (MN : ℝ)) * ((2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2 / (1 + (m : ℝ) ^ 6)) := by ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_left hrat (mul_nonneg (le_max_left 0 _) (Nat.cast_nonneg MN))).trans_eq (by ring)
  calc (∑ j ∈ Ffin, ‖h (C.pos j)‖)
      ≤ ∑ j ∈ (Finset.range K).biUnion shell, ‖h (C.pos j)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => norm_nonneg _
    _ ≤ ∑ m ∈ Finset.range K, ∑ j ∈ shell m, ‖h (C.pos j)‖ :=
        sum_biUnion_le_of_nonneg' fun _ => norm_nonneg _
    _ ≤ ∑ m ∈ Finset.range K, 400 * B * (MN : ℝ) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun m _ => hsh_le m
    _ ≤ ∑' m : ℕ, 400 * B * (MN : ℝ) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ :=
        (hsum_nat.mul_left _).sum_le_tsum _ fun _ _ => by positivity
    _ = 400 * B * (MN : ℝ) * ∑' m : ℕ, ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := tsum_mul_left

/-- Uniform approximation of smoothed fiber densities `wψ k j` by raw disk densities `w₀ (s k) j`. -/
private theorem transverse_avg_wψ_diff
    {X : Config} {N₀ : Config2}
    {MX : ℕ} (hfib_tb : ∀ (y u : E2), (((fiberAt X y).translate u).window 1).card ≤ MX)
    {s : ℕ → ℕ} (hs : StrictMono s)
    {ψ : 𝓢(E2, ℂ)} (hψF : ∀ x : E2, ((𝓕 ψ) x).im = 0 ∧ 0 ≤ ((𝓕 ψ) x).re)
    (hKψ_mass : (∫ u : E2, ((𝓕 ψ) u).re) = 1)
    {Wmax' : ℝ} (hWmax'_nn : 0 ≤ Wmax')
    (hw₀_bd : ∀ (k : ℕ) (j : N₀.Site),
      0 ≤ (((fiberAt X (N₀.pos j)).window ((k + 1 : ℕ) : ℝ)).card : ℝ) / (Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2) ∧
      (((fiberAt X (N₀.pos j)).window ((k + 1 : ℕ) : ℝ)).card : ℝ) / (Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ Wmax') :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ j : N₀.Site,
      |(∑' l : (fiberAt X (N₀.pos j)).Site,
          ∫ x in Metric.ball (0 : E2) (((s k + 1 : ℕ) : ℝ)), ((𝓕 ψ) ((fiberAt X (N₀.pos j)).pos l - x)).re) /
          (Real.pi * (((s k + 1 : ℕ) : ℝ)) ^ 2) -
        (((fiberAt X (N₀.pos j)).window ((s k + 1 : ℕ) : ℝ)).card : ℝ) /
          (Real.pi * (((s k + 1 : ℕ) : ℝ)) ^ 2)| ≤ ε := by
  let Kψ : E2 → ℝ := fun u => ((𝓕 ψ) u).re
  have hKψ_nn (u : E2) : 0 ≤ Kψ u := (hψF u).2
  have hKψ_int : Integrable Kψ volume := Complex.reCLM.integrable_comp ((𝓕 ψ).integrable (μ := volume))
  let Rk (k : ℕ) : ℝ := ((s k + 1 : ℕ) : ℝ)
  let w₀ (k : ℕ) (j : N₀.Site) : ℝ :=
    (((fiberAt X (N₀.pos j)).window ((k + 1 : ℕ) : ℝ)).card : ℝ) /
      (Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2)
  let wψ (k : ℕ) (j : N₀.Site) : ℝ :=
    (∑' l : (fiberAt X (N₀.pos j)).Site,
      ∫ x in Metric.ball (0 : E2) (Rk k), Kψ ((fiberAt X (N₀.pos j)).pos l - x)) /
      (Real.pi * Rk k ^ 2)
  intro ε hε
  have hKψ_tail : Tendsto (fun R : ℝ => ∫ u in Metric.ball (0 : E2) R, Kψ u) atTop (𝓝 1) := by
    rw [← hKψ_mass]
    have hlim : Tendsto (fun R : ℝ => ∫ u : E2, (Metric.ball (0 : E2) R).indicator Kψ u) atTop
        (𝓝 (∫ u : E2, Kψ u)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence Kψ ?_ ?_ hKψ_int ?_
      · exact Eventually.of_forall fun R => (hKψ_int.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      · exact Eventually.of_forall fun R => Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hKψ_nn _) _)]
          exact Set.indicator_le_self' (fun _ _ => hKψ_nn _) u
      · refine Eventually.of_forall fun u => tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ‖u‖] with R hR
        rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right]; exact hR)]
    exact hlim.congr fun R => MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet
  obtain ⟨Cψ, hCψ0, hCψ⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (y x : E2) (R : ℝ), 0 ≤ R →
      Summable (fun l : (fiberAt X y).Site => if R ≤ ‖(fiberAt X y).pos l - x‖ then Kψ ((fiberAt X y).pos l - x) else 0) ∧
      (∑' l : (fiberAt X y).Site, if R ≤ ‖(fiberAt X y).pos l - x‖ then Kψ ((fiberAt X y).pos l - x) else 0) ≤
        C / (1 + R) := by
    obtain ⟨C0, hC0⟩ := (𝓕 ψ).decay' 0 0; obtain ⟨C6, hC6⟩ := (𝓕 ψ).decay' 6 0
    let Cg : ℝ := max 0 (C0 + C6)
    have hCg (v : E2) : Kψ v ≤ Cg / (1 + ‖v‖ ^ 6) := by
      have h0 : ‖(𝓕 ψ) v‖ ≤ C0 := by have := hC0 v; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
      have h6 : ‖v‖ ^ 6 * ‖(𝓕 ψ) v‖ ≤ C6 := by have := hC6 v; rw [norm_iteratedFDeriv_zero] at this; exact this
      exact (Complex.re_le_norm _).trans (by
        rw [le_div_iff₀ (by positivity)]
        exact (by linarith : ‖(𝓕 ψ) v‖ * (1 + ‖v‖ ^ 6) ≤ C0 + C6).trans (le_max_right 0 _))
    have hsum_nat : Summable (fun m : ℕ => ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) := by
      have h1 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
        (h1.add (summable_of_ne_finset_zero (s := {0}) (f := fun m : ℕ => if m = 0 then (1 : ℝ) else 0)
          fun m hm => ite_eq_right (fun h => hm (Finset.mem_singleton.mpr h))))
      by_cases hm : m = 0
      · simp [hm]
      · simp only [ite_eq_right hm, add_zero]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact inv_anti₀ (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hm)) (by linarith)
    let S2 := ∑' m : ℕ, ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹
    refine ⟨500 * Cg * (MX : ℝ) * S2, by positivity, fun y x R hR => ?_⟩
    have hfin_le (Ffin : Finset (fiberAt X y).Site) :
        (∑ l ∈ Ffin, (if R ≤ ‖(fiberAt X y).pos l - x‖ then Kψ ((fiberAt X y).pos l - x) else 0) * (1 + R)) ≤
          500 * Cg * (MX : ℝ) * S2 := by
      let K := Ffin.sup (fun l => Nat.floor ‖(fiberAt X y).pos l - x‖) + 1
      let shell (m : ℕ) : Finset (fiberAt X y).Site :=
        (((fiberAt X y).translate (-x)).window ((m + 1 : ℕ) : ℝ)).filter
          fun l => (m : ℝ) ≤ ‖(fiberAt X y).pos l - x‖ ∧ R ≤ ‖(fiberAt X y).pos l - x‖
      have hFsub : Ffin.filter (fun l => R ≤ ‖(fiberAt X y).pos l - x‖) ⊆ (Finset.range K).biUnion shell := by
        intro l hl; rcases Finset.mem_filter.mp hl with ⟨hlF, hRl⟩
        refine Finset.mem_biUnion.mpr ⟨Nat.floor ‖(fiberAt X y).pos l - x‖, Finset.mem_range.mpr (by
          have := Finset.le_sup (f := fun l => Nat.floor ‖(fiberAt X y).pos l - x‖) hlF; omega),
          Finset.mem_filter.mpr ⟨Config2.mem_window.mpr (by
            change ‖(fiberAt X y).pos l + -x‖ < _; rw [← sub_eq_add_neg]; push_cast; exact Nat.lt_floor_add_one _),
            Nat.floor_le (norm_nonneg _), hRl⟩⟩
      have hsh_le (m : ℕ) : (∑ l ∈ shell m, (1 + R) * Kψ ((fiberAt X y).pos l - x)) ≤
          500 * Cg * (MX : ℝ) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
        have hpoly_x : ((((fiberAt X y).translate (-x)).window ((m + 1 : ℕ) : ℝ)).card : ℝ) ≤
            (MX : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2 := by
          refine config2_disk_card_le (fun u => ?_) (by push_cast; linarith)
          have heq : (((fiberAt X y).translate (-x)).translate u).window 1 = ((fiberAt X y).translate (-x + u)).window 1 := by
            ext l; exact (Config2.mem_window (N := ((fiberAt X y).translate (-x)).translate u)).trans
              ((show ‖(fiberAt X y).pos l + -x + u‖ < 1 ↔ ‖(fiberAt X y).pos l + (-x + u)‖ < 1 by rw [add_assoc]).trans
                (Config2.mem_window (N := (fiberAt X y).translate (-x + u))).symm)
          rw [heq]; exact hfib_tb y (-x + u)
        calc (∑ l ∈ shell m, (1 + R) * Kψ ((fiberAt X y).pos l - x))
            ≤ ∑ _l ∈ shell m, Cg * ((m : ℝ) + 2) / (1 + (m : ℝ) ^ 6) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rcases Finset.mem_filter.mp hl with ⟨hwin, hm_le, hR_le⟩
              have hlt : ‖(fiberAt X y).pos l - x‖ < ((m + 1 : ℕ) : ℝ) := by
                have h1 := Config2.mem_window.mp hwin
                change ‖(fiberAt X y).pos l + -x‖ < _ at h1; rwa [← sub_eq_add_neg] at h1
              have h1R : 1 + R ≤ (m : ℝ) + 2 := by push_cast at hlt; linarith
              have hK_le : Kψ ((fiberAt X y).pos l - x) ≤ Cg / (1 + (m : ℝ) ^ 6) :=
                (hCg _).trans (div_le_div_of_nonneg_left (le_max_left 0 _) (by positivity)
                  (by linarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 6]))
              calc (1 + R) * Kψ ((fiberAt X y).pos l - x)
                  ≤ ((m : ℝ) + 2) * (Cg / (1 + (m : ℝ) ^ 6)) := mul_le_mul h1R hK_le (hKψ_nn _) (by positivity)
                _ = Cg * ((m : ℝ) + 2) / (1 + (m : ℝ) ^ 6) := by ring
          _ = ((shell m).card : ℝ) * (Cg * ((m : ℝ) + 2) / (1 + (m : ℝ) ^ 6)) := by simp
          _ ≤ ((((fiberAt X y).translate (-x)).window ((m + 1 : ℕ) : ℝ)).card : ℝ) *
                (Cg * ((m : ℝ) + 2) / (1 + (m : ℝ) ^ 6)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
          _ ≤ ((MX : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2) * (Cg * ((m : ℝ) + 2) / (1 + (m : ℝ) ^ 6)) :=
              mul_le_mul_of_nonneg_right hpoly_x (by positivity)
          _ ≤ 500 * Cg * (MX : ℝ) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
              have hrat : (2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2 * ((m : ℝ) + 2) / (1 + (m : ℝ) ^ 6) ≤
                  500 * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
                rw [div_le_iff₀ (by positivity), mul_assoc, mul_comm _ (1 + (m : ℝ) ^ 6),
                  ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
                push_cast; have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                have hpow (p : ℕ) (hp : p ≤ 6) : (m : ℝ) ^ p ≤ 1 + (m : ℝ) ^ 6 := by
                  by_cases h1 : (m : ℝ) ≤ 1
                  · linarith [pow_le_one₀ hm_nn h1 (n := p), pow_nonneg hm_nn 6]
                  · push Not at h1; linarith [pow_le_pow_right₀ h1.le hp]
                have h1 := hpow 1 (by omega); have h2 := hpow 2 (by omega)
                have h3 := hpow 3 (by omega); have h4 := hpow 4 (by omega); have h5 := hpow 5 (by omega)
                simp only [pow_one] at h1
                have hexp : (2 * ((m : ℝ) + 1) + 5) ^ 2 * ((m : ℝ) + 2) * (1 + (m : ℝ) ^ 2) =
                    4 * (m : ℝ) ^ 5 + 36 * (m : ℝ) ^ 4 + 109 * (m : ℝ) ^ 3 + 134 * (m : ℝ) ^ 2 +
                      105 * (m : ℝ) + 98 := by ring
                nlinarith
              have hrew : ((MX : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2) * (Cg * ((m : ℝ) + 2) / (1 + (m : ℝ) ^ 6)) =
                  (Cg * (MX : ℝ)) * ((2 * ((m + 1 : ℕ) : ℝ) + 5) ^ 2 * ((m : ℝ) + 2) / (1 + (m : ℝ) ^ 6)) := by ring
              rw [hrew]
              exact (mul_le_mul_of_nonneg_left hrat (mul_nonneg (le_max_left 0 _) (Nat.cast_nonneg MX))).trans_eq (by ring)
      calc (∑ l ∈ Ffin, (if R ≤ ‖(fiberAt X y).pos l - x‖ then Kψ ((fiberAt X y).pos l - x) else 0) * (1 + R))
          = ∑ l ∈ Ffin.filter (fun l => R ≤ ‖(fiberAt X y).pos l - x‖), (1 + R) * Kψ ((fiberAt X y).pos l - x) := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ => ?_; split <;> ring
        _ ≤ ∑ l ∈ (Finset.range K).biUnion shell, (1 + R) * Kψ ((fiberAt X y).pos l - x) :=
            Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => mul_nonneg (by positivity) (hKψ_nn _)
        _ ≤ ∑ m ∈ Finset.range K, ∑ l ∈ shell m, (1 + R) * Kψ ((fiberAt X y).pos l - x) :=
            sum_biUnion_le_of_nonneg' fun _ => mul_nonneg (by positivity) (hKψ_nn _)
        _ ≤ ∑ m ∈ Finset.range K, 500 * Cg * (MX : ℝ) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun m _ => hsh_le m
        _ ≤ ∑' m : ℕ, 500 * Cg * (MX : ℝ) * ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ :=
            (hsum_nat.mul_left _).sum_le_tsum _ fun _ _ => by positivity
        _ = 500 * Cg * (MX : ℝ) * S2 := tsum_mul_left
    have hs_mul := summable_of_sum_le (fun _ => mul_nonneg (by split <;> [exact hKψ_nn _; exact le_rfl]) (by positivity)) hfin_le
    have hs0 : Summable (fun l : (fiberAt X y).Site => if R ≤ ‖(fiberAt X y).pos l - x‖ then Kψ ((fiberAt X y).pos l - x) else 0) :=
      (hs_mul.mul_right (1 + R)⁻¹).congr fun l => by field_simp [(by linarith : (1 : ℝ) + R ≠ 0)]
    refine ⟨hs0, ?_⟩
    rw [le_div_iff₀ (by positivity), ← tsum_mul_right]
    exact hs_mul.tsum_le_of_sum_le hfin_le
  let δK : ℝ := min (1 / 2) (ε / (4 * (Wmax' + 1)))
  have hδK_pos : 0 < δK := lt_min (by norm_num) (by positivity)
  obtain ⟨T, hT_int, hT_ge⟩ :=
    ((hKψ_tail.eventually (lt_mem_nhds (by linarith : 1 - δK < 1))).and
      (eventually_ge_atTop (max 1 (4 * Cψ / ε)))).exists
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT_ge
  have hT_tail : Cψ / (1 + T) ≤ ε / 4 := by
    have h1 : 4 * Cψ / ε ≤ T := (le_max_right _ _).trans hT_ge
    rw [div_le_iff₀ (by positivity)]
    have h2 : 4 * Cψ ≤ T * ε := (div_le_iff₀ hε).mp h1
    nlinarith
  let C_ann : ℝ := 4 * (MX : ℝ) * (4 * (T + 2)) / Real.pi
  have hC_ann_nn : 0 ≤ C_ann := by dsimp only [C_ann]; positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (T + 2) (4 * C_ann / ε))
  refine Filter.eventually_atTop.mpr ⟨K₀, fun k hk j => ?_⟩
  have hRk_gt : max (T + 2) (4 * C_ann / ε) < Rk k := by
    have hle : (K₀ : ℝ) ≤ Rk k := by
      dsimp only [Rk]; push_cast
      have : K₀ ≤ s k := hk.trans (hs.id_le k)
      have : (K₀ : ℝ) ≤ (s k : ℝ) := by exact_mod_cast this
      linarith
    exact hK₀.trans_le hle
  have hRk_T : T + 2 < Rk k := (le_max_left _ _).trans_lt hRk_gt
  have hRk_pos : 0 < Rk k := by linarith
  have hAnn_small : C_ann / Rk k ≤ ε / 4 := by
    have h1 : 4 * C_ann / ε < Rk k := (le_max_right _ _).trans_lt hRk_gt
    have h2 : 4 * C_ann < Rk k * ε := (div_lt_iff₀ hε).mp h1
    rw [div_le_iff₀ hRk_pos]; linarith
  let y := N₀.pos j
  let C := fiberAt X y
  have hInt_nn (l : C.Site) : 0 ≤ ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) :=
    MeasureTheory.setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => hKψ_nn _
  have hInt_le1 (l : C.Site) : (∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) ≤ 1 := by
    rw [← hKψ_mass]
    let e := MeasurableEquiv.subLeft (C.pos l)
    have hmp : MeasurePreserving e volume volume :=
      (measurePreserving_add_left volume (C.pos l)).comp (Measure.measurePreserving_neg volume)
    have heq_all : (∫ x : E2, Kψ (C.pos l - x)) = ∫ u : E2, Kψ u := hmp.integral_comp' Kψ
    rw [← heq_all]
    exact MeasureTheory.setIntegral_le_integral (hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hKψ_int)
      (Eventually.of_forall fun _ => hKψ_nn _)
  have htail_sum :
      Summable (fun l : C.Site => if l ∉ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0) ∧
      (∑' l : C.Site, if l ∉ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0) ≤
        (Cψ / (1 + T)) * (Real.pi * Rk k ^ 2) := by
    have hfin (Ffin : Finset C.Site) :
        (∑ l ∈ Ffin, if l ∉ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0) ≤
          (Cψ / (1 + T)) * (Real.pi * Rk k ^ 2) := by
      let Fout := Ffin.filter (fun l => l ∉ C.window (Rk k + T))
      have hsum_eq : (∑ l ∈ Ffin, if l ∉ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0) =
          ∑ l ∈ Fout, ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) := by rw [Finset.sum_filter]
      rw [hsum_eq]
      have hint_l (l : C.Site) : IntegrableOn (fun x : E2 => Kψ (C.pos l - x)) (Metric.ball (0 : E2) (Rk k)) volume :=
        ((Complex.continuous_re.comp ((𝓕 ψ).continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (Rk k))).mono_set Metric.ball_subset_closedBall
      rw [← MeasureTheory.integral_finsetSum _ fun l _ => hint_l l]
      have hconst : (∫ _x in Metric.ball (0 : E2) (Rk k), Cψ / (1 + T)) = (Cψ / (1 + T)) * (Real.pi * Rk k ^ 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_ball_e2' 0 hRk_pos.le,
          ENNReal.toReal_ofReal (by positivity), mul_comm]
      rw [← hconst]
      refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrable_finsetSum _ fun l _ => hint_l l)
        (integrableOn_const (by rw [volume_ball_e2' 0 hRk_pos.le]; exact ENNReal.ofReal_lt_top.ne))
        Metric.isOpen_ball.measurableSet fun x hx => ?_
      have hxn : ‖x‖ < Rk k := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hle_ite : (∑ l ∈ Fout, Kψ (C.pos l - x)) ≤
          ∑ l ∈ Fout, if T ≤ ‖C.pos l - x‖ then Kψ (C.pos l - x) else 0 := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hge : Rk k + T ≤ ‖C.pos l‖ := le_of_not_gt fun h => (Finset.mem_filter.mp hl).2 (Config2.mem_window.mpr h)
        have htri : ‖C.pos l‖ ≤ ‖C.pos l - x‖ + ‖x‖ :=
          calc ‖C.pos l‖ = ‖(C.pos l - x) + x‖ := by rw [sub_add_cancel]
            _ ≤ ‖C.pos l - x‖ + ‖x‖ := norm_add_le _ _
        rw [ite_eq_left (by linarith)]
      exact hle_ite.trans (((hCψ y x T (by linarith)).1.sum_le_tsum Fout fun _ _ => by split <;> [exact hKψ_nn _; exact le_rfl]).trans
        (hCψ y x T (by linarith)).2)
    have hs' := summable_of_sum_le (fun _ => by split <;> [exact hInt_nn _; exact le_rfl]) hfin
    exact ⟨hs', hs'.tsum_le_of_sum_le hfin⟩
  have hsum_all : Summable (fun l : C.Site => ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) := by
    have hfin_part : Summable (fun l : C.Site => if l ∈ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0) :=
      summable_of_ne_finset_zero (s := C.window (Rk k + T)) fun l hl => ite_eq_right hl
    refine (hfin_part.add htail_sum.1).congr fun l => ?_
    by_cases hl : l ∈ C.window (Rk k + T) <;> simp [hl]
  have hup : wψ k j ≤ w₀ (s k) j + ε := by
    have hsplit : (∑' l : C.Site, ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) =
        (∑ l ∈ C.window (Rk k + T), ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) +
        ∑' l : C.Site, if l ∉ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0 := by
      have hfin_part : Summable (fun l : C.Site => if l ∈ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0) :=
        summable_of_ne_finset_zero (s := C.window (Rk k + T)) fun l hl => ite_eq_right hl
      have h1 : (∑' l : C.Site, ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) =
          (∑' l : C.Site, if l ∈ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0) +
          ∑' l : C.Site, if l ∉ C.window (Rk k + T) then ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) else 0 := by
        rw [← hfin_part.tsum_add htail_sum.1]
        exact tsum_congr fun l => by by_cases hl : l ∈ C.window (Rk k + T) <;> simp [hl]
      rw [h1, tsum_eq_sum (s := C.window (Rk k + T)) (fun l hl => ite_eq_right hl)]
      congr 1; exact Finset.sum_congr rfl fun l hl => ite_eq_left hl
    have hwin_sub : C.window (Rk k) ⊆ C.window (Rk k + T) := fun l hl =>
      Config2.mem_window.mpr ((Config2.mem_window.mp hl).trans (by linarith))
    have hcard_split : ((C.window (Rk k + T)).card : ℝ) =
        ((C.window (Rk k)).card : ℝ) + ((C.window (Rk k + T) \ C.window (Rk k)).card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hwin_sub
      have : (C.window (Rk k + T)).card = (C.window (Rk k)).card + (C.window (Rk k + T) \ C.window (Rk k)).card := by omega
      exact_mod_cast this
    have hann_hi : ((C.window (Rk k + T) \ C.window (Rk k)).card : ℝ) / (Real.pi * Rk k ^ 2) ≤ ε / 4 := by
      have h1 := annulus_card_le (hfib_tb y) (by linarith : (1 : ℝ) ≤ Rk k) (by linarith : Rk k ≤ Rk k + T)
      have h2 : (Rk k + T + 1) ^ 2 - (Rk k - 1) ^ 2 ≤ 4 * (T + 2) * Rk k := by nlinarith
      have h3 : ((C.window (Rk k + T) \ C.window (Rk k)).card : ℝ) ≤ (C_ann * Real.pi) * Rk k := by
        have : C_ann * Real.pi = 4 * (MX : ℝ) * (4 * (T + 2)) := by dsimp only [C_ann]; field_simp [Real.pi_pos.ne']
        rw [this]
        exact h1.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) MX])
      have h4 : ((C.window (Rk k + T) \ C.window (Rk k)).card : ℝ) / (Real.pi * Rk k ^ 2) ≤ C_ann / Rk k := by
        rw [div_le_div_iff₀ (by positivity) hRk_pos]
        nlinarith [Real.pi_pos]
      exact h4.trans hAnn_small
    have hsum_le : (∑' l : C.Site, ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) ≤
        ((C.window (Rk k + T)).card : ℝ) + (Cψ / (1 + T)) * (Real.pi * Rk k ^ 2) := by
      rw [hsplit]
      have h1 : (∑ l ∈ C.window (Rk k + T), ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) ≤
          ((C.window (Rk k + T)).card : ℝ) :=
        (Finset.sum_le_sum fun l _ => hInt_le1 l).trans (by simp)
      linarith [htail_sum.2]
    have hdiv := div_le_div_of_nonneg_right hsum_le (show 0 ≤ Real.pi * Rk k ^ 2 by positivity)
    have hrhs_eq : (((C.window (Rk k + T)).card : ℝ) + (Cψ / (1 + T)) * (Real.pi * Rk k ^ 2)) / (Real.pi * Rk k ^ 2) =
        w₀ (s k) j + ((C.window (Rk k + T) \ C.window (Rk k)).card : ℝ) / (Real.pi * Rk k ^ 2) + Cψ / (1 + T) := by
      rw [hcard_split]; dsimp only [w₀, C, y, Rk]; field_simp [Real.pi_pos.ne', hRk_pos.ne']
    change (∑' l : C.Site, ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) / (Real.pi * Rk k ^ 2) ≤ _
    linarith
  have hlo : w₀ (s k) j - ε ≤ wψ k j := by
    have hwin_sub : C.window (Rk k - T) ⊆ C.window (Rk k) := fun l hl =>
      Config2.mem_window.mpr ((Config2.mem_window.mp hl).trans (by linarith))
    have hsum_ge : (1 - δK) * ((C.window (Rk k - T)).card : ℝ) ≤
        ∑' l : C.Site, ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) := by
      calc (1 - δK) * ((C.window (Rk k - T)).card : ℝ)
          = ∑ _l ∈ C.window (Rk k - T), (1 - δK) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ l ∈ C.window (Rk k - T), ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hnl : ‖C.pos l‖ < Rk k - T := Config2.mem_window.mp hl
            have hsub_b : Metric.ball (C.pos l) T ⊆ Metric.ball (0 : E2) (Rk k) := by
              intro x hx; rw [Metric.mem_ball, dist_eq_norm] at hx; rw [Metric.mem_ball, dist_zero_right]
              calc ‖x‖ = ‖(x - C.pos l) + C.pos l‖ := by rw [sub_add_cancel]
                _ ≤ ‖x - C.pos l‖ + ‖C.pos l‖ := norm_add_le _ _
                _ < Rk k := by linarith
            let e := MeasurableEquiv.subLeft (C.pos l)
            have hmp : MeasurePreserving e volume volume :=
              (measurePreserving_add_left volume (C.pos l)).comp (Measure.measurePreserving_neg volume)
            have hball_eq : e ⁻¹' Metric.ball (0 : E2) T = Metric.ball (C.pos l) T := by
              ext u
              change dist (C.pos l - u) 0 < T ↔ dist u (C.pos l) < T
              rw [dist_zero_right, dist_eq_norm, norm_sub_rev]
            have hchg : (∫ x in Metric.ball (C.pos l) T, Kψ (C.pos l - x)) = ∫ u in Metric.ball (0 : E2) T, Kψ u := by
              rw [← hball_eq]; exact hmp.setIntegral_preimage_emb e.measurableEmbedding Kψ (Metric.ball (0 : E2) T)
            have hmono : (∫ x in Metric.ball (C.pos l) T, Kψ (C.pos l - x)) ≤
                ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) :=
              MeasureTheory.setIntegral_mono_set
                (((Complex.continuous_re.comp ((𝓕 ψ).continuous.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 (Rk k))).mono_set Metric.ball_subset_closedBall)
                (Eventually.of_forall fun _ => hKψ_nn _) (Eventually.of_forall hsub_b)
            linarith
        _ ≤ ∑' l : C.Site, ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x) :=
            hsum_all.sum_le_tsum _ fun _ _ => hInt_nn _
    have hcard_split : ((C.window (Rk k - T)).card : ℝ) =
        ((C.window (Rk k)).card : ℝ) - ((C.window (Rk k) \ C.window (Rk k - T)).card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hwin_sub
      have : (C.window (Rk k - T)).card + (C.window (Rk k) \ C.window (Rk k - T)).card = (C.window (Rk k)).card := by omega
      have h' : ((C.window (Rk k - T)).card : ℝ) + ((C.window (Rk k) \ C.window (Rk k - T)).card : ℝ) =
          ((C.window (Rk k)).card : ℝ) := by exact_mod_cast this
      linarith
    have hann_lo : ((C.window (Rk k) \ C.window (Rk k - T)).card : ℝ) / (Real.pi * Rk k ^ 2) ≤ ε / 4 := by
      have h1 := annulus_card_le (hfib_tb y) (by linarith : (1 : ℝ) ≤ Rk k - T) (by linarith : Rk k - T ≤ Rk k)
      have h2 : (Rk k + 1) ^ 2 - (Rk k - T - 1) ^ 2 ≤ 4 * (T + 2) * Rk k := by nlinarith
      have h3 : ((C.window (Rk k) \ C.window (Rk k - T)).card : ℝ) ≤ (C_ann * Real.pi) * Rk k := by
        have : C_ann * Real.pi = 4 * (MX : ℝ) * (4 * (T + 2)) := by dsimp only [C_ann]; field_simp [Real.pi_pos.ne']
        rw [this]; exact h1.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) MX])
      have h4 : ((C.window (Rk k) \ C.window (Rk k - T)).card : ℝ) / (Real.pi * Rk k ^ 2) ≤ C_ann / Rk k := by
        rw [div_le_div_iff₀ (by positivity) hRk_pos]; nlinarith [Real.pi_pos]
      exact h4.trans hAnn_small
    have hdiv := div_le_div_of_nonneg_right hsum_ge (show 0 ≤ Real.pi * Rk k ^ 2 by positivity)
    have hlhs_eq : ((1 - δK) * ((C.window (Rk k - T)).card : ℝ)) / (Real.pi * Rk k ^ 2) =
        (1 - δK) * (w₀ (s k) j - ((C.window (Rk k) \ C.window (Rk k - T)).card : ℝ) / (Real.pi * Rk k ^ 2)) := by
      rw [hcard_split]; dsimp only [w₀, C, y, Rk]; ring
    have hδ_mul : δK * w₀ (s k) j ≤ ε / 4 := by
      have h1 : δK ≤ ε / (4 * (Wmax' + 1)) := min_le_right _ _
      have h2 : δK * (Wmax' + 1) ≤ ε / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Wmax' + 1))).mp h1; linarith
      nlinarith [(hw₀_bd (s k) j).1, (hw₀_bd (s k) j).2]
    have hδ_le1 : δK ≤ 1 / 2 := min_le_left _ _
    change _ ≤ (∑' l : C.Site, ∫ x in Metric.ball (0 : E2) (Rk k), Kψ (C.pos l - x)) / (Real.pi * Rk k ^ 2)
    nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (C.window (Rk k) \ C.window (Rk k - T)).card) (show 0 ≤ Real.pi * Rk k ^ 2 by positivity)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Tail bound for a complex `tsum` dominated by a real summable function (avoids subtype `tsum`). -/
private theorem norm_tsum_sub_finset_sum_le' {ι : Type*} [DecidableEq ι]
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
private theorem tendsto_tsum_mul_of_dom' {ι : Type*} [DecidableEq ι]
    {c : ℕ → ι → ℂ} {a g : ι → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : Summable (fun i => ‖g i‖))
    (hbd : ∀ᶠ k in atTop, ∀ i, ‖c k i‖ ≤ M)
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
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hbd.and hev_fin)
  refine ⟨K₀, fun k hk => ?_⟩
  rcases hK₀ k hk with ⟨hk_bd, hk_fin⟩
  have hsum_ck : Summable (fun i => c k i * g i) :=
    Summable.of_norm_bounded (g := fun i => M * ‖g i‖) (hg.mul_left M) fun i => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hk_bd i) (norm_nonneg _)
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
    have hle := norm_tsum_sub_finset_sum_le' hsum_diff (hg.mul_left Mtot) (fun i => by
      rw [norm_mul]
      have hd : ‖c k i - a i‖ ≤ Mtot :=
        (norm_sub_le _ _).trans (by dsimp only [Mtot]; linarith [hk_bd i, ha i])
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)) Ffin
    rw [tsum_mul_left, ← Finset.mul_sum, ← mul_sub] at hle
    have hmul := mul_lt_mul_of_pos_left htail_lt hMtot_pos
    have heq : Mtot * (ε / (4 * Mtot)) = ε / 4 := by field_simp [hMtot_pos.ne']
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Helper for Step 3 of `transverse_avg_unitGap`: prove `UnitGap (1 / 2)` for the limit weights `w_lim`. -/
private theorem transverse_avg_unitGap_gap
    {X : Config} {N₀ : Config2}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hbN : N₀.TranslationBounded) (hinjN : Function.Injective N₀.pos)
    (hproj : ∀ i : X.Site, ∃ j : N₀.Site, projY (X.pos i) = N₀.pos j)
    {MX : ℕ} (hfib_tb : ∀ (y u : E2), (((fiberAt X y).translate u).window 1).card ≤ MX)
    {s : ℕ → ℕ} (hs : StrictMono s)
    {w_lim : N₀.Site → ℝ} (hw_nn : ∀ j, 0 ≤ w_lim j)
    {Wmax : ℝ} (hw_le : ∀ j, w_lim j ≤ Wmax)
    (hw_pt : ∀ j : N₀.Site,
      Tendsto (fun k : ℕ =>
        (((fiberAt X (N₀.pos j)).window ((s k + 1 : ℕ) : ℝ)).card : ℝ) /
          (Real.pi * ((s k + 1 : ℕ) : ℝ) ^ 2))
        atTop (𝓝 (w_lim j))) :
    (PlanarWeighted.mk N₀ w_lim hw_nn).UnitGap (1 / 2) := by
  let w₀ (k : ℕ) (j : N₀.Site) : ℝ :=
    (((fiberAt X (N₀.pos j)).window ((k + 1 : ℕ) : ℝ)).card : ℝ) /
      (Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hw₀_bd (k : ℕ) (j : N₀.Site) : 0 ≤ w₀ k j ∧ w₀ k j ≤ (MX : ℝ) * 49 / Real.pi := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    dsimp only [w₀]
    let R : ℝ := ((k + 1 : ℕ) : ℝ)
    have hR1 : (1 : ℝ) ≤ R := by dsimp only [R]; push_cast; linarith
    have hfib_disk_le := config2_disk_card_le (hfib_tb (N₀.pos j)) hR1
    have h2 : (2 * R + 5) ^ 2 ≤ 49 * R ^ 2 := by nlinarith
    have h3 : (((fiberAt X (N₀.pos j)).window R).card : ℝ) ≤ (MX : ℝ) * 49 * R ^ 2 :=
      hfib_disk_le.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) MX])
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    nlinarith [Real.pi_pos]
  let Wmax' : ℝ := max Wmax ((MX : ℝ) * 49 / Real.pi)
  have hWmax'_nn : 0 ≤ Wmax' := le_trans (by positivity) (le_max_right _ _)
  intro g hgc hgs
  have hr_ex : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ tsupport g ⊆ Metric.ball (0 : E2) r := by
    by_cases hne : (tsupport g).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hgc.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
      have hlt1 : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hgs hx₀
      refine ⟨(‖x₀‖ + 1) / 2, by linarith [norm_nonneg x₀], by linarith, fun x hx => ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hle : ‖x‖ ≤ ‖x₀‖ := hmax hx
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 2, by norm_num, by norm_num, by rw [hne]; exact Set.empty_subset _⟩
  obtain ⟨r, hr_pos, hr_lt1, hgs_r⟩ := hr_ex
  let δ : ℝ := Real.sqrt (1 - r ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨ψ, hψc, hψs, hψ0, hψF, _⟩ := positive_probe_2d hδ_pos
  obtain ⟨F, hFc, hF_eq, hFF_eq⟩ := prodSchwartz4 ψ g hψc hgc
  have hFs : tsupport F ⊆ Metric.ball (0 : E4) 1 := by
    have hclosed : IsClosed ((projX ⁻¹' tsupport ψ) ∩ (projY ⁻¹' tsupport g)) := by
      have hcX : Continuous projX :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
      have hcY : Continuous projY :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> exact PiLp.continuous_apply 2 _ _)
      exact (isClosed_tsupport ψ |>.preimage hcX).inter (isClosed_tsupport g |>.preimage hcY)
    refine (closure_minimal (fun z hz => ?_) hclosed).trans ?_
    · have hne : ψ (projX z) * g (projY z) ≠ 0 := by rwa [← hF_eq z]
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hne), subset_tsupport _ (right_ne_zero_of_mul hne)⟩
    · rintro z ⟨hx, hy⟩
      have hψx : ‖projX z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hψs hx
      have hgy : ‖projY z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hgs_r hy
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖z‖ ^ 2 = ‖projX z‖ ^ 2 + ‖projY z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Fin.sum_univ_two, projX, projY, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
      have hδ2 : δ ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by nlinarith)
      nlinarith [norm_nonneg z, norm_nonneg (projX z), norm_nonneg (projY z)]
  have hsum_Fg : Summable (fun j : N₀.Site => ‖(𝓕 g) (N₀.pos j)‖) :=
    summable_schwartz_on_config2 hbN (𝓕 g)
  let Kψ : E2 → ℝ := fun u => ((𝓕 ψ) u).re
  have hKψ_mass : (∫ u : E2, Kψ u) = 1 := by
    let Fψ : 𝓢(E2, ℂ) := 𝓕 ψ
    have hinv : (𝓕⁻ Fψ : 𝓢(E2, ℂ)) 0 = ψ 0 :=
      congrArg (fun H : 𝓢(E2, ℂ) => H 0) (FourierTransform.fourierInv_fourier_eq ψ)
    have h0 : (𝓕⁻ Fψ : 𝓢(E2, ℂ)) 0 = ∫ u : E2, Fψ u := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq (Fψ : E2 → ℂ) 0]; simp
    rw [h0, hψ0] at hinv
    have hre := congrArg Complex.re hinv
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM (Fψ.integrable (μ := volume))
    rw [Complex.one_re] at hre
    simpa [Kψ, Fψ, Complex.reCLM_apply] using hcomm.trans hre
  let Rk (k : ℕ) : ℝ := ((s k + 1 : ℕ) : ℝ)
  let wψ (k : ℕ) (j : N₀.Site) : ℝ :=
    (∑' l : (fiberAt X (N₀.pos j)).Site,
      ∫ x in Metric.ball (0 : E2) (Rk k), Kψ ((fiberAt X (N₀.pos j)).pos l - x)) /
      (Real.pi * Rk k ^ 2)
  have hsum_P : Summable (fun j : N₀.Site => (w_lim j : ℂ) * (𝓕 g) (N₀.pos j)) :=
    Summable.of_norm_bounded (g := fun j => Wmax' * ‖(𝓕 g) (N₀.pos j)‖) (hsum_Fg.mul_left Wmax') fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn j)]
      exact mul_le_mul_of_nonneg_right ((hw_le j).trans (le_max_left _ _)) (norm_nonneg _)
  have hwψ_diff : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ j : N₀.Site, |wψ k j - w₀ (s k) j| ≤ ε :=
    transverse_avg_wψ_diff hfib_tb hs hψF hKψ_mass hWmax'_nn
      (fun k j => ⟨(hw₀_bd k j).1, (hw₀_bd k j).2.trans (le_max_right _ _)⟩)
  -- Now combine `transverse_avg_smoothed_identity` with `hwψ_diff` + `hw_pt` via dominated convergence!
  have hid_k (k : ℕ) : HasSum (fun j : N₀.Site => (wψ k j : ℂ) * (𝓕 g) (N₀.pos j)) ((1 / 2 : ℂ) * g 0) :=
    transverse_avg_smoothed_identity hbX hgX hinjN hproj hFc hFs hF_eq hFF_eq hψ0 hψF (by dsimp only [Rk]; positivity)
  have htsum_eq : (∑' j : N₀.Site, (w_lim j : ℂ) * (𝓕 g) (N₀.pos j)) = (1 / 2 : ℂ) * g 0 := by
    have hpt_c (j : N₀.Site) : Tendsto (fun k : ℕ => (wψ k j : ℂ)) atTop (𝓝 (w_lim j : ℂ)) := by
      have hreal : Tendsto (fun k : ℕ => wψ k j) atTop (𝓝 (w_lim j)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp (hw_pt j) (ε / 2) (by positivity)
        obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (hwψ_diff (ε / 2) (by positivity))
        refine ⟨max K1 K2, fun k hk => ?_⟩
        have h1 := hK1 k ((le_max_left K1 K2).trans hk)
        have h2 := hK2 k ((le_max_right K1 K2).trans hk) j
        rw [Real.dist_eq] at h1 ⊢
        have htri : |wψ k j - w_lim j| ≤ |wψ k j - w₀ (s k) j| + |w₀ (s k) j - w_lim j| := by
          have : wψ k j - w_lim j = (wψ k j - w₀ (s k) j) + (w₀ (s k) j - w_lim j) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hbd_c : ∀ᶠ k in atTop, ∀ j : N₀.Site, ‖(wψ k j : ℂ)‖ ≤ Wmax' + 1 := by
      filter_upwards [hwψ_diff 1 zero_lt_one] with k hk j
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_le.mp (hk j)
      have h2 := (hw₀_bd (s k) j).1
      have h3 := (hw₀_bd (s k) j).2.trans (le_max_right Wmax _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ha_c (j : N₀.Site) : ‖(w_lim j : ℂ)‖ ≤ Wmax' + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw_nn j)]
      linarith [(hw_le j).trans (le_max_left _ ((MX : ℝ) * 49 / Real.pi))]
    have htend : Tendsto (fun k : ℕ => ∑' j : N₀.Site, (wψ k j : ℂ) * (𝓕 g) (N₀.pos j))
        atTop (𝓝 (∑' j : N₀.Site, (w_lim j : ℂ) * (𝓕 g) (N₀.pos j))) :=
      tendsto_tsum_mul_of_dom' (by linarith) hsum_Fg hbd_c ha_c hpt_c
    have htend_const : Tendsto (fun k : ℕ => ∑' j : N₀.Site, (wψ k j : ℂ) * (𝓕 g) (N₀.pos j))
        atTop (𝓝 ((1 / 2 : ℂ) * g 0)) := by
      simp_rw [fun k => (hid_k k).tsum_eq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend htend_const
  push_cast; rw [← htsum_eq]; exact hsum_P.hasSum

/-- Horizontal averaging construction (Section 3):
Given `X` (`TranslationBounded`, `UnitGap`) projecting into a simple `TranslationBounded` planar
support `N₀`, there exists a sequence of disk radii `R_k → ∞` such that the raw fiber densities
`w_k(j) = #((fiberAt X (N₀.pos j)).window R_k) / (π R_k²)` converge pointwise to weights `w_∞(j)`
making `P_∞ = (N₀, w_∞)` a `MassBounded` weighted measure with `UnitGap (1 / 2)`! -/
private theorem transverse_avg_unitGap
    {X : Config} {N₀ : Config2}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hbN : N₀.TranslationBounded) (hinjN : Function.Injective N₀.pos)
    (hproj : ∀ i : X.Site, ∃ j : N₀.Site, projY (X.pos i) = N₀.pos j) :
    ∃ (s : ℕ → ℕ) (w : N₀.Site → ℝ) (hw : ∀ j, 0 ≤ w j),
      StrictMono s ∧
      (PlanarWeighted.mk N₀ w hw).MassBounded ∧
      (PlanarWeighted.mk N₀ w hw).UnitGap (1 / 2) ∧
      ∀ j : N₀.Site,
        Tendsto (fun k : ℕ =>
          (((fiberAt X (N₀.pos j)).window ((s k + 1 : ℕ) : ℝ)).card : ℝ) /
            (Real.pi * ((s k + 1 : ℕ) : ℝ) ^ 2))
          atTop (𝓝 (w j)) := by
  have ⟨MX, hMX⟩ := hbX
  have hfib_tb (y : E2) (u : E2) : (((fiberAt X y).translate u).window 1).card ≤ MX := by
    let t4 : E4 := combine2 u (-y)
    have hsub : (((fiberAt X y).translate u).window 1).image Subtype.val ⊆ (X.translate t4).window 1 := by
      intro i hi
      obtain ⟨⟨i', hi'⟩, hmem, rfl⟩ := Finset.mem_image.mp hi
      refine Config.mem_window.mpr ?_
      have hlt := Config2.mem_window.mp hmem
      change ‖projX (X.pos i') + u‖ < 1 at hlt
      have hsq : ‖X.pos i' + t4‖ ^ 2 = ‖projX (X.pos i') + u‖ ^ 2 + ‖projY (X.pos i') - y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Fin.sum_univ_two, t4, combine2, projX, projY,
          PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Real.norm_eq_abs, sq_abs]; ring
      rw [hi', sub_self, norm_zero, zero_pow (by norm_num), add_zero] at hsq
      change ‖X.pos i' + t4‖ < 1
      nlinarith [norm_nonneg (X.pos i' + t4), norm_nonneg (projX (X.pos i') + u)]
    rw [← Finset.card_image_of_injective (((fiberAt X y).translate u).window 1) Subtype.val_injective]
    exact (Finset.card_le_card hsub).trans (hMX t4)
  let w₀ (k : ℕ) (j : N₀.Site) : ℝ :=
    (((fiberAt X (N₀.pos j)).window ((k + 1 : ℕ) : ℝ)).card : ℝ) /
      (Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hfib_disk_le (y : E2) (R : ℝ) (hR : 1 ≤ R) :
      (((fiberAt X y).window R).card : ℝ) ≤ (MX : ℝ) * (2 * R + 5) ^ 2 :=
    config2_disk_card_le (hfib_tb y) hR
  let Wmax : ℝ := (MX : ℝ) * 49 / Real.pi
  have hw₀_bd (k : ℕ) (j : N₀.Site) : 0 ≤ w₀ k j ∧ w₀ k j ≤ Wmax := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    dsimp only [w₀, Wmax]
    have hR1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 := hfib_disk_le (N₀.pos j) ((k + 1 : ℕ) : ℝ) hR1
    have h2 : (2 * ((k + 1 : ℕ) : ℝ) + 5) ^ 2 ≤ 49 * ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h3 : (((fiberAt X (N₀.pos j)).window ((k + 1 : ℕ) : ℝ)).card : ℝ) ≤
        (MX : ℝ) * 49 * ((k + 1 : ℕ) : ℝ) ^ 2 := h1.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) MX])
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    nlinarith [Real.pi_pos]
  have : Countable N₀.Site := by
    have hcov : (Set.univ : Set N₀.Site) = ⋃ m : ℕ, (N₀.window (m : ℝ) : Set N₀.Site) := by
      ext j; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_coe, Config2.mem_window, true_iff]
      exact exists_nat_gt ‖N₀.pos j‖
    have hsc : (Set.univ : Set N₀.Site).Countable := by
      rw [hcov]; exact Set.countable_iUnion fun m => (N₀.window (m : ℝ)).countable_toSet
    exact Set.countable_univ_iff.mp hsc
  let Kset : Set (N₀.Site → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) Wmax
  have hK_comp : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨w_lim, hw_mem, s, hs, hw_lim_t⟩ := hK_comp.tendsto_subseq (x := w₀) (fun k j _ => hw₀_bd k j)
  have hw_pt (j : N₀.Site) : Tendsto (fun k => w₀ (s k) j) atTop (𝓝 (w_lim j)) :=
    tendsto_pi_nhds.mp hw_lim_t j
  have hw_nn (j : N₀.Site) : 0 ≤ w_lim j := (hw_mem j (Set.mem_univ _)).1
  have hw_le (j : N₀.Site) : w_lim j ≤ Wmax := (hw_mem j (Set.mem_univ _)).2
  have hP_mb : (PlanarWeighted.mk N₀ w_lim hw_nn).MassBounded := by
    have ⟨MN, hMN⟩ := hbN
    refine ⟨(MN : ℝ) * Wmax, mul_nonneg (Nat.cast_nonneg MN) (by dsimp only [Wmax]; positivity), fun t => ?_⟩
    calc (∑ j ∈ (N₀.translate t).window 1, w_lim j)
        ≤ ∑ _j ∈ (N₀.translate t).window 1, Wmax := Finset.sum_le_sum fun j _ => hw_le j
      _ = (((N₀.translate t).window 1).card : ℝ) * Wmax := by simp
      _ ≤ (MN : ℝ) * Wmax := mul_le_mul_of_nonneg_right (by exact_mod_cast hMN t) (by dsimp only [Wmax]; positivity)
  have hP_gap := transverse_avg_unitGap_gap hbX hgX hbN hinjN hproj hfib_tb hs hw_nn hw_le hw_pt
  exact ⟨s, w_lim, hw_nn, hs, hP_mb, hP_gap, hw_pt⟩

private theorem planarWindowError_integrableOn_ball
    (f : 𝓢(E2, ℂ)) (ρ : ℝ) (P : PlanarWeighted) (R s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t => planarWindowError f ρ P R t) (Metric.ball (0 : E2) s) volume := by
  let W : Finset P.N.Site := P.N.window (s + R)
  have hvol_ne : volume (Metric.ball (0 : E2) s) ≠ ⊤ := by
    rw [volume_ball_e2' 0 hs.le]; exact ENNReal.ofReal_lt_top.ne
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

/-- Shared Section 3 closing step: given a `PlanarWeighted` `P` with `UnitGap (1 / 2)` whose
`planarWindowError` averages to `0`, extract a translated vague limit `X_lim` of `X` projecting
into a triangular lattice of minimum `2 / √3`. -/
private theorem vague_triangular_of_avg_zero
    (hPack : PlanarPackingCert)
    {X : Config} {P : PlanarWeighted}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hbN : P.N.TranslationBounded) (hmP : P.MassBounded) (hgP : P.UnitGap (1 / 2))
    (hproj : ∀ i : X.Site, ∃ j : P.N.Site, projY (X.pos i) = P.N.pos j)
    (havg : ∀ (f : 𝓢(E2, ℂ)),
      (∀ x : E2, (f x).im = 0) →
      (f 0).re = 2 / Real.sqrt 3 →
      (∀ x : E2, 1 ≤ ‖x‖ → (f x).re ≤ 0) →
      ((𝓕 f) 0).re = 1 →
      (∀ ξ : E2, ((𝓕 f) ξ).im = 0 ∧ 0 ≤ ((𝓕 f) ξ).re) →
      ∀ R : ℝ, 0 < R →
        Tendsto (fun s : ℝ =>
          (∫ t in Metric.ball (0 : E2) s, planarWindowError f (1 / 2) P R t) / (Real.pi * s ^ 2))
          atTop (𝓝 0)) :
    ∃ (t : ℕ → E4) (X_lim : Config) (b : Fin 2 → E2),
      Config.Vague (fun k => X.translate (t k)) X_lim ∧
      X_lim.TranslationBounded ∧ X_lim.UnitGap ∧
      IsTriangularLattice2 b (2 / Real.sqrt 3) ∧
      (∀ i : X_lim.Site, ∃ n : Fin 2 → ℤ, projY (X_lim.pos i) = shift2 b n) := by
  obtain ⟨f, hf_real, _, hf0, hf_le, hF0, hF_nn, hF_zeros⟩ := hPack
  have havg_f := havg f hf_real hf0 hf_le hF0 hF_nn
  -- Step 1: For each `k : ℕ`, pick `y k : E2` with `planarWindowError f (1 / 2) P (k + 1) (y k) < 1 / (k + 1)`!
  have hy_ex (k : ℕ) : ∃ y : E2, planarWindowError f (1 / 2) P ((k + 1 : ℕ) : ℝ) y < 1 / ((k : ℝ) + 1) := by
    have ht := havg_f ((k + 1 : ℕ) : ℝ) (by positivity)
    have hev := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))).and
      (eventually_gt_atTop (0 : ℝ))
    obtain ⟨s, hs_lt, hs_pos⟩ := hev.exists
    by_contra hall; push Not at hall
    have hge_int : (1 / ((k : ℝ) + 1)) * (Real.pi * s ^ 2) ≤
        ∫ t in Metric.ball (0 : E2) s, planarWindowError f (1 / 2) P ((k + 1 : ℕ) : ℝ) t := by
      have h1 : (∫ _t in Metric.ball (0 : E2) s, (1 / ((k : ℝ) + 1))) =
          (1 / ((k : ℝ) + 1)) * (Real.pi * s ^ 2) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_ball_e2' 0 hs_pos.le,
          ENNReal.toReal_ofReal (by positivity), mul_comm]
      rw [← h1]
      have hint : IntegrableOn (fun t => planarWindowError f (1 / 2) P ((k + 1 : ℕ) : ℝ) t)
          (Metric.ball (0 : E2) s) volume :=
        planarWindowError_integrableOn_ball f (1 / 2) P ((k + 1 : ℕ) : ℝ) s hs_pos
      exact MeasureTheory.setIntegral_mono_on (integrableOn_const (by
        rw [volume_ball_e2' 0 hs_pos.le]; exact ENNReal.ofReal_lt_top.ne))
        hint Metric.isOpen_ball.measurableSet fun t _ => hall t
    have := (div_lt_iff₀ (show (0 : ℝ) < Real.pi * s ^ 2 by positivity)).mp hs_lt
    linarith
  choose y hy using hy_ex
  -- Step 2: Compactness of `P.translate (-y k)` gives `Q_lim` with zero `planarWindowError` → triangular lattice!
  obtain ⟨MN, hMN⟩ := hbN
  obtain ⟨MP, hMP0, hMP⟩ := hmP
  have hQ_count (j : ℕ) : ∃ B : ℕ, ∀ k : ℕ, ((P.translate (-y k)).N.window (j : ℝ)).card ≤ B := by
    refine ⟨MN * (2 * (j + 1) + 5) ^ 2, fun k => ?_⟩
    have htr (u : E2) : (((P.translate (-y k)).N.translate u).window 1).card ≤ MN := by
      have heq : ((P.translate (-y k)).N.translate u).window 1 = (P.N.translate (u - y k)).window 1 := by
        ext i; exact (Config2.mem_window (N := (P.translate (-y k)).N.translate u)).trans
          ((show ‖P.N.pos i + -y k + u‖ < 1 ↔ ‖P.N.pos i + (u - y k)‖ < 1 by
            have : P.N.pos i + -y k + u = P.N.pos i + (u - y k) := by abel
            rw [this]).trans (Config2.mem_window (N := P.N.translate (u - y k))).symm)
      rw [heq]; exact hMN _
    have hsub_j : (P.translate (-y k)).N.window (j : ℝ) ⊆ (P.translate (-y k)).N.window ((j + 1 : ℕ) : ℝ) := fun i hi =>
      Config2.mem_window.mpr ((Config2.mem_window.mp hi).trans (by push_cast; linarith))
    have h1 := config2_disk_card_le htr (R := ((j + 1 : ℕ) : ℝ)) (by push_cast; linarith)
    have h2 : (((P.translate (-y k)).N.window (j : ℝ)).card : ℝ) ≤ (MN : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) + 5) ^ 2 :=
      (by exact_mod_cast Finset.card_le_card hsub_j : (((P.translate (-y k)).N.window (j : ℝ)).card : ℝ) ≤ _).trans h1
    exact_mod_cast h2
  have hQ_wbd (k : ℕ) (i : (P.translate (-y k)).N.Site) : (P.translate (-y k)).w i ≤ MP := by
    have hi : i ∈ (P.N.translate (-P.N.pos i)).window 1 := Config2.mem_window.mpr (by
      change ‖P.N.pos i + -P.N.pos i‖ < 1; simp)
    exact (Finset.single_le_sum (fun j _ => P.w_nonneg j) hi).trans (hMP (-P.N.pos i))
  obtain ⟨s₁, Q_lim, hs₁, hvQ⟩ := vague_compact_weighted_2d hQ_count ⟨MP, hQ_wbd⟩
  have hQ_mb : Q_lim.MassBounded := by
    refine ⟨MP, hMP0, PlanarWeighted.MassBounded.of_vague_le hMP0 hvQ fun k t => ?_⟩
    have heq : ((P.translate (-y (s₁ k))).N.translate t).window 1 = (P.N.translate (t - y (s₁ k))).window 1 := by
      ext i; exact (Config2.mem_window (N := (P.translate (-y (s₁ k))).N.translate t)).trans
        ((show ‖P.N.pos i + -y (s₁ k) + t‖ < 1 ↔ ‖P.N.pos i + (t - y (s₁ k))‖ < 1 by
          have : P.N.pos i + -y (s₁ k) + t = P.N.pos i + (t - y (s₁ k)) := by abel
          rw [this]).trans (Config2.mem_window (N := P.N.translate (t - y (s₁ k)))).symm)
    change (∑ i ∈ ((P.translate (-y (s₁ k))).N.translate t).window 1, P.w i) ≤ MP
    rw [heq]; exact hMP _
  have hQ_tb : Q_lim.N.TranslationBounded := by
    refine ⟨MN, fun t => ?_⟩
    have hv_of : PlanarWeighted.Vague (fun k => PlanarWeighted.ofConfig2 ((P.translate (-y (s₁ k))).N))
        (PlanarWeighted.ofConfig2 Q_lim.N) :=
      ⟨hvQ.1, fun f hc hfc => by simpa [PlanarWeighted.ofConfig2] using hvQ.1 f hc hfc⟩
    have hle := PlanarWeighted.MassBounded.of_vague_le (Nat.cast_nonneg MN) hv_of (fun k u => by
      have heq : ((P.translate (-y (s₁ k))).N.translate u).window 1 = (P.N.translate (u - y (s₁ k))).window 1 := by
        ext i; exact (Config2.mem_window (N := (P.translate (-y (s₁ k))).N.translate u)).trans
          ((show ‖P.N.pos i + -y (s₁ k) + u‖ < 1 ↔ ‖P.N.pos i + (u - y (s₁ k))‖ < 1 by
            have : P.N.pos i + -y (s₁ k) + u = P.N.pos i + (u - y (s₁ k)) := by abel
            rw [this]).trans (Config2.mem_window (N := P.N.translate (u - y (s₁ k)))).symm)
      change (∑ _i ∈ ((P.translate (-y (s₁ k))).N.translate u).window 1, (1 : ℝ)) ≤ (MN : ℝ)
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, heq]
      exact_mod_cast hMN (u - y (s₁ k))) t
    change (∑ _i ∈ (Q_lim.N.translate t).window 1, (1 : ℝ)) ≤ (MN : ℝ) at hle
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    exact_mod_cast hle
  have hQ_gap : Q_lim.UnitGap (1 / 2) :=
    PlanarWeighted.UnitGap.of_vague hMP0 hvQ (fun k t => by
      have heq : ((P.translate (-y (s₁ k))).N.translate t).window 1 = (P.N.translate (t - y (s₁ k))).window 1 := by
        ext i; exact (Config2.mem_window (N := (P.translate (-y (s₁ k))).N.translate t)).trans
          ((show ‖P.N.pos i + -y (s₁ k) + t‖ < 1 ↔ ‖P.N.pos i + (t - y (s₁ k))‖ < 1 by
            have : P.N.pos i + -y (s₁ k) + t = P.N.pos i + (t - y (s₁ k)) := by abel
            rw [this]).trans (Config2.mem_window (N := P.N.translate (t - y (s₁ k)))).symm)
      change (∑ i ∈ ((P.translate (-y (s₁ k))).N.translate t).window 1, P.w i) ≤ MP
      rw [heq]; exact hMP _) (fun k => hgP.translate (-y (s₁ k)))
  have hQ_van (R : ℝ) (hR : 0 < R) :
      Tendsto (fun k => planarWindowError f (1 / 2) (P.translate (-y (s₁ k))) R 0) atTop (𝓝 0) := by
    have hnn (k : ℕ) : 0 ≤ planarWindowError f (1 / 2) (P.translate (-y (s₁ k))) R 0 := by
      unfold planarWindowError
      exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF_nn _).2)
    have hupper : ∀ᶠ k in atTop,
        planarWindowError f (1 / 2) (P.translate (-y (s₁ k))) R 0 ≤ 1 / ((s₁ k : ℝ) + 1) := by
      obtain ⟨K, hK⟩ := exists_nat_gt R
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
      have hR_le : R ≤ ((s₁ k + 1 : ℕ) : ℝ) := by
        have : (K : ℝ) ≤ (s₁ k : ℝ) := by exact_mod_cast hk.trans (hs₁.id_le k)
        push_cast; linarith
      have hsub_w : ((P.translate (-y (s₁ k))).translate (-0)).N.window R ⊆
          (P.translate (-y (s₁ k))).N.window ((s₁ k + 1 : ℕ) : ℝ) := by
        intro i hi; refine Config2.mem_window.mpr ?_
        have h1 := Config2.mem_window.mp hi
        change ‖P.N.pos i + -y (s₁ k) + -0‖ < R at h1
        change ‖P.N.pos i + -y (s₁ k)‖ < ((s₁ k + 1 : ℕ) : ℝ)
        simpa using h1.trans_le hR_le
      have hmono : planarWindowError f (1 / 2) (P.translate (-y (s₁ k))) R 0 ≤
          planarWindowError f (1 / 2) P ((s₁ k + 1 : ℕ) : ℝ) (y (s₁ k)) := by
        unfold planarWindowError
        refine add_le_add
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_w fun _ _ _ => abs_nonneg _)
          ((Finset.sum_le_sum_of_subset_of_nonneg hsub_w fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => (hF_nn _).2).trans' ?_)
        refine Finset.sum_le_sum fun i hi => ?_
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i hsub_w)
          fun _ _ _ => (hF_nn _).2).trans_eq' ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (P.N.pos i + -y (s₁ k)) - (P.N.pos j + -y (s₁ k)) = P.N.pos i - P.N.pos j := by abel
        simp [PlanarWeighted.translate, Config2.translate, this]
      exact hmono.trans (hy (s₁ k)).le
    have hinv0 : Tendsto (fun k => (1 : ℝ) / ((s₁ k : ℝ) + 1)) atTop (𝓝 0) := by
      have hnat : Tendsto (fun k => ((s₁ k : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hs₁.tendsto_atTop).atTop_add tendsto_const_nhds
      have hcomp : Tendsto (fun k => ((s₁ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hnat
      simpa only [one_div] using hcomp
    exact squeeze_zero' (Eventually.of_forall hnn) hupper hinv0
  have hQ_zero := zero_window_error_of_vague_tendsto hvQ f (by linarith) hF_nn hQ_van
  obtain ⟨y₀, b, eQ, htri, hQ_pos, _⟩ :=
    triangular_of_zero_window_error (by norm_num) hQ_tb hQ_mb hQ_gap f hF0 hF_nn hF_zeros hQ_zero
  -- Step 3: Extract a vaguely convergent subsequence of `X.translate (combine2 0 (-y (s₁ k) - y₀))`!
  obtain ⟨MX, hMX⟩ := hbX
  let t4 (k : ℕ) : E4 := combine2 0 (-y (s₁ k) - y₀)
  have hX_bd (j : ℕ) : ∃ B : ℕ, ∀ k : ℕ, ((X.translate (t4 k)).window (j : ℝ)).card ≤ B := by
    refine ⟨256 * (MX + 1) * (1 + j) ^ 4, fun k => ?_⟩
    have htr : ∀ u : E4, (((X.translate (t4 k)).translate u).window 1).card ≤ MX := by
      intro u; rw [Config.translate_add]; exact hMX _
    have h1 := Config.TranslationBounded.poly_window_explicit (X := X.translate (t4 k)) (N := MX) htr j
    exact_mod_cast h1
  obtain ⟨s₂, X_lim, hs₂, hvX⟩ := vague_compact_counting hX_bd
  have hb_lim : X_lim.TranslationBounded :=
    Config.TranslationBounded.of_vague hvX (fun k u => by
      dsimp only [Function.comp_apply]; rw [Config.translate_add]; exact hMX _)
  have hg_lim : X_lim.UnitGap :=
    Config.UnitGap.of_vague hvX (fun k u => by
      dsimp only [Function.comp_apply]; rw [Config.translate_add]; exact hMX _)
      (fun k => hgX.translate _)
  -- Every site of `X_lim` projects into `shift2 b (ℤ²)` (since `(P.translate (-y (s₁ (s₂ k)) - y₀)).N → Q_lim.N.translate (-y₀)`)!
  have hproj_lim : ∀ i : X_lim.Site, ∃ n : Fin 2 → ℤ, projY (X_lim.pos i) = shift2 b n := by
    intro i
    suffices hmem : ∃ j : Q_lim.N.Site, projY (X_lim.pos i) + y₀ = Q_lim.N.pos j by
      obtain ⟨j, hj⟩ := hmem
      refine ⟨eQ j, ?_⟩
      have h1 : projY (X_lim.pos i) + y₀ = y₀ + shift2 b (eQ j) := hj.trans (hQ_pos j)
      have h2 : projY (X_lim.pos i) = (projY (X_lim.pos i) + y₀) - y₀ := by abel
      rw [h2, h1]; abel
    by_contra hnot; push Not at hnot
    let p : E2 := projY (X_lim.pos i) + y₀
    let near : Finset E2 := (Q_lim.N.window (‖p‖ + 1)).image Q_lim.N.pos
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ j : Q_lim.N.Site, 2 * δ ≤ dist (Q_lim.N.pos j) p := by
      by_cases hne : near.Nonempty
      · obtain ⟨q₀, hq₀, hmin⟩ := near.exists_min_image (fun q => dist q p) hne
        obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hq₀
        refine ⟨min (1 / 4) (dist (Q_lim.N.pos j₀) p / 2), lt_min (by norm_num) (by
          have := dist_pos.mpr (Ne.symm (hnot j₀)); linarith), fun j => ?_⟩
        by_cases hwin : j ∈ Q_lim.N.window (‖p‖ + 1)
        · linarith [min_le_right (1 / 4) (dist (Q_lim.N.pos j₀) p / 2), hmin _ (Finset.mem_image_of_mem _ hwin)]
        · have hge : ‖p‖ + 1 ≤ ‖Q_lim.N.pos j‖ := le_of_not_gt fun h => hwin (Config2.mem_window.mpr h)
          have ht := dist_triangle (Q_lim.N.pos j) p (0 : E2); simp only [dist_zero_right] at ht
          linarith [min_le_left (1 / 4) (dist (Q_lim.N.pos j₀) p / 2)]
      · refine ⟨1 / 4, by norm_num, fun j => ?_⟩
        have hwin : j ∉ Q_lim.N.window (‖p‖ + 1) := fun h => hne ⟨Q_lim.N.pos j, Finset.mem_image_of_mem _ h⟩
        have hge : ‖p‖ + 1 ≤ ‖Q_lim.N.pos j‖ := le_of_not_gt fun h => hwin (Config2.mem_window.mpr h)
        have ht := dist_triangle (Q_lim.N.pos j) p (0 : E2); simp only [dist_zero_right] at ht; linarith
    obtain ⟨δ, hδ_pos, hδ_far⟩ := hδ_ex
    let φ : E4 → ℝ := fun x => max 0 (1 - dist x (X_lim.pos i) / δ)
    have hφc : Continuous φ :=
      continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const δ))
    have hφs : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall (X_lim.pos i) δ) fun x hx => by
      rw [Metric.mem_closedBall] at hx; push Not at hx
      exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hx.le])
    have hge1 : (1 : ℝ) ≤ ∑' l : X_lim.Site, φ (X_lim.pos l) := by
      have hfin : (Function.support fun l : X_lim.Site => φ (X_lim.pos l)).Finite :=
        (X_lim.finite (‖X_lim.pos i‖ + δ + 1)).subset fun l hl => by
          change φ (X_lim.pos l) ≠ 0 at hl; change ‖X_lim.pos l‖ < ‖X_lim.pos i‖ + δ + 1
          have hlt : dist (X_lim.pos l) (X_lim.pos i) < δ := by
            by_contra hge; push Not at hge; exact hl (max_eq_left (by linarith [(one_le_div hδ_pos).mpr hge]))
          have ht := dist_triangle (X_lim.pos l) (X_lim.pos i) (0 : E4); simp only [dist_zero_right] at ht; linarith
      have hsum : Summable (fun l : X_lim.Site => φ (X_lim.pos l)) :=
        summable_of_ne_finset_zero (s := hfin.toFinset) fun l hl => by
          by_contra hne; exact hl (hfin.mem_toFinset.mpr hne)
      simpa [φ] using hsum.le_tsum i fun _ _ => le_max_left 0 _
    have hev_X : ∀ᶠ k in atTop, ∃ l : X.Site, dist (X.pos l + t4 (s₂ k)) (X_lim.pos i) < δ := by
      have ht := (hvX φ hφc hφs).eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ∑' l : X_lim.Site, φ (X_lim.pos l)))
      refine ht.mono fun k hk => ?_
      dsimp only [Function.comp_apply] at hk
      by_contra hall; push Not at hall
      have h0 : (∑' l : (X.translate (t4 (s₂ k))).Site, φ ((X.translate (t4 (s₂ k))).pos l)) = 0 := by
        have hfn : (fun l : (X.translate (t4 (s₂ k))).Site => φ ((X.translate (t4 (s₂ k))).pos l)) = fun _ => 0 :=
          funext fun l => max_eq_left (by
            have hl : δ ≤ dist ((X.translate (t4 (s₂ k))).pos l) (X_lim.pos i) := hall l
            linarith [(one_le_div hδ_pos).mpr hl])
        rw [hfn, tsum_zero]
      linarith
    let ψ : E2 → ℝ := fun q => max 0 (1 - dist q p / (2 * δ))
    have hψc : Continuous ψ :=
      continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const (2 * δ)))
    have hψs : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall p (2 * δ)) fun q hq => by
      rw [Metric.mem_closedBall] at hq; push Not at hq
      exact max_eq_left (by linarith [(one_le_div (by positivity : 0 < 2 * δ)).mpr hq.le])
    have hψ0 : (∑' j : Q_lim.N.Site, ψ (Q_lim.N.pos j)) = 0 := by
      have hfn : (fun j : Q_lim.N.Site => ψ (Q_lim.N.pos j)) = fun _ => 0 :=
        funext fun j => max_eq_left (by linarith [(one_le_div (by positivity : 0 < 2 * δ)).mpr (hδ_far j)])
      rw [hfn, tsum_zero]
    have hge_half : ∀ᶠ k in atTop,
        (1 / 2 : ℝ) ≤ ∑' j : (P.translate (-y (s₁ (s₂ k)))).N.Site,
          ψ ((P.translate (-y (s₁ (s₂ k)))).N.pos j) := by
      refine hev_X.mono fun k ⟨l, hl⟩ => ?_
      obtain ⟨j, hj⟩ := hproj l
      have hdist_q : dist (P.N.pos j + -y (s₁ (s₂ k))) p < δ := by
        have hdiff : (P.N.pos j + -y (s₁ (s₂ k))) - p = projY ((X.pos l + t4 (s₂ k)) - X_lim.pos i) := by
          rw [← hj]; ext m; fin_cases m <;> simp [p, t4, combine2, projY] <;> ring
        rw [dist_eq_norm, hdiff]
        have hproj_le : ∀ v : E4, ‖projY v‖ ≤ ‖v‖ := fun v => by
          have hsq : ‖projY v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp only [Fin.sum_univ_two, Fin.sum_univ_four, projY, Real.norm_eq_abs, sq_abs,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
          nlinarith [norm_nonneg (projY v), norm_nonneg v]
        exact (hproj_le _).trans_lt (by simpa [dist_eq_norm] using hl)
      have hψj : (1 / 2 : ℝ) ≤ ψ (P.N.pos j + -y (s₁ (s₂ k))) := by
        have hdiv : dist (P.N.pos j + -y (s₁ (s₂ k))) p / (2 * δ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact (by linarith : (1 / 2 : ℝ) ≤ 1 - dist (P.N.pos j + -y (s₁ (s₂ k))) p / (2 * δ)).trans (le_max_right _ _)
      have hfin : (Function.support fun j' : (P.translate (-y (s₁ (s₂ k)))).N.Site =>
          ψ ((P.translate (-y (s₁ (s₂ k)))).N.pos j')).Finite :=
        ((P.translate (-y (s₁ (s₂ k)))).N.finite (‖p‖ + 2 * δ + 1)).subset fun j' hj' => by
          change ψ _ ≠ 0 at hj'; change ‖_‖ < _
          have hlt : dist ((P.translate (-y (s₁ (s₂ k)))).N.pos j') p < 2 * δ := by
            by_contra hge; push Not at hge; exact hj' (max_eq_left (by linarith [(one_le_div (by positivity : 0 < 2 * δ)).mpr hge]))
          have ht := dist_triangle ((P.translate (-y (s₁ (s₂ k)))).N.pos j') p (0 : E2)
          simp only [dist_zero_right] at ht; linarith
      have hsum : Summable (fun j' : (P.translate (-y (s₁ (s₂ k)))).N.Site =>
          ψ ((P.translate (-y (s₁ (s₂ k)))).N.pos j')) :=
        summable_of_ne_finset_zero (s := hfin.toFinset) fun j' hj' => by
          by_contra hne; exact hj' (hfin.mem_toFinset.mpr hne)
      exact hψj.trans (hsum.le_tsum j fun _ _ => le_max_left 0 _)
    have hlim_ψ := (hvQ.1 ψ hψc hψs).comp hs₂.tendsto_atTop
    rw [hψ0] at hlim_ψ
    have := ge_of_tendsto hlim_ψ hge_half
    linarith
  exact ⟨fun k => t4 (s₂ k), X_lim, b, hvX, hb_lim, hg_lim, htri, hproj_lim⟩

/-- **Section 3, Case 1 reduction:**
If `X` is translation-bounded with `UnitGap` and projects in `projY` into a translation-bounded
planar configuration `N` of upper centered-disk density `≤ α`, then some sequence of translates of
`X` converges vaguely to a translation-bounded `UnitGap` configuration `X∞` whose `projY`-image is
contained in a triangular lattice of minimum `2 / √3`. -/
theorem section3_case1_to_triangular
    (hPack : PlanarPackingCert)
    {X : Config} {N : Config2}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hbN : N.TranslationBounded)
    (hproj : ∀ i : X.Site, ∃ j : N.Site, projY (X.pos i) = N.pos j)
    (hdens : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in atTop,
      ((N.window s).card : ℝ) / (Real.pi * s ^ 2) ≤ alpha + ε) :
    ∃ (t : ℕ → E4) (X_lim : Config) (b : Fin 2 → E2),
      Config.Vague (fun k => X.translate (t k)) X_lim ∧
      X_lim.TranslationBounded ∧ X_lim.UnitGap ∧
      IsTriangularLattice2 b (2 / Real.sqrt 3) ∧
      (∀ i : X_lim.Site, ∃ n : Fin 2 → ℤ, projY (X_lim.pos i) = shift2 b n) := by
  -- Deduplicate `N` to a simple `Config2` `N₀` on `Set.range N.pos`!
  let N₀ : Config2 :=
    { Site := Set.range N.pos
      pos := Subtype.val
      finite := fun r => by
        refine ((N.finite r).image N.pos |>.preimage Subtype.val_injective.injOn).subset ?_
        rintro ⟨y, j, rfl⟩ hy
        exact ⟨j, hy, rfl⟩ }
  have hN₀_le (t : E2) (r : ℝ) : ((N₀.translate t).window r).card ≤ ((N.translate t).window r).card := by
    have hsub : ((N₀.translate t).window r).image (fun u : N₀.Site => u.property.choose) ⊆
        (N.translate t).window r := by
      intro j hj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      refine Config2.mem_window.mpr ?_
      have h1 := Config2.mem_window.mp hu
      change ‖u.val + t‖ < r at h1
      change ‖N.pos u.property.choose + t‖ < r
      rwa [u.property.choose_spec]
    have hinj : Function.Injective (fun u : N₀.Site => u.property.choose) := by
      intro u₁ u₂ h; apply Subtype.ext
      have h' : u₁.property.choose = u₂.property.choose := h
      rw [← u₁.property.choose_spec, ← u₂.property.choose_spec, h']
    rw [← Finset.card_image_of_injective ((N₀.translate t).window r) hinj]
    exact Finset.card_le_card hsub
  have hbN₀ : N₀.TranslationBounded := by
    obtain ⟨M, hM⟩ := hbN
    exact ⟨M, fun t => (hN₀_le t 1).trans (hM t)⟩
  have hproj₀ : ∀ i : X.Site, ∃ j : N₀.Site, projY (X.pos i) = N₀.pos j := fun i => by
    obtain ⟨j, hj⟩ := hproj i; exact ⟨⟨N.pos j, j, rfl⟩, hj⟩
  obtain ⟨_, w_lim, hw_nn, _, hPmb, hPgap, _⟩ :=
    transverse_avg_unitGap hbX hgX hbN₀ Subtype.val_injective hproj₀
  let P : PlanarWeighted := ⟨N₀, w_lim, hw_nn⟩
  have hP_case1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in atTop,
      ((P.N.window s).card : ℝ) / (Real.pi * s ^ 2) ≤ alpha + ε := by
    intro ε hε
    refine ((hdens ε hε).and (eventually_gt_atTop (0 : ℝ))).mono fun s ⟨hs, hs0⟩ => ?_
    have hle : ((N₀.window s).card : ℝ) ≤ ((N.window s).card : ℝ) := by
      have := hN₀_le 0 s
      have h1 : (N₀.translate 0).window s = N₀.window s := by
        ext i; exact (Config2.mem_window (N := N₀.translate 0)).trans
          ((show ‖i.val + 0‖ < s ↔ ‖i.val‖ < s by rw [add_zero]).trans (Config2.mem_window (N := N₀)).symm)
      have h2 : (N.translate 0).window s = N.window s := by
        ext i; exact (Config2.mem_window (N := N.translate 0)).trans
          ((show ‖N.pos i + 0‖ < s ↔ ‖N.pos i‖ < s by rw [add_zero]).trans (Config2.mem_window (N := N)).symm)
      rw [h1, h2] at this; exact_mod_cast this
    exact (div_le_div_of_nonneg_right hle (by positivity)).trans hs
  exact vague_triangular_of_avg_zero hPack hbX hgX hbN₀ hPmb hPgap hproj₀
    (fun f hf_real hf0 hf_le hF0 hF_nn R hR =>
      planar_window_error_avg_zero_case1 (by norm_num) hbN₀ hPmb hPgap hP_case1
        f hf_real hf0 hf_le hF0 hF_nn R hR)

/-- **Section 3, Case 2 reduction:**
If `X` is translation-bounded with `UnitGap` and satisfies `PlanarBravaisLayers X (√3)` (already
aligned with `O = id`), then some sequence of translates of `X` converges vaguely to a
translation-bounded `UnitGap` configuration `X∞` whose `projY`-image is contained in a triangular
lattice of minimum `2 / √3`. -/
theorem section3_case2_to_triangular
    (hPack : PlanarPackingCert)
    {X : Config}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (I : Type) (y p : I → E2) (bL : I → Fin 2 → E2)
    (e : I × (Fin 2 → ℤ) ≃ X.Site)
    (hbL : ∀ i, LinearIndependent ℝ (bL i) ∧ covol2 (bL i) ≤ Real.sqrt 3)
    (hpos : ∀ i n, X.pos (e (i, n)) = combine2 (p i + shift2 (bL i) n) (y i)) :
    ∃ (t : ℕ → E4) (X_lim : Config) (b : Fin 2 → E2),
      Config.Vague (fun k => X.translate (t k)) X_lim ∧
      X_lim.TranslationBounded ∧ X_lim.UnitGap ∧
      IsTriangularLattice2 b (2 / Real.sqrt 3) ∧
      (∀ i : X_lim.Site, ∃ n : Fin 2 → ℤ, projY (X_lim.pos i) = shift2 b n) := by
  have ⟨MX, hMX⟩ := hbX
  have hred (i : I) := exists_reduced_basis2 (hbL i).1
  choose r hr_lin hr_range hr_cov hr_le hr_in0 hr_inhalf hr_min using hred
  let c0 : ℝ := 1 / ((MX : ℝ) + 1)
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  have hr0_ge (i : I) : c0 ≤ ‖r i 0‖ := by
    by_contra hlt; push Not at hlt
    have hmem (m : ℕ) : (m : ℝ) • r i 0 ∈ Set.range (shift2 (bL i)) := by
      rw [← hr_range i]; exact ⟨![(m : ℤ), 0], by simp [shift2]⟩
    choose nm hnm using hmem
    let pts : Fin (MX + 1) → X.Site := fun m => e (i, nm m.val)
    have hpts_inj : Function.Injective pts := by
      intro m₁ m₂ h
      have h1 : nm m₁.val = nm m₂.val := congrArg Prod.snd (e.injective h)
      have h2 : ((m₁.val : ℝ) • r i 0) = ((m₂.val : ℝ) • r i 0) := by rw [← hnm m₁.val, ← hnm m₂.val, h1]
      have hr0_ne : r i 0 ≠ 0 := fun h0 => by
        have := det2_ne_zero_of_linIndep (hr_lin i); simp [det2, h0] at this
      have h3 : (m₁.val : ℝ) = (m₂.val : ℝ) := smul_left_injective ℝ hr0_ne h2
      exact Fin.ext (by exact_mod_cast h3)
    let t4 : E4 := -combine2 (p i) (y i)
    have hsub : Finset.univ.image pts ⊆ (X.translate t4).window 1 := by
      intro s hs; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hs
      refine Config.mem_window.mpr ?_
      change ‖X.pos (e (i, nm m.val)) + -combine2 (p i) (y i)‖ < 1
      rw [hpos i (nm m.val), hnm m.val]
      have hdiff : combine2 (p i + (m.val : ℝ) • r i 0) (y i) + -combine2 (p i) (y i) =
          combine2 ((m.val : ℝ) • r i 0) 0 := by ext j; fin_cases j <;> simp [combine2]
      rw [hdiff]
      have hsq : ‖combine2 ((m.val : ℝ) • r i 0) 0‖ ^ 2 = ((m.val : ℝ) * ‖r i 0‖) ^ 2 := by
        have hsm : ((m.val : ℝ) * ‖r i 0‖) ^ 2 = ‖(m.val : ℝ) • r i 0‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        rw [hsm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Fin.sum_univ_two, combine2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply, Real.norm_eq_abs, sq_abs]
        ring
      have hlt1 : (m.val : ℝ) * ‖r i 0‖ < 1 := by
        by_cases hM0 : MX = 0
        · have hm0 : m.val = 0 := by omega
          simp [hm0]
        · have hm_le : (m.val : ℝ) ≤ (MX : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
          have h1 : (m.val : ℝ) * ‖r i 0‖ ≤ (MX : ℝ) * ‖r i 0‖ := mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)
          have h2 : (MX : ℝ) * ‖r i 0‖ < (MX : ℝ) * c0 := mul_lt_mul_of_pos_left hlt (by exact_mod_cast Nat.pos_of_ne_zero hM0)
          have h3 : (MX : ℝ) * c0 ≤ 1 := by dsimp only [c0]; rw [mul_one_div, div_le_one (by positivity)]; linarith
          linarith
      nlinarith [norm_nonneg (combine2 ((m.val : ℝ) • r i 0) 0),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) m.val) (norm_nonneg (r i 0))]
    have hcard : MX + 1 ≤ ((X.translate t4).window 1).card := by
      calc MX + 1 = (Finset.univ : Finset (Fin (MX + 1))).card := by simp
        _ = (Finset.univ.image pts).card := (Finset.card_image_of_injective _ hpts_inj).symm
        _ ≤ ((X.translate t4).window 1).card := Finset.card_le_card hsub
    have := hMX t4; omega
  let M1 : ℝ := 2 * Real.sqrt 3 / c0
  have hM1_pos : 0 < M1 := by dsimp only [M1]; positivity
  have hr1_le (i : I) : ‖r i 1‖ ≤ M1 := by
    have hdet := det2_sq_eq (r i); rw [← sq_abs, ← covol2_eq_abs_det2, hr_cov i] at hdet
    have h1 : ⟪r i 0, r i 1⟫_ℝ ^ 2 ≤ ‖r i 0‖ ^ 2 * ‖r i 1‖ ^ 2 / 4 := by
      have : ⟪r i 0, r i 1⟫_ℝ ≤ ‖r i 0‖ * ‖r i 1‖ / 2 := by
        nlinarith [hr_le i, hr_inhalf i, norm_nonneg (r i 0), norm_nonneg (r i 1)]
      nlinarith [hr_in0 i]
    have h2 : (3 / 4 : ℝ) * ‖r i 0‖ ^ 2 * ‖r i 1‖ ^ 2 ≤ Real.sqrt 3 ^ 2 := by
      have hc := (hbL i).2; nlinarith [covol2_pos_of_linIndep (hbL i).1]
    have h3 : (1 / 4 : ℝ) * c0 ^ 2 * ‖r i 1‖ ^ 2 ≤ Real.sqrt 3 ^ 2 := by
      have : c0 ^ 2 ≤ ‖r i 0‖ ^ 2 := by nlinarith [hr0_ge i]
      nlinarith [sq_nonneg ‖r i 1‖]
    have h4 : c0 * ‖r i 1‖ ≤ 2 * Real.sqrt 3 := by nlinarith [norm_nonneg (r i 1), show (0 : ℝ) < Real.sqrt 3 by positivity]
    exact (le_div_iff₀ hc0_pos).mpr (by linarith)
  -- Every layer `i : I` has a point within `2 * M1` of `0` horizontally!
  have hlayer_near0 (i : I) : ∃ n : Fin 2 → ℤ, ‖p i + shift2 (bL i) n‖ ≤ 2 * M1 := by
    let d := dualBasis2 (r i)
    let α0 := ⟪-p i, d 0⟫_ℝ; let α1 := ⟪-p i, d 1⟫_ℝ
    have hdec : -p i = α0 • r i 0 + α1 • r i 1 := by
      have hd := det2_ne_zero_of_linIndep (dualBasis2_linIndep (hr_lin i))
      let w := -p i - (α0 • r i 0 + α1 • r i 1)
      have hw0 : ⟪w, d 0⟫_ℝ = 0 := by
        simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          d, dualBasis2_inner (hr_lin i), α0]; norm_num
      have hw1 : ⟪w, d 1⟫_ℝ = 0 := by
        simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          d, dualBasis2_inner (hr_lin i), α1]; norm_num
      have e0 : w 0 * d 0 0 + w 1 * d 0 1 = 0 := by simpa [inner_e2] using hw0
      have e1 : w 0 * d 1 0 + w 1 * d 1 1 = 0 := by simpa [inner_e2] using hw1
      have h0 : w 0 * det2 d = 0 := by unfold det2; linear_combination d 1 1 * e0 - d 0 1 * e1
      have h1 : w 1 * det2 d = 0 := by unfold det2; linear_combination -d 1 0 * e0 + d 0 0 * e1
      exact sub_eq_zero.mp (by ext j; fin_cases j <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hd)
    have hmem : shift2 (r i) ![⌊α0⌋, ⌊α1⌋] ∈ Set.range (shift2 (bL i)) := by
      rw [← hr_range i]; exact ⟨![⌊α0⌋, ⌊α1⌋], rfl⟩
    obtain ⟨n, hn⟩ := hmem
    refine ⟨n, ?_⟩
    rw [hn]
    have hdiff : p i + shift2 (r i) ![⌊α0⌋, ⌊α1⌋] = -((α0 - (⌊α0⌋ : ℝ)) • r i 0 + (α1 - (⌊α1⌋ : ℝ)) • r i 1) := by
      have h1 : p i = -(α0 • r i 0 + α1 • r i 1) := neg_eq_iff_eq_neg.mp hdec
      rw [h1]; simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one]; module
    rw [hdiff, norm_neg]
    have hf0 : 0 ≤ α0 - (⌊α0⌋ : ℝ) ∧ α0 - (⌊α0⌋ : ℝ) < 1 := ⟨Int.fract_nonneg α0, Int.fract_lt_one α0⟩
    have hf1 : 0 ≤ α1 - (⌊α1⌋ : ℝ) ∧ α1 - (⌊α1⌋ : ℝ) < 1 := ⟨Int.fract_nonneg α1, Int.fract_lt_one α1⟩
    calc ‖(α0 - (⌊α0⌋ : ℝ)) • r i 0 + (α1 - (⌊α1⌋ : ℝ)) • r i 1‖
        ≤ ‖(α0 - (⌊α0⌋ : ℝ)) • r i 0‖ + ‖(α1 - (⌊α1⌋ : ℝ)) • r i 1‖ := norm_add_le _ _
      _ = (α0 - (⌊α0⌋ : ℝ)) * ‖r i 0‖ + (α1 - (⌊α1⌋ : ℝ)) * ‖r i 1‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hf0.1, Real.norm_of_nonneg hf1.1]
      _ ≤ 1 * M1 + 1 * M1 := by nlinarith [hr_le i, hr1_le i, norm_nonneg (r i 0), norm_nonneg (r i 1)]
      _ = 2 * M1 := by ring
  -- Step 2: Build the simple, `TranslationBounded` transverse support `N₀` on `Set.range y`!
  let N₀ : Config2 :=
    { Site := Set.range y
      pos := Subtype.val
      finite := fun R => by
        let f : Set.range y → X.Site := fun u => e (u.property.choose, (hlayer_near0 u.property.choose).choose)
        have hf_inj : Function.Injective f := by
          intro u₁ u₂ h
          have hi : u₁.property.choose = u₂.property.choose := congrArg Prod.fst (e.injective h)
          apply Subtype.ext
          rw [← u₁.property.choose_spec, ← u₂.property.choose_spec, hi]
        refine ((X.finite (R + 2 * M1 + 1)).preimage hf_inj.injOn).subset fun u hu => ?_
        change ‖u.val‖ < R at hu
        change ‖X.pos (f u)‖ < R + 2 * M1 + 1
        dsimp only [f]; rw [hpos _ _, u.property.choose_spec]
        have hsq : ‖combine2 (p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose) u.val‖ ^ 2 =
            ‖p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose‖ ^ 2 + ‖u.val‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_four, Fin.sum_univ_two, combine2, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]; ring
        have h1 := (hlayer_near0 u.property.choose).choose_spec
        nlinarith [norm_nonneg (combine2 (p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose) u.val),
          norm_nonneg (p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose), norm_nonneg u.val] }
  have hbN₀ : N₀.TranslationBounded := by
    let R_cov : ℝ := 2 * M1 + 2
    let K_cov : ℕ := Nat.ceil R_cov + 1
    obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ t : E2, ((X.translate (combine2 0 t)).window R_cov).card ≤ B := by
      refine ⟨Nat.ceil ((256 * ((MX : ℝ) + 1)) * (1 + (K_cov : ℝ)) ^ 4), fun t => ?_⟩
      have htr : ∀ u : E4, (((X.translate (combine2 0 t)).translate u).window 1).card ≤ MX := by
        intro u; rw [Config.translate_add]; exact hMX _
      have hsub_w : (X.translate (combine2 0 t)).window R_cov ⊆ (X.translate (combine2 0 t)).window (K_cov : ℝ) := by
        intro s hs; refine Config.mem_window.mpr ?_
        have hlt := Config.mem_window.mp hs
        have hRK : R_cov ≤ (K_cov : ℝ) := by dsimp only [K_cov]; push_cast; linarith [Nat.le_ceil R_cov]
        exact hlt.trans_le hRK
      have hpoly := Config.TranslationBounded.poly_window_explicit (X := X.translate (combine2 0 t)) (N := MX) htr K_cov
      have hcard_le : (((X.translate (combine2 0 t)).window R_cov).card : ℝ) ≤
          (256 * ((MX : ℝ) + 1)) * (1 + (K_cov : ℝ)) ^ 4 :=
        (by exact_mod_cast Finset.card_le_card hsub_w : (((X.translate (combine2 0 t)).window R_cov).card : ℝ) ≤ _).trans hpoly
      exact_mod_cast hcard_le.trans (Nat.le_ceil _)
    refine ⟨B, fun t => ?_⟩
    let f : N₀.Site → X.Site := fun u => e (u.property.choose, (hlayer_near0 u.property.choose).choose)
    have hf_inj : Function.Injective f := fun u₁ u₂ h => Subtype.ext (by
      have hi : u₁.property.choose = u₂.property.choose := congrArg Prod.fst (e.injective h)
      rw [← u₁.property.choose_spec, ← u₂.property.choose_spec, hi])
    have hsub : ((N₀.translate t).window 1).image f ⊆ (X.translate (combine2 0 t)).window R_cov := by
      intro s hs; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      refine Config.mem_window.mpr ?_
      change ‖X.pos (f u) + combine2 0 t‖ < R_cov
      dsimp only [f]; rw [hpos _ _, u.property.choose_spec]
      have hadd : combine2 (p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose) u.val +
          combine2 0 t =
          combine2 (p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose) (u.val + t) := by
        ext j; fin_cases j <;> simp [combine2]
      rw [hadd]
      have hsq : ‖combine2 (p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose) (u.val + t)‖ ^ 2 =
          ‖p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose‖ ^ 2 + ‖u.val + t‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_four, Fin.sum_univ_two, combine2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]; ring
      have h1 := (hlayer_near0 u.property.choose).choose_spec
      have h2 := Config2.mem_window.mp hu
      change ‖u.val + t‖ < 1 at h2
      dsimp only [R_cov]
      nlinarith [norm_nonneg (combine2 (p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose) (u.val + t)),
        norm_nonneg (p u.property.choose + shift2 (bL u.property.choose) (hlayer_near0 u.property.choose).choose), norm_nonneg (u.val + t)]
    rw [← Finset.card_image_of_injective ((N₀.translate t).window 1) hf_inj]
    exact (Finset.card_le_card hsub).trans (hB t)
  have hproj₀ : ∀ s : X.Site, ∃ j : N₀.Site, projY (X.pos s) = N₀.pos j := fun s => by
    let p_s := e.symm s
    have hps : X.pos s = combine2 (p p_s.1 + shift2 (bL p_s.1) p_s.2) (y p_s.1) := by
      have := hpos p_s.1 p_s.2; rwa [Equiv.apply_symm_apply] at this
    refine ⟨⟨y p_s.1, p_s.1, rfl⟩, ?_⟩
    rw [hps]; ext j; fin_cases j <;> simp [projY, combine2, N₀]
  -- Step 3: Horizontal averaging gives `P` with `P.N = N₀`, `P.UnitGap (1 / 2)`, AND `∀ j, (1/2) / α ≤ P.w j`!
  obtain ⟨s, w_lim, hw_nn, hs, hPmb, hPgap, hPw_lim⟩ :=
    transverse_avg_unitGap hbX hgX hbN₀ Subtype.val_injective hproj₀
  let P : PlanarWeighted := ⟨N₀, w_lim, hw_nn⟩
  have hP_case2 : ∀ j : P.N.Site, (1 / 2 : ℝ) / alpha ≤ P.w j := by
    intro j
    have hj_lim := hPw_lim j
    let u : N₀.Site := j
    let i : I := u.property.choose
    have hyi : y i = u.val := u.property.choose_spec
    have hlayer_lb (R : ℝ) (hR : 2 * M1 < R) :
        (1 / Real.sqrt 3) * ((R - 2 * M1) / R) ^ 2 ≤
          (((fiberAt X u.val).window R).card : ℝ) / (Real.pi * R ^ 2) := by
      -- Fundamental parallelogram `P_i` of `r i` tiles `ℝ²` under `p i + shift2 (r i) (ℤ²)`!
      let T : E2 ≃L[ℝ] E2 :=
        LinearEquiv.toContinuousLinearEquiv
          { toFun := fun v => v 0 • r i 0 + v 1 • r i 1
            invFun := fun x => WithLp.toLp 2 ![⟪x, dualBasis2 (r i) 0⟫_ℝ, ⟪x, dualBasis2 (r i) 1⟫_ℝ]
            map_add' := fun a b => by simp only [PiLp.add_apply, add_smul]; abel
            map_smul' := fun c a => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]
            left_inv := fun v => by
              ext l; fin_cases l <;>
                simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, dualBasis2_inner (hr_lin i)] <;>
                norm_num
            right_inv := fun x => by
              have hd := det2_ne_zero_of_linIndep (dualBasis2_linIndep (hr_lin i))
              let w := (⟪x, dualBasis2 (r i) 0⟫_ℝ • r i 0 + ⟪x, dualBasis2 (r i) 1⟫_ℝ • r i 1) - x
              have hw0 : ⟪w, dualBasis2 (r i) 0⟫_ℝ = 0 := by
                simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
                  dualBasis2_inner (hr_lin i)]; norm_num
              have hw1 : ⟪w, dualBasis2 (r i) 1⟫_ℝ = 0 := by
                simp only [w, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
                  dualBasis2_inner (hr_lin i)]; norm_num
              have e0 : w 0 * dualBasis2 (r i) 0 0 + w 1 * dualBasis2 (r i) 0 1 = 0 := by simpa [inner_e2] using hw0
              have e1 : w 0 * dualBasis2 (r i) 1 0 + w 1 * dualBasis2 (r i) 1 1 = 0 := by simpa [inner_e2] using hw1
              have h0 : w 0 * det2 (dualBasis2 (r i)) = 0 := by
                unfold det2; linear_combination dualBasis2 (r i) 1 1 * e0 - dualBasis2 (r i) 0 1 * e1
              have h1 : w 1 * det2 (dualBasis2 (r i)) = 0 := by
                unfold det2; linear_combination -dualBasis2 (r i) 1 0 * e0 + dualBasis2 (r i) 0 0 * e1
              exact sub_eq_zero.mp (by ext l; fin_cases l <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hd) }
      have hdetT : |LinearMap.det ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2)| = covol2 (r i) := by
        let eb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        rw [← LinearMap.det_toMatrix eb, Matrix.det_fin_two, covol2_eq_abs_det2]
        have h00 : LinearMap.toMatrix eb eb ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 0 0 = r i 0 0 := by
          simp [LinearMap.toMatrix_apply, T, eb]
        have h01 : LinearMap.toMatrix eb eb ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 0 1 = r i 1 0 := by
          simp [LinearMap.toMatrix_apply, T, eb]
        have h10 : LinearMap.toMatrix eb eb ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 1 0 = r i 0 1 := by
          simp [LinearMap.toMatrix_apply, T, eb]
        have h11 : LinearMap.toMatrix eb eb ((T : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) 1 1 = r i 1 1 := by
          simp [LinearMap.toMatrix_apply, T, eb]
        rw [h00, h01, h10, h11]; unfold det2; congr 1; ring
      let Q0 : Set E2 := WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1)
      let P0 : Set E2 := T '' Q0
      have hQ0_meas : MeasurableSet Q0 :=
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.measurableSet_image.mpr
          (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      have hP0_meas : MeasurableSet P0 :=
        T.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hQ0_meas
      have hP0_vol : volume P0 = ENNReal.ofReal (covol2 (r i)) := by
        have hQ0_v : volume Q0 = 1 := by
          have hpre : Q0 = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
              (Set.univ.pi fun _ : Fin 2 => Set.Ico (0 : ℝ) 1) :=
            (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).toEquiv.image_eq_preimage_symm _
          rw [hpre, (PiLp.volume_preserving_toLp (Fin 2)).symm.measure_preimage
            (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
            volume_pi, Measure.pi_pi]
          simp [Real.volume_Ico]
        rw [Measure.addHaar_image_continuousLinearEquiv, hdetT, hQ0_v, mul_one]
      have hP0_norm : ∀ z ∈ P0, ‖z‖ ≤ 2 * M1 := by
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have h0 : 0 ≤ a 0 ∧ a 0 < 1 := by simpa using ha 0 (Set.mem_univ _)
        have h1 : 0 ≤ a 1 ∧ a 1 < 1 := by simpa using ha 1 (Set.mem_univ _)
        change ‖a 0 • r i 0 + a 1 • r i 1‖ ≤ 2 * M1
        calc ‖a 0 • r i 0 + a 1 • r i 1‖ ≤ ‖a 0 • r i 0‖ + ‖a 1 • r i 1‖ := norm_add_le _ _
          _ = a 0 * ‖r i 0‖ + a 1 * ‖r i 1‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.1, Real.norm_of_nonneg h1.1]
          _ ≤ 1 * M1 + 1 * M1 := by nlinarith [hr_le i, hr1_le i, norm_nonneg (r i 0), norm_nonneg (r i 1)]
          _ = 2 * M1 := by ring
      -- Every `x ∈ ball 0 (R - 2 * M1)` belongs to `(fiberAt X u.val).pos l + P0` for some `l ∈ (fiberAt X u.val).window R`!
      have hcov_ball : Metric.ball (0 : E2) (R - 2 * M1) ⊆
          ⋃ l ∈ (fiberAt X u.val).window R, (fun z => (fiberAt X u.val).pos l + z) '' P0 := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        let α := T.symm (x - p i)
        let k : Fin 2 → ℤ := ![⌊α 0⌋, ⌊α 1⌋]
        let frac : Fin 2 → ℝ := fun j => α j - (k j : ℝ)
        have hmem_b : shift2 (r i) k ∈ Set.range (shift2 (bL i)) := by rw [← hr_range i]; exact ⟨k, rfl⟩
        obtain ⟨n, hn⟩ := hmem_b
        let site : (fiberAt X u.val).Site := ⟨e (i, n), by rw [hpos i n, hyi]; ext j; fin_cases j <;> simp [projY, combine2]⟩
        have hsite_pos : (fiberAt X u.val).pos site = p i + shift2 (r i) k := by
          change projX (X.pos (e (i, n))) = _; rw [hpos i n, hn]; ext j; fin_cases j <;> simp [projX, combine2]
        have hz_mem : T (WithLp.toLp 2 frac) ∈ P0 :=
          ⟨WithLp.toLp 2 frac, ⟨frac, fun j _ => by
            fin_cases j <;> [exact ⟨Int.fract_nonneg (α 0), Int.fract_lt_one (α 0)⟩;
              exact ⟨Int.fract_nonneg (α 1), Int.fract_lt_one (α 1)⟩], rfl⟩, rfl⟩
        have hx_eq : (fiberAt X u.val).pos site + T (WithLp.toLp 2 frac) = x := by
          rw [hsite_pos]
          have hT : shift2 (r i) k + T (WithLp.toLp 2 frac) = T α := by
            change ((k 0 : ℝ) • r i 0 + (k 1 : ℝ) • r i 1) + (frac 0 • r i 0 + frac 1 • r i 1) =
              α 0 • r i 0 + α 1 • r i 1
            simp only [frac, k, Matrix.cons_val_zero, Matrix.cons_val_one]; module
          rw [add_assoc, hT, T.apply_symm_apply, add_sub_cancel]
        have hsite_win : site ∈ (fiberAt X u.val).window R := Config2.mem_window.mpr (by
          have hzn := hP0_norm _ hz_mem
          calc ‖(fiberAt X u.val).pos site‖ = ‖x - T (WithLp.toLp 2 frac)‖ := by rw [← hx_eq, add_sub_cancel_right]
            _ ≤ ‖x‖ + ‖T (WithLp.toLp 2 frac)‖ := norm_sub_le _ _
            _ < R := by linarith)
        exact Set.mem_iUnion₂.mpr ⟨site, hsite_win, T (WithLp.toLp 2 frac), hz_mem, hx_eq⟩
      have hvol_le : volume (Metric.ball (0 : E2) (R - 2 * M1)) ≤
          ∑ l ∈ (fiberAt X u.val).window R, volume ((fun z => (fiberAt X u.val).pos l + z) '' P0) :=
        (measure_mono hcov_ball).trans (measure_biUnion_finset_le _ _)
      have htile_v (l : (fiberAt X u.val).Site) :
          volume ((fun z => (fiberAt X u.val).pos l + z) '' P0) = ENNReal.ofReal (covol2 (r i)) := by
        have hpre : (fun z => (fiberAt X u.val).pos l + z) '' P0 = (fun x => -(fiberAt X u.val).pos l + x) ⁻¹' P0 := by
          ext x; simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa using hz
          · intro hx'; exact ⟨-(fiberAt X u.val).pos l + x, hx', by abel⟩
        rw [hpre, (measurePreserving_add_left volume _).measure_preimage hP0_meas.nullMeasurableSet, hP0_vol]
      simp_rw [htile_v] at hvol_le
      rw [Finset.sum_const, nsmul_eq_mul, volume_ball_e2' 0 (by linarith),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvol_le
      have hreal : Real.pi * (R - 2 * M1) ^ 2 ≤ (((fiberAt X u.val).window R).card : ℝ) * covol2 (r i) :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).mp hvol_le
      have hcov_le : covol2 (r i) ≤ Real.sqrt 3 := by rw [hr_cov i]; exact (hbL i).2
      have hreal2 : Real.pi * (R - 2 * M1) ^ 2 ≤ (((fiberAt X u.val).window R).card : ℝ) * Real.sqrt 3 :=
        hreal.trans (mul_le_mul_of_nonneg_left hcov_le (Nat.cast_nonneg _))
      have hR_pos : 0 < R := by linarith
      rw [le_div_iff₀ (by positivity)]
      have hlhs : 1 / Real.sqrt 3 * ((R - 2 * M1) / R) ^ 2 * (Real.pi * R ^ 2) =
          Real.pi * (R - 2 * M1) ^ 2 / Real.sqrt 3 := by field_simp [hR_pos.ne', (show Real.sqrt 3 ≠ 0 by positivity)]
      rw [hlhs, div_le_iff₀ (show (0 : ℝ) < Real.sqrt 3 by positivity)]
      exact hreal2
    have ht_lb : Tendsto (fun k : ℕ =>
        (1 / Real.sqrt 3) * ((((s k + 1 : ℕ) : ℝ) - 2 * M1) / ((s k + 1 : ℕ) : ℝ)) ^ 2)
        atTop (𝓝 (1 / Real.sqrt 3)) := by
      have hnat : Tendsto (fun k : ℕ => ((s k + 1 : ℕ) : ℝ)) atTop atTop := by
        simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using
          (tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      have hrat : Tendsto (fun R : ℝ => (R - 2 * M1) / R) atTop (𝓝 1) := by
        have hrew : (fun R : ℝ => (R - 2 * M1) / R) =ᶠ[atTop] fun R : ℝ => 1 - (2 * M1) * R⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; field_simp [hR.ne']
        have ht : Tendsto (fun R : ℝ => (1 : ℝ) - (2 * M1) * R⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul (2 * M1))
        exact ht.congr' hrew.symm
      simpa using ((hrat.comp hnat).pow 2).const_mul (1 / Real.sqrt 3)
    have hge_sqrt3 : 1 / Real.sqrt 3 ≤ P.w j := by
      have hev : ∀ᶠ k : ℕ in atTop,
          (1 / Real.sqrt 3) * ((((s k + 1 : ℕ) : ℝ) - 2 * M1) / ((s k + 1 : ℕ) : ℝ)) ^ 2 ≤
            (((fiberAt X u.val).window ((s k + 1 : ℕ) : ℝ)).card : ℝ) /
              (Real.pi * ((s k + 1 : ℕ) : ℝ) ^ 2) := by
        obtain ⟨K, hK⟩ := exists_nat_gt (2 * M1)
        refine Filter.eventually_atTop.mpr ⟨K, fun k hk => hlayer_lb ((s k + 1 : ℕ) : ℝ) ?_⟩
        have : (K : ℝ) ≤ (s k : ℝ) := by exact_mod_cast hk.trans (hs.id_le k)
        push_cast; linarith
      exact le_of_tendsto_of_tendsto ht_lb hj_lim hev
    have hval : (1 / 2 : ℝ) / alpha = 1 / Real.sqrt 3 := by unfold alpha; field_simp
    rwa [hval]
  exact vague_triangular_of_avg_zero hPack hbX hgX hbN₀ hPmb hPgap hproj₀
    (fun f hf_real hf0 hf_le hF0 hF_nn R hR =>
      planar_window_error_avg_zero_case2 (by norm_num) hbN₀ hPmb hPgap hP_case2
        f hf_real hf0 hf_le hF0 hF_nn R hR)

end PlanarProj
