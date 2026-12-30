-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import MarkedGaps.Foundation

/-!
# The marked square lattice
Version 1.10. Two-dimensional Poisson summation at the origin and the center of a square.

The periodization argument adapts Section 1 of Dave Goel's
`D4GaussianOptimality.Proofs.AppendixQ_Kernel` to the plane.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.SquareExample

open Filter FourierTransform MeasureTheory UnitAddTorus
open scoped InnerProductSpace SchwartzMap Topology

/-- The embedding of the two integer coordinates as a point in the plane. -/
def site (z : ℤ × ℤ) : Plane := WithLp.toLp 2 ![(z.1 : ℝ), (z.2 : ℝ)]

private lemma coords (x : Plane) (r : ℝ) (hx : ‖x‖ < r) (i : Fin 2) : |x i| < r := by
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans_lt hx

lemma finite_sites (r : ℝ) : {z | ‖site z‖ < r}.Finite := by
  have bound (n : ℤ) (hn : |(n : ℝ)| < r) : n ∈ Set.Icc ⌈-r⌉ ⌊r⌋ :=
    ⟨Int.ceil_le.mpr (abs_lt.mp hn).1.le, Int.le_floor.mpr (abs_lt.mp hn).2.le⟩
  refine ((Set.finite_Icc ⌈-r⌉ ⌊r⌋).prod (Set.finite_Icc ⌈-r⌉ ⌊r⌋)).subset ?_
  intro z hz
  exact ⟨bound _ (coords (site z) r hz 0), bound _ (coords (site z) r hz 1)⟩

/-- Unit square grid, with opposite signs on adjacent sites. -/
def grid : Marked where
  Site := ℤ × ℤ
  pos := site
  finite := finite_sites
  mark z := (-1 : ℂ) ^ (z.1 + z.2)
  unit z := by simp

/-- Each coordinate lies in a two-element integer interval. -/
theorem translationBounded : grid.TranslationBounded := by
  refine ⟨4, fun t => ?_⟩
  let I (a : ℝ) := Finset.Icc ⌊-a⌋ (⌊-a⌋ + 1)
  have bound (a : ℝ) (n : ℤ) (hn : |(n : ℝ) + a| < 1) : n ∈ I a := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hn
    unfold I
    rw [Finset.mem_Icc]
    constructor
    · have : ⌊-a⌋ < n + 1 := Int.floor_lt.mpr (by push_cast; linarith)
      omega
    · have : n - 1 ≤ ⌊-a⌋ := Int.le_floor.mpr (by push_cast; linarith)
      omega
  have card (a : ℝ) : (I a).card = 2 := by
    simp only [I, Int.card_Icc]
    omega
  calc
    _ ≤ (I (t 0) ×ˢ I (t 1)).card := by
      apply Finset.card_le_card
      intro z hz
      have h : ‖site z + t‖ < 1 := ((grid.translate t).finite 1).mem_toFinset.mp hz
      exact Finset.mem_product.mpr
        ⟨bound _ _ (coords _ _ h 0), bound _ _ (coords _ _ h 1)⟩
    _ = 4 := by rw [Finset.card_product, card, card]

theorem square : grid.Square := by
  refine ⟨0, site (1, 0), site (0, 1), 1, Equiv.refl (ℤ × ℤ), ?_, ?_, ?_, norm_one, ?_⟩
  · simp [site, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [site, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [site, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  · intro i j
    constructor
    · change site (i,j) = _
      ext k
      fin_cases k <;> simp [site]
    · exact (one_mul _).symm

theorem translatedLimit : grid.TranslatedLimit grid := by
  refine ⟨fun _ => 0, fun f _ _ => ?_⟩
  have h : grid.translate 0 = grid := by simp [Marked.translate]
  simp only [h]
  exact tendsto_const_nhds

/-! ## Periodization on the two-dimensional torus -/

private abbrev Z := Fin 2 → ℤ
private abbrev V := Fin 2 → ℝ

private def pair : ℤ × ℤ ≃ Z where
  toFun z := ![z.1, z.2]
  invFun z := (z 0, z 1)
  left_inv _ := rfl
  right_inv z := by ext i; fin_cases i <;> rfl

private def castVec : Z →+ V where
  toFun z i := (z i : ℝ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

private def latticeEquiv : Z ≃+ castVec.range :=
  AddMonoidHom.ofInjective (by
    intro a b hab
    ext i
    exact Int.cast_injective (α := ℝ) (congrFun hab i))

private def box : Set V := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}

private theorem fundamental : IsAddFundamentalDomain castVec.range box volume := by
  have hm : MeasurableSet box := by
    simp only [box, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc
  refine IsAddFundamentalDomain.mk' hm.nullMeasurableSet fun x => ?_
  refine ⟨latticeEquiv (fun i => 1 - ⌈x i⌉), fun i => ?_, ?_⟩
  · change ((1 - ⌈x i⌉ : ℤ) : ℝ) + x i ∈ Set.Ioc (0 : ℝ) 1
    push_cast
    constructor <;> linarith [Int.le_ceil (x i), Int.ceil_lt_add_one (x i)]
  · intro g hg
    obtain ⟨z, rfl⟩ := latticeEquiv.surjective g
    congr 1
    ext i
    have hi : (z i : ℝ) + x i ∈ Set.Ioc (0 : ℝ) 1 := hg i
    have : ⌈x i⌉ = 1 - z i := Int.ceil_eq_iff.mpr (by
      push_cast
      constructor <;> linarith [hi.1, hi.2])
    omega

private theorem integral_box (g : V → ℂ) (hc : Continuous g) (hg : Integrable g) :
    (∫ x in box, ∑' z : Z, g (castVec z + x)) = ∫ x, g x := by
  let : Countable castVec.range := Countable.of_equiv Z latticeEquiv.toEquiv
  have hfin : ∑' z : Z, ∫⁻ x in box, ‖g (castVec z + x)‖ₑ ≠ ⊤ := by
    have h := fundamental.lintegral_eq_tsum'' (fun x => ‖g x‖ₑ)
    rw [← latticeEquiv.toEquiv.tsum_eq] at h
    exact h ▸ hg.hasFiniteIntegral.ne
  rw [integral_tsum (f := fun z x => g (castVec z + x))
      (fun z => (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable) hfin,
    fundamental.integral_eq_tsum'' g hg, ← latticeEquiv.toEquiv.tsum_eq]
  rfl

private def denom (z : Z) : ℝ := (|(z 0 : ℝ)| + 1)^2 * (|(z 1 : ℝ)| + 1)^2

private theorem summable_inv_denom : Summable (fun z => 1 / denom z) := by
  have hn : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa using (summable_nat_add_iff 1 (f := fun n : ℕ => 1 / (n : ℝ)^2)).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hi : Summable (fun n : ℤ => 1 / (|(n : ℝ)| + 1)^2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using hn
  rw [← pair.summable_iff]
  refine (hi.mul_of_nonneg hi (fun _ => by positivity) (fun _ => by positivity)).congr ?_
  intro z
  rw [div_mul_div_comm, one_mul]
  rfl

/-- Each bounded set of translates admits a common summable majorant. -/
private theorem majorant (f : 𝓢(Plane, ℂ)) (R : ℝ) (hR : 0 ≤ R) :
    ∃ u : Z → ℝ, Summable u ∧ ∀ z : Z, ∀ y : Plane, ‖y‖ ≤ R →
      ‖f (WithLp.toLp 2 (castVec z) + y)‖ ≤ u z := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : Plane, (1 + ‖x‖)^4 * ‖f x‖ ≤ C := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0))
      le_rfl le_rfl f
    simp only [norm_iteratedFDeriv_zero] at h
    exact ⟨_, h⟩
  refine ⟨_, summable_inv_denom.mul_left ((1 + R)^4 * C), fun z y hy => ?_⟩
  let v := WithLp.toLp 2 (castVec z)
  have hcoord (i : Fin 2) : |(z i : ℝ)| + 1 ≤ (1 + R) * (1 + ‖v + y‖) := by
    have h1 : |(z i : ℝ)| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le v i
    have h2 : ‖v‖ ≤ ‖v + y‖ + ‖y‖ := by simpa using norm_sub_le (v + y) y
    nlinarith [norm_nonneg (v + y)]
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (show 0 < denom z by unfold denom; positivity)]
  calc
    ‖f (v + y)‖ * denom z ≤ ‖f (v + y)‖ *
        (((1 + R) * (1 + ‖v + y‖))^2 * ((1 + R) * (1 + ‖v + y‖))^2) := by
      unfold denom
      gcongr <;> apply hcoord
    _ = (1 + R)^4 * ((1 + ‖v + y‖)^4 * ‖f (v + y)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC _) (by positivity)

private def periodize (f : 𝓢(Plane, ℂ)) : C(V, ℂ) where
  toFun x := ∑' z : Z, f (WithLp.toLp 2 (castVec z) + WithLp.toLp 2 x)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    let R := ‖WithLp.toLp 2 x‖ + 1
    obtain ⟨u, hu, hle⟩ := majorant f R (by unfold R; positivity)
    have hs : {y : V | ‖WithLp.toLp 2 y‖ < R} ∈ 𝓝 x :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (show ‖WithLp.toLp 2 x‖ < R from lt_add_one _)
    refine ContinuousOn.continuousAt ?_ hs
    exact continuousOn_tsum (fun z => (f.continuous.comp (by fun_prop)).continuousOn)
      hu (fun z y hy => hle z _ (le_of_lt hy))

private abbrev T := UnitAddTorus (Fin 2)

private def q : C(V, T) where
  toFun x i := (x i : UnitAddCircle)
  continuous_toFun := continuous_pi fun i =>
    QuotientAddGroup.continuous_mk.comp (continuous_apply i)

private theorem quotient : Topology.IsQuotientMap q :=
  (IsOpenQuotientMap.piMap (f := fun _ : Fin 2 => fun r : ℝ => (r : UnitAddCircle))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap

private theorem q_shift (z : Z) (x : V) : q (castVec z + x) = q x := by
  funext i
  change (((z i : ℝ) + x i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add, add_eq_right, AddCircle.coe_eq_zero_iff]
  exact ⟨z i, by simp⟩

private theorem factors (f : 𝓢(Plane, ℂ)) : Function.FactorsThrough (periodize f) q := by
  intro x y h
  have hex (i : Fin 2) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
    have hi : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun h i
    rw [QuotientAddGroup.eq_iff_sub_mem] at hi
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hi
    exact ⟨n, by simpa using hn⟩
  choose k hk using hex
  have heq : WithLp.toLp 2 x = WithLp.toLp 2 (castVec k) + WithLp.toLp 2 y := by
    ext i
    exact ((eq_sub_iff_add_eq).mp (hk i)).symm
  simp only [periodize, ContinuousMap.coe_mk]
  rw [← (Equiv.addRight k).tsum_eq (fun z => f (WithLp.toLp 2 (castVec z) + WithLp.toLp 2 y))]
  refine tsum_congr fun z => ?_
  rw [heq, Equiv.coe_addRight, map_add castVec, WithLp.toLp_add, add_assoc]

private def torusSum (f : 𝓢(Plane, ℂ)) : C(T, ℂ) :=
  quotient.lift (periodize f) (factors f)

private theorem torusSum_q (f : 𝓢(Plane, ℂ)) (x : V) :
    torusSum f (q x) = ∑' z : Z, f (WithLp.toLp 2 (castVec z) + WithLp.toLp 2 x) :=
  DFunLike.congr_fun (quotient.lift_comp (periodize f) (factors f)) x

private theorem character (m : Z) (x : V) :
    mFourier m (q x) =
      Complex.exp (((2 * Real.pi * ⟪WithLp.toLp 2 x, WithLp.toLp 2 (castVec m)⟫_ℝ : ℝ) : ℂ)
        * Complex.I) := by
  simp only [mFourier, ContinuousMap.coe_mk, q, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two]
  change _ = (((2 * Real.pi * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1) : ℝ) : ℂ) * Complex.I)
  push_cast
  ring

private theorem neg_character (m : Z) (x : V) :
    mFourier (-m) (q x) =
      Complex.exp (((-2 * Real.pi * ⟪WithLp.toLp 2 x, WithLp.toLp 2 (castVec m)⟫_ℝ : ℝ) : ℂ)
        * Complex.I) := by
  rw [character, map_neg castVec, WithLp.toLp_neg, inner_neg_right, mul_neg, neg_mul, neg_mul]

/-- Unfolding a Fourier coefficient of the periodization gives the corresponding sample. -/
private theorem coeff (f : 𝓢(Plane, ℂ)) (m : Z) :
    mFourierCoeff (torusSum f) m = (𝓕 f) (WithLp.toLp 2 (castVec m)) := by
  let G : Plane → ℂ := fun v =>
    Complex.exp (((-2 * Real.pi * ⟪v, WithLp.toLp 2 (castVec m)⟫_ℝ : ℝ) : ℂ) * Complex.I) • f v
  have hc : Continuous G := (Continuous.cexp (by fun_prop)).smul f.continuous
  have hg : Integrable G := by
    refine f.integrable.norm.mono' hc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    simp only [G, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  let g : V → ℂ := fun x => G (WithLp.toLp 2 x)
  have hper (x : V) : mFourier (-m) (q x) • torusSum f (q x) =
      ∑' z : Z, g (castVec z + x) := by
    rw [torusSum_q, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    unfold g G
    rw [← neg_character, q_shift, WithLp.toLp_add, smul_eq_mul]
  rw [mFourierCoeff_eq_integral _ _ (0 : V)]
  have hbox : {x : V | ∀ i, x i ∈ Set.Ioc ((0 : V) i) ((0 : V) i + 1)} = box := by
    simp [box]
  rw [hbox]
  change (∫ x in box, mFourier (-m) (q x) • torusSum f (q x)) = _
  have hmp := PiLp.volume_preserving_toLp (Fin 2)
  simp_rw [hper]
  rw [integral_box g (hc.comp (by fun_prop)) (hmp.integrable_comp_of_integrable hg),
    SchwartzMap.fourier_coe, Real.fourier_eq']
  exact hmp.integral_comp (MeasurableEquiv.toLp 2 V).measurableEmbedding G

private theorem castVec_pair (z : ℤ × ℤ) : WithLp.toLp 2 (castVec (pair z)) = site z := by
  ext i
  fin_cases i <;> rfl

/-- Absolute convergence on the spatial side of Poisson summation, at every shift. -/
theorem summable_translate (f : 𝓢(Plane, ℂ)) (x : Plane) :
    Summable (fun z : ℤ × ℤ => f (site z + x)) := by
  obtain ⟨u, hu, hle⟩ := majorant f ‖x‖ (norm_nonneg x)
  refine (pair.summable_iff.mpr hu).of_norm_bounded fun z => ?_
  simpa only [Function.comp_apply, castVec_pair] using hle (pair z) x le_rfl

/-- Poisson summation on the unit square lattice with an arbitrary shift.
The Fourier series converges unconditionally. -/
theorem poisson (f : 𝓢(Plane, ℂ)) (x : Plane) :
    HasSum (fun z : ℤ × ℤ =>
      Complex.exp (((2 * Real.pi * ⟪x, site z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (𝓕 f) (site z))
      (∑' z : ℤ × ℤ, f (site z + x)) := by
  have habs : Summable (mFourierCoeff (torusSum f)) := by
    rw [← pair.summable_iff]
    simpa only [Function.comp_def, coeff, castVec_pair, add_zero] using
      summable_translate (𝓕 f) 0
  have hs := hasSum_mFourier_series_apply_of_summable habs (q x.ofLp)
  rw [torusSum_q, ← pair.tsum_eq] at hs
  have hs' := pair.hasSum_iff.mpr hs
  simp only [castVec_pair, WithLp.toLp_ofLp] at hs'
  refine hs'.congr_fun fun z => ?_
  simp only [Function.comp_apply, coeff, character, smul_eq_mul, WithLp.toLp_ofLp, castVec_pair,
    mul_comm]

/-! ## The two open disks -/

/-- Shift to the center of a unit cell in the dual lattice. -/
def center : Plane := WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ)]

theorem center_phase (z : ℤ × ℤ) :
    Complex.exp (((2 * Real.pi * ⟪center, site z⟫_ℝ : ℝ) : ℂ) * Complex.I) =
      (-1 : ℂ) ^ (z.1 + z.2) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, center, site,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

private theorem site_small {z : ℤ × ℤ} (hz : ‖site z‖ < 1) : z = 0 := by
  have h (n : ℤ) (hn : |(n : ℝ)| < 1) : n = 0 := by
    have hl : -1 < n := by exact_mod_cast (abs_lt.mp hn).1
    have hu : n < 1 := by exact_mod_cast (abs_lt.mp hn).2
    omega
  exact Prod.ext (h _ (coords _ _ hz 0)) (h _ (coords _ _ hz 1))

private theorem half_sq (n : ℤ) : 1 / 4 ≤ ((n : ℝ) + 1 / 2)^2 := by
  rcases le_or_gt 0 n with h | h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith

theorem center_dist (z : ℤ × ℤ) : 1 / Real.sqrt 2 ≤ ‖site z + center‖ := by
  have hsq : (1 / Real.sqrt 2)^2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change (1 : ℝ) / 2 ≤ ((z.1 : ℝ) + 1 / 2)^2 + ((z.2 : ℝ) + 1 / 2)^2
  linarith [half_sq z.1, half_sq z.2]

private theorem small_of_ne_zero {f : 𝓢(Plane, ℂ)} {r : ℝ}
    (hs : tsupport f ⊆ Metric.ball (0 : Plane) r) {x : Plane} (hx : f x ≠ 0) : ‖x‖ < r := by
  have h := hs (subset_tsupport f (Function.mem_support.mpr hx))
  simpa only [Metric.mem_ball, dist_zero_right] using h

/-- Only the origin contributes on the spatial side of unshifted Poisson summation. -/
theorem unit_gap : grid.Gap (fun _ => 1) 1 1 := by
  intro f _ hs
  have h := poisson f 0
  have hsum : (∑' z : ℤ × ℤ, f (site z + 0)) = f 0 := by
    rw [tsum_eq_single (0 : ℤ × ℤ)]
    · have h0 : site 0 = 0 := by ext i; fin_cases i <;> simp [site]
      rw [h0, add_zero]
    · intro z hz
      rw [add_zero]
      by_contra hne
      exact hz (site_small (small_of_ne_zero hs hne))
  rw [hsum] at h
  change HasSum (fun z => 1 * (𝓕 f) (site z)) ((1 : ℂ) * f 0)
  simpa using h

/-- The half-integer translate misses the entire open disk of radius `1 / √2`. -/
theorem parity_gap : grid.Gap grid.mark (1 / Real.sqrt 2) 0 := by
  intro f _ hs
  have h := poisson f center
  have hz (z : ℤ × ℤ) : f (site z + center) = 0 := by
    by_contra hne
    exact (center_dist z).not_gt (small_of_ne_zero hs hne)
  simp only [center_phase, hz, tsum_zero] at h
  rw [zero_mul]
  exact h

theorem admissible : grid.Admissible 1 (1 / Real.sqrt 2) :=
  ⟨translationBounded, unit_gap, parity_gap⟩

/-- The square grid with alternating marks realizes the parameters at equality. -/
theorem square_example :
    grid.Admissible 1 (1 / Real.sqrt 2) ∧ grid.TranslatedLimit grid ∧ grid.Square :=
  ⟨admissible, translatedLimit, square⟩

end MarkedGaps.SquareExample
