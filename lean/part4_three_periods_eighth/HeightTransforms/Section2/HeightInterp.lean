-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeightTransforms.Defs
public import HeightTransforms.Section2.MinorSupport
public import FourierGaps.TwinHeights
public import FourierGaps.LowerLabel
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Section 2: Determinant interpolation, Height Theorem, and Pair-and-Triangle Criterion

Uses `P(Z) = f det (I + Z A)` and the two support bounds `(1)` from `MinorSupport`
to prove:
1. Local interpolation equation `(2)`: when `a + b ≤ n` at frequency `s`,
   `∫ (f' x - 2 π i (-q + u a / n) * f x) * (𝓕 φ) x = 0` near `s` (and
   `∫ f x * (𝓕 φ) x = 0` when `a + b < n`).
2. Constant-coefficient ODE extraction: if `f` is bounded on `ℝ` and locally
   annihilated at every frequency `s` by `d/dx - 2 π i s` (for `s` in a finite
   set `S`) or vanishes (for `s ∉ S`), then `f(z) = ∑_{s ∈ S} c_s e^{2 π i s z}`.
3. **Height Theorem** (`height_theorem`): `n` arithmetic progressions of step `n / u`.
4. **Pair-and-Triangle Criterion** (`pair_and_triangle_twins`): for `2 < u < 3`
   and `TriangleCriterion u (spectrum3 v b) b`, heights form `Twins (u / 2)`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section2

set_option autoImplicit false

open MeasureTheory FourierTransform D4GaussianOptimality FourierGaps FourierGaps.Line Filter
open scoped Topology SchwartzMap ComplexConjugate Classical Matrix ContDiff Real InnerProductSpace

variable {I : Type}

/-- Pure polynomial interpolation lemma: if `Q : Polynomial ℂ` has `∀ k > a, Q.coeff k = 0`
and `(Polynomial.X + 1) ^ (n - b) ∣ Q` with `a + b ≤ n`, then:
- if `a + b < n`, `Q = 0`;
- if `a + b = n`, `Q = Polynomial.C (Q.coeff 0) * (Polynomial.X + 1) ^ a`, and in
  particular `Q.coeff 1 = (a : ℂ) * Q.coeff 0`. -/
theorem poly_interp_eq {n a b : ℕ} {Q : Polynomial ℂ}
    (hdeg : ∀ k, a < k → Q.coeff k = 0)
    (hdiv : (Polynomial.X + 1) ^ (n - b) ∣ Q)
    (hab : a + b ≤ n) :
    (a + b < n → Q = 0) ∧
    (Q.coeff 1 = (a : ℂ) * Q.coeff 0) := by
  have hdeg_le : Q.natDegree ≤ a := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg
  obtain ⟨R, hR⟩ := hdiv
  have hmon : ((Polynomial.X + 1 : Polynomial ℂ) ^ (n - b)).Monic := by
    rw [← Polynomial.C_1]
    exact (Polynomial.monic_X_add_C (1 : ℂ)).pow (n - b)
  have hmon_deg : ((Polynomial.X + 1 : Polynomial ℂ) ^ (n - b)).natDegree = n - b := by
    rw [← Polynomial.C_1, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  by_cases hR0 : R = 0
  · subst hR0
    rw [mul_zero] at hR
    subst hR
    simp
  have hQ_deg : Q.natDegree = (n - b) + R.natDegree := by
    rw [hR, hmon.natDegree_mul' hR0, hmon_deg]
  have hnab : n - b + R.natDegree ≤ a := hQ_deg ▸ hdeg_le
  constructor
  · intro hlt
    omega
  · have hEq_ab : n - b = a := by omega
    have hRdeg0 : R.natDegree = 0 := by omega
    rw [hEq_ab] at hR
    have hRconst : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRdeg0
    rw [hRconst] at hR
    have hQ0 : Q.coeff 0 = R.coeff 0 := by
      rw [hR, Polynomial.coeff_mul_C]
      have h0 : ((Polynomial.X + 1 : Polynomial ℂ) ^ a).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp
      rw [h0, one_mul]
    have hQ1 : Q.coeff 1 = (a : ℂ) * R.coeff 0 := by
      rw [hR, Polynomial.coeff_mul_C]
      have h1 : ∀ m : ℕ, ((Polynomial.X + 1 : Polynomial ℂ) ^ m).coeff 1 = (m : ℂ) := by
        intro m
        induction m with
        | zero => simp [Polynomial.coeff_one]
        | succ k ih =>
          rw [pow_succ, mul_add, mul_one, Polynomial.coeff_add,
            Polynomial.coeff_mul_X, ih]
          have h0 : ((Polynomial.X + 1 : Polynomial ℂ) ^ k).coeff 0 = 1 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]; simp
          rw [h0]
          push_cast; ring
      rw [h1 a]
    rw [hQ1, hQ0]

/-! ### Part 2: Constant-coefficient spectral synthesis (`finite_spectrum_exponentials`) -/

private def diffOp (L : List ℝ) (f : ℂ → ℂ) : ℂ → ℂ :=
  match L with
  | [] => f
  | s :: rest => fun z =>
      deriv (diffOp rest f) z - 2 * Real.pi * Complex.I * (s : ℂ) * diffOp rest f z

private lemma diffOp_differentiable (L : List ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (diffOp L f) := by
  induction L with
  | nil => exact hf
  | cons s rest ih =>
    exact ih.deriv.sub (ih.const_mul _)

private lemma diffOp_step_comm (s : ℝ) (L : List ℝ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    diffOp (s :: L) f = diffOp L (fun z => deriv f z - 2 * Real.pi * Complex.I * (s : ℂ) * f z) := by
  induction L with
  | nil => rfl
  | cons t rest ih =>
    funext z
    let h := diffOp rest f
    have hh : Differentiable ℂ h := diffOp_differentiable rest hf
    have hhg : diffOp rest (fun z => deriv f z - 2 * Real.pi * Complex.I * (s : ℂ) * f z) =
        fun w => deriv h w - 2 * Real.pi * Complex.I * (s : ℂ) * h w := by
      rw [← ih]; rfl
    have hdg : deriv (fun w => deriv h w - 2 * Real.pi * Complex.I * (s : ℂ) * h w) z =
        deriv (deriv h) z - 2 * Real.pi * Complex.I * (s : ℂ) * deriv h z :=
      ((hh.deriv z).hasDerivAt.sub ((hh z).hasDerivAt.const_mul _)).deriv
    have hdh : deriv (fun w => deriv h w - 2 * Real.pi * Complex.I * (t : ℂ) * h w) z =
        deriv (deriv h) z - 2 * Real.pi * Complex.I * (t : ℂ) * deriv h z :=
      ((hh.deriv z).hasDerivAt.sub ((hh z).hasDerivAt.const_mul _)).deriv
    change deriv (fun w => deriv h w - 2 * Real.pi * Complex.I * (t : ℂ) * h w) z -
        2 * Real.pi * Complex.I * (s : ℂ) * (deriv h z - 2 * Real.pi * Complex.I * (t : ℂ) * h z) =
      deriv (diffOp rest (fun z => deriv f z - 2 * Real.pi * Complex.I * (s : ℂ) * f z)) z -
        2 * Real.pi * Complex.I * (t : ℂ) *
          diffOp rest (fun z => deriv f z - 2 * Real.pi * Complex.I * (s : ℂ) * f z) z
    rw [hhg, hdh, hdg]
    ring

private lemma diffOp_perm {L₁ L₂ : List ℝ} (hp : L₁.Perm L₂) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    diffOp L₁ f = diffOp L₂ f := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    funext z
    dsimp only [diffOp]
    rw [ih]
  | swap x y L =>
    funext z
    let h := diffOp L f
    have hh : Differentiable ℂ h := diffOp_differentiable L hf
    have hstep (a b : ℝ) :
        diffOp [a, b] h z =
          deriv (deriv h) z - 2 * Real.pi * Complex.I * ((a : ℂ) + (b : ℂ)) * deriv h z +
            (2 * Real.pi * Complex.I * (a : ℂ)) * (2 * Real.pi * Complex.I * (b : ℂ)) * h z := by
      dsimp only [diffOp]
      have hd : deriv (fun w => deriv h w - 2 * Real.pi * Complex.I * (b : ℂ) * h w) z =
          deriv (deriv h) z - 2 * Real.pi * Complex.I * (b : ℂ) * deriv h z :=
        ((hh.deriv z).hasDerivAt.sub ((hh z).hasDerivAt.const_mul _)).deriv
      rw [hd]
      ring
    change diffOp [y, x] h z = diffOp [x, y] h z
    rw [hstep y x, hstep x y]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma deriv_strip_bound {h : ℂ → ℂ} {r δ M : ℝ}
    (hh : Differentiable ℂ h) (hδ : 0 < δ)
    (hb : ∀ z : ℂ, |z.im| ≤ r → ‖h z‖ ≤ M) :
    ∀ z : ℂ, |z.im| ≤ r - δ → ‖deriv h z‖ ≤ M / δ := by
  intro z hz
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hh.diffContOnCl fun w hw => ?_
  have hdist : ‖w - z‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
  have him : |w.im - z.im| ≤ δ := by
    have h1 := Complex.abs_im_le_norm (w - z)
    rwa [Complex.sub_im, hdist] at h1
  have h1 := abs_le.mp him
  have h2 := abs_le.mp hz
  exact hb w (abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩)

private lemma diffOp_strip_bound (L : List ℝ) {h : ℂ → ℂ} {r₀ : ℝ}
    (hh : Differentiable ℂ h) (hr₀ : 0 < r₀)
    (hstrip : ∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ r₀ → ‖h z‖ ≤ M) :
    ∀ r : ℝ, 0 < r → r < r₀ → ∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ r → ‖diffOp L h z‖ ≤ M := by
  induction L with
  | nil =>
    intro r _ hr
    obtain ⟨M, hM⟩ := hstrip
    exact ⟨M, fun z hz => hM z (hz.trans hr.le)⟩
  | cons s rest ih =>
    intro r hr0 hr
    let r' : ℝ := (r + r₀) / 2
    have hr'_gt : r < r' := by dsimp only [r']; linarith only [hr]
    have hr'_lt : r' < r₀ := by dsimp only [r']; linarith only [hr]
    obtain ⟨M, hM⟩ := ih r' (hr0.trans hr'_gt) hr'_lt
    have hdiff_r := diffOp_differentiable rest hh
    refine ⟨M / (r' - r) + ‖(2 * Real.pi * Complex.I * (s : ℂ))‖ * M, fun z hz => ?_⟩
    dsimp only [diffOp]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact deriv_strip_bound hdiff_r (sub_pos.mpr hr'_gt) hM z (by simpa using hz)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM z (hz.trans hr'_gt.le)) (norm_nonneg _)

private lemma hasDerivAt_fourier_compact (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport φ ∧
      (∀ s : ℝ, ψ s = (2 * Real.pi * Complex.I * (s : ℂ)) * φ s) ∧
      ∀ x : ℝ, HasDerivAt (fun t : ℝ => (𝓕 φ) t) (-(𝓕 ψ) x) x := by
  let g : ℝ → ℂ := fun s => (2 * Real.pi * Complex.I * (s : ℂ)) * φ s
  have hg_sub : tsupport g ⊆ tsupport φ := by
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro s hs
    exact subset_tsupport φ (right_ne_zero_of_mul hs)
  have hgc : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport g) hg_sub
  have hgd : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fun s : ℝ => 2 * Real.pi * Complex.I * (s : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    exact h1.mul (φ.smooth ⊤)
  let ψ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hgc hgd
  refine ⟨ψ, hgc, hg_sub, fun _ => rfl, fun x => ?_⟩
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsubR : tsupport φ ⊆ Set.Icc (-R') R' := by
    intro s hs
    have h1 := Metric.mem_closedBall.mp (hR hs)
    rw [Real.dist_eq, sub_zero] at h1
    exact abs_le.mp (h1.trans (le_max_left R 1))
  let a : ℝ := -R' - 1
  let b : ℝ := R' + 1
  have hab : a ≤ b := by dsimp only [a, b]; linarith only [hR'_pos]
  let F : ℝ → ℝ → ℂ := fun t s =>
    Complex.exp (((-2 * Real.pi * (s * t) : ℝ) : ℂ) * Complex.I) * φ s
  let F' : ℝ → ℝ → ℂ := fun t s =>
    Complex.exp (((-2 * Real.pi * (s * t) : ℝ) : ℂ) * Complex.I) *
      (-(2 * Real.pi * Complex.I * (s : ℂ)) * φ s)
  have hF_eq (t : ℝ) : (𝓕 φ) t = ∫ s in a..b, F t s := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', intervalIntegral.integral_of_le hab]
    have h1 : (∫ s : ℝ, Complex.exp (((-2 * Real.pi * ⟪s, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • φ s) =
        ∫ s : ℝ, F t s := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [F, smul_eq_mul, Real.inner_apply, mul_comm s t]
    rw [h1]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have hnot : s ∉ tsupport φ := fun ht =>
      hs ⟨by dsimp only [a]; linarith only [(hsubR ht).1], by dsimp only [b]; linarith only [(hsubR ht).2]⟩
    have h0 : φ s = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [F, h0]
  have hF'_eq : -(𝓕 ψ) x = ∫ s in a..b, F' x s := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', intervalIntegral.integral_of_le hab, ← integral_neg]
    have h1 : (∫ s : ℝ, -(Complex.exp (((-2 * Real.pi * ⟪s, x⟫_ℝ : ℝ) : ℂ) * Complex.I) • ψ s)) =
        ∫ s : ℝ, F' x s := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      change -(Complex.exp (((-2 * Real.pi * ⟪s, x⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        ((2 * Real.pi * Complex.I * (s : ℂ)) * φ s)) = F' x s
      simp only [F', smul_eq_mul, Real.inner_apply, mul_comm s x]
      ring
    rw [h1]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have hnot : s ∉ tsupport φ := fun ht =>
      hs ⟨by dsimp only [a]; linarith only [(hsubR ht).1], by dsimp only [b]; linarith only [(hsubR ht).2]⟩
    have h0 : φ s = 0 := image_eq_zero_of_notMem_tsupport hnot
    simp [F', h0]
  have hF_cont (t : ℝ) : Continuous (F t) := by
    unfold F; fun_prop
  have hF'_cont (t : ℝ) : Continuous (F' t) := by
    unfold F'; fun_prop
  have hderiv_pt (s t : ℝ) : HasDerivAt (fun u : ℝ => F u s) (F' t s) t := by
    have hlin : HasDerivAt (fun u : ℝ => (((-2 * Real.pi * (s * u) : ℝ) : ℂ) * Complex.I))
        (-(2 * Real.pi * Complex.I * (s : ℂ))) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have h2 := h1.const_mul (-(2 * Real.pi * Complex.I * (s : ℂ)))
      have hfn : (fun u : ℝ => (((-2 * Real.pi * (s * u) : ℝ) : ℂ) * Complex.I)) =
          fun u : ℝ => -(2 * Real.pi * Complex.I * (s : ℂ)) * (u : ℂ) := by
        funext u; push_cast; ring
      rw [hfn]
      simpa only [mul_one] using h2
    have hexp := hlin.cexp.mul_const (φ s)
    convert hexp using 1
    dsimp only [F']
    ring
  let B : ℝ → ℝ := fun s => ‖2 * Real.pi * Complex.I * (s : ℂ) * φ s‖
  have hB_cont : Continuous B := by unfold B; fun_prop
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hdom : ∀ᵐ s ∂μ, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t s‖ ≤ B s := by
    refine Eventually.of_forall fun s t _ => ?_
    dsimp only [F', B]
    have hexp1 : ‖Complex.exp (((-2 * Real.pi * (s * t) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, hexp1, one_mul, neg_mul, norm_neg]
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := x) (s := Set.univ) (bound := B) Filter.univ_mem
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    ((hF_cont x).intervalIntegrable a b).1
    (hF'_cont x).aestronglyMeasurable
    hdom
    (hB_cont.intervalIntegrable a b).1
    (Eventually.of_forall fun s t _ => hderiv_pt s t)
  have hfn_eq : (fun t : ℝ => (𝓕 φ) t) = fun t => ∫ s in Set.Ioc a b, F t s := by
    funext t; rw [hF_eq t, intervalIntegral.integral_of_le hab]
  have hval_eq : -(𝓕 ψ) x = ∫ s in Set.Ioc a b, F' x s := by
    rw [hF'_eq, intervalIntegral.integral_of_le hab]
  rw [hfn_eq, hval_eq]
  exact hint.2

private lemma integral_deriv_fourier_eq {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hb : ∃ M : ℝ, ∀ x : ℝ, ‖h (x : ℂ)‖ ≤ M)
    (hdb : ∃ M' : ℝ, ∀ x : ℝ, ‖deriv h (x : ℂ)‖ ≤ M')
    (c : ℝ) (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) :
    ∃ η : 𝓢(ℝ, ℂ), HasCompactSupport η ∧ tsupport η ⊆ tsupport φ ∧
      (∀ s : ℝ, η s = (2 * Real.pi * Complex.I * ((s - c : ℝ) : ℂ)) * φ s) ∧
      (∫ x : ℝ, (deriv h (x : ℂ) - 2 * Real.pi * Complex.I * (c : ℂ) * h (x : ℂ)) * (𝓕 φ) x) =
        ∫ x : ℝ, h (x : ℂ) * (𝓕 η) x := by
  obtain ⟨ψ, hψc, hψs, hψ_eq, hψ_deriv⟩ := hasDerivAt_fourier_compact φ hc
  let η : 𝓢(ℝ, ℂ) := ψ - (2 * Real.pi * Complex.I * (c : ℂ)) • φ
  have hη_eq (s : ℝ) : η s = (2 * Real.pi * Complex.I * ((s - c : ℝ) : ℂ)) * φ s := by
    change ψ s - (2 * Real.pi * Complex.I * (c : ℂ)) * φ s = _
    rw [hψ_eq s]
    push_cast; ring
  have hη_sub : tsupport η ⊆ tsupport φ := by
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro s hs
    change η s ≠ 0 at hs
    rw [hη_eq s] at hs
    exact subset_tsupport φ (right_ne_zero_of_mul hs)
  have hηc : HasCompactSupport η :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport η) hη_sub
  refine ⟨η, hηc, hη_sub, hη_eq, ?_⟩
  obtain ⟨M, hM⟩ := hb
  obtain ⟨M', hM'⟩ := hdb
  have hint_dh : Integrable (fun x : ℝ => deriv h (x : ℂ) * (𝓕 φ) x) volume := by
    refine Integrable.mono' ((𝓕 φ).integrable.norm.const_mul (max M' 0))
      ((hh.deriv.continuous.comp Complex.continuous_ofReal).mul (𝓕 φ).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM' x).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_hψ : Integrable (fun x : ℝ => h (x : ℂ) * (𝓕 ψ) x) volume := by
    refine Integrable.mono' ((𝓕 ψ).integrable.norm.const_mul (max M 0))
      ((hh.continuous.comp Complex.continuous_ofReal).mul (𝓕 ψ).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_hφ : Integrable (fun x : ℝ => h (x : ℂ) * (𝓕 φ) x) volume := by
    refine Integrable.mono' ((𝓕 φ).integrable.norm.const_mul (max M 0))
      ((hh.continuous.comp Complex.continuous_ofReal).mul (𝓕 φ).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _)
  have hibp_eq : (∫ x : ℝ, deriv h (x : ℂ) * (𝓕 φ) x) = ∫ x : ℝ, h (x : ℂ) * (𝓕 ψ) x := by
    have hR_eq (R : ℝ) :
        (∫ x : ℝ in -R..R, deriv h (x : ℂ) * (𝓕 φ) x) -
          (∫ x : ℝ in -R..R, h (x : ℂ) * (𝓕 ψ) x) =
          h (R : ℂ) * (𝓕 φ) R - h ((-R : ℝ) : ℂ) * (𝓕 φ) (-R) := by
      have hderiv_h (x : ℝ) : HasDerivAt (fun t : ℝ => h (t : ℂ)) (deriv h (x : ℂ)) x := by
        simpa using (hh (x : ℂ)).hasDerivAt.comp_ofReal
      have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (a := -R) (b := R) (u := fun t : ℝ => h (t : ℂ)) (v := fun t : ℝ => (𝓕 φ) t)
        (u' := fun t : ℝ => deriv h (t : ℂ)) (v' := fun t : ℝ => -(𝓕 ψ) t)
        (fun x _ => hderiv_h x) (fun x _ => hψ_deriv x)
        ((hh.deriv.continuous.comp Complex.continuous_ofReal).intervalIntegrable (-R) R)
        ((𝓕 ψ).continuous.neg.intervalIntegrable (-R) R)
      have hneg : (∫ x : ℝ in -R..R, h (x : ℂ) * -(𝓕 ψ) x) =
          -(∫ x : ℝ in -R..R, h (x : ℂ) * (𝓕 ψ) x) := by
        simp_rw [mul_neg, intervalIntegral.integral_neg]
      rw [hneg] at hp
      linear_combination hp
    have hL_tend : Tendsto (fun R : ℝ =>
        (∫ x : ℝ in -R..R, deriv h (x : ℂ) * (𝓕 φ) x) -
          (∫ x : ℝ in -R..R, h (x : ℂ) * (𝓕 ψ) x))
        atTop (𝓝 ((∫ x : ℝ, deriv h (x : ℂ) * (𝓕 φ) x) - ∫ x : ℝ, h (x : ℂ) * (𝓕 ψ) x)) :=
      (MeasureTheory.intervalIntegral_tendsto_integral hint_dh tendsto_neg_atTop_atBot tendsto_id).sub
        (MeasureTheory.intervalIntegral_tendsto_integral hint_hψ tendsto_neg_atTop_atBot tendsto_id)
    have hdecay_F (t : ℝ) : ‖t‖ * ‖(𝓕 φ) t‖ ≤ SchwartzMap.seminorm ℝ 1 0 (𝓕 φ) := by
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 1 0 (𝓕 φ) t
    have hF_zero_pos : Tendsto (fun R : ℝ => h (R : ℂ) * (𝓕 φ) R) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using (tendsto_inv_atTop_zero.const_mul (max M 0 * SchwartzMap.seminorm ℝ 1 0 (𝓕 φ))))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [norm_mul]
      have h1 : ‖(𝓕 φ) R‖ ≤ SchwartzMap.seminorm ℝ 1 0 (𝓕 φ) * R⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hR, mul_comm]
        simpa [Real.norm_eq_abs, abs_of_pos hR] using hdecay_F R
      calc ‖h (R : ℂ)‖ * ‖(𝓕 φ) R‖
          ≤ max M 0 * (SchwartzMap.seminorm ℝ 1 0 (𝓕 φ) * R⁻¹) :=
            mul_le_mul ((hM R).trans (le_max_left _ _)) h1 (norm_nonneg _) (le_max_right _ _)
        _ = max M 0 * SchwartzMap.seminorm ℝ 1 0 (𝓕 φ) * R⁻¹ := by ring
    have hF_zero_neg : Tendsto (fun R : ℝ => h ((-R : ℝ) : ℂ) * (𝓕 φ) (-R)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using (tendsto_inv_atTop_zero.const_mul (max M 0 * SchwartzMap.seminorm ℝ 1 0 (𝓕 φ))))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [norm_mul]
      have h1 : ‖(𝓕 φ) (-R)‖ ≤ SchwartzMap.seminorm ℝ 1 0 (𝓕 φ) * R⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hR, mul_comm]
        simpa [Real.norm_eq_abs, abs_neg, abs_of_pos hR] using hdecay_F (-R)
      calc ‖h ((-R : ℝ) : ℂ)‖ * ‖(𝓕 φ) (-R)‖
          ≤ max M 0 * (SchwartzMap.seminorm ℝ 1 0 (𝓕 φ) * R⁻¹) :=
            mul_le_mul ((hM (-R)).trans (le_max_left _ _)) h1 (norm_nonneg _) (le_max_right _ _)
        _ = max M 0 * SchwartzMap.seminorm ℝ 1 0 (𝓕 φ) * R⁻¹ := by ring
    have hR_tend : Tendsto (fun R : ℝ =>
        h (R : ℂ) * (𝓕 φ) R - h ((-R : ℝ) : ℂ) * (𝓕 φ) (-R)) atTop (𝓝 0) := by
      simpa using hF_zero_pos.sub hF_zero_neg
    have hfun : (fun R : ℝ =>
        (∫ x : ℝ in -R..R, deriv h (x : ℂ) * (𝓕 φ) x) -
          (∫ x : ℝ in -R..R, h (x : ℂ) * (𝓕 ψ) x)) =
        (fun R : ℝ => h (R : ℂ) * (𝓕 φ) R - h ((-R : ℝ) : ℂ) * (𝓕 φ) (-R)) := funext hR_eq
    rw [hfun] at hL_tend
    exact sub_eq_zero.mp (tendsto_nhds_unique hL_tend hR_tend)
  have hFη : 𝓕 η = 𝓕 ψ - (2 * Real.pi * Complex.I * (c : ℂ)) • 𝓕 φ := by
    dsimp only [η]
    rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul]
  have h1 : (fun x : ℝ => (deriv h (x : ℂ) - 2 * Real.pi * Complex.I * (c : ℂ) * h (x : ℂ)) * (𝓕 φ) x) =
      fun x : ℝ => deriv h (x : ℂ) * (𝓕 φ) x - (2 * Real.pi * Complex.I * (c : ℂ)) * (h (x : ℂ) * (𝓕 φ) x) := by
    funext x; ring
  have h2 : (fun x : ℝ => h (x : ℂ) * (𝓕 η) x) =
      fun x : ℝ => h (x : ℂ) * (𝓕 ψ) x - (2 * Real.pi * Complex.I * (c : ℂ)) * (h (x : ℂ) * (𝓕 φ) x) := by
    funext x; rw [hFη]; simp [mul_sub]; ring
  rw [h1, h2, integral_sub hint_dh (hint_hφ.const_mul _),
    integral_sub hint_hψ (hint_hφ.const_mul _), hibp_eq]

private lemma local_vanish_to_global {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hb : ∃ M : ℝ, ∀ x : ℝ, ‖g (x : ℂ)‖ ≤ M)
    (hloc : ∀ s : ℝ, ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) → ∫ x : ℝ, g (x : ℂ) * (𝓕 φ) x = 0) :
    ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → ∫ x : ℝ, g (x : ℂ) * (𝓕 φ) x = 0 := by
  obtain ⟨M, hM⟩ := hb
  have hint_g (ψ : 𝓢(ℝ, ℂ)) : Integrable (fun x : ℝ => g (x : ℂ) * (𝓕 ψ) x) volume := by
    refine Integrable.mono' ((𝓕 ψ).integrable.norm.const_mul (max M 0))
      ((hg.continuous.comp Complex.continuous_ofReal).mul (𝓕 ψ).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _)
  choose ε hε hv using hloc
  let U : ℝ → Set ℝ := fun s => Metric.ball s (ε s / 4)
  have hopen (s : ℝ) : IsOpen (U s) := Metric.isOpen_ball
  have hcut (t δ : ℝ) (hδ : 0 < δ) (φ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport φ) :
      ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo (t - δ) (t + δ) ∧
        HasCompactSupport (φ - ψ : 𝓢(ℝ, ℂ)) ∧
        tsupport (φ - ψ : 𝓢(ℝ, ℂ)) ⊆ tsupport φ ∩ (Metric.ball t (δ / 4))ᶜ := by
    let b : ContDiffBump t :=
      { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
    let m : ℝ → ℂ := fun x => ((b x : ℝ) : ℂ)
    have hm : ContDiff ℝ ∞ m := Complex.ofRealCLM.contDiff.comp b.contDiff
    have hk : HasCompactSupport (m * (φ : ℝ → ℂ)) := hc.mul_left
    let ψ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hk (hm.mul (φ.smooth ⊤))
    have hψ_sub : tsupport ψ ⊆ Set.Ioo (t - δ) (t + δ) := by
      have hball : tsupport ψ ⊆ Metric.closedBall t (δ / 2) := by
        refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
        change ((b x : ℝ) : ℂ) * φ x ≠ 0 at hx
        rw [Metric.mem_closedBall]
        apply le_of_not_gt
        intro hlt
        apply hx
        rw [b.zero_of_le_dist hlt.le, Complex.ofReal_zero, zero_mul]
      intro x hx
      have hd : dist x t < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp (hball hx)) (by linarith)
      rw [Real.dist_eq] at hd
      exact ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
    have hη_sub : tsupport (φ - ψ : 𝓢(ℝ, ℂ)) ⊆ tsupport φ ∩ (Metric.ball t (δ / 4))ᶜ := by
      refine closure_minimal ?_ ((isClosed_tsupport φ).inter Metric.isOpen_ball.isClosed_compl)
      intro x hx
      change φ x - ((b x : ℝ) : ℂ) * φ x ≠ 0 at hx
      refine ⟨subset_tsupport φ (fun h0 => hx (by rw [h0, mul_zero, sub_self])), fun hin => ?_⟩
      have hb1 : b x = 1 :=
        b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hin).le)
      exact hx (by rw [hb1, Complex.ofReal_one, one_mul, sub_self])
    have hηc : HasCompactSupport (φ - ψ : 𝓢(ℝ, ℂ)) :=
      IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport _) (fun _ h => (hη_sub h).1)
    exact ⟨ψ, hk, hψ_sub, hηc, hη_sub⟩
  have hfinite (S : Finset ℝ) : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      tsupport φ ⊆ (⋃ s ∈ S, U s) → ∫ x : ℝ, g (x : ℂ) * (𝓕 φ) x = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro φ _ hcov
      have hφ0 (s : ℝ) : φ s = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hcov hs)
        simp at hi
      have hF0 (x : ℝ) : (𝓕 φ) x = 0 := by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']; simp [hφ0]
      simp [hF0]
    | insert s S _ ih =>
      intro φ hc hcov
      obtain ⟨ψ, hψc, hψs, hηc, hηs⟩ := hcut s (ε s) (hε s) φ hc
      have hrem : tsupport (φ - ψ : 𝓢(ℝ, ℂ)) ⊆ ⋃ t ∈ S, U t := by
        intro x hx
        obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp (hcov (hηs hx).1)
        rcases Finset.mem_insert.mp ht with rfl | htS
        · exact ((hηs hx).2 hxt).elim
        · exact Set.mem_iUnion₂.mpr ⟨t, htS, hxt⟩
      have hF : 𝓕 φ = 𝓕 (φ - ψ) + 𝓕 ψ := by rw [← FourierTransform.fourier_add, sub_add_cancel]
      have hsplit : (fun x : ℝ => g (x : ℂ) * (𝓕 φ) x) =
          fun x : ℝ => g (x : ℂ) * (𝓕 (φ - ψ)) x + g (x : ℂ) * (𝓕 ψ) x := by
        funext x; rw [hF, SchwartzMap.add_apply, mul_add]
      rw [hsplit, integral_add (hint_g (φ - ψ)) (hint_g ψ), ih (φ - ψ) hηc hrem,
        hv s ψ hψc hψs, add_zero]
  intro φ hc
  have hcov : tsupport φ ⊆ ⋃ s : ℝ, U s := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by linarith [hε x])⟩
  obtain ⟨S, hS⟩ := hc.isCompact.elim_finite_subcover U hopen hcov
  exact hfinite S φ hc hS

private lemma entire_zero_of_fourier_vanish {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hb : ∃ M : ℝ, ∀ x : ℝ, ‖g (x : ℂ)‖ ≤ M)
    (hvan : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → ∫ x : ℝ, g (x : ℂ) * (𝓕 φ) x = 0) :
    ∀ z : ℂ, g z = 0 := by
  obtain ⟨M, hM⟩ := hb
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  let χf : ℝ → ℂ := fun s => ((b s : ℝ) : ℂ)
  have hχc : HasCompactSupport χf :=
    IsCompact.of_isClosed_subset (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) (isClosed_tsupport χf) (by
      refine closure_minimal (fun s hs => ?_) (isClosed_Icc (a := (-2 : ℝ)) (b := 2))
      change ((b s : ℝ) : ℂ) ≠ 0 at hs
      have hlt : |s| < 2 := by
        apply lt_of_not_ge
        intro hge
        apply hs
        rw [b.zero_of_le_dist (by simpa [Real.dist_eq] using hge), Complex.ofReal_zero]
      exact abs_le.mp hlt.le)
  let χ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hχc (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hχ0 : χ 0 = 1 := by
    change ((b 0 : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
  have hint_Fχ : (∫ u : ℝ, (𝓕 χ) u) = 1 := by
    have he : 𝓕⁻ (𝓕 χ) = χ := FourierTransform.fourierInv_fourier_eq χ
    have hinv := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0) he
    rw [hχ0] at hinv
    rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp
  have hreal (x₀ : ℝ) : g (x₀ : ℂ) = 0 := by
    have hR_eq (R : ℝ) (hR : 0 < R) :
        (∫ u : ℝ, g ((x₀ + u / R : ℝ) : ℂ) * (𝓕 χ) u) = 0 := by
      let fR : ℝ → ℂ := fun s => χ (s / R) * Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (s : ℂ))
      have hfRc : HasCompactSupport fR := by
        have hcomp : HasCompactSupport (fun s : ℝ => χ (s / R)) := by
          have hpre : tsupport (fun s : ℝ => χ (s / R)) ⊆ (fun s : ℝ => s / R) ⁻¹' tsupport χ := by
            refine closure_minimal ?_ ((isClosed_tsupport χ).preimage (continuous_id.div_const R))
            intro s hs; exact subset_tsupport χ hs
          have himg : (fun s : ℝ => s / R) ⁻¹' tsupport χ = (fun u : ℝ => R * u) '' tsupport χ := by
            ext s; simp only [Set.mem_preimage, Set.mem_image]
            exact ⟨fun h => ⟨s / R, h, mul_div_cancel₀ s hR.ne'⟩,
              by rintro ⟨u, hu, rfl⟩; rwa [mul_div_cancel_left₀ u hR.ne']⟩
          rw [himg] at hpre
          exact IsCompact.of_isClosed_subset
            (hχc.isCompact.image (continuous_const.mul continuous_id)) (isClosed_tsupport _) hpre
        exact hcomp.mul_right
      have hfRd : ContDiff ℝ ∞ fR := by
        have h1 : ContDiff ℝ ∞ (fun s : ℝ => χ (s / R)) := (χ.smooth ⊤).comp (contDiff_id.div_const R)
        have h2 : ContDiff ℝ ∞ (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (s : ℂ))) :=
          (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
        exact h1.mul h2
      let φR : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hfRc hfRd
      have hFφR (t : ℝ) : (𝓕 φR) t = (R : ℂ) * (𝓕 χ) (R * (t - x₀)) := by
        rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
        have hsub := MeasureTheory.Measure.integral_comp_mul_left (g := fun u : ℝ =>
          Complex.exp (((-2 * Real.pi * ⟪u, R * (t - x₀)⟫_ℝ : ℝ) : ℂ) * Complex.I) • χ u) R⁻¹
        rw [inv_inv, abs_of_pos hR] at hsub
        have h1 : (∫ s : ℝ, Complex.exp (((-2 * Real.pi * ⟪s, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • φR s) =
            ∫ s : ℝ, Complex.exp (((-2 * Real.pi * ⟪R⁻¹ * s, R * (t - x₀)⟫_ℝ : ℝ) : ℂ) * Complex.I) •
              χ (R⁻¹ * s) := by
          refine integral_congr_ae (Eventually.of_forall fun s => ?_)
          dsimp only
          have hφs : φR s = χ (R⁻¹ * s) * Complex.exp (2 * Real.pi * Complex.I * (x₀ : ℂ) * (s : ℂ)) := by
            change χ (s / R) * _ = _; rw [div_eq_inv_mul]
          rw [hφs]
          simp only [smul_eq_mul, Real.inner_apply]
          rw [mul_comm (χ (R⁻¹ * s)), ← mul_assoc, ← Complex.exp_add]
          congr 2
          push_cast
          field_simp [hR.ne']
          ring
        rw [h1, hsub]
        simp only [Complex.real_smul]
      have hz := hvan φR hfRc
      simp_rw [hFφR] at hz
      have hch1 := integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ => g (t : ℂ) * ((R : ℂ) * (𝓕 χ) (R * (t - x₀)))) x₀
      have hch2 := MeasureTheory.Measure.integral_comp_mul_left
        (g := fun u : ℝ => g ((x₀ + u / R : ℝ) : ℂ) * (𝓕 χ) u) R
      rw [abs_inv, abs_of_pos hR] at hch2
      have h2 : (∫ t : ℝ, g ((t + x₀ : ℝ) : ℂ) * ((R : ℂ) * (𝓕 χ) (R * (t + x₀ - x₀)))) =
          (R : ℂ) * ∫ t : ℝ, g ((x₀ + (R * t) / R : ℝ) : ℂ) * (𝓕 χ) (R * t) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        have ht1 : t + x₀ - x₀ = t := by ring
        have ht2 : x₀ + (R * t) / R = t + x₀ := by rw [mul_div_cancel_left₀ t hR.ne']; ring
        dsimp only
        rw [ht1, ht2]; ring
      rw [← hch1] at hz
      rw [h2, hch2] at hz
      simp only [Complex.real_smul] at hz
      have hRR : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne')]
      rw [← mul_assoc, hRR, one_mul] at hz
      exact hz
    have hdom : Tendsto (fun n : ℕ => ∫ u : ℝ, g ((x₀ + u / ((n : ℝ) + 1) : ℝ) : ℂ) * (𝓕 χ) u)
        atTop (𝓝 (∫ u : ℝ, g (x₀ : ℂ) * (𝓕 χ) u)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun u : ℝ => max M 0 * ‖(𝓕 χ) u‖) ?_ ?_ ?_ ?_
      · intro n
        exact ((hg.continuous.comp (Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_id.div_const _)))).mul (𝓕 χ).continuous).aestronglyMeasurable
      · exact (𝓕 χ).integrable.norm.const_mul (max M 0)
      · intro n
        refine Eventually.of_forall fun u => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
      · refine Eventually.of_forall fun u => ?_
        have h1 : Tendsto (fun n : ℕ => x₀ + u / ((n : ℝ) + 1)) atTop (𝓝 (x₀ + 0)) :=
          tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at h1
        exact ((hg.continuous.comp Complex.continuous_ofReal).tendsto x₀ |>.comp h1).mul tendsto_const_nhds
    have hzero_seq : (fun n : ℕ => ∫ u : ℝ, g ((x₀ + u / ((n : ℝ) + 1) : ℝ) : ℂ) * (𝓕 χ) u) =
        fun _ => 0 := funext fun n => hR_eq ((n : ℝ) + 1) (by positivity)
    rw [hzero_seq, integral_const_mul, hint_Fχ, mul_one] at hdom
    exact tendsto_nhds_unique hdom tendsto_const_nhds
  have hAn : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨((r / 2 : ℝ) : ℂ), hVU ⟨hrV ?_, ?_⟩, hreal (r / 2)⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
      linarith
    · exact Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
  intro z
  exact hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z)

private lemma solve_diffOp_eq_zero (L : List ℝ) (hnd : L.Nodup) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h0 : ∀ z : ℂ, diffOp L f z = 0) :
    ∃ c : ℝ → ℂ, ∀ z : ℂ, f z = ∑ s ∈ L.toFinset, c s * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * z) := by
  induction L generalizing f with
  | nil =>
    refine ⟨fun _ => 0, fun z => ?_⟩
    simpa [diffOp] using h0 z
  | cons s rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hs_not, hrest_nd⟩ := hnd
    let h : ℂ → ℂ := fun z => deriv f z - 2 * Real.pi * Complex.I * (s : ℂ) * f z
    have hh_diff : Differentiable ℂ h := hf.deriv.sub (hf.const_mul _)
    have hh0 : ∀ z, diffOp rest h z = 0 := fun z => by
      have := h0 z
      rwa [diffOp_step_comm s rest hf] at this
    obtain ⟨a, ha⟩ := ih hrest_nd hh_diff hh0
    let α (t : ℝ) : ℂ := 2 * Real.pi * Complex.I * (t : ℂ)
    let c (t : ℝ) : ℂ := if t = s then
      f 0 - ∑ r ∈ rest.toFinset, a r / (α r - α s)
      else a t / (α t - α s)
    let Φ (z : ℂ) : ℂ := Complex.exp (-α s * z) * f z -
      ∑ r ∈ rest.toFinset, (a r / (α r - α s)) * Complex.exp ((α r - α s) * z)
    have hΦ_deriv (z : ℂ) : HasDerivAt Φ 0 z := by
      have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-α s * w) * f w)
          (Complex.exp (-α s * z) * h z) z := by
        have hlin : HasDerivAt (fun w : ℂ => -α s * w) (-α s) z := by
          simpa only [mul_one] using (hasDerivAt_id' z).const_mul (-α s)
        have he : HasDerivAt (fun w : ℂ => Complex.exp (-α s * w))
            (Complex.exp (-α s * z) * (-α s)) z := hlin.cexp
        have hm := he.mul (hf z).hasDerivAt
        convert hm using 1
        dsimp only [h, α]; ring
      have h2 : HasDerivAt (fun w : ℂ =>
          ∑ r ∈ rest.toFinset, (a r / (α r - α s)) * Complex.exp ((α r - α s) * w))
          (∑ r ∈ rest.toFinset, a r * Complex.exp ((α r - α s) * z)) z := by
        have hterm (r : ℝ) (hr : r ∈ rest.toFinset) :
            HasDerivAt (fun w : ℂ => (a r / (α r - α s)) * Complex.exp ((α r - α s) * w))
              (a r * Complex.exp ((α r - α s) * z)) z := by
          have hrs : r ≠ s := fun heq => hs_not (heq ▸ List.mem_toFinset.mp hr)
          have hne : α r - α s ≠ 0 := by
            dsimp only [α]
            rw [← mul_sub, ← Complex.ofReal_sub]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
              (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
              (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hrs))
          have hlin : HasDerivAt (fun w : ℂ => (α r - α s) * w) (α r - α s) z := by
            simpa only [mul_one] using (hasDerivAt_id' z).const_mul (α r - α s)
          have he : HasDerivAt (fun w : ℂ => Complex.exp ((α r - α s) * w))
              (Complex.exp ((α r - α s) * z) * (α r - α s)) z := hlin.cexp
          convert he.const_mul (a r / (α r - α s)) using 1
          field_simp [hne]
        simpa using HasDerivAt.fun_sum hterm
      have hsum_eq : Complex.exp (-α s * z) * h z =
          ∑ r ∈ rest.toFinset, a r * Complex.exp ((α r - α s) * z) := by
        rw [ha z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [α]
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2; ring
      have hsub := h1.sub h2
      rwa [hsum_eq, sub_self] at hsub
    have hΦ_const (z : ℂ) : Φ z = Φ 0 :=
      is_const_of_deriv_eq_zero (fun w => (hΦ_deriv w).differentiableAt)
        (fun w => (hΦ_deriv w).deriv) z 0
    refine ⟨c, fun z => ?_⟩
    have hEq := hΦ_const z
    dsimp only [Φ] at hEq
    simp only [mul_zero, Complex.exp_zero, one_mul, mul_one] at hEq
    have hf_eq : f z = Complex.exp (α s * z) *
        ((f 0 - ∑ r ∈ rest.toFinset, a r / (α r - α s)) +
          ∑ r ∈ rest.toFinset, (a r / (α r - α s)) * Complex.exp ((α r - α s) * z)) := by
      have h1 : Complex.exp (-α s * z) * f z =
          (f 0 - ∑ r ∈ rest.toFinset, a r / (α r - α s)) +
            ∑ r ∈ rest.toFinset, (a r / (α r - α s)) * Complex.exp ((α r - α s) * z) := by
        linear_combination hEq
      rw [← h1, ← mul_assoc, ← Complex.exp_add, show α s * z + -α s * z = 0 by ring,
        Complex.exp_zero, one_mul]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hs_not)]
    rw [hf_eq, mul_add, Finset.mul_sum]
    congr 1
    · simp only [c, ite_true, α]; ring
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrs : r ≠ s := fun heq => hs_not (heq ▸ List.mem_toFinset.mp hr)
      simp only [c, ite_eq_right hrs]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; dsimp only [α]; ring

/-- Constant-coefficient spectral synthesis: if `f : ℂ → ℂ` is entire,
bounded on `|z.im| ≤ 2`, with `UpBound (2 π q) f` and `UpBound (2 π q) (LowerMirror f)`,
and `S : Finset ℝ` is a finite set of frequencies such that:
- around every `s ∉ S`, there is `ε > 0` with `∫ x, f x * (𝓕 φ) x = 0` for all
  compactly supported `φ : 𝓢(ℝ, ℂ)` supported in `(s - ε, s + ε)`;
- around every `s ∈ S`, there is `ε > 0` with
  `∫ x, (deriv f x - 2 * π * I * s * f x) * (𝓕 φ) x = 0` for all compactly
  supported `φ : 𝓢(ℝ, ℂ)` supported in `(s - ε, s + ε)`;
then there exist coefficients `c : S → ℂ` such that for all `z : ℂ`,
`f z = ∑ s : S, c s * Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * z)`. -/
theorem finite_spectrum_exponentials {f : ℂ → ℂ} {q : ℝ} {S : Finset ℝ}
    (hf : Differentiable ℂ f)
    (hstrip : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M)
    (_hup : UpBound (2 * Real.pi * q) f)
    (_hlow : UpBound (2 * Real.pi * q) (LowerMirror f))
    (hout : ∀ s : ℝ, s ∉ S → ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) → ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0)
    (hin : ∀ s ∈ S, ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
      ∫ x : ℝ, (deriv f (x : ℂ) - 2 * Real.pi * Complex.I * (s : ℂ) * f (x : ℂ)) * (𝓕 φ) x = 0) :
    ∃ c : S → ℂ, ∀ z : ℂ,
      f z = ∑ s : S, c s * Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * z) := by
  obtain ⟨M, _, hM⟩ := hstrip
  have hstrip2 : ∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M := ⟨M, hM⟩
  have hdiff_local (L : List ℝ) {h : ℂ → ℂ} {r₀ : ℝ} (hh : Differentiable ℂ h) (hr₀ : 0 < r₀)
      (hs_h : ∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ r₀ → ‖h z‖ ≤ M)
      {s ε : ℝ} (hloc : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) → ∫ x : ℝ, h (x : ℂ) * (𝓕 φ) x = 0) :
      ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
        ∫ x : ℝ, diffOp L h (x : ℂ) * (𝓕 φ) x = 0 := by
    induction L with
    | nil => exact hloc
    | cons a rest ih =>
      intro φ hc hsupp
      obtain ⟨M1, hM1⟩ := diffOp_strip_bound rest hh hr₀ hs_h (r₀ / 2) (half_pos hr₀) (half_lt_self hr₀)
      have hdiff_r := diffOp_differentiable rest hh
      have hdb : ∃ M' : ℝ, ∀ x : ℝ, ‖deriv (diffOp rest h) (x : ℂ)‖ ≤ M' :=
        ⟨M1 / (r₀ / 4), fun x =>
          deriv_strip_bound hdiff_r (by linarith only [hr₀]) hM1 (x : ℂ) (by simp; linarith only [hr₀])⟩
      obtain ⟨η, hηc, hηs, _, hη_int⟩ :=
        integral_deriv_fourier_eq hdiff_r ⟨M1, fun x => hM1 (x : ℂ) (by simp; linarith only [hr₀])⟩ hdb a φ hc
      change ∫ x : ℝ, (deriv (diffOp rest h) (x : ℂ) -
        2 * Real.pi * Complex.I * (a : ℂ) * diffOp rest h (x : ℂ)) * (𝓕 φ) x = 0
      rw [hη_int]
      exact ih η hηc (hηs.trans hsupp)
  let L : List ℝ := S.toList
  have hL_nd : L.Nodup := Finset.nodup_toList S
  have hL_fin : L.toFinset = S := by ext x; simp [L]
  let g : ℂ → ℂ := diffOp L f
  have hg_diff : Differentiable ℂ g := diffOp_differentiable L hf
  obtain ⟨Mg, hMg⟩ := diffOp_strip_bound L hf (by norm_num : (0 : ℝ) < 2) hstrip2 1 zero_lt_one one_lt_two
  have hg_loc (s : ℝ) : ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) → ∫ x : ℝ, g (x : ℂ) * (𝓕 φ) x = 0 := by
    by_cases hs : s ∈ S
    · obtain ⟨ε, hε, hε_in⟩ := hin s hs
      refine ⟨ε, hε, fun φ hc hsupp => ?_⟩
      have hsL : s ∈ L := Finset.mem_toList.mpr hs
      have hperm : L.Perm (s :: L.erase s) := List.perm_cons_erase hsL
      have hge : g = diffOp (s :: L.erase s) f := diffOp_perm hperm hf
      rw [hge, diffOp_step_comm s (L.erase s) hf]
      have h1_strip : ∃ M1 : ℝ, ∀ z : ℂ, |z.im| ≤ 1 →
          ‖deriv f z - 2 * Real.pi * Complex.I * (s : ℂ) * f z‖ ≤ M1 :=
        diffOp_strip_bound [s] hf (by norm_num : (0 : ℝ) < 2) hstrip2 1 zero_lt_one one_lt_two
      exact hdiff_local (L.erase s) (hf.deriv.sub (hf.const_mul _)) zero_lt_one h1_strip hε_in φ hc hsupp
    · obtain ⟨ε, hε, hε_out⟩ := hout s hs
      exact ⟨ε, hε, hdiff_local L hf (by norm_num : (0 : ℝ) < 2) hstrip2 hε_out⟩
  have hg_all := local_vanish_to_global hg_diff ⟨Mg, fun x => hMg (x : ℂ) (by norm_num)⟩ hg_loc
  have hg_zero := entire_zero_of_fourier_vanish hg_diff ⟨Mg, fun x => hMg (x : ℂ) (by norm_num)⟩ hg_all
  obtain ⟨c, hc⟩ := solve_diffOp_eq_zero L hL_nd hf hg_zero
  rw [hL_fin] at hc
  refine ⟨fun s => c s.1, fun z => ?_⟩
  rw [hc z, ← Finset.sum_coe_sort S]

/-! ### Part 3: Trigonometric polynomial to arithmetic progressions (`trig_poly_progressions`) -/

private lemma analytic_zero_order_unique {f h₁ h₂ : ℂ → ℂ} {z₀ : ℂ} {m₁ m₂ : ℕ}
    (hh₁ : AnalyticAt ℂ h₁ z₀) (hh₂ : AnalyticAt ℂ h₂ z₀)
    (hne₁ : h₁ z₀ ≠ 0) (hne₂ : h₂ z₀ ≠ 0)
    (heq₁ : ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ m₁ * h₁ z)
    (heq₂ : ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ m₂ * h₂ z) :
    m₁ = m₂ := by
  have hnot_lt (a b : ℕ) (ha hb : ℂ → ℂ) (hha : AnalyticAt ℂ ha z₀) (hhb : AnalyticAt ℂ hb z₀)
      (hnea : ha z₀ ≠ 0)
      (hea : ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ a * ha z)
      (heb : ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ b * hb z) (hlt : a < b) : False := by
    have hdiff : ∀ᶠ z in 𝓝[≠] z₀, ha z = (z - z₀) ^ (b - a) * hb z := by
      filter_upwards [hea.filter_mono nhdsWithin_le_nhds, heb.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hza hzb hne
      have ht : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
      have hpow : (z - z₀) ^ b = (z - z₀) ^ a * (z - z₀) ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      apply mul_left_cancel₀ (pow_ne_zero a ht)
      rw [← hza, hzb, hpow, mul_assoc]
    have hlim := tendsto_nhds_unique_of_eventuallyEq
      hha.continuousAt.continuousWithinAt
      (((continuousAt_id.sub continuousAt_const).pow (b - a)).mul hhb.continuousAt).continuousWithinAt
      hdiff
    have hba : b - a ≠ 0 := by omega
    simp [sub_self, zero_pow hba] at hlim
    exact hnea hlim
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · exact (hnot_lt m₁ m₂ h₁ h₂ hh₁ hh₂ hne₁ heq₁ heq₂ hlt).elim
  · exact heq
  · exact (hnot_lt m₂ m₁ h₂ h₁ hh₂ hh₁ hne₂ heq₂ heq₁ hgt).elim

/-- From a trigonometric polynomial `f(z) = e^{-π i u z} Q(e^{2π i (u/n) z})`
of exact degree `n` with `Q(0) ≠ 0` whose zeros are all real and match `p : I → ℝ`
with fiber multiplicities (`solution_zero_order`), deduce `HeightProgressions p n (n / u)`. -/
theorem trig_poly_progressions {p : I → ℝ} {u : ℝ} {n : ℕ} {f : ℂ → ℂ}
    (hu : 0 < u) (hn : 0 < n) (ht : LineTB p)
    (W : Window) (hf : Solution p (fun z => field W p z - spin u) f)
    (c : Fin (n + 1) → ℂ) (hc0 : c 0 ≠ 0) (hcn : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0)
    (hfeq : ∀ z : ℂ, f z = ∑ j : Fin (n + 1),
      c j * Complex.exp (2 * Real.pi * Complex.I * (-(u / 2) + u * (j.1 : ℝ) / (n : ℝ)) * z)) :
    HeightProgressions p n ((n : ℝ) / u) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep_pos : 0 < (n : ℝ) / u := div_pos hn_pos hu
  have hfreq_pos : 0 < u / (n : ℝ) := div_pos hu hn_pos
  let ew (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ) * z)
  let Q : Polynomial ℂ := ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.X ^ j.1
  have hQ_coeff (k : ℕ) : Q.coeff k = if hk : k < n + 1 then c ⟨k, hk⟩ else 0 := by
    have hsum : Q.coeff k = ∑ j : Fin (n + 1), (Polynomial.C (c j) * Polynomial.X ^ j.1).coeff k := by
      simpa [Q] using map_sum (Polynomial.lcoeff ℂ k) (fun j : Fin (n + 1) => Polynomial.C (c j) * Polynomial.X ^ j.1) Finset.univ
    rw [hsum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < n + 1
    · rw [dif_pos hk, Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ j.1 := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dif_neg hk]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : k ≠ j.1 := by omega
      simp [hne]
  have hQ_deg : Q.natDegree = n := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hQ_coeff k, dif_neg (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hQ_coeff n, dif_pos (Nat.lt_succ_self n)]
      exact hcn
  have hQ_eval0 : Q.eval 0 = c 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ_coeff 0, dif_pos (Nat.succ_pos n)]
    rfl
  have hf_Q (z : ℂ) : f z = Complex.exp (-(spin u) * z) * Q.eval (ew z) := by
    have hev : Q.eval (ew z) = ∑ j : Fin (n + 1), (Polynomial.C (c j) * Polynomial.X ^ j.1).eval (ew z) :=
      map_sum (Polynomial.evalRingHom (ew z))
        (fun j : Fin (n + 1) => Polynomial.C (c j) * Polynomial.X ^ j.1) Finset.univ
    rw [hfeq z, hev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ew]
    rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    unfold spin
    push_cast
    ring
  -- Factor `Q` over `ℂ` into `n` linear factors.
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hroots_card : Q.roots.card = n := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm, hQ_deg]
  let l : List ℂ := Q.roots.toList
  have hl : l.length = n := by
    dsimp only [l]; rw [Multiset.length_toList, hroots_card]
  let α : Fin n → ℂ := fun r => l.get (r.cast hl.symm)
  have hQ_prod (w : ℂ) : Q.eval w = Q.leadingCoeff * ∏ r : Fin n, (w - α r) := by
    have heq := Polynomial.Splits.eq_prod_roots hsplits
    have heval := congrArg (Polynomial.eval w) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X] at heval
    rw [heval]
    congr 1
    have h1 : (Q.roots.map fun a => w - a).prod = (l.map fun a => w - a).prod := by
      dsimp only [l]
      rw [← Multiset.prod_toList]
      have hp : (Q.roots.map (fun a => w - a)).toList.Perm (Q.roots.toList.map (fun a => w - a)) := by
        rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.map_coe, Multiset.coe_toList]
      exact hp.prod_eq
    have hlist_prod : ∀ (L : List ℂ), (L.map fun a => w - a).prod = ∏ i : Fin L.length, (w - L.get i) := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
          List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [ih]
        rfl
    rw [h1, hlist_prod l]
    rw [← Equiv.prod_comp (finCongr hl.symm)]
    rfl
  have hlead_ne : Q.leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff n, dif_pos (Nat.lt_succ_self n)]
    exact hcn
  have hf_prod (z : ℂ) : f z = Complex.exp (-(spin u) * z) * Q.leadingCoeff * ∏ r : Fin n, (ew z - α r) := by
    rw [hf_Q z, hQ_prod (ew z), mul_assoc]
  -- Every root `α r` has `‖α r‖ = 1` because `f` has only real zeros.
  have hα_ne0 (r : Fin n) : α r ≠ 0 := by
    intro h0
    have h1 := hQ_prod 0
    rw [hQ_eval0, Finset.prod_eq_zero (Finset.mem_univ r) (by simp [h0]), mul_zero] at h1
    exact hc0 h1
  have hα_unit (r : Fin n) : ‖α r‖ = 1 := by
    let β : ℂ := 2 * Real.pi * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ)
    have hβ_ne : β ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hfreq_pos.ne')
    let zr : ℂ := Complex.log (α r) / β
    have hew_zr : ew zr = α r := by
      dsimp only [ew, zr, β]
      rw [mul_div_cancel₀ _ hβ_ne, Complex.exp_log (hα_ne0 r)]
    have hfzr : f zr = 0 := by
      rw [hf_prod zr, Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hew_zr, sub_self]), mul_zero]
    obtain ⟨i, hi⟩ := (hf.zeros zr).mp hfzr
    rw [← hew_zr, hi]
    dsimp only [ew]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ) * (p i : ℂ) =
        ((2 * Real.pi * (u / (n : ℝ)) * p i : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  -- Choose `τ r ∈ [0, n / u)` with `ew (τ r) = α r`.
  have hτ_ex (r : Fin n) : ∃ t : ℝ, 0 ≤ t ∧ t < (n : ℝ) / u ∧ ew (t : ℂ) = α r := by
    let a : ℝ := Complex.arg (α r) / (2 * Real.pi)
    let t : ℝ := (a - (⌊a⌋ : ℝ)) * ((n : ℝ) / u)
    have ha : a * (2 * Real.pi) = Complex.arg (α r) :=
      div_mul_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity)
    have ht_lo : 0 ≤ t := mul_nonneg (sub_nonneg.mpr (Int.floor_le a)) hstep_pos.le
    have ht_hi : t < (n : ℝ) / u := by
      have h1 : a - (⌊a⌋ : ℝ) < 1 := by linarith only [Int.lt_floor_add_one a]
      calc t = (a - (⌊a⌋ : ℝ)) * ((n : ℝ) / u) := rfl
        _ < 1 * ((n : ℝ) / u) := mul_lt_mul_of_pos_right h1 hstep_pos
        _ = (n : ℝ) / u := one_mul _
    refine ⟨t, ht_lo, ht_hi, ?_⟩
    dsimp only [ew]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ) * (t : ℂ) =
        (Complex.arg (α r) : ℂ) * Complex.I - (⌊a⌋ : ℂ) * (2 * Real.pi * Complex.I) := by
      have ht_mul : (u / (n : ℝ)) * t = a - (⌊a⌋ : ℝ) := by
        dsimp only [t]; field_simp [hu.ne', hn_pos.ne']
      have h1 : 2 * Real.pi * ((u / (n : ℝ)) * t) = Complex.arg (α r) - (⌊a⌋ : ℝ) * (2 * Real.pi) := by
        rw [ht_mul]; linarith only [ha]
      have h2 : ((2 * Real.pi * ((u / (n : ℝ)) * t) : ℝ) : ℂ) * Complex.I =
          ((Complex.arg (α r) - (⌊a⌋ : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [h1]
      push_cast at h2 ⊢
      linear_combination h2
    rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    simpa only [hα_unit r, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (α r)
  choose τ hτ_lo hτ_hi hτ_eq using hτ_ex
  -- Characterization of `ew x = α r` for `x : ℝ`.
  have hew_iff (x : ℝ) (r : Fin n) :
      ew (x : ℂ) = α r ↔ ∃ m : ℤ, x = τ r + (m : ℝ) * ((n : ℝ) / u) := by
    rw [← hτ_eq r]
    dsimp only [ew]
    have hdiv : Complex.exp (2 * Real.pi * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ) * (x : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ) * (τ r : ℂ)) ↔
        Complex.exp (2 * Real.pi * Complex.I * (((x - τ r) * (u / (n : ℝ)) : ℝ) : ℂ)) = 1 := by
      rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
      congr 2; push_cast; ring
    rw [hdiv, exp_two_pi_I_mul_real_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have h1 : x - τ r = (m : ℝ) * ((n : ℝ) / u) := by
        have h2 := congrArg (fun v => v * ((n : ℝ) / u)) hm
        rw [mul_assoc] at h2
        have hc : u / (n : ℝ) * ((n : ℝ) / u) = 1 := by field_simp [hu.ne', hn_pos.ne']
        rw [hc, mul_one] at h2
        exact h2
      linarith only [h1]
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      rw [hm, add_sub_cancel_left]
      field_simp [hu.ne', hn_pos.ne']
  -- Fiber cardinality matching at every `x : ℝ`.
  have hew_diff : Differentiable ℂ ew :=
    ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).const_mul _).cexp
  have hew_deriv_ne (z : ℂ) : deriv ew z ≠ 0 := by
    have hlin : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ) * w)
        (2 * Real.pi * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ)) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul _
    have hd : HasDerivAt ew (ew z * (2 * Real.pi * Complex.I * ((u / (n : ℝ) : ℝ) : ℂ))) z :=
      hlin.cexp
    rw [hd.deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hfreq_pos.ne'))
  have hcard_match (x : ℝ) (S : Finset I) (hs : fiber p (x : ℂ) S) :
      S.card = (Finset.univ.filter (fun r : Fin n => ew (x : ℂ) = α r)).card := by
    obtain ⟨h₂, hh₂_an, hh₂_ne, hh₂_eq⟩ := solution_zero_order W ht hf (x : ℂ) hs
    let Rx : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => ew (x : ℂ) = α r)
    let h₁ (z : ℂ) : ℂ :=
      Complex.exp (-(spin u) * z) * Q.leadingCoeff *
        (∏ r ∈ Rx, dslope (fun w => ew w - α r) (x : ℂ) z) *
        (∏ r ∈ Finset.univ \ Rx, (ew z - α r))
    have hh₁_an : AnalyticAt ℂ h₁ (x : ℂ) := by
      have he1 : AnalyticAt ℂ (fun z => Complex.exp (-(spin u) * z) * Q.leadingCoeff) (x : ℂ) :=
        ((((differentiable_id.const_mul _).cexp).mul_const _).analyticAt (x : ℂ))
      have hp1 : AnalyticAt ℂ (fun z => ∏ r ∈ Rx, dslope (fun w => ew w - α r) (x : ℂ) z) (x : ℂ) := by
        induction Rx using Finset.induction_on with
        | empty => simpa using analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := (x : ℂ))
        | insert r s hr ih =>
          have hfn : (fun z => ∏ a ∈ insert r s, dslope (fun w => ew w - α a) (x : ℂ) z) =
              fun z => dslope (fun w => ew w - α r) (x : ℂ) z *
                ∏ a ∈ s, dslope (fun w => ew w - α a) (x : ℂ) z := by
            funext z; exact Finset.prod_insert hr
          rw [hfn]
          exact ((hew_diff.sub_const (α r)).analyticAt (x : ℂ) |>.dslope (x : ℂ)).mul ih
      have hp2 : AnalyticAt ℂ (fun z => ∏ r ∈ Finset.univ \ Rx, (ew z - α r)) (x : ℂ) := by
        induction (Finset.univ \ Rx) using Finset.induction_on with
        | empty => simpa using analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := (x : ℂ))
        | insert r s hr ih =>
          have hfn : (fun z => ∏ a ∈ insert r s, (ew z - α a)) =
              fun z => (ew z - α r) * ∏ a ∈ s, (ew z - α a) := by
            funext z; exact Finset.prod_insert hr
          rw [hfn]
          exact ((hew_diff.sub_const (α r)).analyticAt (x : ℂ)).mul ih
      exact (he1.mul hp1).mul hp2
    have hh₁_ne : h₁ (x : ℂ) ≠ 0 := by
      dsimp only [h₁]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hlead_ne) ?_) ?_
      · refine Finset.prod_ne_zero_iff.mpr fun r _ => ?_
        rw [dslope_same, deriv_sub_const]
        exact hew_deriv_ne (x : ℂ)
      · refine Finset.prod_ne_zero_iff.mpr fun r hr => ?_
        have hnot : ew (x : ℂ) ≠ α r := by
          have := (Finset.mem_sdiff.mp hr).2
          simpa [Rx] using this
        exact sub_ne_zero.mpr hnot
    have hh₁_eq : ∀ z : ℂ, f z = (z - (x : ℂ)) ^ Rx.card * h₁ z := by
      intro z
      rw [hf_prod z, ← Finset.prod_sdiff (Finset.subset_univ Rx)]
      have hRx_prod : (∏ r ∈ Rx, (ew z - α r)) =
          (z - (x : ℂ)) ^ Rx.card * ∏ r ∈ Rx, dslope (fun w => ew w - α r) (x : ℂ) z := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hzero : (fun w => ew w - α r) (x : ℂ) = 0 := by
          have := (Finset.mem_filter.mp hr).2; exact sub_eq_zero.mpr this
        have hsd := sub_smul_dslope_of_zero (f := fun w => ew w - α r) (a := (x : ℂ)) hzero z
        rw [smul_eq_mul] at hsd
        exact hsd.symm
      rw [hRx_prod]
      dsimp only [h₁]; ring
    exact analytic_zero_order_unique hh₂_an hh₁_an hh₂_ne hh₁_ne hh₂_eq (Eventually.of_forall hh₁_eq)
  -- Build the global bijection `σ : ℤ × Fin n ≃ I` by gluing fiber bijections.
  have huniq_m (x : ℝ) (r : Fin n) (m₁ m₂ : ℤ)
      (h1 : τ r + (m₁ : ℝ) * ((n : ℝ) / u) = x) (h2 : τ r + (m₂ : ℝ) * ((n : ℝ) / u) = x) :
      m₁ = m₂ := by
    have hmul : ((m₁ : ℝ) - (m₂ : ℝ)) * ((n : ℝ) / u) = 0 := by linarith only [h1, h2]
    have hsub : (m₁ : ℝ) = (m₂ : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hstep_pos.ne')
    exact_mod_cast hsub
  have hfiber_biject (x : ℝ) :
      ∃ e : {q : ℤ × Fin n // τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u) = x} ≃ {i : I // p i = x}, True := by
    obtain ⟨S, hS⟩ := fiber_exists ht (x : ℂ)
    let Rx : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => ew (x : ℂ) = α r)
    have hS_eq : {i : I // p i = x} ≃ {i : I // i ∈ S} :=
      Equiv.subtypeEquivRight fun i => by
        constructor
        · intro hi; exact (hS i).mpr (by rw [hi])
        · intro hi; exact (Complex.ofReal_injective ((hS i).mp hi)).symm
    have hR_eq : {q : ℤ × Fin n // τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u) = x} ≃ {r : Fin n // r ∈ Rx} := by
      have hm_ex (r : {r : Fin n // r ∈ Rx}) : ∃ m : ℤ, τ r.1 + (m : ℝ) * ((n : ℝ) / u) = x := by
        obtain ⟨m, hm⟩ := (hew_iff x r.1).mp (Finset.mem_filter.mp r.2).2
        exact ⟨m, hm.symm⟩
      choose mof hmof using hm_ex
      exact
        { toFun := fun q => ⟨q.1.2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hew_iff x q.1.2).mpr ⟨q.1.1, q.2.symm⟩⟩⟩
          invFun := fun r => ⟨(mof r, r.1), hmof r⟩
          left_inv := fun ⟨⟨m, r⟩, hq⟩ => by
            apply Subtype.ext
            simp only [Prod.mk.injEq, and_true]
            exact huniq_m x r _ m
              (hmof ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hew_iff x r).mpr ⟨m, hq.symm⟩⟩⟩) hq
          right_inv := fun ⟨r, hr⟩ => by rfl }
    have hcard : Fintype.card {r : Fin n // r ∈ Rx} = Fintype.card {i : I // i ∈ S} := by
      simp only [Fintype.card_coe]
      exact (hcard_match x S hS).symm
    exact ⟨(hR_eq.trans (Fintype.equivOfCardEq hcard)).trans hS_eq.symm, trivial⟩
  choose ef _ using hfiber_biject
  let fwd (q : ℤ × Fin n) : I := (ef (τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u)) ⟨q, rfl⟩).1
  have hfwd_p (q : ℤ × Fin n) : p (fwd q) = τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u) :=
    (ef (τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u)) ⟨q, rfl⟩).2
  let bwd (i : I) : ℤ × Fin n := ((ef (p i)).symm ⟨i, rfl⟩).1
  have hbwd_p (i : I) : τ (bwd i).2 + ((bwd i).1 : ℝ) * ((n : ℝ) / u) = p i :=
    ((ef (p i)).symm ⟨i, rfl⟩).2
  refine ⟨τ, { toFun := fwd, invFun := bwd, left_inv := ?_, right_inv := ?_ }, fun m r => hfwd_p (m, r)⟩
  · intro q
    dsimp only [bwd]
    have hx : p (fwd q) = τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u) := hfwd_p q
    have h1 : ∀ (y : ℝ) (hy : y = τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u))
        (i : {i : I // p i = y}) (hi : i.1 = fwd q), ((ef y).symm i).1 = q := by
      rintro _ rfl ⟨i, hi⟩ rfl
      have : (⟨fwd q, hi⟩ : {i : I // p i = τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u)}) =
          ef (τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u)) ⟨q, rfl⟩ := Subtype.ext rfl
      rw [this, Equiv.symm_apply_apply]
    exact h1 (p (fwd q)) hx ⟨fwd q, rfl⟩ rfl
  · intro i
    dsimp only [fwd]
    have hx : τ (bwd i).2 + ((bwd i).1 : ℝ) * ((n : ℝ) / u) = p i := hbwd_p i
    have h1 : ∀ (y : ℝ) (hy : y = p i)
        (q : {q : ℤ × Fin n // τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u) = y}) (hq : q.1 = bwd i),
        (ef y q).1 = i := by
      rintro _ rfl ⟨q, hq⟩ rfl
      have : (⟨bwd i, hq⟩ : {q : ℤ × Fin n // τ q.2 + (q.1 : ℝ) * ((n : ℝ) / u) = p i}) =
          (ef (p i)).symm ⟨i, rfl⟩ := Subtype.ext rfl
      rw [this, Equiv.apply_symm_apply]
    exact h1 (τ (bwd i).2 + ((bwd i).1 : ℝ) * ((n : ℝ) / u)) hx ⟨bwd i, rfl⟩ rfl

/-! ### Part 4: Determinant polynomial expansion & local interpolation -/

private lemma det_one_add_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (Z : ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + Z • A).det =
      ∑ B : Finset (Fin n),
        Z ^ B.card * (A.submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hprod_exp (σ : Equiv.Perm (Fin n)) :
      (∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) + Z • A) i (σ i)) =
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
          Z ^ B.card * ((∏ i ∈ B, A i (σ i)) * ∏ i ∈ Finset.univ \ B, if i = σ i then (1 : ℂ) else 0) := by
    have h1 : (∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) + Z • A) i (σ i)) =
        ∏ i ∈ (Finset.univ : Finset (Fin n)), (Z * A i (σ i) + if i = σ i then (1 : ℂ) else 0) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Matrix.one_apply, add_comm]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
  simp_rw [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul, hprod_exp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpow_univ : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := Finset.powerset_univ
  rw [hpow_univ]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hpull :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        (Z ^ B.card * ((∏ i ∈ B, A i (σ i)) * ∏ i ∈ Finset.univ \ B, if i = σ i then (1 : ℂ) else 0))) =
      Z ^ B.card * ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ((∏ i ∈ B, A i (σ i)) * ∏ i ∈ Finset.univ \ B, if i = σ i then (1 : ℂ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hpull]
  congr 1
  -- Restrict sum over `σ : Perm (Fin n)` to permutations fixing `Bᶜ`, in bijection with `Perm (Fin B.card)`.
  let eB : Fin B.card ≃ {i : Fin n // i ∈ B} := B.orderIsoOfFin rfl |>.toEquiv
  let liftPerm (τ : Equiv.Perm (Fin B.card)) : Equiv.Perm (Fin n) :=
    Equiv.Perm.ofSubtype (eB.permCongr τ)
  have hlift_inj : Function.Injective liftPerm :=
    Equiv.Perm.ofSubtype_injective.comp eB.permCongr.injective
  have hlift_sign (τ : Equiv.Perm (Fin B.card)) : Equiv.Perm.sign (liftPerm τ) = Equiv.Perm.sign τ := by
    dsimp only [liftPerm]
    rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
  have hlift_apply_mem (τ : Equiv.Perm (Fin B.card)) (k : Fin B.card) :
      liftPerm τ (B.orderEmbOfFin rfl k) = B.orderEmbOfFin rfl (τ k) := by
    change Equiv.Perm.ofSubtype (eB.permCongr τ) (eB k).1 = (eB (τ k)).1
    rw [Equiv.Perm.ofSubtype_apply_coe]
    simp [Equiv.permCongr_apply]
  have hlift_apply_notMem (τ : Equiv.Perm (Fin B.card)) {i : Fin n} (hi : i ∉ B) :
      liftPerm τ i = i := Equiv.Perm.ofSubtype_apply_of_not_mem _ hi
  rw [← Matrix.det_transpose, Matrix.det_apply]
  let S_B : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i ∉ B, σ i = i)
  have hrestrict :
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
        ((∏ i ∈ B, A i (σ i)) * ∏ i ∈ Finset.univ \ B, if i = σ i then (1 : ℂ) else 0)) =
      ∑ σ ∈ S_B, (Equiv.Perm.sign σ : ℂ) * (∏ i ∈ B, A i (σ i)) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun σ : Equiv.Perm (Fin n) => ∀ i ∉ B, σ i = i) Finset.univ)]
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      have hfix : ∀ i ∉ B, σ i = i := (Finset.mem_filter.mp hσ).2
      have hprod1 : (∏ i ∈ Finset.univ \ B, if i = σ i then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hnot : i ∉ B := (Finset.mem_sdiff.mp hi).2
          rw [hfix i hnot, if_pos rfl]
      rw [hprod1, mul_one]
    · intro σ _ hnot
      have hex : ∃ i, i ∉ B ∧ σ i ≠ i := by
        by_contra hall
        push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨i₀, hi₀_not, hi₀_ne⟩ := hex
      have hprod0 : (∏ i ∈ Finset.univ \ B, if i = σ i then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀_not⟩)
          (if_neg hi₀_ne.symm)
      rw [hprod0, mul_zero, mul_zero]
  rw [hrestrict]
  symm
  refine Finset.sum_bij (fun τ _ => liftPerm τ) ?_ ?_ ?_ ?_
  · intro τ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => hlift_apply_notMem τ hi⟩
  · intro τ₁ _ τ₂ _ h; exact hlift_inj h
  · intro σ hσ
    have hfix : ∀ i ∉ B, σ i = i := (Finset.mem_filter.mp hσ).2
    have hmem_iff (i : Fin n) : σ i ∈ B ↔ i ∈ B := by
      constructor
      · intro hsi
        by_contra hi
        rw [hfix i hi] at hsi
        exact hi hsi
      · intro hi
        by_contra hsi
        have heq : σ (σ i) = σ i := hfix (σ i) hsi
        rw [σ.injective heq] at hsi
        exact hsi hi
    let σB : Equiv.Perm {i : Fin n // i ∈ B} := Equiv.Perm.subtypePerm σ hmem_iff
    refine ⟨eB.symm.permCongr σB, Finset.mem_univ _, ?_⟩
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ B
    · change Equiv.Perm.ofSubtype (eB.permCongr (eB.symm.permCongr σB)) i = σ i
      have hcancel : eB.permCongr (eB.symm.permCongr σB) = σB := by
        ext ⟨x, hx⟩; simp [Equiv.permCongr_apply]
      rw [hcancel]
      exact Equiv.Perm.ofSubtype_apply_of_mem σB hi
    · exact (hlift_apply_notMem _ hi).trans (hfix i hi).symm
  · intro τ _
    simp only [Units.smul_def, zsmul_eq_mul, hlift_sign, Matrix.transpose_apply,
      Matrix.submatrix_apply]
    congr 1
    rw [← Finset.prod_coe_sort B (fun i => A i (liftPerm τ i))]
    rw [← Equiv.prod_comp eB]
    refine Finset.prod_congr rfl fun k _ => ?_
    change A (B.orderEmbOfFin rfl k) (B.orderEmbOfFin rfl (τ k)) =
      A (eB k).1 (liftPerm τ (eB k).1)
    have hek : (eB k).1 = B.orderEmbOfFin rfl k := rfl
    rw [hek, hlift_apply_mem]

private lemma det_one_add_smul_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (Z : ℂ) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) + Z • A).det =
      ∑ B : Finset (Fin n),
        (1 + Z) ^ (n - B.card) * (-Z) ^ B.card *
          ((1 - A).submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)).det := by
  have hne (w : ℂ) (hw : 1 + w ≠ 0) :
      ((1 : Matrix (Fin n) (Fin n) ℂ) + w • A).det =
        ∑ B : Finset (Fin n),
          (1 + w) ^ (n - B.card) * (-w) ^ B.card *
            ((1 - A).submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)).det := by
    have hmat : (1 : Matrix (Fin n) (Fin n) ℂ) + w • A =
        (1 + w) • ((1 : Matrix (Fin n) (Fin n) ℂ) + (-w / (1 + w)) • (1 - A)) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp [hw]
      ring
    rw [hmat, Matrix.det_smul, Fintype.card_fin, det_one_add_smul (1 - A) (-w / (1 + w)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hle : B.card ≤ n := by simpa using B.card_le_univ
    rw [div_pow, ← mul_assoc]
    congr 1
    have hpow : (1 + w) ^ n = (1 + w) ^ (n - B.card) * (1 + w) ^ B.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero B.card hw)]
  by_cases hZ : 1 + Z ≠ 0
  · exact hne Z hZ
  · have hcontL : Continuous (fun w : ℂ => ((1 : Matrix (Fin n) (Fin n) ℂ) + w • A).det) := by
      have heq : (fun w : ℂ => ((1 : Matrix (Fin n) (Fin n) ℂ) + w • A).det) =
          fun w => ∑ B : Finset (Fin n),
            w ^ B.card * (A.submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)).det :=
        funext (det_one_add_smul A)
      rw [heq]; fun_prop
    have hcontR : Continuous (fun w : ℂ => ∑ B : Finset (Fin n),
        (1 + w) ^ (n - B.card) * (-w) ^ B.card *
          ((1 - A).submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)).det) := by fun_prop
    have hev : ∀ᶠ w in 𝓝[≠] Z,
        ((1 : Matrix (Fin n) (Fin n) ℂ) + w • A).det =
          ∑ B : Finset (Fin n), (1 + w) ^ (n - B.card) * (-w) ^ B.card *
            ((1 - A).submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)).det := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      refine hne w ?_
      intro h0
      apply hw
      simp only [Set.mem_singleton_iff]
      have hZ0 : 1 + Z = 0 := not_not.mp hZ
      linear_combination h0 - hZ0
    exact tendsto_nhds_unique_of_eventuallyEq
      hcontL.continuousAt.continuousWithinAt hcontR.continuousAt.continuousWithinAt hev

private lemma exists_pos_lt_finset {α : Type*} (S : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ S, 0 < g x) : ∃ ε > 0, ∀ x ∈ S, ε < g x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | insert a s _ ih =>
    obtain ⟨ε, hε, hs⟩ := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    have ha : 0 < g a := hg a (Finset.mem_insert_self a s)
    refine ⟨min ε (g a / 2), lt_min hε (half_pos ha), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact (min_le_right _ _).trans_lt (half_lt_self ha)
    · exact (min_le_left _ _).trans_lt (hs x hxs)

private lemma local_vanish_to_deriv_annihilate {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hstrip : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M)
    {s ε c : ℝ}
    (hvan : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
      ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0) :
    ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
      ∫ x : ℝ, (deriv f (x : ℂ) - 2 * Real.pi * Complex.I * (c : ℂ) * f (x : ℂ)) * (𝓕 φ) x = 0 := by
  obtain ⟨M, _, hM⟩ := hstrip
  have hdb : ∃ M' : ℝ, ∀ x : ℝ, ‖deriv f (x : ℂ)‖ ≤ M' :=
    ⟨M / 1, fun x => deriv_strip_bound hf one_pos hM (x : ℂ) (by norm_num)⟩
  intro φ hc hsupp
  obtain ⟨η, hηc, hηs, _, hη_int⟩ :=
    integral_deriv_fourier_eq hf ⟨M, fun x => hM (x : ℂ) (by norm_num)⟩ hdb c φ hc
  rw [hη_int]
  exact hvan η hηc (hηs.trans hsupp)

private lemma local_deriv_annihilate_to_vanish {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hstrip : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M)
    {s c ε : ℝ} (hε : 0 < ε) (hne : s ≠ c)
    (hann : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
      ∫ x : ℝ, (deriv f (x : ℂ) - 2 * Real.pi * Complex.I * (c : ℂ) * f (x : ℂ)) * (𝓕 φ) x = 0) :
    ∃ ε' > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε') (s + ε') →
      ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0 := by
  obtain ⟨M, _, hM⟩ := hstrip
  have hdb : ∃ M' : ℝ, ∀ x : ℝ, ‖deriv f (x : ℂ)‖ ≤ M' :=
    ⟨M / 1, fun x => deriv_strip_bound hf one_pos hM (x : ℂ) (by norm_num)⟩
  let ε' : ℝ := min ε (|s - c| / 2)
  have hε' : 0 < ε' := lt_min hε (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  refine ⟨ε', hε', fun φ hc hsupp => ?_⟩
  have hc_not : c ∉ tsupport φ := by
    intro hmem
    have h1 := hsupp hmem
    have h2 : |s - c| < ε' := by
      rw [abs_lt]
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have h3 : ε' ≤ |s - c| / 2 := min_le_right _ _
    have h4 : 0 < |s - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith
  let denom (t : ℝ) : ℂ := 2 * Real.pi * Complex.I * ((t - c : ℝ) : ℂ)
  have hdenom_ne (t : ℝ) (ht : t ≠ c) : denom t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr ht))
  let g (t : ℝ) : ℂ := if t = c then 0 else φ t / denom t
  have hg_sub : tsupport g ⊆ tsupport φ := by
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro t ht
    change g t ≠ 0 at ht
    by_cases htc : t = c
    · simp [g, htc] at ht
    · simp only [g, ite_eq_right htc] at ht
      exact subset_tsupport φ (fun h0 => ht (by rw [h0, zero_div]))
  have hgc : HasCompactSupport g :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport g) hg_sub
  have hgd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases htc : t = c
    · subst htc
      have hopen : (tsupport φ)ᶜ ∈ 𝓝 t := (isClosed_tsupport φ).isOpen_compl.mem_nhds hc_not
      have hev : g =ᶠ[𝓝 t] fun _ : ℝ => (0 : ℂ) := by
        filter_upwards [hopen] with x hx
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        by_cases hxt : x = t <;> simp [g, hxt, hφ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hopen : {x : ℝ | x ≠ c} ∈ 𝓝 t := isOpen_ne.mem_nhds htc
      have hev : g =ᶠ[𝓝 t] fun x : ℝ => φ x * (denom x)⁻¹ := by
        filter_upwards [hopen] with x hx
        simp [g, hx, div_eq_mul_inv]
      have hden_sm : ContDiff ℝ ∞ denom :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const))
      exact ((φ.smooth ⊤).contDiffAt.mul (hden_sm.contDiffAt.inv (hdenom_ne t htc))).congr_of_eventuallyEq hev
  let ψ : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap hgc hgd
  obtain ⟨η, _, _, hη_eq, hη_int⟩ :=
    integral_deriv_fourier_eq hf ⟨M, fun x => hM (x : ℂ) (by norm_num)⟩ hdb c ψ hgc
  have hηφ : η = φ := by
    ext t
    rw [hη_eq t]
    change denom t * g t = φ t
    by_cases htc : t = c
    · subst htc
      simp [g, image_eq_zero_of_notMem_tsupport hc_not]
    · simp only [g, ite_eq_right htc]
      exact mul_div_cancel₀ (φ t) (hdenom_ne t htc)
  rw [← hηφ, ← hη_int]
  refine hann ψ hgc (hg_sub.trans (hsupp.trans ?_))
  intro x hx
  have hle : ε' ≤ ε := min_le_left _ _
  exact ⟨by linarith [hx.1, hle], by linarith [hx.2, hle]⟩

/-- Local determinant interpolation equation `(2)` for `n` distinct labels `y : Fin n → E4`
in a fixed horizontal stack `(D, b)` with canonical height function `f`. -/
private lemma local_det_interp {X : Config} {u : ℝ} {D : Stack X u} {b : Frame}
    (hu : 2 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hfix : ∀ i, D.b i = b)
    {n : ℕ} (hn : 0 < n) (y : Fin n → E4)
    (hy_inj : Function.Injective y)
    (hy_mem : ∀ i, y i ∈ spectrum3 D.v b)
    (hy_dist : ∀ i j, ‖y i - y j‖ < 1)
    (W : Window) (V : Fin n → Fin n → Window)
    (hW : W.c < 1) (hV : ∀ i j, i ≠ j → (V i j).c < pairWeight y i j)
    (hVsym : ∀ i j, V i j = V j i)
    {f : ℂ → ℂ} (hf : Solution D.height (fun z => field W D.height z - spin u) f)
    (hf_strip : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M)
    (hf_up : UpBound (Real.pi * u) f)
    (s : ℝ) {a b_deg : ℕ} (hab : a + b_deg ≤ n)
    (hcutA : ∀ B : Finset (Fin n), a < B.card →
      s < windowPermSum (fun i j => if i = j then W.a else (V i j).a)
        (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) - u / 2)
    (hcutB : ∀ B : Finset (Fin n), b_deg < B.card →
      u / 2 - windowPermSum (fun i j => if i = j then W.a else (V i j).a)
        (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) < s) :
    ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
      (a + b_deg < n → ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0) ∧
      (∫ x : ℝ, (deriv f (x : ℂ) -
        2 * Real.pi * Complex.I * ((-(u / 2) + u * (a : ℝ) / (n : ℝ) : ℝ) : ℂ) * f (x : ℂ)) * (𝓕 φ) x = 0) := by
  have hu0 : 0 < u := by linarith only [hu]
  have htb : LineTB D.height := D.bounded ht
  have hg0 : heightGap D.height (fun _ => 1) u 1 := D.unweighted hu0 ht hg
  let w (i : Fin n) (idx : D.I) : ℂ := phase4 (D.p idx) (y i)
  have hw_unit (i : Fin n) (idx : D.I) : ‖w i idx‖ = 1 := phase_norm _ _
  have hgoff (i j : Fin n) (hij : i ≠ j) :
      heightGap D.height (fun idx => w i idx * conj (w j idx)) 0 (pairWeight y i j) := by
    have hyij : y i ≠ y j := fun heq => hij (hy_inj heq)
    have hmem_sub : y i - y j ∈ spectrum3 D.v b := by
      rw [sub_eq_add_neg]; exact spectrum3_add (hy_mem i) (spectrum3_neg (hy_mem j))
    have hne0 : y i - y j ≠ 0 := sub_ne_zero.mpr hyij
    have hw_eq : D.mode (y i - y j) = fun idx => w i idx * conj (w j idx) := by
      funext idx
      simp only [Stack.mode, hfix idx, modeAt, hmem_sub, ↓reduceIte, w]
      rw [sub_eq_add_neg, phase4_right_add]
      congr 1
      unfold phase4
      rw [inner_neg_right, ← Complex.exp_conj]
      congr 1
      push_cast
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [← hw_eq]
    exact D.weighted hu0 ht hg hmem_sub.1 hne0 (hy_dist i j)
  -- Entire extensions `GA B` for `f * det A_{B,B}` and `GB B` for `f * det (I - A)_{B,B}`.
  have hGA_ex (B : Finset (Fin n)) :=
    minorA_entire_and_strip W V hu0 htb hw_unit hf hf_strip (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)
  choose GA hGA_diff hGA_strip hGA_clear using hGA_ex
  have hGB_ex (B : Finset (Fin n)) :=
    minorIsubA_entire_and_strip W V hu0 htb hw_unit hf hf_strip (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)
  choose GB hGB_diff hGB_strip hGB_clear using hGB_ex
  -- Helper: two entire functions agreeing on `0 < ζ.im` agree everywhere on `ℂ`.
  have hentire_eq {F₁ F₂ : ℂ → ℂ} (h1 : Differentiable ℂ F₁) (h2 : Differentiable ℂ F₂)
      (hup : ∀ ζ : ℂ, 0 < ζ.im → F₁ ζ = F₂ ζ) : ∀ z : ℂ, F₁ z = F₂ z := by
    have hAn : AnalyticOnNhd ℂ (fun z => F₁ z - F₂ z) Set.univ :=
      fun z _ => (h1.sub h2).analyticAt z
    have hev : ∀ᶠ ζ in 𝓝 Complex.I, F₁ ζ - F₂ ζ = 0 := by
      have hopen : IsOpen {ζ : ℂ | (0 : ℝ) < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < Complex.I.im)] with ζ hζ
      exact sub_eq_zero.mpr (hup ζ hζ)
    intro z
    exact sub_eq_zero.mp (hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ Complex.I) hev (Set.mem_univ z))
  -- Polynomial identity on `ℂ`: `∑ B, Z^|B| GA B z = ∑ B, (1+Z)^(n-|B|) (-Z)^|B| GB B z`.
  have hpoly_pt (Z : ℂ) (z : ℂ) :
      (∑ B : Finset (Fin n), Z ^ B.card * GA B z) =
        ∑ B : Finset (Fin n), (1 + Z) ^ (n - B.card) * (-Z) ^ B.card * GB B z := by
    refine hentire_eq
      (fun ζ => DifferentiableAt.fun_sum fun B _ => (hGA_diff B ζ).const_mul _)
      (fun ζ => DifferentiableAt.fun_sum fun B _ => (hGB_diff B ζ).const_mul _) ?_ z
    intro ζ hζ
    have hcl : clear D.height ζ := fun idx hi => by
      have := congrArg Complex.im hi; simp at this; linarith only [hζ, this]
    have hL : (∑ B : Finset (Fin n), Z ^ B.card * GA B ζ) =
        f ζ * ((1 : Matrix (Fin n) (Fin n) ℂ) + Z • Amat W V D.height u w ζ).det := by
      rw [det_one_add_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [hGA_clear B ζ hcl]; ring
    have hR : (∑ B : Finset (Fin n), (1 + Z) ^ (n - B.card) * (-Z) ^ B.card * GB B ζ) =
        f ζ * ((1 : Matrix (Fin n) (Fin n) ℂ) + Z • Amat W V D.height u w ζ).det := by
      rw [det_one_add_smul_sub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [hGB_clear B ζ hcl]; ring
    rw [hL, hR]
  -- Explicit formulas for `GA ∅` and `GA {i}`.
  have hGA_empty (z : ℂ) : GA ∅ z = f z := by
    refine hentire_eq (hGA_diff ∅) hf.hol ?_ z
    intro ζ hζ
    have hcl : clear D.height ζ := fun idx hi => by
      have := congrArg Complex.im hi; simp at this; linarith only [hζ, this]
    rw [hGA_clear ∅ ζ hcl]
    haveI : IsEmpty (Fin (∅ : Finset (Fin n)).card) := by
      rw [Finset.card_empty]; infer_instance
    have hdet1 : ((Amat W V D.height u w ζ).submatrix
        ((∅ : Finset (Fin n)).orderEmbOfFin rfl) ((∅ : Finset (Fin n)).orderEmbOfFin rfl)).det = 1 :=
      Matrix.det_isEmpty
    rw [hdet1, mul_one]
  have hspin_ne : spin u ≠ 0 := by
    dsimp only [spin]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hu0.ne')
  have hGA_singleton (i : Fin n) (z : ℂ) :
      GA {i} z = (2 * spin u)⁻¹ * (deriv f z + spin u * f z) := by
    refine hentire_eq (hGA_diff {i})
      ((hf.hol.deriv.add (hf.hol.const_mul _)).const_mul _) ?_ z
    intro ζ hζ
    have hcl : clear D.height ζ := fun idx hi => by
      have := congrArg Complex.im hi; simp at this; linarith only [hζ, this]
    rw [hGA_clear {i} ζ hcl]
    have hcard1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    have hemb0 : ({i} : Finset (Fin n)).orderEmbOfFin rfl ⟨0, by omega⟩ = i := by
      have hmem : ({i} : Finset (Fin n)).orderEmbOfFin rfl ⟨0, by omega⟩ ∈ ({i} : Finset (Fin n)) :=
        Finset.orderEmbOfFin_mem _ rfl _
      exact Finset.mem_singleton.mp hmem
    have hdet1 : ((Amat W V D.height u w ζ).submatrix
        (({i} : Finset (Fin n)).orderEmbOfFin rfl) (({i} : Finset (Fin n)).orderEmbOfFin rfl)).det =
        Amat W V D.height u w ζ i i := by
      rw [← Matrix.det_reindex_self (finCongr hcard1)]
      rw [Matrix.det_fin_one]
      change Amat W V D.height u w ζ (({i} : Finset (Fin n)).orderEmbOfFin rfl ⟨0, by omega⟩)
        (({i} : Finset (Fin n)).orderEmbOfFin rfl ⟨0, by omega⟩) = _
      rw [hemb0]
    rw [hdet1]
    have hAii : Amat W V D.height u w ζ i i = (2 * spin u)⁻¹ * field W D.height ζ := by
      simp only [Amat, Cmat, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.of_apply, ite_true, smul_eq_mul]
      field_simp [hspin_ne]
      ring
    have hode : deriv f ζ = (field W D.height ζ - spin u) * f ζ := (hf.ode ζ hζ).deriv
    change f ζ * Amat W V D.height u w ζ i i = (2 * spin u)⁻¹ * (deriv f ζ + spin u * f ζ)
    rw [hAii, hode]
    ring
  -- Choose `ε > 0` separating `s` from all excluded `A` and `I - A` thresholds.
  let a_mat : Fin n → Fin n → ℝ := fun i j => if i = j then W.a else (V i j).a
  let SA : Finset (Finset (Fin n)) := Finset.univ.filter (fun B => a < B.card)
  let SB : Finset (Finset (Fin n)) := Finset.univ.filter (fun B => b_deg < B.card)
  obtain ⟨εA, hεA, hεA_lt⟩ := exists_pos_lt_finset SA
    (fun B => windowPermSum a_mat (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) - u / 2 - s)
    (fun B hB => sub_pos.mpr (hcutA B (Finset.mem_filter.mp hB).2))
  obtain ⟨εB, hεB, hεB_lt⟩ := exists_pos_lt_finset SB
    (fun B => s - (u / 2 - windowPermSum a_mat (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)))
    (fun B hB => sub_pos.mpr (hcutB B (Finset.mem_filter.mp hB).2))
  let ε : ℝ := min εA εB
  have hε : 0 < ε := lt_min hεA hεB
  refine ⟨ε, hε, fun φ hc hsupp => ?_⟩
  -- Integrability of `GA B * 𝓕 φ` and `GB B * 𝓕 φ`.
  have hint_GA (B : Finset (Fin n)) :
      Integrable (fun x : ℝ => GA B (x : ℂ) * (𝓕 φ) x) volume := by
    obtain ⟨C, hC⟩ := hGA_strip B
    refine Integrable.mono' ((𝓕 φ).integrable.norm.const_mul (max C 0))
      (((hGA_diff B).continuous.comp Complex.continuous_ofReal).mul (𝓕 φ).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC (x : ℂ) (by norm_num)).trans (le_max_left _ _)) (norm_nonneg _)
  have hint_GB (B : Finset (Fin n)) :
      Integrable (fun x : ℝ => GB B (x : ℂ) * (𝓕 φ) x) volume := by
    obtain ⟨C, hC⟩ := hGB_strip B
    refine Integrable.mono' ((𝓕 φ).integrable.norm.const_mul (max C 0))
      (((hGB_diff B).continuous.comp Complex.continuous_ofReal).mul (𝓕 φ).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC (x : ℂ) (by norm_num)).trans (le_max_left _ _)) (norm_nonneg _)
  -- Excluded `GA B` and `GB B` vanish against `𝓕 φ`.
  have hGA_van (B : Finset (Fin n)) (hB : a < B.card) :
      ∫ x : ℝ, GA B (x : ℂ) * (𝓕 φ) x = 0 := by
    have hsup := (minorA_support W V hu0 htb hw_unit hW hV hVsym hg0 hgoff hf_up hf.mirror
      (hGA_diff B) (hGA_strip B) (hGA_clear B)).1
    refine hsup φ hc (hsupp.trans fun t ht => ?_)
    have h1 : ε < windowPermSum a_mat (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) - u / 2 - s :=
      (min_le_left _ _).trans_lt (hεA_lt B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩))
    exact show t < windowPermSum a_mat (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) - u / 2 by
      linarith [ht.2, h1]
  have hGB_van (B : Finset (Fin n)) (hB : b_deg < B.card) :
      ∫ x : ℝ, GB B (x : ℂ) * (𝓕 φ) x = 0 := by
    have hsup := (minorIsubA_support W V hu0 htb hw_unit hW hV hVsym hg0 hgoff hf_up hf.mirror
      (hGB_diff B) (hGB_strip B) (hGB_clear B)).2
    refine hsup φ hc (hsupp.trans fun t ht => ?_)
    have h1 : ε < s - (u / 2 - windowPermSum a_mat (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)) :=
      (min_le_right _ _).trans_lt (hεB_lt B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩))
    exact show u / 2 - windowPermSum a_mat (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) < t by
      linarith [ht.1, h1]
  -- Define polynomials `Q` and `Q'` and prove `Q = Q'`.
  let Q : Polynomial ℂ :=
    ∑ B : Finset (Fin n), Polynomial.C (∫ x : ℝ, GA B (x : ℂ) * (𝓕 φ) x) * Polynomial.X ^ B.card
  let Q' : Polynomial ℂ :=
    ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card ≤ b_deg),
      Polynomial.C (∫ x : ℝ, GB B (x : ℂ) * (𝓕 φ) x) *
        (Polynomial.X + 1) ^ (n - B.card) * (-Polynomial.X) ^ B.card
  have hint_sum (s : Finset (Finset (Fin n))) (F : Finset (Fin n) → ℝ → ℂ)
      (hF : ∀ i ∈ s, Integrable (F i) volume) :
      (∫ x : ℝ, ∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x : ℝ, F i x := by
    have hint_fin (t : Finset (Finset (Fin n))) (ht : ∀ i ∈ t, Integrable (F i) volume) :
        Integrable (fun x : ℝ => ∑ i ∈ t, F i x) volume := by
      induction t using Finset.induction_on with
      | empty => simpa using integrable_zero ℝ ℂ volume
      | insert a u ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a u)).add
          (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hF a (Finset.mem_insert_self a t))
        (hint_fin t fun i hi => hF i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
  have hQQ' : Q = Q' := by
    refine Polynomial.funext fun Z => ?_
    have hevQ : Q.eval Z = ∫ x : ℝ, (∑ B : Finset (Fin n), Z ^ B.card * GA B (x : ℂ)) * (𝓕 φ) x := by
      have h1 : Q.eval Z = ∑ B : Finset (Fin n),
          (Polynomial.C (∫ x : ℝ, GA B (x : ℂ) * (𝓕 φ) x) * Polynomial.X ^ B.card).eval Z := by
        change (Polynomial.evalRingHom Z) Q =
          ∑ B : Finset (Fin n), (Polynomial.evalRingHom Z)
            (Polynomial.C (∫ x : ℝ, GA B (x : ℂ) * (𝓕 φ) x) * Polynomial.X ^ B.card)
        dsimp only [Q]
        exact map_sum (Polynomial.evalRingHom Z)
          (fun B : Finset (Fin n) => Polynomial.C (∫ x : ℝ, GA B (x : ℂ) * (𝓕 φ) x) * Polynomial.X ^ B.card)
          Finset.univ
      rw [h1]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Finset.sum_mul]
      symm
      refine (hint_sum Finset.univ (fun B x => Z ^ B.card * GA B (x : ℂ) * (𝓕 φ) x) (fun B _ => by
        have h := (hint_GA B).const_mul (Z ^ B.card)
        simpa only [mul_assoc] using h)).trans ?_
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [mul_comm _ (Z ^ B.card), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
    have hevQ' : Q'.eval Z =
        ∫ x : ℝ, (∑ B : Finset (Fin n), (1 + Z) ^ (n - B.card) * (-Z) ^ B.card * GB B (x : ℂ)) * (𝓕 φ) x := by
      simp only [Finset.sum_mul]
      refine Eq.trans ?_ (hint_sum Finset.univ
        (fun B x => (1 + Z) ^ (n - B.card) * (-Z) ^ B.card * GB B (x : ℂ) * (𝓕 φ) x) (fun B _ => by
          have h := (hint_GB B).const_mul ((1 + Z) ^ (n - B.card) * (-Z) ^ B.card)
          simpa only [mul_assoc] using h)).symm
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
        (p := fun B => B.card ≤ b_deg)]
      have hbad : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => ¬B.card ≤ b_deg),
          ∫ x : ℝ, ((1 + Z) ^ (n - B.card) * (-Z) ^ B.card * GB B (x : ℂ)) * (𝓕 φ) x) = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        have hgt : b_deg < B.card := by have := (Finset.mem_filter.mp hB).2; omega
        have hpull : (fun x : ℝ => ((1 + Z) ^ (n - B.card) * (-Z) ^ B.card * GB B (x : ℂ)) * (𝓕 φ) x) =
            fun x : ℝ => ((1 + Z) ^ (n - B.card) * (-Z) ^ B.card) * (GB B (x : ℂ) * (𝓕 φ) x) := by
          funext x; ring
        rw [hpull, integral_const_mul, hGB_van B hgt, mul_zero]
      rw [hbad, add_zero]
      have h2 : Q'.eval Z = ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card ≤ b_deg),
          (Polynomial.C (∫ x : ℝ, GB B (x : ℂ) * (𝓕 φ) x) *
            (Polynomial.X + 1) ^ (n - B.card) * (-Polynomial.X) ^ B.card).eval Z := by
        change (Polynomial.evalRingHom Z) Q' =
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) => B.card ≤ b_deg),
            (Polynomial.evalRingHom Z) (Polynomial.C (∫ x : ℝ, GB B (x : ℂ) * (𝓕 φ) x) *
              (Polynomial.X + 1) ^ (n - B.card) * (-Polynomial.X) ^ B.card)
        dsimp only [Q']
        exact map_sum (Polynomial.evalRingHom Z)
          (fun B : Finset (Fin n) => Polynomial.C (∫ x : ℝ, GB B (x : ℂ) * (𝓕 φ) x) *
            (Polynomial.X + 1) ^ (n - B.card) * (-Polynomial.X) ^ B.card)
          (Finset.univ.filter (fun B : Finset (Fin n) => B.card ≤ b_deg))
      rw [h2]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hpull : (fun x : ℝ => ((1 + Z) ^ (n - B.card) * (-Z) ^ B.card * GB B (x : ℂ)) * (𝓕 φ) x) =
          fun x : ℝ => ((1 + Z) ^ (n - B.card) * (-Z) ^ B.card) * (GB B (x : ℂ) * (𝓕 φ) x) := by
        funext x; ring
      rw [hpull, integral_const_mul]
      ring
    rw [hevQ, hevQ']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hpoly_pt Z (x : ℂ)]
  have hQ_coeff_sum (k : ℕ) : Q.coeff k = ∑ B : Finset (Fin n),
      (∫ x : ℝ, GA B (x : ℂ) * (𝓕 φ) x) * (if k = B.card then (1 : ℂ) else 0) := by
    have h1 : Q.coeff k = ∑ B : Finset (Fin n),
        (Polynomial.C (∫ x : ℝ, GA B (x : ℂ) * (𝓕 φ) x) * Polynomial.X ^ B.card).coeff k := by
      simpa [Q] using map_sum (Polynomial.lcoeff ℂ k)
        (fun B : Finset (Fin n) => Polynomial.C (∫ x : ℝ, GA B (x : ℂ) * (𝓕 φ) x) * Polynomial.X ^ B.card)
        Finset.univ
    rw [h1]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hdeg : ∀ k, a < k → Q.coeff k = 0 := by
    intro k hk
    rw [hQ_coeff_sum k]
    refine Finset.sum_eq_zero fun B _ => ?_
    by_cases hBk : k = B.card
    · subst hBk; simp [hGA_van B hk]
    · simp [hBk]
  have hdiv : (Polynomial.X + 1 : Polynomial ℂ) ^ (n - b_deg) ∣ Q := by
    rw [hQQ']
    refine Finset.dvd_sum fun B hB => ?_
    have hle : B.card ≤ b_deg := (Finset.mem_filter.mp hB).2
    have hpow : (Polynomial.X + 1 : Polynomial ℂ) ^ (n - b_deg) ∣ (Polynomial.X + 1) ^ (n - B.card) :=
      pow_dvd_pow _ (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  obtain ⟨hlt_zero, hcoeff1⟩ := poly_interp_eq hdeg hdiv hab
  -- Compute `Q.coeff 0` and `Q.coeff 1`.
  have hQ0 : Q.coeff 0 = ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x := by
    rw [hQ_coeff_sum 0, Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp only [Finset.card_empty, ite_true, mul_one]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hGA_empty]
    · intro B _ hBne
      have hne0 : (0 : ℕ) ≠ B.card :=
        (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hBne)).symm
      simp [hne0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hQ1 : Q.coeff 1 = (n : ℂ) * (2 * spin u)⁻¹ *
      ∫ x : ℝ, (deriv f (x : ℂ) + spin u * f (x : ℂ)) * (𝓕 φ) x := by
    rw [hQ_coeff_sum 1]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n)))))]
    · rw [Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]
      have hterm (i : Fin n) :
          (∫ x : ℝ, GA {i} (x : ℂ) * (𝓕 φ) x) * (if 1 = ({i} : Finset (Fin n)).card then (1 : ℂ) else 0) =
            (2 * spin u)⁻¹ * ∫ x : ℝ, (deriv f (x : ℂ) + spin u * f (x : ℂ)) * (𝓕 φ) x := by
        simp only [Finset.card_singleton, ite_true, mul_one]
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hGA_singleton i (x : ℂ)]; ring
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    · intro B _ hnot
      have hne1 : 1 ≠ B.card := by
        intro h1
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1.symm
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      simp [hne1]
  constructor
  · intro hlt
    rw [← hQ0, hlt_zero hlt, Polynomial.coeff_zero]
  · obtain ⟨M, _, hM⟩ := hf_strip
    have hint_f : Integrable (fun x : ℝ => f (x : ℂ) * (𝓕 φ) x) volume := by
      refine Integrable.mono' ((𝓕 φ).integrable.norm.const_mul (max M 0))
        ((hf.hol.continuous.comp Complex.continuous_ofReal).mul (𝓕 φ).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM (x : ℂ) (by norm_num)).trans (le_max_left _ _)) (norm_nonneg _)
    have hint_df : Integrable (fun x : ℝ => deriv f (x : ℂ) * (𝓕 φ) x) volume := by
      refine Integrable.mono' ((𝓕 φ).integrable.norm.const_mul (max (M / 1) 0))
        ((hf.hol.deriv.continuous.comp Complex.continuous_ofReal).mul (𝓕 φ).continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      have hdb := deriv_strip_bound hf.hol one_pos hM (x : ℂ) (by norm_num)
      exact mul_le_mul_of_nonneg_right (hdb.trans (le_max_left _ _)) (norm_nonneg _)
    have hEq := hcoeff1
    rw [hQ0, hQ1] at hEq
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2s_ne : 2 * spin u ≠ 0 := mul_ne_zero two_ne_zero hspin_ne
    have hlin : (∫ x : ℝ, (deriv f (x : ℂ) + spin u * f (x : ℂ)) * (𝓕 φ) x) =
        ((a : ℂ) * (2 * spin u) / (n : ℂ)) * (∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x) := by
      have h1 := congrArg (fun z : ℂ => ((2 * spin u) / (n : ℂ)) * z) hEq
      have hL : (2 * spin u) / (n : ℂ) * ((n : ℂ) * (2 * spin u)⁻¹ *
          ∫ x : ℝ, (deriv f (x : ℂ) + spin u * f (x : ℂ)) * (𝓕 φ) x) =
          ∫ x : ℝ, (deriv f (x : ℂ) + spin u * f (x : ℂ)) * (𝓕 φ) x := by
        field_simp [hn_ne, h2s_ne]
      rw [hL] at h1
      rw [h1]; ring
    have hsplit1 : (fun x : ℝ => (deriv f (x : ℂ) + spin u * f (x : ℂ)) * (𝓕 φ) x) =
        fun x : ℝ => deriv f (x : ℂ) * (𝓕 φ) x + spin u * (f (x : ℂ) * (𝓕 φ) x) := by
      funext x; ring
    have hsplit2 : (fun x : ℝ => (deriv f (x : ℂ) -
        2 * Real.pi * Complex.I * ((-(u / 2) + u * (a : ℝ) / (n : ℝ) : ℝ) : ℂ) * f (x : ℂ)) * (𝓕 φ) x) =
        fun x : ℝ => deriv f (x : ℂ) * (𝓕 φ) x +
          (spin u - (a : ℂ) * (2 * spin u) / (n : ℂ)) * (f (x : ℂ) * (𝓕 φ) x) := by
      funext x
      unfold spin
      push_cast
      ring
    rw [hsplit1, integral_add hint_df (hint_f.const_mul _), integral_const_mul] at hlin
    rw [hsplit2, integral_add hint_df (hint_f.const_mul _), integral_const_mul]
    linear_combination hlin

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} {s : Finset ι}
    {f : ι → α → ℂ} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Leading coefficient extraction from an exponential polynomial and `leading_growth`. -/
private lemma exp_poly_leading_coeffs {f : ℂ → ℂ} {u γ : ℝ} {n : ℕ} {c_lead : ℂ}
    (hu : 0 < u) (hγ : 0 < γ) (hn : 0 < n)
    (hf_mir : ∀ z, conj (f (conj z)) = f z)
    (hf_err : UpBound (Real.pi * u - γ) (fun z => f z - c_lead * Complex.exp (-spin u * z)))
    (c : Fin (n + 1) → ℂ)
    (hfeq : ∀ z : ℂ, f z = ∑ j : Fin (n + 1),
      c j * Complex.exp (2 * Real.pi * Complex.I * (-(u / 2) + u * (j.1 : ℝ) / (n : ℝ)) * z)) :
    c 0 = c_lead ∧ c ⟨n, Nat.lt_succ_self n⟩ = conj c_lead := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨B, hB_pos, hB⟩ := hf_err
  -- Evaluate at `z = Y * I` as `Y → +∞`.
  have hexp_pos (j : Fin (n + 1)) (Y : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (-(u / 2) + u * (j.1 : ℝ) / (n : ℝ)) * ((Y : ℂ) * Complex.I)) *
        ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ) =
      ((Real.exp (-(2 * Real.pi * u * (j.1 : ℝ) / (n : ℝ) * Y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (2 * (Real.pi : ℂ) * (-(u / 2 : ℂ) + (u : ℂ) * (j.1 : ℂ) / (n : ℂ)) * (Y : ℂ)) * hI2
  have hlim_sum_pos : Tendsto (fun Y : ℝ => f ((Y : ℂ) * Complex.I) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ))
      atTop (𝓝 (c 0)) := by
    have hrewrite (Y : ℝ) :
        f ((Y : ℂ) * Complex.I) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ) =
          ∑ j : Fin (n + 1), c j * ((Real.exp (-(2 * Real.pi * u * (j.1 : ℝ) / (n : ℝ) * Y)) : ℝ) : ℂ) := by
      rw [hfeq _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, hexp_pos j Y]
    simp_rw [hrewrite]
    have htarget : c 0 = ∑ j : Fin (n + 1), if j = 0 then c 0 else 0 := by simp
    rw [htarget]
    refine tendsto_finset_sum' fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp
    · simp only [ite_eq_right hj]
      have hj_pos : (0 : ℝ) < (j.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h)))
      have hneg : -(2 * Real.pi * u * (j.1 : ℝ) / (n : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
      have hreal : Tendsto (fun Y : ℝ => Real.exp (-(2 * Real.pi * u * (j.1 : ℝ) / (n : ℝ)) * Y))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      have hfn : (fun Y : ℝ => c j * ((Real.exp (-(2 * Real.pi * u * (j.1 : ℝ) / (n : ℝ) * Y)) : ℝ) : ℂ)) =
          fun Y => c j * ((Real.exp (-(2 * Real.pi * u * (j.1 : ℝ) / (n : ℝ)) * Y) : ℝ) : ℂ) := by
        funext Y; congr 3; ring
      rw [hfn]
      simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hreal).const_mul (c j)
  have hlim_err_pos : Tendsto (fun Y : ℝ =>
      f ((Y : ℂ) * Complex.I) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ) - c_lead) atTop (𝓝 0) := by
    have hdecay : Tendsto (fun Y : ℝ => B * Real.exp (-γ * Y)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul B
    refine squeeze_zero_norm' ?_ hdecay
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    have hsp : Complex.exp (-spin u * ((Y : ℂ) * Complex.I)) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      have hzero : -spin u * ((Y : ℂ) * Complex.I) + ((-(Real.pi * u * Y) : ℝ) : ℂ) = 0 := by
        unfold spin; push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -((Real.pi : ℂ) * (u : ℂ) * (Y : ℂ)) * hI2
      rw [hzero, Complex.exp_zero]
    have hsub_eq : f ((Y : ℂ) * Complex.I) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ) - c_lead =
        (f ((Y : ℂ) * Complex.I) - c_lead * Complex.exp (-spin u * ((Y : ℂ) * Complex.I))) *
          ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ) := by
      rw [sub_mul, mul_assoc c_lead, hsp, mul_one]
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hb := hB ((Y : ℂ) * Complex.I) (by simpa using hY)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero] at hb
    calc ‖f ((Y : ℂ) * Complex.I) - c_lead * Complex.exp (-spin u * ((Y : ℂ) * Complex.I))‖ *
          Real.exp (-(Real.pi * u * Y))
        ≤ (B * Real.exp ((Real.pi * u - γ) * Y)) * Real.exp (-(Real.pi * u * Y)) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
      _ = B * Real.exp (-γ * Y) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hc0 : c 0 = c_lead := by
    have h1 := hlim_sum_pos.sub (tendsto_const_nhds (x := c_lead))
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 hlim_err_pos)
  -- Evaluate at `z = -Y * I` as `Y → +∞`.
  have hexp_neg (j : Fin (n + 1)) (Y : ℝ) :
      Complex.exp (2 * Real.pi * Complex.I * (-(u / 2) + u * (j.1 : ℝ) / (n : ℝ)) * (-((Y : ℂ) * Complex.I))) *
        ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ) =
      ((Real.exp (-(2 * Real.pi * u * ((n - j.1 : ℕ) : ℝ) / (n : ℝ) * Y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hjle : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
    rw [Nat.cast_sub hjle]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : (2 * (Real.pi : ℂ) * Complex.I * (-((u : ℂ) / 2) + (u : ℂ) * (j.1 : ℂ) / (n : ℂ)) *
        -((Y : ℂ) * Complex.I) + -((Real.pi : ℂ) * (u : ℂ) * (Y : ℂ))) =
        -(2 * (Real.pi : ℂ) * (u : ℂ) * ((n : ℂ) - (j.1 : ℂ)) / (n : ℂ) * (Y : ℂ)) := by
      have h2 : Complex.I * -((Y : ℂ) * Complex.I) = (Y : ℂ) := by
        linear_combination -(Y : ℂ) * hI2
      calc 2 * (Real.pi : ℂ) * Complex.I * (-((u : ℂ) / 2) + (u : ℂ) * (j.1 : ℂ) / (n : ℂ)) *
            -((Y : ℂ) * Complex.I) + -((Real.pi : ℂ) * (u : ℂ) * (Y : ℂ))
          = 2 * (Real.pi : ℂ) * (-((u : ℂ) / 2) + (u : ℂ) * (j.1 : ℂ) / (n : ℂ)) *
              (Complex.I * -((Y : ℂ) * Complex.I)) + -((Real.pi : ℂ) * (u : ℂ) * (Y : ℂ)) := by ring
        _ = 2 * (Real.pi : ℂ) * (-((u : ℂ) / 2) + (u : ℂ) * (j.1 : ℂ) / (n : ℂ)) * (Y : ℂ) +
              -((Real.pi : ℂ) * (u : ℂ) * (Y : ℂ)) := by rw [h2]
        _ = -(2 * (Real.pi : ℂ) * (u : ℂ) * ((n : ℂ) - (j.1 : ℂ)) / (n : ℂ) * (Y : ℂ)) := by
              field_simp [hn_ne]; ring
    exact h1
  let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hlim_sum_neg : Tendsto (fun Y : ℝ =>
      f (-((Y : ℂ) * Complex.I)) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ))
      atTop (𝓝 (c jn)) := by
    have hrewrite (Y : ℝ) :
        f (-((Y : ℂ) * Complex.I)) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ) =
          ∑ j : Fin (n + 1), c j * ((Real.exp (-(2 * Real.pi * u * ((n - j.1 : ℕ) : ℝ) / (n : ℝ) * Y)) : ℝ) : ℂ) := by
      rw [hfeq _, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, hexp_neg j Y]
    simp_rw [hrewrite]
    have htarget : c jn = ∑ j : Fin (n + 1), if j = jn then c jn else 0 := by simp
    rw [htarget]
    refine tendsto_finset_sum' fun j _ => ?_
    by_cases hj : j = jn
    · subst hj; simp [jn]
    · simp only [ite_eq_right hj]
      have hjlt : j.1 < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hj (Fin.ext h))
      have hsub_pos : (0 : ℝ) < ((n - j.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjlt)
      have hneg : -(2 * Real.pi * u * ((n - j.1 : ℕ) : ℝ) / (n : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
      have hreal : Tendsto (fun Y : ℝ => Real.exp (-(2 * Real.pi * u * ((n - j.1 : ℕ) : ℝ) / (n : ℝ)) * Y))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      have hfn : (fun Y : ℝ => c j * ((Real.exp (-(2 * Real.pi * u * ((n - j.1 : ℕ) : ℝ) / (n : ℝ) * Y)) : ℝ) : ℂ)) =
          fun Y => c j * ((Real.exp (-(2 * Real.pi * u * ((n - j.1 : ℕ) : ℝ) / (n : ℝ)) * Y) : ℝ) : ℂ) := by
        funext Y; congr 3; ring
      rw [hfn]
      simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hreal).const_mul (c j)
  have hlim_mir_neg : Tendsto (fun Y : ℝ =>
      f (-((Y : ℂ) * Complex.I)) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ))
      atTop (𝓝 (conj c_lead)) := by
    have hconj_fn : (fun Y : ℝ => f (-((Y : ℂ) * Complex.I)) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ)) =
        fun Y : ℝ => conj (f ((Y : ℂ) * Complex.I) * ((Real.exp (-(Real.pi * u * Y)) : ℝ) : ℂ)) := by
      funext Y
      rw [map_mul, Complex.conj_ofReal]
      congr 1
      rw [← hf_mir (-((Y : ℂ) * Complex.I))]
      simp
    rw [hconj_fn, ← hc0]
    exact (Complex.continuous_conj.tendsto (c 0)).comp hlim_sum_pos
  exact ⟨hc0, tendsto_nhds_unique hlim_sum_neg hlim_mir_neg⟩

/-- Lower bound comparing `windowPermSum` of perturbed window decay rates `a_mat`
against `permWeight y B`. -/
private lemma windowPermSum_ge_permWeight_sub {n : ℕ} {y : Fin n → E4}
    {a_mat : Fin n → Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i j : Fin n, pairWeight y i j - δ ≤ a_mat i j)
    (B : Finset (Fin n)) :
    permWeight y B - (B.card : ℝ) * δ ≤
      windowPermSum a_mat (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) := by
  unfold windowPermSum
  refine Finset.le_inf' _ _ fun σ _ => ?_
  let eB : Fin B.card ≃ {i : Fin n // i ∈ B} := (B.orderIsoOfFin rfl).toEquiv
  let τ : Equiv.Perm B := eB.permCongr σ
  have hpw : permWeight y B ≤ ∑ i : B, pairWeight y i.1 (τ i).1 :=
    Finset.inf'_le (f := fun ρ : Equiv.Perm B => ∑ i : B, pairWeight y i.1 (ρ i).1) (Finset.mem_univ τ)
  have hsum_eq : (∑ i : B, pairWeight y i.1 (τ i).1) =
      ∑ k : Fin B.card, pairWeight y (B.orderEmbOfFin rfl k) (B.orderEmbOfFin rfl (σ k)) := by
    rw [← Equiv.sum_comp eB]
    refine Finset.sum_congr rfl fun k _ => ?_
    change pairWeight y (eB k).1 (eB.permCongr σ (eB k)).1 = _
    simp [Equiv.permCongr_apply, eB]
  have hterm : (∑ k : Fin B.card, (pairWeight y (B.orderEmbOfFin rfl k) (B.orderEmbOfFin rfl (σ k)) - δ)) ≤
      ∑ k : Fin B.card, a_mat (B.orderEmbOfFin rfl k) (B.orderEmbOfFin rfl (σ k)) :=
    Finset.sum_le_sum fun k _ => ha _ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hterm
  linarith

private lemma pairWeight_symm {n : ℕ} (y : Fin n → E4) (i j : Fin n) :
    pairWeight y i j = pairWeight y j i := by
  unfold pairWeight
  rw [norm_sub_rev]

private lemma pairWeight_diag {n : ℕ} (y : Fin n → E4) (i : Fin n) :
    pairWeight y i i = 1 := by
  simp [pairWeight]

private lemma pairWeight_pos {n : ℕ} {y : Fin n → E4} (hd : ∀ i j, ‖y i - y j‖ < 1) (i j : Fin n) :
    0 < pairWeight y i j := by
  unfold pairWeight
  exact Real.sqrt_pos.mpr (by nlinarith [hd i j, norm_nonneg (y i - y j)])

/-- **Section 2 Height Theorem** (`HeightTransforms.HeightTheorem`). -/
theorem height_theorem_proof : HeightTheorem := by
  intro X u hu ht hg I p b e v hn hvol hpos n hn_pos y hy_inj hy_mem hy_dist hperm
  have hu0 : 0 < u := by linarith only [hu]
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let D : Stack X u :=
    { I := I, p := p, b := fun _ => b, e := e, v := v,
      unit := hn.1, normal := fun _ => hn, vol := fun _ => hvol,
      bound := ⟨‖b‖ + 1, by positivity, fun _ => le_add_of_nonneg_right zero_le_one⟩,
      pos := hpos }
  have hfix : ∀ i, D.b i = b := fun _ => rfl
  have htb : LineTB D.height := D.bounded ht
  have hg0 : heightGap D.height (fun _ => 1) u 1 := D.unweighted hu0 ht hg
  -- Choose a uniform margin `δ > 0` for windows `W` and symmetric `V i j`.
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := exists_pos_lt_finset (Finset.univ : Finset (Fin n × Fin n))
    (fun ij => pairWeight y ij.1 ij.2) (fun ij _ => pairWeight_pos hy_dist ij.1 ij.2)
  obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := exists_pos_lt_finset (Finset.univ : Finset (Fin n))
    (fun j => (minPermWeight y (j.1 + 1) (by omega) + minPermWeight y (n + 1 - (j.1 + 1)) (by omega) - u) /
      (2 * (n : ℝ)))
    (fun j _ => div_pos (sub_pos.mpr (hperm (j.1 + 1) (by omega) (by omega))) (by positivity))
  let δ : ℝ := min (min (1 / 2) δ₁) δ₂
  have hδ : 0 < δ := lt_min (lt_min (by norm_num) hδ₁) hδ₂
  have hδ_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_pw (i j : Fin n) : δ < pairWeight y i j :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (hδ₁_lt (i, j) (Finset.mem_univ _))
  obtain ⟨W, hWa, hWc⟩ := window_exists (show 0 < 1 - δ by linarith) (show 1 - δ < 1 by linarith)
  have hV_ex (i j : Fin n) : ∃ Wv : Window, pairWeight y i j - δ < Wv.a ∧ Wv.c < pairWeight y i j :=
    window_exists (sub_pos.mpr (hδ_pw i j)) (by linarith)
  choose V₀ hV₀a hV₀c using hV_ex
  let V (i j : Fin n) : Window := if i < j then V₀ i j else if j < i then V₀ j i else W
  have hVsym (i j : Fin n) : V i j = V j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt.mpr hij.le
      simp [V, hij, hnot]
    · simp [V]
    · have hnot : ¬ i < j := not_lt.mpr hji.le
      simp [V, hji, hnot]
  have hVc (i j : Fin n) (hij : i ≠ j) : (V i j).c < pairWeight y i j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [V, ite_eq_left hlt]; exact hV₀c i j
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      simp only [V, ite_eq_right hnot, ite_eq_left hgt]
      rw [pairWeight_symm y i j]; exact hV₀c j i
  let a_mat : Fin n → Fin n → ℝ := fun i j => if i = j then W.a else (V i j).a
  have ha_ge (i j : Fin n) : pairWeight y i j - δ ≤ a_mat i j := by
    by_cases hij : i = j
    · subst hij; simp only [a_mat, ite_true, pairWeight_diag]; linarith
    · simp only [a_mat, ite_eq_right hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp only [V, ite_eq_left hlt]; exact (hV₀a i j).le
      · have hnot : ¬ i < j := not_lt.mpr hgt.le
        simp only [V, ite_eq_right hnot, ite_eq_left hgt]
        rw [pairWeight_symm y i j]; exact (hV₀a j i).le
  -- Windowed permutation sums satisfy `u < w_a B₁ + w_a B₂` whenever `|B₁| ≥ j`, `|B₂| ≥ n + 1 - j`.
  let w_a (B : Finset (Fin n)) : ℝ := windowPermSum a_mat (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)
  have hwa_pair {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) {B₁ B₂ : Finset (Fin n)}
      (h1 : j ≤ B₁.card) (h2 : n + 1 - j ≤ B₂.card) : u < w_a B₁ + w_a B₂ := by
    have hB1_le : (B₁.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show B₁.card ≤ n by simpa using B₁.card_le_univ)
    have hB2_le : (B₂.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show B₂.card ≤ n by simpa using B₂.card_le_univ)
    have hw1 : minPermWeight y j hjn - (n : ℝ) * δ ≤ w_a B₁ := by
      have hm : minPermWeight y j hjn ≤ permWeight y B₁ :=
        Finset.inf'_le (f := permWeight y) (Finset.mem_filter.mpr ⟨Finset.mem_univ B₁, h1⟩)
      have hp := windowPermSum_ge_permWeight_sub hδ.le ha_ge B₁
      nlinarith
    have hw2 : minPermWeight y (n + 1 - j) (by omega) - (n : ℝ) * δ ≤ w_a B₂ := by
      have hm : minPermWeight y (n + 1 - j) (by omega) ≤ permWeight y B₂ :=
        Finset.inf'_le (f := permWeight y) (Finset.mem_filter.mpr ⟨Finset.mem_univ B₂, h2⟩)
      have hp := windowPermSum_ge_permWeight_sub hδ.le ha_ge B₂
      nlinarith
    have hj_fin : j - 1 < n := by omega
    have hδ_lt := (min_le_right (min (1 / 2) δ₁) δ₂).trans_lt (hδ₂_lt ⟨j - 1, hj_fin⟩ (Finset.mem_univ _))
    have hjeq : (⟨j - 1, hj_fin⟩ : Fin n).1 + 1 = j := by dsimp; omega
    have hmul : 2 * (n : ℝ) * δ < minPermWeight y j hjn + minPermWeight y (n + 1 - j) (by omega) - u := by
      have hdiv := (lt_div_iff₀ (show (0 : ℝ) < 2 * (n : ℝ) by positivity)).mp hδ_lt
      have hconv : minPermWeight y ((⟨j - 1, hj_fin⟩ : Fin n).1 + 1) (by omega) +
          minPermWeight y (n + 1 - ((⟨j - 1, hj_fin⟩ : Fin n).1 + 1)) (by omega) =
          minPermWeight y j hjn + minPermWeight y (n + 1 - j) (by omega) := by
        congr 1 <;> congr 1 <;> omega
      rw [hconv] at hdiv
      linarith
    linarith
  -- Canonical entire product `f` and its bounds.
  obtain ⟨f, hf⟩ := entire_line W hWc htb hg0
  obtain ⟨hs, c_lead, g_lead, K_lead, hc_lead, hK_lead, he_lead, hgK_lead⟩ :=
    leading_exp (ρ := u) W htb hu0 hf
  obtain ⟨hf_up, hf_err⟩ := leading_growth (u := u) (f := f) (c := c_lead) (G := g_lead)
    (mul_pos (by positivity) W.pos) hK_lead he_lead hgK_lead
  have hf_strip := middle_bound hf.hol hf.mirror hs (mul_pos Real.pi_pos hu0) hf_up
  have hf_up' : UpBound (2 * Real.pi * (u / 2)) f := by
    convert hf_up using 1; ring
  have hf_low : UpBound (2 * Real.pi * (u / 2)) (LowerMirror f) := by
    have hlm : LowerMirror f = f := funext hf.mirror
    rwa [hlm]
  -- Apply `local_det_interp` at every `s : ℝ`.
  let freqPt (j : Fin (n + 1)) : ℝ := -(u / 2) + u * (j.1 : ℝ) / (n : ℝ)
  let S : Finset ℝ := Finset.univ.image freqPt
  have hfreq_inj : Function.Injective freqPt := by
    intro j₁ j₂ heq
    have h1 : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by
      have hsub : u * ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (n : ℝ) = 0 := by
        dsimp only [freqPt] at heq; linear_combination heq
      have h2 := (div_eq_zero_iff.mp hsub).resolve_right hn_r.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hu0.ne')
    exact Fin.ext (by exact_mod_cast h1)
  have hloc_spec (s : ℝ) :
      (s ∉ S → ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) → ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0) ∧
      (s ∈ S → ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
        ∫ x : ℝ, (deriv f (x : ℂ) - 2 * Real.pi * Complex.I * (s : ℂ) * f (x : ℂ)) * (𝓕 φ) x = 0) := by
    -- Choose minimal `a, b_deg ≤ n` with `hcutA` and `hcutB`.
    have hexA : ∃ k : ℕ, k ≤ n ∧ ∀ B : Finset (Fin n), k < B.card → s < w_a B - u / 2 :=
      ⟨n, le_rfl, fun B hB => by
        have hle : B.card ≤ n := by simpa only [Fintype.card_fin] using B.card_le_univ
        omega⟩
    have hexB : ∃ k : ℕ, k ≤ n ∧ ∀ B : Finset (Fin n), k < B.card → u / 2 - w_a B < s :=
      ⟨n, le_rfl, fun B hB => by
        have hle : B.card ≤ n := by simpa only [Fintype.card_fin] using B.card_le_univ
        omega⟩
    let a : ℕ := Nat.find hexA
    let b_deg : ℕ := Nat.find hexB
    have ha_spec := Nat.find_spec hexA
    have hb_spec := Nat.find_spec hexB
    have hab : a + b_deg ≤ n := by
      by_contra hgt
      push Not at hgt
      have ha_pos : 1 ≤ a := by omega
      have hb_pos : 1 ≤ b_deg := by omega
      have ha_fail : ¬ (a - 1 ≤ n ∧ ∀ B : Finset (Fin n), a - 1 < B.card → s < w_a B - u / 2) :=
        Nat.find_min hexA (by omega)
      have hb_fail : ¬ (b_deg - 1 ≤ n ∧ ∀ B : Finset (Fin n), b_deg - 1 < B.card → u / 2 - w_a B < s) :=
        Nat.find_min hexB (by omega)
      have hB1_ex : ∃ B : Finset (Fin n), a ≤ B.card ∧ w_a B - u / 2 ≤ s := by
        by_contra hall; push Not at hall
        exact ha_fail ⟨by omega, fun B hB => hall B (by omega)⟩
      have hB2_ex : ∃ B : Finset (Fin n), b_deg ≤ B.card ∧ s ≤ u / 2 - w_a B := by
        by_contra hall; push Not at hall
        exact hb_fail ⟨by omega, fun B hB => hall B (by omega)⟩
      obtain ⟨B₁, hB1_c, hB1_w⟩ := hB1_ex
      obtain ⟨B₂, hB2_c, hB2_w⟩ := hB2_ex
      have hlt := hwa_pair ha_pos ha_spec.1 hB1_c (by omega : n + 1 - a ≤ B₂.card)
      linarith
    obtain ⟨ε, hε, hinterp⟩ := local_det_interp hu ht hg hfix hn_pos y hy_inj hy_mem hy_dist
      W V hWc hVc hVsym hf hf_strip hf_up s hab ha_spec.2 hb_spec.2
    let s_a : ℝ := -(u / 2) + u * (a : ℝ) / (n : ℝ)
    have hinterp2 : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
        ∫ x : ℝ, (deriv f (x : ℂ) - 2 * Real.pi * Complex.I * (s_a : ℂ) * f (x : ℂ)) * (𝓕 φ) x = 0 :=
      fun φ hc hs => (hinterp φ hc hs).2
    by_cases hlt : a + b_deg < n
    · have hvan : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
          ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0 :=
        fun φ hc hs => (hinterp φ hc hs).1 hlt
      exact ⟨fun _ => ⟨ε, hε, hvan⟩,
        fun _ => ⟨ε, hε, local_vanish_to_deriv_annihilate hf.hol hf_strip hvan⟩⟩
    · by_cases hs_eq : s = s_a
      · have hs_mem : s ∈ S := by
          rw [hs_eq]
          exact Finset.mem_image.mpr ⟨⟨a, Nat.lt_succ_of_le ha_spec.1⟩, Finset.mem_univ _, rfl⟩
        exact ⟨fun hnot => (hnot hs_mem).elim, fun _ => ⟨ε, hε, fun φ hc hs => by rw [hs_eq]; exact hinterp2 φ hc hs⟩⟩
      · obtain ⟨ε', hε', hvan⟩ := local_deriv_annihilate_to_vanish hf.hol hf_strip hε hs_eq hinterp2
        exact ⟨fun _ => ⟨ε', hε', hvan⟩,
          fun _ => ⟨ε', hε', local_vanish_to_deriv_annihilate hf.hol hf_strip hvan⟩⟩
  obtain ⟨cS, hcS⟩ := finite_spectrum_exponentials hf.hol hf_strip hf_up' hf_low
    (fun s hs => (hloc_spec s).1 hs) (fun s hs => (hloc_spec s).2 hs)
  let c : Fin (n + 1) → ℂ := fun j => cS ⟨freqPt j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  have hfeq (z : ℂ) : f z = ∑ j : Fin (n + 1),
      c j * Complex.exp (2 * Real.pi * Complex.I * (-(u / 2) + u * (j.1 : ℝ) / (n : ℝ)) * z) := by
    rw [hcS z]
    symm
    refine Finset.sum_bij (fun j _ => ⟨freqPt j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => hfreq_inj (congrArg Subtype.val h))
      (fun s _ => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp s.2
        exact ⟨j, Finset.mem_univ _, Subtype.ext hj⟩)
      (fun j _ => by simp [c, freqPt])
  obtain ⟨hc0_eq, hcn_eq⟩ := exp_poly_leading_coeffs hu0 (mul_pos (by positivity) W.pos) hn_pos
    hf.mirror hf_err c hfeq
  have hc0 : c 0 ≠ 0 := hc0_eq.symm ▸ hc_lead
  have hcn : c ⟨n, Nat.lt_succ_self n⟩ ≠ 0 := hcn_eq.symm ▸ (map_ne_zero (starRingEnd ℂ)).mpr hc_lead
  exact trig_poly_progressions hu0 hn_pos htb W hf c hc0 hcn hfeq

/-- Helper: lower bound for `windowPermSum` on 2- and 3-element subsets of a 3-point triangle. -/
private lemma permWeight_tri_2 {y : Fin 3 → E4} {hstar : ℝ}
    (hstar_le1 : hstar ≤ 1)
    (h01 : hstar ≤ pairWeight y 0 1) (h02 : hstar ≤ pairWeight y 0 2) (h12 : hstar ≤ pairWeight y 1 2)
    (B : Finset (Fin 3)) (hB : B.card = 2) :
    2 * hstar ≤ permWeight y B := by
  have hall (i j : Fin 3) : hstar ≤ pairWeight y i j := by
    fin_cases i <;> fin_cases j <;> simp only [pairWeight_diag]
    · exact hstar_le1
    · exact h01
    · exact h02
    · rw [pairWeight_symm]; exact h01
    · exact hstar_le1
    · exact h12
    · rw [pairWeight_symm]; exact h02
    · rw [pairWeight_symm]; exact h12
    · exact hstar_le1
  unfold permWeight
  refine Finset.le_inf' _ _ fun σ _ => ?_
  calc 2 * hstar = ∑ _ : B, hstar := by simp [hB]
    _ ≤ ∑ i : B, pairWeight y i.1 (σ i).1 := Finset.sum_le_sum fun i _ => hall i.1 (σ i).1

private lemma permWeight_tri_3 {y : Fin 3 → E4} {hstar : ℝ}
    (hstar_le1 : hstar ≤ 1)
    (h01 : hstar ≤ pairWeight y 0 1) (h02 : hstar ≤ pairWeight y 0 2) (h12 : hstar ≤ pairWeight y 1 2)
    {M : ℝ}
    (hM1 : M ≤ 3)
    (hM2 : M ≤ 1 + 2 * hstar)
    (hM3 : M ≤ pairWeight y 0 1 + pairWeight y 0 2 + pairWeight y 1 2) :
    M ≤ permWeight y (Finset.univ : Finset (Fin 3)) := by
  unfold permWeight
  refine Finset.le_inf' _ _ fun σ _ => ?_
  have hsum : (∑ i : (Finset.univ : Finset (Fin 3)), pairWeight y i.1 (σ i).1) =
      pairWeight y 0 (σ ⟨0, Finset.mem_univ _⟩).1 +
      pairWeight y 1 (σ ⟨1, Finset.mem_univ _⟩).1 +
      pairWeight y 2 (σ ⟨2, Finset.mem_univ _⟩).1 := by
    have h1 := Finset.sum_coe_sort (Finset.univ : Finset (Fin 3))
      (fun i => pairWeight y i (σ ⟨i, Finset.mem_univ _⟩).1)
    have h2 : (∑ i : (Finset.univ : Finset (Fin 3)), pairWeight y i.1 (σ i).1) =
        ∑ i : Fin 3, pairWeight y i (σ ⟨i, Finset.mem_univ _⟩).1 := by
      simpa using h1
    rw [h2, Fin.sum_univ_three]
  rw [hsum]
  have h01_ne : (σ ⟨0, Finset.mem_univ _⟩).1 ≠ (σ ⟨1, Finset.mem_univ _⟩).1 := fun h => by
    have := σ.injective (Subtype.ext h); simp at this
  have h02_ne : (σ ⟨0, Finset.mem_univ _⟩).1 ≠ (σ ⟨2, Finset.mem_univ _⟩).1 := fun h => by
    have := σ.injective (Subtype.ext h); simp at this
  have h12_ne : (σ ⟨1, Finset.mem_univ _⟩).1 ≠ (σ ⟨2, Finset.mem_univ _⟩).1 := fun h => by
    have := σ.injective (Subtype.ext h); simp at this
  generalize (σ ⟨0, Finset.mem_univ _⟩).1 = s0 at h01_ne h02_ne ⊢
  generalize (σ ⟨1, Finset.mem_univ _⟩).1 = s1 at h01_ne h12_ne ⊢
  generalize (σ ⟨2, Finset.mem_univ _⟩).1 = s2 at h02_ne h12_ne ⊢
  have hs_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hs_cases s0 with rfl | rfl | rfl <;>
    rcases hs_cases s1 with rfl | rfl | rfl <;>
    rcases hs_cases s2 with rfl | rfl | rfl <;>
    (try contradiction) <;>
    simp only [pairWeight_diag, pairWeight_symm y 1 0, pairWeight_symm y 2 0, pairWeight_symm y 2 1] <;>
    linarith only [hstar_le1, h01, h02, h12, hM1, hM2, hM3]

set_option maxHeartbeats 800000 in
/-- **Section 2 Pair-and-Triangle Criterion**: for `2 < u < 3` (i.e. `1 < q < 3/2`),
if a horizontal three-period stack satisfies `TriangleCriterion u (spectrum3 v b) ‖v₁‖`,
then the heights form two arithmetic progressions of step `2 / u = 1 / q` (`Twins (u/2)`). -/
theorem pair_and_triangle_twins {X : Config} {u : ℝ}
    (hu1 : 2 < u) (hu2 : u < 3)
    (ht : X.TranslationBounded) (hg : X.UnitGap)
    (D : Stack X u) (b : Frame) (hfix : ∀ i, D.b i = b)
    {v₁ : E4} (hv₁ : v₁ ∈ spectrum3 D.v b) (hv₁0 : v₁ ≠ 0)
    (hcrit : TriangleCriterion u (spectrum3 D.v b) ‖v₁‖) :
    Twins (u / 2) D.height := by
  have hu0 : 0 < u := by linarith only [hu1]
  have htb : LineTB D.height := D.bounded ht
  have hg0 : heightGap D.height (fun _ => 1) u 1 := D.unweighted hu0 ht hg
  -- Branch 1: pair criterion `u/2 - 1/2 < heightOfLen ‖v₁‖`.
  by_cases hpair : u / 2 - 1 / 2 < heightOfLen ‖v₁‖
  · have hh_pos : 0 < Real.sqrt (1 - ‖v₁‖ ^ 2) := by
      unfold heightOfLen at hpair; linarith
    have hnorm_lt : ‖v₁‖ < 1 := by
      have hsq : 0 < 1 - ‖v₁‖ ^ 2 := by
        by_contra hle; push Not at hle
        rw [Real.sqrt_eq_zero_of_nonpos hle] at hh_pos; linarith
      nlinarith [norm_nonneg v₁]
    have hh_le1 : Real.sqrt (1 - ‖v₁‖ ^ 2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖v₁‖]⟩
    have hw (j : D.I) : ‖D.mode v₁ j‖ = 1 := by
      rw [Stack.mode, hfix, modeAt, ite_eq_left hv₁, phase_norm]
    exact twin_heights hu1.le hh_le1 (by unfold heightOfLen at hpair; linarith)
      htb hw hg0 (D.weighted hu0 ht hg hv₁.1 hv₁0 hnorm_lt)
  -- Branch 2: triangle criterion with `heightOfLen ‖v₁‖ ≤ u/2 - 1/2`.
  have hpair_le : heightOfLen ‖v₁‖ ≤ u / 2 - 1 / 2 := not_lt.mp hpair
  rcases hcrit with hpair' | ⟨y₀, y₁, y₂, hy₀, hy₁, hy₂, hne01, hne02, hne12,
      hd01, hd02, hd12, hmin_ineq, hsum_ineq⟩
  · exact (hpair hpair').elim
  let q : ℝ := u / 2
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hq3 : q < 3 / 2 := by dsimp only [q]; linarith
  let h₁ : ℝ := heightOfLen ‖v₁‖
  let h01 : ℝ := heightOfLen ‖y₀ - y₁‖
  let h02 : ℝ := heightOfLen ‖y₀ - y₂‖
  let h12 : ℝ := heightOfLen ‖y₁ - y₂‖
  let hstar : ℝ := min h01 (min h02 h12)
  have hstar_le01 : hstar ≤ h01 := min_le_left _ _
  have hstar_le02 : hstar ≤ h02 := (min_le_right _ _).trans (min_le_left _ _)
  have hstar_le12 : hstar ≤ h12 := (min_le_right _ _).trans (min_le_right _ _)
  have h01_le1 : h01 ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖y₀ - y₁‖]⟩
  have hstar_le1 : hstar ≤ 1 := hstar_le01.trans h01_le1
  have hstar_gt_half : 1 / 2 < hstar := by
    change q < hstar + h₁ at hmin_ineq
    change h₁ ≤ q - 1 / 2 at hpair_le
    linarith
  have h01_pos : 0 < h01 := by linarith
  have h02_pos : 0 < h02 := by linarith
  have h12_pos : 0 < h12 := by linarith
  -- Set up the 3-label array `y3 = ![y₀, y₁, y₂]` and check its properties.
  let y3 : Fin 3 → E4 := ![y₀, y₁, y₂]
  have hy3_inj : Function.Injective y3 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [y3] at hij ⊢ <;> first | contradiction | exact (hne01 hij.symm).elim | exact (hne02 hij.symm).elim | exact (hne12 hij.symm).elim
  have hy3_mem : ∀ i : Fin 3, y3 i ∈ spectrum3 D.v b := by
    intro i; fin_cases i <;> assumption
  have hy3_dist : ∀ i j : Fin 3, ‖y3 i - y3 j‖ < 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [y3] <;>
      first | exact hd01 | exact hd02 | exact hd12 | (rw [norm_sub_rev]; assumption)
  have hpw01 : pairWeight y3 0 1 = h01 := rfl
  have hpw02 : pairWeight y3 0 2 = h02 := rfl
  have hpw12 : pairWeight y3 1 2 = h12 := rfl
  -- Choose uniform margin `δ > 0` for `W`, `V3`, and (if `q/2 < h₁`) `V2`.
  have hm1 : 0 < q / 3 - (q - 1) := by linarith
  have hm2 : 0 < hstar - 1 / 2 := by linarith
  have hm3 : 0 < (hstar + h₁) - q := by change q < hstar + h₁ at hmin_ineq; linarith
  have hm4 : 0 < (h01 + h02 + h12) - (2 * q - 1) := by
    have hsum' : 2 * q - 1 < h01 + h02 + h12 := by
      dsimp only [q, h01, h02, h12]; linarith
    linarith
  have hm5 : 0 < 2 - (2 * q - 1) := by linarith
  let δ0 : ℝ := min (min (1 / 10) (min ((q / 3 - (q - 1)) / 4) ((hstar - 1 / 2) / 4)))
    (min (((hstar + h₁) - q) / 6) (min (((h01 + h02 + h12) - (2 * q - 1)) / 6) ((2 - (2 * q - 1)) / 6)))
  have hδ0 : 0 < δ0 := by
    dsimp only [δ0]
    exact lt_min (lt_min (by norm_num) (lt_min (by linarith) (by linarith)))
      (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  let δ : ℝ := if h : q / 2 < h₁ then min δ0 ((h₁ - q / 2) / 4) else min δ0 ((hstar - q / 2) / 4)
  have hδ : 0 < δ := by
    by_cases h : q / 2 < h₁
    · simp only [δ, dif_pos h]; exact lt_min hδ0 (by linarith)
    · simp only [δ, dif_neg h]
      have hst_q : q / 2 < hstar := by change q < hstar + h₁ at hmin_ineq; linarith
      exact lt_min hδ0 (by linarith)
  have hδ_le0 : δ ≤ δ0 := by
    by_cases h : q / 2 < h₁ <;> simp [δ, h]
  have hδ_10 : δ ≤ 1 / 10 := hδ_le0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_q3 : δ ≤ (q / 3 - (q - 1)) / 4 :=
    hδ_le0.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_hs : δ ≤ (hstar - 1 / 2) / 4 :=
    hδ_le0.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ_min : δ ≤ ((hstar + h₁) - q) / 6 :=
    hδ_le0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_sum : δ ≤ ((h01 + h02 + h12) - (2 * q - 1)) / 6 :=
    hδ_le0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_two : δ ≤ (2 - (2 * q - 1)) / 6 :=
    hδ_le0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Build one common `W` and canonical product `f`.
  obtain ⟨W, hWa, hWc⟩ := window_exists (show 0 < 1 - δ by linarith) (show 1 - δ < 1 by linarith)
  obtain ⟨f, hf⟩ := entire_line W hWc htb hg0
  obtain ⟨hs, c_lead, g_lead, K_lead, hc_lead, hK_lead, he_lead, hgK_lead⟩ :=
    leading_exp (ρ := u) W htb hu0 hf
  obtain ⟨hf_up, hf_err⟩ := leading_growth (u := u) (f := f) (c := c_lead) (G := g_lead)
    (mul_pos (by positivity) W.pos) hK_lead he_lead hgK_lead
  have hf_strip := middle_bound hf.hol hf.mirror hs (mul_pos Real.pi_pos hu0) hf_up
  have hf_up' : UpBound (2 * Real.pi * q) f := by
    convert hf_up using 1; dsimp only [q]; ring
  have hf_low : UpBound (2 * Real.pi * q) (LowerMirror f) := by
    have hlm : LowerMirror f = f := funext hf.mirror
    rwa [hlm]
  -- Build symmetric `V3` for the 3-label triangle `y3`.
  have hV3_ex (i j : Fin 3) : ∃ Wv : Window, pairWeight y3 i j - δ < Wv.a ∧ Wv.c < pairWeight y3 i j := by
    have hpw_pos : δ < pairWeight y3 i j := by
      fin_cases i <;> fin_cases j
      · rw [pairWeight_diag]; linarith
      · change δ < h01; linarith
      · change δ < h02; linarith
      · rw [pairWeight_symm]; change δ < h01; linarith
      · rw [pairWeight_diag]; linarith
      · change δ < h12; linarith
      · rw [pairWeight_symm]; change δ < h02; linarith
      · rw [pairWeight_symm]; change δ < h12; linarith
      · rw [pairWeight_diag]; linarith
    exact window_exists (sub_pos.mpr hpw_pos) (by linarith)
  choose V3₀ hV3₀a hV3₀c using hV3_ex
  let V3 (i j : Fin 3) : Window := if i < j then V3₀ i j else if j < i then V3₀ j i else W
  have hV3sym (i j : Fin 3) : V3 i j = V3 j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot : ¬ j < i := not_lt.mpr hij.le; simp [V3, hij, hnot]
    · simp [V3]
    · have hnot : ¬ i < j := not_lt.mpr hji.le; simp [V3, hji, hnot]
  have hV3c (i j : Fin 3) (hij : i ≠ j) : (V3 i j).c < pairWeight y3 i j := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [V3, ite_eq_left hlt]; exact hV3₀c i j
    · have hnot : ¬ i < j := not_lt.mpr hgt.le
      simp only [V3, ite_eq_right hnot, ite_eq_left hgt]
      rw [pairWeight_symm y3 i j]; exact hV3₀c j i
  let a3 : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then W.a else (V3 i j).a
  have ha3_ge (i j : Fin 3) : pairWeight y3 i j - δ ≤ a3 i j := by
    by_cases hij : i = j
    · subst hij; simp only [a3, ite_true, pairWeight_diag]; linarith
    · simp only [a3, ite_eq_right hij]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp only [V3, ite_eq_left hlt]; exact (hV3₀a i j).le
      · have hnot : ¬ i < j := not_lt.mpr hgt.le
        simp only [V3, ite_eq_right hnot, ite_eq_left hgt]
        rw [pairWeight_symm y3 i j]; exact (hV3₀a j i).le
  let w3 (B : Finset (Fin 3)) : ℝ := windowPermSum a3 (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)
  have hw3_card3 (B : Finset (Fin 3)) (hB : B.card = 3) : 2 * q - 1 + 3 * δ ≤ w3 B := by
    have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hB)
    subst hBuniv
    have h1 : permWeight y3 Finset.univ - (3 : ℝ) * δ ≤ w3 Finset.univ := by
      simpa [w3] using windowPermSum_ge_permWeight_sub hδ.le ha3_ge (Finset.univ : Finset (Fin 3))
    have h2 : 2 * q - 1 + 6 * δ ≤ permWeight y3 Finset.univ :=
      permWeight_tri_3 hstar_le1 (by rw [hpw01]; exact hstar_le01)
        (by rw [hpw02]; exact hstar_le02) (by rw [hpw12]; exact hstar_le12)
        (by linarith) (by linarith) (by rw [hpw01, hpw02, hpw12]; linarith)
    linarith
  have hw3_card2 (B : Finset (Fin 3)) (hB : B.card = 2) : 2 * hstar - 2 * δ ≤ w3 B := by
    have h1 : permWeight y3 B - (B.card : ℝ) * δ ≤ w3 B :=
      windowPermSum_ge_permWeight_sub hδ.le ha3_ge B
    have h2 : 2 * hstar ≤ permWeight y3 B :=
      permWeight_tri_2 hstar_le1 (by rw [hpw01]; exact hstar_le01)
        (by rw [hpw02]; exact hstar_le02) (by rw [hpw12]; exact hstar_le12) B hB
    have hB_r : (B.card : ℝ) = 2 := by exact_mod_cast hB
    rw [hB_r] at h1; linarith
  -- Helper: `n = 1` interpolation on `![0]` handles `q - W.a < |s| ≤ q`.
  let y1 : Fin 1 → E4 := ![0]
  have hy1_inj : Function.Injective y1 := fun i j _ => Subsingleton.elim i j
  have hy1_mem : ∀ i : Fin 1, y1 i ∈ spectrum3 D.v b := fun i => by
    fin_cases i; exact ⟨by simp [y1], fun _ => ⟨0, by simp [y1]⟩⟩
  have hy1_dist : ∀ i j : Fin 1, ‖y1 i - y1 j‖ < 1 := fun i j => by
    fin_cases i; fin_cases j; simp [y1]
  have h1_w (B : Finset (Fin 1)) (hB : 0 < B.card) :
      windowPermSum (fun i j : Fin 1 => if i = j then W.a else W.a)
        (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) = W.a := by
    have hcard1 : B.card = 1 := by
      have hle : B.card ≤ 1 := by simpa only [Fintype.card_fin] using B.card_le_univ
      omega
    have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hcard1)
    subst hBuniv
    unfold windowPermSum
    have hc1 : (Finset.univ : Finset (Fin (Finset.univ : Finset (Fin 1)).card)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
    have hsum1 (σ : Equiv.Perm (Fin (Finset.univ : Finset (Fin 1)).card)) :
        (∑ i : Fin (Finset.univ : Finset (Fin 1)).card,
          (if (Finset.univ : Finset (Fin 1)).orderEmbOfFin rfl i =
              (Finset.univ : Finset (Fin 1)).orderEmbOfFin rfl (σ i) then W.a else W.a)) = W.a := by
      simp only [ite_self, Finset.sum_const, hc1, one_nsmul]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun σ _ => (hsum1 σ).ge)
    exact (Finset.inf'_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin _)))).trans_eq (hsum1 1)
  -- Verify `finite_spectrum_exponentials` on `S = {-q, 0, q}`.
  let S : Finset ℝ := {-q, 0, q}
  have hloc_S (s : ℝ) :
      (s ∉ S → ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) → ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0) ∧
      (s ∈ S → ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
        ∫ x : ℝ, (deriv f (x : ℂ) - 2 * Real.pi * Complex.I * (s : ℂ) * f (x : ℂ)) * (𝓕 φ) x = 0) := by
    -- Helper: if `f` vanishes locally around `s`, both branches hold.
    have hfrom_van : (∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) → ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0) →
        (s ∉ S → ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) → ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0) ∧
        (s ∈ S → ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
          ∫ x : ℝ, (deriv f (x : ℂ) - 2 * Real.pi * Complex.I * (s : ℂ) * f (x : ℂ)) * (𝓕 φ) x = 0) := by
      rintro ⟨ε, hε, hv⟩
      exact ⟨fun _ => ⟨ε, hε, hv⟩, fun _ => ⟨ε, hε, local_vanish_to_deriv_annihilate hf.hol hf_strip hv⟩⟩
    -- Case 1: `s < -q`.
    by_cases hlt_negq : s < -q
    · refine hfrom_van ⟨(-q - s) / 2, by linarith, fun φ hc hsupp => ?_⟩
      obtain ⟨M, _, hM⟩ := hf_strip
      refine entire_fourier_vanish_left hf.hol ⟨M, fun z hz => hM z (by linarith)⟩ hf_up' φ hc
        (hsupp.trans fun t ht => ?_)
      change t < -q; linarith [ht.2]
    push Not at hlt_negq
    -- Case 2: `q < s`.
    by_cases hgt_q : q < s
    · refine hfrom_van ⟨(s - q) / 2, by linarith, fun φ hc hsupp => ?_⟩
      obtain ⟨M, _, hM⟩ := hf_strip
      refine entire_fourier_vanish_right hf.hol ⟨M, fun z hz => hM z (by linarith)⟩ hf_low φ hc
        (hsupp.trans fun t ht => ?_)
      change q < t; linarith [ht.1]
    push Not at hgt_q
    -- Case 3: `s = -q` (use `n = 1`, `a = 0`, `b_deg = 1`).
    by_cases hs_negq : s = -q
    · subst hs_negq
      have hmem : -q ∈ S := by simp [S]
      refine ⟨fun hnot => (hnot hmem).elim, fun _ => ?_⟩
      obtain ⟨ε, hε, hi⟩ := local_det_interp hu1 ht hg hfix one_pos y1 hy1_inj hy1_mem hy1_dist
        W (fun _ _ => W) hWc (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ _ => rfl)
        hf hf_strip hf_up (-q) (a := 0) (b_deg := 1) (by omega)
        (fun B hB => by rw [h1_w B hB]; dsimp only [q]; linarith only [W.pos])
        (fun B hB => by
          have hle : B.card ≤ 1 := by simpa only [Fintype.card_fin] using B.card_le_univ
          omega)
      refine ⟨ε, hε, fun φ hc hs => ?_⟩
      have hval : -(u / 2) + u * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = -q := by dsimp only [q]; ring
      simpa only [hval] using (hi φ hc hs).2
    -- Case 4: `s = q` (use `n = 1`, `a = 1`, `b_deg = 0`).
    by_cases hs_q : s = q
    · subst hs_q
      have hmem : q ∈ S := by simp [S]
      refine ⟨fun hnot => (hnot hmem).elim, fun _ => ?_⟩
      obtain ⟨ε, hε, hi⟩ := local_det_interp hu1 ht hg hfix one_pos y1 hy1_inj hy1_mem hy1_dist
        W (fun _ _ => W) hWc (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ _ => rfl)
        hf hf_strip hf_up q (a := 1) (b_deg := 0) (by omega)
        (fun B hB => by
          have hle : B.card ≤ 1 := by simpa only [Fintype.card_fin] using B.card_le_univ
          omega)
        (fun B hB => by rw [h1_w B hB]; dsimp only [q]; linarith only [W.pos])
      refine ⟨ε, hε, fun φ hc hs => ?_⟩
      have hval : -(u / 2) + u * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = q := by dsimp only [q]; ring
      simpa only [hval] using (hi φ hc hs).2
    -- Case 5: `q - W.a < s < q` (`n = 1`, `a = 1, b_deg = 0`, `s ≠ q`).
    by_cases hs_hi : q - W.a < s
    · obtain ⟨ε, hε, hi⟩ := local_det_interp hu1 ht hg hfix one_pos y1 hy1_inj hy1_mem hy1_dist
        W (fun _ _ => W) hWc (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ _ => rfl)
        hf hf_strip hf_up s (a := 1) (b_deg := 0) (by omega)
        (fun B hB => by
          have hle : B.card ≤ 1 := by simpa only [Fintype.card_fin] using B.card_le_univ
          omega)
        (fun B hB => by rw [h1_w B hB]; change q - W.a < s; linarith only [hs_hi])
      have hval : -(u / 2) + u * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = q := by dsimp only [q]; ring
      refine hfrom_van (local_deriv_annihilate_to_vanish hf.hol hf_strip hε hs_q
        (fun φ hc hs => by simpa only [hval] using (hi φ hc hs).2))
    push Not at hs_hi
    -- Case 6: `-q < s < W.a - q` (`n = 1`, `a = 0, b_deg = 1`, `s ≠ -q`).
    by_cases hs_lo : s < W.a - q
    · obtain ⟨ε, hε, hi⟩ := local_det_interp hu1 ht hg hfix one_pos y1 hy1_inj hy1_mem hy1_dist
        W (fun _ _ => W) hWc (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ _ => rfl)
        hf hf_strip hf_up s (a := 0) (b_deg := 1) (by omega)
        (fun B hB => by rw [h1_w B hB]; change s < W.a - q; linarith only [hs_lo])
        (fun B hB => by
          have hle : B.card ≤ 1 := by simpa only [Fintype.card_fin] using B.card_le_univ
          omega)
      have hval : -(u / 2) + u * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = -q := by dsimp only [q]; ring
      refine hfrom_van (local_deriv_annihilate_to_vanish hf.hol hf_strip hε hs_negq
        (fun φ hc hs => by simpa only [hval] using (hi φ hc hs).2))
    push Not at hs_lo
    -- Now `|s| ≤ q - W.a < q - 1 + δ < q / 3`.
    have habs_s : |s| ≤ q - W.a := abs_le.mpr ⟨by linarith only [hs_lo], hs_hi⟩
    have habs_q3 : |s| < q / 3 := by linarith only [habs_s, hWa, hδ_q3, hδ]
    -- Helper: triangle `n = 3` works whenever `q - |s| < 2 * hstar - 2 * δ`.
    have htri_ok (hgap_tri : q - |s| < 2 * hstar - 2 * δ) :
        ∃ ε > 0, ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo (s - ε) (s + ε) →
          ∫ x : ℝ, f (x : ℂ) * (𝓕 φ) x = 0 := by
      have hcard3_bound : q + |s| < 2 * q - 1 + 3 * δ := by linarith only [habs_s, hWa, hδ]
      by_cases hs_le0 : s ≤ 0
      · have habs_eq : |s| = -s := abs_of_nonpos hs_le0
        obtain ⟨ε, hε, hi⟩ := local_det_interp hu1 ht hg hfix (by norm_num : 0 < 3) y3 hy3_inj
          hy3_mem hy3_dist W V3 hWc hV3c hV3sym hf hf_strip hf_up s (a := 1) (b_deg := 2) (by omega)
          (fun B hB => by
            have hle3 : B.card ≤ 3 := by simpa only [Fintype.card_fin] using B.card_le_univ
            have h23 : B.card = 2 ∨ B.card = 3 := by omega
            rcases h23 with h2 | h3
            · have hw := hw3_card2 B h2; change s < w3 B - q; linarith only [hw, hgap_tri, habs_eq]
            · have hw := hw3_card3 B h3; change s < w3 B - q; linarith only [hw, hcard3_bound, habs_eq, hs_le0])
          (fun B hB => by
            have hle3 : B.card ≤ 3 := by simpa only [Fintype.card_fin] using B.card_le_univ
            have h3 : B.card = 3 := by omega
            have hw := hw3_card3 B h3; change q - w3 B < s; linarith only [hw, hcard3_bound, habs_eq])
        have hne_sa : s ≠ -(q / 3) := by linarith only [(abs_lt.mp habs_q3).1]
        have hval : -(u / 2) + u * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = -(q / 3) := by dsimp only [q]; ring
        exact local_deriv_annihilate_to_vanish hf.hol hf_strip hε hne_sa
          (fun φ hc hs => by simpa only [hval] using (hi φ hc hs).2)
      · push Not at hs_le0
        have habs_eq : |s| = s := abs_of_pos hs_le0
        obtain ⟨ε, hε, hi⟩ := local_det_interp hu1 ht hg hfix (by norm_num : 0 < 3) y3 hy3_inj
          hy3_mem hy3_dist W V3 hWc hV3c hV3sym hf hf_strip hf_up s (a := 2) (b_deg := 1) (by omega)
          (fun B hB => by
            have hle3 : B.card ≤ 3 := by simpa only [Fintype.card_fin] using B.card_le_univ
            have h3 : B.card = 3 := by omega
            have hw := hw3_card3 B h3; change s < w3 B - q; linarith only [hw, hcard3_bound, habs_eq])
          (fun B hB => by
            have hle3 : B.card ≤ 3 := by simpa only [Fintype.card_fin] using B.card_le_univ
            have h23 : B.card = 2 ∨ B.card = 3 := by omega
            rcases h23 with h2 | h3
            · have hw := hw3_card2 B h2; change q - w3 B < s; linarith only [hw, hgap_tri, habs_eq]
            · have hw := hw3_card3 B h3; change q - w3 B < s; linarith only [hw, hcard3_bound, habs_eq, hs_le0])
        have hne_sa : s ≠ q / 3 := by linarith only [(abs_lt.mp habs_q3).2]
        have hval : -(u / 2) + u * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = q / 3 := by dsimp only [q]; ring
        exact local_deriv_annihilate_to_vanish hf.hol hf_strip hε hne_sa
          (fun φ hc hs => by simpa only [hval] using (hi φ hc hs).2)
    -- Split on whether `q / 2 < h₁`.
    by_cases hh1_big : q / 2 < h₁
    · have hδ_h1 : δ ≤ (h₁ - q / 2) / 4 := by simp [δ, hh1_big]
      by_cases hs_mid : 2 * (h₁ - δ) - q ≤ |s|
      · exact hfrom_van (htri_ok (by linarith only [hs_mid, hδ_min, hδ]))
      · push Not at hs_mid
        -- Region II: `|s| < 2 * (h₁ - δ) - q`, use `n = 2` on `y2 = ![0, v₁]`.
        have hh1_pos : 0 < h₁ := by linarith only [hh1_big, hq1]
        have hv1_lt1 : ‖v₁‖ < 1 := by
          have hsq : 0 < 1 - ‖v₁‖ ^ 2 := by
            by_contra hle; push Not at hle
            have : h₁ = 0 := Real.sqrt_eq_zero_of_nonpos hle
            linarith only [this, hh1_pos]
          nlinarith only [hsq, norm_nonneg v₁]
        have hh1_le1 : h₁ ≤ 1 :=
          Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith only [sq_nonneg ‖v₁‖]⟩
        obtain ⟨V₁, hV₁a, hV₁c⟩ := window_exists (show 0 < h₁ - δ by linarith only [hh1_big, hq1, hδ_h1])
          (show h₁ - δ < h₁ by linarith only [hδ])
        let y2 : Fin 2 → E4 := ![0, v₁]
        have hy2_inj : Function.Injective y2 := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [y2] at hij ⊢
          · exact (hv₁0 hij.symm).elim
          · exact (hv₁0 hij).elim
        have hy2_mem : ∀ i : Fin 2, y2 i ∈ spectrum3 D.v b := by
          intro i; fin_cases i
          · exact ⟨by simp [y2], fun _ => ⟨0, by simp [y2]⟩⟩
          · exact hv₁
        have hy2_dist : ∀ i j : Fin 2, ‖y2 i - y2 j‖ < 1 := by
          intro i j; fin_cases i <;> fin_cases j <;> simp [y2, hv1_lt1]
        let V2 (i j : Fin 2) : Window := if i = j then W else V₁
        have hV2sym (i j : Fin 2) : V2 i j = V2 j i := by
          by_cases h : i = j <;> simp [V2, h, eq_comm]
        have hV2c (i j : Fin 2) (hij : i ≠ j) : (V2 i j).c < pairWeight y2 i j := by
          simp only [V2, ite_eq_right hij]
          have hpw : pairWeight y2 i j = h₁ := by
            fin_cases i <;> fin_cases j <;> (try contradiction) <;> simp [pairWeight, y2, h₁, heightOfLen]
          rw [hpw]; exact hV₁c
        have hw2_ge (B : Finset (Fin 2)) (hB : 1 < B.card) :
            2 * (h₁ - δ) < windowPermSum (fun i j => if i = j then W.a else (V2 i j).a)
              (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl) := by
          have hcard2' : B.card = 2 := by
            have hle : B.card ≤ 2 := by simpa only [Fintype.card_fin] using B.card_le_univ
            omega
          have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hcard2')
          subst hBuniv
          unfold windowPermSum
          refine (Finset.lt_inf'_iff _).mpr fun σ _ => ?_
          have hterm (k : Fin (Finset.univ : Finset (Fin 2)).card) :
              h₁ - δ < (if (Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl k =
                  (Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl (σ k) then W.a else
                (V2 ((Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl k)
                  ((Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl (σ k))).a) := by
            by_cases h : (Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl k =
                (Finset.univ : Finset (Fin 2)).orderEmbOfFin rfl (σ k)
            · simp only [ite_eq_left h]; linarith only [hWa, hh1_le1]
            · simp only [ite_eq_right h, V2]; exact hV₁a
          have hc2 : (Finset.univ : Finset (Fin (Finset.univ : Finset (Fin 2)).card)).card = 2 := by
            rw [Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
          calc 2 * (h₁ - δ) = ∑ _ : Fin (Finset.univ : Finset (Fin 2)).card, (h₁ - δ) := by
                rw [Finset.sum_const, hc2, nsmul_eq_mul]; norm_num
            _ < ∑ k : Fin (Finset.univ : Finset (Fin 2)).card, _ :=
                Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by simp⟩⟩)
                  (fun k _ => hterm k)
        obtain ⟨ε, hε, hi⟩ := local_det_interp hu1 ht hg hfix (by norm_num : 0 < 2) y2 hy2_inj
          hy2_mem hy2_dist W V2 hWc hV2c hV2sym hf hf_strip hf_up s (a := 1) (b_deg := 1) (by omega)
          (fun B hB => by
            have hw := hw2_ge B hB
            have hab := (abs_lt.mp hs_mid).2
            change s < _ - q; linarith only [hw, hab])
          (fun B hB => by
            have hw := hw2_ge B hB
            have hab := (abs_lt.mp hs_mid).1
            change q - _ < s; linarith only [hw, hab])
        have hval : -(u / 2) + u * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 0 := by ring
        by_cases hs0 : s = 0
        · subst hs0
          have hmem : (0 : ℝ) ∈ S := by simp [S]
          refine ⟨fun hnot => (hnot hmem).elim, fun _ => ⟨ε, hε, fun φ hc hs => ?_⟩⟩
          simpa only [hval] using (hi φ hc hs).2
        · refine hfrom_van (local_deriv_annihilate_to_vanish hf.hol hf_strip hε hs0
            (fun φ hc hs => by simpa only [hval] using (hi φ hc hs).2))
    · -- `h₁ ≤ q / 2`: `hstar > q / 2`, so `n = 3` covers all `|s| ≤ q - W.a`.
      have hδ_st : δ ≤ (hstar - q / 2) / 4 := by simp [δ, hh1_big]
      have hst_q : q / 2 < hstar := by change q < hstar + h₁ at hmin_ineq; linarith only [hmin_ineq, hh1_big]
      exact hfrom_van (htri_ok (by linarith only [hst_q, hδ_st, hδ, abs_nonneg s]))
  -- Extract the 3-term exponential sum `f z = c * exp (-spin u * z) + conj c * exp (spin u * z) + C`.
  obtain ⟨cS, hcS⟩ := finite_spectrum_exponentials hf.hol hf_strip hf_up' hf_low
    (fun s hs => (hloc_S s).1 hs) (fun s hs => (hloc_S s).2 hs)
  let c : Fin 3 → ℂ := ![
    cS ⟨-q, by simp [S]⟩,
    cS ⟨0, by simp [S]⟩,
    cS ⟨q, by simp [S]⟩]
  let fPt3 : Fin 3 → ℝ := ![-q, 0, q]
  have hfPt3_mem (j : Fin 3) : fPt3 j ∈ S := by
    fin_cases j <;> simp [fPt3, S]
  have hfPt3_inj : Function.Injective fPt3 := by
    intro i j hij
    have hq0 : q ≠ 0 := by linarith
    fin_cases i <;> fin_cases j <;> simp [fPt3] at hij ⊢ <;> linarith
  have hfeq (z : ℂ) : f z = ∑ j : Fin 3,
      c j * Complex.exp (2 * Real.pi * Complex.I * (-(u / 2) + u * (j.1 : ℝ) / (2 : ℝ)) * z) := by
    rw [hcS z]
    symm
    refine Finset.sum_bij (fun j _ => ⟨fPt3 j, hfPt3_mem j⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => hfPt3_inj (congrArg Subtype.val h))
      (fun s _ => by
        have hmem := s.2
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact ⟨0, Finset.mem_univ _, Subtype.ext (by simp [fPt3, h])⟩
        · exact ⟨1, Finset.mem_univ _, Subtype.ext (by simp [fPt3, h])⟩
        · exact ⟨2, Finset.mem_univ _, Subtype.ext (by simp [fPt3, h])⟩)
      (fun j _ => by
        fin_cases j <;> dsimp only [c, fPt3, q] <;> congr 2 <;> push_cast <;> ring)
  obtain ⟨hc0_eq, hc2_eq⟩ := exp_poly_leading_coeffs (n := 2) hu0 (mul_pos (by positivity) W.pos)
    (by norm_num) hf.mirror hf_err c (by simpa using hfeq)
  have hc_ne : c 0 ≠ 0 := hc0_eq.symm ▸ hc_lead
  have he (z : ℂ) : f z = c 0 * Complex.exp (-spin u * z) +
      conj (c 0) * Complex.exp (spin u * z) + c 1 := by
    rw [hfeq z, Fin.sum_univ_three]
    have hc2 : c 2 = conj (c 0) := by
      have : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      rw [← this, hc2_eq, hc0_eq]
    rw [hc2]
    have he0 : 2 * (Real.pi : ℂ) * Complex.I * (-((u : ℂ) / 2) + (u : ℂ) * 0 / 2) * z =
        -spin u * z := by unfold spin; ring
    have he1 : 2 * (Real.pi : ℂ) * Complex.I * (-((u : ℂ) / 2) + (u : ℂ) * 1 / 2) * z =
        0 := by ring
    have he2 : 2 * (Real.pi : ℂ) * Complex.I * (-((u : ℂ) / 2) + (u : ℂ) * 2 / 2) * z =
        spin u * z := by unfold spin; ring
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    push_cast
    rw [he0, he1, he2, Complex.exp_zero, mul_one]
    ring
  -- Deduce `Twins (u / 2) D.height` exactly as in `FourierGaps.Line.twin_heights`.
  have hi : Nonempty D.I := by
    by_contra! h
    obtain ⟨φ, hφ, hsub, h0, _⟩ := W.test 0
    have hz := (hg0 φ hφ (hsub.trans (Set.Icc_subset_Ioo (neg_lt_neg hWc) hWc))).tsum_eq
    rw [h0, mul_one, tsum_empty] at hz
    exact (Complex.ofReal_ne_zero.mpr hu0.ne') hz.symm
  obtain ⟨i⟩ := hi
  have hz (x : ℝ) : f x = 0 ↔ ∃ j, x = D.height j := by
    rw [hf.zeros]
    simp only [Complex.ofReal_inj]
  obtain ⟨τ, hτ, hτ', hm, hd⟩ := twin_roots hu0 hc_ne he ((hz (D.height i)).mpr ⟨i, rfl⟩)
  refine twin_index (half_pos hu0) hτ hτ' (fun x => (hz x).symm.trans (hm x)) ?_
  intro x hx
  obtain ⟨S', hS'⟩ := fiber_exists htb x
  have he' := (hz x).mpr hx
  obtain ⟨h1, h2⟩ := hf.count (u := u) W htb he' hS'
  refine ⟨S', hS', ?_⟩
  split
  · rename_i hzero
    have hder := (hd x he').mpr hzero
    exact h2 hder (waves_simple_or_double hu0 hc_ne he _ hder)
  · rename_i hn
    exact h1 (mt (hd x he').mp hn)

end HeightTransforms.Section2
