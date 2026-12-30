-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.KernelConvergence
public import FourierGaps.KernelRadial
public import FourierGaps.UniformDecay

/-!
# The limiting interaction and its complex displacement bound
Version 1.00. Identify the real limit, control scalar derivatives on
positive half-lines and pass to complex vectors in both estimates.
-/

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology Classical

section SchwartzConvergence

/-- Continuity of inverse Fourier transformation on Schwartz space. -/
theorem tendsto_fStarSchwartz :
    Tendsto (fun T : ℝ =>
      fStarSchwartz (max T 1) (zero_lt_one.trans_le (le_max_right T 1)))
      atTop (𝓝 (𝓕⁻ limitingProfile)) := by
  have hc : Continuous (𝓕⁻ : 𝓢(E4, ℂ) → 𝓢(E4, ℂ)) :=
    FourierTransform.continuous_fourierInv
  exact (hc.tendsto limitingProfile).comp profile_convergence

/-- The same limit along any family of positive parameters tending to infinity. -/
theorem kernel_convergence_of_tendsto
    {ι : Type*} {l : Filter ι} (T : ι → ℝ)
    (hT : ∀ i : ι, 0 < T i) (hlim : Tendsto T l atTop) :
    Tendsto (fun i : ι => fStarSchwartzReal (T i) (hT i))
      l (𝓝 limitingKernel) := by
  refine (kernel_convergence.comp hlim).congr' ?_
  filter_upwards [hlim.eventually (eventually_ge_atTop (1 : ℝ))] with i hi
  change fStarSchwartzReal (max (T i) 1)
    (zero_lt_one.trans_le (le_max_right (T i) 1)) =
      fStarSchwartzReal (T i) (hT i)
  ext x
  simp only [fStarSchwartzReal_apply, max_eq_left hi]

private theorem kernel_eval_tendsto
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : ℝ → 𝓢(E4, V)} {f : 𝓢(E4, V)}
    (hf : Tendsto F atTop (𝓝 f)) (x : E4) :
    Tendsto (fun T : ℝ => F T x) atTop (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h := ((schwartz_withSeminorms ℝ E4 V).tendsto_nhds F f).mp hf
    (0, 0) ε hε
  filter_upwards [h] with T hT
  rw [dist_eq_norm]
  exact (SchwartzMap.norm_le_seminorm ℝ (F T - f) x).trans_lt hT

theorem tendsto_fStar (x : E4) :
    Tendsto (fun T : ℝ => fStar T x) atTop (𝓝 (limitingKernel x)) := by
  refine (kernel_eval_tendsto kernel_convergence x).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  simp only [fStarSchwartzReal_apply, max_eq_left hT]

/-- The inverse transform of the limiting profile is real-valued. -/
theorem fourierInv_limitingProfile_apply (x : E4) :
    (𝓕⁻ limitingProfile) x = (limitingKernel x : ℂ) := by
  have hC := kernel_eval_tendsto tendsto_fStarSchwartz x
  have hR := (Complex.continuous_ofReal.tendsto (limitingKernel x)).comp
    (kernel_eval_tendsto kernel_convergence x)
  refine tendsto_nhds_unique_of_eventuallyEq hC hR ?_
  refine Eventually.of_forall fun T => ?_
  simp only [Function.comp_apply, fStarSchwartz_apply, fStarSchwartzReal_apply]

/-- Fourier inversion identifies the transform of the limiting real kernel. -/
theorem fourier_limitingKernel :
    𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM limitingKernel) =
      limitingProfile := by
  have he : SchwartzMap.postcompCLM Complex.ofRealCLM limitingKernel =
      𝓕⁻ limitingProfile := by
    refine DFunLike.ext _ _ fun x => ?_
    exact (fourierInv_limitingProfile_apply x).symm
  rw [he, FourierTransform.fourier_fourierInv_eq]

theorem limitingKernel_radial (x y : E4) (h : ‖x‖ = ‖y‖) :
    limitingKernel x = limitingKernel y := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_fStar x) (tendsto_fStar y) ?_
  exact Eventually.of_forall fun T => fStar_radial T x y h

theorem limitingKernel_even (x : E4) :
    limitingKernel (-x) = limitingKernel x :=
  limitingKernel_radial (-x) x (norm_neg x)

/-- Every fixed iterated directional derivative has the expected limit. -/
theorem limitingKernel_iteratedFDeriv (n : ℕ) (x : E4) (m : Fin n → E4) :
    Tendsto (fun T : ℝ => iteratedFDeriv ℝ n (fStar T) x m)
      atTop (𝓝 (iteratedFDeriv ℝ n limitingKernel x m)) :=
  tendsto_fStar_iteratedFDeriv limitingKernel kernel_convergence n x m

end SchwartzConvergence

section ScalarProfile

private theorem kernel_fStar_smooth {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ (⊤ : ℕ∞) (fStar T) := by
  have he : (fStarSchwartzReal T hT : E4 → ℝ) = fStar T :=
    funext (fStarSchwartzReal_apply T hT)
  rw [← he]
  exact (fStarSchwartzReal T hT).smooth'

/-- The scalar profile is smooth to every order at positive squared lengths. -/
theorem signedProfile_contDiffAt {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    ContDiffAt ℝ (⊤ : ℕ∞) (signedProfile T) s := by
  let e : E4 := EuclideanSpace.single (0 : Fin 4) 1
  have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt s :=
    Real.contDiffAt_sqrt hs.ne'
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt t • e) s :=
    hsqrt.fun_smul (contDiffAt_const (c := e))
  change ContDiffAt ℝ (⊤ : ℕ∞)
    (fStar T ∘ (fun t : ℝ => Real.sqrt t • e)) s
  exact ContDiffAt.comp s (kernel_fStar_smooth hT).contDiffAt hr

private theorem kernel_sqrt_derivative (n : ℕ) :
    ∃ c : ℝ, ∀ s : ℝ, 0 < s →
      iteratedDeriv n Real.sqrt s = c * s ^ ((1 / 2 : ℝ) - (n : ℝ)) := by
  induction n with
  | zero =>
    refine ⟨1, fun s _ => ?_⟩
    simp [Real.sqrt_eq_rpow]
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    let p : ℝ := 1 / 2 - (n : ℝ)
    refine ⟨c * p, fun s hs => ?_⟩
    have he : iteratedDeriv n Real.sqrt =ᶠ[𝓝 s]
        (fun t : ℝ => c * t ^ p) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact hc t ht
    have hp : (1 / 2 : ℝ) - ((n + 1 : ℕ) : ℝ) = p - 1 := by
      dsimp [p]
      push_cast
      ring
    rw [iteratedDeriv_succ, he.deriv_eq,
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hs.ne')).const_mul c).deriv,
      hp, mul_assoc]

private theorem kernel_sqrt_ray_bound
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (e : E4) (he : ‖e‖ = 1) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℝ, δ ≤ s →
      ∀ i : ℕ, 1 ≤ i → i ≤ n →
        ‖iteratedFDeriv ℝ i (fun t : ℝ => Real.sqrt t • e) s‖ ≤ D ^ i := by
  choose c hc using kernel_sqrt_derivative
  let b : ℕ → ℝ :=
    fun i => |c i| * δ ^ ((1 / 2 : ℝ) - (i : ℝ))
  have hb (i : ℕ) : 0 ≤ b i :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hδ.le _)
  let D : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), b i
  have hD : 1 ≤ D :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hb i)
  refine ⟨D, hD, fun s hδs i hi hin => ?_⟩
  have hs : 0 < s := hδ.trans_le hδs
  have hsm : ContDiffAt ℝ i Real.sqrt s := Real.contDiffAt_sqrt hs.ne'
  have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hp : (1 / 2 : ℝ) - (i : ℝ) ≤ 0 := by linarith only [hi']
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_smul_const hsm e, norm_smul, he, mul_one,
    Real.norm_eq_abs, hc i s hs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hs.le _)]
  calc
    |c i| * s ^ ((1 / 2 : ℝ) - (i : ℝ)) ≤ b i :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hδ hδs hp) (abs_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (n + 1), b j :=
      Finset.single_le_sum (fun j _ => hb j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
    _ ≤ D := le_add_of_nonneg_left zero_le_one
    _ ≤ D ^ i := le_self_pow₀ hD (by omega)

set_option maxHeartbeats 600000 in
/-- Uniform rapid decay of every scalar-profile derivative on every
positive half-line bounded away from zero. -/
theorem signedProfile_rapid_decay (δ : ℝ) (hδ : 0 < δ) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ s ≥ δ,
      |iteratedDeriv n (signedProfile T) s| * (1 + s) ^ k ≤ C := by
  let e : E4 := EuclideanSpace.single (0 : Fin 4) 1
  let r : ℝ → E4 := fun s => Real.sqrt s • e
  have he : ‖e‖ = 1 :=
    (EuclideanSpace.orthonormal_single
      (𝕜 := ℝ) (ι := Fin 4)).norm_eq_one 0
  obtain ⟨D, hD, hrbound⟩ := kernel_sqrt_ray_bound δ hδ n e he
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨C, hC, hbound⟩ := uniform_derivatives (2 * k) n
  refine ⟨(n.factorial : ℝ) * C * D ^ n, by positivity, ?_⟩
  intro T hT s hδs
  have hs : 0 < s := hδ.trans_le hδs
  have hmem : s ∈ Set.Ioi (0 : ℝ) := hs
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have htpos : 0 < t := ht
    have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt t :=
      Real.contDiffAt_sqrt htpos.ne'
    have hrt : ContDiffAt ℝ (⊤ : ℕ∞) r t :=
      hsqrt.fun_smul (contDiffAt_const (c := e))
    exact hrt.contDiffWithinAt
  have hrs : ‖r s‖ ^ 2 = s := by
    dsimp [r]
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg s),
      Real.sq_sqrt hs.le]
  have hw : (1 + s) ^ k ≤ (1 + ‖r s‖) ^ (2 * k) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [hrs, norm_nonneg (r s)]
  have hd : decayWeight (r s) ≤ 1 := by
    unfold decayWeight
    exact inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fStar T) Set.univ (r s)‖ ≤
        C / (1 + s) ^ k := by
    rw [iteratedFDerivWithin_univ, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans ?_
    have hv := hbound T hT (r s) (r s)
      (by linarith only [norm_nonneg (r s)]) i hi
    exact hv.trans (mul_le_of_le_one_right hC.le hd)
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i r (Set.Ioi (0 : ℝ)) s‖ ≤ D ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hmem]
    exact hrbound s hδs i hi hin
  have hcomp := norm_iteratedFDerivWithin_comp_le
    (n := n) (t := Set.univ)
    (kernel_fStar_smooth (T0_pos.trans_le hT)).contDiffOn hr
    (mod_cast le_top) uniqueDiffOn_univ isOpen_Ioi.uniqueDiffOn
    (fun x _ => Set.mem_univ (r x)) hmem houter hinner
  rw [iteratedFDerivWithin_of_isOpen n isOpen_Ioi hmem,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hcomp
  change |iteratedDeriv n (fStar T ∘ r) s| * (1 + s) ^ k ≤ _
  calc
    |iteratedDeriv n (fStar T ∘ r) s| * (1 + s) ^ k
        ≤ ((n.factorial : ℝ) * (C / (1 + s) ^ k) * D ^ n) *
          (1 + s) ^ k :=
      mul_le_mul_of_nonneg_right hcomp (by positivity)
    _ = (n.factorial : ℝ) * C * D ^ n := by
      have hp : 0 < (1 + s) ^ k := by positivity
      rw [mul_right_comm _ (D ^ n) ((1 + s) ^ k),
        mul_assoc (n.factorial : ℝ) (C / (1 + s) ^ k),
        div_mul_cancel₀ _ hp.ne']

end ScalarProfile

section LimitingInequalities

/-- Coordinatewise real part of a complex displacement. -/
def kernelRe4 (z : EuclideanSpace ℂ (Fin 4)) : E4 :=
  WithLp.toLp 2 (fun i => (z i).re)

/-- Coordinatewise imaginary part of a complex displacement. -/
def kernelIm4 (z : EuclideanSpace ℂ (Fin 4)) : E4 :=
  WithLp.toLp 2 (fun i => (z i).im)

theorem kernel_norm_parts (z : EuclideanSpace ℂ (Fin 4)) :
    ‖z‖ ^ 2 = ‖kernelRe4 z‖ ^ 2 + ‖kernelIm4 z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖z i‖ ^ 2 = (z i).re ^ 2 + (z i).im ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- The Hermitian extension of the real quadratic second variation,
including the Taylor factor of one half. -/
def hermitianHalfHessian (f : E4 → ℝ) (x : E4)
    (z : EuclideanSpace ℂ (Fin 4)) : ℝ :=
  (1 / 2 : ℝ) *
    (iteratedFDeriv ℝ 2 f x ![kernelRe4 z, kernelRe4 z] +
      iteratedFDeriv ℝ 2 f x ![kernelIm4 z, kernelIm4 z])

set_option maxHeartbeats 400000 in
theorem hermitianHalfHessian_smul (f : E4 → ℝ) (x : E4)
    (a : ℂ) (z : EuclideanSpace ℂ (Fin 4)) :
    hermitianHalfHessian f x (a • z) =
      ‖a‖ ^ 2 * hermitianHalfHessian f x z := by
  have hr : kernelRe4 (a • z) =
      a.re • kernelRe4 z - a.im • kernelIm4 z := by
    ext i
    simp [kernelRe4, kernelIm4, Complex.mul_re]
  have hi : kernelIm4 (a • z) =
      a.re • kernelIm4 z + a.im • kernelRe4 z := by
    ext i
    simp [kernelRe4, kernelIm4, Complex.mul_im]
  simp only [hermitianHalfHessian, hr, hi, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
    smul_eq_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The Hermitian version of (3) in complex Euclidean four-space,
including absolute convergence of the character sum. -/
theorem hermitian_displacement (T : ℝ) (ht : T₀ ≤ T) (χ : E4 → ℂ)
    (hu : ∀ x ∈ D4, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y)
    (z : EuclideanSpace ℂ (Fin 4)) :
    Summable (fun v : D4Nonzero =>
      hermitianHalfHessian (fStar T) v.val ((χ v.val - 1) • z)) ∧
    (1 / 12 : ℝ) * (∑ r ∈ d4Shell 1, ‖(χ r - 1) • z‖ ^ 2) ≤
      ∑' v : D4Nonzero,
        hermitianHalfHessian (fStar T) v.val ((χ v.val - 1) • z) := by
  have he (v : E4) :
      hermitianHalfHessian (fStar T) v ((χ v - 1) • z) =
        characterHessian T χ (kernelRe4 z) (kernelIm4 z) v := by
    rw [hermitianHalfHessian_smul, hermitianHalfHessian, characterHessian]
    ring
  simp only [he, norm_smul, mul_pow, kernel_norm_parts]
  exact ⟨(character_summable T (T0_pos.trans_le ht) χ hu hadd (kernelRe4 z) (kernelIm4 z)).1,
    character_bound T ht χ hu hadd (kernelRe4 z) (kernelIm4 z)⟩

private theorem kernel_character_term (χ : E4 → ℂ)
    (z : EuclideanSpace ℂ (Fin 4)) (v : E4) :
    hermitianHalfHessian limitingKernel v ((χ v - 1) • z) =
      limitCharacterHessian limitingKernel χ (kernelRe4 z) (kernelIm4 z) v := by
  rw [hermitianHalfHessian_smul, hermitianHalfHessian, limitCharacterHessian]
  ring

/-- Absolute convergence and the limiting displacement inequality with
the original coefficient `1 / 12` for every unitary lattice character.
The hypotheses on `χ` concern only its restriction to the lattice. -/
theorem limitingKernel_character_bound (χ : E4 → ℂ)
    (hu : ∀ x ∈ D4, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y)
    (z : EuclideanSpace ℂ (Fin 4)) :
    Summable (fun v : D4Nonzero =>
      hermitianHalfHessian limitingKernel v.val ((χ v.val - 1) • z)) ∧
    (1 / 12 : ℝ) * (∑ r ∈ d4Shell 1, ‖(χ r - 1) • z‖ ^ 2) ≤
      ∑' v : D4Nonzero,
        hermitianHalfHessian limitingKernel v.val ((χ v.val - 1) • z) := by
  constructor
  · have hs := (characterHessian_limit limitingKernel kernel_convergence
      χ hu (kernelRe4 z) (kernelIm4 z)).1
    exact hs.congr fun v => (kernel_character_term χ z v.val).symm
  · simp only [kernel_character_term, norm_smul, mul_pow, kernel_norm_parts]
    exact character_bound_limit limitingKernel kernel_convergence
      χ hu hadd (kernelRe4 z) (kernelIm4 z)

/-- The limiting pressure is bounded below by three, as are all the
pressures in the original family above the threshold. -/
theorem limiting_pressure_bounds :
    3 ≤ (M_aux - 12) / 2 ∧ (M_aux - 12) / 2 ≤ M_aux + 1 := by
  constructor
  · exact ge_of_tendsto pressure_limit.2
      ((eventually_ge_atTop T₀).mono fun _ hT => (pressure_bounds hT).1)
  · exact le_of_tendsto pressure_limit.2
      ((eventually_ge_atTop T₀).mono fun _ hT => (pressure_bounds hT).2)

/-- The Schwartz limit, its equilibrium pressure, the first variation,
and inequalities (2) and (3) for the explicit limiting kernel.
One positive coefficient works simultaneously in both inequalities. -/
theorem kernel_limit :
    Tendsto (fun T : ℝ =>
      fStarSchwartzReal (max T 1)
        (zero_lt_one.trans_le (le_max_right T 1)))
      atTop (𝓝 limitingKernel) ∧
    Tendsto pStar atTop (𝓝 ((M_aux - 12) / 2)) ∧
    0 < (M_aux - 12) / 2 ∧
    ∃ c : ℝ, 0 < c ∧
      (∀ A : Mat4,
        Summable (limitFirstJet limitingKernel A) ∧
        Summable (fun v : D4Nonzero =>
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 limitingKernel v.val
            ![A.toEuclideanLin v.val, A.toEuclideanLin v.val]) ∧
        (∑' v : checkerGroup, limitFirstJet limitingKernel A v) +
          (M_aux - 12) / 2 * A.trace = 0 ∧
        c * frobNorm (symPart A) ^ 2 ≤
          (∑' v : D4Nonzero,
            (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 limitingKernel v.val
              ![A.toEuclideanLin v.val, A.toEuclideanLin v.val]) +
            (M_aux - 12) / 2 * e₂ ℝ (fun i j => A i j)) ∧
      (∀ χ : E4 → ℂ,
        (∀ x ∈ D4, ‖χ x‖ = 1) →
        (∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y) →
        ∀ z : EuclideanSpace ℂ (Fin 4),
          Summable (fun v : D4Nonzero =>
            hermitianHalfHessian limitingKernel v.val ((χ v.val - 1) • z)) ∧
          c * (∑ r ∈ d4Shell 1, ‖(χ r - 1) • z‖ ^ 2) ≤
            ∑' v : D4Nonzero,
              hermitianHalfHessian limitingKernel v.val ((χ v.val - 1) • z)) := by
  obtain ⟨hp, c, hc, ha, hd⟩ :=
    limit_jets limitingKernel kernel_convergence
  refine ⟨kernel_convergence, pressure_limit.2, hp, c, hc, ?_, ?_⟩
  · intro A
    exact ⟨(firstJet_limit limitingKernel kernel_convergence A).1,
      (limitSecondJet_nonzero_hasSum limitingKernel
        kernel_convergence A).summable,
      ha A⟩
  · intro χ hu hadd z
    refine ⟨(limitingKernel_character_bound χ hu hadd z).1, ?_⟩
    simp only [kernel_character_term, norm_smul, mul_pow, kernel_norm_parts]
    exact hd χ hu hadd (kernelRe4 z) (kernelIm4 z)

end LimitingInequalities

end FourierGaps
