-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.AffineKernel
public import FourierGaps.AffineSeries
public import FourierGaps.UniformDecay
public import FourierGaps.PressureLimit
public import FourierGaps.CharacterBound

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter
open scoped Topology Matrix InnerProductSpace LineDeriv SchwartzMap

/-!
# Transport of the affine and Hermitian inequalities to a Schwartz limit

Continuity of iterated directional differentiation gives the pointwise
limits. Uniform derivative decay supplies summable majorants independent
of the temperature parameter.

Version 1.00. Pass from varying kernels to both limiting inequalities.
-/

/-- The first affine jet of the limiting kernel. -/
def limitFirstJet (g : 𝓢(E4, ℝ)) (A : Mat4) (v : checkerGroup) : ℝ :=
  fderiv ℝ g v.val (A.toEuclideanLin v.val)

/-- The quadratic affine jet, including the Taylor factor `1 / 2`. -/
def limitSecondJet (g : 𝓢(E4, ℝ)) (A : Mat4) (v : checkerGroup) : ℝ :=
  (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g v.val
    ![A.toEuclideanLin v.val, A.toEuclideanLin v.val]

/-- The limiting Hermitian half Hessian on the character increment. -/
def limitCharacterHessian (g : 𝓢(E4, ℝ)) (χ : E4 → ℂ) (z u v : E4) : ℝ :=
  ‖χ v - 1‖ ^ 2 / 2 *
    (iteratedFDeriv ℝ 2 g v ![z, z] +
      iteratedFDeriv ℝ 2 g v ![u, u])

/-- Evaluation of any fixed iterated directional derivative is continuous
in the Schwartz topology. -/
theorem continuous_schwartz_jet (n : ℕ) (x : E4) (m : Fin n → E4) :
    Continuous (fun f : 𝓢(E4, ℝ) =>
      iteratedFDeriv ℝ n (f : E4 → ℝ) x m) := by
  have he : Continuous (fun f : 𝓢(E4, ℝ) => f x) :=
    (BoundedContinuousFunction.evalCLM ℝ (β := ℝ) x).continuous.comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ E4 ℝ).continuous
  have hd : Continuous (∂^{m} : 𝓢(E4, ℝ) → 𝓢(E4, ℝ)) :=
    LineDeriv.continuous_iteratedLineDerivOp m
  have h : Continuous (fun f : 𝓢(E4, ℝ) => (∂^{m} f) x) :=
    he.comp hd
  simpa only [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv] using h

/-- Transport a lattice series whose summands are controlled by a fixed
derivative order with a polynomial loss in the reference radius. -/
theorem jet_series_limit (ι : Type) (point : ι → E4)
    (hs : Summable (fun v : ι => decayWeight (point v)))
    (n k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (F : ℝ → ι → ℝ) (G : ι → ℝ)
    (hlim : ∀ v : ι, Tendsto (fun T : ℝ => F T v) atTop (𝓝 (G v)))
    (hbound : ∀ (T : ℝ) (v : ι),
      ‖F T v‖ ≤ B *
        (‖iteratedFDeriv ℝ n (fStar T) (point v)‖ *
          (1 + ‖point v‖) ^ k)) :
    Summable G ∧
      Tendsto (fun T : ℝ => ∑' v : ι, F T v) atTop
        (𝓝 (∑' v : ι, G v)) := by
  obtain ⟨C, _, hC⟩ := uniform_derivatives k n
  have hdom : ∀ᶠ T : ℝ in atTop, ∀ v : ι,
      ‖F T v‖ ≤ B * C * decayWeight (point v) := by
    filter_upwards [eventually_ge_atTop T₀] with T hT
    intro v
    have hv := hC T hT (point v) (point v)
      (by linarith only [norm_nonneg (point v)]) n le_rfl
    exact (hbound T v).trans
      ((mul_le_mul_of_nonneg_left hv hB).trans_eq
        (mul_assoc B C (decayWeight (point v))).symm)
  have hsum := hs.mul_left (B * C)
  refine ⟨Summable.of_norm_bounded hsum ?_,
    tendsto_tsum_of_dominated_convergence hsum hlim hdom⟩
  intro v
  exact le_of_tendsto (hlim v).norm (hdom.mono fun _ h => h v)

private theorem jet_direction_norm_le (A : Mat4) (x : E4) :
    ‖A.toEuclideanLin x‖ ≤ frobNorm A * (1 + ‖x‖) :=
  (norm_toEuclideanLin_le_q3 A x).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (frobNorm_nonneg_q3 A))

private theorem jet_diagonal_norm_le (f : E4 → ℝ) (x w : E4) :
    ‖iteratedFDeriv ℝ 2 f x ![w, w]‖ ≤
      ‖iteratedFDeriv ℝ 2 f x‖ * ‖w‖ ^ 2 := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sq] using
      (ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 2 f x) ![w, w])

private def jetInclusion (v : D4Nonzero) : checkerGroup :=
  ⟨v.val, v.property.1⟩

private theorem jetInclusion_injective : Function.Injective jetInclusion :=
  fun _ _ h => Subtype.ext (congrArg (fun v : checkerGroup => v.val) h)

section

variable (g : 𝓢(E4, ℝ))
variable (hg : Tendsto
  (fun T : ℝ => fStarSchwartzReal (max T 1)
    (zero_lt_one.trans_le (le_max_right T 1)))
  atTop (𝓝 g))

include hg

/-- Every iterated directional derivative converges at every fixed point.
The truncation of the parameter disappears eventually. -/
theorem tendsto_fStar_iteratedFDeriv (n : ℕ) (x : E4) (m : Fin n → E4) :
    Tendsto (fun T : ℝ => iteratedFDeriv ℝ n (fStar T) x m) atTop
      (𝓝 (iteratedFDeriv ℝ n g x m)) := by
  have hc := continuous_schwartz_jet n x m
  refine ((hc.tendsto g).comp hg).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have he :
      (fStarSchwartzReal (max T 1)
        (zero_lt_one.trans_le (le_max_right T 1)) : E4 → ℝ) =
        fStar T :=
    (funext (fStarSchwartzReal_apply (max T 1)
      (zero_lt_one.trans_le (le_max_right T 1)))).trans
        (congrArg fStar (max_eq_left hT))
  exact congrArg (fun f : E4 → ℝ => iteratedFDeriv ℝ n f x m) he

/-- Convergence of the first derivative in an arbitrary direction. -/
theorem tendsto_fStar_fderiv (x w : E4) :
    Tendsto (fun T : ℝ => fderiv ℝ (fStar T) x w) atTop
      (𝓝 (fderiv ℝ g x w)) := by
  simpa only [iteratedFDeriv_one_apply] using
    tendsto_fStar_iteratedFDeriv g hg 1 x (fun _ => w)

/-- Convergence of the Hessian in arbitrary pairs of directions. -/
theorem tendsto_fStar_hessian (x w u : E4) :
    Tendsto (fun T : ℝ =>
      iteratedFDeriv ℝ 2 (fStar T) x ![w, u]) atTop
      (𝓝 (iteratedFDeriv ℝ 2 g x ![w, u])) :=
  tendsto_fStar_iteratedFDeriv g hg 2 x ![w, u]

/-- Pointwise convergence of the first affine jet. -/
theorem tendsto_firstJet (A : Mat4) (v : checkerGroup) :
    Tendsto (fun T : ℝ => firstJet T A v) atTop
      (𝓝 (limitFirstJet g A v)) :=
  tendsto_fStar_fderiv g hg v.val (A.toEuclideanLin v.val)

/-- Pointwise convergence of the quadratic affine jet. -/
theorem tendsto_secondJet (A : Mat4) (v : checkerGroup) :
    Tendsto (fun T : ℝ => secondJet T A v) atTop
      (𝓝 (limitSecondJet g A v)) :=
  (tendsto_fStar_hessian g hg v.val
    (A.toEuclideanLin v.val) (A.toEuclideanLin v.val)).const_mul
      (1 / 2 : ℝ)

/-- Absolute summability and convergence of the summed first jet. -/
theorem firstJet_limit (A : Mat4) :
    Summable (limitFirstJet g A) ∧
      Tendsto (fun T : ℝ => ∑' v : checkerGroup, firstJet T A v) atTop
        (𝓝 (∑' v : checkerGroup, limitFirstJet g A v)) := by
  refine jet_series_limit checkerGroup (fun v => v.val) summable_decay
    1 1 (frobNorm A) (frobNorm_nonneg_q3 A)
    (fun T => firstJet T A) (limitFirstJet g A)
    (tendsto_firstJet g hg A) ?_
  intro T v
  rw [firstJet, norm_iteratedFDeriv_one, pow_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [mul_left_comm (frobNorm A)]
  exact mul_le_mul_of_nonneg_left (jet_direction_norm_le A v.val)
    (norm_nonneg _)

/-- Absolute summability and convergence of the summed quadratic jet. -/
theorem secondJet_limit (A : Mat4) :
    Summable (limitSecondJet g A) ∧
      Tendsto (fun T : ℝ => ∑' v : checkerGroup, secondJet T A v) atTop
        (𝓝 (∑' v : checkerGroup, limitSecondJet g A v)) := by
  refine jet_series_limit checkerGroup (fun v => v.val) summable_decay
    2 2 ((1 / 2 : ℝ) * frobNorm A ^ 2) (by positivity)
    (fun T => secondJet T A) (limitSecondJet g A)
    (tendsto_secondJet g hg A) ?_
  intro T v
  rw [secondJet, norm_mul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_assoc (1 / 2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (jet_diagonal_norm_le (fStar T) v.val
    (A.toEuclideanLin v.val)).trans ?_
  rw [mul_left_comm (frobNorm A ^ 2), ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (jet_direction_norm_le A v.val) 2)
    (norm_nonneg _)

/-- The equilibrium identity and affine coercivity survive passage to the
Schwartz limit with the limiting pressure and a uniform positive constant. -/
theorem affine_coercivity_limit :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Mat4,
      (∑' v : checkerGroup, limitFirstJet g A v) +
        (M_aux - 12) / 2 * A.trace = 0 ∧
      c * frobNorm (symPart A) ^ 2 ≤
        (∑' v : checkerGroup, limitSecondJet g A v) +
          (M_aux - 12) / 2 * e₂ ℝ (fun i j => A i j) := by
  obtain ⟨c, hc, h⟩ := affine_coercivity
  refine ⟨c, hc, ?_⟩
  intro A
  have hp := pressure_limit.2
  have h₁ := (firstJet_limit g hg A).2.add (hp.mul_const A.trace)
  have h₂ := (secondJet_limit g hg A).2.add
    (hp.mul_const (e₂ ℝ (fun i j => A i j)))
  constructor
  · refine tendsto_nhds_unique h₁ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    exact (h T hT A).1.symm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds h₂ ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    exact (h T hT A).2

/-- The origin contributes zero to the limiting quadratic affine series. -/
theorem limitSecondJet_nonzero_hasSum (A : Mat4) :
    HasSum (fun v : D4Nonzero =>
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g v.val
        ![A.toEuclideanLin v.val, A.toEuclideanLin v.val])
      (∑' v : checkerGroup, limitSecondJet g A v) := by
  have hzero (v : checkerGroup) (hv : v ∉ Set.range jetInclusion) :
      limitSecondJet g A v = 0 := by
    have hv0 : v.val = 0 := by
      by_contra hn
      exact hv ⟨⟨v.val, v.property, hn⟩, rfl⟩
    simp [limitSecondJet, hv0, iteratedFDeriv_two_apply]
  exact (jetInclusion_injective.hasSum_iff hzero).mpr
    (secondJet_limit g hg A).1.hasSum

/-- Equation (2) for the limiting kernel, with the origin omitted. -/
theorem affine_coercivity_limit_nonzero :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Mat4,
      c * frobNorm (symPart A) ^ 2 ≤
        (∑' v : D4Nonzero,
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g v.val
            ![A.toEuclideanLin v.val, A.toEuclideanLin v.val]) +
          (M_aux - 12) / 2 * e₂ ℝ (fun i j => A i j) := by
  obtain ⟨c, hc, h⟩ := affine_coercivity_limit g hg
  refine ⟨c, hc, ?_⟩
  intro A
  rw [(limitSecondJet_nonzero_hasSum g hg A).tsum_eq]
  exact (h A).2

/-- Pointwise convergence of the Hermitian character summands. -/
theorem tendsto_characterHessian (χ : E4 → ℂ) (z u v : E4) :
    Tendsto (fun T : ℝ => characterHessian T χ z u v) atTop
      (𝓝 (limitCharacterHessian g χ z u v)) :=
  ((tendsto_fStar_hessian g hg v z z).add
    (tendsto_fStar_hessian g hg v u u)).const_mul
      (‖χ v - 1‖ ^ 2 / 2)

/-- Unit modulus suffices for absolute summability and convergence of
the Hermitian series. -/
theorem characterHessian_limit (χ : E4 → ℂ)
    (hu : ∀ x ∈ D4, ‖χ x‖ = 1) (z u : E4) :
    Summable (fun v : D4Nonzero =>
      limitCharacterHessian g χ z u v.val) ∧
    Tendsto (fun T : ℝ =>
      ∑' v : D4Nonzero, characterHessian T χ z u v.val) atTop
      (𝓝 (∑' v : D4Nonzero, limitCharacterHessian g χ z u v.val)) := by
  have hs : Summable (fun v : D4Nonzero => decayWeight v.val) :=
    by
      change Summable ((fun w : checkerGroup => decayWeight w.val) ∘ jetInclusion)
      exact summable_decay.comp_injective jetInclusion_injective
  refine jet_series_limit D4Nonzero (fun v => v.val) hs
    2 0 (2 * (‖z‖ ^ 2 + ‖u‖ ^ 2)) (by positivity)
    (fun T v => characterHessian T χ z u v.val)
    (fun v => limitCharacterHessian g χ z u v.val)
    (fun v => tendsto_characterHessian g hg χ z u v.val) ?_
  intro T v
  have hw : ‖χ v.val - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hu v.val v.property.1, norm_one]
    norm_num
  have hcoef : ‖‖χ v.val - 1‖ ^ 2 / 2‖ ≤ 2 := by
    rw [Real.norm_of_nonneg
      (by positivity : 0 ≤ ‖χ v.val - 1‖ ^ 2 / 2)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hw 2]
  rw [characterHessian, norm_mul, pow_zero, mul_one]
  refine (mul_le_mul hcoef
    ((norm_add_le _ _).trans
      (add_le_add (jet_diagonal_norm_le (fStar T) v.val z)
        (jet_diagonal_norm_le (fStar T) v.val u)))
    (norm_nonneg _) (by norm_num)).trans_eq ?_
  ring

/-- Equation (3) for the limiting kernel with the original coefficient
`1 / 12`. The real and imaginary parts of the displacement are `z` and `u`. -/
theorem character_bound_limit (χ : E4 → ℂ)
    (hu : ∀ x ∈ D4, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y)
    (z u : E4) :
    (1 / 12 : ℝ) *
      (∑ r ∈ d4Shell 1, ‖χ r - 1‖ ^ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2)) ≤
      ∑' v : D4Nonzero, limitCharacterHessian g χ z u v.val := by
  have hlim := (characterHessian_limit g hg χ hu z u).2
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [eventually_ge_atTop T₀] with T hT
  exact character_bound T hT χ hu hadd z u

/-- Simultaneous transport of the pressure identity and inequalities
(2) and (3), with one positive coefficient for all affine directions,
characters and complex displacements. -/
theorem limit_jets :
    0 < (M_aux - 12) / 2 ∧
    ∃ c : ℝ, 0 < c ∧
      (∀ A : Mat4,
        (∑' v : checkerGroup, limitFirstJet g A v) +
          (M_aux - 12) / 2 * A.trace = 0 ∧
        c * frobNorm (symPart A) ^ 2 ≤
          (∑' v : D4Nonzero,
            (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 g v.val
              ![A.toEuclideanLin v.val, A.toEuclideanLin v.val]) +
            (M_aux - 12) / 2 * e₂ ℝ (fun i j => A i j)) ∧
      (∀ χ : E4 → ℂ,
        (∀ x ∈ D4, ‖χ x‖ = 1) →
        (∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y) →
        ∀ z u : E4,
          c * (∑ r ∈ d4Shell 1,
            ‖χ r - 1‖ ^ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2)) ≤
          ∑' v : D4Nonzero, limitCharacterHessian g χ z u v.val) := by
  obtain ⟨a, ha, h⟩ := affine_coercivity_limit g hg
  refine ⟨pressure_limit.1, min a (1 / 12), lt_min ha (by norm_num), ?_, ?_⟩
  · intro A
    refine ⟨(h A).1, ?_⟩
    rw [(limitSecondJet_nonzero_hasSum g hg A).tsum_eq]
    exact (mul_le_mul_of_nonneg_right (min_le_left a (1 / 12))
      (sq_nonneg (frobNorm (symPart A)))).trans (h A).2
  · intro χ hu hadd z u
    refine le_trans ?_ (character_bound_limit g hg χ hu hadd z u)
    exact mul_le_mul_of_nonneg_right (min_le_right a (1 / 12))
      (Finset.sum_nonneg fun _ _ => by positivity)

end

end FourierGaps
