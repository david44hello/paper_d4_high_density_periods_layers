-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.TwinPoles
public import FourierGaps.TwinStrip
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Section 2: Cauchy matrices and residue-rank pole cancellation for minors

Constructs the `n × n` Cauchy matrix `Cmat` and normalized matrix `Amat = (k I - C) / (2k)`
for `n` horizontal reciprocal labels with phase weights `w : Fin n → I → ℂ`,
proves that at every height of multiplicity `m`, the residue matrix has rank at most `m`
so every minor has pole order at most `m`, and extends `f * det A_{E,F}` and
`f * det (I - A)_{E,F}` to entire functions uniformly bounded on `|z.im| ≤ 1`.
-/
@[expose] public section
noncomputable section
namespace HeightTransforms.Section2

set_option autoImplicit false

open FourierGaps FourierGaps.Line Filter
open scoped Topology ComplexConjugate Classical Matrix

variable {I : Type}

/-- The `n × n` Cauchy matrix `C(z)`: diagonal `field W p z - spin u` (`= f'/f`),
off-diagonal `weighted (V i j) p (fun s => w i s * conj (w j s)) z`. -/
def Cmat {n : ℕ} (W : Window) (V : Fin n → Fin n → Window) (p : I → ℝ)
    (u : ℝ) (w : Fin n → I → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i = j then field W p z - spin u
    else weighted (V i j) p (fun s => w i s * conj (w j s)) z

/-- Normalized matrix `A(z) = (k I - C(z)) / (2k)` with `k = -spin u = -π i u`. -/
def Amat {n : ℕ} (W : Window) (V : Fin n → Fin n → Window) (p : I → ℝ)
    (u : ℝ) (w : Fin n → I → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let k : ℂ := -spin u
  (2 * k)⁻¹ • (k • (1 : Matrix (Fin n) (Fin n) ℂ) - Cmat W V p u w z)

private lemma analyticAt_finset_sum {α : Type*} (s : Finset α) (F : α → ℂ → ℂ) (z₀ : ℂ)
    (h : ∀ a ∈ s, AnalyticAt ℂ (F a) z₀) :
    AnalyticAt ℂ (fun z => ∑ a ∈ s, F a z) z₀ := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ)) (x := z₀))
  | insert a s ha ih =>
    have h1 : (fun z => ∑ b ∈ insert a s, F b z) = fun z => F a z + ∑ b ∈ s, F b z := by
      funext z; exact Finset.sum_insert ha
    rw [h1]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma analyticAt_finset_prod {α : Type*} (s : Finset α) (F : α → ℂ → ℂ) (z₀ : ℂ)
    (h : ∀ a ∈ s, AnalyticAt ℂ (F a) z₀) :
    AnalyticAt ℂ (fun z => ∏ a ∈ s, F a z) z₀ := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := z₀))
  | insert a s ha ih =>
    have h1 : (fun z => ∏ b ∈ insert a s, F b z) = fun z => F a z * ∏ b ∈ s, F b z := by
      funext z; exact Finset.prod_insert ha
    rw [h1]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Algebraic pole-order lemma: if `R : Matrix α α ℂ` is a sum of `m` rank-one
matrices (`R a b = ∑ s ∈ S, u s a * v s b`, `S.card = m`), then for any
`G : Matrix α α ℂ`, the function `t ↦ t ^ m * det ((t⁻¹) • R + G)` agrees for
`t ≠ 0` with a polynomial in `t` (in particular, extends analytically across `t = 0`).
More generally, when `G : ℂ → Matrix α α ℂ` is analytic at `z₀` and `f : ℂ → ℂ`
has a zero of order at least `m` at `z₀`, `f z * det ((z - z₀)⁻¹ • R + G z)`
has a removable singularity at `z₀`. -/
theorem det_rank_pole_cancel {α : Type} [Fintype α] [DecidableEq α]
    {S : Finset I} (uVec vVec : I → α → ℂ)
    (G : ℂ → Matrix α α ℂ) (z₀ : ℂ)
    (hG : ∀ a b, AnalyticAt ℂ (fun z => G z a b) z₀)
    (f : ℂ → ℂ) (h : ℂ → ℂ) (hh : AnalyticAt ℂ h z₀)
    (hf : ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ S.card * h z) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀,
        f z * ((z - z₀)⁻¹ • Matrix.of (fun a b => ∑ s ∈ S, uVec s a * vVec s b) + G z).det
          = g z := by
  let R : Matrix α α ℂ := Matrix.of fun a b => ∑ s ∈ S, uVec s a * vVec s b
  let coeff (A : Finset α) (z : ℂ) : ℂ :=
    ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℂ) *
      ((∏ a ∈ A, R a (σ a)) * (∏ a ∈ Finset.univ \ A, G z a (σ a)))
  have hcoeff_an (A : Finset α) : AnalyticAt ℂ (coeff A) z₀ := by
    refine analyticAt_finset_sum Finset.univ _ z₀ fun σ _ => ?_
    refine analyticAt_const.mul (analyticAt_const.mul ?_)
    exact analyticAt_finset_prod (Finset.univ \ A) _ z₀ fun a _ => hG a (σ a)
  -- Vanishing of `coeff A z` whenever `S.card < A.card` by Pigeonhole on rank-1 summands.
  have hcoeff_zero (A : Finset α) (hcard : S.card < A.card) (z : ℂ) : coeff A z = 0 := by
    have hprod_R (σ : Equiv.Perm α) :
        (∏ a ∈ A, R a (σ a)) =
          ∑ φ : {a // a ∈ A} → {s // s ∈ S},
            (∏ a : {a // a ∈ A}, uVec (φ a).1 a.1) * (∏ a : {a // a ∈ A}, vVec (φ a).1 (σ a.1)) := by
      have h1 : (∏ a ∈ A, R a (σ a)) = ∏ a : {a // a ∈ A}, ∑ s : {s // s ∈ S},
          uVec s.1 a.1 * vVec s.1 (σ a.1) := by
        rw [← Finset.prod_coe_sort A (fun a => R a (σ a))]
        refine Finset.prod_congr rfl fun a _ => ?_
        change (∑ s ∈ S, uVec s a.1 * vVec s (σ a.1)) = _
        rw [← Finset.sum_coe_sort S (fun s => uVec s a.1 * vVec s (σ a.1))]
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [← Finset.prod_mul_distrib]
    dsimp only [coeff]
    simp_rw [hprod_R, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun φ _ => ?_
    have hpull :
        (∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℂ) *
          ((∏ a : {a // a ∈ A}, uVec (φ a).1 a.1) * (∏ a : {a // a ∈ A}, vVec (φ a).1 (σ a.1)) *
            (∏ a ∈ Finset.univ \ A, G z a (σ a)))) =
        (∏ a : {a // a ∈ A}, uVec (φ a).1 a.1) *
          (∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℂ) *
            ((∏ a : {a // a ∈ A}, vVec (φ a).1 (σ a.1)) * (∏ a ∈ Finset.univ \ A, G z a (σ a)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hpull]
    suffices hdet0 :
        (∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℂ) *
          ((∏ a : {a // a ∈ A}, vVec (φ a).1 (σ a.1)) * (∏ a ∈ Finset.univ \ A, G z a (σ a)))) = 0 by
      rw [hdet0, mul_zero]
    let M : Matrix α α ℂ := Matrix.of fun a b =>
      if h : a ∈ A then vVec (φ ⟨a, h⟩).1 b else G z a b
    have hM_det : M.det =
        ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℂ) *
          ((∏ a : {a // a ∈ A}, vVec (φ a).1 (σ a.1)) * (∏ a ∈ Finset.univ \ A, G z a (σ a))) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, Int.cast_inj, Matrix.transpose_apply]
      congr 1
      rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
      congr 1
      · rw [← Finset.prod_coe_sort A (fun a => M a (σ a))]
        refine Finset.prod_congr rfl fun a _ => ?_
        simp [M, a.2]
      · refine Finset.prod_congr rfl fun a ha => ?_
        have hnot : a ∉ A := (Finset.mem_sdiff.mp ha).2
        simp [M, hnot]
    rw [← hM_det]
    have hlt : Fintype.card {s // s ∈ S} < Fintype.card {a // a ∈ A} := by
      simpa [Fintype.card_coe] using hcard
    obtain ⟨a₁, a₂, hne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hlt
    have hne' : a₁.1 ≠ a₂.1 := fun heq => hne (Subtype.ext heq)
    refine Matrix.det_zero_of_row_eq hne' ?_
    funext b
    simp [M, a₁.2, a₂.2, hφeq]
  -- Assemble the analytic extension `g z`.
  let good : Finset (Finset α) := Finset.univ.powerset.filter (fun A => A.card ≤ S.card)
  let g : ℂ → ℂ := fun z => h z * ∑ A ∈ good, (z - z₀) ^ (S.card - A.card) * coeff A z
  have hg_an : AnalyticAt ℂ g z₀ := by
    refine hh.mul (analyticAt_finset_sum good _ z₀ fun A _ => ?_)
    have hlin : AnalyticAt ℂ (fun z : ℂ => z - z₀) z₀ :=
      (differentiable_id.sub_const z₀).analyticAt z₀
    exact (hlin.pow (S.card - A.card)).mul (hcoeff_an A)
  refine ⟨g, hg_an, ?_⟩
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hfz hz_ne
  change z ≠ z₀ at hz_ne
  have ht_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
  -- Expand the determinant of `(z - z₀)⁻¹ • R + G z` by `Finset.prod_add`.
  have hdet_exp :
      ((z - z₀)⁻¹ • R + G z).det =
        ∑ A ∈ Finset.univ.powerset, ((z - z₀)⁻¹) ^ A.card * coeff A z := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    have hterm (σ : Equiv.Perm α) :
        (∏ a : α, ((z - z₀)⁻¹ • R + G z) a (σ a)) =
          ∑ A ∈ Finset.univ.powerset,
            ((z - z₀)⁻¹) ^ A.card *
              ((∏ a ∈ A, R a (σ a)) * (∏ a ∈ Finset.univ \ A, G z a (σ a))) := by
      have h1 : (∏ a : α, ((z - z₀)⁻¹ • R + G z) a (σ a)) =
          ∏ a ∈ (Finset.univ : Finset α), ((z - z₀)⁻¹ * R a (σ a) + G z a (σ a)) := rfl
      rw [h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    simp_rw [Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul, hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only [coeff]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [hfz, hdet_exp, mul_assoc, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α).powerset)
    (p := fun A => A.card ≤ S.card)]
  have hbad :
      (∑ A ∈ Finset.univ.powerset.filter (fun A => ¬A.card ≤ S.card),
        (z - z₀) ^ S.card * (((z - z₀)⁻¹) ^ A.card * coeff A z)) = 0 := by
    refine Finset.sum_eq_zero fun A hA => ?_
    have hgt : S.card < A.card := by
      have := (Finset.mem_filter.mp hA).2; omega
    rw [hcoeff_zero A hgt z, mul_zero, mul_zero]
  rw [hbad, add_zero]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hle : A.card ≤ S.card := (Finset.mem_filter.mp hA).2
  rw [← mul_assoc]
  congr 1
  have hpow : (z - z₀) ^ S.card = (z - z₀) ^ (S.card - A.card) * (z - z₀) ^ A.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht_ne, one_pow, mul_one]

private lemma hasDerivAt_sub_pow (m : ℕ) (z₀ z : ℂ) :
    HasDerivAt (fun w : ℂ => (w - z₀) ^ m) ((m : ℂ) * (z - z₀) ^ (m - 1)) z := by
  induction m with
  | zero => simpa using hasDerivAt_const z (1 : ℂ)
  | succ k ih =>
    have hstep : HasDerivAt (fun w : ℂ => (w - z₀) ^ k * (w - z₀))
        ((k : ℂ) * (z - z₀) ^ (k - 1) * (z - z₀) + (z - z₀) ^ k * 1) z :=
      ih.mul ((hasDerivAt_id' z).sub_const z₀)
    have hfn : (fun w : ℂ => (w - z₀) ^ (k + 1)) = fun w => (w - z₀) ^ k * (w - z₀) := by
      funext w; exact pow_succ (w - z₀) k
    rw [hfn]
    convert hstep using 1
    cases k with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

/-- Zero-order lemma for the canonical product: if `f` solves `f' = (field W p - spin u) * f`
and `fiber p z₀ S`, then `f z = (z - z₀) ^ S.card * h z` near `z₀` with `h` analytic
and `h z₀ ≠ 0`. -/
theorem solution_zero_order {p : I → ℝ} {u : ℝ} {f : ℂ → ℂ}
    (W : Window) (ht : LineTB p)
    (hf : Solution p (fun z => field W p z - spin u) f)
    (z₀ : ℂ) {S : Finset I} (hs : fiber p z₀ S) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z₀ ∧ h z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ S.card * h z := by
  -- If `z₀.im ≠ 0`, then `S = ∅` and `f z₀ ≠ 0`.
  by_cases him0 : z₀.im ≠ 0
  · have hS_empty : S = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      have heq := (hs i).mp hi
      have : z₀.im = 0 := by rw [heq]; simp
      exact him0 this
    have hfz0 : f z₀ ≠ 0 := by
      intro hz
      obtain ⟨i, hi⟩ := (hf.zeros z₀).mp hz
      exact him0 (by rw [hi]; simp)
    refine ⟨f, hf.hol.analyticAt z₀, hfz0, ?_⟩
    filter_upwards with z
    rw [hS_empty, Finset.card_empty, pow_zero, one_mul]
  push Not at him0
  -- Otherwise `z₀ = (x : ℂ)` is real. First prove `f` does not vanish identically near `z₀`.
  have hnot_zero : ¬ ∀ᶠ z in 𝓝 z₀, f z = 0 := by
    intro hzero
    have hfI : f Complex.I ≠ 0 := by
      intro hz
      obtain ⟨i, hi⟩ := (hf.zeros Complex.I).mp hz
      have := congrArg Complex.im hi
      simp at this
    have hAn : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.hol.analyticAt z
    have hall : Set.EqOn f 0 Set.univ :=
      hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ z₀) hzero
    exact hfI (hall (Set.mem_univ Complex.I))
  obtain ⟨m, h, hh_an, hh_ne, hh_eq⟩ :=
    (hf.hol.analyticAt z₀).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_zero
  simp only [smul_eq_mul] at hh_eq
  -- Show `m = S.card` by comparing `deriv f` with the ODE as `z = z₀ + t * I`, `t → 0⁺`.
  obtain ⟨g, hg_an, hg_eq⟩ := field_local W ht z₀ hs
  have hm_eq : m = S.card := by
    have hev_deriv : ∀ᶠ z in 𝓝 z₀,
        deriv f z = ((m : ℂ) * (z - z₀) ^ (m - 1) * h z + (z - z₀) ^ m * deriv h z) := by
      -- Use `EventuallyEq.deriv_eq` on an open neighborhood where `h` is analytic and `f = (z - z₀)^m * h`.
      have hopen := hh_eq.and hh_an.eventually_analyticAt
      filter_upwards [eventually_eventually_nhds.mpr hopen] with z hz
      have hloc : f =ᶠ[𝓝 z] fun w => (w - z₀) ^ m * h w := hz.mono fun w hw => hw.1
      have hhan : AnalyticAt ℂ h z := (hz.self_of_nhds).2
      rw [hloc.deriv_eq]
      have hd1 : HasDerivAt (fun w : ℂ => (w - z₀) ^ m) ((m : ℂ) * (z - z₀) ^ (m - 1)) z :=
        hasDerivAt_sub_pow m z₀ z
      have hd2 : HasDerivAt h (deriv h z) z := hhan.differentiableAt.hasDerivAt
      exact (hd1.mul hd2).deriv
    have hupper_eq : ∀ᶠ z in 𝓝[≠] z₀, 0 < z.im →
        (m : ℂ) * h z + (z - z₀) * deriv h z =
          ((z - z₀) * (g z - spin u) + (S.card : ℂ)) * h z := by
      filter_upwards [hev_deriv.filter_mono nhdsWithin_le_nhds,
        hh_eq.filter_mono nhdsWithin_le_nhds, hg_eq, self_mem_nhdsWithin] with z hdz hfz hgz hne
      intro hzim
      change z ≠ z₀ at hne
      have ht_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
      have hode := (hf.ode z hzim).deriv
      rw [hgz] at hode
      have hmul_ode : (z - z₀) * deriv f z =
          ((z - z₀) * (g z - spin u) + (S.card : ℂ)) * f z := by
        rw [hode, ← mul_assoc]
        congr 1
        rw [mul_sub, mul_add, mul_div_cancel₀ _ ht_ne]
        ring
      have hmul_lhs : (z - z₀) * deriv f z =
          (z - z₀) ^ m * ((m : ℂ) * h z + (z - z₀) * deriv h z) := by
        rw [hdz]
        cases m with
        | zero => simp
        | succ k =>
          rw [Nat.add_sub_cancel, pow_succ]
          ring
      rw [hmul_lhs, hfz] at hmul_ode
      have hpow_ne : (z - z₀) ^ m ≠ 0 := pow_ne_zero m ht_ne
      apply mul_left_cancel₀ hpow_ne
      rw [hmul_ode]
      ring
    -- Take the limit along `z₀ + t * I`, `t → 0⁺`.
    let γ : ℝ → ℂ := fun t => z₀ + (t : ℂ) * Complex.I
    have hγ_cont : Continuous γ :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z₀) := by
      have h := hγ_cont.tendsto 0
      simp only [γ, Complex.ofReal_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hγ_im : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (γ t).im := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < (z₀ + (t : ℂ) * Complex.I).im
      rw [Complex.add_im, him0, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      exact ht
    have hγ_ne : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hγ_tend, ?_⟩
      filter_upwards [hγ_im] with t ht
      intro heq
      rw [heq, him0] at ht
      exact lt_irrefl 0 ht
    have hL_cont : ContinuousAt (fun z => (m : ℂ) * h z + (z - z₀) * deriv h z) z₀ :=
      (continuousAt_const.mul hh_an.continuousAt).add
        ((continuousAt_id.sub continuousAt_const).mul hh_an.deriv.continuousAt)
    have hR_cont : ContinuousAt (fun z => ((z - z₀) * (g z - spin u) + (S.card : ℂ)) * h z) z₀ :=
      (((continuousAt_id.sub continuousAt_const).mul
        (hg_an.continuousAt.sub continuousAt_const)).add continuousAt_const).mul hh_an.continuousAt
    have hLim := tendsto_nhds_unique_of_eventuallyEq
      (hL_cont.tendsto.comp hγ_tend) (hR_cont.tendsto.comp hγ_tend)
      (by filter_upwards [hγ_ne.eventually hupper_eq, hγ_im] with t ht him; exact ht him)
    simp only [sub_self, zero_mul, add_zero, zero_add] at hLim
    have hc : (m : ℂ) = (S.card : ℂ) := mul_right_cancel₀ hh_ne hLim
    exact_mod_cast hc
  rw [← hm_eq]
  exact ⟨h, hh_an, hh_ne, hh_eq⟩

private lemma minor_signed_entire_and_strip {n : ℕ} (W : Window) (V : Fin n → Fin n → Window)
    {p : I → ℝ} {u : ℝ} {w : Fin n → I → ℂ} {f : ℂ → ℂ}
    (hu : 0 < u) (ht : LineTB p) (hw : ∀ i s, ‖w i s‖ = 1)
    (hf : Solution p (fun z => field W p z - spin u) f)
    (hfb : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M)
    {r : ℕ} (row col : Fin r → Fin n) (σ : ℂ) :
    let k : ℂ := -spin u
    let Mmat (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
      (2 * k)⁻¹ • (k • (1 : Matrix (Fin n) (Fin n) ℂ) + σ • Cmat W V p u w z)
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C) ∧
      (∀ z, clear p z → G z = f z * ((Mmat z).submatrix row col).det) := by
  intro k Mmat
  let H : ℂ → ℂ := fun z => f z * ((Mmat z).submatrix row col).det
  have hw_prod (i j : Fin n) (s : I) : ‖w i s * conj (w j s)‖ = 1 := by
    rw [norm_mul, Complex.norm_conj, hw i s, hw j s, mul_one]
  -- Entrywise analyticity on clear points.
  have hEntry_clear (i j : Fin n) {z : ℂ} (hz : clear p z) :
      AnalyticAt ℂ (fun t => Cmat W V p u w t i j) z := by
    by_cases hij : i = j
    · subst hij
      have h1 : (fun t => Cmat W V p u w t i i) = fun t => field W p t - spin u := by
        funext t; simp [Cmat]
      rw [h1]
      have hf1 := weighted_clear W ht (w := fun _ => 1) (fun _ => norm_one) hz
      rw [weighted_one] at hf1
      exact hf1.sub analyticAt_const
    · have h1 : (fun t => Cmat W V p u w t i j) =
          weighted (V i j) p (fun s => w i s * conj (w j s)) := by
        funext t; simp [Cmat, hij]
      rw [h1]
      exact weighted_clear (V i j) ht (hw_prod i j) hz
  have hM_clear (i j : Fin n) {z : ℂ} (hz : clear p z) :
      AnalyticAt ℂ (fun t => Mmat t i j) z := by
    have h1 : (fun t => Mmat t i j) =
        fun t => (2 * k)⁻¹ * (k * (1 : Matrix (Fin n) (Fin n) ℂ) i j + σ * Cmat W V p u w t i j) := by
      funext t
      simp [Mmat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [h1]
    exact analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (hEntry_clear i j hz)))
  have hH_clear {z : ℂ} (hz : clear p z) : AnalyticAt ℂ H z := by
    have hdet_an : AnalyticAt ℂ (fun t => ((Mmat t).submatrix row col).det) z := by
      have h1 : (fun t => ((Mmat t).submatrix row col).det) =
          fun t => ∑ τ : Equiv.Perm (Fin r), (Equiv.Perm.sign τ : ℂ) *
            ∏ a : Fin r, Mmat t (row (τ a)) (col a) := by
        funext t
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp [Units.smul_def, zsmul_eq_mul]
      rw [h1]
      exact analyticAt_finset_sum Finset.univ _ z fun τ _ =>
        analyticAt_const.mul (analyticAt_finset_prod Finset.univ _ z fun a _ =>
          hM_clear (row (τ a)) (col a) hz)
    exact (hf.hol.analyticAt z).mul hdet_an
  -- Local analytic extension at every `z₀ : ℂ`.
  have hlocal (z₀ : ℂ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ H =ᶠ[𝓝[≠] z₀] g := by
    obtain ⟨S, hs⟩ := fiber_exists ht z₀
    obtain ⟨h, hh_an, _, hh_eq⟩ := solution_zero_order W ht hf z₀ hs
    -- For each `(i, j)`, split `Cmat W V p u w t i j = gC i j t + (∑ s ∈ S, w i s * conj (w j s)) / (t - z₀)`.
    have hC_split (i j : Fin n) :
        ∃ gC : ℂ → ℂ, AnalyticAt ℂ gC z₀ ∧
          ∀ᶠ t in 𝓝[≠] z₀,
            Cmat W V p u w t i j = gC t + (∑ s ∈ S, w i s * conj (w j s)) / (t - z₀) := by
      by_cases hij : i = j
      · subst hij
        obtain ⟨gf, hgf_an, hgf_eq⟩ := field_local W ht z₀ hs
        refine ⟨fun t => gf t - spin u, hgf_an.sub analyticAt_const, ?_⟩
        filter_upwards [hgf_eq] with t ht'
        have hsum1 : (∑ s ∈ S, w i s * conj (w i s)) = (S.card : ℂ) := by
          have h1 (s : I) : w i s * conj (w i s) = 1 := by
            rw [Complex.mul_conj', hw i s]; norm_num
          simp [h1]
        simp only [Cmat, Matrix.of_apply, ite_true, hsum1, ht']
        ring
      · obtain ⟨gw, hgw_an, hgw_eq⟩ := weighted_local (V i j) ht (hw_prod i j) z₀ hs
        refine ⟨gw, hgw_an, ?_⟩
        filter_upwards [hgw_eq.filter_mono nhdsWithin_le_nhds] with t ht'
        simp only [Cmat, Matrix.of_apply, ite_eq_right hij, ht']
    choose gC hgC_an hgC_eq using hC_split
    let Gmat (t : ℂ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b =>
      (2 * k)⁻¹ * (k * (1 : Matrix (Fin n) (Fin n) ℂ) (row a) (col b) + σ * gC (row a) (col b) t)
    have hG_an (a b : Fin r) : AnalyticAt ℂ (fun t => Gmat t a b) z₀ :=
      analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (hgC_an (row a) (col b))))
    let uVec (s : I) (a : Fin r) : ℂ := ((2 * k)⁻¹ * σ) * w (row a) s
    let vVec (s : I) (b : Fin r) : ℂ := conj (w (col b) s)
    obtain ⟨g, hg_an, hg_eq⟩ :=
      det_rank_pole_cancel uVec vVec Gmat z₀ hG_an f h hh_an hh_eq
    refine ⟨g, hg_an, ?_⟩
    have hall : ∀ᶠ t in 𝓝[≠] z₀, ∀ i j : Fin n,
        Cmat W V p u w t i j = gC i j t + (∑ s ∈ S, w i s * conj (w j s)) / (t - z₀) := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      exact fun j => hgC_eq i j
    filter_upwards [hg_eq, hall] with t hgt hCt
    have hmat_eq : (Mmat t).submatrix row col =
        (t - z₀)⁻¹ • Matrix.of (fun a b => ∑ s ∈ S, uVec s a * vVec s b) + Gmat t := by
      ext a b
      simp only [Matrix.submatrix_apply, Mmat, Matrix.smul_apply, Matrix.add_apply,
        Matrix.of_apply, Gmat, uVec, vVec, smul_eq_mul]
      rw [hCt (row a) (col b)]
      have hsum_eq : (∑ s ∈ S, (2 * k)⁻¹ * σ * w (row a) s * conj (w (col b) s)) =
          ((2 * k)⁻¹ * σ) * ∑ s ∈ S, w (row a) s * conj (w (col b) s) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsum_eq, div_eq_mul_inv]
      ring
    change f t * ((Mmat t).submatrix row col).det = g t
    rw [hmat_eq]
    exact hgt
  obtain ⟨G, hG_diff, hG_eq⟩ := local_extension H hlocal
  have hG_clear (z : ℂ) (hz : clear p z) : G z = H z :=
    hG_eq z (hH_clear hz).continuousAt
  -- Uniform strip bound on `|z.im| ≤ 1` via `safe_strip` and `weighted_safe`.
  have hstrip : ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C := by
    refine safe_strip ht hG_diff ?_
    intro δ hδ
    obtain ⟨M, hM_pos, hf_bdd⟩ := hfb
    obtain ⟨BW, hBW_pos, hW_safe⟩ :=
      weighted_safe W ht (w := fun _ => 1) (fun _ => norm_one) hδ
    have hV_ex (pij : Fin n × Fin n) :
        ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, |z.im| ≤ 2 → (∀ s, δ ≤ ‖z - (p s : ℂ)‖) →
          ‖weighted (V pij.1 pij.2) p (fun s => w pij.1 s * conj (w pij.2 s)) z‖ ≤ B :=
      weighted_safe (V pij.1 pij.2) ht (hw_prod pij.1 pij.2) hδ
    choose BV hBV_pos hBV_safe using hV_ex
    let Bmax : ℝ := BW + ‖spin u‖ + ∑ pij : Fin n × Fin n, BV pij
    have hBmax_nonneg : 0 ≤ Bmax := by
      dsimp only [Bmax]
      have hsum_nn : 0 ≤ ∑ pij : Fin n × Fin n, BV pij :=
        Finset.sum_nonneg fun pij _ => (hBV_pos pij).le
      linarith only [hBW_pos, norm_nonneg (spin u), hsum_nn]
    let Bentry : ℝ := ‖(2 * k)⁻¹‖ * (‖k‖ + ‖σ‖ * Bmax)
    have hBentry_nn : 0 ≤ Bentry := by positivity
    refine ⟨M * ((Nat.factorial r : ℝ) * Bentry ^ r), fun z hz hsep => ?_⟩
    have hcl : clear p z := fun s => sub_ne_zero.mp (norm_pos_iff.mp (hδ.trans_le (hsep s)))
    rw [hG_clear z hcl]
    dsimp only [H]
    rw [norm_mul]
    refine mul_le_mul (hf_bdd z hz) ?_ (norm_nonneg _) hM_pos.le
    -- Bound each entry of `Mmat z` by `Bentry`.
    have hM_entry (i j : Fin n) : ‖Mmat z i j‖ ≤ Bentry := by
      have hC_le : ‖Cmat W V p u w z i j‖ ≤ Bmax := by
        by_cases hij : i = j
        · subst hij
          simp only [Cmat, Matrix.of_apply, ite_true]
          have hW' : ‖field W p z‖ ≤ BW := by
            have h := hW_safe z hz hsep
            simpa [weighted_one] using h
          have hsum_nn : 0 ≤ ∑ pij : Fin n × Fin n, BV pij :=
            Finset.sum_nonneg fun pij _ => (hBV_pos pij).le
          exact (norm_sub_le _ _).trans (by dsimp only [Bmax]; linarith only [hW', hsum_nn])
        · simp only [Cmat, Matrix.of_apply, ite_eq_right hij]
          have hV' : ‖weighted (V i j) p (fun s => w i s * conj (w j s)) z‖ ≤ BV (i, j) :=
            hBV_safe (i, j) z hz hsep
          have hle_sum : BV (i, j) ≤ ∑ pij : Fin n × Fin n, BV pij :=
            Finset.single_le_sum (fun pij _ => (hBV_pos pij).le) (Finset.mem_univ (i, j))
          dsimp only [Bmax]
          linarith only [hV', hle_sum, hBW_pos, norm_nonneg (spin u)]
      have h1_le : ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ≤ 1 := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      dsimp only [Mmat, Bentry]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg k) h1_le
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hC_le (norm_nonneg σ)
    rw [Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    have hperm_le (τ : Equiv.Perm (Fin r)) :
        ‖Equiv.Perm.sign τ • ∏ a : Fin r, ((Mmat z).submatrix row col) (τ a) a‖ ≤ Bentry ^ r := by
      have hsign : ‖(Equiv.Perm.sign τ : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      rw [Units.smul_def, zsmul_eq_mul, norm_mul, hsign, one_mul, norm_prod]
      calc (∏ a : Fin r, ‖Mmat z (row (τ a)) (col a)‖)
          ≤ ∏ _a : Fin r, Bentry := by
            gcongr with a
            exact hM_entry (row (τ a)) (col a)
        _ = Bentry ^ r := by simp
    calc (∑ τ : Equiv.Perm (Fin r),
            ‖Equiv.Perm.sign τ • ∏ a : Fin r, ((Mmat z).submatrix row col) (τ a) a‖)
        ≤ ∑ _τ : Equiv.Perm (Fin r), Bentry ^ r := Finset.sum_le_sum fun τ _ => hperm_le τ
      _ = (Nat.factorial r : ℝ) * Bentry ^ r := by
            simp [Fintype.card_perm, Fintype.card_fin]
  exact ⟨G, hG_diff, hstrip, hG_clear⟩

/-- Every minor `f(z) * det (A(z)_{E, F})` extends to an entire function bounded
on the horizontal strip `|z.im| ≤ 1`. -/
theorem minorA_entire_and_strip {n : ℕ} (W : Window) (V : Fin n → Fin n → Window)
    {p : I → ℝ} {u : ℝ} {w : Fin n → I → ℂ} {f : ℂ → ℂ}
    (hu : 0 < u) (ht : LineTB p) (hw : ∀ i s, ‖w i s‖ = 1)
    (hf : Solution p (fun z => field W p z - spin u) f)
    (hfb : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M)
    {r : ℕ} (row col : Fin r → Fin n) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C) ∧
      (∀ z, clear p z → G z = f z * ((Amat W V p u w z).submatrix row col).det) := by
  obtain ⟨G, hG, hstrip, hclear⟩ :=
    minor_signed_entire_and_strip W V hu ht hw hf hfb row col (-1)
  refine ⟨G, hG, hstrip, fun z hz => ?_⟩
  rw [hclear z hz]
  congr 2
  ext a b
  simp [Amat, sub_eq_add_neg]

/-- Every minor `f(z) * det ((I - A(z))_{E, F})` extends to an entire function
bounded on the horizontal strip `|z.im| ≤ 1`. -/
theorem minorIsubA_entire_and_strip {n : ℕ} (W : Window) (V : Fin n → Fin n → Window)
    {p : I → ℝ} {u : ℝ} {w : Fin n → I → ℂ} {f : ℂ → ℂ}
    (hu : 0 < u) (ht : LineTB p) (hw : ∀ i s, ‖w i s‖ = 1)
    (hf : Solution p (fun z => field W p z - spin u) f)
    (hfb : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.im| ≤ 2 → ‖f z‖ ≤ M)
    {r : ℕ} (row col : Fin r → Fin n) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ 1 → ‖G z‖ ≤ C) ∧
      (∀ z, clear p z → G z = f z * ((1 - Amat W V p u w z).submatrix row col).det) := by
  obtain ⟨G, hG, hstrip, hclear⟩ :=
    minor_signed_entire_and_strip W V hu ht hw hf hfb row col 1
  refine ⟨G, hG, hstrip, fun z hz => ?_⟩
  rw [hclear z hz]
  congr 2
  have hsp_ne : spin u ≠ 0 := by
    unfold spin
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero hpi) hu'
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Amat, smul_eq_mul, one_mul]
  field_simp [hsp_ne]
  ring

end HeightTransforms.Section2
