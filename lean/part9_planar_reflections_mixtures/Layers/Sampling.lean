-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Tactic
public import Layers.Shared

/-!
# Matrix sampling on selected sites

The sampling maps act on the whole selected set. Windows enter only on the
coefficient side of Bessel's inequality and in the finite trace computations.
No sampling isometry or positive density of the selected set is required.

* `entry_sector` and `selected_sector` give the matrix Bessel bounds before
  and after averaging and passage to open sets.
* `compression_pair`, `marked_three_disk` and `three_disk_limit` give the
  compressed trace comparison, the relative marks and the limiting inequality.
* `aggregate_sector` and `repeated_pair_limit` treat the partner sectors and
  second moment of §8.2.
* `selected_error` and `product_error_eq_on_gap` give the loss estimates of §8.3.

Sampling contractivity, scalar gap pairings and the analytic identifications
of finite and limiting diffractions enter as explicit hypotheses.
-/

@[expose] public section

noncomputable section

namespace Layers.Sampling

open scoped InnerProductSpace InnerProduct Matrix ComplexConjugate
open ContinuousLinearMap

section Bessel

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bessel for two possibly different frequency spaces with orthogonal sampled ranges. -/
theorem bessel_pair (A : E →L[ℂ] H) (B : F →L[ℂ] H)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ y, ‖B y‖ ≤ ‖y‖)
    (hAB : ∀ x y, ⟪A x, B y⟫_ℂ = 0) (z : H) :
    ‖(A†) z‖ ^ 2 + ‖(B†) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have h := sq_nonneg ‖z - (A ((A†) z) + B ((B†) z))‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_add_right, map_add,
    ← A.adjoint_inner_left, ← B.adjoint_inner_left,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq,
    norm_add_sq (𝕜 := ℂ), hAB, map_zero] at h
  linarith only [h, pow_le_pow_left₀ (norm_nonneg _) (hA ((A†) z)) 2,
    pow_le_pow_left₀ (norm_nonneg _) (hB ((B†) z)) 2]

theorem adjoint_sq_le (A : E →L[ℂ] H) (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (z : H) :
    ‖(A†) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (bessel_pair A (0 : E →L[ℂ] H) hA (by simp) (by simp) z)

end Bessel

/-- The two coordinates carried at each site. -/
abbrev Fiber := EuclideanSpace ℂ (Fin 2)
abbrev Mark := Matrix (Fin 2) (Fin 2) ℂ
abbrev Samples (P : Type*) := lp (fun _ : P => Fiber) 2

/-- Matrices acting on the two-dimensional fibre. -/
abbrev act := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

/-- Turn a row into a column without taking conjugates. -/
def rowVec (U : Mark) (i : Fin 2) : Fiber := WithLp.toLp 2 (U i)

/-- The adjoint of the transposed multiplier produces exactly the relative mark. -/
theorem transpose_adjoint_row (U V : Mark) (i : Fin 2) :
    act Vᵀᴴ (rowVec U i) = rowVec (U * Vᴴ) i := by
  ext j
  change (Vᵀᴴ *ᵥ U i) j = (U * Vᴴ) i j
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, mul_comm]

theorem act_adjoint (M : Mark) :
    (act M)† = act Mᴴ := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose]

theorem act_mul (U V : Mark) (x : Fiber) :
    act (U * V) x = act U (act V x) := by
  rw [map_mul]
  rfl

theorem act_one (x : Fiber) : act 1 x = x := by
  rw [map_one]
  rfl

/-- Cross inner products of the trace multipliers have the same relative order. -/
theorem mark_inner (U V : Mark) (x y : Fiber) :
    ⟪act Uᴴ x, act Vᴴ y⟫_ℂ =
      ⟪x, act (U * Vᴴ) y⟫_ℂ := by
  rw [← adjoint_inner_right, act_adjoint, Matrix.conjTranspose_conjTranspose,
    act_mul]

theorem act_norm {U : Mark} (h : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x : Fiber) :
    ‖act U x‖ = ‖x‖ := by
  have hu : Uᴴ * U = 1 := h.1
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right, act_adjoint,
    ← act_mul, hu, act_one, inner_self_eq_norm_sq]

section Window

variable {P : Type*}

/-- The pointwise unitary action on the entire site space. -/
def modulate (M : P → Mark) (h : ∀ p, M p ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Samples P →ₗᵢ[ℂ] Samples P where
  toFun x := ⟨fun p => act (M p) (x p),
    x.memℓp.mono' fun p => (act_norm (h p) (x p)).le⟩
  map_add' x y := by
    apply lp.ext
    funext p
    exact map_add (act (M p)) (x p) (y p)
  map_smul' c x := by
    apply lp.ext
    funext p
    exact map_smul (act (M p)) c (x p)
  norm_map' x := by
    apply le_antisymm
    · exact lp.norm_mono (by norm_num) fun p => (act_norm (h p) (x p)).le
    · exact lp.norm_mono (by norm_num) fun p => (act_norm (h p) (x p)).ge

/-- Transpose modulation on the second region, before restricting coefficients. -/
def transposeAction (V : P → Mark) (h : ∀ p, V p ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    Samples P →ₗᵢ[ℂ] Samples P :=
  modulate (fun p => (V p)ᵀ) fun p => Matrix.transpose_mem_unitaryGroup_iff.mpr (h p)

variable [DecidableEq P]

/-- Row coefficients on a finite window, extended by zero. -/
def window (s : Finset P) (U : P → Mark) (i : Fin 2) : Samples P :=
  ∑ p ∈ s, lp.single 2 p (rowVec (U p) i)

theorem window_apply (s : Finset P) (U : P → Mark) (i : Fin 2) (p : P) :
    window s U i p = if p ∈ s then rowVec (U p) i else 0 := by
  simp [window, Pi.single_apply]

theorem window_sq (s : Finset P) (U : P → Mark) (i : Fin 2) :
    ‖window s U i‖ ^ 2 = ∑ p ∈ s, ‖rowVec (U p) i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [show ⟪window s U i, window s U i⟫_ℂ = ∑ p ∈ s, ⟪window s U i,
      (lp.single 2 p (rowVec (U p) i) : Samples P)⟫_ℂ from inner_sum s _ _, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [lp.inner_single_right, window_apply, ite_eq_left hp, inner_self_eq_norm_sq]

theorem transposeAction_adjoint_window (s : Finset P) (U V : P → Mark)
    (hV : ∀ p, V p ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    ((transposeAction V hV).toContinuousLinearMap†) (window s U i) =
      window s (fun p => U p * (V p)ᴴ) i := by
  refine ext_inner_left ℂ fun x => ?_
  rw [adjoint_inner_right, window, window, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lp.inner_single_right, lp.inner_single_right]
  change ⟪act (V p)ᵀ (x p), rowVec (U p) i⟫_ℂ = _
  rw [← adjoint_inner_right, act_adjoint, transpose_adjoint_row]

end Window

section Diffraction

/-- Normalized Hilbert–Schmidt square at one site. -/
def weight (M : Mark) : ℝ := (M * Mᴴ).trace.re / 2

theorem sum_row_sq (M : Mark) : ∑ i, ‖rowVec M i‖ ^ 2 = 2 * weight M := by
  have h : ((∑ i, ‖rowVec M i‖ ^ 2 : ℝ) : ℂ) = (M * Mᴴ).trace := by
    simp only [EuclideanSpace.norm_sq_eq, rowVec,
      Complex.ofReal_sum, Complex.ofReal_pow, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  rw [weight, ← h, Complex.ofReal_re]
  ring

theorem weight_unitary {M : Mark} (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    weight M = 1 := by
  have h : M * Mᴴ = 1 := hM.2
  simp [weight, h, Matrix.trace_one]

variable {P E F : Type*} [DecidableEq P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem sum_window_sq (s : Finset P) (U : P → Mark) :
    ∑ i, ‖window s U i‖ ^ 2 = 2 * ∑ p ∈ s, weight (U p) := by
  simp_rw [window_sq]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => sum_row_sq (U p)

/-- The sampling adjoint includes the factor 1 / √u. In the selected disk
normalization the remaining denominator is 2 u Zₙ = 2 #s. -/
def mass (A : E →L[ℂ] Samples P) (s : Finset P) (U : P → Mark) : ℝ :=
  (∑ i, ‖(A†) (window s U i)‖ ^ 2) / (2 * s.card)

/-- Half-disk estimate for arbitrary coefficients, including error marks. -/
theorem mass_le (A : E →L[ℂ] Samples P) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (s : Finset P) (U : P → Mark) :
    mass A s U ≤ (∑ p ∈ s, weight (U p)) / s.card := by
  unfold mass
  calc
    _ ≤ (∑ i, ‖window s U i‖ ^ 2) / (2 * s.card) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => adjoint_sq_le A hA _)
        (by positivity)
    _ = _ := by rw [sum_window_sq, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem half_disk (A : E →L[ℂ] Samples P) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    (s : Finset P) (U : P → Mark) (hU : ∀ p ∈ s, U p ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    mass A s U ≤ 1 := by
  refine (mass_le A hA s U).trans ?_
  rw [Finset.sum_congr rfl (fun p hp => weight_unitary (hU p hp))]
  simpa using div_self_le_one (s.card : ℝ)

/-- §3 and §8.3. Orthogonality is required on the full selected set.
It suffices that the input mark be unitary in the coefficient window. -/
theorem sector (A : E →L[ℂ] Samples P) (B : F →L[ℂ] Samples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ y, ‖B y‖ ≤ ‖y‖)
    (s : Finset P) (U V : P → Mark)
    (hU : ∀ p ∈ s, U p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ p, V p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hgap : ∀ x y, ⟪A x, transposeAction V hV (B y)⟫_ℂ = 0) :
    mass A s U + mass B s (fun p => U p * (V p)ᴴ) ≤ 1 := by
  let C := (transposeAction V hV).toContinuousLinearMap ∘L B
  have hc (y : F) : ‖C y‖ ≤ ‖y‖ := by
    change ‖transposeAction V hV (B y)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact hB y
  have hb (i : Fin 2) := bessel_pair A C hA hc hgap (window s U i)
  simp only [C, adjoint_comp, comp_apply, transposeAction_adjoint_window] at hb
  unfold mass
  rw [← add_div, ← Finset.sum_add_distrib]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hb i))
    (by positivity : (0 : ℝ) ≤ 2 * s.card)).trans ?_
  rw [sum_window_sq, Finset.sum_congr rfl (fun p hp => weight_unitary (hU p hp))]
  simpa using div_self_le_one (2 * (s.card : ℝ))

/-- Pointwise averaged error bounds pass to the same average of the half-disk
masses. The choice set can in particular be the eight independent sign choices. -/
theorem average_error {C : Type*} [Fintype C] [Nonempty C]
    (A : E →L[ℂ] Samples P) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    {s : Finset P} (hs : s.Nonempty) (D : C → P → Mark) {ε : ℝ}
    (h : ∀ p ∈ s, (∑ c, weight (D c p)) / Fintype.card C ≤ ε) :
    (∑ c, mass A s (D c)) / Fintype.card C ≤ ε := by
  have hc : 0 < (Fintype.card C : ℝ) := by positivity
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  refine (div_le_iff₀ hc).2 ((Finset.sum_le_sum (fun c _ => mass_le A hA s (D c))).trans ?_)
  rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ hn]
  refine (Finset.sum_le_sum fun p hp => (div_le_iff₀ hc).1 (h p hp)).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)

end Diffraction

open scoped ComplexOrder

section Compression

variable {ι κ : Type*}

theorem PositiveContraction.compress [DecidableEq ι] [DecidableEq κ]
    {T : Matrix ι ι ℂ} (hT : PositiveContraction T) (e : κ ↪ ι) :
    PositiveContraction (T.submatrix e e) := by
  refine ⟨hT.pos.submatrix _, ?_⟩
  simpa only [Matrix.submatrix_sub, Pi.sub_apply, Matrix.submatrix_one_embedding] using
    hT.compl.submatrix e

theorem PositiveContraction.complement [DecidableEq ι] {T : Matrix ι ι ℂ}
    (hT : PositiveContraction T) : PositiveContraction (1 - T) :=
  ⟨hT.compl, by simpa using hT.pos⟩

variable [Fintype ι]

/-- Use d = Zₙ for scalar entries and d = 2 Zₙ for two-component samples. -/
def tau (d : ℝ) (T : Matrix ι ι ℂ) : ℝ := T.trace.re / d

theorem tau_add (d : ℝ) (A B : Matrix ι ι ℂ) :
    tau d (A + B) = tau d A + tau d B := by
  simp only [tau, Matrix.trace_add, Complex.add_re, add_div]

theorem tau_sub (d : ℝ) (A B : Matrix ι ι ℂ) :
    tau d (A - B) = tau d A - tau d B := by
  simp only [tau, Matrix.trace_sub, Complex.sub_re, sub_div]

theorem tau_nonneg {d : ℝ} (hd : 0 ≤ d) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ tau d A :=
  div_nonneg (Complex.nonneg_iff.mp hA.trace_nonneg).1 hd

open scoped MatrixOrder in
/-- No commutativity assumption on the two positive factors. -/
theorem tau_mul_nonneg {d : ℝ} (hd : 0 ≤ d) {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ tau d (A * B) := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose] at hX
  rw [hX, tau, ← Matrix.trace_mul_cycle X B Xᴴ]
  exact tau_nonneg hd (hB.mul_mul_conjTranspose_same X)

open scoped Matrix.Norms.Frobenius in
theorem tau_mul_self_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (d : ℝ) :
    tau d (A * A) = ‖A‖ ^ 2 / d := by
  have h := Matrix.frobenius_norm_sq_eq_trace A
  rw [hA.eq] at h
  change (‖A‖ : ℂ) ^ 2 = (A * A).trace at h
  rw [tau, ← h, ← Complex.ofReal_pow, Complex.ofReal_re]

open scoped Matrix.Norms.Frobenius in
/-- Finite Hilbert–Schmidt Cauchy–Schwarz, with the same denominator in every trace. -/
theorem tau_cauchy (d : ℝ) {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    tau d (A * B) ^ 2 ≤ tau d (A * A) * tau d (B * B) := by
  rw [tau_mul_self_eq hA, tau_mul_self_eq hB, tau, div_pow, div_mul_div_comm, ← mul_pow, sq d]
  exact div_le_div_of_nonneg_right
    (sq_le_sq' ((abs_le.mp ((Complex.abs_re_le_norm _).trans
      (Matrix.norm_trace_mul_le_frobenius_norm A B))).1)
      ((Complex.re_le_norm _).trans (Matrix.norm_trace_mul_le_frobenius_norm A B)))
    (mul_self_nonneg d)

variable [DecidableEq ι]

theorem tau_one (d : ℝ) :
    tau d (1 : Matrix ι ι ℂ) = Fintype.card ι / d := by
  simp [tau, Matrix.trace_one]

/-- The complementary trace comparison for two compressed operators. -/
theorem complementary_trace {d : ℝ} (hd : 0 ≤ d) {A B : Matrix ι ι ℂ}
    (hA : (1 - A).PosSemidef) (hB : (1 - B).PosSemidef) :
    tau d A + tau d B - tau d (A * B) ≤ tau d (1 : Matrix ι ι ℂ) := by
  have h := tau_mul_nonneg hd hA hB
  rw [sub_mul, one_mul, mul_sub, mul_one, tau_sub, tau_sub, tau_sub] at h
  linarith only [h]

/-- Three-disk comparison before the mixed traces are identified with overlaps.
Orthogonality can give contractivity of A + B before compression. The two
product traces here need not vanish on any individual window. -/
theorem three_disk_trace {d : ℝ} (hd : 0 ≤ d) {A B C : Matrix ι ι ℂ}
    (hAB : (1 - (A + B)).PosSemidef) (hC : (1 - C).PosSemidef) :
    tau d A + tau d B + tau d C - tau d (A * C) - tau d (B * C) ≤
      tau d (1 : Matrix ι ι ℂ) := by
  have h := complementary_trace hd hAB hC
  rw [tau_add, add_mul, tau_add, ← sub_sub] at h
  exact h

/-- §8.2. The ordinary disk operator need only be a positive contraction. -/
theorem tau_sq_le {d : ℝ} (hd : 0 ≤ d) {T : Matrix ι ι ℂ} (hT : PositiveContraction T) :
    tau d (T * T) ≤ tau d T := by
  have h := tau_mul_nonneg hd hT.pos hT.compl
  rw [mul_sub, mul_one, tau_sub] at h
  exact sub_nonneg.mp h

theorem tau_complement_sq_le {d : ℝ} (hd : 0 ≤ d) {T : Matrix ι ι ℂ}
    (hT : PositiveContraction T) :
    tau d ((1 - T) * (1 - T)) ≤ tau d (1 : Matrix ι ι ℂ) - tau d T := by
  rw [← tau_sub]
  exact tau_sq_le hd hT.complement

/-- Keep the mixed trace until the gap argument in the limit. -/
theorem second_moment {d : ℝ} (hd : 0 ≤ d) {T U : Matrix ι ι ℂ}
    (hT : PositiveContraction T) (hU : U.IsHermitian) :
    (tau d U - tau d (T * U)) ^ 2 ≤
      (tau d (1 : Matrix ι ι ℂ) - tau d T) * tau d (U * U) := by
  have h := tau_cauchy d hT.compl.isHermitian hU
  rw [sub_mul, one_mul, tau_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_right (tau_complement_sq_le hd hT)
    (by rw [tau_mul_self_eq hU]; exact div_nonneg (sq_nonneg _) hd))

end Compression

section MarkedKernel

open scoped Kronecker

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- Scalar kernel on each coordinate, conjugated by the sitewise adjoint mark. -/
def marked (K : Matrix P P ℂ) (M : P → Mark) : Matrix (Fin 2 × P) (Fin 2 × P) ℂ :=
  (Matrix.blockDiagonal M)ᴴ * ((1 : Mark) ⊗ₖ K) * Matrix.blockDiagonal M

theorem marked_apply (K : Matrix P P ℂ) (M : P → Mark) (p q : P) (i j : Fin 2) :
    marked K M (i, p) (j, q) = K p q * ((M p)ᴴ * M q) i j := by
  have h (k : Fin 2) (r : P) :
      ((Matrix.blockDiagonal M)ᴴ * ((1 : Mark) ⊗ₖ K)) (i, p) (k, r) =
        (M p)ᴴ i k * K p r := by
    fin_cases k <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply',
        Matrix.one_apply, ite_mul]
  unfold marked
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [h]
  simp [Matrix.blockDiagonal_apply']
  ring

theorem marked_contraction {K : Matrix P P ℂ} (hK : PositiveContraction K)
    {M : P → Mark} (hM : ∀ p, M p ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    PositiveContraction (marked K M) := by
  have hI : (1 : Mark).PosSemidef := Matrix.PosSemidef.one
  refine ⟨(hI.kronecker hK.pos).conjTranspose_mul_mul_same _, ?_⟩
  have h := (hI.kronecker hK.compl).conjTranspose_mul_mul_same (Matrix.blockDiagonal M)
  have hk : (1 : Mark) ⊗ₖ (1 - K) = 1 - (1 : Mark) ⊗ₖ K := by
    rw [eq_sub_iff_add_eq, ← Matrix.kronecker_add, sub_add_cancel, Matrix.one_kronecker_one]
  have hu : (Matrix.blockDiagonal M)ᴴ * Matrix.blockDiagonal M = 1 := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    exact (congrArg Matrix.blockDiagonal
      (show (fun p => (M p)ᴴ * M p) = 1 from funext fun p => (hM p).1)).trans
      Matrix.blockDiagonal_one
  rw [hk, mul_sub, mul_one, sub_mul, hu] at h
  exact h

/-- The diagonal trace is unchanged after dividing also by the fibre dimension. -/
theorem tau_marked (d : ℝ) (K : Matrix P P ℂ) {M : P → Mark}
    (hM : ∀ p, M p ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    tau (2 * d) (marked K M) = tau d K := by
  have hu : Matrix.blockDiagonal M * (Matrix.blockDiagonal M)ᴴ = 1 := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    exact (congrArg Matrix.blockDiagonal
      (show (fun p => M p * (M p)ᴴ) = 1 from funext fun p => (hM p).2)).trans
      Matrix.blockDiagonal_one
  rw [tau, marked, Matrix.trace_mul_cycle, hu, one_mul, Matrix.trace_kronecker,
    Matrix.trace_one, Fintype.card_fin, tau]
  norm_num [Complex.mul_re, mul_div_mul_left]

/-- The normalized pair coefficient is the sum of four scalar entry products
divided by two. -/
def pairWeight (X Y : Mark) : ℂ := (X * Yᴴ).trace / 2

theorem pairWeight_entries (X Y : Mark) :
    pairWeight X Y = (∑ i, ∑ j, X i j * conj (Y i j)) / 2 := by
  simp only [pairWeight, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def]

theorem pairWeight_adjoint (X Y : Mark) : pairWeight Xᴴ Yᴴ = pairWeight Y X := by
  rw [pairWeight, pairWeight, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- Multiplying the two blocks in the trace gives the relative mark at q
against the relative mark at p. -/
theorem block_trace (X Y Z W : Mark) :
    ((Xᴴ * Y) * (Zᴴ * W)).trace = 2 * pairWeight (Y * Zᴴ) (X * Wᴴ) := by
  rw [pairWeight, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.trace_mul_comm Xᴴ]
  simp only [Matrix.mul_assoc]

/-- Exact pair expansion with no restriction on the signs of the scalar kernels. -/
theorem trace_marked_mul (K L : Matrix P P ℂ) (M N : P → Mark) :
    (marked K M * marked L N).trace =
      2 * ∑ p, ∑ q, K p q * L q p * pairWeight (M q * (N q)ᴴ) (M p * (N p)ᴴ) := by
  rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_comm (γ := Fin 2) (α := P)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_left_comm, ← block_trace, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [marked_apply, marked_apply]; ring

end MarkedKernel

section Entrywise

variable {P : Type*}

/-- The individual scalar pairings needed from the entrywise gap of V.
The sum is over all selected positions, including positions outside the window. -/
theorem orthogonal_of_entries (V : P → Mark)
    (hV : ∀ p, V p ∈ Matrix.unitaryGroup (Fin 2) ℂ) (x y : Samples P)
    (h : ∀ i j : Fin 2, HasSum (fun p => V p j i * y p j * conj (x p i)) 0) :
    ⟪x, transposeAction V hV y⟫_ℂ = 0 := by
  refine (lp.hasSum_inner (𝕜 := ℂ) x (transposeAction V hV y)).unique ?_
  have e (p : P) : ⟪x p, transposeAction V hV y p⟫_ℂ =
      ∑ i, ∑ j, V p j i * y p j * conj (x p i) := by
    change ⟪x p, act (V p)ᵀ (y p)⟫_ℂ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply]
    change ((V p)ᵀ *ᵥ (y p).ofLp) i * conj (x p i) = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rfl
  simp_rw [e]
  have hh : HasSum (fun p => ∑ i, ∑ j, V p j i * y p j * conj (x p i))
      (∑ _i : Fin 2, ∑ _j : Fin 2, (0 : ℂ)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => h i j
  simpa only [Finset.sum_const_zero] using hh

end Entrywise

section Gram

variable {ι E F H : Type*} [DecidableEq ι] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Compression of A A* to a finite orthonormal family in the output space. -/
def compression (A : E →L[ℂ] H) (v : ι → H) : Matrix ι ι ℂ :=
  Matrix.gram ℂ ((A†) ∘ v)

/-- For contractions `A` and `B` with orthogonal ranges, the compressions of
`A A*` and `B B*` to the same finite orthonormal family sum to a positive
contraction, even if the compressed ranges overlap. -/
theorem compression_pair (A : E →L[ℂ] H) (B : F →L[ℂ] H)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ y, ‖B y‖ ≤ ‖y‖)
    (hAB : ∀ x y, ⟪A x, B y⟫_ℂ = 0)
    {v : ι → H} (hv : Orthonormal ℂ v) :
    PositiveContraction (compression A v + compression B v) := by
  unfold compression
  have hp := (Matrix.posSemidef_gram ℂ ((A†) ∘ v)).add
    (Matrix.posSemidef_gram ℂ ((B†) ∘ v))
  refine ⟨hp, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub hp.isHermitian) fun x => ?_⟩
  rw [← Matrix.gram_eq_one_iff_orthonormal.mpr hv]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    Matrix.star_dotProduct_gram_mulVec, Function.comp_apply, ← map_smul, ← map_sum,
    inner_self_eq_norm_sq_to_K, sub_nonneg]
  norm_cast
  exact bessel_pair A B hA hB hAB _

theorem compression_contraction (A : E →L[ℂ] H) (hA : ∀ x, ‖A x‖ ≤ ‖x‖)
    {v : ι → H} (hv : Orthonormal ℂ v) : PositiveContraction (compression A v) := by
  have hz : compression (0 : E →L[ℂ] H) v = 0 := by
    ext i j
    simp [compression, Matrix.gram_apply]
  simpa only [hz, add_zero] using
    compression_pair A (0 : E →L[ℂ] H) hA (by simp) (by simp) hv

end Gram

section Overlap

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- The finite analogue of the overlap integral for the relative mark R. -/
def overlap (d : ℝ) (K L : Matrix P P ℂ) (R : P → Mark) : ℝ :=
  (∑ p, ∑ q, K p q * L q p * pairWeight (R q) (R p)).re / d

theorem tau_marked_mul (d : ℝ) (K L : Matrix P P ℂ) (M N : P → Mark) :
    tau (2 * d) (marked K M * marked L N) =
      overlap d K L (fun p => M p * (N p)ᴴ) := by
  rw [tau, trace_marked_mul, overlap]
  norm_num [Complex.mul_re, mul_div_mul_left]

/-- The full finite three-disk inequality in scalar trace and relative-mark
notation. The second overlap is the sole remaining one if the first vanishes. -/
theorem marked_three_disk {d : ℝ} (hd : 0 ≤ d)
    {K L J : Matrix P P ℂ} {M N R : P → Mark}
    (hM : ∀ p, M p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hN : ∀ p, N p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hR : ∀ p, R p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hKL : PositiveContraction (marked K M + marked L N)) (hJ : PositiveContraction J) :
    tau d K + tau d L + tau d J - overlap d K J (fun p => M p * (R p)ᴴ)
      - overlap d L J (fun p => N p * (R p)ᴴ) ≤ tau d (1 : Matrix P P ℂ) := by
  have h := three_disk_trace (by positivity : 0 ≤ 2 * d) hKL.compl
    (marked_contraction hJ hR).compl
  rw [tau_marked _ _ hM, tau_marked _ _ hN, tau_marked _ _ hR, tau_marked_mul,
    tau_marked_mul, tau_one, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  rwa [tau_one]

end Overlap

section RepeatedPair

variable {ι : Type*} [Fintype ι]

/-- Entrywise expansion for the second moment of a Hermitian kernel. -/
theorem tau_square_entries (d : ℝ) {T : Matrix ι ι ℂ} (hT : T.IsHermitian) :
    tau d (T * T) = (∑ p, ∑ q, ‖T p q‖ ^ 2) / d := by
  have h : ((∑ p, ∑ q, ‖T p q‖ ^ 2 : ℝ) : ℂ) = (T * Tᴴ).trace := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  rw [hT.eq] at h
  rw [tau, ← h, Complex.ofReal_re]

/-- The correction Z is the pair contribution of the difference marks,
including the squared kernel factor. Its individual entries may have either sign. -/
theorem aggregate_square_entries {d : ℝ} (hd : 0 ≤ d) {T U : Matrix ι ι ℂ}
    (hT : T.IsHermitian) (hU : U.IsHermitian) (Z : ι → ι → ℝ)
    (hentry : ∀ p q, ‖U p q‖ ^ 2 ≤ 2 * ‖T p q‖ ^ 2 + 2 * Z p q) :
    tau d (U * U) ≤ 2 * tau d (T * T) + 2 * ((∑ p, ∑ q, Z p q) / d) := by
  rw [tau_square_entries d hU, tau_square_entries d hT,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum fun q _ => hentry p q) hd

variable [DecidableEq ι]

theorem aggregate_square_le {d : ℝ} (hd : 0 ≤ d) {T U : Matrix ι ι ℂ}
    (hT : PositiveContraction T) {z : ℝ}
    (h : tau d (U * U) ≤ 2 * tau d (T * T) + 2 * z) :
    tau d (U * U) ≤ 2 * tau d T + 2 * z := by
  refine h.trans ?_
  gcongr
  exact tau_sq_le hd hT

/-- Combine the two estimates before taking any limits. -/
theorem repeated_pair_bound {d : ℝ} (hd : 0 ≤ d) {R T U : Matrix ι ι ℂ}
    (hR : PositiveContraction R) (hT : PositiveContraction T)
    (hU : U.IsHermitian) {z : ℝ}
    (hu : tau d (U * U) ≤ 2 * tau d (T * T) + 2 * z) :
    (tau d U - tau d (R * U)) ^ 2 ≤
      (tau d (1 : Matrix ι ι ℂ) - tau d R) * (2 * tau d T + 2 * z) := by
  have hn := tau_nonneg hd hR.compl
  rw [tau_sub] at hn
  exact (second_moment hd hR hU).trans
    (mul_le_mul_of_nonneg_left (aggregate_square_le hd hT hu) hn)

end RepeatedPair

section Limits

open Filter Topology

variable {β : Type*} {l : Filter β} [l.NeBot]
  {ι : β → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

theorem limsup_tau_sq_le (T : ∀ n, Matrix (ι n) (ι n) ℂ) (d : β → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hT : ∀ n, PositiveContraction (T n)) {m : ℝ}
    (ht : Tendsto (fun n => tau (d n) (T n)) l (𝓝 m)) :
    limsup (fun n => tau (d n) (T n * T n)) l ≤ m := by
  refine (limsup_le_limsup (Eventually.of_forall fun n => tau_sq_le (hd n) (hT n))
    (isCoboundedUnder_le_of_le l (x := 0) ?_) ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  intro n
  rw [tau_mul_self_eq (hT n).pos.isHermitian]
  exact div_nonneg (sq_nonneg _) (hd n)

theorem limsup_tau_complement_sq_le (T : ∀ n, Matrix (ι n) (ι n) ℂ) (d : β → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hT : ∀ n, PositiveContraction (T n)) {u a : ℝ}
    (hi : Tendsto (fun n => tau (d n) (1 : Matrix (ι n) (ι n) ℂ)) l (𝓝 u))
    (ht : Tendsto (fun n => tau (d n) (T n)) l (𝓝 a)) :
    limsup (fun n => tau (d n) ((1 - T n) * (1 - T n))) l ≤ u - a := by
  refine limsup_tau_sq_le (fun n => 1 - T n) d hd (fun n => (hT n).complement) ?_
  simp only [tau_sub]
  exact hi.sub ht

theorem limsup_aggregate_square_le (T U : ∀ n, Matrix (ι n) (ι n) ℂ) (d z : β → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hT : ∀ n, PositiveContraction (T n))
    (hU : ∀ n, (U n).IsHermitian) {m b : ℝ}
    (hupper : ∀ n, tau (d n) (U n * U n) ≤ 2 * tau (d n) (T n * T n) + 2 * z n)
    (ht : Tendsto (fun n => tau (d n) (T n)) l (𝓝 m)) (hz : Tendsto z l (𝓝 b)) :
    limsup (fun n => tau (d n) (U n * U n)) l ≤ 2 * m + 2 * b := by
  have h := (ht.const_mul 2).add (hz.const_mul 2)
  refine (limsup_le_limsup
    (Eventually.of_forall fun n => aggregate_square_le (hd n) (hT n) (hupper n))
    (isCoboundedUnder_le_of_le l (x := 0) ?_) h.isBoundedUnder_le).trans_eq h.limsup_eq
  intro n
  rw [tau_mul_self_eq (hU n)]
  exact div_nonneg (sq_nonneg _) (hd n)

/-- §8.2, corresponding to Z IV (3). R and T are the half disk and the smaller
disk. The filter can encode successive limits. No convergence of either
unweighted second moment is assumed. -/
theorem repeated_pair_limit
    (R T U : ∀ n, Matrix (ι n) (ι n) ℂ) (d z : β → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hR : ∀ n, PositiveContraction (R n))
    (hT : ∀ n, PositiveContraction (T n)) (hU : ∀ n, (U n).IsHermitian)
    (hupper : ∀ n, tau (d n) (U n * U n) ≤ 2 * tau (d n) (T n * T n) + 2 * z n)
    {u a m b : ℝ} (ha : a < u)
    (hi : Tendsto (fun n => tau (d n) (1 : Matrix (ι n) (ι n) ℂ)) l (𝓝 u))
    (hr : Tendsto (fun n => tau (d n) (R n)) l (𝓝 a))
    (ht : Tendsto (fun n => tau (d n) (T n)) l (𝓝 m))
    (hu : Tendsto (fun n => tau (d n) (U n)) l (𝓝 (2 * m)))
    (hmix : Tendsto (fun n => tau (d n) (R n * U n)) l (𝓝 0))
    (hz : Tendsto z l (𝓝 b)) :
    2 * m ^ 2 / (u - a) - m ≤ b := by
  have h := le_of_tendsto_of_tendsto' ((hu.sub hmix).pow 2)
    ((hi.sub hr).mul ((ht.const_mul 2).add (hz.const_mul 2)))
    (fun n => repeated_pair_bound (hd n) (hR n) (hT n) (hU n) (hupper n))
  rw [sub_le_iff_le_add, div_le_iff₀ (sub_pos.mpr ha)]
  linarith only [h]

/-- Passage of the finite three-disk comparison to limiting scalar data.
Taking x = 0 recovers the version with only one overlap. -/
theorem three_disk_limit
    (A B C : ∀ n, Matrix (ι n) (ι n) ℂ) (d : β → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hAB : ∀ n, PositiveContraction (A n + B n))
    (hC : ∀ n, PositiveContraction (C n)) {u a b c x y : ℝ}
    (hi : Tendsto (fun n => tau (d n) (1 : Matrix (ι n) (ι n) ℂ)) l (𝓝 u))
    (ha : Tendsto (fun n => tau (d n) (A n)) l (𝓝 a))
    (hb : Tendsto (fun n => tau (d n) (B n)) l (𝓝 b))
    (hc : Tendsto (fun n => tau (d n) (C n)) l (𝓝 c))
    (hx : Tendsto (fun n => tau (d n) (A n * C n)) l (𝓝 x))
    (hy : Tendsto (fun n => tau (d n) (B n * C n)) l (𝓝 y)) :
    a + b + c - x - y ≤ u :=
  le_of_tendsto_of_tendsto' ((((ha.add hb).add hc).sub hx).sub hy) hi
    fun n => three_disk_trace (hd n) (hAB n).compl (hC n).compl

end Limits

section Partners

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L P : Type*}

omit [CompleteSpace H] in
theorem orthogonal_sum_sq (t : Finset L) (x : L → H)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪x i, x j⟫_ℂ = 0) :
    ‖∑ i ∈ t, x i‖ ^ 2 = ∑ i ∈ t, ‖x i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi (fun j hj hji => h i hi j hj hji.symm),
    inner_self_eq_norm_sq]

/-- One ordinary region and all partner sectors for a fixed directed label.
Disjointness of partner supports can be used to supply hBB. -/
theorem bessel_partners (A : E →L[ℂ] H) (B : L → F →L[ℂ] H) (t : Finset L)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ i ∈ t, ∀ y, ‖B i y‖ ≤ ‖y‖)
    (hAB : ∀ i ∈ t, ∀ x y, ⟪A x, B i y⟫_ℂ = 0)
    (hBB : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ x y, ⟪B i x, B j y⟫_ℂ = 0) (z : H) :
    ‖(A†) z‖ ^ 2 + (∑ i ∈ t, ‖((B i)†) z‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  let v (i : L) := B i (((B i)†) z)
  have hp := orthogonal_sum_sq t v fun i hi j hj hij => hBB i hi j hj hij _ _
  have hq : ⟪A ((A†) z), ∑ i ∈ t, v i⟫_ℂ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i hi => hAB i hi _ _
  have he : RCLike.re ⟪z, ∑ i ∈ t, v i⟫_ℂ = ∑ i ∈ t, ‖((B i)†) z‖ ^ 2 := by
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold v
    rw [← adjoint_inner_left, inner_self_eq_norm_sq]
  have hb : (∑ i ∈ t, ‖v i‖ ^ 2) ≤ ∑ i ∈ t, ‖((B i)†) z‖ ^ 2 :=
    Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hB i hi _) 2
  have h := sq_nonneg ‖z - (A ((A†) z) + ∑ i ∈ t, v i)‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_add_right, map_add, he, ← A.adjoint_inner_left,
    inner_self_eq_norm_sq, norm_add_sq (𝕜 := ℂ), hq, map_zero, hp] at h
  linarith only [h, hb, pow_le_pow_left₀ (norm_nonneg _) (hA ((A†) z)) 2]

omit [CompleteSpace H] in
/-- Four unit-modulus occurrences per site give the total coefficient budget.
The index a can equally well be an ordered pair of labels. -/
theorem fourfold_energy (s : Finset P) (labels : Finset L)
    {v : P → H} (hv : Orthonormal ℂ v) (m : L → P → ℂ)
    (hfour : ∀ p ∈ s, ∑ a ∈ labels, ‖m a p‖ ^ 2 = 4) :
    ∑ a ∈ labels, ‖∑ p ∈ s, m a p • v p‖ ^ 2 = 4 * (s.card : ℝ) := by
  have h (a : L) : ‖∑ p ∈ s, m a p • v p‖ ^ 2 = ∑ p ∈ s, ‖m a p‖ ^ 2 := by
    apply Complex.ofReal_injective
    have he (x : H) : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
    rw [Complex.ofReal_pow, ← he, hv.inner_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.sum_congr rfl hfour]
  simp [mul_comm]

/-- §8.2. Each ordinary term occurs once per label and each sector term
once per ordered partner pair. The adjoints already include 1 / √u. -/
theorem aggregate_sector (labels : Finset L) (partners : L → Finset L)
    (A : E →L[ℂ] H) (B : L → F →L[ℂ] H)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ i, ∀ y, ‖B i y‖ ≤ ‖y‖)
    (hAB : ∀ i, ∀ x y, ⟪A x, B i y⟫_ℂ = 0)
    (hBB : ∀ a ∈ labels, ∀ i ∈ partners a, ∀ j ∈ partners a, i ≠ j →
      ∀ x y, ⟪B i x, B j y⟫_ℂ = 0)
    (z : L → H) {u Z : ℝ} (hu : 0 ≤ u) (hZ : 0 ≤ Z)
    (hfour : ∑ a ∈ labels, ‖z a‖ ^ 2 ≤ 4 * u * Z) :
    (∑ a ∈ labels, ‖(A†) (z a)‖ ^ 2) / (4 * u * Z) +
      (∑ a ∈ labels, ∑ b ∈ partners a, ‖((B b)†) (z a)‖ ^ 2) / (4 * u * Z) ≤ 1 := by
  rw [← add_div, ← Finset.sum_add_distrib]
  refine (div_le_div_of_nonneg_right (le_trans ?_ hfour)
    (by positivity : 0 ≤ 4 * u * Z)).trans (div_self_le_one _)
  exact Finset.sum_le_sum fun a ha =>
    bessel_partners A B (partners a) hA (fun i _ => hB i) (fun i _ => hAB i)
      (hBB a ha) (z a)

end Partners

section Vague

open Filter Topology MeasureTheory Set
open scoped ENNReal

variable {X β : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {l : Filter β} [l.NeBot] {μ ν : Measure X} {E F : Set X}

/-- Vague convergence stated directly in terms of real compactly supported tests. -/
def VagueLimit (l : Filter β) (m : β → Measure X) (μ : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun n => ∫ x, f x ∂m n) l (𝓝 (∫ x, f x ∂μ))

private theorem open_add_bound [Measure.Regular μ] (hE : IsOpen E) {z w : ℝ≥0∞}
    (h : ∀ K ⊆ E, IsCompact K → μ K + z ≤ w) : μ E + z ≤ w := by
  let I := {K : Set X // K ⊆ E ∧ IsCompact K}
  have : Nonempty I := ⟨⟨∅, empty_subset E, isCompact_empty⟩⟩
  have he : μ E = ⨆ K : I, μ K.val := by
    apply le_antisymm
    · rw [hE.measure_eq_iSup_isCompact μ]
      exact iSup_le fun K => iSup_le fun hk => iSup_le fun hkc =>
        le_iSup (fun K : I => μ K.val) ⟨K, hk, hkc⟩
    · exact iSup_le fun K => measure_mono K.property.1
  rw [he, ENNReal.iSup_add]
  exact iSup_le fun K => h _ K.property.1 K.property.2

variable [BorelSpace X] [LocallyCompactSpace X] [RegularSpace X]
  [Measure.Regular μ] [Measure.Regular ν]

/-- Open-set passage for the two sector diffractions along one common filter.
Both limit measures are assumed regular. On the plane, local finiteness
of the limits suffices for regularity. -/
theorem sector_vague_limit {m n : β → Measure X}
    (hm : VagueLimit l m μ) (hn : VagueLimit l n ν)
    (hE : IsOpen E) (hF : IsOpen F) {c : ℝ≥0∞}
    (h : ∀ᶠ i in l, m i E + n i F ≤ c) : μ E + ν F ≤ c := by
  refine open_add_bound hE fun K hk hkc => ?_
  rw [add_comm]
  refine open_add_bound hF fun L hl hlc => ?_
  rw [add_comm]
  obtain ⟨f, hfK, hfE, hfc, hfr⟩ := exists_continuous_one_zero_of_isCompact
    hkc hE.isClosed_compl (disjoint_compl_right_iff_subset.mpr hk)
  obtain ⟨g, hgL, hgF, hgc, hgr⟩ := exists_continuous_one_zero_of_isCompact
    hlc hF.isClosed_compl (disjoint_compl_right_iff_subset.mpr hl)
  have hf : μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) :=
    (f.continuous.integrable_of_hasCompactSupport hfc).measure_le_integral
      (Eventually.of_forall fun x => (hfr x).1) (fun _ hx => (hfK hx).ge)
  have hg : ν L ≤ ENNReal.ofReal (∫ x, g x ∂ν) :=
    (g.continuous.integrable_of_hasCompactSupport hgc).measure_le_integral
      (Eventually.of_forall fun x => (hgr x).1) (fun _ hx => (hgL hx).ge)
  refine (add_le_add hf hg).trans (le_of_tendsto
    ((ENNReal.tendsto_ofReal (hm f f.continuous hfc)).add
      (ENNReal.tendsto_ofReal (hn g g.continuous hgc))) ?_)
  filter_upwards [h] with i hi
  exact (add_le_add
    (integral_le_measure (fun x _ => (hfr x).2) (fun _ hx => (hfE hx).le))
    (integral_le_measure (fun x _ => (hgr x).2) (fun _ hx => (hgF hx).le))).trans hi

end Vague

section ScalarSampling

/-- Scalar and two-coordinate sampling on the same, possibly infinite, set. -/
abbrev ScalarSamples (P : Type*) := lp (fun _ : P => ℂ) 2
abbrev Two (E : Type*) := PiLp 2 (fun _ : Fin 2 => E)

variable {P E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem fiber_energy (x : Fin 2 → ScalarSamples P) :
    HasSum (fun p => ‖(WithLp.toLp 2 (fun i => x i p) : Fiber)‖ ^ 2)
      (∑ i, ‖x i‖ ^ 2) := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  exact hasSum_sum fun i _ => by simpa using lp.hasSum_norm (by simp) (x i)

/-- Apply the given scalar sampling operator independently in both coordinates. -/
def vectorSampleLin (A : E →L[ℂ] ScalarSamples P) : Two E →ₗ[ℂ] Samples P where
  toFun x := ⟨fun p => WithLp.toLp 2 (fun i => A (x i) p), by
    apply memℓp_gen
    simpa using (fiber_energy (fun i => A (x i))).summable⟩
  map_add' x y := by
    apply lp.ext
    funext p
    ext i
    exact congrArg (fun z : ScalarSamples P => z p) (map_add A (x i) (y i))
  map_smul' c x := by
    apply lp.ext
    funext p
    ext i
    exact congrArg (fun z : ScalarSamples P => z p) (map_smul A c (x i))

theorem vectorSampleLin_le (A : E →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (x : Two E) : ‖vectorSampleLin A x‖ ≤ ‖x‖ := by
  have ht : HasSum (fun p => ‖vectorSampleLin A x p‖ ^ 2) (‖vectorSampleLin A x‖ ^ 2) := by
    simpa using lp.hasSum_norm (by simp) (vectorSampleLin A x)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ht.unique (fiber_energy fun i => A (x i)), PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hA _) 2

def vectorSample (A : E →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) : Two E →L[ℂ] Samples P :=
  (vectorSampleLin A).mkContinuous 1 fun x => by
    rw [one_mul]
    exact vectorSampleLin_le A hA x

theorem vectorSample_le (A : E →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (x : Two E) : ‖vectorSample A hA x‖ ≤ ‖x‖ :=
  vectorSampleLin_le A hA x

theorem vectorSample_apply (A : E →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (x : Two E) (p : P) (i : Fin 2) :
    vectorSample A hA x p i = A (x i) p := rfl

variable [DecidableEq P] [CompleteSpace E] [CompleteSpace F]

def scalarWindow (s : Finset P) (m : P → ℂ) : ScalarSamples P :=
  ∑ p ∈ s, lp.single 2 p (m p)

/-- The vector adjoint applied to one row gives the two scalar adjoints. -/
theorem vectorSample_adjoint_window (A : E →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (s : Finset P) (U : P → Mark) (i : Fin 2) :
    ((vectorSample A hA)†) (window s U i) =
      WithLp.toLp 2 (fun j => (A†) (scalarWindow s fun p => U p i j)) := by
  refine ext_inner_left ℂ fun x => ?_
  rw [adjoint_inner_right, window, inner_sum, PiLp.inner_apply]
  simp only [lp.inner_single_right, PiLp.inner_apply, vectorSample_apply, rowVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ p ∈ s, ⟪A (x j) p, U p i j⟫_ℂ) =
    ⟪x j, (A†) (scalarWindow s fun p => U p i j)⟫_ℂ
  rw [adjoint_inner_right, scalarWindow, inner_sum]
  simp only [lp.inner_single_right]

/-- Matrix diffraction as a sum of four scalar squared transforms divided by two
and by the window size. -/
def entryMass (A : E →L[ℂ] ScalarSamples P) (s : Finset P) (U : P → Mark) : ℝ :=
  (∑ i, ∑ j, ‖(A†) (scalarWindow s fun p => U p i j)‖ ^ 2) / (2 * s.card)

theorem mass_eq_entryMass (A : E →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (s : Finset P) (U : P → Mark) :
    mass (vectorSample A hA) s U = entryMass A s U := by
  simp only [mass, entryMass, vectorSample_adjoint_window, PiLp.norm_sq_eq_of_L2]

/-- The matrix sector inequality follows from contractive scalar sampling
and the scalar gap pairings for `V`, with `U` unitary on the window and
`V` unitary on the entire sampling set. -/
theorem entry_sector (A : E →L[ℂ] ScalarSamples P) (B : F →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ y, ‖B y‖ ≤ ‖y‖)
    (s : Finset P) (U V : P → Mark)
    (hU : ∀ p ∈ s, U p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ p, V p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hgap : ∀ (x : E) (y : F) (i j : Fin 2),
      HasSum (fun p => V p j i * B y p * conj (A x p)) 0) :
    entryMass A s U + entryMass B s (fun p => U p * (V p)ᴴ) ≤ 1 := by
  rw [← mass_eq_entryMass A hA, ← mass_eq_entryMass B hB]
  refine sector (vectorSample A hA) (vectorSample B hB)
    (vectorSample_le A hA) (vectorSample_le B hB) s U V hU hV fun x y => ?_
  apply orthogonal_of_entries
  intro i j
  simp only [vectorSample_apply]
  exact hgap (x i) (y j) i j

end ScalarSampling

section SelectedClass

open Filter Topology MeasureTheory

variable {P C E F : Type*} [DecidableEq P] [Fintype C]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Average over the finite family of choices, such as the eight vertex signs. -/
def meanMass (A : E →L[ℂ] ScalarSamples P) (s : Finset P) (U : C → P → Mark) : ℝ :=
  (∑ c, entryMass A s (U c)) / Fintype.card C

theorem meanMass_nonneg (A : E →L[ℂ] ScalarSamples P) (s : Finset P)
    (U : C → P → Mark) : 0 ≤ meanMass A s U := by
  unfold meanMass entryMass
  positivity

theorem meanMass_error [Nonempty C] (A : E →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) {s : Finset P} (hs : s.Nonempty)
    (D : C → P → Mark) {ε : ℝ}
    (h : ∀ p ∈ s, (∑ c, weight (D c p)) / Fintype.card C ≤ ε) :
    meanMass A s D ≤ ε := by
  simpa only [meanMass, mass_eq_entryMass] using
    average_error (vectorSample A hA) (vectorSample_le A hA) hs D h

theorem meanMass_sector (A : E →L[ℂ] ScalarSamples P) (B : F →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ y, ‖B y‖ ≤ ‖y‖)
    (s : Finset P) (U V : C → P → Mark)
    (hU : ∀ c p, U c p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ c p, V c p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hgap : ∀ c (x : E) (y : F) (i j : Fin 2),
      HasSum (fun p => V c p j i * B y p * conj (A x p)) 0) :
    meanMass A s U + meanMass B s (fun c p => U c p * (V c p)ᴴ) ≤ 1 := by
  unfold meanMass
  rw [← add_div, ← Finset.sum_add_distrib]
  have h := Finset.sum_le_sum (s := Finset.univ) fun c _ =>
    entry_sector A B hA hB s (U c) (V c) (fun p _ => hU c p) (hV c) (hgap c)
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (Fintype.card C : ℝ))).trans ?_
  simpa using div_self_le_one (Fintype.card C : ℝ)

variable {X β : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [RegularSpace X] {l : Filter β} [l.NeBot]
  {μ ν : Measure X} [Measure.Regular μ] [Measure.Regular ν]

/-- §§3, 8.3. The diameter and cross-difference conditions enter through
the two sampling contractions and the scalar gap pairings. The finite
diffractions are identified on the two regions only. The conclusion concerns
their vague limits, with no density assumption on the selected class. -/
theorem selected_sector
    (A : E →L[ℂ] ScalarSamples P) (B : F →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (hB : ∀ y, ‖B y‖ ≤ ‖y‖)
    (U V : C → P → Mark)
    (hU : ∀ c p, U c p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ c p, V c p ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hgap : ∀ c (x : E) (y : F) (i j : Fin 2),
      HasSum (fun p => V c p j i * B y p * conj (A x p)) 0)
    {G J : Set X} (hG : IsOpen G) (hJ : IsOpen J)
    {m n : β → Measure X} (hm : VagueLimit l m μ) (hn : VagueLimit l n ν)
    (s : β → Finset P)
    (h₁ : ∀ k, m k G = ENNReal.ofReal (meanMass A (s k) U))
    (h₂ : ∀ k, n k J = ENNReal.ofReal
      (meanMass B (s k) (fun c p => U c p * (V c p)ᴴ))) :
    μ G + ν J ≤ 1 := by
  refine sector_vague_limit hm hn hG hJ (Eventually.of_forall fun k => ?_)
  rw [h₁, h₂, ← ENNReal.ofReal_add (meanMass_nonneg _ _ _) (meanMass_nonneg _ _ _)]
  exact (ENNReal.ofReal_le_ofReal (meanMass_sector A B hA hB (s k) U V hU hV hgap)).trans
    ENNReal.ofReal_one.le

/-- A pointwise averaged loss also bounds the open-set mass of the limiting
error diffraction. -/
theorem selected_error [Nonempty C] (A : E →L[ℂ] ScalarSamples P)
    (hA : ∀ x, ‖A x‖ ≤ ‖x‖) (D : C → P → Mark) {ε : ℝ}
    (hD : ∀ p, (∑ c, weight (D c p)) / Fintype.card C ≤ ε)
    {G : Set X} (hG : IsOpen G) {m : β → Measure X} (hm : VagueLimit l m μ)
    (s : β → Finset P) (hs : ∀ᶠ k in l, (s k).Nonempty)
    (h₁ : ∀ k, m k G = ENNReal.ofReal (meanMass A (s k) D)) :
    μ G ≤ ENNReal.ofReal ε := by
  have h : μ G + μ ∅ ≤ ENNReal.ofReal ε := by
    refine sector_vague_limit hm hm hG isOpen_empty ?_
    filter_upwards [hs] with k hk
    rw [measure_empty, add_zero, h₁]
    exact ENNReal.ofReal_le_ofReal (meanMass_error A hA hk D fun p _ => hD p)
  simpa using h

end SelectedClass

section Gap

open Filter Topology MeasureTheory Set

variable {β : Type*} {l : Filter β} [l.NeBot]

/-- Vanishing ideal energy forces the product and its error to have the same
limiting squared norm. This uses only the reverse triangle inequality. -/
theorem sq_limits_eq {H : Type*} [NormedAddCommGroup H] (x y : β → H) {a b : ℝ}
    (hx : Tendsto (fun n => ‖x n‖ ^ 2) l (𝓝 a))
    (hy : Tendsto (fun n => ‖y n‖ ^ 2) l (𝓝 b))
    (hz : Tendsto (fun n => ‖x n - y n‖ ^ 2) l (𝓝 0)) : a = b := by
  have ha := ge_of_tendsto' hx (fun n => sq_nonneg _)
  have hb := ge_of_tendsto' hy (fun n => sq_nonneg _)
  apply (Real.sqrt_inj ha hb).mp
  have hxa : Tendsto (fun n => ‖x n‖) l (𝓝 (Real.sqrt a)) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hx
  have hyb : Tendsto (fun n => ‖y n‖) l (𝓝 (Real.sqrt b)) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hy
  have hzero : Tendsto (fun n => ‖x n - y n‖) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp hz
  have h := le_of_tendsto_of_tendsto' (hxa.sub hyb).abs hzero
    fun n => abs_norm_sub_norm_le (x n) (y n)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [LocallyCompactSpace X] [RegularSpace X] {μ ν : Measure X}
  [Measure.Regular μ] [Measure.Regular ν] {G : Set X}

omit [Measure.Regular ν] in
private theorem open_le_of_tests (hG : IsOpen G)
    (h : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → EqOn f 0 Gᶜ →
      (∀ x, f x ∈ Icc (0 : ℝ) 1) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) :
    μ G ≤ ν G := by
  rw [hG.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hkc => ?_
  obtain ⟨f, hfK, hfG, hfc, hfr⟩ := exists_continuous_one_zero_of_isCompact
    hkc hG.isClosed_compl (disjoint_compl_right_iff_subset.mpr hk)
  refine le_trans ((f.continuous.integrable_of_hasCompactSupport hfc).measure_le_integral
    (Eventually.of_forall fun x => (hfr x).1) (fun _ hx => (hfK hx).ge)) ?_
  exact (ENNReal.ofReal_le_ofReal (h f f.continuous hfc hfG hfr)).trans
    (integral_le_measure (fun x _ => (hfr x).2) (fun _ hx => (hfG hx).le))

/-- §8.3. For a nonnegative test, take x and y to be the normalized Fourier
amplitudes of the product and error multiplied by the square root of the test.
Their difference represents the ideal mark. The conclusion applies to every
open subset G of its gap. -/
theorem product_error_eq_on_gap {H : Type*} [NormedAddCommGroup H]
    {m n w : β → Measure X} {ω : Measure X}
    (hm : VagueLimit l m μ) (hn : VagueLimit l n ν) (hw : VagueLimit l w ω)
    (hG : IsOpen G) (hzero : ω G = 0)
    (hrep : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → EqOn f 0 Gᶜ →
      (∀ t, f t ∈ Icc (0 : ℝ) 1) → ∃ x y : β → H, ∀ k,
        (∫ t, f t ∂m k) = ‖x k‖ ^ 2 ∧
        (∫ t, f t ∂n k) = ‖y k‖ ^ 2 ∧
        (∫ t, f t ∂w k) = ‖x k - y k‖ ^ 2) :
    μ G = ν G := by
  have he (f : X → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
      (hf : EqOn f 0 Gᶜ) (hr : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
      (∫ t, f t ∂μ) = ∫ t, f t ∂ν := by
    obtain ⟨x, y, hxy⟩ := hrep f hc hs hf hr
    have hi : ENNReal.ofReal (∫ t, f t ∂ω) ≤ ω G :=
      integral_le_measure (fun t _ => (hr t).2) (fun _ ht => (hf ht).le)
    have hz : (∫ t, f t ∂ω) = 0 := by
      rw [hzero] at hi
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hi))
        (integral_nonneg fun t => (hr t).1)
    refine sq_limits_eq x y ((hm f hc hs).congr (fun k => (hxy k).1))
      ((hn f hc hs).congr (fun k => (hxy k).2.1)) ?_
    rw [← hz]
    exact (hw f hc hs).congr (fun k => (hxy k).2.2)
  exact le_antisymm (open_le_of_tests hG fun f hc hs hf hr => (he f hc hs hf hr).le)
    (open_le_of_tests hG fun f hc hs hf hr => (he f hc hs hf hr).ge)

end Gap

end Layers.Sampling
