-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import Mathlib.Tactic
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers.Marks

open scoped Matrix ComplexConjugate Real

/-!
# Three matrix marks for reflected layers

The two incident frames at each vertex use the same sign. Different
vertices use independent signs. `average_error_bound` treats arbitrary
frame angles with prescribed tolerances. `exists_frames` constructs a
single family for all orthogonal images from three odd approximations.

Use `Frames.U`, `Frames.V`, `Frames.W` with the directed images of v, w,
v - w. Their entrywise coefficient identities follow from
`ScalarIdentities.of_occurrences` and the corresponding `*_hasSum_zero`
lemmas. The corrected mark `Frames.V'` gives an exact relative product.
-/

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  simp [phase, ← Complex.exp_conj]

theorem phase_sub (s t : ℝ) : phase (s - t) = phase s * conj (phase t) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

theorem phase_pi : phase π = -1 := Complex.exp_pi_mul_I

/-- Projection onto the antisymmetric line. The symmetric projection is `1 - P`. -/
def P : Mat := !![(1 : ℂ) / 2, -1 / 2; -1 / 2, 1 / 2]

def swap : Mat := !![0, 1; 1, 0]

/-- Rotate the antisymmetric line by `t` and fix the symmetric line. -/
def S (t : ℝ) : Mat := 1 + (phase t - 1) • P

def D (z : ℂ) : Mat := !![z, 0; 0, conj z]

theorem P_mul : P * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]

theorem P_adj : Pᴴ = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.conjTranspose_apply]

theorem trace_P : P.trace = 1 := by norm_num [P, Matrix.trace_fin_two]

@[simp] theorem S_zero : S 0 = 1 := by simp [S]

theorem S_mul (s t : ℝ) : S s * S t = S (s + t) := by
  unfold S
  rw [phase_add, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc,
    mul_smul_comm, P_mul, smul_smul, ← add_smul, add_assoc, ← add_smul]
  congr 2
  ring

theorem S_adj (t : ℝ) : (S t)ᴴ = S (-t) := by
  simp only [S, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, P_adj, star_sub, star_one, Complex.star_def, phase_neg]

theorem S_unitary (t : ℝ) : S t ∈ unitary Mat := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, S_adj]
  simp [S_mul]

theorem S_pi : S π = swap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S, P, swap, phase_pi, Matrix.one_apply]

theorem S_add_pi (t : ℝ) : S (t + π) = S t * swap := by
  rw [← S_mul, S_pi]

theorem D_mul (z w : ℂ) : D z * D w = D (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]

theorem D_adj (z : ℂ) : (D z)ᴴ = D (conj z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.conjTranspose_apply]

theorem D_unitary {z : ℂ} (hz : ‖z‖ = 1) : D z ∈ unitary Mat := by
  have h1 : D 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, D_adj, D_mul, D_mul,
    Complex.mul_conj', Complex.conj_mul', hz]
  simp [h1]

theorem swap_D_swap (z : ℂ) : swap * D (conj z) * swapᴴ = D z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

/-- The first frame occurs on the left, the second on the right. -/
def edge (L R : Mat) (z : ℂ) : Mat := L * D z * Rᴴ

theorem edge_swap (L R : Mat) (z : ℂ) :
    edge (L * swap) (R * swap) (conj z) = edge L R z := by
  unfold edge
  rw [Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc L swap, mul_assoc L,
    swap_D_swap]

theorem edge_unitary {L R : Mat} {z : ℂ} (hL : L ∈ unitary Mat)
    (hR : R ∈ unitary Mat) (hz : ‖z‖ = 1) : edge L R z ∈ unitary Mat :=
  (unitary Mat).mul_mem ((unitary Mat).mul_mem hL (D_unitary hz)) (Unitary.star_mem hR)

/-! ### Normalization and the cost of one relative rotation -/

theorem adj_unitary {A : Mat} (hA : A ∈ unitary Mat) : Aᴴ ∈ unitary Mat :=
  Unitary.star_mem hA

theorem adj_mul {A : Mat} (hA : A ∈ unitary Mat) : Aᴴ * A = 1 := hA.1

theorem mul_adj {A : Mat} (hA : A ∈ unitary Mat) : A * Aᴴ = 1 := hA.2

/-- Normalized squared Hilbert–Schmidt norm. -/
def hsSq (A : Mat) : ℝ := (A * Aᴴ).trace.re / 2

theorem hsSq_entries (A : Mat) :
    hsSq A = (∑ i, ∑ j, ‖A i j‖ ^ 2) / 2 := by
  simp only [hsSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj',
    Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem hsSq_nonneg (A : Mat) : 0 ≤ hsSq A := by
  rw [hsSq_entries]
  positivity

theorem hsSq_unitary {A : Mat} (hA : A ∈ unitary Mat) : hsSq A = 1 := by
  norm_num [hsSq, mul_adj hA]

theorem hsSq_mul_left {A : Mat} (hA : A ∈ unitary Mat) (B : Mat) :
    hsSq (A * B) = hsSq B := by
  unfold hsSq
  rw [Matrix.conjTranspose_mul, ← mul_assoc, Matrix.trace_mul_cycle,
    ← mul_assoc, adj_mul hA, one_mul]

theorem hsSq_mul_right (A : Mat) {B : Mat} (hB : B ∈ unitary Mat) :
    hsSq (A * B) = hsSq A := by
  unfold hsSq
  rw [Matrix.conjTranspose_mul, ← mul_assoc, mul_assoc A B, mul_adj hB, mul_one]

theorem hsSq_adj (A : Mat) : hsSq Aᴴ = hsSq A := by
  unfold hsSq
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

theorem hsSq_sub (A B : Mat) :
    hsSq (A - B) = hsSq A + hsSq B - (A * Bᴴ).trace.re := by
  have h : (B * Aᴴ).trace.re = (A * Bᴴ).trace.re := by
    have he := Matrix.trace_conjTranspose (A * Bᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def] at he
    rw [he, Complex.conj_re]
  simp only [hsSq, Matrix.conjTranspose_sub, sub_mul, mul_sub, Matrix.trace_sub,
    Complex.sub_re, h]
  ring

/-- Trace deficit. For unitaries `A,B`, the error in `A - B` is `loss (A * Bᴴ)`. -/
def loss (X : Mat) : ℝ := 2 - X.trace.re

theorem hsSq_sub_unitary {A B : Mat} (hA : A ∈ unitary Mat) (hB : B ∈ unitary Mat) :
    hsSq (A - B) = loss (A * Bᴴ) := by
  rw [hsSq_sub, hsSq_unitary hA, hsSq_unitary hB, loss]
  norm_num

theorem loss_one : loss 1 = 0 := by norm_num [loss]

theorem loss_comm (A B : Mat) : loss (A * B) = loss (B * A) := by
  unfold loss
  rw [Matrix.trace_mul_comm]

/-- The rank-one projection costs at most one in a unitary trace. -/
theorem re_trace_mul_P_le {A : Mat} (hA : A ∈ unitary Mat) :
    (A * P).trace.re ≤ 1 := by
  have hn := hsSq_nonneg (A * P - P)
  rw [hsSq_sub, hsSq_mul_left hA, P_adj, mul_assoc, P_mul] at hn
  have hp : hsSq P = 1 / 2 := by rw [hsSq, P_adj, P_mul, trace_P, Complex.one_re]
  rw [hp] at hn
  linarith

def signed (b : Bool) (t : ℝ) : ℝ := if b then -t else t

/-- Average over one independent sign. -/
def mean (f : Bool → ℝ) : ℝ := (f false + f true) / 2

theorem mean_loss_eq (A : Mat) (t : ℝ) :
    mean (fun b => loss (A * S (signed b t))) =
      loss A + (1 - Real.cos t) * (A * P).trace.re := by
  have hr : (phase t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  simp only [mean, signed, Bool.false_eq_true, ↓reduceIte, loss, S, phase_neg,
    mul_add, mul_one, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, hr]
  ring

theorem mean_loss_le {A : Mat} (hA : A ∈ unitary Mat) (t : ℝ) :
    mean (fun b => loss (A * S (signed b t))) ≤ loss A + (1 - Real.cos t) := by
  rw [mean_loss_eq]
  exact add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr (Real.cos_le_one t))
    (re_trace_mul_P_le hA)) _

private theorem mean_le_add {f g : Bool → ℝ} {c d : ℝ}
    (h : ∀ b, f b ≤ g b + c) (hg : mean g ≤ d) : mean f ≤ d + c := by
  unfold mean at *
  linarith [h false, h true]

theorem mean_loss_insert {L R : Mat} (hL : L ∈ unitary Mat) (hR : R ∈ unitary Mat)
    (t : ℝ) : mean (fun b => loss (L * S (signed b t) * R)) ≤
      loss (L * R) + (1 - Real.cos t) := by
  have e (b : Bool) : loss (L * S (signed b t) * R) = loss (R * L * S (signed b t)) := by
    rw [loss_comm _ R, ← mul_assoc]
  simp_rw [e]
  rw [loss_comm L R]
  exact mean_loss_le ((unitary Mat).mul_mem hR hL) t

def average (f : Signs → ℝ) : ℝ := (∑ b, f b) / 8

/-- One may sum first at vertex 1, then at 2, then at 0. -/
theorem average_eq (f : Signs → ℝ) :
    average f = mean fun i => mean fun k => mean fun j => f (i, j, k) := by
  simp only [average, Fintype.sum_prod_type, Fintype.sum_bool, mean]
  ring

/-- Remove one rotation at a time *before* averaging the other signs.
The context in each application of `mean_loss_insert` is therefore unitary. -/
theorem average_loss_le {A B C : Mat} (hA : A ∈ unitary Mat) (hB : B ∈ unitary Mat)
    (hC : C ∈ unitary Mat) (t₀ t₁ t₂ : ℝ) :
    average (fun b => loss (A * S (signed b.1 t₀) * B * S (signed b.2.2 t₂) *
      C * S (signed b.2.1 t₁))) ≤
      loss (A * B * C) + (1 - Real.cos t₀) + (1 - Real.cos t₁) + (1 - Real.cos t₂) := by
  let L (i : Bool) := A * S (signed i t₀) * B
  have hL (i) : L i ∈ unitary Mat :=
    (unitary Mat).mul_mem ((unitary Mat).mul_mem hA (S_unitary _)) hB
  have hinner (i k : Bool) := mean_loss_le
    ((unitary Mat).mul_mem ((unitary Mat).mul_mem (hL i) (S_unitary (signed k t₂))) hC) t₁
  have hmid (i : Bool) := mean_le_add (hinner i) (mean_loss_insert (hL i) hC t₂)
  have houter : mean (fun i => loss (L i * C)) ≤ loss (A * B * C) + (1 - Real.cos t₀) := by
    simp only [L, mul_assoc]
    simpa only [mul_assoc] using mean_loss_insert hA ((unitary Mat).mul_mem hB hC) t₀
  rw [average_eq, add_right_comm _ (1 - Real.cos t₁)]
  exact mean_le_add (fun i => (hmid i).trans_eq (add_assoc _ _ _))
    houter |>.trans_eq (add_assoc _ _ _).symm

/-! ### The three edges at a single site -/

/-- Frame angles before the independent sign choices. The subscript gives
the vertex. The edges U, V, W are 01, 02, 12 respectively. -/
structure Angles where
  u₀ : ℝ
  u₁ : ℝ
  v₀ : ℝ
  v₂ : ℝ
  w₁ : ℝ
  w₂ : ℝ

def Angles.t₀ (a : Angles) := a.v₀ - a.u₀
def Angles.t₁ (a : Angles) := a.u₁ - a.w₁
def Angles.t₂ (a : Angles) := a.w₂ - a.v₂

def U (a : Angles) (z : ℂ) (b : Signs) : Mat :=
  edge (S (signed b.2.1 a.u₁)) (S (signed b.1 a.u₀)) z

def V (a : Angles) (w : ℂ) (b : Signs) : Mat :=
  edge (S (signed b.2.2 a.v₂)) (S (signed b.1 a.v₀)) w

/-- Edge 12 uses vertex 1 on the left and vertex 2 on the right. -/
def W (a : Angles) (q : ℂ) (b : Signs) : Mat :=
  edge (S (signed b.2.1 a.w₁)) (S (signed b.2.2 a.w₂)) q

theorem U_unitary (a : Angles) {z : ℂ} (hz : ‖z‖ = 1) (b : Signs) :
    U a z b ∈ unitary Mat := edge_unitary (S_unitary _) (S_unitary _) hz

theorem V_unitary (a : Angles) {w : ℂ} (hw : ‖w‖ = 1) (b : Signs) :
    V a w b ∈ unitary Mat := edge_unitary (S_unitary _) (S_unitary _) hw

theorem W_unitary (a : Angles) {q : ℂ} (hq : ‖q‖ = 1) (b : Signs) :
    W a q b ∈ unitary Mat := edge_unitary (S_unitary _) (S_unitary _) hq

theorem relative_frame (b : Bool) (s t : ℝ) :
    (S (signed b s))ᴴ * S (signed b t) = S (signed b (t - s)) := by
  rw [S_adj, S_mul]
  congr 1
  cases b <;> simp [signed] <;> ring

/-- Cyclicity brings the two frames at each vertex together. -/
theorem edge_cycle (U₁ U₀ V₂ V₀ W₁ W₂ : Mat) (z w q : ℂ) :
    loss (edge U₁ U₀ z * (edge V₂ V₀ w)ᴴ * (edge W₁ W₂ q)ᴴ) =
      loss (D z * (U₀ᴴ * V₀) * (D w)ᴴ * (V₂ᴴ * W₂) * (D q)ᴴ * (W₁ᴴ * U₁)) := by
  simp only [edge, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [loss_comm U₁]
  simp only [mul_assoc]

/-- The matrix error with all three edge phases given explicitly. -/
def error (a : Angles) (z w q : ℂ) (b : Signs) : Mat :=
  U a z b * (V a w b)ᴴ - W a q b

theorem hsSq_error_eq (a : Angles) {z w q : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hq : ‖q‖ = 1) (b : Signs) :
    hsSq (error a z w q b) =
      loss (D z * S (signed b.1 a.t₀) * (D w)ᴴ * S (signed b.2.2 a.t₂) *
        (D q)ᴴ * S (signed b.2.1 a.t₁)) := by
  rw [error, hsSq_sub_unitary ((unitary Mat).mul_mem (U_unitary a hz b)
    (adj_unitary (V_unitary a hw b))) (W_unitary a hq b)]
  simp only [U, V, W, edge_cycle, relative_frame, Angles.t₀, Angles.t₁, Angles.t₂]

def budget (r₀ r₁ r₂ : ℝ) : ℝ :=
  (1 - Real.cos r₀) + (1 - Real.cos r₁) + (1 - Real.cos r₂)

theorem diagonal_cycle {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    D z * (D w)ᴴ * (D (z * conj w))ᴴ = 1 := by
  rw [D_adj w, D_mul]
  exact mul_adj (D_unitary (by simp [hz, hw]))

/-- Pointwise estimate at the actual relative angles. The third phase is
fixed by the difference vector, so the unrotated diagonal product is one. -/
theorem average_error_le (a : Angles) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    average (fun b => hsSq (error a z w (z * conj w) b)) ≤ budget a.t₀ a.t₁ a.t₂ := by
  have hq : ‖z * conj w‖ = 1 := by simp [hz, hw]
  have h := average_loss_le (D_unitary hz) (adj_unitary (D_unitary hw))
    (adj_unitary (D_unitary hq)) a.t₀ a.t₁ a.t₂
  rw [diagonal_cycle hz hw, loss_one, zero_add] at h
  simp_rw [hsSq_error_eq a hz hw hq]
  exact h

/-- A radius bound on the angular distance to zero modulo a full turn. -/
def Within (t r : ℝ) : Prop := ∃ n : ℤ, |t - n * (2 * π)| ≤ r

theorem Within.cos_le {t r : ℝ} (h : Within t r) (hr : r ≤ π) :
    Real.cos r ≤ Real.cos t := by
  obtain ⟨n, hn⟩ := h
  simpa only [Real.cos_abs, Real.cos_sub_int_mul_two_pi] using
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hr hn

/-- Section 2 with radii `rⱼ = δⱼ + ε`. Each angular difference must lie
within its radius modulo a full turn, with `rⱼ ≤ π`. The phases `z` and
`w` have unit modulus and `q = z * conj w`. -/
theorem average_error_bound (a : Angles) {z w q : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hq : q = z * conj w) {r₀ r₁ r₂ : ℝ}
    (h₀ : Within a.t₀ r₀) (h₁ : Within a.t₁ r₁) (h₂ : Within a.t₂ r₂)
    (hr₀ : r₀ ≤ π) (hr₁ : r₁ ≤ π) (hr₂ : r₂ ≤ π) :
    average (fun b => hsSq (error a z w q b)) ≤ budget r₀ r₁ r₂ := by
  subst q
  apply (average_error_le a hz hw).trans
  unfold budget
  linarith [h₀.cos_le hr₀, h₁.cos_le hr₁, h₂.cos_le hr₂]

/-! ### Directed representatives and the scalar characters -/

open scoped InnerProductSpace
open InnerProductGeometry

def coord : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def arg (v : Plane) : ℝ := (coord v).arg

@[simp] theorem norm_chi (x v : Plane) : ‖chi x v‖ = 1 := norm_phase _

theorem chi_sub (x v w : Plane) : chi x (v - w) = chi x v * conj (chi x w) := by
  rw [chi, inner_sub_left, mul_sub, phase_sub]
  rfl

theorem chi_neg (x v : Plane) : chi x (-v) = conj (chi x v) := by
  rw [chi, inner_neg_left, mul_neg, phase_neg]
  rfl

theorem phase_period (k : ℤ) : phase (k * (2 * π)) = 1 := by
  unfold phase
  push_cast
  rw [mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Translating `x` by `d` leaves the character unchanged when `⟪v, d⟫` is an integer. -/
theorem chi_shift (x v d : Plane) (hd : ∃ k : ℤ, ⟪v, d⟫_ℝ = (k : ℝ)) :
    chi (x + d) v = chi x v := by
  obtain ⟨k, hk⟩ := hd
  rw [chi, inner_add_right, hk, mul_add, mul_comm (2 * π) (k : ℝ), phase_add,
    phase_period, mul_one]
  rfl

theorem S_odd_pi {n : ℤ} (hn : Odd n) : S (n * π) = swap := by
  obtain ⟨k, rfl⟩ := hn
  rw [show ((↑(2 * k + 1) : ℝ) * π) = k * (2 * π) + π by push_cast; ring]
  rw [S_add_pi, S, phase_period]
  simp

theorem signed_frame_swap (b : Bool) (t : ℝ) {n : ℤ} (hn : Odd n) :
    S (signed b (t + n * π)) = S (signed b t) * swap := by
  cases b
  · simp only [signed, Bool.false_eq_true, ↓reduceIte, ← S_mul, S_odd_pi hn]
  · simp only [signed, ↓reduceIte, neg_add, ← S_mul]
    rw [← neg_mul, ← Int.cast_neg, S_odd_pi hn.neg]

/-- Principal arguments of opposite nonzero vectors differ by an odd half-turn. -/
theorem arg_neg {v : Plane} (hv : v ≠ 0) :
    ∃ n : ℤ, Odd n ∧ arg (-v) = arg v + n * π := by
  have hc : coord v ≠ 0 := (map_ne_zero_iff coord coord.injective).mpr hv
  have h := Complex.arg_neg_coe_angle hc
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨2 * k + 1, odd_two_mul_add_one k, ?_⟩
  rw [arg, map_neg, arg]
  push_cast
  linarith

/-- A choice of odd frequency and approximating multiple of π at a vertex. -/
structure Choice where
  ℓ : ℤ
  k : ℤ
  odd : Odd ℓ

def Choice.angleAt (c : Choice) (τ : ℝ) (v : Plane) : ℝ := c.ℓ * arg v + τ

def Choice.frame (c : Choice) (τ : ℝ) (b : Bool) (v : Plane) : Mat :=
  S (signed b (c.angleAt τ v))

theorem Choice.frame_neg (c : Choice) (τ : ℝ) (b : Bool) {v : Plane} (hv : v ≠ 0) :
    c.frame τ b (-v) = c.frame τ b v * swap := by
  obtain ⟨n, hn, he⟩ := arg_neg hv
  unfold frame angleAt
  rw [he, show (c.ℓ : ℝ) * (arg v + n * π) + τ =
    (c.ℓ * arg v + τ) + (↑(c.ℓ * n) : ℝ) * π by push_cast; ring]
  exact signed_frame_swap b _ (c.odd.mul hn)

/-- An edge mark depends only on the unoriented line at its prescribed length.
This holds separately at each of the eight sign choices, for any offsets. -/
theorem edge_neg (l r : Choice) (σ τ : ℝ) (i j : Bool) (x : Plane)
    {v : Plane} (hv : v ≠ 0) :
    edge (l.frame σ i (-v)) (r.frame τ j (-v)) (chi x (-v)) =
      edge (l.frame σ i v) (r.frame τ j v) (chi x v) := by
  rw [l.frame_neg σ i hv, r.frame_neg τ j hv, chi_neg, edge_swap]

/-! ### One set of offsets for both orientations of a triangle -/

/-- The argument difference gives the ordinary angle up to sign and a
whole turn. There is no orientation hypothesis on the pair of vectors. -/
theorem arg_sub {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ (b : Bool) (n : ℤ), arg w - arg v = signed b (angle v w) + n * (2 * π) := by
  let := Complex.finrank_real_complex_fact
  have hv' : coord v ≠ 0 := (map_ne_zero_iff coord coord.injective).mpr hv
  have hw' : coord w ≠ 0 := (map_ne_zero_iff coord coord.injective).mpr hw
  have hd : Complex.orientation.oangle (coord v) (coord w) =
      ((arg w - arg v : ℝ) : Real.Angle) := by
    rw [Complex.oangle, Complex.arg_mul_coe_angle (by simp [hv']) hw',
      Complex.arg_conj_coe_angle, Real.Angle.coe_sub, sub_eq_neg_add]
    rfl
  have ha : angle (coord v) (coord w) = angle v w := coord.toLinearIsometry.angle_map _ _
  have ht := Complex.orientation.oangle_eq_angle_or_eq_neg_angle hv' hw'
  rw [hd, ha] at ht
  have hs : ∃ b : Bool, ((arg w - arg v : ℝ) : Real.Angle) =
      (signed b (angle v w) : ℝ) := by
    rcases ht with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, by simpa only [signed, ↓reduceIte, Real.Angle.coe_neg] using h⟩
  obtain ⟨b, hb⟩ := hs
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hb
  exact ⟨b, n, by linarith⟩

def Choice.Fits (c : Choice) (θ r : ℝ) : Prop := |c.ℓ * θ - c.k * π| ≤ r

def Choice.offset (c : Choice) : ℝ := -(c.k * π)

def Choice.supplement (c : Choice) : Choice := ⟨c.ℓ, c.ℓ - c.k, c.odd⟩

theorem Choice.fits_supplement {c : Choice} {θ r : ℝ} (h : c.Fits θ r) :
    c.supplement.Fits (π - θ) r := by
  unfold Fits supplement
  dsimp
  rw [Int.cast_sub, show (c.ℓ : ℝ) * (π - θ) - (c.ℓ - (c.k : ℝ)) * π =
      -(c.ℓ * θ - c.k * π) by ring, abs_neg]
  exact h

/-- Offset by the same multiple of π for either sign of the directed angle.
For the opposite sign the witness of the whole-turn correction changes by `k`. -/
theorem Choice.within {c : Choice} {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0)
    {r : ℝ} (h : c.Fits (angle v w) r) :
    Within (c.angleAt c.offset w - c.angleAt 0 v) r := by
  obtain ⟨b, n, he⟩ := arg_sub hv hw
  rw [show c.angleAt c.offset w - c.angleAt 0 v =
      c.ℓ * (arg w - arg v) - c.k * π by unfold angleAt offset; ring, he]
  cases b
  · refine ⟨c.ℓ * n, ?_⟩
    simp only [signed, Bool.false_eq_true, ↓reduceIte, Int.cast_mul]
    convert (show |c.ℓ * angle v w - c.k * π| ≤ r from h) using 2
    ring
  · refine ⟨c.ℓ * n - c.k, ?_⟩
    simp only [signed, ↓reduceIte, Int.cast_sub, Int.cast_mul]
    have h' : |-(c.ℓ * angle v w - c.k * π)| ≤ r := (abs_neg _).trans_le h
    convert h' using 2
    ring

/-- Use labels `v, w, v - w`. At vertex 1 both rays reverse, while at
vertex 2 just one ray reverses, requiring the supplementary angle. -/
def chosenAngles (c₀ c₁ c₂ : Choice) (v w : Plane) : Angles where
  u₀ := c₀.angleAt 0 v
  u₁ := c₁.angleAt c₁.offset v
  v₀ := c₀.angleAt c₀.offset w
  v₂ := c₂.angleAt 0 w
  w₁ := c₁.angleAt 0 (v - w)
  w₂ := c₂.supplement.angleAt c₂.supplement.offset (v - w)

/-- The paper's estimate from explicit horizontal vectors and a site.
The hypotheses at the three vertices involve the ordinary internal angles. -/
theorem average_error_triangle (c₀ c₁ c₂ : Choice) (x : Plane) {v w : Plane}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) {r₀ r₁ r₂ : ℝ}
    (h₀ : c₀.Fits (angle v w) r₀) (h₁ : c₁.Fits (angle (-v) (w - v)) r₁)
    (h₂ : c₂.Fits (angle (-w) (v - w)) r₂)
    (hr₀ : r₀ ≤ π) (hr₁ : r₁ ≤ π) (hr₂ : r₂ ≤ π) :
    average (fun b => hsSq (error (chosenAngles c₀ c₁ c₂ v w)
      (chi x v) (chi x w) (chi x (v - w)) b)) ≤ budget r₀ r₁ r₂ := by
  have hd := sub_ne_zero.mpr hvw
  rw [← neg_sub v w, angle_neg_neg, angle_comm] at h₁
  have hs := Choice.fits_supplement h₂
  rw [angle_neg_left, sub_sub_cancel] at hs
  exact average_error_bound _ (norm_chi _ _) (norm_chi _ _) (chi_sub _ _ _)
    (Choice.within hv hw h₀) (Choice.within hd hv h₁) (Choice.within hw hd hs)
    hr₀ hr₁ hr₂

/-- One choice at each reference vertex works simultaneously for all
orthogonal images and all horizontal sites, including reflected images. -/
theorem average_error_isometry (c₀ c₁ c₂ : Choice) {v w : Plane}
    (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w) {r₀ r₁ r₂ : ℝ}
    (h₀ : c₀.Fits (angle v w) r₀) (h₁ : c₁.Fits (angle (-v) (w - v)) r₁)
    (h₂ : c₂.Fits (angle (-w) (v - w)) r₂)
    (hr₀ : r₀ ≤ π) (hr₁ : r₁ ≤ π) (hr₂ : r₂ ≤ π)
    (T : Plane ≃ₗᵢ[ℝ] Plane) (x : Plane) :
    average (fun b => hsSq (error (chosenAngles c₀ c₁ c₂ (T v) (T w))
      (chi x (T v)) (chi x (T w)) (chi x (T v - T w)) b)) ≤ budget r₀ r₁ r₂ := by
  have ha (s t : Plane) : angle (T s) (T t) = angle s t := T.toLinearIsometry.angle_map _ _
  refine average_error_triangle c₀ c₁ c₂ x
    ((map_ne_zero_iff T T.injective).mpr hv) ((map_ne_zero_iff T T.injective).mpr hw)
    (T.injective.ne hvw) ?_ ?_ ?_ hr₀ hr₁ hr₂
  · rwa [ha]
  · rwa [← map_neg, ← map_sub, ha]
  · rwa [← map_neg, ← map_sub, ha]

/-! ### Passing the same error to the other two products -/

/-- The correction `V' = Wᴴ U` gives the exact relative mark W. -/
theorem corrected_product {A : Mat} (hA : A ∈ unitary Mat) (C : Mat) :
    A * (Cᴴ * A)ᴴ = C := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← mul_assoc, mul_adj hA, one_mul]

theorem corrected_unitary {A C : Mat} (hA : A ∈ unitary Mat) (hC : C ∈ unitary Mat) :
    Cᴴ * A ∈ unitary Mat := (unitary Mat).mul_mem (adj_unitary hC) hA

/-- Using W V for U has the same error as using U Vᴴ for W. -/
theorem hsSq_error_U (A : Mat) {B : Mat} (hB : B ∈ unitary Mat) (C : Mat) :
    hsSq (C * B - A) = hsSq (A * Bᴴ - C) := by
  have he : (A * Bᴴ - C) * B = -(C * B - A) := by
    rw [sub_mul, mul_assoc, adj_mul hB, mul_one, neg_sub]
  rw [← hsSq_mul_right (A * Bᴴ - C) hB, he]
  simp only [hsSq, Matrix.conjTranspose_neg, neg_mul_neg]

/-- Using Wᴴ U for V has the same error as using U Vᴴ for W. -/
theorem hsSq_error_V (A : Mat) {B C : Mat} (hB : B ∈ unitary Mat) (hC : C ∈ unitary Mat) :
    hsSq (Cᴴ * A - B) = hsSq (A * Bᴴ - C) := by
  have he : Cᴴ * ((A * Bᴴ - C) * B) = Cᴴ * A - B := by
    rw [sub_mul, mul_assoc A, adj_mul hB, mul_one, mul_sub, ← mul_assoc, adj_mul hC, one_mul]
  rw [← he, hsSq_mul_left (adj_unitary hC), hsSq_mul_right _ hB]

/-! ### Entrywise transfer of scalar coefficient identities -/

/-- Each entry of a fixed-frame mark is a fixed linear combination of
the two scalar coefficients for opposite representatives. -/
theorem edge_entry (L R : Mat) (z : ℂ) (i j : Fin 2) :
    edge L R z i j = L i 0 * conj (R j 0) * z + L i 1 * conj (R j 1) * conj z := by
  simp [edge, D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  ring

theorem edge_hasSum_zero {ι : Type*} (L R : Mat) (f z : ι → ℂ)
    (hp : HasSum (fun p => f p * z p) 0)
    (hn : HasSum (fun p => f p * conj (z p)) 0) (i j : Fin 2) :
    HasSum (fun p => f p * edge L R (z p) i j) 0 := by
  have h := (hp.mul_left (L i 0 * conj (R j 0))).add (hn.mul_left (L i 1 * conj (R j 1)))
  simp only [mul_zero, add_zero] at h
  convert h using 1
  funext p
  rw [edge_entry]
  ring

theorem line_neg (v : Plane) : line (-v) = line v := by
  ext w
  simp [line, or_comm]

theorem line_eq_iff {u v : Plane} : line u = line v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hu : u ∈ line u := by simp [line]
    rw [h] at hu
    simpa [line] using hu
  · rintro (rfl | rfl)
    · rfl
    · exact line_neg _

/-- The mark for one role, with fixed offsets and fixed vertex signs. -/
def lineMark (l r : Choice) (σ τ : ℝ) (s t : Bool) (x v : Plane) : Mat :=
  edge (l.frame σ s v) (r.frame τ t v) (chi x v)

theorem lineMark_unitary (l r : Choice) (σ τ : ℝ) (s t : Bool) (x v : Plane) :
    lineMark l r σ τ s t x v ∈ unitary Mat :=
  edge_unitary (S_unitary _) (S_unitary _) (norm_chi x v)

theorem lineMark_eq (l r : Choice) (σ τ : ℝ) (s t : Bool) (x : Plane)
    {u v : Plane} (hv : v ≠ 0) (h : line u = line v) :
    lineMark l r σ τ s t x u = lineMark l r σ τ s t x v := by
  rcases line_eq_iff.mp h with rfl | rfl
  · rfl
  · exact edge_neg l r σ τ s t x hv

/-- Scalar coefficient identities on the occurrences of each directed label,
for a single test with weights `f`. Both directions occur on the same fiber. -/
def ScalarIdentities {ι : Type*} (x v : ι → Plane) (f : ι → ℂ) : Prop :=
  ∀ a : Plane, a ≠ 0 →
    HasSum (fun p : {p // line (v p) = line a} => f p * chi (x p) a) 0

/-- Convert ordinary horizontal identities at the common squared length
into the fiber formulation using uniqueness of the label pair at that length. -/
theorem ScalarIdentities.of_occurrences {ι : Type*} {x v : ι → Plane} {f : ι → ℂ}
    (occ : ι → Set Plane) {d : ℝ} (hd : ∀ p, ‖v p‖ ^ 2 = d)
    (hpair : ∀ p a, a ≠ 0 → ‖a‖ ^ 2 = d → (a ∈ occ p ↔ a = v p ∨ a = -v p))
    (h : ∀ a : Plane, a ≠ 0 → ‖a‖ ^ 2 = d →
      HasSum (fun p : {p // a ∈ occ p} => f p * chi (x p) a) 0) :
    ScalarIdentities x v f := by
  intro a ha
  by_cases he : ‖a‖ ^ 2 = d
  · have eq : (fun p => line (v p) = line a) = (fun p => a ∈ occ p) := by
      funext p
      exact propext (eq_comm.trans (line_eq_iff.trans (hpair p a ha he).symm))
    rw [eq]
    exact h a ha he
  · have : IsEmpty {p // line (v p) = line a} := by
      refine ⟨fun p => he ?_⟩
      rcases line_eq_iff.mp p.property.symm with e | e <;> simp [e, hd]
    exact hasSum_empty

private theorem sum_zero_of_lines {ι : Type*} (v : ι → Plane) {f m : ι → ℂ}
    (hv : ∀ p, v p ≠ 0) (hf : Summable f) (hm : ∀ p, ‖m p‖ ≤ 1)
    (h : ∀ a : Plane, a ≠ 0 →
      HasSum (fun p : {p // line (v p) = line a} => f p * m p) 0) :
    HasSum (fun p => f p * m p) 0 := by
  let g (p : ι) := f p * m p
  have hg : Summable g := by
    apply Summable.of_norm_bounded hf.norm
    intro p
    unfold g
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hm p)
  let key (p : ι) := line (v p)
  have hzero (L : Set Plane) : (∑' p : key ⁻¹' {L}, g p) = 0 := by
    by_cases he : ∃ p, key p = L
    · obtain ⟨q, rfl⟩ := he
      exact (h (v q) (hv q)).tsum_eq
    · have : IsEmpty (key ⁻¹' {L}) := ⟨fun p => he ⟨p, p.property⟩⟩
      exact tsum_empty
  have hs := hg.hasSum.tsum_fiberwise key
  simp only [hzero] at hs
  exact (hs.unique hasSum_zero) ▸ hg.hasSum

/-- Fix one representative of each shortest label pair for the scalar mark. -/
def representative (v : Plane) : Plane := Classical.epsilon (fun w => w ∈ line v)

theorem line_representative (v : Plane) : line (representative v) = line v := by
  have he : ∃ w, w ∈ line v := ⟨v, by simp [line]⟩
  have h : representative v ∈ line v := Classical.epsilon_spec he
  exact line_eq_iff.mpr (by simpa [line] using h)

theorem scalarMark_hasSum_zero {ι : Type*} (x v : ι → Plane) (f : ι → ℂ)
    (hv : ∀ p, v p ≠ 0) (hf : Summable f) (h : ScalarIdentities x v f) :
    HasSum (fun p => f p * chi (x p) (representative (v p))) 0 := by
  refine sum_zero_of_lines v hv hf (fun _ => (norm_chi _ _).le) ?_
  intro a ha
  have hr : representative a ≠ 0 := by
    rcases line_eq_iff.mp (line_representative a) with e | e <;> simp [e, ha]
  have hs := h (representative a) hr
  rw [line_representative] at hs
  refine hs.congr_fun fun p => ?_
  unfold representative
  rw [p.property]

/-- Sum over all labels of one role. The fibers partition the sites, so
absolute summability of the test alone controls the matrix series. -/
theorem lineMark_hasSum_zero {ι : Type*} (x v : ι → Plane) (f : ι → ℂ)
    (hv : ∀ p, v p ≠ 0) (hf : Summable f) (h : ScalarIdentities x v f)
    (l r : Choice) (σ τ : ℝ) (s t : Bool) (i j : Fin 2) :
    HasSum (fun p => f p * lineMark l r σ τ s t (x p) (v p) i j) 0 := by
  refine sum_zero_of_lines v hv hf (fun p =>
    entry_norm_bound_of_unitary (lineMark_unitary l r σ τ s t (x p) (v p)) i j) ?_
  intro a ha
  have hn := h (-a) (neg_ne_zero.mpr ha)
  rw [line_neg] at hn
  simp_rw [chi_neg] at hn
  have hm := edge_hasSum_zero (l.frame σ s a) (r.frame τ t a)
    (fun p : {p // line (v p) = line a} => f p) (fun p => chi (x p) a)
    (h a ha) hn i j
  refine hm.congr_fun fun p => ?_
  rw [lineMark_eq l r σ τ s t (x p) ha p.property]
  rfl

/-! ### Interface for the sampling argument

`Frames` stores just the three choices on the reference triangle.
Each of its marks is evaluated using only the label for that role and the
horizontal site. In particular the three scalar tests may be different. -/

structure Frames where
  c₀ : Choice
  c₁ : Choice
  c₂ : Choice

namespace Frames

variable (F : Frames)

/-- The input label for U is the image of v. -/
def U (x a : Plane) (b : Signs) : Mat :=
  lineMark F.c₁ F.c₀ F.c₁.offset 0 b.2.1 b.1 x a

/-- The input label for V is the image of w. -/
def V (x a : Plane) (b : Signs) : Mat :=
  lineMark F.c₂ F.c₀ 0 F.c₀.offset b.2.2 b.1 x a

/-- The input label for W is the image of v - w. -/
def W (x a : Plane) (b : Signs) : Mat :=
  lineMark F.c₁ F.c₂.supplement 0 F.c₂.supplement.offset b.2.1 b.2.2 x a

theorem U_unitary (x a : Plane) (b : Signs) : F.U x a b ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  lineMark_unitary _ _ _ _ _ _ _ _

theorem V_unitary (x a : Plane) (b : Signs) : F.V x a b ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  lineMark_unitary _ _ _ _ _ _ _ _

theorem W_unitary (x a : Plane) (b : Signs) : F.W x a b ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  lineMark_unitary _ _ _ _ _ _ _ _

theorem U_neg (x : Plane) {a : Plane} (ha : a ≠ 0) (b : Signs) :
    F.U x (-a) b = F.U x a b :=
  edge_neg F.c₁ F.c₀ _ _ _ _ x ha

theorem V_neg (x : Plane) {a : Plane} (ha : a ≠ 0) (b : Signs) :
    F.V x (-a) b = F.V x a b :=
  edge_neg F.c₂ F.c₀ _ _ _ _ x ha

theorem W_neg (x : Plane) {a : Plane} (ha : a ≠ 0) (b : Signs) :
    F.W x (-a) b = F.W x a b :=
  edge_neg F.c₁ F.c₂.supplement _ _ _ _ x ha

/-- The second sampling test uses this corrected V with the transported
vectors v and w as inputs. -/
def V' (x v w : Plane) (b : Signs) : Mat := (F.W x (v - w) b)ᴴ * F.U x v b

theorem V'_unitary (x v w : Plane) (b : Signs) :
    F.V' x v w b ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  corrected_unitary (F.U_unitary x v b) (F.W_unitary x (v - w) b)

theorem U_mul_V'_adj (x v w : Plane) (b : Signs) :
    F.U x v b * (F.V' x v w b)ᴴ = F.W x (v - w) b :=
  corrected_product (F.U_unitary x v b) _

theorem hsSq_V'_sub_V (x v w : Plane) (b : Signs) :
    hsSq (F.V' x v w b - F.V x w b) =
      hsSq (F.U x v b * (F.V x w b)ᴴ - F.W x (v - w) b) :=
  hsSq_error_V _ (F.V_unitary x w b) (F.W_unitary x (v - w) b)

variable {ι : Type*} {x a : ι → Plane} {f : ι → ℂ}

theorem U_hasSum_zero (ha : ∀ p, a p ≠ 0) (hf : Summable f)
    (h : ScalarIdentities x a f) (b : Signs) (i j : Fin 2) :
    HasSum (fun p => f p * F.U (x p) (a p) b i j) 0 :=
  lineMark_hasSum_zero x a f ha hf h F.c₁ F.c₀ _ _ _ _ i j

theorem V_hasSum_zero (ha : ∀ p, a p ≠ 0) (hf : Summable f)
    (h : ScalarIdentities x a f) (b : Signs) (i j : Fin 2) :
    HasSum (fun p => f p * F.V (x p) (a p) b i j) 0 :=
  lineMark_hasSum_zero x a f ha hf h F.c₂ F.c₀ _ _ _ _ i j

theorem W_hasSum_zero (ha : ∀ p, a p ≠ 0) (hf : Summable f)
    (h : ScalarIdentities x a f) (b : Signs) (i j : Fin 2) :
    HasSum (fun p => f p * F.W (x p) (a p) b i j) 0 :=
  lineMark_hasSum_zero x a f ha hf h F.c₁ F.c₂.supplement _ _ _ _ i j

end Frames

theorem card_signs : Fintype.card Signs = 8 := by
  simp [Signs]

/-- The odd-multiplier approximations at the three vertices give a single
family of marks for *all* sites and orthogonal images. Use radii `δⱼ + ε`.
The normalization here is the number of sign choices, as in finite sampling. -/
theorem exists_frames {v w : Plane} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    {r₀ r₁ r₂ : ℝ}
    (h₀ : ∃ ℓ k : ℤ, Odd ℓ ∧ |ℓ * angle v w - k * π| ≤ r₀)
    (h₁ : ∃ ℓ k : ℤ, Odd ℓ ∧ |ℓ * angle (-v) (w - v) - k * π| ≤ r₁)
    (h₂ : ∃ ℓ k : ℤ, Odd ℓ ∧ |ℓ * angle (-w) (v - w) - k * π| ≤ r₂)
    (hr₀ : r₀ ≤ π) (hr₁ : r₁ ≤ π) (hr₂ : r₂ ≤ π) :
    ∃ F : Frames, ∀ (T : Plane ≃ₗᵢ[ℝ] Plane) (x : Plane),
      (∑ b : Signs, hsSq (F.U x (T v) b * (F.V x (T w) b)ᴴ - F.W x (T v - T w) b)) /
        (Fintype.card Signs : ℝ) ≤ budget r₀ r₁ r₂ := by
  obtain ⟨l₀, k₀, ho₀, ha₀⟩ := h₀
  obtain ⟨l₁, k₁, ho₁, ha₁⟩ := h₁
  obtain ⟨l₂, k₂, ho₂, ha₂⟩ := h₂
  let c₀ : Choice := ⟨l₀, k₀, ho₀⟩
  let c₁ : Choice := ⟨l₁, k₁, ho₁⟩
  let c₂ : Choice := ⟨l₂, k₂, ho₂⟩
  refine ⟨⟨c₀, c₁, c₂⟩, fun T x => ?_⟩
  rw [card_signs, Nat.cast_ofNat]
  exact average_error_isometry c₀ c₁ c₂ hv hw hvw ha₀ ha₁ ha₂ hr₀ hr₁ hr₂ T x

end Layers.Marks
