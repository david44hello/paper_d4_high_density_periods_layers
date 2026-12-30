-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.PartIII_Geometry
public import Rotations.Poisson2D
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Part II.1: Horizontal averaging, dual basis, and transverse weighted measures
Version 1.00. Proves uniform period-minimum lower bounds, compactness of layer shapes,
local count bounds, transverse simplicity & uniform separation, and horizontal averaging
yielding the unweighted transverse gap `ν̂ = δ₀` on `B₁°` and marked gaps `λ̂_a = 0` on `B_{h_a}°`.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartIIHorizontal

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

/-- Explicit reciprocal (dual) basis of a linearly independent `b : Frame2` in `ℝ²`. -/
def dualBasis2 (b : Frame2) : Frame2 :=
  let d := det2 b
  ![WithLp.toLp 2 ![b 1 1 / d, -b 1 0 / d],
    WithLp.toLp 2 ![-b 0 1 / d, b 0 0 / d]]

/-- `dualBasis2 b` generates `DualLattice2 b` and has area `(area2 b)⁻¹`. -/
theorem dualBasis2_spec (b : Frame2) (hb : LinearIndependent ℝ b) :
    LinearIndependent ℝ (dualBasis2 b) ∧
    Lattice2 (dualBasis2 b) = DualLattice2 b ∧
    area2 (dualBasis2 b) = (area2 b)⁻¹ ∧
    (∀ i j : Fin 2, ⟪dualBasis2 b i, b j⟫_ℝ = if i = j then 1 else 0) := by
  have hd : det2 b ≠ 0 := by
    intro hdet
    have hb0_ne : b 0 ≠ 0 := hb.ne_zero 0
    rw [Fintype.linearIndependent_iff] at hb
    by_cases h00 : b 0 0 ≠ 0 ∨ b 1 0 ≠ 0
    · let g : Fin 2 → ℝ := ![b 1 0, -b 0 0]
      have hsum : ∑ i : Fin 2, g i • b i = 0 := by
        ext j; fin_cases j
        · simp [g, Fin.sum_univ_two]; ring
        · simp only [g, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
          dsimp [det2] at hdet; linarith
      have h0 := hb g hsum 0; have h1 := hb g hsum 1
      simp [g] at h0 h1
      rcases h00 with h | h <;> exact h (by assumption)
    · push Not at h00
      let g : Fin 2 → ℝ := ![b 1 1, -b 0 1]
      have hsum : ∑ i : Fin 2, g i • b i = 0 := by
        ext j; fin_cases j
        · simp [g, Fin.sum_univ_two, h00.1, h00.2]
        · simp only [g, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]; ring
      have h0 := hb g hsum 0; have h1 := hb g hsum 1
      simp [g] at h0 h1
      exact hb0_ne (by ext j; fin_cases j <;> [exact h00.1; exact h1])
  have hbiorth : ∀ i j : Fin 2, ⟪dualBasis2 b i, b j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    have hne : b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0 := hd
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, dualBasis2, det2, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : b 0 0 * (b 1 1 / (b 0 0 * b 1 1 - b 0 1 * b 1 0)) +
          b 0 1 * (-(b 1 0) / (b 0 0 * b 1 1 - b 0 1 * b 1 0)) =
          (b 0 0 * b 1 1 - b 0 1 * b 1 0) / (b 0 0 * b 1 1 - b 0 1 * b 1 0) := by ring
      rw [this, div_self hne]
    · simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, ↓reduceIte, dualBasis2, det2,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte, dualBasis2, det2,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.mk_one, ↓reduceIte, dualBasis2, det2, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : b 1 0 * (-(b 0 1) / (b 0 0 * b 1 1 - b 0 1 * b 1 0)) +
          b 1 1 * (b 0 0 / (b 0 0 * b 1 1 - b 0 1 * b 1 0)) =
          (b 0 0 * b 1 1 - b 0 1 * b 1 0) / (b 0 0 * b 1 1 - b 0 1 * b 1 0) := by ring
      rw [this, div_self hne]
  have harea : area2 (dualBasis2 b) = (area2 b)⁻¹ := by
    have hdet_dual : det2 (dualBasis2 b) = (det2 b)⁻¹ := by
      have hne : b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0 := hd
      simp only [det2, dualBasis2, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : b 1 1 / (b 0 0 * b 1 1 - b 0 1 * b 1 0) * (b 0 0 / (b 0 0 * b 1 1 - b 0 1 * b 1 0)) -
          -(b 1 0) / (b 0 0 * b 1 1 - b 0 1 * b 1 0) * (-(b 0 1) / (b 0 0 * b 1 1 - b 0 1 * b 1 0)) =
          (b 0 0 * b 1 1 - b 0 1 * b 1 0) / ((b 0 0 * b 1 1 - b 0 1 * b 1 0) * (b 0 0 * b 1 1 - b 0 1 * b 1 0)) := by
        rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]; congr 1; ring
      rw [this, div_mul_eq_div_div, div_self hne, one_div]
    rw [area2, area2, hdet_dual, abs_inv]
  have hindep : LinearIndependent ℝ (dualBasis2 b) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hinner := congrArg (fun v : E2 => ⟪v, b i⟫_ℝ) hg
    simp only [sum_inner, inner_smul_left, conj_trivial, hbiorth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_zero_left] at hinner
    exact hinner
  have hlat : Lattice2 (dualBasis2 b) = DualLattice2 b := by
    ext a; constructor
    · rintro ⟨m, rfl⟩ n
      refine ⟨m 0 * n 0 + m 1 * n 1, ?_⟩
      simp only [shift2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hbiorth, ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero,
        add_zero, zero_add, Int.cast_add, Int.cast_mul]; ring
    · intro ha
      obtain ⟨m0, hm0⟩ := ha ![1, 0]
      obtain ⟨m1, hm1⟩ := ha ![0, 1]
      simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
        one_smul, zero_smul, add_zero, zero_add] at hm0 hm1
      refine ⟨![m0, m1], ?_⟩
      have h0 : ⟪shift2 (dualBasis2 b) ![m0, m1] - a, b 0⟫_ℝ = 0 := by
        rw [inner_sub_left, hm0]
        simp only [shift2, inner_add_left, inner_smul_left, conj_trivial, hbiorth,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
          add_zero, sub_self]
      have h1 : ⟪shift2 (dualBasis2 b) ![m0, m1] - a, b 1⟫_ℝ = 0 := by
        rw [inner_sub_left, hm1]
        simp only [shift2, inner_add_left, inner_smul_left, conj_trivial, hbiorth,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
          zero_add, sub_self]
      set d := shift2 (dualBasis2 b) ![m0, m1] - a
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two] at h0 h1
      have hd0 : d 0 * det2 b = 0 := by
        dsimp [det2]; linear_combination b 1 1 * h0 - b 0 1 * h1
      have hd1 : d 1 * det2 b = 0 := by
        dsimp [det2]; linear_combination -b 1 0 * h0 + b 0 0 * h1
      have hz : d = 0 := by
        ext j; fin_cases j
        · exact (mul_eq_zero.mp hd0).resolve_right hd
        · exact (mul_eq_zero.mp hd1).resolve_right hd
      exact sub_eq_zero.mp hz
  exact ⟨hindep, hlat, harea, hbiorth⟩

/-- Horizontal phase mark `m_a(l) = exp(2π i ⟨a, x_l⟩)` on layer `l`. -/
def layerMark {X : Config} (D : PlanarLayerDecomp X) (a : E2) (l : D.Layer) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (⟪a, D.offset l⟫_ℝ : ℂ))

/-- Layer weight `ω_l = 2 / area2(D.basis l) = 1 / u_l`. -/
def layerWeight {X : Config} (D : PlanarLayerDecomp X) (l : D.Layer) : ℝ :=
  2 / area2 (D.basis l)

/-- Summary of Part II.1 horizontal averaging and separation properties for a
translation-bounded unit-gap superposition of planar Bravais layers of areas `≤ 2`. -/
structure TransverseData {X : Config} (D : PlanarLayerDecomp X) : Prop where
  inj : Function.Injective D.transverse
  sep : ∃ δ : ℝ, 0 < δ ∧ ∀ l₁ l₂, l₁ ≠ l₂ → δ ≤ ‖D.transverse l₁ - D.transverse l₂‖
  weight_bounds : ∃ W : ℝ, ∀ l, 1 ≤ layerWeight D l ∧ layerWeight D l ≤ W
  local_finite : ∀ r : ℝ, {l : D.Layer | ‖D.transverse l‖ < r}.Finite
  local_count : ∃ N : ℕ, ∀ t : E2,
    (Set.Finite.toFinset (local_finite (1 + ‖t‖)) |>.filter
      (fun l => ‖D.transverse l + t‖ < 1)).card ≤ N
  unweighted_gap :
    ∀ f : 𝓢(E2, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E2) 1 →
      HasSum (fun l : D.Layer => (layerWeight D l : ℂ) * (𝓕 f) (D.transverse l)) (f 0)
  marked_gap :
    ∀ a : E2, a ≠ 0 →
      ∀ f : 𝓢(E2, ℂ), HasCompactSupport f →
        tsupport f ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖a‖ ^ 2))) →
        HasSum (fun l : D.Layer =>
          if a ∈ DualLattice2 (D.basis l) then
            (layerWeight D l : ℂ) * layerMark D a l * (𝓕 f) (D.transverse l)
          else 0) 0

private lemma embed4_norm_sq (x y : E2) : ‖embed4 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  ring

private lemma embed4_add (x₁ x₂ y₁ y₂ : E2) :
    embed4 (x₁ + x₂) (y₁ + y₂) = embed4 x₁ y₁ + embed4 x₂ y₂ := by
  ext i; fin_cases i <;> simp [embed4]

private lemma embed4_neg (x y : E2) :
    embed4 (-x) (-y) = -embed4 x y := by
  ext i; fin_cases i <;> simp [embed4]

private lemma embed4_norm_le (x y : E2) : ‖embed4 x y‖ ≤ ‖x‖ + ‖y‖ := by
  have hsq : ‖embed4 x y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [embed4_norm_sq]; nlinarith [norm_nonneg x, norm_nonneg y]
  nlinarith [hsq, norm_nonneg (embed4 x y), norm_nonneg x, norm_nonneg y]

private lemma shift2_injective {b : Frame2} (hb : LinearIndependent ℝ b) :
    Function.Injective (shift2 b) := by
  intro n₁ n₂ h
  have hsub : shift2 b (n₁ - n₂) = 0 := by
    have : shift2 b (n₁ - n₂) = shift2 b n₁ - shift2 b n₂ := by
      simp only [shift2, Pi.sub_apply, Int.cast_sub, sub_smul]; abel
    rw [this, h, sub_self]
  rw [Fintype.linearIndependent_iff] at hb
  have hsum : ∑ i : Fin 2, ((n₁ i - n₂ i : ℤ) : ℝ) • b i = 0 := by
    simpa [shift2, Fin.sum_univ_two] using hsub
  ext i
  have hi := hb (fun j => ((n₁ j - n₂ j : ℤ) : ℝ)) hsum i
  have hi' : n₁ i - n₂ i = 0 := by exact_mod_cast hi
  omega

/-- Uniform horizontal period minimum `δ_H = 1 / (N + 1)` from `X.TranslationBounded`. -/
private lemma layer_period_min {X : Config} {N : ℕ}
    (hN : ∀ t : E4, ((X.translate t).window 1).card ≤ N)
    (D : PlanarLayerDecomp X) (l : D.Layer) (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    1 / ((N : ℝ) + 1) ≤ ‖shift2 (D.basis l) n‖ := by
  have hne : shift2 (D.basis l) n ≠ 0 := by
    intro h0
    exact hn (shift2_injective (D.indep l) (h0.trans (by simp [shift2])))
  let t0 : E4 := -D.orient (embed4 (D.offset l) (D.transverse l))
  let Y : Config := X.translate t0
  let z : ℕ → Fin 2 → ℤ := fun k i => (k : ℤ) * n i
  have hz : ∀ k : ℕ, shift2 (D.basis l) (z k) = (k : ℝ) • shift2 (D.basis l) n := fun k => by
    simp only [z, shift2, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]
  have hzi : Function.Injective z := by
    intro k₁ k₂ h
    have h1 : (k₁ : ℝ) • shift2 (D.basis l) n = (k₂ : ℝ) • shift2 (D.basis l) n := by
      rw [← hz k₁, ← hz k₂, h]
    exact_mod_cast smul_left_injective ℝ hne h1
  let f : ℕ → Y.Site := fun k => D.label (l, z k)
  have hf_inj : Function.Injective f := fun k₁ k₂ h =>
    hzi (Prod.mk.inj (D.label.injective h)).2
  have hf_norm : ∀ k : ℕ, ‖Y.pos (f k)‖ = (k : ℝ) * ‖shift2 (D.basis l) n‖ := fun k => by
    change ‖X.pos (D.label (l, z k)) + t0‖ = _
    rw [D.sites l (z k)]
    dsimp only [t0]
    rw [← map_neg, ← map_add, LinearIsometryEquiv.norm_map, ← embed4_neg, ← embed4_add]
    have hx : D.offset l + shift2 (D.basis l) (z k) + -D.offset l = shift2 (D.basis l) (z k) := by abel
    have hy : D.transverse l + -D.transverse l = 0 := add_neg_cancel _
    rw [hx, hy, hz k]
    have hsq : ‖embed4 ((k : ℝ) • shift2 (D.basis l) n) 0‖ ^ 2 =
        ((k : ℝ) * ‖shift2 (D.basis l) n‖) ^ 2 := by
      rw [embed4_norm_sq, norm_zero, zero_pow (by decide), add_zero,
        norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    nlinarith [hsq, norm_nonneg (embed4 ((k : ℝ) • shift2 (D.basis l) n) 0),
      mul_nonneg (Nat.cast_nonneg k) (norm_nonneg (shift2 (D.basis l) n))]
  by_contra hlt
  push Not at hlt
  have hmul : ((N : ℝ) + 1) * ‖shift2 (D.basis l) n‖ < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mp hlt
  have hcard : N + 1 ≤ (Y.window 1).card := by
    rw [← Finset.card_range (N + 1)]
    refine Finset.card_le_card_of_injOn f ?_ hf_inj.injOn
    intro k hk
    have hk' : (k : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Finset.mem_range.mp hk
    rw [Finset.mem_coe, Config.window, Set.Finite.mem_toFinset]
    change ‖Y.pos (f k)‖ < 1
    rw [hf_norm k]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk'.le (norm_nonneg _)) hmul
  exact Nat.not_succ_le_self N (hcard.trans (hN t0))

/-- Uniform area lower bound, covering radius, and dual-lattice spacing from period minimum
`δ > 0` and area upper bound `area2 b ≤ 2`. -/
private lemma layer_reduced_bounds {b : Frame2} (hb : LinearIndependent ℝ b)
    (harea_hi : area2 b ≤ 2) {δ : ℝ} (hδ : 0 < δ)
    (hmin : ∀ n : Fin 2 → ℤ, n ≠ 0 → δ ≤ ‖shift2 b n‖) :
    Real.sqrt 3 / 2 * δ ^ 2 ≤ area2 b ∧
    (∀ x : E2, ∃ n : Fin 2 → ℤ, ‖x + shift2 b n‖ ≤ 4 / (Real.sqrt 3 * δ)) ∧
    (∀ a ∈ DualLattice2 b, a ≠ 0 → Real.sqrt 3 * δ / 4 ≤ ‖a‖) := by
  obtain ⟨R, hR_area⟩ := PartIIIGeometry.exists_reduced_basis b hb
  have hv_ge : δ ≤ ‖R.v‖ := by
    have hv_mem : R.v ∈ Lattice2 b := R.gen.subset ⟨![1, 0], by simp [shift2]⟩
    obtain ⟨n, hn⟩ := hv_mem
    have hn0 : n ≠ 0 := by
      intro h0; rw [h0] at hn; simp [shift2] at hn
      have hp := R.v_pos; rw [← hn, norm_zero] at hp; linarith
    rw [← hn]; exact hmin n hn0
  have hw_ge : ‖R.v‖ ≤ ‖R.w‖ := by
    nlinarith [R.le_vw, R.v_pos, norm_nonneg R.w]
  have hdet_sq : (area2 b) ^ 2 = ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 - ⟪R.v, R.w⟫_ℝ ^ 2 := by
    rw [← hR_area, area2, sq_abs]
    simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]
    ring
  have hdet_lb_vw : (3 / 4 : ℝ) * ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 ≤ (area2 b) ^ 2 := by
    rw [hdet_sq]
    have h1 : ⟪R.v, R.w⟫_ℝ ^ 2 ≤ (‖R.v‖ ^ 2 / 2) ^ 2 := by
      nlinarith [R.inner_nonneg, R.inner_le_half]
    have h2 : ‖R.v‖ ^ 4 ≤ ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 := by nlinarith [R.le_vw, sq_nonneg ‖R.v‖]
    nlinarith [h1, h2]
  have harea_nn : 0 ≤ area2 b := abs_nonneg _
  have harea_vw : Real.sqrt 3 / 2 * (‖R.v‖ * ‖R.w‖) ≤ area2 b := by
    have hsq : (Real.sqrt 3 / 2 * (‖R.v‖ * ‖R.w‖)) ^ 2 ≤ (area2 b) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      nlinarith [hdet_lb_vw]
    nlinarith [hsq, harea_nn, mul_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)
      (mul_nonneg (norm_nonneg R.v) (norm_nonneg R.w))]
  have harea_lo : Real.sqrt 3 / 2 * δ ^ 2 ≤ area2 b := by
    have h1 : δ ^ 2 ≤ ‖R.v‖ * ‖R.w‖ := by nlinarith [hv_ge, hw_ge, hδ]
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) harea_vw
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw_le : ‖R.w‖ ≤ 4 / (Real.sqrt 3 * δ) := by
    rw [le_div_iff₀ (mul_pos hsqrt3_pos hδ)]
    have h1 : Real.sqrt 3 / 2 * (δ * ‖R.w‖) ≤ area2 b := by
      have : δ * ‖R.w‖ ≤ ‖R.v‖ * ‖R.w‖ := mul_le_mul_of_nonneg_right hv_ge (norm_nonneg R.w)
      exact le_trans (mul_le_mul_of_nonneg_left this (by positivity)) harea_vw
    linarith [h1, harea_hi]
  have hv_le : ‖R.v‖ ≤ 4 / (Real.sqrt 3 * δ) := le_trans hw_ge hw_le
  refine ⟨harea_lo, ?_, ?_⟩
  · -- Covering radius `4 / (√3 * δ)`
    intro x
    have hdet_ne : det2 ![R.v, R.w] ≠ 0 := by
      intro h0
      have ha0 : area2 b = 0 := by rw [← hR_area, area2, h0, abs_zero]
      have : 0 < Real.sqrt 3 / 2 * δ ^ 2 := by positivity
      linarith [harea_lo]
    set c0 : ℝ := det2 ![-x, R.w] / det2 ![R.v, R.w]
    set c1 : ℝ := det2 ![R.v, -x] / det2 ![R.v, R.w]
    have hdecomp : -x = c0 • R.v + c1 • R.w := by
      have hdet_ne' : det2 ![R.v, R.w] ≠ 0 := hdet_ne
      ext j; fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, c0, c1, PiLp.neg_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul];
         field_simp [hdet_ne']; dsimp [det2]; ring)
    set m0 : ℤ := Int.floor (c0 + 1 / 2)
    set m1 : ℤ := Int.floor (c1 + 1 / 2)
    have hm0 : |(m0 : ℝ) - c0| ≤ 1 / 2 := by
      have h1 := Int.floor_le (c0 + 1 / 2)
      have h2 := Int.lt_floor_add_one (c0 + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    have hm1 : |(m1 : ℝ) - c1| ≤ 1 / 2 := by
      have h1 := Int.floor_le (c1 + 1 / 2)
      have h2 := Int.lt_floor_add_one (c1 + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    have hmem : shift2 ![R.v, R.w] ![m0, m1] ∈ Lattice2 b :=
      R.gen.subset ⟨![m0, m1], rfl⟩
    obtain ⟨n, hn⟩ := hmem
    refine ⟨n, ?_⟩
    have hdiff : x + shift2 b n = ((m0 : ℝ) - c0) • R.v + ((m1 : ℝ) - c1) • R.w := by
      rw [hn]
      have hx_eq : x = -(c0 • R.v + c1 • R.w) := by rw [← hdecomp, neg_neg]
      rw [hx_eq]
      simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, sub_smul]
      abel
    rw [hdiff]
    calc ‖((m0 : ℝ) - c0) • R.v + ((m1 : ℝ) - c1) • R.w‖
        ≤ ‖((m0 : ℝ) - c0) • R.v‖ + ‖((m1 : ℝ) - c1) • R.w‖ := norm_add_le _ _
      _ = |(m0 : ℝ) - c0| * ‖R.v‖ + |(m1 : ℝ) - c1| * ‖R.w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (1 / 2) * (4 / (Real.sqrt 3 * δ)) + (1 / 2) * (4 / (Real.sqrt 3 * δ)) := by
          gcongr
      _ = 4 / (Real.sqrt 3 * δ) := by ring
  · -- Uniform dual spacing `√3 * δ / 4 ≤ ‖a‖`
    intro a ha ha0
    have hv_mem : R.v ∈ Lattice2 b := R.gen.subset ⟨![1, 0], by simp [shift2]⟩
    have hw_mem : R.w ∈ Lattice2 b := R.gen.subset ⟨![0, 1], by simp [shift2]⟩
    obtain ⟨nv, hnv⟩ := hv_mem
    obtain ⟨nw, hnw⟩ := hw_mem
    obtain ⟨kv, hkv⟩ := ha nv
    obtain ⟨kw, hkw⟩ := ha nw
    rw [hnv] at hkv; rw [hnw] at hkw
    have hnotboth : kv ≠ 0 ∨ kw ≠ 0 := by
      by_contra hboth; push Not at hboth
      rw [hboth.1, Int.cast_zero] at hkv
      rw [hboth.2, Int.cast_zero] at hkw
      have hdet_ne : det2 ![R.v, R.w] ≠ 0 := by
        intro h0
        have ha0' : area2 b = 0 := by rw [← hR_area, area2, h0, abs_zero]
        have : 0 < Real.sqrt 3 / 2 * δ ^ 2 := by positivity
        linarith [harea_lo]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two] at hkv hkw
      have ha_0 : a 0 * det2 ![R.v, R.w] = 0 := by
        simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination R.w 1 * hkv - R.v 1 * hkw
      have ha_1 : a 1 * det2 ![R.v, R.w] = 0 := by
        simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -R.w 0 * hkv + R.v 0 * hkw
      apply ha0; ext j; fin_cases j
      · exact (mul_eq_zero.mp ha_0).resolve_right hdet_ne
      · exact (mul_eq_zero.mp ha_1).resolve_right hdet_ne
    have h1_le : (1 : ℝ) ≤ ‖a‖ * (4 / (Real.sqrt 3 * δ)) := by
      rcases hnotboth with hkv0 | hkw0
      · have h1 : (1 : ℝ) ≤ |(kv : ℝ)| := by exact_mod_cast Int.one_le_abs hkv0
        have h2 : |⟪a, R.v⟫_ℝ| ≤ ‖a‖ * ‖R.v‖ := abs_real_inner_le_norm a R.v
        rw [hkv] at h2
        exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left hv_le (norm_nonneg a)))
      · have h1 : (1 : ℝ) ≤ |(kw : ℝ)| := by exact_mod_cast Int.one_le_abs hkw0
        have h2 : |⟪a, R.w⟫_ℝ| ≤ ‖a‖ * ‖R.w‖ := abs_real_inner_le_norm a R.w
        rw [hkw] at h2
        exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left hw_le (norm_nonneg a)))
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hmul := mul_le_mul_of_nonneg_right h1_le (mul_pos hsqrt3_pos hδ).le
    rw [mul_assoc, div_mul_cancel₀ _ (mul_pos hsqrt3_pos hδ).ne'] at hmul
    linarith

/-- Summability of a 2D Schwartz function over a locally finite, translation-bounded layer family. -/
private lemma summable_layer_schwartz {X : Config} {D : PlanarLayerDecomp X}
    (hfin : ∀ r : ℝ, {l : D.Layer | ‖D.transverse l‖ < r}.Finite)
    {M : ℕ} (hcount : ∀ t : E2,
      ((hfin (1 + ‖t‖)).toFinset.filter (fun l => ‖D.transverse l + t‖ < 1)).card ≤ M)
    (g : 𝓢(E2, ℂ)) :
    Summable fun l : D.Layer => ‖g (D.transverse l)‖ := by
  obtain ⟨C, hC, hle⟩ := Poisson2D.schwartz_norm_le_rpow_neg6 g
  -- Group layers by integer grid cells `z : Fin 2 → ℤ` containing `D.transverse l`
  let cell (l : D.Layer) : Fin 2 → ℤ := fun i => Int.floor (D.transverse l i)
  have hcell_dist : ∀ l : D.Layer,
      ‖D.transverse l - WithLp.toLp 2 ![(cell l 0 : ℝ), (cell l 1 : ℝ)]‖ < Real.sqrt 2 := by
    intro l
    have h0 : 0 ≤ D.transverse l 0 - (cell l 0 : ℝ) ∧ D.transverse l 0 - (cell l 0 : ℝ) < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    have h1 : 0 ≤ D.transverse l 1 - (cell l 1 : ℝ) ∧ D.transverse l 1 - (cell l 1 : ℝ) < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
    have hsq : ‖D.transverse l - WithLp.toLp 2 ![(cell l 0 : ℝ), (cell l 1 : ℝ)]‖ ^ 2 < 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      nlinarith [h0.1, h0.2, h1.1, h1.2]
    nlinarith [hsq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2,
      norm_nonneg (D.transverse l - WithLp.toLp 2 ![(cell l 0 : ℝ), (cell l 1 : ℝ)])]
  -- Each unit square `[z 0, z 0 + 1) × [z 1, z 1 + 1)` is covered by 1 ball of radius 1 centered at `(z 0 + 1/2, z 1 + 1/2)`!
  have hcell_card : ∀ z : Fin 2 → ℤ,
      ({l : D.Layer | cell l = z}).Finite ∧
      ({l : D.Layer | cell l = z}).ncard ≤ M := by
    intro z
    let c : E2 := WithLp.toLp 2 ![(z 0 : ℝ) + 1 / 2, (z 1 : ℝ) + 1 / 2]
    let S := (hfin (1 + ‖-c‖)).toFinset.filter (fun l => ‖D.transverse l + (-c)‖ < 1)
    have hsub : {l : D.Layer | cell l = z} ⊆ (S : Set D.Layer) := by
      intro l hl
      have h0 : |D.transverse l 0 - ((z 0 : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        have ha : (z 0 : ℝ) ≤ D.transverse l 0 := by rw [← hl]; exact Int.floor_le _
        have hb : D.transverse l 0 < (z 0 : ℝ) + 1 := by rw [← hl]; exact Int.lt_floor_add_one _
        rw [abs_le]; constructor <;> linarith
      have h1 : |D.transverse l 1 - ((z 1 : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        have ha : (z 1 : ℝ) ≤ D.transverse l 1 := by rw [← hl]; exact Int.floor_le _
        have hb : D.transverse l 1 < (z 1 : ℝ) + 1 := by rw [← hl]; exact Int.lt_floor_add_one _
        rw [abs_le]; constructor <;> linarith
      have hlt1 : ‖D.transverse l + (-c)‖ < 1 := by
        have hsq : ‖D.transverse l + (-c)‖ ^ 2 ≤ 1 / 2 := by
          simp only [c, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, PiLp.neg_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
          have hs0 : (D.transverse l 0 - ((z 0 : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by
            rw [← sq_abs]; nlinarith [h0, abs_nonneg (D.transverse l 0 - ((z 0 : ℝ) + 1 / 2))]
          have hs1 : (D.transverse l 1 - ((z 1 : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by
            rw [← sq_abs]; nlinarith [h1, abs_nonneg (D.transverse l 1 - ((z 1 : ℝ) + 1 / 2))]
          nlinarith [hs0, hs1]
        nlinarith [hsq, norm_nonneg (D.transverse l + (-c))]
      have hnorm_l : ‖D.transverse l‖ < 1 + ‖-c‖ := by
        have htri := norm_sub_le (D.transverse l + (-c)) (-c)
        simp only [add_sub_cancel_right] at htri
        linarith
      simp only [S, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact ⟨hnorm_l, hlt1⟩
    refine ⟨S.finite_toSet.subset hsub, ?_⟩
    calc ({l : D.Layer | cell l = z}).ncard
        ≤ (S : Set D.Layer).ncard := Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
      _ ≤ M := hcount (-c)
  -- Bound each term by the cell value `C * (1 + √2)^6 * (1 + ‖z‖)^(-6)` and sum over fibers `cell ⁻¹' {z}`
  have hfiber_sum : Summable fun z : Fin 2 → ℤ =>
      ∑' l : {l : D.Layer // cell l = z}, ‖g (D.transverse l.1)‖ := by
    have hdom_z : Summable fun z : Fin 2 → ℤ =>
        (M : ℝ) * (C * (1 + Real.sqrt 2) ^ 6 * ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) :=
      (Poisson2D.summable_int2_prod_rpow.mul_left (C * (1 + Real.sqrt 2) ^ 6)).mul_left (M : ℝ)
    refine Summable.of_nonneg_of_le (fun z => tsum_nonneg fun _ => norm_nonneg _) (fun z => ?_) hdom_z
    haveI : Fintype {l : D.Layer // cell l = z} := (hcell_card z).1.fintype
    rw [tsum_fintype]
    have hterm : ∀ l : {l : D.Layer // cell l = z},
        ‖g (D.transverse l.1)‖ ≤
          C * (1 + Real.sqrt 2) ^ 6 * ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
      intro l
      refine le_trans (hle (D.transverse l.1)) ?_
      set zv : E2 := WithLp.toLp 2 ![(z 0 : ℝ), (z 1 : ℝ)]
      have hdist : ‖D.transverse l.1 - zv‖ < Real.sqrt 2 := by
        simpa [zv, l.2] using hcell_dist l.1
      have htri : ‖zv‖ ≤ ‖D.transverse l.1‖ + Real.sqrt 2 := by
        have := norm_sub_le (D.transverse l.1) (D.transverse l.1 - zv)
        simp only [sub_sub_cancel] at this; linarith
      have hmul : 1 + ‖zv‖ ≤ (1 + ‖D.transverse l.1‖) * (1 + Real.sqrt 2) := by
        nlinarith [htri, norm_nonneg (D.transverse l.1), Real.sqrt_nonneg 2]
      have hz0 : |(z 0 : ℝ)| ≤ ‖zv‖ := by
        have := PiLp.norm_apply_le zv 0; simpa [zv, Real.norm_eq_abs] using this
      have hz1 : |(z 1 : ℝ)| ≤ ‖zv‖ := by
        have := PiLp.norm_apply_le zv 1; simpa [zv, Real.norm_eq_abs] using this
      have hprod_le : (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) ≤ (1 + ‖zv‖) ^ 2 := by
        nlinarith [hz0, hz1, abs_nonneg (z 0 : ℝ), abs_nonneg (z 1 : ℝ), norm_nonneg zv]
      have hpow : ((1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|)) ^ 2 ≤
          ((1 + ‖D.transverse l.1‖) * (1 + Real.sqrt 2)) ^ 6 := by
        have h1 : ((1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|)) ^ 2 ≤ (1 + ‖zv‖) ^ 4 := by
          have ha : 0 ≤ (1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|) := by positivity
          nlinarith [hprod_le, ha]
        have h2 : (1 + ‖zv‖) ^ 4 ≤ (1 + ‖zv‖) ^ 6 := by
          have hv1 : 1 ≤ 1 + ‖zv‖ := by linarith [norm_nonneg zv]
          have hsq1 : 1 ≤ (1 + ‖zv‖) ^ 2 := by nlinarith [hv1]
          have h4 : 0 ≤ (1 + ‖zv‖) ^ 4 := by positivity
          nlinarith [hsq1, h4, show (1 + ‖zv‖) ^ 6 = (1 + ‖zv‖) ^ 4 * (1 + ‖zv‖) ^ 2 by ring]
        exact le_trans (le_trans h1 h2) (pow_le_pow_left₀ (by positivity) hmul 6)
      have hstep : (1 + ‖D.transverse l.1‖) ^ (-6 : ℝ) ≤
          (1 + Real.sqrt 2) ^ 6 * ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) := by
        have hp6 : (1 + ‖D.transverse l.1‖) ^ (-6 : ℝ) = ((1 + ‖D.transverse l.1‖) ^ 6)⁻¹ := by
          rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
        have hp2 : ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ) =
            (((1 + |(z 0 : ℝ)|) * (1 + |(z 1 : ℝ)|)) ^ 2)⁻¹ := by
          rw [Fin.prod_univ_two, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
            Real.rpow_natCast, Real.rpow_natCast, ← mul_inv, mul_pow]
        rw [hp6, hp2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [mul_pow] at hpow; linarith
      have := mul_le_mul_of_nonneg_left hstep hC
      linarith
    calc ∑ l : {l : D.Layer // cell l = z}, ‖g (D.transverse l.1)‖
        ≤ ∑ _l : {l : D.Layer // cell l = z},
            (C * (1 + Real.sqrt 2) ^ 6 * ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) :=
          Finset.sum_le_sum fun l _ => hterm l
      _ = (Fintype.card {l : D.Layer // cell l = z} : ℝ) *
            (C * (1 + Real.sqrt 2) ^ 6 * ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (C * (1 + Real.sqrt 2) ^ 6 * ∏ i : Fin 2, (1 + |(z i : ℝ)|) ^ (-2 : ℝ)) := by
          have hcard : Fintype.card {l : D.Layer // cell l = z} ≤ M := by
            have h1 : Fintype.card {l : D.Layer // cell l = z} = ({l : D.Layer | cell l = z}).ncard := by
              rw [Set.ncard_eq_toFinset_card ({l : D.Layer | cell l = z}) (hcell_card z).1]
              exact (Set.Finite.card_toFinset (hcell_card z).1).symm
            rw [h1]; exact (hcell_card z).2
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  -- Reassemble fiber summability into `Summable fun l : D.Layer => ‖g (D.transverse l)‖`
  let e : (Σ z : Fin 2 → ℤ, {l : D.Layer // cell l = z}) ≃ D.Layer :=
    Equiv.sigmaFiberEquiv cell
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun z => ?_, hfiber_sum⟩
  letI : Fintype {l : D.Layer // cell l = z} := (hcell_card z).1.fintype
  exact (hasSum_fintype _).summable

/-- Part II.1 main lemma: every translation-bounded unit-gap superposition of planar
Bravais layers of areas `≤ 2` satisfies `TransverseData D`. -/
theorem transverse_data_of_unit_gap
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2) :
    TransverseData D := by
  obtain ⟨N, hN⟩ := hb
  set δ : ℝ := 1 / ((N : ℝ) + 1) with hδ_def
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hred : ∀ l : D.Layer,
      Real.sqrt 3 / 2 * δ ^ 2 ≤ area2 (D.basis l) ∧
      (∀ x : E2, ∃ n : Fin 2 → ℤ, ‖x + shift2 (D.basis l) n‖ ≤ 4 / (Real.sqrt 3 * δ)) ∧
      (∀ a ∈ DualLattice2 (D.basis l), a ≠ 0 → Real.sqrt 3 * δ / 4 ≤ ‖a‖) := fun l =>
    layer_reduced_bounds (D.indep l) (harea l) hδ_pos (layer_period_min hN D l)
  set R_cov : ℝ := 4 / (Real.sqrt 3 * δ) with hRcov_def
  have hRcov_pos : 0 < R_cov := by dsimp [R_cov]; positivity
  -- 1. Weight bounds: `1 ≤ layerWeight D l ≤ 4 / (√3 * δ²)`
  have hweight : ∃ W : ℝ, ∀ l : D.Layer, 1 ≤ layerWeight D l ∧ layerWeight D l ≤ W := by
    refine ⟨4 / (Real.sqrt 3 * δ ^ 2), fun l => ?_⟩
    have halo := (hred l).1
    have ha_pos : 0 < area2 (D.basis l) := lt_of_lt_of_le (by positivity) halo
    constructor
    · dsimp [layerWeight]; rw [one_le_div ha_pos]; exact harea l
    · dsimp [layerWeight]
      rw [div_le_div_iff₀ ha_pos (by positivity)]
      linarith [halo]
  -- 2. Local count and local finiteness via finite unit-ball cover of `closedBall (0 : E4) (R_cov + 2)`
  have hcover4 : ∃ F : Finset E4, ∀ x : E4, ‖x‖ ≤ R_cov + 2 → ∃ c ∈ F, ‖x - c‖ < 1 := by
    have hcomp : IsCompact (Metric.closedBall (0 : E4) (R_cov + 2)) := isCompact_closedBall _ _
    have hcov : Metric.closedBall (0 : E4) (R_cov + 2) ⊆ ⋃ c : E4, Metric.ball c 1 :=
      fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩
    obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun c : E4 => Metric.ball c 1)
      (fun _ => Metric.isOpen_ball) hcov
    refine ⟨F, fun x hx => ?_⟩
    have hx' : x ∈ Metric.closedBall (0 : E4) (R_cov + 2) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hF hx')
    exact ⟨c, hcF, by simpa [Metric.mem_ball, dist_eq_norm] using hxc⟩
  obtain ⟨F, hF⟩ := hcover4
  have hunit_fin_card : ∀ t : E2,
      ({l : D.Layer | ‖D.transverse l + t‖ < 1}).Finite ∧
      ({l : D.Layer | ‖D.transverse l + t‖ < 1}).ncard ≤ F.card * N := by
    intro t
    choose n_of hn_of using fun l : D.Layer => (hred l).2.1 (D.offset l)
    let U : Finset X.Site :=
      F.biUnion (fun c => (X.translate (D.orient (embed4 0 t) - c)).window 1)
    let emb : D.Layer → X.Site := fun l => D.label (l, n_of l)
    have hemb_inj : Function.Injective emb := fun l₁ l₂ h =>
      (Prod.mk.inj (D.label.injective h)).1
    have hsub : emb '' {l : D.Layer | ‖D.transverse l + t‖ < 1} ⊆ (U : Set X.Site) := by
      rintro _ ⟨l, hl, rfl⟩
      have hl' : ‖D.transverse l + t‖ < 1 := hl
      have hx_norm : ‖D.orient (embed4 (D.offset l + shift2 (D.basis l) (n_of l)) (D.transverse l + t))‖ ≤
          R_cov + 2 := by
        rw [LinearIsometryEquiv.norm_map]
        have := embed4_norm_le (D.offset l + shift2 (D.basis l) (n_of l)) (D.transverse l + t)
        linarith [hn_of l, hl']
      obtain ⟨c, hcF, hxc⟩ := hF _ hx_norm
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, hcF, ?_⟩)
      refine (Set.Finite.mem_toFinset _).mpr ?_
      change ‖X.pos (D.label (l, n_of l)) + (D.orient (embed4 0 t) - c)‖ < 1
      rw [D.sites l (n_of l)]
      have hrew : D.orient (embed4 (D.offset l + shift2 (D.basis l) (n_of l)) (D.transverse l)) +
          (D.orient (embed4 0 t) - c) =
          D.orient (embed4 (D.offset l + shift2 (D.basis l) (n_of l)) (D.transverse l + t)) - c := by
        have h1 : D.orient (embed4 (D.offset l + shift2 (D.basis l) (n_of l)) (D.transverse l)) +
            D.orient (embed4 0 t) =
            D.orient (embed4 (D.offset l + shift2 (D.basis l) (n_of l)) (D.transverse l + t)) := by
          rw [← map_add, ← embed4_add, add_zero]
        rw [← h1]; abel
      rw [hrew]; exact hxc
    have hfin_set : ({l : D.Layer | ‖D.transverse l + t‖ < 1}).Finite :=
      (U.finite_toSet.subset hsub).of_finite_image hemb_inj.injOn
    have hU_card : U.card ≤ F.card * N := by
      calc U.card
          ≤ ∑ c ∈ F, ((X.translate (D.orient (embed4 0 t) - c)).window 1).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ F, N := Finset.sum_le_sum fun c _ => hN _
        _ = F.card * N := by simp
    refine ⟨hfin_set, ?_⟩
    calc ({l : D.Layer | ‖D.transverse l + t‖ < 1}).ncard
        = (emb '' {l : D.Layer | ‖D.transverse l + t‖ < 1}).ncard := (Set.ncard_image_of_injective _ hemb_inj).symm
      _ ≤ (U : Set X.Site).ncard := Set.ncard_le_ncard hsub U.finite_toSet
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ F.card * N := hU_card
  have hlocal_fin : ∀ r : ℝ, {l : D.Layer | ‖D.transverse l‖ < r}.Finite := by
    intro r
    have hcomp : IsCompact (Metric.closedBall (0 : E2) (max 0 r)) := isCompact_closedBall _ _
    obtain ⟨G, hG⟩ := hcomp.elim_finite_subcover (fun c : E2 => Metric.ball c 1)
      (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩)
    refine (G.finite_toSet.biUnion fun c _ => (hunit_fin_card (-c)).1).subset ?_
    intro l hl
    have hmem : D.transverse l ∈ Metric.closedBall (0 : E2) (max 0 r) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (le_of_lt hl) (le_max_right 0 r)
    obtain ⟨c, hcG, hlc⟩ := Set.mem_iUnion₂.mp (hG hmem)
    refine Set.mem_biUnion hcG ?_
    change ‖D.transverse l + -c‖ < 1
    rw [← sub_eq_add_neg]; simpa [Metric.mem_ball, dist_eq_norm] using hlc
  have hlocal_count : ∃ M : ℕ, ∀ t : E2,
      ((hlocal_fin (1 + ‖t‖)).toFinset.filter (fun l => ‖D.transverse l + t‖ < 1)).card ≤ M := by
    refine ⟨F.card * N, fun t => ?_⟩
    have hsub : (((hlocal_fin (1 + ‖t‖)).toFinset.filter (fun l => ‖D.transverse l + t‖ < 1)) : Set D.Layer) ⊆
        {l : D.Layer | ‖D.transverse l + t‖ < 1} := by
      intro l hl; simp only [Finset.mem_coe, Finset.mem_filter] at hl; exact hl.2
    rw [← Set.ncard_coe_finset]
    exact le_trans (Set.ncard_le_ncard hsub (hunit_fin_card t).1) (hunit_fin_card t).2
  -- 3. Unified horizontal averaging lemma for ANY frequency `a : E2` with `‖a‖ < 1`
  obtain ⟨M_cnt, hM_cnt⟩ := hlocal_count
  have hhoriz_avg : ∀ (a : E2) (f : 𝓢(E2, ℂ)),
      HasCompactSupport f →
      tsupport f ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖a‖ ^ 2))) →
      HasSum (fun l : D.Layer =>
        if a ∈ DualLattice2 (D.basis l) then
          (layerWeight D l : ℂ) * layerMark D a l * (𝓕 f) (D.transverse l)
        else 0) (if a = 0 then f 0 else 0) := by
    intro a f hf_supp hf_ball
    -- If `‖a‖ ≥ 1`, then `√(max 0 (1 - ‖a‖²)) = 0`, so `f = 0` and both sides are `0`!
    by_cases ha1 : 1 ≤ ‖a‖
    · have hr0 : Real.sqrt (max 0 (1 - ‖a‖ ^ 2)) = 0 := by
        rw [max_eq_left (by nlinarith), Real.sqrt_zero]
      rw [hr0, Metric.ball_zero] at hf_ball
      have hf0 : f = 0 := by
        ext x; exact image_eq_zero_of_notMem_tsupport (fun hx => hf_ball hx)
      have hne0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha1; linarith
      simp [hf0, hne0, hasSum_zero]
    · push Not at ha1
      -- Since `tsupport f` is compact inside `Metric.ball 0 (√(1 - ‖a‖²))`, find `ε₀ > 0` with `(‖a‖ + ε₀)² + r_f² < 1`
      have hrad_pos : 0 < Real.sqrt (1 - ‖a‖ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])
      have hmax_eq : max (0 : ℝ) (1 - ‖a‖ ^ 2) = 1 - ‖a‖ ^ 2 := max_eq_right (by nlinarith [norm_nonneg a])
      rw [hmax_eq] at hf_ball
      have hrf : ∃ r_f : ℝ, 0 < r_f ∧ r_f < Real.sqrt (1 - ‖a‖ ^ 2) ∧
          tsupport f ⊆ Metric.ball (0 : E2) r_f := by
        by_cases hemp : (tsupport f).Nonempty
        · obtain ⟨x₀, hx₀, hmax⟩ := hf_supp.isCompact.exists_isMaxOn hemp continuous_norm.continuousOn
          have hx₀_lt : ‖x₀‖ < Real.sqrt (1 - ‖a‖ ^ 2) := by
            simpa [Metric.mem_ball, dist_zero_right] using hf_ball hx₀
          refine ⟨(‖x₀‖ + Real.sqrt (1 - ‖a‖ ^ 2)) / 2, by linarith [norm_nonneg x₀], by linarith, fun x hx => ?_⟩
          rw [Metric.mem_ball, dist_zero_right]
          have hle_x0 : ‖x‖ ≤ ‖x₀‖ := hmax hx
          linarith
        · rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact ⟨Real.sqrt (1 - ‖a‖ ^ 2) / 2, by linarith, by linarith, by rw [hemp]; exact Set.empty_subset _⟩
      obtain ⟨r_f, hrf_pos, hrf_lt, hrf_sub⟩ := hrf
      -- Choose `ε₀ > 0` such that `(‖a‖ + ε₀)² + r_f² < 1`, `ε₀ < √3 * δ / 8`, and if `a ≠ 0` then `ε₀ < ‖a‖`
      have hgap_pos : 0 < Real.sqrt (1 - r_f ^ 2) - ‖a‖ := by
        have h1 : ‖a‖ ^ 2 < 1 - r_f ^ 2 := by
          have hsq : r_f ^ 2 < 1 - ‖a‖ ^ 2 := by
            have := Real.sq_sqrt (by nlinarith [norm_nonneg a] : 0 ≤ 1 - ‖a‖ ^ 2)
            nlinarith [hrf_pos, hrf_lt, Real.sqrt_nonneg (1 - ‖a‖ ^ 2)]
          linarith
        have hrt_sq := Real.sq_sqrt (by nlinarith [h1, sq_nonneg ‖a‖] : 0 ≤ 1 - r_f ^ 2)
        nlinarith [h1, hrt_sq, Real.sqrt_nonneg (1 - r_f ^ 2), norm_nonneg a]
      set ε_dual : ℝ := Real.sqrt 3 * δ / 8
      have hε_dual_pos : 0 < ε_dual := by dsimp [ε_dual]; positivity
      -- For each `k : ℕ`, define radius `ρ k := min (ε_dual / 2) ((Real.sqrt (1 - r_f ^ 2) - ‖a‖) / 2) / (k + 1)`
      let ρ : ℕ → ℝ := fun k =>
        min (ε_dual / 2) ((Real.sqrt (1 - r_f ^ 2) - ‖a‖) / 2) / ((k : ℝ) + 1)
      have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k => by
        dsimp [ρ]; exact div_pos (lt_min (by linarith) (by linarith)) (by positivity)
      have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := h1.const_mul (min (ε_dual / 2) ((Real.sqrt (1 - r_f ^ 2) - ‖a‖) / 2))
        simpa [ρ, div_eq_mul_inv] using h2
      -- Build smooth bump `ψ_k` supported in `Metric.ball (-a) (ρ k)` with `ψ_k (-a) = 1` and `0 ≤ ψ_k ≤ 1`
      choose ψ0 hψ0_supp hψ0_ball hψ0_zero _ hψ0_val using
        fun k : ℕ => Poisson2D.exists_smooth_bump_E2 (hρ_pos k)
      let ψ : ℕ → 𝓢(E2, ℂ) := fun k => SchwartzMap.compSubConstCLM ℂ (-a) (ψ0 k)
      have hψ_apply : ∀ k x, ψ k x = ψ0 k (x + a) := fun k x => by
        simp [ψ, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
      have hψ_supp : ∀ k, HasCompactSupport (ψ k) := fun k => by
        have h1 : (ψ k : E2 → ℂ) = fun x => ψ0 k (x - (-a)) := by
          funext x; rw [hψ_apply, sub_neg_eq_add]
        rw [HasCompactSupport, h1]
        exact (hψ0_supp k).comp_homeomorph (Homeomorph.subRight (-a))
      have hψ_ball : ∀ k, tsupport (ψ k) ⊆ Metric.ball (-a) (ρ k) := fun k x hx => by
        have h1 : (ψ k : E2 → ℂ) = fun y => ψ0 k (y + a) := funext (hψ_apply k)
        have hx' : x + a ∈ tsupport (ψ0 k) := by
          have hcomp : tsupport (fun y => ψ0 k (y + a)) = (fun y => y + a) ⁻¹' tsupport (ψ0 k) :=
            tsupport_comp_eq_preimage (ψ0 k) (Homeomorph.addRight a)
          rw [h1, hcomp] at hx; exact hx
        have hmem := hψ0_ball k hx'
        rw [Metric.mem_ball, dist_eq_norm] at hmem ⊢
        simpa [sub_neg_eq_add] using hmem
      have hψ_norm_le : ∀ k x, ‖ψ k x‖ ≤ 1 := fun k x => by
        rw [hψ_apply]
        have ⟨him, hre0, hre1⟩ := hψ0_val k (x + a)
        rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero]
        have : Real.sqrt ((ψ0 k (x + a)).re * (ψ0 k (x + a)).re) = (ψ0 k (x + a)).re := by
          rw [← sq, Real.sqrt_sq hre0]
        rw [this]; exact hre1
      -- Build 4D product test `F_k := schwartzCompIsom4 D.orient.symm (schwartzProdCompact (ψ k) f ...)`
      -- so `(𝓕 F_k) (D.orient (embed4 u v)) = (𝓕 (ψ k)) u * (𝓕 f) v`!
      let P : ℕ → 𝓢(E4, ℂ) := fun k => Poisson2D.schwartzProdCompact (ψ k) f (hψ_supp k) hf_supp
      let F : ℕ → 𝓢(E4, ℂ) := fun k => Poisson2D.schwartzCompIsom4 D.orient.symm (P k)
      have hF_supp : ∀ k, HasCompactSupport (F k) := fun k =>
        (Poisson2D.schwartzProdCompact_hasCompactSupport (ψ k) f (hψ_supp k) hf_supp).comp_homeomorph
          D.orient.symm.toHomeomorph
      have hF_ball : ∀ k, tsupport (F k) ⊆ Metric.ball (0 : E4) 1 := by
        intro k z hz
        have hP_mem : D.orient.symm z ∈ tsupport (P k) := by
          have hcomp : tsupport (F k) = (D.orient.symm : E4 → E4) ⁻¹' tsupport (P k) :=
            tsupport_comp_eq_preimage (P k) D.orient.symm.toHomeomorph
          rw [hcomp] at hz; exact hz
        -- `tsupport (P k) ⊆ {w | projH w ∈ tsupport (ψ k) ∧ projT w ∈ tsupport f}`
        have hP_sub : tsupport (P k) ⊆ {w : E4 | ‖projH w‖ ≤ ‖a‖ + ρ k ∧ ‖projT w‖ ≤ r_f} := by
          have hclosed : IsClosed {w : E4 | ‖projH w‖ ≤ ‖a‖ + ρ k ∧ ‖projT w‖ ≤ r_f} :=
            (isClosed_le (continuous_norm.comp (by unfold projH; fun_prop)) continuous_const).inter
              (isClosed_le (continuous_norm.comp (by unfold projT; fun_prop)) continuous_const)
          refine closure_minimal (fun w hw => ?_) hclosed
          rw [Function.mem_support] at hw
          change ψ k (projH w) * f (projT w) ≠ 0 at hw
          have h1 : projH w ∈ tsupport (ψ k) := subset_closure (left_ne_zero_of_mul hw)
          have h2 : projT w ∈ tsupport f := subset_closure (right_ne_zero_of_mul hw)
          have hb1 : ‖projH w - (-a)‖ < ρ k := by
            simpa [Metric.mem_ball, dist_eq_norm] using hψ_ball k h1
          have hb2 : ‖projT w‖ < r_f := by
            simpa [Metric.mem_ball, dist_zero_right] using hrf_sub h2
          refine ⟨?_, hb2.le⟩
          have htri := norm_add_le (projH w + a) (-a)
          simp only [add_neg_cancel_right, norm_neg] at htri
          rw [sub_neg_eq_add] at hb1
          linarith
        have ⟨hH, hT⟩ := hP_sub hP_mem
        rw [Metric.mem_ball, dist_zero_right]
        rw [← LinearIsometryEquiv.norm_map D.orient.symm z]
        have hsq : ‖D.orient.symm z‖ ^ 2 = ‖projH (D.orient.symm z)‖ ^ 2 + ‖projT (D.orient.symm z)‖ ^ 2 := by
          simp only [projH, projT, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
        have hρ_le : ρ k ≤ (Real.sqrt (1 - r_f ^ 2) - ‖a‖) / 2 := by
          dsimp [ρ]
          have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          exact le_trans (div_le_self (by positivity) h1) (min_le_right _ _)
        have hsum_lt : ‖a‖ + ρ k < Real.sqrt (1 - r_f ^ 2) := by linarith [hρ_le, hgap_pos]
        have hsq_lt : ‖D.orient.symm z‖ ^ 2 < 1 := by
          rw [hsq]
          have h1 : ‖projH (D.orient.symm z)‖ ^ 2 < 1 - r_f ^ 2 := by
            have hrt_sq := Real.sq_sqrt (by
              have : r_f ^ 2 < 1 := by
                have := Real.sq_sqrt (by nlinarith [norm_nonneg a] : 0 ≤ 1 - ‖a‖ ^ 2)
                nlinarith [hrf_pos, hrf_lt, Real.sqrt_nonneg (1 - ‖a‖ ^ 2), sq_nonneg ‖a‖]
              linarith : 0 ≤ 1 - r_f ^ 2)
            nlinarith [hH, hsum_lt, hrt_sq, norm_nonneg (projH (D.orient.symm z)), Real.sqrt_nonneg (1 - r_f ^ 2)]
          have h2 : ‖projT (D.orient.symm z)‖ ^ 2 ≤ r_f ^ 2 := by
            nlinarith [hT, norm_nonneg (projT (D.orient.symm z)), hrf_pos]
          linarith
        nlinarith [hsq_lt, norm_nonneg (D.orient.symm z)]
      -- For each `k : ℕ`, apply `hg (F k)` and sum by layers via 2D Poisson summation!
      have hterm_k : ∀ (k : ℕ) (l : D.Layer),
          HasSum (fun n : Fin 2 → ℤ => (𝓕 (F k)) (X.pos (D.label (l, n))))
            ((((area2 (D.basis l))⁻¹ : ℝ) : ℂ) *
              (∑' m : Fin 2 → ℤ,
                Complex.exp (-2 * Real.pi * Complex.I *
                  (⟪shift2 (Poisson2D.dualFrame2 (D.basis l)) m, D.offset l⟫_ℝ : ℂ)) *
                ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m)) *
              (𝓕 f) (D.transverse l)) := by
        intro k l
        have hdet_ne : det2 (D.basis l) ≠ 0 := by
          intro h0
          have ha0 : area2 (D.basis l) = 0 := by rw [area2, h0, abs_zero]
          have : 0 < Real.sqrt 3 / 2 * δ ^ 2 := by positivity
          linarith [(hred l).1]
        have hpois := Poisson2D.poisson_lattice2_fourier (D.basis l) hdet_ne (ψ k) (D.offset l)
        have hmul := hpois.mul_right ((𝓕 f) (D.transverse l))
        refine hmul.congr_fun fun n => ?_
        rw [D.sites l n]
        have hF_eval : (𝓕 (F k)) (D.orient (embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l))) =
            (𝓕 (P k)) (embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l)) := by
          have := Poisson2D.fourier_schwartzCompIsom4 D.orient.symm (P k)
            (embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l))
          simpa using this
        rw [hF_eval, Poisson2D.fourier_schwartzProdCompact]
      -- Define `g_k l` = the layer-`l` Poisson sum multiplied by `2`, so `∑'_l g_k l = ψ_k(0) * f(0)`!
      let innerSum (k : ℕ) (l : D.Layer) : ℂ :=
        ∑' m : Fin 2 → ℤ,
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪shift2 (Poisson2D.dualFrame2 (D.basis l)) m, D.offset l⟫_ℝ : ℂ)) *
          ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m)
      -- At most ONE dual vector `d ∈ DualLattice2 (D.basis l)` can lie in `Metric.ball (-a) (ρ k)`!
      have hinner_at_most_one : ∀ (k : ℕ) (l : D.Layer),
          ‖innerSum k l‖ ≤ 1 ∧
          (∀ m₁ m₂ : Fin 2 → ℤ,
            ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m₁) ≠ 0 →
            ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m₂) ≠ 0 → m₁ = m₂) := by
        intro k l
        have hspec := dualBasis2_spec (D.basis l) (D.indep l)
        have hframe_eq : Poisson2D.dualFrame2 (D.basis l) = dualBasis2 (D.basis l) := rfl
        have huniq_m : ∀ m₁ m₂ : Fin 2 → ℤ,
            ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m₁) ≠ 0 →
            ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m₂) ≠ 0 → m₁ = m₂ := by
          intro m₁ m₂ h1 h2
          have hb1 : ‖shift2 (dualBasis2 (D.basis l)) m₁ - (-a)‖ < ρ k := by
            simpa [Metric.mem_ball, dist_eq_norm, hframe_eq] using hψ_ball k (subset_closure h1)
          have hb2 : ‖shift2 (dualBasis2 (D.basis l)) m₂ - (-a)‖ < ρ k := by
            simpa [Metric.mem_ball, dist_eq_norm, hframe_eq] using hψ_ball k (subset_closure h2)
          have hdiff_lt : ‖shift2 (dualBasis2 (D.basis l)) m₁ - shift2 (dualBasis2 (D.basis l)) m₂‖ <
              Real.sqrt 3 * δ / 4 := by
            have htri : ‖shift2 (dualBasis2 (D.basis l)) m₁ - shift2 (dualBasis2 (D.basis l)) m₂‖ ≤
                ‖shift2 (dualBasis2 (D.basis l)) m₁ - (-a)‖ + ‖shift2 (dualBasis2 (D.basis l)) m₂ - (-a)‖ := by
              have h := norm_sub_le (shift2 (dualBasis2 (D.basis l)) m₁ - (-a))
                (shift2 (dualBasis2 (D.basis l)) m₂ - (-a))
              simpa [sub_sub_sub_cancel_right] using h
            have hρ_le : ρ k ≤ ε_dual / 2 := by
              dsimp [ρ]
              exact le_trans (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
                (min_le_left _ _)
            have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
            dsimp [ε_dual] at hρ_le; nlinarith [htri, hb1, hb2, hρ_le, hsqrt3, hδ_pos]
          have hdiff_eq : shift2 (dualBasis2 (D.basis l)) m₁ - shift2 (dualBasis2 (D.basis l)) m₂ =
              shift2 (dualBasis2 (D.basis l)) (m₁ - m₂) := by
            simp only [shift2, Pi.sub_apply, Int.cast_sub, sub_smul]; abel
          have hdiff_mem : shift2 (dualBasis2 (D.basis l)) (m₁ - m₂) ∈ DualLattice2 (D.basis l) := by
            rw [← hspec.2.1]; exact ⟨m₁ - m₂, rfl⟩
          have hdiff_zero : shift2 (dualBasis2 (D.basis l)) (m₁ - m₂) = 0 := by
            by_contra hne
            have hge := (hred l).2.2 _ hdiff_mem hne
            rw [← hdiff_eq] at hge; linarith
          exact shift2_injective hspec.1 (sub_eq_zero.mp (by rw [hdiff_eq, hdiff_zero]))
        refine ⟨?_, huniq_m⟩
        by_cases hex : ∃ m₀ : Fin 2 → ℤ, ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m₀) ≠ 0
        · obtain ⟨m₀, hm₀⟩ := hex
          have htsum : innerSum k l =
              Complex.exp (-2 * Real.pi * Complex.I *
                (⟪shift2 (Poisson2D.dualFrame2 (D.basis l)) m₀, D.offset l⟫_ℝ : ℂ)) *
              ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m₀) := by
            dsimp [innerSum]
            rw [tsum_eq_single m₀]
            intro m hm
            by_contra hne
            exact hm (huniq_m m m₀ (right_ne_zero_of_mul hne) hm₀)
          rw [htsum, norm_mul]
          have hexp : -2 * Real.pi * Complex.I *
              (⟪shift2 (Poisson2D.dualFrame2 (D.basis l)) m₀, D.offset l⟫_ℝ : ℂ) =
              ((-2 * Real.pi * ⟪shift2 (Poisson2D.dualFrame2 (D.basis l)) m₀, D.offset l⟫_ℝ : ℝ) : ℂ) *
                Complex.I := by push_cast; ring
          rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact hψ_norm_le k _
        · push Not at hex
          have htsum : innerSum k l = 0 := by dsimp [innerSum]; simp [hex]
          rw [htsum, norm_zero]; exact zero_le_one
      -- Pointwise limit as `k → ∞`: `innerSum k l → if a ∈ DualLattice2 (D.basis l) then layerMark D a l else 0`
      have hinner_tendsto : ∀ l : D.Layer,
          Tendsto (fun k => innerSum k l) atTop
            (𝓝 (if a ∈ DualLattice2 (D.basis l) then layerMark D a l else 0)) := by
        intro l
        have hspec := dualBasis2_spec (D.basis l) (D.indep l)
        have hframe_eq : Poisson2D.dualFrame2 (D.basis l) = dualBasis2 (D.basis l) := rfl
        by_cases ha_mem : a ∈ DualLattice2 (D.basis l)
        · rw [ite_eq_left ha_mem]
          have hneg_mem : -a ∈ DualLattice2 (D.basis l) := by
            intro n; obtain ⟨k, hk⟩ := ha_mem n; exact ⟨-k, by rw [inner_neg_left, hk]; simp⟩
          rw [← hspec.2.1] at hneg_mem
          obtain ⟨m₀, hm₀⟩ := hneg_mem
          refine tendsto_const_nhds.congr fun k => ?_
          have hval : ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m₀) = 1 := by
            rw [hframe_eq, hm₀, hψ_apply, neg_add_cancel, hψ0_zero k]
          have htsum : innerSum k l =
              Complex.exp (-2 * Real.pi * Complex.I *
                (⟪shift2 (Poisson2D.dualFrame2 (D.basis l)) m₀, D.offset l⟫_ℝ : ℂ)) * 1 := by
            dsimp [innerSum]
            rw [tsum_eq_single m₀, hval]
            intro m hm
            by_contra hne
            exact hm ((hinner_at_most_one k l).2 m m₀ (right_ne_zero_of_mul hne) (by rw [hval]; exact one_ne_zero))
          rw [htsum, mul_one, hframe_eq, hm₀, inner_neg_left]
          dsimp [layerMark]; congr 1; push_cast; ring
        · rw [ite_eq_right ha_mem]
          -- `DualLattice2 (D.basis l)` is discrete (closed!), so `-a` has positive distance `d > 0` from it!
          have hdist_pos : ∃ d > 0, ∀ m : Fin 2 → ℤ, d ≤ ‖shift2 (dualBasis2 (D.basis l)) m - (-a)‖ := by
            have hnotmem : -a ∉ Lattice2 (dualBasis2 (D.basis l)) := by
              intro h
              rw [hspec.2.1] at h
              apply ha_mem
              intro n; obtain ⟨k, hk⟩ := h n
              refine ⟨-k, ?_⟩
              have := inner_neg_left (𝕜 := ℝ) a (shift2 (D.basis l) n)
              push_cast; linarith [hk, this]
            have hclosed : IsClosed (Lattice2 (dualBasis2 (D.basis l))) := by
              rw [← closure_subset_iff_isClosed]
              intro x hx
              rw [Metric.mem_closure_iff] at hx
              obtain ⟨y₁, hy₁_mem, hy₁_d⟩ := hx (Real.sqrt 3 * δ / 8) (by positivity)
              by_cases hxy : x = y₁
              · exact hxy ▸ hy₁_mem
              · exfalso
                have hdpos : 0 < min (dist x y₁) (Real.sqrt 3 * δ / 8) :=
                  lt_min (dist_pos.mpr hxy) (by positivity)
                obtain ⟨y₂, hy₂_mem, hy₂_d⟩ := hx _ hdpos
                have hne12 : y₁ ≠ y₂ := fun h => by
                  rw [← h] at hy₂_d; exact lt_irrefl _ (lt_of_lt_of_le hy₂_d (min_le_left _ _))
                have hsub_mem : y₁ - y₂ ∈ DualLattice2 (D.basis l) := by
                  rw [hspec.2.1] at hy₁_mem hy₂_mem
                  intro n; obtain ⟨k₁, hk₁⟩ := hy₁_mem n; obtain ⟨k₂, hk₂⟩ := hy₂_mem n
                  exact ⟨k₁ - k₂, by rw [inner_sub_left, hk₁, hk₂]; push_cast; ring⟩
                have hge := (hred l).2.2 (y₁ - y₂) hsub_mem (sub_ne_zero.mpr hne12)
                have hlt : ‖y₁ - y₂‖ < Real.sqrt 3 * δ / 4 := by
                  rw [← dist_eq_norm]
                  have htri := dist_triangle y₁ x y₂
                  rw [dist_comm y₁ x] at htri
                  have h2 := lt_of_lt_of_le hy₂_d (min_le_right _ _)
                  linarith
                linarith
            obtain ⟨d, hd_pos, hd_ball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (-a) hnotmem
            refine ⟨d, hd_pos, fun m => ?_⟩
            by_contra hlt; push Not at hlt
            have hmem_ball : shift2 (dualBasis2 (D.basis l)) m ∈ Metric.ball (-a) d := by
              simpa [Metric.mem_ball, dist_eq_norm] using hlt
            exact hd_ball hmem_ball ⟨m, rfl⟩
          obtain ⟨d, hd_pos, hd_le⟩ := hdist_pos
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hρ_tendsto.eventually (gt_mem_nhds hd_pos)] with k hk
          symm
          dsimp [innerSum]
          have hterm0 : ∀ m : Fin 2 → ℤ,
              Complex.exp (-2 * Real.pi * Complex.I *
                (⟪shift2 (Poisson2D.dualFrame2 (D.basis l)) m, D.offset l⟫_ℝ : ℂ)) *
              ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m) = 0 := fun m => by
            have hzero : ψ k (shift2 (Poisson2D.dualFrame2 (D.basis l)) m) = 0 := by
              apply image_eq_zero_of_notMem_tsupport
              intro hm
              have hlt : ‖shift2 (dualBasis2 (D.basis l)) m - (-a)‖ < ρ k := by
                simpa [Metric.mem_ball, dist_eq_norm, hframe_eq] using hψ_ball k hm
              linarith [hd_le m, hk]
            rw [hzero, mul_zero]
          simp_rw [hterm0, tsum_zero]
      -- Step 4: Summing `hg (F k)` over layers (`tsum_sigma` via `D.label`) and applying Dominated Convergence!
      obtain ⟨W, hW⟩ := hweight
      have hdom_l : Summable fun l : D.Layer => W * ‖(𝓕 f) (D.transverse l)‖ :=
        (summable_layer_schwartz hlocal_fin hM_cnt (𝓕 f)).mul_left W
      have hsum_k : ∀ k : ℕ,
          (∑' l : D.Layer, (layerWeight D l : ℂ) * innerSum k l * (𝓕 f) (D.transverse l)) =
            ψ k 0 * f 0 := by
        intro k
        have hX := hg (F k) (hF_supp k) (hF_ball k)
        have hF0 : F k 0 = ψ k 0 * f 0 := by
          dsimp [F, P, Poisson2D.schwartzCompIsom4]
          change Poisson2D.schwartzProdCompact (ψ k) f (hψ_supp k) hf_supp (D.orient.symm 0) = _
          rw [map_zero]
          have h0 : (0 : E4) = embed4 0 0 := by ext i; fin_cases i <;> rfl
          rw [h0, Poisson2D.schwartzProdCompact_apply]
        rw [hF0] at hX
        -- Reindex `hX` along `D.label : D.Layer × (Fin 2 → ℤ) ≃ X.Site`
        have hX_prod : HasSum (fun p : D.Layer × (Fin 2 → ℤ) => (𝓕 (F k)) (X.pos (D.label p)))
            ((1 / 2 : ℂ) * (ψ k 0 * f 0)) :=
          (D.label.hasSum_iff).mpr hX
        have hlayer_sum : HasSum (fun l : D.Layer =>
            (((area2 (D.basis l))⁻¹ : ℝ) : ℂ) * innerSum k l * (𝓕 f) (D.transverse l))
            ((1 / 2 : ℂ) * (ψ k 0 * f 0)) := by
          exact hX_prod.prod_fiberwise fun l => hterm_k k l
        have h2 := hlayer_sum.mul_left (2 : ℂ)
        have h2_eq : (2 : ℂ) * ((1 / 2 : ℂ) * (ψ k 0 * f 0)) = ψ k 0 * f 0 := by ring
        rw [h2_eq] at h2
        rw [← h2.tsum_eq]
        refine tsum_congr fun l => ?_
        dsimp [layerWeight]; push_cast; ring
      -- Pass `k → ∞` on both sides via `tendsto_tsum_of_dominated_convergence`!
      have hLHS_tendsto :
          Tendsto (fun k : ℕ => ∑' l : D.Layer, (layerWeight D l : ℂ) * innerSum k l * (𝓕 f) (D.transverse l))
            atTop (𝓝 (∑' l : D.Layer,
              if a ∈ DualLattice2 (D.basis l) then
                (layerWeight D l : ℂ) * layerMark D a l * (𝓕 f) (D.transverse l)
              else 0)) := by
        refine tendsto_tsum_of_dominated_convergence hdom_l (fun l => ?_) (Filter.Eventually.of_forall fun k l => ?_)
        · have h1 := ((hinner_tendsto l).const_mul (layerWeight D l : ℂ)).mul_const ((𝓕 f) (D.transverse l))
          simpa [mul_ite, ite_mul, mul_zero, zero_mul] using h1
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l).1])]
          have h1 := (hW l).2
          have h2 := (hinner_at_most_one k l).1
          have hw_nn : 0 ≤ layerWeight D l := by linarith [(hW l).1]
          exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hw_nn h2).trans h1) (norm_nonneg _)
      have hRHS_tendsto : Tendsto (fun k : ℕ => ψ k 0 * f 0) atTop (𝓝 (if a = 0 then f 0 else 0)) := by
        by_cases ha0 : a = 0
        · rw [ite_eq_left ha0]
          refine tendsto_const_nhds.congr fun k => ?_
          rw [hψ_apply, ha0, add_zero, hψ0_zero k, one_mul]
        · rw [ite_eq_right ha0]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hρ_tendsto.eventually (gt_mem_nhds (norm_pos_iff.mpr ha0))] with k hk
          symm
          have hz : ψ k 0 = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            intro h0
            have hlt : ‖(0 : E2) - (-a)‖ < ρ k := by
              simpa [Metric.mem_ball, dist_eq_norm] using hψ_ball k h0
            simp only [zero_sub, neg_neg] at hlt
            linarith
          rw [hz, zero_mul]
      have heq_sum :
          (∑' l : D.Layer,
            if a ∈ DualLattice2 (D.basis l) then
              (layerWeight D l : ℂ) * layerMark D a l * (𝓕 f) (D.transverse l)
            else 0) = if a = 0 then f 0 else 0 :=
        tendsto_nhds_unique hLHS_tendsto (hRHS_tendsto.congr fun k => (hsum_k k).symm)
      rw [← heq_sum]
      refine (Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) hdom_l)).hasSum
      split_ifs
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l).1])]
        have hmark : ‖layerMark D a l‖ = 1 := by
          dsimp [layerMark]
          have : 2 * Real.pi * Complex.I * (⟪a, D.offset l⟫_ℝ : ℂ) =
              ((2 * Real.pi * ⟪a, D.offset l⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hmark, mul_one]
        exact mul_le_mul_of_nonneg_right (hW l).2 (norm_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (by linarith [(hW l).1, (hW l).2]) (norm_nonneg _)
  -- Extract `unweighted_gap` (at `a = 0`) and `marked_gap` (at `a ≠ 0`)!
  have hunw : ∀ f : 𝓢(E2, ℂ), HasCompactSupport f → tsupport f ⊆ Metric.ball (0 : E2) 1 →
      HasSum (fun l : D.Layer => (layerWeight D l : ℂ) * (𝓕 f) (D.transverse l)) (f 0) := by
    intro f hf_supp hf_ball
    have h0 := hhoriz_avg 0 f hf_supp (by simpa using hf_ball)
    have h0_mem : ∀ l : D.Layer, (0 : E2) ∈ DualLattice2 (D.basis l) := fun l n => ⟨0, by simp⟩
    have h0_mark : ∀ l : D.Layer, layerMark D 0 l = 1 := fun l => by simp [layerMark]
    simpa [h0_mem, h0_mark] using h0
  have hmark : ∀ a : E2, a ≠ 0 →
      ∀ f : 𝓢(E2, ℂ), HasCompactSupport f →
        tsupport f ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖a‖ ^ 2))) →
        HasSum (fun l : D.Layer =>
          if a ∈ DualLattice2 (D.basis l) then
            (layerWeight D l : ℂ) * layerMark D a l * (𝓕 f) (D.transverse l)
          else 0) 0 := by
    intro a ha f hf_supp hf_ball
    simpa [ha] using hhoriz_avg a f hf_supp hf_ball
  -- 4. Uniform transverse separation `sep` (and hence `inj`) from half-disk sampling isometry!
  have hsep : ∃ δ_T : ℝ, 0 < δ_T ∧ ∀ l₁ l₂ : D.Layer, l₁ ≠ l₂ →
      δ_T ≤ ‖D.transverse l₁ - D.transverse l₂‖ := by
    -- Smooth real bump `B` with `B = 1` on `closedBall 0 (49/100)` and `tsupport B ⊆ closedBall 0 (499/1000)`
    let B : ContDiffBump (0 : E2) := ⟨49 / 100, 499 / 1000, by norm_num, by norm_num⟩
    let g : 𝓢(E2, ℂ) :=
      (B.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp B.contDiff)
    set c : ℝ := ∫ x : E2, B x
    have hc_gt : 3 / 4 < c := by
      have hvol : volume.real (Metric.closedBall (0 : E2) (49 / 100)) = Real.pi * (49 / 100) ^ 2 := by
        rw [Measure.real_def, EuclideanSpace.volume_closedBall, Fintype.card_fin]
        have hG2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
          rw [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
          norm_num
        rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hG2, div_one, Real.sq_sqrt Real.pi_pos.le,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 49 / 100),
          ENNReal.toReal_ofReal Real.pi_pos.le]
        ring
      have hle_int : volume.real (Metric.closedBall (0 : E2) (49 / 100)) ≤ c := by
        have h1 : volume.real (Metric.closedBall (0 : E2) (49 / 100)) =
            ∫ x : E2, (Metric.closedBall (0 : E2) (49 / 100)).indicator (fun _ => (1 : ℝ)) x := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]
        rw [h1]
        refine integral_mono (integrable_indicator_iff measurableSet_closedBall |>.mpr
          (integrableOn_const measure_closedBall_lt_top.ne))
          (B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport) fun x => ?_
        by_cases hx : x ∈ Metric.closedBall (0 : E2) (49 / 100)
        · rw [Set.indicator_of_mem hx, B.one_of_mem_closedBall hx]
        · rw [Set.indicator_of_notMem hx]; exact B.nonneg
      have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      nlinarith [hvol, hle_int, hpi_gt]
    have hFg0 : ‖(𝓕 g) 0‖ = c := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq']
      have h1 : (∫ x : E2, Complex.exp (((-2 * Real.pi * ⟪x, (0 : E2)⟫_ℝ : ℝ) : ℂ) * Complex.I) • g x) =
          ((c : ℝ) : ℂ) := by
        have h2 : (fun x : E2 => Complex.exp (((-2 * Real.pi * ⟪x, (0 : E2)⟫_ℝ : ℝ) : ℂ) * Complex.I) • g x) =
            fun x : E2 => ((B x : ℝ) : ℂ) := by
          funext x; simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
            Complex.exp_zero, one_smul]; rfl
        rw [h2]
        have hintB : Integrable (fun x : E2 => B x) volume :=
          B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport
        simpa [c, Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hintB
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    -- By continuity of `𝓕 g` at `0`, pick `δ_T > 0` with `‖y‖ < δ_T → 1 / 2 < ‖(𝓕 g) y‖`
    have hcont0 : ContinuousAt (fun y : E2 => ‖(𝓕 g) y‖) 0 :=
      (continuous_norm.comp (𝓕 g).continuous).continuousAt
    have hmem_nhds : {y : E2 | (1 / 2 : ℝ) < ‖(𝓕 g) y‖} ∈ 𝓝 (0 : E2) :=
      hcont0.preimage_mem_nhds (Ioi_mem_nhds (by linarith [hFg0, hc_gt]))
    obtain ⟨δ_T, hδ_T_pos, hδ_T_ball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    refine ⟨δ_T, hδ_T_pos, fun l₁ l₂ hne => ?_⟩
    -- Apply `hunw` to modulated autocorrelation `h₁` of `B` centered at `p₁ = D.transverse l₁`!
    obtain ⟨h₁, hh₁_supp, hh₁_ball, hh₁_F, hh₁_0⟩ :=
      Poisson2D.exists_modulated_autocorr_E2 (B : E2 → ℝ) B.hasCompactSupport B.contDiff
        (by norm_num : (0 : ℝ) < 499 / 1000) (by rw [B.tsupport_eq]) (D.transverse l₁)
    have hh₁_ball1 : tsupport h₁ ⊆ Metric.ball (0 : E2) 1 := fun x hx => by
      have hle := Metric.mem_closedBall.mp (hh₁_ball hx)
      rw [dist_zero_right] at hle
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hsum_h1 := hunw h₁ hh₁_supp hh₁_ball1
    have hre_sum : HasSum (fun l : D.Layer =>
        layerWeight D l * ‖(𝓕 g) (D.transverse l - D.transverse l₁)‖ ^ 2)
        (∫ η : E2, (B η) ^ 2) := by
      have hre := Complex.reCLM.hasSum hsum_h1
      rw [hh₁_0, Complex.reCLM_apply, Complex.ofReal_re] at hre
      refine hre.congr_fun fun l => ?_
      rw [hh₁_F (D.transverse l), Complex.reCLM_apply]
      have : ((layerWeight D l : ℂ) * ((‖(𝓕 g) (D.transverse l - D.transverse l₁)‖ ^ 2 : ℝ) : ℂ)) =
          ((layerWeight D l * ‖(𝓕 g) (D.transverse l - D.transverse l₁)‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    -- Since every term is `≥ 0`, the two-element sum `{l₁, l₂}` is `≤ ∫ B² ≤ ∫ B = c`!
    obtain ⟨W, hW⟩ := hweight
    have hnonneg : ∀ l : D.Layer, 0 ≤ layerWeight D l * ‖(𝓕 g) (D.transverse l - D.transverse l₁)‖ ^ 2 :=
      fun l => mul_nonneg (by linarith [(hW l).1]) (sq_nonneg _)
    have htwo_le :
        layerWeight D l₁ * ‖(𝓕 g) (D.transverse l₁ - D.transverse l₁)‖ ^ 2 +
        layerWeight D l₂ * ‖(𝓕 g) (D.transverse l₂ - D.transverse l₁)‖ ^ 2 ≤
        ∫ η : E2, (B η) ^ 2 := by
      have hpair := sum_le_hasSum ({l₁, l₂} : Finset D.Layer) (fun l _ => hnonneg l) hre_sum
      rwa [Finset.sum_pair hne] at hpair
    have hB2_le : (∫ η : E2, (B η) ^ 2) ≤ c := by
      have hB2_supp : HasCompactSupport (fun η : E2 => (B η) ^ 2) :=
        B.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
      refine integral_mono
        ((B.continuous.pow 2).integrable_of_hasCompactSupport hB2_supp)
        (B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport) fun η => ?_
      have h0 := B.nonneg (x := η)
      have h1 := B.le_one (x := η)
      nlinarith
    have hsq_lt : ‖(𝓕 g) (D.transverse l₂ - D.transverse l₁)‖ ^ 2 < (1 / 2) ^ 2 := by
      have hw1 : 1 ≤ layerWeight D l₁ := (hW l₁).1
      have hw2 : 1 ≤ layerWeight D l₂ := (hW l₂).1
      rw [sub_self, hFg0] at htwo_le
      have h1 : c ^ 2 ≤ layerWeight D l₁ * c ^ 2 := le_mul_of_one_le_left (sq_nonneg c) hw1
      have h2 : ‖(𝓕 g) (D.transverse l₂ - D.transverse l₁)‖ ^ 2 ≤
          layerWeight D l₂ * ‖(𝓕 g) (D.transverse l₂ - D.transverse l₁)‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hw2
      nlinarith [htwo_le, hB2_le, h1, h2, hc_gt]
    by_contra hlt; push Not at hlt
    have hlt' : ‖D.transverse l₂ - D.transverse l₁‖ < δ_T := by rwa [norm_sub_rev]
    have hgt_half : (1 / 2 : ℝ) < ‖(𝓕 g) (D.transverse l₂ - D.transverse l₁)‖ :=
      hδ_T_ball (by simpa [Metric.mem_ball, dist_zero_right] using hlt')
    nlinarith [hsq_lt, hgt_half, norm_nonneg ((𝓕 g) (D.transverse l₂ - D.transverse l₁))]
  have hinj : Function.Injective D.transverse := fun l₁ l₂ h => by
    by_contra hne
    obtain ⟨δ_T, hδ_T_pos, hsep'⟩ := hsep
    have hle := hsep' l₁ l₂ hne
    rw [h, sub_self, norm_zero] at hle
    linarith
  exact ⟨hinj, hsep, hweight, hlocal_fin, ⟨M_cnt, hM_cnt⟩, hunw, hmark⟩

end RotationsPlanar.PartIIHorizontal
