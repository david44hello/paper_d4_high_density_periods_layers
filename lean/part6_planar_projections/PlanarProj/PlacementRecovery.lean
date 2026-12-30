-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.FiberGapAndSpectrum
public import PlanarProj.TransverseProjection
public import PlanarProj.Witnesses

/-!
# Section 5: Placement Recovery and Rigidity for Triangular Projections

Recovers the common horizontal `A₂` lattice `H`, the unique order-3 character coloring of offsets,
the explicit Euclidean congruence with `D₄` (via `d4ProjIso` from `Witnesses.lean`), and closes
Section 3 Cases 1 and 2 via `OneBallRigidity`.
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology Classical

/-- Any two 120° triangular lattice bases of the same minimum `m` are related by a linear isometry
`E2 ≃ₗᵢ[ℝ] E2`. -/
private theorem triangular_iso {b₁ b₂ : Fin 2 → E2} {m : ℝ}
    (h₁ : IsTriangularLattice2 b₁ m) (h₂ : IsTriangularLattice2 b₂ m) :
    ∃ O : E2 ≃ₗᵢ[ℝ] E2, O (b₁ 0) = b₂ 0 ∧ O (b₁ 1) = b₂ 1 := by
  let d₁ := dualBasis2 b₁
  let d₂ := dualBasis2 b₂
  have hlin1 := h₁.linIndep
  have hlin2 := h₂.linIndep
  have hdecomp {b : Fin 2 → E2} (hb : LinearIndependent ℝ b) (x : E2) :
      x = ⟪x, dualBasis2 b 0⟫_ℝ • b 0 + ⟪x, dualBasis2 b 1⟫_ℝ • b 1 := by
    have hd := det2_ne_zero_of_linIndep (dualBasis2_linIndep hb)
    let w := x - (⟪x, dualBasis2 b 0⟫_ℝ • b 0 + ⟪x, dualBasis2 b 1⟫_ℝ • b 1)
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
    exact sub_eq_zero.mp (by ext i; fin_cases i <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hd)
  let e : E2 ≃ₗ[ℝ] E2 :=
    { toFun := fun x => ⟪x, d₁ 0⟫_ℝ • b₂ 0 + ⟪x, d₁ 1⟫_ℝ • b₂ 1
      invFun := fun y => ⟪y, d₂ 0⟫_ℝ • b₁ 0 + ⟪y, d₂ 1⟫_ℝ • b₁ 1
      map_add' := fun x y => by simp only [inner_add_left, add_smul]; abel
      map_smul' := fun c x => by
        simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, mul_smul, smul_add]
      left_inv := fun x => by
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, d₂, dualBasis2_inner hlin2]
        norm_num; exact (hdecomp hlin1 x).symm
      right_inv := fun y => by
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, d₁, dualBasis2_inner hlin1]
        norm_num; exact (hdecomp hlin2 y).symm }
  let O : E2 ≃ₗᵢ[ℝ] E2 :=
    { toLinearEquiv := e
      norm_map' := fun x => by
        have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
          conv_rhs => rw [hdecomp hlin1 x]
          change ‖⟪x, d₁ 0⟫_ℝ • b₂ 0 + ⟪x, d₁ 1⟫_ℝ • b₂ 1‖ ^ 2 =
            ‖⟪x, d₁ 0⟫_ℝ • b₁ 0 + ⟪x, d₁ 1⟫_ℝ • b₁ 1‖ ^ 2
          rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
          simp only [RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs,
            h₁.2.1, h₁.2.2.1, h₁.2.2.2, h₂.2.1, h₂.2.2.1, h₂.2.2.2]
        nlinarith [norm_nonneg (e x), norm_nonneg x] }
  refine ⟨O, ?_, ?_⟩
  · change ⟪b₁ 0, d₁ 0⟫_ℝ • b₂ 0 + ⟪b₁ 0, d₁ 1⟫_ℝ • b₂ 1 = b₂ 0
    simp [d₁, dualBasis2_inner hlin1]
  · change ⟪b₁ 1, d₁ 0⟫_ℝ • b₂ 0 + ⟪b₁ 1, d₁ 1⟫_ℝ • b₂ 1 = b₂ 1
    simp [d₁, dualBasis2_inner hlin1]

/-- Covering radius `1 / √3` and deep-hole characterization `{±ζ} + Λ'` for a unit triangular
lattice `IsTriangularLattice2 Λ' 1`. -/
private theorem triangular_covering_1 {Λ' : Fin 2 → E2} (hΛ : IsTriangularLattice2 Λ' 1) :
    let ζ : E2 := (1 / 3 : ℝ) • (Λ' 0 - Λ' 1)
    (∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 Λ' m‖ ≤ 1 / Real.sqrt 3) ∧
    (∀ η : E2, (∀ m : Fin 2 → ℤ, 1 / 3 ≤ ‖η - shift2 Λ' m‖ ^ 2) →
      ∃ m : Fin 2 → ℤ, η = ζ + shift2 Λ' m ∨ η = -ζ + shift2 Λ' m) := by
  let ζ : E2 := (1 / 3 : ℝ) • (Λ' 0 - Λ' 1)
  let r : Fin 2 → E2 := ![Λ' 0, -(Λ' 1)]
  have hr_lin : LinearIndependent ℝ r := by
    apply linIndep_of_det2_ne_zero
    have : det2 r = -det2 Λ' := by simp [det2, r]; ring
    rw [this]; exact neg_ne_zero.mpr (det2_ne_zero_of_linIndep hΛ.linIndep)
  have hr0 : ‖r 0‖ = 1 := hΛ.2.1
  have hr1 : ‖r 1‖ = 1 := by change ‖-(Λ' 1)‖ = 1; rw [norm_neg]; exact hΛ.2.2.1
  have hrin : ⟪r 0, r 1⟫_ℝ = 1 / 2 := by
    change ⟪Λ' 0, -(Λ' 1)⟫_ℝ = 1 / 2
    rw [inner_neg_right, hΛ.2.2.2]; norm_num
  have hζ_eq : ζ = (1 / 3 : ℝ) • (r 0 + r 1) := by
    simp only [ζ, r, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]
  have hζ0 : 2 * ⟪ζ, r 0⟫_ℝ = ‖r 0‖ ^ 2 := by
    rw [hζ_eq, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, real_inner_comm (r 0) (r 1), hr0, hrin]; norm_num
  have hζ1 : 2 * ⟪ζ, r 1⟫_ℝ = ‖r 1‖ ^ 2 := by
    rw [hζ_eq, inner_smul_left, inner_add_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hr1, hrin]; norm_num
  have hζ_sq : ‖ζ‖ ^ 2 = 1 / 3 := by
    rw [hζ_eq, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, norm_add_sq_real,
      hr0, hr1, hrin]; norm_num
  have hid (s t : ℝ) :
      let x := s • r 0 + t • r 1
      (1 - s - t) * ‖x‖ ^ 2 + s * ‖x - r 0‖ ^ 2 + t * ‖x - r 1‖ ^ 2 = ‖ζ‖ ^ 2 - ‖x - ζ‖ ^ 2 := by
    intro x
    have h1 : ‖x - r 0‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, r 0⟫_ℝ + ‖r 0‖ ^ 2 := norm_sub_sq_real x (r 0)
    have h2 : ‖x - r 1‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, r 1⟫_ℝ + ‖r 1‖ ^ 2 := norm_sub_sq_real x (r 1)
    have h3 : ‖x - ζ‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, ζ⟫_ℝ + ‖ζ‖ ^ 2 := norm_sub_sq_real x ζ
    have h4 : 2 * ⟪x, ζ⟫_ℝ = s * (2 * ⟪ζ, r 0⟫_ℝ) + t * (2 * ⟪ζ, r 1⟫_ℝ) := by
      dsimp only [x]; rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, real_inner_comm _ ζ]; ring
    have h5 : ‖x‖ ^ 2 = s * ⟪x, r 0⟫_ℝ + t * ⟪x, r 1⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rhs; dsimp only [x]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    rw [h1, h2, h3, ← hζ0, ← hζ1]
    linear_combination 2 * h5 - h4
  have hdecomp (η : E2) : ∃ (k0 k1 : ℤ) (s t : ℝ),
      0 ≤ s ∧ s < 1 ∧ 0 ≤ t ∧ t < 1 ∧ η - shift2 r ![k0, k1] = s • r 0 + t • r 1 := by
    let d := dualBasis2 r
    let α0 := ⟪η, d 0⟫_ℝ
    let α1 := ⟪η, d 1⟫_ℝ
    have hdec : η = α0 • r 0 + α1 • r 1 := by
      have hd := det2_ne_zero_of_linIndep (dualBasis2_linIndep hr_lin)
      let w := η - (α0 • r 0 + α1 • r 1)
      have hw0 : ⟪w, d 0⟫_ℝ = 0 := by
        simp only [w, α0, α1, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          d, dualBasis2_inner hr_lin]; norm_num
      have hw1 : ⟪w, d 1⟫_ℝ = 0 := by
        simp only [w, α0, α1, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          d, dualBasis2_inner hr_lin]; norm_num
      have e0 : w 0 * d 0 0 + w 1 * d 0 1 = 0 := by simpa [inner_e2] using hw0
      have e1 : w 0 * d 1 0 + w 1 * d 1 1 = 0 := by simpa [inner_e2] using hw1
      have h0 : w 0 * det2 d = 0 := by unfold det2; linear_combination d 1 1 * e0 - d 0 1 * e1
      have h1 : w 1 * det2 d = 0 := by unfold det2; linear_combination -d 1 0 * e0 + d 0 0 * e1
      exact sub_eq_zero.mp (by ext i; fin_cases i <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hd)
    refine ⟨⌊α0⌋, ⌊α1⌋, α0 - (⌊α0⌋ : ℝ), α1 - (⌊α1⌋ : ℝ),
      Int.fract_nonneg α0, Int.fract_lt_one α0, Int.fract_nonneg α1, Int.fract_lt_one α1, ?_⟩
    conv_lhs => rw [hdec]
    simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one]; module
  have hsh_eq (m : Fin 2 → ℤ) : shift2 r m = shift2 Λ' ![m 0, -m 1] := by
    simp [shift2, r]
  constructor
  · intro η
    obtain ⟨k0, k1, s, t, hs0, hs1, ht0, ht1, hshift⟩ := hdecomp η
    have hex_r : ∃ m : Fin 2 → ℤ, ‖η - shift2 r m‖ ^ 2 ≤ 1 / 3 := by
      let x' := s • r 0 + t • r 1
      have hx' : η - shift2 r ![k0, k1] = x' := hshift
      by_cases hst : s + t ≤ 1
      · have havg : (1 - s - t) * ‖x'‖ ^ 2 + s * ‖x' - r 0‖ ^ 2 + t * ‖x' - r 1‖ ^ 2 ≤ 1 / 3 := by
          have := hid s t; dsimp only at this; rw [hζ_sq] at this; linarith [sq_nonneg ‖x' - ζ‖]
        by_cases hA : ‖x'‖ ^ 2 ≤ 1 / 3
        · exact ⟨![k0, k1], by rw [hx']; exact hA⟩
        · by_cases hB : ‖x' - r 0‖ ^ 2 ≤ 1 / 3
          · exact ⟨![k0 + 1, k1], by
              have : η - shift2 r ![k0 + 1, k1] = x' - r 0 := by rw [← hx']; simp [shift2]; module
              rw [this]; exact hB⟩
          · refine ⟨![k0, k1 + 1], ?_⟩
            have : η - shift2 r ![k0, k1 + 1] = x' - r 1 := by rw [← hx']; simp [shift2]; module
            rw [this]; push Not at hA hB; by_contra hC; push Not at hC
            let mv := min (‖x'‖ ^ 2) (min (‖x' - r 0‖ ^ 2) (‖x' - r 1‖ ^ 2))
            have hm : 1 / 3 < mv := lt_min hA (lt_min hB hC)
            have hge : mv ≤ (1 - s - t) * ‖x'‖ ^ 2 + s * ‖x' - r 0‖ ^ 2 + t * ‖x' - r 1‖ ^ 2 := by
              nlinarith [min_le_left (‖x'‖ ^ 2) (min (‖x' - r 0‖ ^ 2) (‖x' - r 1‖ ^ 2)),
                (min_le_right (‖x'‖ ^ 2) _).trans (min_le_left (‖x' - r 0‖ ^ 2) (‖x' - r 1‖ ^ 2)),
                (min_le_right (‖x'‖ ^ 2) _).trans (min_le_right (‖x' - r 0‖ ^ 2) (‖x' - r 1‖ ^ 2))]
            linarith
      · push Not at hst
        let s' := 1 - s; let t' := 1 - t; let y' := s' • r 0 + t' • r 1
        have havg : (1 - s' - t') * ‖y'‖ ^ 2 + s' * ‖y' - r 0‖ ^ 2 + t' * ‖y' - r 1‖ ^ 2 ≤ 1 / 3 := by
          have := hid s' t'; dsimp only at this; rw [hζ_sq] at this; linarith [sq_nonneg ‖y' - ζ‖]
        have hy0 : η - shift2 r ![k0 + 1, k1 + 1] = -y' := by
          have : η - shift2 r ![k0 + 1, k1 + 1] = x' - r 0 - r 1 := by rw [← hx']; simp [shift2]; module
          rw [this]; simp only [x', y', s', t']; module
        have hy1 : η - shift2 r ![k0, k1 + 1] = -(y' - r 0) := by
          have : η - shift2 r ![k0, k1 + 1] = x' - r 1 := by rw [← hx']; simp [shift2]; module
          rw [this]; simp only [x', y', s', t']; module
        have hy2 : η - shift2 r ![k0 + 1, k1] = -(y' - r 1) := by
          have : η - shift2 r ![k0 + 1, k1] = x' - r 0 := by rw [← hx']; simp [shift2]; module
          rw [this]; simp only [x', y', s', t']; module
        by_cases hA : ‖y'‖ ^ 2 ≤ 1 / 3
        · exact ⟨![k0 + 1, k1 + 1], by rw [hy0, norm_neg]; exact hA⟩
        · by_cases hB : ‖y' - r 0‖ ^ 2 ≤ 1 / 3
          · exact ⟨![k0, k1 + 1], by rw [hy1, norm_neg]; exact hB⟩
          · refine ⟨![k0 + 1, k1], ?_⟩
            rw [hy2, norm_neg]; push Not at hA hB; by_contra hC; push Not at hC
            let mv := min (‖y'‖ ^ 2) (min (‖y' - r 0‖ ^ 2) (‖y' - r 1‖ ^ 2))
            have hm : 1 / 3 < mv := lt_min hA (lt_min hB hC)
            have hge : mv ≤ (1 - s' - t') * ‖y'‖ ^ 2 + s' * ‖y' - r 0‖ ^ 2 + t' * ‖y' - r 1‖ ^ 2 := by
              nlinarith [min_le_left (‖y'‖ ^ 2) (min (‖y' - r 0‖ ^ 2) (‖y' - r 1‖ ^ 2)),
                (min_le_right (‖y'‖ ^ 2) _).trans (min_le_left (‖y' - r 0‖ ^ 2) (‖y' - r 1‖ ^ 2)),
                (min_le_right (‖y'‖ ^ 2) _).trans (min_le_right (‖y' - r 0‖ ^ 2) (‖y' - r 1‖ ^ 2))]
            linarith
    obtain ⟨m, hm⟩ := hex_r
    refine ⟨![m 0, -m 1], ?_⟩
    rw [← hsh_eq m]
    have hsq3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg (η - shift2 r m), show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]
  · intro η hfar
    obtain ⟨k0, k1, s, t, hs0, hs1, ht0, ht1, hshift⟩ := hdecomp η
    have hfar_r (m : Fin 2 → ℤ) : 1 / 3 ≤ ‖η - shift2 r m‖ ^ 2 := by
      rw [hsh_eq m]; exact hfar ![m 0, -m 1]
    let x' := s • r 0 + t • r 1
    have hx' : η - shift2 r ![k0, k1] = x' := hshift
    by_cases hst : s + t ≤ 1
    · have hA : 1 / 3 ≤ ‖x'‖ ^ 2 := by rw [← hx']; exact hfar_r ![k0, k1]
      have hB : 1 / 3 ≤ ‖x' - r 0‖ ^ 2 := by
        have : η - shift2 r ![k0 + 1, k1] = x' - r 0 := by rw [← hx']; simp [shift2]; module
        rw [← this]; exact hfar_r ![k0 + 1, k1]
      have hC : 1 / 3 ≤ ‖x' - r 1‖ ^ 2 := by
        have : η - shift2 r ![k0, k1 + 1] = x' - r 1 := by rw [← hx']; simp [shift2]; module
        rw [← this]; exact hfar_r ![k0, k1 + 1]
      have hcomb : 1 / 3 ≤ 1 / 3 - ‖x' - ζ‖ ^ 2 := by
        have := hid s t; dsimp only at this; rw [hζ_sq] at this; nlinarith
      have hx'z : x' = ζ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x' - ζ)]))
      refine ⟨![k0, -k1], Or.inl ?_⟩
      have hsh_k : shift2 r ![k0, k1] = shift2 Λ' ![k0, -k1] := by simpa using hsh_eq ![k0, k1]
      change η = ζ + shift2 Λ' ![k0, -k1]
      rw [← hsh_k, ← hx'z, ← hx']; abel
    · push Not at hst
      let s' := 1 - s; let t' := 1 - t; let y' := s' • r 0 + t' • r 1
      have hy0 : η - shift2 r ![k0 + 1, k1 + 1] = -y' := by
        have : η - shift2 r ![k0 + 1, k1 + 1] = x' - r 0 - r 1 := by rw [← hx']; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      have hy1 : η - shift2 r ![k0, k1 + 1] = -(y' - r 0) := by
        have : η - shift2 r ![k0, k1 + 1] = x' - r 1 := by rw [← hx']; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      have hy2 : η - shift2 r ![k0 + 1, k1] = -(y' - r 1) := by
        have : η - shift2 r ![k0 + 1, k1] = x' - r 0 := by rw [← hx']; simp [shift2]; module
        rw [this]; simp only [x', y', s', t']; module
      have hA : 1 / 3 ≤ ‖y'‖ ^ 2 := by have := hfar_r ![k0 + 1, k1 + 1]; rwa [hy0, norm_neg] at this
      have hB : 1 / 3 ≤ ‖y' - r 0‖ ^ 2 := by have := hfar_r ![k0, k1 + 1]; rwa [hy1, norm_neg] at this
      have hC : 1 / 3 ≤ ‖y' - r 1‖ ^ 2 := by have := hfar_r ![k0 + 1, k1]; rwa [hy2, norm_neg] at this
      have hcomb : 1 / 3 ≤ 1 / 3 - ‖y' - ζ‖ ^ 2 := by
        have := hid s' t'; dsimp only at this; rw [hζ_sq] at this; nlinarith
      have hy'z : y' = ζ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y' - ζ)]))
      refine ⟨![k0 + 1, -(k1 + 1)], Or.inr ?_⟩
      have hsh_k : shift2 r ![k0 + 1, k1 + 1] = shift2 Λ' ![k0 + 1, -(k1 + 1)] := by
        simpa using hsh_eq ![k0 + 1, k1 + 1]
      change η = -ζ + shift2 Λ' ![k0 + 1, -(k1 + 1)]
      rw [← hsh_k, ← hy'z, ← hy0]; abel

/-- In `E2`, a nonzero vector `v` of norm `r` has at most two 120° companions of norm `r`. -/
private theorem triangular_two_companions {r : ℝ} (hr : 0 < r) {v w₁ w₂ w : E2} (hv : ‖v‖ = r)
    (hw1 : ‖w₁‖ = r ∧ ⟪v, w₁⟫_ℝ = -(r ^ 2 / 2))
    (hw2 : ‖w₂‖ = r ∧ ⟪v, w₂⟫_ℝ = -(r ^ 2 / 2))
    (hne : w₁ ≠ w₂)
    (hw : ‖w‖ = r ∧ ⟪v, w⟫_ℝ = -(r ^ 2 / 2)) :
    w = w₁ ∨ w = w₂ := by
  let u₁ := w₁ + (1 / 2 : ℝ) • v
  let u₂ := w₂ + (1 / 2 : ℝ) • v
  let u := w + (1 / 2 : ℝ) • v
  have hu1_v : ⟪u₁, v⟫_ℝ = 0 := by
    dsimp only [u₁]; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm v w₁, real_inner_self_eq_norm_sq, hw1.2, hv]; ring
  have hu2_v : ⟪u₂, v⟫_ℝ = 0 := by
    dsimp only [u₂]; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm v w₂, real_inner_self_eq_norm_sq, hw2.2, hv]; ring
  have hu_v : ⟪u, v⟫_ℝ = 0 := by
    dsimp only [u]; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm v w, real_inner_self_eq_norm_sq, hw.2, hv]; ring
  have hu1_sq : ‖u₁‖ ^ 2 = (3 / 4 : ℝ) * r ^ 2 := by
    dsimp only [u₁]; rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
      inner_smul_right, real_inner_comm v w₁, hw1.1, hw1.2, hv]; ring
  have hu2_sq : ‖u₂‖ ^ 2 = (3 / 4 : ℝ) * r ^ 2 := by
    dsimp only [u₂]; rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
      inner_smul_right, real_inner_comm v w₂, hw2.1, hw2.2, hv]; ring
  have hu_sq : ‖u‖ ^ 2 = (3 / 4 : ℝ) * r ^ 2 := by
    dsimp only [u]; rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
      inner_smul_right, real_inner_comm v w, hw.1, hw.2, hv]; ring
  have hdet_zero (a b : E2) (ha : ⟪a, v⟫_ℝ = 0) (hb : ⟪b, v⟫_ℝ = 0) : det2 ![a, b] = 0 := by
    have ea : a 0 * v 0 + a 1 * v 1 = 0 := by simpa [inner_e2] using ha
    have eb : b 0 * v 0 + b 1 * v 1 = 0 := by simpa [inner_e2] using hb
    have h0 : det2 ![a, b] * v 0 = 0 := by
      simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination b 1 * ea - a 1 * eb
    have h1 : det2 ![a, b] * v 1 = 0 := by
      simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination -b 0 * ea + a 0 * eb
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall; push Not at hall
      have : ‖v‖ ^ 2 = 0 := by rw [norm_sq_e2, hall.1, hall.2]; ring
      rw [hv] at this; nlinarith
    rcases hv_ne with h | h
    · exact (mul_eq_zero.mp h0).resolve_right h
    · exact (mul_eq_zero.mp h1).resolve_right h
  have hpm (a b : E2) (ha : ⟪a, v⟫_ℝ = 0) (hb : ⟪b, v⟫_ℝ = 0)
      (hsa : ‖a‖ ^ 2 = (3 / 4 : ℝ) * r ^ 2) (hsb : ‖b‖ ^ 2 = (3 / 4 : ℝ) * r ^ 2) :
      a = b ∨ a = -b := by
    have hd := hdet_zero a b ha hb
    have hsq := det2_sq_eq ![a, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
    rw [hd, zero_pow (by norm_num), hsa, hsb] at hsq
    have hin : ⟪a, b⟫_ℝ = (3 / 4 : ℝ) * r ^ 2 ∨ ⟪a, b⟫_ℝ = -((3 / 4 : ℝ) * r ^ 2) := by
      have : (⟪a, b⟫_ℝ - (3 / 4 : ℝ) * r ^ 2) * (⟪a, b⟫_ℝ + (3 / 4 : ℝ) * r ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hin with h | h
    · left; apply sub_eq_zero.mp; apply norm_eq_zero.mp
      have : ‖a - b‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hsa, hsb, h]; ring
      nlinarith [norm_nonneg (a - b)]
    · right; apply eq_neg_of_add_eq_zero_left; apply norm_eq_zero.mp
      have : ‖a + b‖ ^ 2 = 0 := by rw [norm_add_sq_real, hsa, hsb, h]; ring
      nlinarith [norm_nonneg (a + b)]
  have hu12 : u₂ = -u₁ := by
    rcases hpm u₂ u₁ hu2_v hu1_v hu2_sq hu1_sq with h | h
    · exfalso; apply hne
      have : w₂ + (1 / 2 : ℝ) • v = w₁ + (1 / 2 : ℝ) • v := h
      exact (add_right_cancel this).symm
    · exact h
  rcases hpm u u₁ hu_v hu1_v hu_sq hu1_sq with h | h
  · left; exact add_right_cancel h
  · right; rw [← hu12] at h; exact add_right_cancel h

/-- Two triangular lattices of the same minimum `r` sharing a single vector of length `r` coincide! -/
private theorem triangular_same_of_shared_min {H₁ H₂ : Fin 2 → E2} {r : ℝ}
    (h₁ : IsTriangularLattice2 H₁ r) (h₂ : IsTriangularLattice2 H₂ r)
    (hmem : H₁ 0 ∈ Set.range (shift2 H₂)) :
    Set.range (shift2 H₁) = Set.range (shift2 H₂) := by
  obtain ⟨m, hm⟩ := hmem
  have hnorm_m : ‖shift2 H₂ m‖ ^ 2 = r ^ 2 := by rw [hm, h₁.2.1]
  have hq : r ^ 2 * ((m 0 : ℝ) ^ 2 - (m 0 : ℝ) * (m 1 : ℝ) + (m 1 : ℝ) ^ 2) = r ^ 2 := by
    have hq_lhs : ‖shift2 H₂ m‖ ^ 2 = r ^ 2 * ((m 0 : ℝ) ^ 2 - (m 0 : ℝ) * (m 1 : ℝ) + (m 1 : ℝ) ^ 2) := by
      unfold shift2
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs, h₂.2.1, h₂.2.2.1, h₂.2.2.2]
      ring
    linarith
  have hquad1 : m 0 ^ 2 - m 0 * m 1 + m 1 ^ 2 = 1 := by
    have hr2 : (0 : ℝ) < r ^ 2 := sq_pos_of_pos h₂.1
    have : ((m 0 ^ 2 - m 0 * m 1 + m 1 ^ 2 : ℤ) : ℝ) = 1 := by push_cast; nlinarith
    exact_mod_cast this
  let m₁ : Fin 2 → ℤ := ![-m 1, m 0 - m 1]
  let m₂ : Fin 2 → ℤ := ![m 1 - m 0, -m 0]
  have hm_norm (n : Fin 2 → ℤ) (hqn : n 0 ^ 2 - n 0 * n 1 + n 1 ^ 2 = 1) : ‖shift2 H₂ n‖ = r := by
    have hsq : ‖shift2 H₂ n‖ ^ 2 = r ^ 2 := by
      unfold shift2; rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real, Real.norm_eq_abs, mul_pow, sq_abs, h₂.2.1, h₂.2.2.1, h₂.2.2.2]
      have hr1 : ((n 0 ^ 2 - n 0 * n 1 + n 1 ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast hqn
      push_cast at hr1; nlinarith
    nlinarith [norm_nonneg (shift2 H₂ n), h₂.1]
  have hm_in (n : Fin 2 → ℤ) : ⟪shift2 H₂ m, shift2 H₂ n⟫_ℝ =
      r ^ 2 * ((m 0 : ℝ) * (n 0 : ℝ) - ((m 0 : ℝ) * (n 1 : ℝ) + (m 1 : ℝ) * (n 0 : ℝ)) / 2 + (m 1 : ℝ) * (n 1 : ℝ)) := by
    unfold shift2
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm (H₂ 0) (H₂ 1),
      h₂.2.1, h₂.2.2.1, h₂.2.2.2]
    ring
  have hw1 : ‖shift2 H₂ m₁‖ = r ∧ ⟪H₁ 0, shift2 H₂ m₁⟫_ℝ = -(r ^ 2 / 2) := by
    refine ⟨hm_norm m₁ (by dsimp only [m₁]; simp; nlinarith), ?_⟩
    rw [← hm, hm_in m₁]; dsimp only [m₁]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_neg, Int.cast_sub]
    have hr1 : ((m 0 ^ 2 - m 0 * m 1 + m 1 ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast hquad1
    push_cast at hr1; nlinarith
  have hw2 : ‖shift2 H₂ m₂‖ = r ∧ ⟪H₁ 0, shift2 H₂ m₂⟫_ℝ = -(r ^ 2 / 2) := by
    refine ⟨hm_norm m₂ (by dsimp only [m₂]; simp; nlinarith), ?_⟩
    rw [← hm, hm_in m₂]; dsimp only [m₂]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_neg, Int.cast_sub]
    have hr1 : ((m 0 ^ 2 - m 0 * m 1 + m 1 ^ 2 : ℤ) : ℝ) = 1 := by exact_mod_cast hquad1
    push_cast at hr1; nlinarith
  have hne12 : shift2 H₂ m₁ ≠ shift2 H₂ m₂ := by
    intro heq
    have h0 : shift2 H₂ (m₁ - m₂) = 0 := by
      have : shift2 H₂ (m₁ - m₂) = shift2 H₂ m₁ - shift2 H₂ m₂ := by simp [shift2]; module
      rw [this, heq, sub_self]
    have hlin := Fintype.linearIndependent_iff.mp h₂.linIndep (fun i => ((m₁ - m₂) i : ℝ))
      (by rw [Fin.sum_univ_two]; exact h0)
    have h0' : m₁ 0 = m₂ 0 := by
      have : ((m₁ 0 - m₂ 0 : ℤ) : ℝ) = 0 := by simpa using hlin 0
      have : m₁ 0 - m₂ 0 = 0 := Int.cast_eq_zero.mp this; omega
    have h1' : m₁ 1 = m₂ 1 := by
      have : ((m₁ 1 - m₂ 1 : ℤ) : ℝ) = 0 := by simpa using hlin 1
      have : m₁ 1 - m₂ 1 = 0 := Int.cast_eq_zero.mp this; omega
    dsimp only [m₁, m₂] at h0' h1'; simp at h0' h1'; nlinarith
  have hcases := triangular_two_companions h₂.1 h₁.2.1 hw1 hw2 hne12 ⟨h₁.2.2.1, h₁.2.2.2⟩
  -- In both cases, `H₁ 0 = shift2 H₂ m` and `H₁ 1 = shift2 H₂ m_k` with `det = ±1`, so ranges coincide!
  have hrange_det (n : Fin 2 → ℤ) (hH1 : H₁ 1 = shift2 H₂ n)
      (hdet1 : m 0 * n 1 - m 1 * n 0 = 1 ∨ m 0 * n 1 - m 1 * n 0 = -1) :
      Set.range (shift2 H₁) = Set.range (shift2 H₂) := by
    ext x; constructor
    · rintro ⟨k, rfl⟩
      refine ⟨![k 0 * m 0 + k 1 * n 0, k 0 * m 1 + k 1 * n 1], ?_⟩
      unfold shift2; rw [← hm, hH1]; unfold shift2; push_cast; module
    · rintro ⟨k, rfl⟩
      rcases hdet1 with hd | hd
      · refine ⟨![n 1 * k 0 - n 0 * k 1, -m 1 * k 0 + m 0 * k 1], ?_⟩
        unfold shift2; rw [← hm, hH1]; unfold shift2
        have c0 : ((n 1 * k 0 - n 0 * k 1 : ℤ) : ℝ) * (m 0 : ℝ) + ((-m 1 * k 0 + m 0 * k 1 : ℤ) : ℝ) * (n 0 : ℝ) = (k 0 : ℝ) := by
          have hdr : ((m 0 * n 1 - m 1 * n 0 : ℤ) : ℝ) = 1 := by exact_mod_cast hd
          push_cast at hdr ⊢; linear_combination (k 0 : ℝ) * hdr
        have c1 : ((n 1 * k 0 - n 0 * k 1 : ℤ) : ℝ) * (m 1 : ℝ) + ((-m 1 * k 0 + m 0 * k 1 : ℤ) : ℝ) * (n 1 : ℝ) = (k 1 : ℝ) := by
          have hdr : ((m 0 * n 1 - m 1 * n 0 : ℤ) : ℝ) = 1 := by exact_mod_cast hd
          push_cast at hdr ⊢; linear_combination (k 1 : ℝ) * hdr
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have heq : (((n 1 * k 0 - n 0 * k 1 : ℤ) : ℝ) * (m 0 : ℝ)) • H₂ 0 +
            (((n 1 * k 0 - n 0 * k 1 : ℤ) : ℝ) * (m 1 : ℝ)) • H₂ 1 +
            ((((-m 1 * k 0 + m 0 * k 1 : ℤ) : ℝ) * (n 0 : ℝ)) • H₂ 0 +
              (((-m 1 * k 0 + m 0 * k 1 : ℤ) : ℝ) * (n 1 : ℝ)) • H₂ 1) =
            (((n 1 * k 0 - n 0 * k 1 : ℤ) : ℝ) * (m 0 : ℝ) + ((-m 1 * k 0 + m 0 * k 1 : ℤ) : ℝ) * (n 0 : ℝ)) • H₂ 0 +
            (((n 1 * k 0 - n 0 * k 1 : ℤ) : ℝ) * (m 1 : ℝ) + ((-m 1 * k 0 + m 0 * k 1 : ℤ) : ℝ) * (n 1 : ℝ)) • H₂ 1 := by
          module
        rw [heq, c0, c1]
      · refine ⟨![-(n 1 * k 0 - n 0 * k 1), -(-m 1 * k 0 + m 0 * k 1)], ?_⟩
        unfold shift2; rw [← hm, hH1]; unfold shift2
        have c0 : ((-(n 1 * k 0 - n 0 * k 1) : ℤ) : ℝ) * (m 0 : ℝ) + ((-(-m 1 * k 0 + m 0 * k 1) : ℤ) : ℝ) * (n 0 : ℝ) = (k 0 : ℝ) := by
          have hdr : ((m 0 * n 1 - m 1 * n 0 : ℤ) : ℝ) = -1 := by exact_mod_cast hd
          push_cast at hdr ⊢; linear_combination -(k 0 : ℝ) * hdr
        have c1 : ((-(n 1 * k 0 - n 0 * k 1) : ℤ) : ℝ) * (m 1 : ℝ) + ((-(-m 1 * k 0 + m 0 * k 1) : ℤ) : ℝ) * (n 1 : ℝ) = (k 1 : ℝ) := by
          have hdr : ((m 0 * n 1 - m 1 * n 0 : ℤ) : ℝ) = -1 := by exact_mod_cast hd
          push_cast at hdr ⊢; linear_combination -(k 1 : ℝ) * hdr
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have heq : (((-(n 1 * k 0 - n 0 * k 1) : ℤ) : ℝ) * (m 0 : ℝ)) • H₂ 0 +
            (((-(n 1 * k 0 - n 0 * k 1) : ℤ) : ℝ) * (m 1 : ℝ)) • H₂ 1 +
            ((((-(-m 1 * k 0 + m 0 * k 1) : ℤ) : ℝ) * (n 0 : ℝ)) • H₂ 0 +
              (((-(-m 1 * k 0 + m 0 * k 1) : ℤ) : ℝ) * (n 1 : ℝ)) • H₂ 1) =
            (((-(n 1 * k 0 - n 0 * k 1) : ℤ) : ℝ) * (m 0 : ℝ) + ((-(-m 1 * k 0 + m 0 * k 1) : ℤ) : ℝ) * (n 0 : ℝ)) • H₂ 0 +
            (((-(n 1 * k 0 - n 0 * k 1) : ℤ) : ℝ) * (m 1 : ℝ) + ((-(-m 1 * k 0 + m 0 * k 1) : ℤ) : ℝ) * (n 1 : ℝ)) • H₂ 1 := by
          module
        rw [heq, c0, c1]
  rcases hcases with h | h
  · exact hrange_det m₁ h (Or.inl (by dsimp only [m₁]; simp; linarith))
  · exact hrange_det m₂ h (Or.inr (by dsimp only [m₂]; simp; linarith))

/-- Three unit complex numbers summing to `0` differ by multiplication by `ω` and `ω²`. -/
private theorem cube_root_sum_zero {u₀ u₁ u₂ : ℂ}
    (h0 : ‖u₀‖ = 1) (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1)
    (hsum : u₀ + u₁ + u₂ = 0) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (u₁ = u₀ * ω ∧ u₂ = u₀ * ω ^ 2) ∨ (u₁ = u₀ * ω ^ 2 ∧ u₂ = u₀ * ω) := by
  intro ω
  have hu0_ne : u₀ ≠ 0 := fun h => by rw [h, norm_zero] at h0; norm_num at h0
  let a : ℂ := u₁ / u₀
  let b : ℂ := u₂ / u₀
  have ha_norm : ‖a‖ = 1 := by dsimp only [a]; rw [norm_div, h1, h0, div_one]
  have hb_norm : ‖b‖ = 1 := by dsimp only [b]; rw [norm_div, h2, h0, div_one]
  have hab : 1 + a + b = 0 := by
    dsimp only [a, b]; field_simp [hu0_ne]; linear_combination hsum
  have ha_sq : a.re ^ 2 + a.im ^ 2 = 1 := by
    have := Complex.sq_norm a; rw [ha_norm, one_pow, Complex.normSq_apply] at this; linarith
  have ha1_sq : (1 + a.re) ^ 2 + a.im ^ 2 = 1 := by
    have h1a : 1 + a = -b := by linear_combination hab
    have hnorm : ‖1 + a‖ = 1 := by rw [h1a, norm_neg, hb_norm]
    have := Complex.sq_norm (1 + a); rw [hnorm, one_pow, Complex.normSq_apply] at this
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at this
    nlinarith
  have ha_re : a.re = -(1 / 2) := by nlinarith
  have ha_im_sq : a.im ^ 2 = 3 / 4 := by nlinarith
  have hω_val : ω = ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ := by
    dsimp only [ω]
    have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, mul_one,
        add_zero]
      have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, mul_one,
        zero_add]
      have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hω2_val : ω ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
    rw [sq, hω_val]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext <;> simp <;> nlinarith
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    rw [hω2_val, hω_val]; apply Complex.ext
    · simp; ring
    · simp
  have ha_im_cases : a.im = Real.sqrt 3 / 2 ∨ a.im = -(Real.sqrt 3 / 2) := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : (a.im - Real.sqrt 3 / 2) * (a.im + Real.sqrt 3 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases ha_im_cases with him | him
  · left
    have ha_eq : a = ω := by rw [hω_val]; exact Complex.ext ha_re him
    have hb_eq : b = ω ^ 2 := by linear_combination hab - hω_sum - ha_eq
    exact ⟨by dsimp only [a] at ha_eq; rw [← ha_eq]; field_simp [hu0_ne],
      by dsimp only [b] at hb_eq; rw [← hb_eq]; field_simp [hu0_ne]⟩
  · right
    have ha_eq : a = ω ^ 2 := by rw [hω2_val]; exact Complex.ext ha_re him
    have hb_eq : b = ω := by linear_combination hab - hω_sum - ha_eq
    exact ⟨by dsimp only [a] at ha_eq; rw [← ha_eq]; field_simp [hu0_ne],
      by dsimp only [b] at hb_eq; rw [← hb_eq]; field_simp [hu0_ne]⟩

/-- Combine two planar linear isometries into a 4D block-diagonal linear isometry `E4 ≃ₗᵢ[ℝ] E4`. -/
private def combine2Iso (OX OY : E2 ≃ₗᵢ[ℝ] E2) : E4 ≃ₗᵢ[ℝ] E4 :=
  { toLinearEquiv :=
      { toFun := fun v => combine2 (OX (projX v)) (OY (projY v))
        invFun := fun v => combine2 (OX.symm (projX v)) (OY.symm (projY v))
        map_add' := fun u v => by
          have hx : projX (u + v) = projX u + projX v := by ext j; fin_cases j <;> simp [projX]
          have hy : projY (u + v) = projY u + projY v := by ext j; fin_cases j <;> simp [projY]
          rw [hx, hy, map_add, map_add]; ext j; fin_cases j <;> simp [combine2]
        map_smul' := fun c u => by
          have hx : projX (c • u) = c • projX u := by ext j; fin_cases j <;> simp [projX]
          have hy : projY (c • u) = c • projY u := by ext j; fin_cases j <;> simp [projY]
          rw [hx, hy, map_smul, map_smul]; ext j; fin_cases j <;> simp [combine2]
        left_inv := fun v => by
          dsimp only
          have hx : projX (combine2 (OX (projX v)) (OY (projY v))) = OX (projX v) := by
            ext j; fin_cases j <;> simp [projX, combine2]
          have hy : projY (combine2 (OX (projX v)) (OY (projY v))) = OY (projY v) := by
            ext j; fin_cases j <;> simp [projY, combine2]
          rw [hx, hy, OX.symm_apply_apply, OY.symm_apply_apply]
          ext j; fin_cases j <;> simp [combine2, projX, projY]
        right_inv := fun v => by
          dsimp only
          have hx : projX (combine2 (OX.symm (projX v)) (OY.symm (projY v))) = OX.symm (projX v) := by
            ext j; fin_cases j <;> simp [projX, combine2]
          have hy : projY (combine2 (OX.symm (projX v)) (OY.symm (projY v))) = OY.symm (projY v) := by
            ext j; fin_cases j <;> simp [projY, combine2]
          rw [hx, hy, OX.apply_symm_apply, OY.apply_symm_apply]
          ext j; fin_cases j <;> simp [combine2, projX, projY] }
    norm_map' := fun v => by
      have hsq : ‖combine2 (OX (projX v)) (OY (projY v))‖ ^ 2 = ‖v‖ ^ 2 := by
        have h1 (a b : E2) : ‖combine2 a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_four, Fin.sum_univ_two, combine2, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]; ring
        have h2 : ‖v‖ ^ 2 = ‖projX v‖ ^ 2 + ‖projY v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_four, Fin.sum_univ_two, projX, projY, Matrix.cons_val_zero,
            Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
        rw [h1, OX.norm_map, OY.norm_map, h2]
      change ‖combine2 (OX (projX v)) (OY (projY v))‖ = ‖v‖
      nlinarith [norm_nonneg (combine2 (OX (projX v)) (OY (projY v))), norm_nonneg v] }

/-- Two planar bases whose dual lattices coincide generate the same planar lattice. -/
theorem shift2_range_eq_of_dual_range_eq {b₁ b₂ : Fin 2 → E2}
    (hb₁ : LinearIndependent ℝ b₁) (hb₂ : LinearIndependent ℝ b₂)
    (hdual : Set.range (shift2 (dualBasis2 b₁)) = Set.range (shift2 (dualBasis2 b₂))) :
    Set.range (shift2 b₁) = Set.range (shift2 b₂) := by
  have hsub {a c : Fin 2 → E2} (ha : LinearIndependent ℝ a) (hc : LinearIndependent ℝ c)
      (hdc : Set.range (shift2 (dualBasis2 c)) = Set.range (shift2 (dualBasis2 a))) :
      ∀ n : Fin 2 → ℤ, shift2 a n ∈ Set.range (shift2 c) := by
    intro n
    let Λc := dualBasis2 c
    have hΛc_lin := dualBasis2_linIndep hc
    have hint (j : Fin 2) : ∃ k : ℤ, ⟪shift2 a n, Λc j⟫_ℝ = (k : ℝ) := by
      have hmem : Λc j ∈ Set.range (shift2 (dualBasis2 a)) := by
        rw [← hdc]; fin_cases j <;> [exact ⟨![1, 0], by simp [shift2, Λc]⟩; exact ⟨![0, 1], by simp [shift2, Λc]⟩]
      obtain ⟨m, hm⟩ := hmem
      rw [← hm, shift2_inner_dual ha]; exact ⟨_, rfl⟩
    obtain ⟨k0, hk0⟩ := hint 0; obtain ⟨k1, hk1⟩ := hint 1
    refine ⟨![k0, k1], ?_⟩
    have hdiff0 : ⟪shift2 a n - shift2 c ![k0, k1], Λc 0⟫_ℝ = 0 := by
      rw [inner_sub_left, hk0]; unfold shift2; rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, Λc, dualBasis2_inner hc]; norm_num
    have hdiff1 : ⟪shift2 a n - shift2 c ![k0, k1], Λc 1⟫_ℝ = 0 := by
      rw [inner_sub_left, hk1]; unfold shift2; rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, Λc, dualBasis2_inner hc]; norm_num
    let w := shift2 a n - shift2 c ![k0, k1]
    have hdΛ := det2_ne_zero_of_linIndep hΛc_lin
    have e0 : w 0 * Λc 0 0 + w 1 * Λc 0 1 = 0 := by simpa [w, inner_e2] using hdiff0
    have e1 : w 0 * Λc 1 0 + w 1 * Λc 1 1 = 0 := by simpa [w, inner_e2] using hdiff1
    have h0' : w 0 * det2 Λc = 0 := by unfold det2; linear_combination Λc 1 1 * e0 - Λc 0 1 * e1
    have h1' : w 1 * det2 Λc = 0 := by unfold det2; linear_combination -Λc 1 0 * e0 + Λc 0 0 * e1
    exact (sub_eq_zero.mp (by ext i; fin_cases i <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hdΛ)).symm
  ext x; constructor
  · rintro ⟨n, rfl⟩; exact hsub hb₁ hb₂ hdual.symm n
  · rintro ⟨n, rfl⟩; exact hsub hb₂ hb₁ hdual n

/-- Offset recovery from pure cube-root phase relations on `H0d 0` and `H0d 1`. -/
private theorem phase_offset_of_pure_character
    {H0d : Fin 2 → E2} {t : (Fin 2 → ℤ) → E2} {eB : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ)}
    {ε₁ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hH0d_lin : LinearIndependent ℝ H0d)
    (hp1 : ∀ n : Fin 2 → ℤ,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪H0d 0, t (eB n)⟫_ℝ : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪H0d 0, t 0⟫_ℝ : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ (ε₁ * (n 0 - n 1)))
    (hp2 : ∀ n : Fin 2 → ℤ,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪H0d 1, t (eB n)⟫_ℝ : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪H0d 1, t 0⟫_ℝ : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ (ε₁ * (n 0 - n 1)))
    (n : Fin 2 → ℤ) :
    let h0_dual := dualBasis2 H0d
    let h120 : Fin 2 → E2 := fun i => (ε₁ : ℝ) • (![h0_dual 0, -(h0_dual 1)] i)
    ∃ m : Fin 2 → ℤ,
      t (eB n) - t 0 = -(((n 0 - n 1 : ℤ) : ℝ) / 3) • (h120 0 - h120 1) + shift2 h120 m := by
  intro h0_dual h120
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hε1_sq : (ε₁ : ℝ) ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hint_phase (ξ : E2) (hphase :
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t 0⟫_ℝ : ℂ)) * ω ^ (ε₁ * (n 0 - n 1))) :
      ∃ k : ℤ, ⟪ξ, t (eB n) - t 0⟫_ℝ = -(((ε₁ * (n 0 - n 1) : ℤ) : ℝ) / 3) + (k : ℝ) := by
    have hexp1 : Complex.exp ((-(⟪ξ, t (eB n) - t 0⟫_ℝ) - ((ε₁ * (n 0 - n 1) : ℤ) : ℝ) / 3 : ℝ) *
        (2 * Real.pi * Complex.I)) = 1 := by
      have h1 : Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ)) /
          (Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t 0⟫_ℝ : ℂ)) * ω ^ (ε₁ * (n 0 - n 1))) = 1 := by
        rw [hphase, div_self (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (Complex.exp_ne_zero _)))]
      rw [← h1]
      dsimp only [ω]; rw [← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1; rw [inner_sub_right]; push_cast; ring
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)) Complex.I_ne_zero
    have hkeq : (((-(⟪ξ, t (eB n) - t 0⟫_ℝ) - ((ε₁ * (n 0 - n 1) : ℤ) : ℝ) / 3 : ℝ) : ℂ)) = ((k : ℝ) : ℂ) :=
      mul_right_cancel₀ h2piI (by simpa [mul_assoc] using hk)
    have hreal := Complex.ofReal_injective hkeq
    exact ⟨-k, by rw [Int.cast_neg]; linarith⟩
  obtain ⟨k0, hk0⟩ := hint_phase (H0d 0) (hp1 n)
  obtain ⟨k1, hk1⟩ := hint_phase (H0d 1) (hp2 n)
  have hdec (v : E2) : v = ⟪H0d 0, v⟫_ℝ • h0_dual 0 + ⟪H0d 1, v⟫_ℝ • h0_dual 1 := by
    have hd := det2_ne_zero_of_linIndep hH0d_lin
    let w := v - (⟪H0d 0, v⟫_ℝ • h0_dual 0 + ⟪H0d 1, v⟫_ℝ • h0_dual 1)
    have hw0 : ⟪H0d 0, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, inner_add_right, inner_smul_right, h0_dual,
        dualBasis2_inner hH0d_lin]; norm_num
    have hw1 : ⟪H0d 1, w⟫_ℝ = 0 := by
      simp only [w, inner_sub_right, inner_add_right, inner_smul_right, h0_dual,
        dualBasis2_inner hH0d_lin]; norm_num
    have e0 : H0d 0 0 * w 0 + H0d 0 1 * w 1 = 0 := by simpa [inner_e2] using hw0
    have e1 : H0d 1 0 * w 0 + H0d 1 1 * w 1 = 0 := by simpa [inner_e2] using hw1
    have h0' : w 0 * det2 H0d = 0 := by unfold det2; linear_combination H0d 1 1 * e0 - H0d 0 1 * e1
    have h1' : w 1 * det2 H0d = 0 := by unfold det2; linear_combination -H0d 1 0 * e0 + H0d 0 0 * e1
    exact sub_eq_zero.mp (by ext i; fin_cases i <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hd)
  refine ⟨![ε₁ * k0, -(ε₁ * k1)], ?_⟩
  conv_lhs => rw [hdec (t (eB n) - t 0), hk0, hk1]
  have hh120_diff : h120 0 - h120 1 = (ε₁ : ℝ) • (h0_dual 0 + h0_dual 1) := by
    dsimp only [h120]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg, sub_neg_eq_add, smul_add]
  rw [hh120_diff]
  simp only [shift2, h120, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_mul,
    smul_neg, smul_smul, neg_mul, neg_smul, neg_neg, add_smul, smul_add]
  have hε1_mul0 : (ε₁ : ℝ) * (k0 : ℝ) * (ε₁ : ℝ) = (k0 : ℝ) := by linear_combination (k0 : ℝ) * hε1_sq
  have hε1_mul1 : (ε₁ : ℝ) * (k1 : ℝ) * (ε₁ : ℝ) = (k1 : ℝ) := by linear_combination (k1 : ℝ) * hε1_sq
  have hc : ((n 0 - n 1 : ℤ) : ℝ) / 3 * (ε₁ : ℝ) = (ε₁ : ℝ) * ((n 0 - n 1 : ℤ) : ℝ) / 3 := by ring
  rw [hε1_mul0, hε1_mul1, hc]; abel

/-- For a 120° triangular basis `L` of minimum `s`, the flipped dual basis
`![dualBasis2 L 0, -(dualBasis2 L 1)]` is a 120° triangular basis of minimum `2 / (√3 * s)`. -/
private theorem dualBasis2_120_of_triangular {L : Fin 2 → E2} {s : ℝ}
    (hL : IsTriangularLattice2 L s) :
    IsTriangularLattice2 ![dualBasis2 L 0, -(dualBasis2 L 1)] (2 / (Real.sqrt 3 * s)) := by
  have hs : 0 < s := hL.1
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdet_sq : det2 L ^ 2 = (3 / 4 : ℝ) * s ^ 4 := by
    rw [det2_sq_eq, hL.2.1, hL.2.2.1, hL.2.2.2]; ring
  have hsq0 : ‖dualBasis2 L 0‖ ^ 2 = (2 / (Real.sqrt 3 * s)) ^ 2 := by
    have h1 : ‖dualBasis2 L 0‖ ^ 2 = (det2 L)⁻¹ ^ 2 * ‖L 1‖ ^ 2 := by
      simp [dualBasis2, norm_sq_e2]; ring
    rw [h1, hL.2.2.1, inv_pow, hdet_sq, div_pow, mul_pow, h3]
    field_simp [hs.ne']; ring
  have hsq1 : ‖dualBasis2 L 1‖ ^ 2 = (2 / (Real.sqrt 3 * s)) ^ 2 := by
    have h1 : ‖dualBasis2 L 1‖ ^ 2 = (det2 L)⁻¹ ^ 2 * ‖L 0‖ ^ 2 := by
      simp [dualBasis2, norm_sq_e2]; ring
    rw [h1, hL.2.1, inv_pow, hdet_sq, div_pow, mul_pow, h3]
    field_simp [hs.ne']; ring
  have hin : ⟪dualBasis2 L 0, dualBasis2 L 1⟫_ℝ = (2 / (Real.sqrt 3 * s)) ^ 2 / 2 := by
    have h1 : ⟪dualBasis2 L 0, dualBasis2 L 1⟫_ℝ = -((det2 L)⁻¹ ^ 2 * ⟪L 0, L 1⟫_ℝ) := by
      simp [dualBasis2, inner_e2]; ring
    rw [h1, hL.2.2.2, inv_pow, hdet_sq, div_pow, mul_pow, h3]
    field_simp [hs.ne']; ring
  have hpos : 0 < 2 / (Real.sqrt 3 * s) := by positivity
  refine ⟨hpos, ?_, ?_, ?_⟩
  · change ‖dualBasis2 L 0‖ = _; nlinarith [norm_nonneg (dualBasis2 L 0), hpos]
  · change ‖-(dualBasis2 L 1)‖ = _; rw [norm_neg]; nlinarith [norm_nonneg (dualBasis2 L 1), hpos]
  · change ⟪dualBasis2 L 0, -(dualBasis2 L 1)⟫_ℝ = _; rw [inner_neg_right, hin]

/-- Step 7 of Section 5: once all horizontal fibers share the 120° lattice `h120` (minimum `√2`)
with `1/3`-shifted offsets modulo `h120` over the 120° transverse lattice `b120` (minimum `2/√3`),
the configuration is congruent to `D₄`. -/
private theorem rigid_of_aligned_fibers
    {X_lim : Config} {b h120 b120 : Fin 2 → E2}
    {H : (Fin 2 → ℤ) → Fin 2 → E2} {t : (Fin 2 → ℤ) → E2}
    {eB : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ)}
    (hb : LinearIndependent ℝ b)
    (hproj_lim : ∀ i : X_lim.Site, ∃ n : Fin 2 → ℤ, projY (X_lim.pos i) = shift2 b n)
    (hfib_lim : ∀ n : Fin 2 → ℤ, LinearIndependent ℝ (H n) ∧
      ∃ e : (horizFiber X_lim b n).Site ≃ (Fin 2 → ℤ),
        ∀ i : (horizFiber X_lim b n).Site, (horizFiber X_lim b n).pos i = t n + shift2 (H n) (e i))
    (hh120 : IsTriangularLattice2 h120 (Real.sqrt 2))
    (hb120 : IsTriangularLattice2 b120 (2 / Real.sqrt 3))
    (heB_b120 : ∀ k q : ℤ, shift2 b (eB ![k, -q]) = shift2 b120 ![k, q])
    (hrange_H : ∀ n : Fin 2 → ℤ, Set.range (shift2 (H (eB n))) = Set.range (shift2 h120))
    (ht_mod : ∀ n : Fin 2 → ℤ, ∃ m : Fin 2 → ℤ,
      t (eB n) - t 0 = -(((n 0 - n 1 : ℤ) : ℝ) / 3) • (h120 0 - h120 1) + shift2 h120 m) :
    X_lim.Rigid := by
  have hsh_inj {b₀ : Fin 2 → E2} (hb₀ : LinearIndependent ℝ b₀) : Function.Injective (shift2 b₀) := by
    intro m₁ m₂ h
    have h0 : ((m₁ 0 - m₂ 0 : ℤ) : ℝ) • b₀ 0 + ((m₁ 1 - m₂ 1 : ℤ) : ℝ) • b₀ 1 = 0 := by
      have : shift2 b₀ m₁ - shift2 b₀ m₂ = 0 := sub_eq_zero.mpr h
      unfold shift2 at this; push_cast; rw [← this]; module
    have hd := det2_ne_zero_of_linIndep hb₀
    have c0 : ((m₁ 0 - m₂ 0 : ℤ) : ℝ) * b₀ 0 0 + ((m₁ 1 - m₂ 1 : ℤ) : ℝ) * b₀ 1 0 = 0 := by
      have := congrArg (fun v : E2 => v 0) h0; simpa using this
    have c1 : ((m₁ 0 - m₂ 0 : ℤ) : ℝ) * b₀ 0 1 + ((m₁ 1 - m₂ 1 : ℤ) : ℝ) * b₀ 1 1 = 0 := by
      have := congrArg (fun v : E2 => v 1) h0; simpa using this
    have k0 : ((m₁ 0 - m₂ 0 : ℤ) : ℝ) * det2 b₀ = 0 := by
      unfold det2; linear_combination b₀ 1 1 * c0 - b₀ 1 0 * c1
    have k1 : ((m₁ 1 - m₂ 1 : ℤ) : ℝ) * det2 b₀ = 0 := by
      unfold det2; linear_combination -b₀ 0 1 * c0 + b₀ 0 0 * c1
    have z0 : m₁ 0 = m₂ 0 := by
      have : ((m₁ 0 - m₂ 0 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp k0).resolve_right hd
      exact sub_eq_zero.mp (by exact_mod_cast this)
    have z1 : m₁ 1 = m₂ 1 := by
      have : ((m₁ 1 - m₂ 1 : ℤ) : ℝ) = 0 := (mul_eq_zero.mp k1).resolve_right hd
      exact sub_eq_zero.mp (by exact_mod_cast this)
    funext i; fin_cases i <;> assumption
  have htriH : IsTriangularLattice2 triHorizBasis (Real.sqrt 2) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have hsq : ‖triHorizBasis 0‖ ^ 2 = Real.sqrt 2 ^ 2 := by simp [triHorizBasis, norm_sq_e2, h2]
      nlinarith [norm_nonneg (triHorizBasis 0), show (0 : ℝ) < Real.sqrt 2 by positivity]
    · have hsq : ‖triHorizBasis 1‖ ^ 2 = Real.sqrt 2 ^ 2 := by
        simp [triHorizBasis, norm_sq_e2]; field_simp; rw [h2, h3]; norm_num
      nlinarith [norm_nonneg (triHorizBasis 1), show (0 : ℝ) < Real.sqrt 2 by positivity]
    · simp [triHorizBasis, inner_e2]
  have htriT : IsTriangularLattice2 triTransBasis (2 / Real.sqrt 3) := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · have hsq : ‖triTransBasis 0‖ ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
        simp [triTransBasis, norm_sq_e2]; field_simp; rw [h3]; norm_num
      nlinarith [norm_nonneg (triTransBasis 0), show (0 : ℝ) < 2 / Real.sqrt 3 by positivity]
    · have hsq : ‖triTransBasis 1‖ ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
        simp [triTransBasis, norm_sq_e2]; field_simp; rw [h3]; norm_num
      nlinarith [norm_nonneg (triTransBasis 1), show (0 : ℝ) < 2 / Real.sqrt 3 by positivity]
    · simp [triTransBasis, inner_e2]; field_simp; rw [h3]; norm_num
  obtain ⟨OX, hOX0, hOX1⟩ := triangular_iso hh120 htriH
  obtain ⟨OY, hOY0, hOY1⟩ := triangular_iso hb120 htriT
  let O4 : E4 ≃ₗᵢ[ℝ] E4 := (combine2Iso OX OY).trans d4ProjIso.symm
  let g : E4 ≃ᵢ E4 := O4.symm.toIsometryEquiv.trans (IsometryEquiv.addRight (combine2 (t 0) 0))
  have hfiber_bijection : ∃ eX : X_lim.Site ≃ (ℤ × ℤ) × (Fin 2 → ℤ),
      ∀ i : X_lim.Site,
        let ((k, q), m) := eX i
        X_lim.pos i - combine2 (t 0) 0 =
          combine2 (-(((k + q : ℤ) : ℝ) / 3) • (h120 0 + (2 : ℝ) • h120 1) + shift2 h120 m)
            (shift2 b120 ![k, q]) := by
    have hre_fib (kq : ℤ × ℤ) : ∃ eF : (horizFiber X_lim b (eB ![kq.1, -kq.2])).Site ≃ (Fin 2 → ℤ),
        ∀ s, (horizFiber X_lim b (eB ![kq.1, -kq.2])).pos s - t 0 =
          -(((kq.1 + kq.2 : ℤ) : ℝ) / 3) • (h120 0 + (2 : ℝ) • h120 1) + shift2 h120 (eF s) := by
      let n : Fin 2 → ℤ := ![kq.1, -kq.2]
      obtain ⟨e0, he0⟩ := (hfib_lim (eB n)).2
      obtain ⟨m_off, hm_off⟩ := ht_mod n
      have hex_m (u : Fin 2 → ℤ) : ∃ v : Fin 2 → ℤ, shift2 (H (eB n)) u = shift2 h120 v := by
        have : shift2 (H (eB n)) u ∈ Set.range (shift2 h120) := by rw [← hrange_H n]; exact ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := this; exact ⟨v, hv.symm⟩
      choose toM htoM using hex_m
      have htoM_bij : Function.Bijective toM :=
        ⟨fun u₁ u₂ h => hsh_inj (hfib_lim (eB n)).1 (by rw [htoM u₁, htoM u₂, h]),
         fun v => by
           have : shift2 h120 v ∈ Set.range (shift2 (H (eB n))) := by rw [hrange_H n]; exact ⟨v, rfl⟩
           obtain ⟨u, hu⟩ := this; exact ⟨u, hsh_inj hh120.linIndep (by rw [← htoM u, hu])⟩⟩
      let eM : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.ofBijective toM htoM_bij
      let eShift : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.addRight (m_off + ![0, kq.1 + kq.2])
      refine ⟨e0.trans (eM.trans eShift), fun s => ?_⟩
      have hs := he0 s
      have hn_sub : n 0 - n 1 = kq.1 + kq.2 := by dsimp only [n]; simp
      rw [hs, add_sub_right_comm, hm_off, hn_sub, htoM (e0 s)]
      have hsh_add : shift2 h120 ((e0.trans (eM.trans eShift)) s) =
          shift2 h120 (toM (e0 s)) + shift2 h120 m_off + ((kq.1 + kq.2 : ℤ) : ℝ) • h120 1 := by
        simp only [Equiv.trans_apply, eShift, eM, Equiv.coe_addRight, Equiv.ofBijective_apply,
          shift2, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; module
      rw [hsh_add]; module
    choose eF heF using hre_fib
    let ePair : (ℤ × ℤ) ≃ (Fin 2 → ℤ) :=
      { toFun := fun kq => eB ![kq.1, -kq.2]
        invFun := fun m => ((eB.symm m) 0, -((eB.symm m) 1))
        left_inv := fun ⟨k, q⟩ => by simp [Equiv.symm_apply_apply]
        right_inv := fun m => by
          dsimp only
          have : ![eB.symm m 0, - -eB.symm m 1] = eB.symm m := by
            funext j; fin_cases j <;> simp
          rw [this, Equiv.apply_symm_apply] }
    have hidx (i : X_lim.Site) : ∃ kq : ℤ × ℤ, projY (X_lim.pos i) = shift2 b (ePair kq) := by
      obtain ⟨m, hm⟩ := hproj_lim i
      exact ⟨ePair.symm m, by rw [Equiv.apply_symm_apply]; exact hm⟩
    choose kqOf hkqOf using hidx
    let toSig : X_lim.Site → (kq : ℤ × ℤ) × (horizFiber X_lim b (ePair kq)).Site :=
      fun i => ⟨kqOf i, ⟨i, hkqOf i⟩⟩
    have htoSig_bij : Function.Bijective toSig := by
      constructor
      · intro i₁ i₂ h; exact congrArg (fun p => p.2.val) h
      · rintro ⟨kq, ⟨i, hi⟩⟩
        have hkqe : kqOf i = kq := by
          have := hkqOf i; rw [hi] at this
          exact ePair.injective (hsh_inj hb this.symm)
        refine ⟨i, ?_⟩
        dsimp only [toSig]
        cases hkqe; rfl
    let eSig : X_lim.Site ≃ (kq : ℤ × ℤ) × (horizFiber X_lim b (ePair kq)).Site :=
      Equiv.ofBijective toSig htoSig_bij
    let eTotal : X_lim.Site ≃ (ℤ × ℤ) × (Fin 2 → ℤ) :=
      eSig.trans ((Equiv.sigmaCongrRight fun kq => eF kq).trans (Equiv.sigmaEquivProd _ _))
    refine ⟨eTotal, fun i => ?_⟩
    let kq := kqOf i
    have heTotal_eq : eTotal i = (kq, eF kq ⟨i, hkqOf i⟩) := rfl
    rw [heTotal_eq]
    dsimp only
    have hpx := heF kq ⟨i, hkqOf i⟩
    have hpy : projY (X_lim.pos i) = shift2 b120 ![kq.1, kq.2] := by
      rw [hkqOf i]; dsimp only [ePair]; exact heB_b120 kq.1 kq.2
    ext j
    have hsub_x : projX (X_lim.pos i - combine2 (t 0) 0) =
        (horizFiber X_lim b (eB ![kq.1, -kq.2])).pos ⟨i, hkqOf i⟩ - t 0 := by
      ext l; fin_cases l <;> simp [projX, combine2, horizFiber]
    have hsub_y : projY (X_lim.pos i - combine2 (t 0) 0) = projY (X_lim.pos i) := by
      ext l; fin_cases l <;> simp [projY, combine2]
    fin_cases j
    · have := congrArg (fun v : E2 => v 0) (hsub_x.trans hpx); simpa [projX, combine2] using this
    · have := congrArg (fun v : E2 => v 1) (hsub_x.trans hpx); simpa [projX, combine2] using this
    · have := congrArg (fun v : E2 => v 0) (hsub_y.trans hpy); simpa [projY, combine2] using this
    · have := congrArg (fun v : E2 => v 1) (hsub_y.trans hpy); simpa [projY, combine2] using this
  obtain ⟨eX, heX⟩ := hfiber_bijection
  let toD4 : (ℤ × ℤ) × (Fin 2 → ℤ) → D4 := fun ⟨⟨k, q⟩, m⟩ =>
    ⟨intVec ![m 0, m 1 - m 0, (k + q) - m 1, k - q],
      ⟨![m 0, m 1 - m 0, (k + q) - m 1, k - q], fun _ => rfl,
        ⟨k, by simp [Fin.sum_univ_four]⟩⟩⟩
  let fromD4 : D4 → (ℤ × ℤ) × (Fin 2 → ℤ) := fun v =>
    let z := v.property.choose
    let k := v.property.choose_spec.2.choose
    let s := z 0 + z 1 + z 2
    ((k, s - k), ![z 0, z 0 + z 1])
  have hD4_left : Function.LeftInverse fromD4 toD4 := by
    rintro ⟨⟨k, q⟩, m⟩
    dsimp only [fromD4, toD4]
    have hz := (toD4 ((k, q), m)).property.choose_spec.1
    have hk := (toD4 ((k, q), m)).property.choose_spec.2.choose_spec
    have hz0 : (toD4 ((k, q), m)).property.choose 0 = m 0 := by
      have h := hz 0; simp [toD4, intVec] at h; exact_mod_cast h.symm
    have hz1 : (toD4 ((k, q), m)).property.choose 1 = m 1 - m 0 := by
      have h := hz 1; simp [toD4, intVec] at h; exact_mod_cast h.symm
    have hz2 : (toD4 ((k, q), m)).property.choose 2 = (k + q) - m 1 := by
      have h := hz 2; simp [toD4, intVec] at h; exact_mod_cast h.symm
    have hz3 : (toD4 ((k, q), m)).property.choose 3 = k - q := by
      have h := hz 3; simp [toD4, intVec] at h; exact_mod_cast h.symm
    have hk' : (toD4 ((k, q), m)).property.choose 0 + (toD4 ((k, q), m)).property.choose 1 +
        (toD4 ((k, q), m)).property.choose 2 + (toD4 ((k, q), m)).property.choose 3 =
        (toD4 ((k, q), m)).property.choose_spec.2.choose +
        (toD4 ((k, q), m)).property.choose_spec.2.choose := by simpa [Fin.sum_univ_four] using hk
    rw [hz0, hz1, hz2, hz3] at hk'
    have hkeq : (toD4 ((k, q), m)).property.choose_spec.2.choose = k := by omega
    apply Prod.ext
    · apply Prod.ext <;> [exact hkeq; (dsimp only; rw [hz0, hz1, hz2, hkeq]; omega)]
    · ext j; fin_cases j <;> simp [hz0, hz1]
  have hD4_right : Function.RightInverse fromD4 toD4 := by
    intro v; apply Subtype.ext; ext j; dsimp only [fromD4, toD4]
    have hz := v.property.choose_spec.1
    have hk := v.property.choose_spec.2.choose_spec
    have hk' : v.property.choose 0 + v.property.choose 1 + v.property.choose 2 + v.property.choose 3 =
        v.property.choose_spec.2.choose + v.property.choose_spec.2.choose := by
      simpa [Fin.sum_univ_four] using hk
    fin_cases j
    · simp [intVec, hz 0]
    · simp [intVec, hz 1]
    · simp [intVec, hz 2]
    · simp [intVec]; rw [hz 3]
      have h3eq : v.property.choose_spec.2.choose -
          (v.property.choose 0 + v.property.choose 1 + v.property.choose 2 -
            v.property.choose_spec.2.choose) = v.property.choose 3 := by omega
      have h3r : ((v.property.choose_spec.2.choose -
          (v.property.choose 0 + v.property.choose 1 + v.property.choose 2 -
            v.property.choose_spec.2.choose) : ℤ) : ℝ) = (v.property.choose 3 : ℝ) := by
        exact_mod_cast h3eq
      push_cast at h3r; exact h3r
  let eD4 : (ℤ × ℤ) × (Fin 2 → ℤ) ≃ D4 := ⟨toD4, fromD4, hD4_left, hD4_right⟩
  have hd4_img (k q : ℤ) (m : Fin 2 → ℤ) :
      d4ProjIso (toD4 ((k, q), m) : E4) =
        combine2 (-(((k + q : ℤ) : ℝ) / 3) • (triHorizBasis 0 + (2 : ℝ) • triHorizBasis 1) +
          shift2 triHorizBasis m) (shift2 triTransBasis ![k, q]) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h2ne : Real.sqrt 2 ≠ 0 := by positivity
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have h6ne : Real.sqrt 6 ≠ 0 := by positivity
    ext j; fin_cases j
    · simp [toD4, d4ProjIso_apply_coord, d4ProjMat, intVec, combine2, shift2, triHorizBasis,
        Fin.sum_univ_four]
      field_simp; rw [h2]; ring
    · simp [toD4, d4ProjIso_apply_coord, d4ProjMat, intVec, combine2, shift2, triHorizBasis,
        Fin.sum_univ_four]
      rw [h6]; field_simp; rw [h3]; ring
    · simp [toD4, d4ProjIso_apply_coord, d4ProjMat, intVec, combine2, shift2, triTransBasis,
        Fin.sum_univ_four]; ring
    · simp [toD4, d4ProjIso_apply_coord, d4ProjMat, intVec, combine2, shift2, triTransBasis,
        Fin.sum_univ_four]; ring
  refine ⟨g, eX.trans eD4, fun i => ?_⟩
  dsimp only [g, IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply,
    LinearIsometryEquiv.coe_toIsometryEquiv]
  apply eq_add_of_sub_eq
  apply O4.injective
  rw [O4.apply_symm_apply]
  have hmatch := heX i
  rcases hpair : eX i with ⟨⟨k, q⟩, m⟩
  rw [hpair] at hmatch
  dsimp only [Equiv.trans_apply]
  rw [hpair]
  change O4 (X_lim.pos i - combine2 (t 0) 0) = (toD4 ((k, q), m) : E4)
  rw [hmatch]
  change d4ProjIso.symm (combine2
    (OX (projX (combine2 (-(((k + q : ℤ) : ℝ) / 3) • (h120 0 + (2 : ℝ) • h120 1) + shift2 h120 m)
      (shift2 b120 ![k, q]))))
    (OY (projY (combine2 (-(((k + q : ℤ) : ℝ) / 3) • (h120 0 + (2 : ℝ) • h120 1) + shift2 h120 m)
      (shift2 b120 ![k, q]))))) = (toD4 ((k, q), m) : E4)
  apply d4ProjIso.injective
  rw [d4ProjIso.apply_symm_apply, hd4_img k q m]
  have hpx : projX (combine2 (-(((k + q : ℤ) : ℝ) / 3) • (h120 0 + (2 : ℝ) • h120 1) + shift2 h120 m)
      (shift2 b120 ![k, q])) = -(((k + q : ℤ) : ℝ) / 3) • (h120 0 + (2 : ℝ) • h120 1) + shift2 h120 m := by
    ext l; fin_cases l <;> simp [projX, combine2]
  have hpy : projY (combine2 (-(((k + q : ℤ) : ℝ) / 3) • (h120 0 + (2 : ℝ) • h120 1) + shift2 h120 m)
      (shift2 b120 ![k, q])) = shift2 b120 ![k, q] := by
    ext l; fin_cases l <;> simp [projY, combine2]
  rw [hpx, hpy]
  congr 1
  · simp only [map_add, map_smul, shift2, hOX0, hOX1]
  · simp only [map_add, map_smul, shift2, hOY0, hOY1]

/-- **Section 5 core theorem:**
a translation-bounded `UnitGap` configuration whose transverse projection lies in a triangular
lattice `P` of minimum `2 / √3` is congruent to `D₄`. -/
theorem rigid_of_triangular_transverse
    (hPack : PlanarPackingCert) (hBall : OneBallRigidity)
    {X : Config} {b : Fin 2 → E2}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (htri : IsTriangularLattice2 b (2 / Real.sqrt 3))
    (hproj : ∀ i : X.Site, ∃ n : Fin 2 → ℤ, projY (X.pos i) = shift2 b n) :
    X.Rigid := by
  have hb : LinearIndependent ℝ b := htri.linIndep
  -- Step 1: Dual lattice `Λ = dualBasis2 b` is triangular of minimum `1` with covering radius `d = 1 / √3`.
  obtain ⟨Λ', hΛ'_tri0, hΛ'_range⟩ := htri.dual
  have h1_eq : 2 / (Real.sqrt 3 * (2 / Real.sqrt 3)) = 1 := by
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  rw [h1_eq] at hΛ'_tri0
  have hΛ'_lin : LinearIndependent ℝ Λ' := hΛ'_tri0.linIndep
  let d : ℝ := 1 / Real.sqrt 3
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_lt1 : d < 1 := by
    dsimp only [d]; rw [div_lt_one (by positivity)]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hd_sq : d ^ 2 = 1 / 3 := by dsimp only [d]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨hcov_Λ', hfar_Λ'⟩ := triangular_covering_1 hΛ'_tri0
  have hcov_Λ : ∀ η : E2, ∃ m : Fin 2 → ℤ, ‖η - shift2 (dualBasis2 b) m‖ ≤ d := by
    intro η
    obtain ⟨m, hm⟩ := hcov_Λ' η
    have hmem : shift2 Λ' m ∈ Set.range (shift2 (dualBasis2 b)) := by rw [← hΛ'_range]; exact ⟨m, rfl⟩
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, by rw [hk]; exact hm⟩
  have hsat : (covol2 b)⁻¹ * (1 - d ^ 2) = 1 / Real.sqrt 3 := by
    rw [htri.covol, hd_sq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp; rw [h3]; ring
  -- Step 2: Simultaneous horizontal averaging yields `X_lim` whose every fiber is a translated `A₂`
  -- lattice of minimum `√2`!
  obtain ⟨xseq, X_lim, H, t, hv_lim, hb_lim, hg_lim, hproj_lim, hfib_lim⟩ :=
    simultaneous_layers_triangular hPack hbX hgX hb hproj hd_pos.le hd_lt1 hcov_Λ hsat
  -- By `OneBallRigidity`, it suffices to prove `X_lim.Rigid`!
  suffices hrig_lim : X_lim.Rigid from
    rigid_of_vague_translate_rigid hBall hbX hgX hv_lim hrig_lim
  let r : ℝ := Real.sqrt (1 - d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by rw [hd_sq]; norm_num)
  have hr_sq : r ^ 2 = 2 / 3 := by dsimp only [r]; rw [Real.sq_sqrt (by rw [hd_sq]; norm_num), hd_sq]; norm_num
  have hmin_sqrt2 : (2 / Real.sqrt 3) / r = Real.sqrt 2 := by
    have hsq : ((2 / Real.sqrt 3) / r) ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [div_pow, div_pow, hr_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [show (0 : ℝ) < (2 / Real.sqrt 3) / r by positivity, show (0 : ℝ) < Real.sqrt 2 by positivity]
  -- Reindex `b` to `b' = dualBasis2 Λ'` (so `dualBasis2 b' = Λ'`).
  let b' : Fin 2 → E2 := dualBasis2 Λ'
  have hb'_lin : LinearIndependent ℝ b' := dualBasis2_linIndep hΛ'_lin
  have hdual_b' : dualBasis2 b' = Λ' := dualBasis2_dualBasis2 hΛ'_lin
  have hrange_b : Set.range (shift2 b') = Set.range (shift2 b) :=
    shift2_range_eq_of_dual_range_eq hb'_lin hb (by rw [hdual_b']; exact hΛ'_range)
  have hsh_inj {b₀ : Fin 2 → E2} (hb₀ : LinearIndependent ℝ b₀) : Function.Injective (shift2 b₀) := by
    intro n m hnm
    have h0 : ∑ i : Fin 2, ((n - m) i : ℝ) • b₀ i = 0 := by
      rw [Fin.sum_univ_two]; change shift2 b₀ (n - m) = 0
      have : shift2 b₀ (n - m) = shift2 b₀ n - shift2 b₀ m := by simp [shift2]; module
      rw [this, hnm, sub_self]
    have hlin := Fintype.linearIndependent_iff.mp hb₀ _ h0
    funext i; have : ((n i - m i : ℤ) : ℝ) = 0 := by simpa using hlin i
    have : n i - m i = 0 := Int.cast_eq_zero.mp this; omega
  have hex_eB (n : Fin 2 → ℤ) : ∃ m : Fin 2 → ℤ, shift2 b' n = shift2 b m := by
    have : shift2 b' n ∈ Set.range (shift2 b) := by rw [← hrange_b]; exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := this; exact ⟨m, hm.symm⟩
  choose toB htoB using hex_eB
  have htoB_bij : Function.Bijective toB :=
    ⟨fun n₁ n₂ h => hsh_inj hb'_lin (by rw [htoB n₁, htoB n₂, h]),
     fun m => by
       have : shift2 b m ∈ Set.range (shift2 b') := by rw [hrange_b]; exact ⟨m, rfl⟩
       obtain ⟨n, hn⟩ := this; exact ⟨n, hsh_inj hb (by rw [← htoB n, hn])⟩⟩
  let eB : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) := Equiv.ofBijective toB htoB_bij
  have heB_eq (n : Fin 2 → ℤ) : shift2 b' n = shift2 b (eB n) := htoB n
  have heB0 : eB 0 = 0 := hsh_inj hb (by rw [← heB_eq 0]; simp [shift2])
  -- Step 3: Deep-hole vector `ζ = (1/3) • (Λ' 0 - Λ' 1)` has `2 • ζ ∉ Λ'` and character `ω^{n 0 - n 1}`!
  let ζ : E2 := (1 / 3 : ℝ) • (Λ' 0 - Λ' 1)
  have h2ζ : (2 : ℝ) • ζ ∉ Set.range (shift2 (dualBasis2 b')) := by
    rw [hdual_b']; rintro ⟨m, hm⟩
    have h0 := congrArg (fun v : E2 => ⟪v, b' 0⟫_ℝ) hm
    have hleft : ⟪shift2 Λ' m, b' 0⟫_ℝ = (m 0 : ℝ) := by
      unfold shift2; rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real, b', dualBasis2_inner hΛ'_lin]; norm_num
    have hright : ⟪(2 : ℝ) • ζ, b' 0⟫_ℝ = 2 / 3 := by
      dsimp only [ζ]; rw [inner_smul_left, inner_smul_left, inner_sub_left]
      simp only [RCLike.conj_to_real, b', dualBasis2_inner hΛ'_lin]; norm_num
    rw [hleft, hright] at h0
    have h3m : (3 * m 0 : ℤ) = 2 := by
      have : ((3 * m 0 : ℤ) : ℝ) = 2 := by push_cast; linarith
      exact_mod_cast this
    omega
  -- Pick a 120° basis `ξ₁, ξ₂` of `(H 0)^*` of norm `r` and `ξ₃ = -(ξ₁ + ξ₂)`.
  obtain ⟨H0d, hH0d_tri, hH0d_range⟩ := (hfib_lim 0).1.dual
  have hr_eq' : 2 / (Real.sqrt 3 * (2 / Real.sqrt 3 / r)) = r := by
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [h3ne, hr_pos.ne']
  rw [hr_eq'] at hH0d_tri
  let ξ₁ : E2 := H0d 0
  let ξ₂ : E2 := H0d 1
  let ξ₃ : E2 := -(ξ₁ + ξ₂)
  have hξ₁_norm : ‖ξ₁‖ = r := hH0d_tri.2.1
  have hξ₂_norm : ‖ξ₂‖ = r := hH0d_tri.2.2.1
  have hξ₃_norm : ‖ξ₃‖ = r := by
    have hsq : ‖ξ₃‖ ^ 2 = r ^ 2 := by
      dsimp only [ξ₃]; rw [norm_neg, norm_add_sq_real, hH0d_tri.2.1, hH0d_tri.2.2.1, hH0d_tri.2.2.2]; ring
    nlinarith [norm_nonneg ξ₃, hr_pos]
  have hξ_mem0 : ξ₁ ∈ Set.range (shift2 (dualBasis2 (H 0))) ∧
      ξ₂ ∈ Set.range (shift2 (dualBasis2 (H 0))) ∧
      ξ₃ ∈ Set.range (shift2 (dualBasis2 (H 0))) :=
    ⟨by rw [← hH0d_range]; exact ⟨![1, 0], by simp [shift2, ξ₁]⟩,
     by rw [← hH0d_range]; exact ⟨![0, 1], by simp [shift2, ξ₂]⟩,
     by rw [← hH0d_range]; exact ⟨![-1, -1], by simp [shift2, ξ₃, ξ₁, ξ₂]; abel⟩⟩
  -- For any `ξ` of norm `r`, `modulated_spectrum_exclusion` + `modulated_spectrum_two_points` yields
  -- `a' n = A * ω^{n 0 - n 1} + B * ω^{-(n 0 - n 1)}`.
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω_pow3 : ω ^ 3 = 1 := by
    dsimp only [ω]; rw [← Complex.exp_natCast_mul]
    have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hω_ne1 : ω ≠ 1 := by
    intro h1; dsimp only [ω] at h1
    have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, mul_one,
      add_zero, Complex.one_re] at hre
    have : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three] at hre; norm_num at hre
  have hω_sum0 : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω_pow3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hχ_eq (n : Fin 2 → ℤ) :
      Complex.exp (2 * Real.pi * Complex.I * (⟪ζ, shift2 b' n⟫_ℝ : ℂ)) = ω ^ (n 0 - n 1) := by
    have hin : ⟪ζ, shift2 b' n⟫_ℝ = ((n 0 - n 1 : ℤ) : ℝ) / 3 := by
      dsimp only [ζ]; unfold shift2
      rw [inner_smul_left, inner_sub_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [RCLike.conj_to_real, b', dualBasis2_inner hΛ'_lin]
      push_cast; ring
    rw [hin]; dsimp only [ω]; rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
  have hχ_neg_eq (n : Fin 2 → ℤ) :
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ζ, shift2 b' n⟫_ℝ : ℂ)) = ω ^ (-(n 0 - n 1)) := by
    have hin : ⟪ζ, shift2 b' n⟫_ℝ = ((n 0 - n 1 : ℤ) : ℝ) / 3 := by
      dsimp only [ζ]; unfold shift2
      rw [inner_smul_left, inner_sub_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      simp only [RCLike.conj_to_real, b', dualBasis2_inner hΛ'_lin]
      push_cast; ring
    rw [hin]; dsimp only [ω]; rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
  have htwo_pt (ξ : E2) (hξ_norm : ‖ξ‖ = r) :
      ∃ A B : ℂ, ∀ n : Fin 2 → ℤ,
        (if ξ ∈ Set.range (shift2 (dualBasis2 (H (eB n)))) then
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ))
        else 0) = A * ω ^ (n 0 - n 1) + B * ω ^ (-(n 0 - n 1)) := by
    let a' : (Fin 2 → ℤ) → ℂ := fun n =>
      if ξ ∈ Set.range (shift2 (dualBasis2 (H (eB n)))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ))
      else 0
    have ha'_bd : ∃ M : ℝ, ∀ n, ‖a' n‖ ≤ M := ⟨1, fun n => by
      dsimp only [a']; split
      · have : (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ)) =
            ((-2 * Real.pi * ⟪ξ, t (eB n)⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      · simp⟩
    have ha'_spec : ∀ φ : 𝓢(E2, ℂ), HasCompactSupport φ →
        (∀ η ∈ tsupport φ, ∀ m : Fin 2 → ℤ,
          η ≠ ζ + shift2 (dualBasis2 b') m ∧ η ≠ -ζ + shift2 (dualBasis2 b') m) →
        HasSum (fun n : Fin 2 → ℤ => a' n * (𝓕 φ) (shift2 b' n)) 0 := by
      intro φ hφc hφs
      have hcov_strict : ∀ η ∈ tsupport φ, ∃ m : Fin 2 → ℤ, ‖η - shift2 (dualBasis2 b) m‖ < d := by
        intro η hη; by_contra hall; push Not at hall
        have hfar_η : ∀ m : Fin 2 → ℤ, 1 / 3 ≤ ‖η - shift2 Λ' m‖ ^ 2 := by
          intro m
          have hmem : shift2 Λ' m ∈ Set.range (shift2 (dualBasis2 b)) := by rw [← hΛ'_range]; exact ⟨m, rfl⟩
          obtain ⟨k, hk⟩ := hmem
          rw [← hk, ← hd_sq]; have := hall k; nlinarith [norm_nonneg (η - shift2 (dualBasis2 b) k), hd_pos]
        obtain ⟨m, hm⟩ := hfar_Λ' η hfar_η
        have hne := hφs η hη m; rw [hdual_b'] at hne
        rcases hm with h1 | h2
        · exact hne.1 h1
        · exact hne.2 h2
      have hsum_orig := modulated_spectrum_exclusion hb_lim hg_lim hb hd_pos hd_lt1 H t
        hproj_lim hfib_lim ξ hξ_norm φ hφc hcov_strict
      have hcomp := (Equiv.hasSum_iff eB).mpr hsum_orig
      convert hcomp using 1; funext n; simp [a', heB_eq n]
    obtain ⟨A, B, hAB⟩ := modulated_spectrum_two_points hb'_lin h2ζ ha'_bd ha'_spec
    exact ⟨A, B, fun n => by rw [← hχ_eq n, ← hχ_neg_eq n]; exact hAB n⟩
  obtain ⟨A₁, B₁, hAB₁⟩ := htwo_pt ξ₁ hξ₁_norm
  obtain ⟨A₂, B₂, hAB₂⟩ := htwo_pt ξ₂ hξ₂_norm
  obtain ⟨A₃, B₃, hAB₃⟩ := htwo_pt ξ₃ hξ₃_norm
  -- Step 4: Every fiber has the SAME dual lattice `(H (eB n))^* = (H 0)^*` (checked via `u₀ + u₁ + u₂ = 0` and product `= 1`)!
  have hsame_dual (n : Fin 2 → ℤ) (hmem : ξ₁ ∈ Set.range (shift2 (dualBasis2 (H (eB n))))) :
      Set.range (shift2 (dualBasis2 (H (eB n)))) = Set.range (shift2 (dualBasis2 (H 0))) := by
    obtain ⟨Hnd, hHnd_tri, hHnd_range⟩ := (hfib_lim (eB n)).1.dual
    rw [hr_eq'] at hHnd_tri
    rw [← hHnd_range, ← hH0d_range]
    have hmem' : H0d 0 ∈ Set.range (shift2 Hnd) := by rw [hHnd_range]; exact hmem
    exact (triangular_same_of_shared_min hH0d_tri hHnd_tri hmem').symm
  -- Helper: for any `A, B`, evaluating `A ω^k + B ω^{-k}` at `k = 0, 1, 2` sums to `0`!
  have hsum3 (A B : ℂ) :
      (A * ω ^ (0 : ℤ) + B * ω ^ (-(0 : ℤ))) +
      (A * ω ^ (1 : ℤ) + B * ω ^ (-(1 : ℤ))) +
      (A * ω ^ (2 : ℤ) + B * ω ^ (-(2 : ℤ))) = 0 := by
    have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hneg1 : ω ^ (-(1 : ℤ)) = ω ^ 2 := by
      have : ω * ω ^ 2 = 1 := by linear_combination hω_pow3
      rw [zpow_neg, zpow_one]; exact (eq_inv_of_mul_eq_one_right this).symm
    have hneg2 : ω ^ (-(2 : ℤ)) = ω := by
      have : ω ^ 2 * ω = 1 := by linear_combination hω_pow3
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact (eq_inv_of_mul_eq_one_right this).symm
    rw [hneg1, hneg2, zpow_zero, neg_zero, zpow_zero, zpow_one,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    linear_combination (A + B) * hω_sum0
  -- Check `k = 1` (`![1, 0]`) and `k = 2` (`![2, 0]`): BOTH must contain `ξ₁`!
  have hexp_norm (x : ℝ) : ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
    have : (-2 * Real.pi * Complex.I * (x : ℂ)) = ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hprod_ξ (m : Fin 2 → ℤ) :
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t m⟫_ℝ : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₂, t m⟫_ℝ : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₃, t m⟫_ℝ : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : ⟪ξ₁, t m⟫_ℝ + ⟪ξ₂, t m⟫_ℝ + ⟪ξ₃, t m⟫_ℝ = 0 := by
      dsimp only [ξ₃]; rw [inner_neg_left, inner_add_left]; ring
    have harg : -2 * Real.pi * Complex.I * (⟪ξ₁, t m⟫_ℝ : ℂ) +
        -2 * Real.pi * Complex.I * (⟪ξ₂, t m⟫_ℝ : ℂ) +
        -2 * Real.pi * Complex.I * (⟪ξ₃, t m⟫_ℝ : ℂ) = 0 := by
      have : ((⟪ξ₁, t m⟫_ℝ + ⟪ξ₂, t m⟫_ℝ + ⟪ξ₃, t m⟫_ℝ : ℝ) : ℂ) = 0 := by rw [h0, Complex.ofReal_zero]
      push_cast at this; linear_combination -2 * Real.pi * Complex.I * this
    rw [harg, Complex.exp_zero]
  have hmem_1 : ξ₁ ∈ Set.range (shift2 (dualBasis2 (H (eB ![1, 0])))) := by
    by_contra hnot1
    -- Then `ξ₁, ξ₂, ξ₃` are ALL absent from `(H (eB ![1, 0]))^*`!
    have hnot_all (ξ : E2) (hξ_in : ξ = ξ₁ ∨ ξ = ξ₂ ∨ ξ = ξ₃) :
        ξ ∉ Set.range (shift2 (dualBasis2 (H (eB ![1, 0])))) := by
      intro hmem
      obtain ⟨H1d, hH1d_tri, hH1d_range⟩ := (hfib_lim (eB ![1, 0])).1.dual
      rw [hr_eq'] at hH1d_tri
      -- Any of `ξ₁, ξ₂, ξ₃` in `shift2 H1d` forces `range (shift2 H1d) = range (shift2 H0d)`!
      have hsame_r : Set.range (shift2 H0d) = Set.range (shift2 H1d) := by
        rcases hξ_in with rfl | rfl | rfl
        · exact triangular_same_of_shared_min hH0d_tri hH1d_tri (by rw [hH1d_range]; exact hmem)
        · let H0d' : Fin 2 → E2 := ![H0d 1, H0d 0]
          have htri' : IsTriangularLattice2 H0d' r :=
            ⟨hH0d_tri.1, hH0d_tri.2.2.1, hH0d_tri.2.1, by change ⟪H0d 1, H0d 0⟫_ℝ = _; rw [real_inner_comm]; exact hH0d_tri.2.2.2⟩
          have hr' : Set.range (shift2 H0d') = Set.range (shift2 H0d) := by
            ext x; constructor <;> rintro ⟨k, rfl⟩ <;> exact ⟨![k 1, k 0], by simp [shift2, H0d']; abel⟩
          rw [← hr']; exact triangular_same_of_shared_min htri' hH1d_tri (by rw [hH1d_range]; exact hmem)
        · let H0d' : Fin 2 → E2 := ![ξ₃, H0d 0]
          have htri' : IsTriangularLattice2 H0d' r :=
            ⟨hH0d_tri.1, hξ₃_norm, hH0d_tri.2.1, by
              change ⟪-(H0d 0 + H0d 1), H0d 0⟫_ℝ = _
              rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm (H0d 0) (H0d 1),
                hH0d_tri.2.1, hH0d_tri.2.2.2]; ring⟩
          have hr' : Set.range (shift2 H0d') = Set.range (shift2 H0d) := by
            ext x; constructor
            · rintro ⟨k, rfl⟩; refine ⟨![k 1 - k 0, -k 0], ?_⟩
              simp [shift2, H0d', ξ₃, ξ₁, ξ₂]; module
            · rintro ⟨k, rfl⟩; refine ⟨![-k 1, k 0 - k 1], ?_⟩
              simp [shift2, H0d', ξ₃, ξ₁, ξ₂]; module
          rw [← hr']; exact triangular_same_of_shared_min htri' hH1d_tri (by rw [hH1d_range]; exact hmem)
      exact hnot1 (by rw [← hH1d_range, ← hsame_r, hH0d_range]; exact hξ_mem0.1)
    -- Therefore `a_j ![2, 0] = -a_j ![0, 0]` for all `j = 1, 2, 3`!
    have h2_0 : (if ξ₁ ∈ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t (eB ![2, 0])⟫_ℝ : ℂ)) else 0) =
        -Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t 0⟫_ℝ : ℂ)) := by
      have s0 := hAB₁ ![0, 0]; have s1 := hAB₁ ![1, 0]; have s2 := hAB₁ ![2, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at s0 s1 s2
      have h0_eq : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
      rw [h0_eq, heB0, ite_eq_left hξ_mem0.1] at s0
      rw [ite_eq_right (hnot_all ξ₁ (Or.inl rfl))] at s1
      have hs := hsum3 A₁ B₁
      linear_combination s2 + s1 + s0 + hs
    have h2_1 : (if ξ₂ ∈ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₂, t (eB ![2, 0])⟫_ℝ : ℂ)) else 0) =
        -Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₂, t 0⟫_ℝ : ℂ)) := by
      have s0 := hAB₂ ![0, 0]; have s1 := hAB₂ ![1, 0]; have s2 := hAB₂ ![2, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at s0 s1 s2
      have h0_eq : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
      rw [h0_eq, heB0, ite_eq_left hξ_mem0.2.1] at s0
      rw [ite_eq_right (hnot_all ξ₂ (Or.inr (Or.inl rfl)))] at s1
      have hs := hsum3 A₂ B₂
      linear_combination s2 + s1 + s0 + hs
    have h2_2 : (if ξ₃ ∈ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₃, t (eB ![2, 0])⟫_ℝ : ℂ)) else 0) =
        -Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₃, t 0⟫_ℝ : ℂ)) := by
      have s0 := hAB₃ ![0, 0]; have s1 := hAB₃ ![1, 0]; have s2 := hAB₃ ![2, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at s0 s1 s2
      have h0_eq : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
      rw [h0_eq, heB0, ite_eq_left hξ_mem0.2.2] at s0
      rw [ite_eq_right (hnot_all ξ₃ (Or.inr (Or.inr rfl)))] at s1
      have hs := hsum3 A₃ B₃
      linear_combination s2 + s1 + s0 + hs
    have hmem2_1 : ξ₁ ∈ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) := by
      by_contra h; rw [ite_eq_right h] at h2_0; exact Complex.exp_ne_zero _ (neg_eq_zero.mp h2_0.symm)
    have hmem2_2 : ξ₂ ∈ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) := by
      rw [hsame_dual ![2, 0] hmem2_1]; exact hξ_mem0.2.1
    have hmem2_3 : ξ₃ ∈ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) := by
      rw [hsame_dual ![2, 0] hmem2_1]; exact hξ_mem0.2.2
    rw [ite_eq_left hmem2_1] at h2_0; rw [ite_eq_left hmem2_2] at h2_1; rw [ite_eq_left hmem2_3] at h2_2
    have hp2 := hprod_ξ (eB ![2, 0])
    rw [h2_0, h2_1, h2_2] at hp2
    have hp0 := hprod_ξ 0
    have : (-1 : ℂ) = 1 := by linear_combination hp2 + hp0
    norm_num at this
  have hmem_2 : ξ₁ ∈ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) := by
    by_contra hnot2
    have hnot_all (ξ : E2) (hξ_in : ξ = ξ₁ ∨ ξ = ξ₂ ∨ ξ = ξ₃) :
        ξ ∉ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) := by
      intro hmem
      obtain ⟨H2d, hH2d_tri, hH2d_range⟩ := (hfib_lim (eB ![2, 0])).1.dual
      rw [hr_eq'] at hH2d_tri
      have hsame_r : Set.range (shift2 H0d) = Set.range (shift2 H2d) := by
        rcases hξ_in with rfl | rfl | rfl
        · exact triangular_same_of_shared_min hH0d_tri hH2d_tri (by rw [hH2d_range]; exact hmem)
        · let H0d' : Fin 2 → E2 := ![H0d 1, H0d 0]
          have htri' : IsTriangularLattice2 H0d' r :=
            ⟨hH0d_tri.1, hH0d_tri.2.2.1, hH0d_tri.2.1, by change ⟪H0d 1, H0d 0⟫_ℝ = _; rw [real_inner_comm]; exact hH0d_tri.2.2.2⟩
          have hr' : Set.range (shift2 H0d') = Set.range (shift2 H0d) := by
            ext x; constructor <;> rintro ⟨k, rfl⟩ <;> exact ⟨![k 1, k 0], by simp [shift2, H0d']; abel⟩
          rw [← hr']; exact triangular_same_of_shared_min htri' hH2d_tri (by rw [hH2d_range]; exact hmem)
        · let H0d' : Fin 2 → E2 := ![ξ₃, H0d 0]
          have htri' : IsTriangularLattice2 H0d' r :=
            ⟨hH0d_tri.1, hξ₃_norm, hH0d_tri.2.1, by
              change ⟪-(H0d 0 + H0d 1), H0d 0⟫_ℝ = _
              rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm (H0d 0) (H0d 1),
                hH0d_tri.2.1, hH0d_tri.2.2.2]; ring⟩
          have hr' : Set.range (shift2 H0d') = Set.range (shift2 H0d) := by
            ext x; constructor
            · rintro ⟨k, rfl⟩; refine ⟨![k 1 - k 0, -k 0], ?_⟩
              simp [shift2, H0d', ξ₃, ξ₁, ξ₂]; module
            · rintro ⟨k, rfl⟩; refine ⟨![-k 1, k 0 - k 1], ?_⟩
              simp [shift2, H0d', ξ₃, ξ₁, ξ₂]; module
          rw [← hr']; exact triangular_same_of_shared_min htri' hH2d_tri (by rw [hH2d_range]; exact hmem)
      exact hnot2 (by rw [← hH2d_range, ← hsame_r, hH0d_range]; exact hξ_mem0.1)
    have h1_0 : (if ξ₁ ∈ Set.range (shift2 (dualBasis2 (H (eB ![1, 0])))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t (eB ![1, 0])⟫_ℝ : ℂ)) else 0) =
        -Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t 0⟫_ℝ : ℂ)) := by
      have s0 := hAB₁ ![0, 0]; have s1 := hAB₁ ![1, 0]; have s2 := hAB₁ ![2, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at s0 s1 s2
      have h0_eq : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
      rw [h0_eq, heB0, ite_eq_left hξ_mem0.1] at s0
      rw [ite_eq_right (hnot_all ξ₁ (Or.inl rfl))] at s2
      have hs := hsum3 A₁ B₁; linear_combination s1 + s2 + s0 + hs
    have h1_1 : (if ξ₂ ∈ Set.range (shift2 (dualBasis2 (H (eB ![1, 0])))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₂, t (eB ![1, 0])⟫_ℝ : ℂ)) else 0) =
        -Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₂, t 0⟫_ℝ : ℂ)) := by
      have s0 := hAB₂ ![0, 0]; have s1 := hAB₂ ![1, 0]; have s2 := hAB₂ ![2, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at s0 s1 s2
      have h0_eq : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
      rw [h0_eq, heB0, ite_eq_left hξ_mem0.2.1] at s0
      rw [ite_eq_right (hnot_all ξ₂ (Or.inr (Or.inl rfl)))] at s2
      have hs := hsum3 A₂ B₂; linear_combination s1 + s2 + s0 + hs
    have h1_2 : (if ξ₃ ∈ Set.range (shift2 (dualBasis2 (H (eB ![1, 0])))) then
        Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₃, t (eB ![1, 0])⟫_ℝ : ℂ)) else 0) =
        -Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₃, t 0⟫_ℝ : ℂ)) := by
      have s0 := hAB₃ ![0, 0]; have s1 := hAB₃ ![1, 0]; have s2 := hAB₃ ![2, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at s0 s1 s2
      have h0_eq : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
      rw [h0_eq, heB0, ite_eq_left hξ_mem0.2.2] at s0
      rw [ite_eq_right (hnot_all ξ₃ (Or.inr (Or.inr rfl)))] at s2
      have hs := hsum3 A₃ B₃; linear_combination s1 + s2 + s0 + hs
    have hmem1_2 : ξ₂ ∈ Set.range (shift2 (dualBasis2 (H (eB ![1, 0])))) := by
      rw [hsame_dual ![1, 0] hmem_1]; exact hξ_mem0.2.1
    have hmem1_3 : ξ₃ ∈ Set.range (shift2 (dualBasis2 (H (eB ![1, 0])))) := by
      rw [hsame_dual ![1, 0] hmem_1]; exact hξ_mem0.2.2
    rw [ite_eq_left hmem_1] at h1_0; rw [ite_eq_left hmem1_2] at h1_1; rw [ite_eq_left hmem1_3] at h1_2
    have hp1 := hprod_ξ (eB ![1, 0]); rw [h1_0, h1_1, h1_2] at hp1
    have hp0 := hprod_ξ 0
    have : (-1 : ℂ) = 1 := by linear_combination hp1 + hp0
    norm_num at this
  -- Step 5: Apply `cube_root_sum_zero` to each `ξ₁, ξ₂, ξ₃` and deduce a COMMON sign `ε ∈ {1, -1}`!
  have hpure_3 (ξ : E2) (hξ_in : ξ ∈ Set.range (shift2 (dualBasis2 (H 0)))) (A B : ℂ)
      (hAB : ∀ n : Fin 2 → ℤ,
        (if ξ ∈ Set.range (shift2 (dualBasis2 (H (eB n)))) then
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ))
        else 0) = A * ω ^ (n 0 - n 1) + B * ω ^ (-(n 0 - n 1))) :
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ n : Fin 2 → ℤ,
          (if ξ ∈ Set.range (shift2 (dualBasis2 (H (eB n)))) then
            Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB n)⟫_ℝ : ℂ))
          else 0) = Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t 0⟫_ℝ : ℂ)) * ω ^ (ε * (n 0 - n 1)) := by
    have hξ_1 : ξ ∈ Set.range (shift2 (dualBasis2 (H (eB ![1, 0])))) := by
      rw [hsame_dual ![1, 0] hmem_1]; exact hξ_in
    have hξ_2 : ξ ∈ Set.range (shift2 (dualBasis2 (H (eB ![2, 0])))) := by
      rw [hsame_dual ![2, 0] hmem_2]; exact hξ_in
    have s0 := hAB ![0, 0]; have s1 := hAB ![1, 0]; have s2 := hAB ![2, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at s0 s1 s2
    have h0_eq : (![(0 : ℤ), 0] : Fin 2 → ℤ) = 0 := by funext i; fin_cases i <;> rfl
    rw [h0_eq, heB0, ite_eq_left hξ_in] at s0
    rw [ite_eq_left hξ_1] at s1
    rw [ite_eq_left hξ_2] at s2
    let u₀ := Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t 0⟫_ℝ : ℂ))
    let u₁ := Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB ![1, 0])⟫_ℝ : ℂ))
    let u₂ := Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, t (eB ![2, 0])⟫_ℝ : ℂ))
    have hsum_u : u₀ + u₁ + u₂ = 0 := by
      have hs := hsum3 A B; dsimp only [u₀, u₁, u₂]; linear_combination s0 + s1 + s2 + hs
    have hcr := cube_root_sum_zero (hexp_norm _) (hexp_norm _) (hexp_norm _) hsum_u
    have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hneg1 : ω ^ (-(1 : ℤ)) = ω ^ 2 := by
      have : ω * ω ^ 2 = 1 := by linear_combination hω_pow3
      rw [zpow_neg, zpow_one]; exact (eq_inv_of_mul_eq_one_right this).symm
    have hω_sub : ω - ω ^ 2 ≠ 0 := by
      intro h0
      have hω1 : ω = 1 := mul_left_cancel₀ hω_ne0 (by linear_combination -h0 : ω * ω = ω * 1)
      exact hω_ne1 hω1
    rcases hcr with ⟨h1, _⟩ | ⟨h1, _⟩
    · -- `u₁ = u₀ * ω` ⇒ `B = 0`, `A = u₀`!
      have hB0 : B = 0 := by
        have h0' : u₀ = A + B := by simpa [u₀] using s0
        have h1' : u₀ * ω = A * ω + B * ω ^ 2 := by
          rw [← h1]; simpa [u₁, hneg1] using s1
        have hmul : B * (ω - ω ^ 2) = 0 := by linear_combination h1' - ω * h0'
        exact (mul_eq_zero.mp hmul).resolve_right hω_sub
      have hA_eq : A = u₀ := by
        have h0' : u₀ = A + B := by simpa [u₀] using s0
        rw [hB0, add_zero] at h0'
        exact h0'.symm
      refine ⟨1, Or.inl rfl, fun n => ?_⟩
      rw [hAB n, hA_eq, hB0, zero_mul, add_zero, one_mul]
    · -- `u₁ = u₀ * ω²` ⇒ `A = 0`, `B = u₀`!
      have hA0 : A = 0 := by
        have h0' : u₀ = A + B := by simpa [u₀] using s0
        have h1' : u₀ * ω ^ 2 = A * ω + B * ω ^ 2 := by
          rw [← h1]; simpa [u₁, hneg1] using s1
        have hmul : A * (ω - ω ^ 2) = 0 := by linear_combination ω ^ 2 * h0' - h1'
        exact (mul_eq_zero.mp hmul).resolve_right hω_sub
      have hB_eq : B = u₀ := by
        have h0' : u₀ = A + B := by simpa [u₀] using s0
        rw [hA0, zero_add] at h0'
        exact h0'.symm
      refine ⟨-1, Or.inr rfl, fun n => ?_⟩
      rw [hAB n, hA0, hB_eq, zero_mul, zero_add]; congr 2; ring
  obtain ⟨ε₁, hε₁, hf₁⟩ := hpure_3 ξ₁ hξ_mem0.1 A₁ B₁ hAB₁
  obtain ⟨ε₂, hε₂, hf₂⟩ := hpure_3 ξ₂ hξ_mem0.2.1 A₂ B₂ hAB₂
  obtain ⟨ε₃, hε₃, hf₃⟩ := hpure_3 ξ₃ hξ_mem0.2.2 A₃ B₃ hAB₃
  -- Every `n : Fin 2 → ℤ` has `(H (eB n))^* = (H 0)^*` and hence `range (shift2 (H (eB n))) = range (shift2 (H 0))`!
  have hall_mem1 (n : Fin 2 → ℤ) : ξ₁ ∈ Set.range (shift2 (dualBasis2 (H (eB n)))) := by
    by_contra hnot
    have h := hf₁ n; rw [ite_eq_right hnot] at h
    exact (mul_ne_zero (Complex.exp_ne_zero _) (zpow_ne_zero _ (Complex.exp_ne_zero _))) h.symm
  have hall_dual (n : Fin 2 → ℤ) :
      Set.range (shift2 (dualBasis2 (H (eB n)))) = Set.range (shift2 (dualBasis2 (H 0))) :=
    hsame_dual n (hall_mem1 n)
  -- Product of `hf₁, hf₂, hf₃` at `n = ![1, 0]` forces `ω^(ε₁ + ε₂ + ε₃) = 1`, hence `ε₁ = ε₂ = ε₃`!
  have hε_eq : ε₁ = ε₂ := by
    have h1 := hf₁ ![1, 0]; have h2 := hf₂ ![1, 0]; have h3 := hf₃ ![1, 0]
    rw [ite_eq_left (hall_mem1 ![1, 0])] at h1
    rw [ite_eq_left (by rw [hall_dual ![1, 0]]; exact hξ_mem0.2.1)] at h2
    rw [ite_eq_left (by rw [hall_dual ![1, 0]]; exact hξ_mem0.2.2)] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_one] at h1 h2 h3
    have hp1 := hprod_ξ (eB ![1, 0]); rw [h1, h2, h3] at hp1
    have hp0 := hprod_ξ 0
    have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hpow : ω ^ (ε₁ + ε₂ + ε₃) = 1 := by
      have hmul : (Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₁, t 0⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₂, t 0⟫_ℝ : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ₃, t 0⟫_ℝ : ℂ))) *
          (ω ^ ε₁ * ω ^ ε₂ * ω ^ ε₃) = 1 := by linear_combination hp1
      rw [hp0, one_mul, ← zpow_add₀ hω_ne0, ← zpow_add₀ hω_ne0] at hmul
      exact hmul
    -- Check all 8 combinations of `ε₁, ε₂, ε₃ ∈ {1, -1}`: only `ε₁ = ε₂ = ε₃` makes `ω^(ε₁+ε₂+ε₃) = 1`!
    have hω_neg1 : ω ^ (-(1 : ℤ)) ≠ 1 := by
      intro h; rw [zpow_neg, zpow_one, inv_eq_one] at h; exact hω_ne1 h
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl
    · rfl
    · simp only [show (1 : ℤ) + 1 + -1 = 1 by norm_num, zpow_one] at hpow; exact (hω_ne1 hpow).elim
    · simp only [show (1 : ℤ) + -1 + 1 = 1 by norm_num, zpow_one] at hpow; exact (hω_ne1 hpow).elim
    · simp only [show (1 : ℤ) + -1 + -1 = -1 by norm_num] at hpow; exact (hω_neg1 hpow).elim
    · simp only [show (-1 : ℤ) + 1 + 1 = 1 by norm_num, zpow_one] at hpow; exact (hω_ne1 hpow).elim
    · simp only [show (-1 : ℤ) + 1 + -1 = -1 by norm_num] at hpow; exact (hω_neg1 hpow).elim
    · simp only [show (-1 : ℤ) + -1 + 1 = -1 by norm_num] at hpow; exact (hω_neg1 hpow).elim
    · rfl
  -- Step 6: Build the explicit 120° horizontal basis `h120` of `H 0` and 120° transverse basis `b120` of `P`,
  -- match `X_lim` to `d4ProjIso '' D4` via `combine2Iso`!
  let h0_dual := dualBasis2 H0d
  have hh0_lin : LinearIndependent ℝ h0_dual := dualBasis2_linIndep hH0d_tri.linIndep
  -- `h0_dual` has `‖h0_dual 0‖ = ‖h0_dual 1‖ = √2` and `⟪h0_dual 0, h0_dual 1⟫ = +1` (60° basis of `H 0`).
  obtain ⟨h120_pos, hh120_tri, hh120_range⟩ := hH0d_tri.dual
  have hsqrt2_eq : 2 / (Real.sqrt 3 * r) = Real.sqrt 2 := by
    have hsq : (2 / (Real.sqrt 3 * r)) ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hr_sq, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [show (0 : ℝ) < 2 / (Real.sqrt 3 * r) by positivity, show (0 : ℝ) < Real.sqrt 2 by positivity]
  rw [hsqrt2_eq] at hh120_tri
  -- Explicitly: `h120 := fun i => (ε₁ : ℝ) • ![h0_dual 0, -(h0_dual 1)] i` is a 120° basis of `H 0` of minimum `√2`!
  let h120 : Fin 2 → E2 := fun i => (ε₁ : ℝ) • (![h0_dual 0, -(h0_dual 1)] i)
  have hε1_sq : (ε₁ : ℝ) ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hε1_abs : |(ε₁ : ℝ)| = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hh120_raw : IsTriangularLattice2 ![h0_dual 0, -(h0_dual 1)] (Real.sqrt 2) := by
    have := dualBasis2_120_of_triangular hH0d_tri
    rwa [hsqrt2_eq] at this
  have hh120 : IsTriangularLattice2 h120 (Real.sqrt 2) := by
    refine ⟨by positivity, ?_, ?_, ?_⟩
    · dsimp only [h120]; rw [norm_smul, Real.norm_eq_abs, hε1_abs, one_mul]; exact hh120_raw.2.1
    · dsimp only [h120]; rw [norm_smul, Real.norm_eq_abs, hε1_abs, one_mul]; exact hh120_raw.2.2.1
    · dsimp only [h120]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hh120_raw.2.2.2]
      linear_combination -(Real.sqrt 2 ^ 2 / 2) * hε1_sq
  -- `range (shift2 h120) = range (shift2 (H (eB n)))` for ALL `n : Fin 2 → ℤ`!
  have hrange_H (n : Fin 2 → ℤ) : Set.range (shift2 (H (eB n))) = Set.range (shift2 h120) := by
    have hdual_eq : Set.range (shift2 (dualBasis2 (H (eB n)))) = Set.range (shift2 H0d) := by
      rw [hall_dual n, ← hH0d_range]
    have hlin_Hn := (hfib_lim (eB n)).1.linIndep
    have hrange_h0 : Set.range (shift2 (H (eB n))) = Set.range (shift2 h0_dual) :=
      shift2_range_eq_of_dual_range_eq hlin_Hn hh0_lin
        (by rw [dualBasis2_dualBasis2 hH0d_tri.linIndep]; exact hdual_eq)
    rw [hrange_h0]
    ext x; constructor
    · rintro ⟨m, rfl⟩; refine ⟨![ε₁ * m 0, -(ε₁ * m 1)], ?_⟩
      unfold shift2
      simp only [h120, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_mul,
        smul_neg, smul_smul, neg_mul, neg_smul, neg_neg]
      have h0e : (ε₁ : ℝ) * (m 0 : ℝ) * (ε₁ : ℝ) = (m 0 : ℝ) := by linear_combination (m 0 : ℝ) * hε1_sq
      have h1e : (ε₁ : ℝ) * (m 1 : ℝ) * (ε₁ : ℝ) = (m 1 : ℝ) := by linear_combination (m 1 : ℝ) * hε1_sq
      rw [h0e, h1e]
    · rintro ⟨m, rfl⟩; refine ⟨![ε₁ * m 0, -(ε₁ * m 1)], ?_⟩
      unfold shift2
      simp only [h120, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_mul,
        smul_neg, neg_smul, smul_smul]
      rw [mul_comm (ε₁ : ℝ) (m 0 : ℝ), mul_comm (ε₁ : ℝ) (m 1 : ℝ)]
  -- Offset recovery: `t (eB n) - t 0 + ((n 0 - n 1) / 3) • (h120 0 - h120 1) ∈ range (shift2 h120)`!
  have ht_mod (n : Fin 2 → ℤ) :
      ∃ m : Fin 2 → ℤ,
        t (eB n) - t 0 = -(((n 0 - n 1 : ℤ) : ℝ) / 3) • (h120 0 - h120 1) + shift2 h120 m :=
    phase_offset_of_pure_character hε₁ hH0d_tri.linIndep
      (fun k => by have h := hf₁ k; rwa [ite_eq_left (hall_mem1 k)] at h)
      (fun k => by have h := hf₂ k; rwa [ite_eq_left (by rw [hall_dual k]; exact hξ_mem0.2.1), ← hε_eq] at h)
      n
  -- Step 7: Build the 120° transverse basis `b120 := ![b' 0, -(b' 1)]`, check `IsTriangularLattice2 b120 (2/√3)`,
  -- and map `(h120, b120)` onto `(triHorizBasis, triTransBasis)` via `combine2Iso`!
  let b120 : Fin 2 → E2 := ![b' 0, -(b' 1)]
  have hb120 : IsTriangularLattice2 b120 (2 / Real.sqrt 3) := by
    have := dualBasis2_120_of_triangular hΛ'_tri0
    rwa [mul_one] at this
  exact rigid_of_aligned_fibers hb hproj_lim
    (fun n => ⟨(hfib_lim n).1.linIndep, (hfib_lim n).2⟩) hh120 hb120
    (fun k q => by rw [← heB_eq ![k, -q]]; simp [shift2, b120]) hrange_H ht_mod

/-- **Section 3, Case 1 full rigidity.** -/
theorem section3_case1_rigid
    (hPack : PlanarPackingCert) (hBall : OneBallRigidity)
    {X : Config} {N : Config2}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (hbN : N.TranslationBounded)
    (hproj : ∀ i : X.Site, ∃ j : N.Site, projY (X.pos i) = N.pos j)
    (hdens : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in atTop,
      ((N.window s).card : ℝ) / (Real.pi * s ^ 2) ≤ alpha + ε) :
    X.Rigid := by
  obtain ⟨t, X_lim, b, hv, hb_lim, hg_lim, htri, hproj_lim⟩ :=
    section3_case1_to_triangular hPack hbX hgX hbN hproj hdens
  exact rigid_of_vague_translate_rigid hBall hbX hgX hv
    (rigid_of_triangular_transverse hPack hBall hb_lim hg_lim htri hproj_lim)

/-- **Section 3, Case 2 full rigidity.** -/
theorem section3_case2_rigid
    (hPack : PlanarPackingCert) (hBall : OneBallRigidity)
    {X : Config}
    (hbX : X.TranslationBounded) (hgX : X.UnitGap)
    (I : Type) (y p : I → E2) (bL : I → Fin 2 → E2)
    (e : I × (Fin 2 → ℤ) ≃ X.Site)
    (hbL : ∀ i, LinearIndependent ℝ (bL i) ∧ covol2 (bL i) ≤ Real.sqrt 3)
    (hpos : ∀ i n, X.pos (e (i, n)) = combine2 (p i + shift2 (bL i) n) (y i)) :
    X.Rigid := by
  obtain ⟨t, X_lim, b, hv, hb_lim, hg_lim, htri, hproj_lim⟩ :=
    section3_case2_to_triangular hPack hbX hgX I y p bL e hbL hpos
  exact rigid_of_vague_translate_rigid hBall hbX hgX hv
    (rigid_of_triangular_transverse hPack hBall hb_lim hg_lim htri hproj_lim)

end PlanarProj
