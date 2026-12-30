-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LatticePoisson
public import FourierGaps.ResidualModes

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory FourierTransform
open scoped InnerProductSpace SchwartzMap

set_option maxHeartbeats 1800000 in
theorem probe_series {X : Config} (P : Presentation X) (hm : 0 < P.size)
    (hv : volume.real (latticeFundDomain P.basis) = 2 * (P.size : ℝ)) (φ : Probe) :
    ∃ A : Finset P.modes, (∀ ξ : P.modes, ξ ∉ A → φ.test ξ.val = 0) ∧
      ∀ (x t : E4),
        (∑' j : X.Site, (𝓕 φ.test) (x - (X.pos j + t))) - (1 / 2 : ℂ) * φ.test 0 =
          ∑ ξ ∈ A, ((1 / 2 : ℂ) * φ.test ξ.val * star (P.amplitude ξ.val) *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ.val⟫_ℝ : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪t, ξ.val⟫_ℝ : ℂ)) := by
  classical
  let incl : P.modes ↪ LatticeDual P.basis :=
    ⟨fun ξ => ⟨ξ.val, ξ.property.2⟩, by
      intro ξ η h
      exact Subtype.ext (congrArg (fun v : LatticeDual P.basis => v.val) h)⟩
  let D := latticeDualEquiv P.basis P.independent
  let T := latticeTransposeEquiv P.basis P.independent
  let q : P.modes → (Fin 4 → ℤ) := fun ξ => D.symm (incl ξ)
  have hq : Function.Injective q :=
    D.symm.injective.comp incl.injective
  obtain ⟨R, hR⟩ := φ.compact.isCompact.exists_bound_of_continuousOn
    (f := fun ξ : E4 => T ξ) T.continuous.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let B : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hf : {ξ : P.modes | ξ.val ∈ tsupport φ.test}.Finite := by
    refine (B.finite_toSet.preimage (f := q) hq.injOn).subset ?_
    intro ξ hξ
    have ht : T (D (D.symm (incl ξ))).val = intVec (q ξ) :=
      latticeTransposeEquiv_dual P.basis P.independent (q ξ)
    rw [D.apply_symm_apply] at ht
    have hb : ‖intVec (q ξ)‖ ≤ (N : ℝ) := by
      rw [← ht]
      exact (hR ξ.val hξ).trans hN.le
    change q ξ ∈ B
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : |(q ξ i : ℝ)| ≤ (N : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (intVec (q ξ)) i).trans hb
    constructor
    · exact_mod_cast (abs_le.mp hi).1
    · exact_mod_cast (abs_le.mp hi).2
  let A : Finset P.modes := hf.toFinset
  have hA (ξ : P.modes) (hξ : ξ ∉ A) : φ.test ξ.val = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hξ (hf.mem_toFinset.mpr h)
  refine ⟨A, hA, ?_⟩
  let z : LatticeDual P.basis :=
    ⟨0, fun i => ⟨0, by simp⟩⟩
  let S : Finset (LatticeDual P.basis) := insert z (A.map incl)
  have hz : z ∉ A.map incl := by
    intro h
    obtain ⟨ξ, _, he⟩ := Finset.mem_map.mp h
    exact ξ.property.1 (congrArg (fun η : LatticeDual P.basis => η.val) he)
  have hS (η : LatticeDual P.basis) (hη : η ∉ S) : φ.test η.val = 0 := by
    change η ∉ insert z (A.map incl) at hη
    have hne : η.val ≠ 0 := by
      intro he
      have he' : η = z := Subtype.ext he
      exact hη (Finset.mem_insert.mpr (Or.inl he'))
    let ξ : P.modes := ⟨η.val, ⟨hne, η.property⟩⟩
    apply hA ξ
    intro hξ
    exact hη (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨ξ, hξ, rfl⟩))
  let g : 𝓢(E4, ℂ) := 𝓕⁻ φ.test
  have hg : 𝓕 g = φ.test :=
    FourierTransform.fourier_fourierInv_eq φ.test
  have hm' : (P.size : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let c : ℂ := (1 / 2 : ℂ) * (P.size : ℂ)⁻¹
  have hc : (((volume.real (latticeFundDomain P.basis))⁻¹ : ℝ) : ℂ) = c := by
    rw [hv]
    dsimp only [c]
    push_cast
    field_simp [hm']
  have ha0 : P.amplitude 0 = 1 := by
    unfold Presentation.amplitude
    calc
      _ = (P.size : ℂ)⁻¹ * (P.size : ℂ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := inv_mul_cancel₀ hm'
  intro x t
  let y : Fin P.size → E4 := fun i => P.motif i + t - x
  let F : Fin P.size × (Fin 4 → ℤ) → ℂ := fun p =>
    g (y p.1 + latticeShift P.basis p.2)
  have hs : Summable F := by
    refine Summable.of_norm ?_
    change Summable (fun p : Fin P.size × (Fin 4 → ℤ) => ‖F p‖)
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨fun i => summable_lattice_norm_schwartz P.basis P.independent g (y i),
      (hasSum_fintype _).summable⟩
  let posPhase (u ξ : E4) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * (⟪u, ξ⟫_ℝ : ℂ))
  let negPhase (u ξ : E4) : ℂ :=
    Complex.exp (-2 * Real.pi * Complex.I * (⟪u, ξ⟫_ℝ : ℂ))
  let term (ξ : E4) : ℂ :=
    (1 / 2 : ℂ) * φ.test ξ * star (P.amplitude ξ) *
      negPhase x ξ * posPhase t ξ
  have hp (i : Fin P.size) :
      (∑' n : Fin 4 → ℤ, F (i, n)) =
        ∑ η ∈ S, c * (posPhase (y i) η.val * φ.test η.val) := by
    have h := (hasSum_lattice_schwartz P.basis P.independent g (y i)).tsum_eq
    rw [Complex.real_smul, hc, hg, ← tsum_mul_left] at h
    refine h.trans ?_
    refine tsum_eq_sum (s := S) fun η hη => ?_
    rw [hS η hη, mul_zero, mul_zero]
  have hphase (i : Fin P.size) (ξ : E4) :
      posPhase (y i) ξ =
        starRingEnd ℂ (negPhase (P.motif i) ξ) * negPhase x ξ * posPhase t ξ := by
    dsimp only [posPhase, negPhase, y]
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add,
      inner_sub_left, inner_add_left]
    congr 1
    simp [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hterm (ξ : E4) :
      (∑ i : Fin P.size, c * (posPhase (y i) ξ * φ.test ξ)) = term ξ := by
    have ha : star (P.amplitude ξ) =
        (P.size : ℂ)⁻¹ *
          ∑ i : Fin P.size, starRingEnd ℂ (negPhase (P.motif i) ξ) := by
      change starRingEnd ℂ ((P.size : ℂ)⁻¹ *
        ∑ i : Fin P.size, negPhase (P.motif i) ξ) = _
      rw [map_mul, map_inv₀, map_natCast, map_sum]
    dsimp only [term]
    rw [ha]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hphase i ξ]
    dsimp only [c]
    ring
  have hzero : term 0 = (1 / 2 : ℂ) * φ.test 0 := by
    simp [term, ha0, negPhase, posPhase]
  have hsp :
      (∑' j : X.Site, (𝓕 φ.test) (x - (X.pos j + t))) =
        ∑ η ∈ S, term η.val := by
    calc
      (∑' j : X.Site, (𝓕 φ.test) (x - (X.pos j + t))) =
          ∑' p : Fin P.size × (Fin 4 → ℤ),
            (𝓕 φ.test) (x - (X.pos (P.label p) + t)) :=
        (P.label.tsum_eq
          (fun j : X.Site => (𝓕 φ.test) (x - (X.pos j + t)))).symm
      _ = ∑' p : Fin P.size × (Fin 4 → ℤ), F p := by
        refine tsum_congr ?_
        rintro ⟨i, n⟩
        change (𝓕 φ.test) (x - (X.pos (P.label (i, n)) + t)) =
          (𝓕⁻ φ.test) (P.motif i + t - x + latticeShift P.basis n)
        rw [P.sites]
        change (𝓕 φ.test) (x - (P.motif i + latticeShift P.basis n + t)) =
          (𝓕 φ.test) (-(P.motif i + t - x + latticeShift P.basis n))
        congr 1
        abel
      _ = ∑' i : Fin P.size, ∑' n : Fin 4 → ℤ, F (i, n) :=
        hs.tsum_prod
      _ = ∑ i : Fin P.size, ∑' n : Fin 4 → ℤ, F (i, n) :=
        tsum_fintype (fun i : Fin P.size => ∑' n : Fin 4 → ℤ, F (i, n))
      _ = ∑ i : Fin P.size, ∑ η ∈ S,
          c * (posPhase (y i) η.val * φ.test η.val) :=
        Finset.sum_congr rfl fun i _ => hp i
      _ = ∑ η ∈ S, term η.val := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun η _ => hterm η.val
  rw [hsp]
  dsimp only [S]
  rw [Finset.sum_insert hz, Finset.sum_map]
  change term 0 + (∑ ξ ∈ A, term ξ.val) - (1 / 2 : ℂ) * φ.test 0 =
    ∑ ξ ∈ A, term ξ.val
  rw [hzero, add_sub_cancel_left]

end FourierGaps
