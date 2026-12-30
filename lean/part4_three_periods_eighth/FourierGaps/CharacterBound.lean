-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalDirection
public import FourierGaps.LatticeCharacter
public import FourierGaps.RigidDual
public import FourierGaps.Normalization
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace LineDeriv SchwartzMap

/-- Every unitary character of the checkerboard lattice has a real frequency. -/
theorem d4_character_frequency (χ : E4 → ℂ)
    (hu : ∀ x ∈ D4, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y) :
    ∃ q : E4, ∀ x ∈ D4, χ x = phase4 q x := by
  rw [← d4_orbit] at hu hadd ⊢
  exact lattice_character (b := d4BasisVec) (χ := χ)
    linearIndependent_d4BasisVec hu hadd

/-- The squared character increment in the cosine normalization. -/
theorem phase4_sub_one_norm_sq (q v : E4) :
    ‖phase4 q v - 1‖ ^ 2 =
      2 * (1 - Real.cos (2 * Real.pi * ⟪q, v⟫_ℝ)) := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (⟪q, v⟫_ℝ : ℂ) =
      ((2 * Real.pi * ⟪q, v⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [phase4, harg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * ⟪q, v⟫_ℝ)

/-- The real displacement symbol summand in direction `w`. -/
def cosineHessian (T : ℝ) (q w v : E4) : ℝ :=
  (1 - Real.cos (2 * Real.pi * ⟪q, v⟫_ℝ)) *
    iteratedFDeriv ℝ 2 (fStar T) v ![w, w]

/-- The directional Hessian of the auxiliary kernel is summable on the lattice. -/
theorem fStar_directional_hessian_summable (T : ℝ) (hT : 0 < T) (w : E4) :
    Summable (fun v : D4 =>
      iteratedFDeriv ℝ 2 (fStar T) v.val ![w, w]) := by
  let f := fStarSchwartzReal T hT
  let m : Fin 2 → E4 := ![w, w]
  have hf : (f : E4 → ℝ) = fStar T :=
    funext (fStarSchwartzReal_apply T hT)
  refine summable_reference
    (g := fun x => iteratedFDeriv ℝ 2 (fStar T) x m)
    (SchwartzMap.postcompCLM Complex.ofRealCLM (∂^{m} f)) ?_
  intro x
  rw [SchwartzMap.postcompCLM_apply,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, hf]
  rfl

/-- The cosine symbol converges, and removing the origin preserves its sum. -/
theorem cosineHessian_hasSum (T : ℝ) (hT : 0 < T) (q w : E4) :
    HasSum (fun v : D4Nonzero => cosineHessian T q w v.val)
      (∑' v : D4, cosineHessian T q w v.val) := by
  have hd := fStar_directional_hessian_summable T hT w
  have hc (x : ℝ) : ‖1 - Real.cos x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Real.norm_eq_abs]
    linarith only [Real.abs_cos_le_one x]
  let F : D4 → ℝ := fun v => cosineHessian T q w v.val
  have hs : Summable F := by
    refine Summable.of_norm_bounded (hd.norm.mul_left (2 : ℝ)) fun v => ?_
    change ‖cosineHessian T q w v.val‖ ≤
      2 * ‖iteratedFDeriv ℝ 2 (fStar T) v.val ![w, w]‖
    rw [cosineHessian, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (hc (2 * Real.pi * ⟪q, v.val⟫_ℝ)) (norm_nonneg _)
  let j : D4Nonzero → D4 := fun v => ⟨v.val, v.property.1⟩
  have hj : Function.Injective j :=
    fun _ _ h => Subtype.ext (congrArg (fun v : D4 => v.val) h)
  have hzero (v : D4) (hv : v ∉ Set.range j) : F v = 0 := by
    have hv0 : v.val = 0 := by
      by_contra hn
      exact hv ⟨⟨v.val, v.property, hn⟩, rfl⟩
    simp [F, cosineHessian, hv0]
  exact (hj.hasSum_iff hzero).mpr hs.hasSum

/-- The Hermitian extension of the half Hessian evaluated on
`(χ v - 1) (z + i u)`, with real and imaginary components `z` and `u`. -/
def characterHessian (T : ℝ) (χ : E4 → ℂ) (z u v : E4) : ℝ :=
  ‖χ v - 1‖ ^ 2 / 2 *
    (iteratedFDeriv ℝ 2 (fStar T) v ![z, z] +
      iteratedFDeriv ℝ 2 (fStar T) v ![u, u])

/-- The Hermitian displacement sum is the sum of the two real symbols. -/
theorem characterHessian_hasSum (T : ℝ) (hT : 0 < T)
    (χ : E4 → ℂ) (q : E4)
    (hq : ∀ x ∈ D4, χ x = phase4 q x) (z u : E4) :
    HasSum (fun v : D4Nonzero => characterHessian T χ z u v.val)
      ((∑' v : D4, cosineHessian T q z v.val) +
        (∑' v : D4, cosineHessian T q u v.val)) := by
  refine ((cosineHessian_hasSum T hT q z).add
    (cosineHessian_hasSum T hT q u)).congr_fun ?_
  intro v
  change characterHessian T χ z u v.val =
    cosineHessian T q z v.val + cosineHessian T q u v.val
  rw [characterHessian, hq v.val v.property.1, phase4_sub_one_norm_sq]
  unfold cosineHessian
  ring

/-- Absolute summability of the Hermitian displacement series. -/
theorem character_summable (T : ℝ) (hT : 0 < T) (χ : E4 → ℂ)
    (hu : ∀ x ∈ D4, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y)
    (z u : E4) :
    Summable (fun v : D4Nonzero => characterHessian T χ z u v.val) ∧
    Summable (fun v : D4Nonzero => ‖characterHessian T χ z u v.val‖) := by
  obtain ⟨q, hq⟩ := d4_character_frequency χ hu hadd
  have hs := characterHessian_hasSum T hT χ q hq z u
  exact ⟨hs.summable, hs.summable.norm⟩

/-- Section 2, equation (3), with the uniform coefficient `1 / 12`.
The complex vector has real part `z` and imaginary part `u`. -/
theorem character_bound (T : ℝ) (hT : T₀ ≤ T) (χ : E4 → ℂ)
    (hu : ∀ x ∈ D4, ‖χ x‖ = 1)
    (hadd : ∀ x ∈ D4, ∀ y ∈ D4, χ (x + y) = χ x * χ y)
    (z u : E4) :
    (1 / 12 : ℝ) *
      (∑ r ∈ d4Shell 1, ‖χ r - 1‖ ^ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2)) ≤
      ∑' v : D4Nonzero, characterHessian T χ z u v.val := by
  obtain ⟨q, hq⟩ := d4_character_frequency χ hu hadd
  have hs := characterHessian_hasSum T (T0_pos.trans_le hT) χ q hq z u
  have hroots : (∑ r ∈ d4Shell 1, ‖χ r - 1‖ ^ 2) =
      ∑ r ∈ d4Shell 1, 2 * (1 - Real.cos (2 * Real.pi * ⟪q, r⟫_ℝ)) := by
    refine Finset.sum_congr rfl ?_
    intro r hr
    rw [hq r (mem_d4Shell_iff.mp hr).1, phase4_sub_one_norm_sq]
  rw [hs.tsum_eq, ← Finset.sum_mul, hroots, ← mul_assoc, mul_add]
  exact add_le_add (fStar_displacement_symbol_lower T hT q z)
    (fStar_displacement_symbol_lower T hT q u)

end FourierGaps
