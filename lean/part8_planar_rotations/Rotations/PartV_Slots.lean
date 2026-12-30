-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.VagueCompact
public import Rotations.LayerCompact
public import Rotations.PartII_Horizontal
public import Rotations.PartII_Recovery
public import Rotations.PartIII_Geometry
public import Rotations.PartIV_Traces
public import Rotations.PartV_Vectors
public import Rotations.PartV_Retained
public import Rotations.SpectralTools
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Part V.2 & Theorem 1 assembly: Four ordered slots, cycle exclusion, and acyclic paths
Version 1.00. Proves that in the `x < y = z` case:
1. Any cycle of shared repeated longer directions is excluded via four ordered slots `(a, b)`,
   operators `A, B, C` built from `PartVVectors`, and `PartVRetained.partV_no_cycle_params`.
2. If no cycles occur, acyclic sign propagation (`PartIIIGeometry`) plus `Input_Y.partIII_VI_planar_limit`,
   `Input_K`, and `Input_H` yields `X.Rigid`.
Assembles the complete proof of **Theorem 1**.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartVSlots

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap ContDiff Topology ENNReal Classical ComplexOrder

private lemma dual_rot2_image (b : Frame2) (θ : ℝ) :
    DualLattice2 (fun i => rot2 θ (b i)) = (rot2 θ) '' DualLattice2 b := by
  ext a; constructor
  · intro ha
    refine ⟨(rot2 θ).symm a, ?_, (rot2 θ).apply_symm_apply a⟩
    intro n
    obtain ⟨k, hk⟩ := ha n
    refine ⟨k, ?_⟩
    have h1 : shift2 (fun i => rot2 θ (b i)) n = rot2 θ (shift2 b n) := by
      simp [shift2]
    rw [h1] at hk
    have h2 : ⟪(rot2 θ).symm a, shift2 b n⟫_ℝ = ⟪rot2 θ ((rot2 θ).symm a), rot2 θ (shift2 b n)⟫_ℝ :=
      (LinearIsometryEquiv.inner_map_map (rot2 θ) _ _).symm
    rw [(rot2 θ).apply_symm_apply] at h2
    exact h2.trans hk
  · rintro ⟨a₀, ha₀, rfl⟩ n
    have h1 : shift2 (fun i => rot2 θ (b i)) n = rot2 θ (shift2 b n) := by
      simp [shift2]
    rw [h1, LinearIsometryEquiv.inner_map_map]
    exact ha₀ n

private lemma dual_eq_of_lattice_eq {b₁ b₂ : Frame2} (h : Lattice2 b₁ = Lattice2 b₂) :
    DualLattice2 b₁ = DualLattice2 b₂ := by
  ext a; constructor <;> intro ha n
  · have hmem : shift2 b₂ n ∈ Lattice2 b₁ := by rw [h]; exact ⟨n, rfl⟩
    rcases hmem with ⟨m, hm⟩; rw [← hm]; exact ha m
  · have hmem : shift2 b₁ n ∈ Lattice2 b₂ := by rw [← h]; exact ⟨n, rfl⟩
    rcases hmem with ⟨m, hm⟩; rw [← hm]; exact ha m

private lemma lattice_eq_of_dual_eq {b₁ b₂ : Frame2}
    (hb₁ : LinearIndependent ℝ b₁) (hb₂ : LinearIndependent ℝ b₂)
    (h : DualLattice2 b₁ = DualLattice2 b₂) :
    Lattice2 b₁ = Lattice2 b₂ := by
  have h1 := PartIIHorizontal.dualBasis2_spec b₁ hb₁
  have h2 := PartIIHorizontal.dualBasis2_spec b₂ hb₂
  have hdual_dual : ∀ (b : Frame2) (hb : LinearIndependent ℝ b),
      DualLattice2 (PartIIHorizontal.dualBasis2 b) = Lattice2 b := by
    intro b hb
    have hspec := PartIIHorizontal.dualBasis2_spec b hb
    ext x; constructor
    · intro hx
      obtain ⟨m0, hm0⟩ := hx ![1, 0]
      obtain ⟨m1, hm1⟩ := hx ![0, 1]
      simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
        one_smul, zero_smul, add_zero, zero_add] at hm0 hm1
      refine ⟨![m0, m1], ?_⟩
      have hsub0 : ⟪PartIIHorizontal.dualBasis2 b 0, shift2 b ![m0, m1] - x⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_comm x (PartIIHorizontal.dualBasis2 b 0), hm0]
        simp only [shift2, inner_add_right, inner_smul_right, Matrix.cons_val_zero,
          Matrix.cons_val_one, hspec.2.2.2, ↓reduceIte, zero_ne_one, mul_one, mul_zero,
          add_zero, sub_self]
      have hsub1 : ⟪PartIIHorizontal.dualBasis2 b 1, shift2 b ![m0, m1] - x⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_comm x (PartIIHorizontal.dualBasis2 b 1), hm1]
        simp only [shift2, inner_add_right, inner_smul_right, Matrix.cons_val_zero,
          Matrix.cons_val_one, hspec.2.2.2, ↓reduceIte, one_ne_zero, mul_one, mul_zero,
          zero_add, sub_self]
      set d := shift2 b ![m0, m1] - x
      have hdet_ne : det2 (PartIIHorizontal.dualBasis2 b) ≠ 0 := by
        have hpos : 0 < area2 (PartIIHorizontal.dualBasis2 b) := by
          rw [hspec.2.2.1]; apply inv_pos.mpr
          have h0 : det2 b ≠ 0 := by
            intro hdet0
            have ⟨R, hR⟩ := PartIIIGeometry.exists_reduced_basis b hb
            have hne : det2 ![R.v, R.w] ≠ 0 := by
              intro h0
              have hdet_sq : ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 - ⟪R.v, R.w⟫_ℝ ^ 2 = 0 := by
                have heq : (det2 ![R.v, R.w]) ^ 2 = ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 - ⟪R.v, R.w⟫_ℝ ^ 2 := by
                  simp [det2, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
                    dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
                rw [h0] at heq; linarith
              have : (3 / 4 : ℝ) * ‖R.v‖ ^ 4 ≤ 0 := by nlinarith [R.le_vw, R.inner_nonneg, R.inner_le_half, R.v_pos]
              have : 0 < ‖R.v‖ ^ 4 := pow_pos R.v_pos 4
              linarith
            have ha_pos : 0 < area2 b := by rw [← hR, area2]; exact abs_pos.mpr hne
            rw [area2, hdet0, abs_zero] at ha_pos; linarith
          exact abs_pos.mpr h0
        exact abs_pos.mp hpos
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two] at hsub0 hsub1
      have hd0 : d 0 * det2 (PartIIHorizontal.dualBasis2 b) = 0 := by
        dsimp [det2]; linear_combination
          PartIIHorizontal.dualBasis2 b 1 1 * hsub0 - PartIIHorizontal.dualBasis2 b 0 1 * hsub1
      have hd1 : d 1 * det2 (PartIIHorizontal.dualBasis2 b) = 0 := by
        dsimp [det2]; linear_combination
          -PartIIHorizontal.dualBasis2 b 1 0 * hsub0 + PartIIHorizontal.dualBasis2 b 0 0 * hsub1
      exact sub_eq_zero.mp (by
        ext j; fin_cases j
        · exact (mul_eq_zero.mp hd0).resolve_right hdet_ne
        · exact (mul_eq_zero.mp hd1).resolve_right hdet_ne)
    · rintro ⟨n, rfl⟩ m
      have hm : shift2 (PartIIHorizontal.dualBasis2 b) m ∈ DualLattice2 b := by
        rw [← hspec.2.1]; exact ⟨m, rfl⟩
      obtain ⟨k, hk⟩ := hm n
      exact ⟨k, by rw [real_inner_comm]; exact hk⟩
  rw [← hdual_dual b₁ hb₁, ← hdual_dual b₂ hb₂]
  apply dual_eq_of_lattice_eq
  rw [h1.2.1, h2.2.1, h]

private lemma area2_eq_of_rot2 {b₁ b₀ : Frame2} {θ : ℝ}
    (_hb₁ : LinearIndependent ℝ b₁) (hb₀ : LinearIndependent ℝ b₀)
    (hlat : Lattice2 b₁ = (rot2 θ) '' Lattice2 b₀) :
    area2 b₁ = area2 b₀ := by
  have hb0_rot : Lattice2 (fun i => rot2 θ (b₀ i)) = (rot2 θ) '' Lattice2 b₀ := by
    ext x; constructor
    · rintro ⟨n, rfl⟩; exact ⟨shift2 b₀ n, ⟨n, rfl⟩, by simp [shift2]⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp [shift2]⟩
  have hlat' : Lattice2 b₁ = Lattice2 (fun i => rot2 θ (b₀ i)) := hlat.trans hb0_rot.symm
  have hmem1 : ∀ i : Fin 2, b₁ i ∈ Lattice2 (fun j => rot2 θ (b₀ j)) := fun i => by
    rw [← hlat']; fin_cases i
    · exact ⟨![1, 0], by simp [shift2]⟩
    · exact ⟨![0, 1], by simp [shift2]⟩
  have hmem2 : ∀ i : Fin 2, rot2 θ (b₀ i) ∈ Lattice2 b₁ := fun i => by
    rw [hlat']; fin_cases i
    · exact ⟨![1, 0], by simp [shift2]⟩
    · exact ⟨![0, 1], by simp [shift2]⟩
  choose m hm using hmem1
  choose k hk using hmem2
  have hdet_rot : det2 (fun i => rot2 θ (b₀ i)) = det2 b₀ := by
    simp only [det2, rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ * b₀ 0 0 - Real.sin θ * b₀ 0 1) * (Real.sin θ * b₀ 1 0 + Real.cos θ * b₀ 1 1) -
          (Real.sin θ * b₀ 0 0 + Real.cos θ * b₀ 0 1) * (Real.cos θ * b₀ 1 0 - Real.sin θ * b₀ 1 1)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (b₀ 0 0 * b₀ 1 1 - b₀ 0 1 * b₀ 1 0) := by ring
      _ = b₀ 0 0 * b₀ 1 1 - b₀ 0 1 * b₀ 1 0 := by rw [hcs, one_mul]
  have hd1 : det2 b₁ = (((m 0 0 * m 1 1 - m 0 1 * m 1 0 : ℤ) : ℝ)) * det2 b₀ := by
    rw [← hdet_rot]
    have h0 := hm 0; have h1 := hm 1
    simp only [shift2] at h0 h1
    simp only [det2, ← h0, ← h1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]
    ring
  have hd2 : det2 b₀ = (((k 0 0 * k 1 1 - k 0 1 * k 1 0 : ℤ) : ℝ)) * det2 b₁ := by
    rw [← hdet_rot]
    have h0 := hk 0; have h1 := hk 1
    simp only [shift2] at h0 h1
    simp only [det2, ← h0, ← h1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]
    ring
  have hd0_ne : det2 b₀ ≠ 0 := by
    obtain ⟨R, hR⟩ := PartIIIGeometry.exists_reduced_basis b₀ hb₀
    intro h0
    have hsq : ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 - ⟪R.v, R.w⟫_ℝ ^ 2 = 0 := by
      have : (area2 b₀) ^ 2 = ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 - ⟪R.v, R.w⟫_ℝ ^ 2 := by
        rw [← hR, area2, sq_abs]
        simp [det2, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
      rw [area2, h0, abs_zero, zero_pow (by decide)] at this; linarith
    have : (3 / 4 : ℝ) * ‖R.v‖ ^ 4 ≤ 0 := by nlinarith [R.le_vw, R.inner_nonneg, R.inner_le_half, R.v_pos]
    have : 0 < ‖R.v‖ ^ 4 := pow_pos R.v_pos 4
    linarith
  set dm : ℤ := m 0 0 * m 1 1 - m 0 1 * m 1 0
  set dk : ℤ := k 0 0 * k 1 1 - k 0 1 * k 1 0
  have hprod : (dk : ℝ) * (dm : ℝ) = 1 := by
    have : (dk : ℝ) * (dm : ℝ) * det2 b₀ = 1 * det2 b₀ := by
      calc (dk : ℝ) * (dm : ℝ) * det2 b₀ = (dk : ℝ) * ((dm : ℝ) * det2 b₀) := by ring
        _ = (dk : ℝ) * det2 b₁ := by rw [← hd1]
        _ = det2 b₀ := hd2.symm
        _ = 1 * det2 b₀ := (one_mul _).symm
    exact mul_right_cancel₀ hd0_ne this
  have hprod_i : dk * dm = 1 := by exact_mod_cast hprod
  have hdm_pm : dm = 1 ∨ dm = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm dk dm ▸ hprod_i)
  rw [area2, area2, hd1, abs_mul]
  rcases hdm_pm with h | h <;> simp [h]

private lemma summable_schwartz_on_layers {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (g : 𝓢(E2, ℂ)) :
    Summable fun l : D.Layer => ‖g (D.transverse l)‖ := by
  obtain ⟨M, hM⟩ := td.local_count
  obtain ⟨B, hB0, hB⟩ := Poisson2D.schwartz_norm_le_rpow_neg6 g
  let cell : D.Layer → (Fin 2 → ℤ) := fun l i => ⌊D.transverse l i⌋
  have hcell_dist : ∀ l, ‖D.transverse l - intVec2 (cell l 0) (cell l 1)‖ < 2 := fun l => by
    have hsq : ‖D.transverse l - intVec2 (cell l 0) (cell l 1)‖ ^ 2 < 4 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, intVec2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have h0_lo : 0 ≤ D.transverse l 0 - (cell l 0 : ℝ) := sub_nonneg.mpr (Int.floor_le _)
      have h0_hi : D.transverse l 0 - (cell l 0 : ℝ) < 1 := by linarith [Int.lt_floor_add_one (D.transverse l 0)]
      have h1_lo : 0 ≤ D.transverse l 1 - (cell l 1 : ℝ) := sub_nonneg.mpr (Int.floor_le _)
      have h1_hi : D.transverse l 1 - (cell l 1 : ℝ) < 1 := by linarith [Int.lt_floor_add_one (D.transverse l 1)]
      nlinarith
    nlinarith [norm_nonneg (D.transverse l - intVec2 (cell l 0) (cell l 1))]
  have hcell_card : ∀ z : Fin 2 → ℤ, ∃ hfin : {l : D.Layer | cell l = z}.Finite,
      (hfin.toFinset.card : ℝ) ≤ (4 * M : ℝ) := by
    intro z
    let c : E2 := intVec2 (z 0) (z 1)
    let shift : E2 := c + WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hcov : {l : D.Layer | cell l = z} ⊆
        {l | ‖D.transverse l + (-shift)‖ < 1} := fun l hl => by
      have h0 : 0 ≤ D.transverse l 0 - (z 0 : ℝ) ∧ D.transverse l 0 - (z 0 : ℝ) < 1 := by
        have : cell l 0 = z 0 := congrFun hl 0
        rw [← this]; exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (D.transverse l 0)]⟩
      have h1 : 0 ≤ D.transverse l 1 - (z 1 : ℝ) ∧ D.transverse l 1 - (z 1 : ℝ) < 1 := by
        have : cell l 1 = z 1 := congrFun hl 1
        rw [← this]; exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (D.transverse l 1)]⟩
      have hsq : ‖D.transverse l + (-shift)‖ ^ 2 < 1 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, PiLp.neg_apply,
          shift, c, intVec2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        nlinarith [h0.1, h0.2, h1.1, h1.2]
      change ‖D.transverse l + (-shift)‖ < 1
      nlinarith [hsq, norm_nonneg (D.transverse l + (-shift))]
    have hfin_ball : {l : D.Layer | ‖D.transverse l + (-shift)‖ < 1}.Finite :=
      (td.local_finite (‖-shift‖ + 1)).subset fun l hl => by
        change ‖D.transverse l‖ < ‖-shift‖ + 1
        have htri := norm_sub_le (D.transverse l + (-shift)) (-shift)
        rw [add_sub_cancel_right] at htri
        have hl' : ‖D.transverse l + (-shift)‖ < 1 := hl
        linarith
    have hfin := hfin_ball.subset hcov
    refine ⟨hfin, ?_⟩
    have hle : hfin.toFinset.card ≤ M := by
      have h1 := hM (-shift)
      have hsub : hfin.toFinset ⊆
          (td.local_finite (1 + ‖-shift‖)).toFinset.filter
            (fun l => ‖D.transverse l + (-shift)‖ < 1) := by
        intro l hl
        have hlm : ‖D.transverse l + (-shift)‖ < 1 := hcov ((Set.Finite.mem_toFinset hfin).mp hl)
        refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, hlm⟩
        change ‖D.transverse l‖ < 1 + ‖-shift‖
        have htri := norm_sub_le (D.transverse l + (-shift)) (-shift)
        rw [add_sub_cancel_right] at htri
        linarith
      exact (Finset.card_le_card hsub).trans h1
    have hcast : (hfin.toFinset.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hsum_z2 : Summable fun z : Fin 2 → ℤ =>
      (4 * M : ℝ) * (B * 6 ^ 6 * ((1 + |(z 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(z 1 : ℝ)|) ^ (-2 : ℝ))) := by
    have h0 : Summable (fun z : Fin 2 → ℤ =>
        (1 + |(z 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(z 1 : ℝ)|) ^ (-2 : ℝ)) :=
      Poisson2D.summable_int2_prod_rpow.congr fun z => Fin.prod_univ_two _
    exact (h0.mul_left (B * 6 ^ 6)).mul_left (4 * M : ℝ)
  have hbound : ∀ l : D.Layer,
      ‖g (D.transverse l)‖ ≤ B * 6 ^ 6 *
        ((1 + |(cell l 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(cell l 1 : ℝ)|) ^ (-2 : ℝ)) := fun l => by
    have h1 := hB (D.transverse l)
    have hcomp_le : ∀ j : Fin 2, 1 + |(cell l j : ℝ)| ≤ 6 * (1 + ‖D.transverse l‖) := fun j => by
      have hj : |(D.transverse l j)| ≤ ‖D.transverse l‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ j
      have hfl : |(cell l j : ℝ) - D.transverse l j| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.floor_le (D.transverse l j), Int.lt_floor_add_one (D.transverse l j)]
      have htri := abs_add_le ((cell l j : ℝ) - D.transverse l j) (D.transverse l j)
      simp only [sub_add_cancel] at htri
      linarith [norm_nonneg (D.transverse l)]
    have hpos_x : 0 < 1 + ‖D.transverse l‖ := by linarith [norm_nonneg (D.transverse l)]
    have hrpow : ∀ j : Fin 2, (1 + ‖D.transverse l‖) ^ (-2 : ℝ) ≤ 6 ^ 2 * (1 + |(cell l j : ℝ)|) ^ (-2 : ℝ) := fun j => by
      have hj_pos : 0 < 1 + |(cell l j : ℝ)| := by positivity
      have hle := Real.rpow_le_rpow_of_nonpos hj_pos (hcomp_le j) (by norm_num : (-2 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) hpos_x.le] at hle
      have h6 : (6 : ℝ) ^ (-2 : ℝ) = (6 ^ 2 : ℝ)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [h6] at hle
      have h6pos : (0 : ℝ) < 6 ^ 2 := by norm_num
      have := mul_le_mul_of_nonneg_left hle h6pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ h6pos.ne', one_mul] at this
    have hmul := mul_le_mul (hrpow 0) (hrpow 1) (by positivity) (by positivity)
    have hneg6 : (1 + ‖D.transverse l‖) ^ (-6 : ℝ) ≤
        (1 + ‖D.transverse l‖) ^ (-2 : ℝ) * (1 + ‖D.transverse l‖) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hpos_x]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (D.transverse l)]) (by norm_num)
    have hstep := le_trans hneg6 hmul
    have h64 : (6 : ℝ) ^ 2 * (6 ^ 2 : ℝ) ≤ (6 : ℝ) ^ 6 := by norm_num
    have hprod_nn : 0 ≤ (1 + |(cell l 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(cell l 1 : ℝ)|) ^ (-2 : ℝ) := by positivity
    calc ‖g (D.transverse l)‖
        ≤ B * (1 + ‖D.transverse l‖) ^ (-6 : ℝ) := h1
      _ ≤ B * ((6 ^ 2 * (1 + |(cell l 0 : ℝ)|) ^ (-2 : ℝ)) * (6 ^ 2 * (1 + |(cell l 1 : ℝ)|) ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep hB0
      _ = B * ((6 ^ 2 * 6 ^ 2) * ((1 + |(cell l 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(cell l 1 : ℝ)|) ^ (-2 : ℝ))) := by ring
      _ ≤ B * (6 ^ 6 * ((1 + |(cell l 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(cell l 1 : ℝ)|) ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h64 hprod_nn) hB0
      _ = _ := by ring
  refine summable_of_sum_le
    (c := ∑' z : Fin 2 → ℤ, (4 * M : ℝ) * (B * 6 ^ 6 * ((1 + |(z 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(z 1 : ℝ)|) ^ (-2 : ℝ))))
    (fun _ => norm_nonneg _) (fun F => ?_)
  let Zs : Finset (Fin 2 → ℤ) := F.image cell
  calc ∑ l ∈ F, ‖g (D.transverse l)‖
      = ∑ z ∈ Zs, ∑ l ∈ F.filter (fun l => cell l = z), ‖g (D.transverse l)‖ :=
        (Finset.sum_fiberwise_of_maps_to (fun l hl => Finset.mem_image_of_mem cell hl) _).symm
    _ ≤ ∑ z ∈ Zs, (4 * M : ℝ) * (B * 6 ^ 6 * ((1 + |(z 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(z 1 : ℝ)|) ^ (-2 : ℝ))) := by
        refine Finset.sum_le_sum fun z _ => ?_
        calc ∑ l ∈ F.filter (fun l => cell l = z), ‖g (D.transverse l)‖
            ≤ ∑ _l ∈ F.filter (fun l => cell l = z),
                B * 6 ^ 6 * ((1 + |(z 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(z 1 : ℝ)|) ^ (-2 : ℝ)) := by
              refine Finset.sum_le_sum fun l hl => ?_
              rw [← (Finset.mem_filter.mp hl).2]; exact hbound l
          _ = ((F.filter (fun l => cell l = z)).card : ℝ) *
                (B * 6 ^ 6 * ((1 + |(z 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(z 1 : ℝ)|) ^ (-2 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * M : ℝ) * (B * 6 ^ 6 * ((1 + |(z 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(z 1 : ℝ)|) ^ (-2 : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              obtain ⟨hfin_z, hcard_z⟩ := hcell_card z
              have hcard_le : (F.filter (fun l => cell l = z)).card ≤ hfin_z.toFinset.card :=
                Finset.card_le_card fun l hl => (Set.Finite.mem_toFinset hfin_z).mpr (Finset.mem_filter.mp hl).2
              exact le_trans (by exact_mod_cast hcard_le) hcard_z
    _ ≤ ∑' z : Fin 2 → ℤ, (4 * M : ℝ) * (B * 6 ^ 6 * ((1 + |(z 0 : ℝ)|) ^ (-2 : ℝ) * (1 + |(z 1 : ℝ)|) ^ (-2 : ℝ))) :=
        hsum_z2.sum_le_tsum Zs fun _ _ => by positivity

/-! ### Stage 1: Angular-averaging gain bound for Radon measures -/

private lemma sin_sub_le_half_sq {u : ℝ} (hu : 0 ≤ u) : u - Real.sin u ≤ u ^ 2 / 2 := by
  let q : ℝ → ℝ := fun x => x - 1 + Real.cos x
  let p : ℝ → ℝ := fun x => x ^ 2 / 2 - x + Real.sin x
  have hq_deriv : ∀ x : ℝ, HasDerivAt q (1 - Real.sin x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ => (x - 1) + Real.cos x) (1 + -Real.sin x) x :=
      h1.add (Real.hasDerivAt_cos x)
    simpa [q, sub_eq_add_neg] using h2
  have hq_mono : MonotoneOn q (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous q).continuousOn
      (fun x _ => (hq_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ => by rw [(hq_deriv x).deriv]; linarith [Real.sin_le_one x])
  have hq_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ q x := fun x hx => by
    have h0 : q 0 = 0 := by simp [q]
    rw [← h0]; exact hq_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (q x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      convert this using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x + Real.sin x) (x - 1 + Real.cos x) x :=
      (h1.sub (hasDerivAt_id x)).add (Real.hasDerivAt_sin x)
    exact h2
  have hp_mono : MonotoneOn p (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous p).continuousOn
      (fun x _ => (hp_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hp_deriv x).deriv]; exact hq_nn x (interior_subset hx))
  have hp0 : p 0 = 0 := by simp [p]
  have hpu : 0 ≤ p u := by rw [← hp0]; exact hp_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp [p] at hpu; linarith

private lemma three_fourths_mul_le_sin {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 6) :
    3 / 4 * t ≤ Real.sin t := by
  let p : ℝ → ℝ := fun x => Real.sin x - 3 / 4 * x
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (Real.cos x - 3 / 4) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 3 / 4 * x) (3 / 4) x := by
      simpa using (hasDerivAt_id x).const_mul (3 / 4 : ℝ)
    exact (Real.hasDerivAt_sin x).sub h1
  have hp_mono : MonotoneOn p (Set.Icc 0 (Real.pi / 6)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 6))
      (by fun_prop : Continuous p).continuousOn
      (fun x _ => (hp_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : x ∈ Set.Icc 0 (Real.pi / 6) := interior_subset hx
    rw [(hp_deriv x).deriv]
    have hcos_ge : Real.cos (Real.pi / 6) ≤ Real.cos x :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hx'.1, by linarith [hx'.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx'.2
    rw [Real.cos_pi_div_six] at hcos_ge
    have hsq : (3 / 4 : ℝ) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [hcos_ge, Real.sqrt_nonneg 3]
  have hp0 : p 0 = 0 := by simp [p]
  have hpt : 0 ≤ p t := by
    rw [← hp0]
    exact hp_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht0, ht1⟩ ht0
  dsimp [p] at hpt; linarith

private lemma gainL_ident_on_Ico {s r : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (hr0 : 1 / 2 ≤ r) (hr1 : r < 1 / 2 + s) :
    let a := r ^ 2 + 1 / 4 - s ^ 2
    let b := r ^ 2 + s ^ 2 - 1 / 4
    let c := Real.sqrt (r ^ 2 - a ^ 2)
    0 < a ∧ 0 < b ∧ 0 < r ^ 2 - a ^ 2 ∧ 0 < c ∧
    0 < Real.arctan (c / b) ∧
    movingFrac s r = Real.arctan (c / b) / Real.pi ∧
    diskOverlap (1 / 2) s r = s ^ 2 * Real.arctan (c / b) + Real.arctan (c / a) / 4 - c / 2 ∧
    diskOverlap (1 / 2) s r = (Real.pi * s ^ 2 - gainL s r) * movingFrac s r := by
  intro a b c
  have hr_pos : 0 < r := by linarith
  have ha_pos : 0 < a := by dsimp [a]; nlinarith
  have hb_pos : 0 < b := by dsimp [b]; nlinarith
  have hq_fac : r ^ 2 - a ^ 2 = (r + s - 1 / 2) * (1 / 2 + s - r) * (r + 1 / 2 - s) * (r + 1 / 2 + s) := by
    dsimp [a]; ring
  have hq_pos : 0 < r ^ 2 - a ^ 2 := by
    rw [hq_fac]
    have h1 : 0 < r + s - 1 / 2 := by linarith
    have h2 : 0 < 1 / 2 + s - r := by linarith
    have h3 : 0 < r + 1 / 2 - s := by linarith
    have h4 : 0 < r + 1 / 2 + s := by linarith
    positivity
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hq_pos
  have hc_sq : c ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt hq_pos.le
  have hbc_sq : b ^ 2 + c ^ 2 = (2 * r * s) ^ 2 := by rw [hc_sq]; dsimp [a, b]; ring
  have hα_pos : 0 < Real.arctan (c / a) := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono (div_pos hc_pos ha_pos)
  have hβ_pos : 0 < Real.arctan (c / b) := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono (div_pos hc_pos hb_pos)
  have hα_arccos : Real.arccos (a / r) = Real.arctan (c / a) := by
    have hcos : Real.cos (Real.arctan (c / a)) = a / r := by
      rw [Real.cos_arctan, div_pow]
      have h1 : 1 + c ^ 2 / a ^ 2 = r ^ 2 / a ^ 2 := by
        field_simp [ha_pos.ne']; linarith [hc_sq]
      rw [h1, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr_pos.le, Real.sqrt_sq ha_pos.le]
      field_simp [ha_pos.ne', hr_pos.ne']
    rw [← hcos, Real.arccos_cos hα_pos.le (le_trans (Real.arctan_lt_pi_div_two _).le (by linarith [Real.pi_pos]))]
  have hβ_arccos : Real.arccos (b / (2 * r * s)) = Real.arctan (c / b) := by
    have hcos : Real.cos (Real.arctan (c / b)) = b / (2 * r * s) := by
      rw [Real.cos_arctan, div_pow]
      have h1 : 1 + c ^ 2 / b ^ 2 = (2 * r * s) ^ 2 / b ^ 2 := by
        field_simp [hb_pos.ne']; linarith [hbc_sq]
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * r * s), Real.sqrt_sq hb_pos.le]
      field_simp [hb_pos.ne', hr_pos.ne', hs0.ne']
    rw [← hcos, Real.arccos_cos hβ_pos.le (le_trans (Real.arctan_lt_pi_div_two _).le (by linarith [Real.pi_pos]))]
  have hmov : movingFrac s r = Real.arctan (c / b) / Real.pi := by
    unfold movingFrac
    have hc1 : ¬ (s ≤ 0 ∨ r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s) := by
      push Not; exact ⟨hs0, by linarith, hr1, by linarith⟩
    have hc2 : ¬ (r + s < 1 / 2 ∨ r + s = 1 / 2 ∧ 0 < r) := by
      push Not; exact ⟨by linarith, fun _ => by linarith⟩
    rw [ite_eq_right hc1, ite_eq_right hc2]
    change Real.arccos (b / (2 * r * s)) / Real.pi = _
    rw [hβ_arccos]
  have hdisk : diskOverlap (1 / 2) s r = s ^ 2 * Real.arctan (c / b) + Real.arctan (c / a) / 4 - c / 2 := by
    unfold diskOverlap
    have hc1 : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ s ≤ 0 ∨ 1 / 2 + s ≤ r) := by
      push Not; exact ⟨by norm_num, hs0, hr1⟩
    have hc2 : ¬ (r ≤ |(1 / 2 : ℝ) - s|) := by
      rw [abs_of_nonneg (by linarith)]; linarith
    rw [ite_eq_right hc1, ite_eq_right hc2]
    dsimp only
    have haO : (r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r) / (1 / 2) = a / r := by
      dsimp [a]; field_simp [hr_pos.ne']; ring
    have hbO : (r ^ 2 + s ^ 2 - (1 / 2 : ℝ) ^ 2) / (2 * r) / s = b / (2 * r * s) := by
      dsimp [b]; field_simp [hr_pos.ne', hs0.ne']; ring
    have hcO : Real.sqrt ((1 / 2 : ℝ) ^ 2 - ((r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r)) ^ 2) = c / (2 * r) := by
      have h1 : (1 / 2 : ℝ) ^ 2 - ((r ^ 2 + (1 / 2 : ℝ) ^ 2 - s ^ 2) / (2 * r)) ^ 2 = (r ^ 2 - a ^ 2) / (2 * r) ^ 2 := by
        dsimp [a]; field_simp [hr_pos.ne']; ring
      rw [h1, Real.sqrt_div hq_pos.le, Real.sqrt_sq (by positivity : 0 ≤ 2 * r)]
    rw [haO, hbO, hcO, hα_arccos, hβ_arccos]
    field_simp [hr_pos.ne']; ring
  have hgain : gainL s r = Real.pi * (2 * c - Real.arctan (c / a)) / (4 * Real.arctan (c / b)) := by
    unfold gainL
    have hc1 : ¬ (s ≤ 0 ∨ r < 1 / 2) := by push Not; exact ⟨hs0, hr0⟩
    have hc2 : ¬ (1 / 2 + s ≤ r) := not_le.mpr hr1
    rw [ite_eq_right hc1, ite_eq_right hc2]
  have hprod : diskOverlap (1 / 2) s r = (Real.pi * s ^ 2 - gainL s r) * movingFrac s r := by
    rw [hdisk, hgain, hmov]
    field_simp [hβ_pos.ne', Real.pi_pos.ne']
    ring
  exact ⟨ha_pos, hb_pos, hq_pos, hc_pos, hβ_pos, hmov, hdisk, hprod⟩

private def gainA (s r : ℝ) : ℝ := r ^ 2 + 1 / 4 - s ^ 2
private def gainB (s r : ℝ) : ℝ := r ^ 2 + s ^ 2 - 1 / 4
private def gainC (s r : ℝ) : ℝ := Real.sqrt (r ^ 2 - (gainA s r) ^ 2)
private def gainAlpha (s r : ℝ) : ℝ := Real.arctan (gainC s r / gainA s r)
private def gainBeta (s r : ℝ) : ℝ := Real.arctan (gainC s r / gainB s r)
private def gainF (s r : ℝ) : ℝ := s ^ 2 * gainBeta s r + gainAlpha s r / 4 - gainC s r / 2
private def gainH (s r : ℝ) : ℝ := gainA s r * gainF s r - (gainC s r) ^ 2 * gainBeta s r
private def gainG (s r : ℝ) : ℝ := gainF s r - (1 - 2 * gainA s r) * gainBeta s r

private lemma gain_derivs {s r : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (hr : r ∈ Set.Ioo (1 / 2) (1 / 2 + s)) :
    HasDerivAt (gainC s) (r * (1 - 2 * gainA s r) / gainC s r) r ∧
    HasDerivAt (gainAlpha s) (-gainB s r / (r * gainC s r)) r ∧
    HasDerivAt (gainBeta s) (-gainA s r / (r * gainC s r)) r ∧
    HasDerivAt (gainF s) (-gainC s r / r) r ∧
    HasDerivAt (gainH s) (2 * r * gainG s r) r ∧
    HasDerivAt (gainG s) (4 * r * gainBeta s r + (gainA s r - (gainA s r) ^ 2 - r ^ 2) / (r * gainC s r)) r := by
  obtain ⟨ha_pos, hb_pos, hq_pos, hc_pos, _, _, _, _⟩ :=
    gainL_ident_on_Ico hs0 hs1 hr.1.le hr.2
  change 0 < gainA s r at ha_pos
  change 0 < gainB s r at hb_pos
  change 0 < r ^ 2 - (gainA s r) ^ 2 at hq_pos
  change 0 < gainC s r at hc_pos
  have hr_pos : 0 < r := by linarith [hr.1]
  have hc_sq : (gainC s r) ^ 2 = r ^ 2 - (gainA s r) ^ 2 := Real.sq_sqrt hq_pos.le
  have hbc_sq : (gainB s r) ^ 2 + (gainC s r) ^ 2 = (2 * r * s) ^ 2 := by
    rw [hc_sq]; simp [gainA, gainB]; ring
  have hd_a : HasDerivAt (gainA s) (2 * r) r := by
    have h1 := ((hasDerivAt_pow 2 r).add_const (1 / 4 : ℝ)).sub_const (s ^ 2)
    have h2 : (fun x : ℝ => x ^ 2 + 1 / 4 - s ^ 2) = gainA s := rfl
    rw [h2] at h1; simpa using h1
  have hd_b : HasDerivAt (gainB s) (2 * r) r := by
    have h1 := ((hasDerivAt_pow 2 r).add_const (s ^ 2)).sub_const (1 / 4 : ℝ)
    have h2 : (fun x : ℝ => x ^ 2 + s ^ 2 - 1 / 4) = gainB s := rfl
    rw [h2] at h1; simpa using h1
  have hd_q : HasDerivAt (fun x => x ^ 2 - (gainA s x) ^ 2) (2 * r * (1 - 2 * gainA s r)) r := by
    have h1 := (hasDerivAt_pow 2 r).sub (hd_a.pow 2)
    convert h1 using 1; ring
  have hd_c : HasDerivAt (gainC s) (r * (1 - 2 * gainA s r) / gainC s r) r := by
    have hrp := hd_q.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hq_pos.ne')
    have hfn : (fun x : ℝ => (x ^ 2 - (gainA s x) ^ 2) ^ (1 / 2 : ℝ)) = gainC s :=
      funext fun x => (Real.sqrt_eq_rpow _).symm
    rw [hfn] at hrp
    convert hrp using 1
    have hneg : (r ^ 2 - (gainA s r) ^ 2) ^ ((1 / 2 : ℝ) - 1) = (gainC s r)⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hq_pos.le, ← Real.sqrt_eq_rpow]; rfl
    rw [hneg]; ring
  have hd_α : HasDerivAt (gainAlpha s) (-gainB s r / (r * gainC s r)) r := by
    have hd_div := hd_c.div hd_a ha_pos.ne'
    have hd_at : HasDerivAt (gainAlpha s) _ r := (Real.hasDerivAt_arctan (gainC s r / gainA s r)).comp r hd_div
    convert hd_at using 1
    have h1 : 1 + (gainC s r / gainA s r) ^ 2 = r ^ 2 / (gainA s r) ^ 2 := by
      rw [div_pow]; field_simp [ha_pos.ne']; linarith [hc_sq]
    rw [h1]
    have hab : gainA s r - 2 * r ^ 2 = -gainB s r := by simp [gainA, gainB]; ring
    field_simp [ha_pos.ne', hc_pos.ne', hr_pos.ne']
    nlinarith [hc_sq, hab]
  have hd_β : HasDerivAt (gainBeta s) (-gainA s r / (r * gainC s r)) r := by
    have hd_div := hd_c.div hd_b hb_pos.ne'
    have hd_at : HasDerivAt (gainBeta s) _ r := (Real.hasDerivAt_arctan (gainC s r / gainB s r)).comp r hd_div
    convert hd_at using 1
    have h1 : 1 + (gainC s r / gainB s r) ^ 2 = (2 * r * s) ^ 2 / (gainB s r) ^ 2 := by
      rw [div_pow]; field_simp [hb_pos.ne']; linarith [hbc_sq]
    rw [h1]
    have halg : (1 - 2 * gainA s r) * gainB s r - 2 * (gainC s r) ^ 2 = -4 * s ^ 2 * gainA s r := by
      rw [hc_sq]; simp [gainA, gainB]; ring
    field_simp [hb_pos.ne', hc_pos.ne', hr_pos.ne', hs0.ne']
    nlinarith [halg]
  have hd_F : HasDerivAt (gainF s) (-gainC s r / r) r := by
    have h1 : HasDerivAt (gainF s) _ r := ((hd_β.const_mul (s ^ 2)).add (hd_α.div_const 4)).sub (hd_c.div_const 2)
    convert h1 using 1
    have halg : -4 * s ^ 2 * gainA s r - gainB s r - 2 * r ^ 2 * (1 - 2 * gainA s r) = -4 * (gainC s r) ^ 2 := by
      rw [hc_sq]; simp [gainA, gainB]; ring
    field_simp [hr_pos.ne', hc_pos.ne']
    nlinarith [halg]
  have hd_h : HasDerivAt (gainH s) (2 * r * gainG s r) r := by
    have hd_c2 : HasDerivAt (fun x => (gainC s x) ^ 2) (2 * r * (1 - 2 * gainA s r)) r := by
      have h1 := hd_c.pow 2
      convert h1 using 1; field_simp [hc_pos.ne']; ring
    have h1 : HasDerivAt (gainH s) _ r := (hd_a.mul hd_F).sub (hd_c2.mul hd_β)
    convert h1 using 1
    simp only [gainG]; field_simp [hr_pos.ne', hc_pos.ne']; ring
  have hd_g : HasDerivAt (gainG s) (4 * r * gainBeta s r + (gainA s r - (gainA s r) ^ 2 - r ^ 2) / (r * gainC s r)) r := by
    have hd_12a : HasDerivAt (fun x => 1 - 2 * gainA s x) (-4 * r) r := by
      have := (hasDerivAt_const r (1 : ℝ)).sub (hd_a.const_mul 2)
      convert this using 1; ring
    have h1 : HasDerivAt (gainG s) _ r := hd_F.sub (hd_12a.mul hd_β)
    convert h1 using 1
    field_simp [hr_pos.ne', hc_pos.ne']
    nlinarith [hc_sq]
  exact ⟨hd_c, hd_α, hd_β, hd_F, hd_h, hd_g⟩

private lemma gainH_left_nonpos {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    gainH s (1 / 2) ≤ 0 := by
  set t : ℝ := Real.arcsin s with ht_def
  have ht_pos : 0 < t := Real.arcsin_pos.mpr hs0
  have ht_le : t ≤ Real.pi / 6 := by
    have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [ht_def, ← hhalf]; exact Real.arcsin_le_arcsin hs1
  have hsin_t : Real.sin t = s := Real.sin_arcsin (by linarith) (by linarith)
  have hcos_t : Real.cos t = Real.sqrt (1 - s ^ 2) := by rw [ht_def, Real.cos_arcsin]
  have ha0 : gainA s (1 / 2) = Real.cos (2 * t) / 2 := by
    simp only [gainA]
    have hcs : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']; ring
    rw [hcs, hsin_t]; ring
  have hb0 : gainB s (1 / 2) = Real.sin t ^ 2 := by simp only [gainB, ← hsin_t]; ring
  have hc0 : gainC s (1 / 2) = Real.sin (2 * t) / 2 := by
    simp only [gainC, gainA]
    have h1 : (1 / 2 : ℝ) ^ 2 - ((1 / 2 : ℝ) ^ 2 + 1 / 4 - s ^ 2) ^ 2 = (s * Real.sqrt (1 - s ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
    rw [h1, Real.sqrt_sq (by positivity), ← hcos_t, ← hsin_t, Real.sin_two_mul]; ring
  have hα0 : gainAlpha s (1 / 2) = 2 * t := by
    simp only [gainAlpha]; rw [hc0, ha0]
    have hdiv : Real.sin (2 * t) / 2 / (Real.cos (2 * t) / 2) = Real.tan (2 * t) := by
      rw [Real.tan_eq_sin_div_cos]; ring
    rw [hdiv, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hβ0 : gainBeta s (1 / 2) = Real.pi / 2 - t := by
    simp only [gainBeta]; rw [hc0, hb0]
    have hdiv : Real.sin (2 * t) / 2 / Real.sin t ^ 2 = Real.tan (Real.pi / 2 - t) := by
      rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      have hsne : Real.sin t ≠ 0 := by rw [hsin_t]; exact hs0.ne'
      field_simp [hsne]
    rw [hdiv, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have hh_eq : 4 * gainH s (1 / 2) = Real.cos (2 * t) * (2 * t - Real.sin (2 * t)) / 2 -
      Real.sin t ^ 2 * (Real.pi - 2 * t) := by
    simp only [gainH, gainF]
    rw [ha0, hc0, hα0, hβ0, ← hsin_t]
    have hcs : Real.cos (2 * t) = 1 - 2 * Real.sin t ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']; ring
    have hss : Real.sin (2 * t) ^ 2 = 4 * Real.sin t ^ 2 * (1 - Real.sin t ^ 2) := by
      rw [Real.sin_two_mul, mul_pow, mul_pow, Real.cos_sq']; ring
    linear_combination (2 * Real.sin t ^ 2 * (Real.pi / 2 - t)) * hcs - (Real.pi / 2 - t) * hss
  have h1 : 2 * t - Real.sin (2 * t) ≤ 2 * t ^ 2 := by
    have := sin_sub_le_half_sq (u := 2 * t) (by linarith); linarith
  have h2 : 0 ≤ 2 * t - Real.sin (2 * t) := by linarith [Real.sin_le (by linarith : 0 ≤ 2 * t)]
  have h3 : Real.cos (2 * t) * (2 * t - Real.sin (2 * t)) ≤ 2 * t ^ 2 := by
    nlinarith [Real.cos_le_one (2 * t), h1, h2]
  have h4 : 3 / 4 * t ≤ Real.sin t := three_fourths_mul_le_sin ht_pos.le ht_le
  have h5 : (9 / 16 : ℝ) * t ^ 2 ≤ Real.sin t ^ 2 := by nlinarith [h4, ht_pos]
  have hpi_lb : 2 ≤ Real.pi - 2 * t := by linarith [Real.pi_gt_three, ht_le]
  have h6 : (9 / 8 : ℝ) * t ^ 2 ≤ Real.sin t ^ 2 * (Real.pi - 2 * t) := by
    nlinarith [h5, hpi_lb, sq_nonneg (Real.sin t)]
  linarith [hh_eq, h3, h6, sq_nonneg t]

set_option maxHeartbeats 600000 in
private lemma gainH_nonpos_on_Icc {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    ∀ r ∈ Set.Icc (1 / 2) (1 / 2 + s), gainH s r ≤ 0 := by
  have ha_pos_Icc : ∀ r ∈ Set.Icc (1 / 2) (1 / 2 + s), 0 < gainA s r := fun r hr => by
    simp only [gainA]; nlinarith [hr.1, hs1]
  have hb_pos_Icc : ∀ r ∈ Set.Icc (1 / 2) (1 / 2 + s), 0 < gainB s r := fun r hr => by
    simp only [gainB]; nlinarith [hr.1, hs0]
  have hc_cont : Continuous (gainC s) := by unfold gainC gainA; fun_prop
  have hα_cont : ContinuousOn (gainAlpha s) (Set.Icc (1 / 2) (1 / 2 + s)) :=
    Real.continuous_arctan.comp_continuousOn
      (hc_cont.continuousOn.div (by unfold gainA; fun_prop) fun r hr => (ha_pos_Icc r hr).ne')
  have hβ_cont : ContinuousOn (gainBeta s) (Set.Icc (1 / 2) (1 / 2 + s)) :=
    Real.continuous_arctan.comp_continuousOn
      (hc_cont.continuousOn.div (by unfold gainB; fun_prop) fun r hr => (hb_pos_Icc r hr).ne')
  have hF_cont : ContinuousOn (gainF s) (Set.Icc (1 / 2) (1 / 2 + s)) :=
    ((continuousOn_const.mul hβ_cont).add (hα_cont.div_const 4)).sub (hc_cont.continuousOn.div_const 2)
  have hh_cont : ContinuousOn (gainH s) (Set.Icc (1 / 2) (1 / 2 + s)) :=
    ((by unfold gainA; fun_prop : Continuous (gainA s)).continuousOn.mul hF_cont).sub
      ((hc_cont.continuousOn.pow 2).mul hβ_cont)
  have hg_cont : ContinuousOn (gainG s) (Set.Icc (1 / 2) (1 / 2 + s)) :=
    hF_cont.sub ((by unfold gainA; fun_prop : Continuous fun r => 1 - 2 * gainA s r).continuousOn.mul hβ_cont)
  have hc_right : gainC s (1 / 2 + s) = 0 := by
    simp only [gainC, gainA]
    rw [show (1 / 2 + s) ^ 2 - ((1 / 2 + s) ^ 2 + 1 / 4 - s ^ 2) ^ 2 = 0 by ring, Real.sqrt_zero]
  have hF_right : gainF s (1 / 2 + s) = 0 := by
    simp only [gainF, gainAlpha, gainBeta]; rw [hc_right]; simp
  have hh_right : gainH s (1 / 2 + s) = 0 := by
    simp only [gainH]; rw [hF_right, hc_right]; ring
  have hh_left : gainH s (1 / 2) ≤ 0 := gainH_left_nonpos hs0 hs1
  have hF_pos_Ioo : ∀ r ∈ Set.Ioo (1 / 2) (1 / 2 + s), 0 < gainF s r := by
    intro r hr
    have hanti : StrictAntiOn (gainF s) (Set.Icc r (1 / 2 + s)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc r (1 / 2 + s))
        (hF_cont.mono (Set.Icc_subset_Icc_left hr.1.le)) ?_
      intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Set.Ioo (1 / 2) (1 / 2 + s) := ⟨lt_trans hr.1 hx.1, hx.2⟩
      obtain ⟨_, _, _, hc_pos, _, _, _, _⟩ := gainL_ident_on_Ico hs0 hs1 hx'.1.le hx'.2
      rw [(gain_derivs hs0 hs1 hx').2.2.2.1.deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) (by linarith [hx'.1])
    rw [← hF_right]
    exact hanti ⟨le_rfl, hr.2.le⟩ ⟨hr.2.le, le_rfl⟩ hr.2
  by_contra hnot
  push Not at hnot
  obtain ⟨r₀, hr₀_mem, hr₀_pos⟩ := hnot
  obtain ⟨r_max, hr_max_mem, hr_max⟩ :=
    (isCompact_Icc (a := 1 / 2) (b := 1 / 2 + s)).exists_isMaxOn ⟨r₀, hr₀_mem⟩ hh_cont
  have hr_max_pos : 0 < gainH s r_max := lt_of_lt_of_le hr₀_pos (hr_max hr₀_mem)
  have hr_max_ioo : r_max ∈ Set.Ioo (1 / 2) (1 / 2 + s) :=
    ⟨lt_of_le_of_ne hr_max_mem.1 fun heq => by rw [← heq] at hr_max_pos; linarith [hh_left],
     lt_of_le_of_ne hr_max_mem.2 fun heq => by rw [heq] at hr_max_pos; linarith [hh_right]⟩
  have hloc : IsLocalMax (gainH s) r_max :=
    hr_max.isLocalMax (Icc_mem_nhds hr_max_ioo.1 hr_max_ioo.2)
  have hderiv0 : 2 * r_max * gainG s r_max = 0 :=
    hloc.hasDerivAt_eq_zero (gain_derivs hs0 hs1 hr_max_ioo).2.2.2.2.1
  have hg0 : gainG s r_max = 0 := (mul_eq_zero.mp hderiv0).resolve_left (by linarith [hr_max_ioo.1])
  obtain ⟨_, _, _, _, hβ_pos, _, _, _⟩ := gainL_ident_on_Ico hs0 hs1 hr_max_ioo.1.le hr_max_ioo.2
  change 0 < gainBeta s r_max at hβ_pos
  have ha_lt : gainA s r_max < 1 / 2 := by
    have hFm := hF_pos_Ioo r_max hr_max_ioo
    simp only [gainG] at hg0; nlinarith only [hFm, hβ_pos, hg0]
  have hcont_a : ContinuousAt (gainA s) r_max := (by unfold gainA; fun_prop : Continuous (gainA s)).continuousAt
  have hnhds : {x : ℝ | gainA s x < 1 / 2} ∈ 𝓝 r_max := hcont_a.preimage_mem_nhds (Iio_mem_nhds ha_lt)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  set r₁ : ℝ := r_max + min (δ / 2) ((1 / 2 + s - r_max) / 2)
  have hr1_gt : r_max < r₁ := by
    dsimp [r₁]; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hr_max_ioo.2))]
  have hr1_lt : r₁ < 1 / 2 + s := by
    dsimp [r₁]; linarith [min_le_right (δ / 2) ((1 / 2 + s - r_max) / 2)]
  have ha_lt_on : ∀ x ∈ Set.Icc r_max r₁, gainA s x < 1 / 2 := fun x hx => by
    have hdist : dist x r_max < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hle : r₁ - r_max ≤ δ / 2 := by dsimp [r₁]; linarith [min_le_left (δ / 2) ((1 / 2 + s - r_max) / 2)]
      linarith [hx.2, hδ_pos]
    exact hδ_sub hdist
  have hg_strict : StrictMonoOn (gainG s) (Set.Icc r_max r₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r_max r₁)
      (hg_cont.mono (Set.Icc_subset_Icc hr_max_ioo.1.le hr1_lt.le)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Set.Ioo (1 / 2) (1 / 2 + s) := ⟨lt_trans hr_max_ioo.1 hx.1, lt_trans hx.2 hr1_lt⟩
    obtain ⟨ha_x, hb_x, hq_x, hc_x, hβ_x, _, _, _⟩ := gainL_ident_on_Ico hs0 hs1 hx'.1.le hx'.2
    change 0 < gainA s x at ha_x
    change 0 < gainB s x at hb_x
    change 0 < x ^ 2 - (gainA s x) ^ 2 at hq_x
    change 0 < gainC s x at hc_x
    change 0 < gainBeta s x at hβ_x
    have hax_lt : gainA s x < 1 / 2 := ha_lt_on x ⟨hx.1.le, hx.2.le⟩
    have hx_pos : 0 < x := by linarith [hx'.1]
    have hc_sq : (gainC s x) ^ 2 = x ^ 2 - (gainA s x) ^ 2 := Real.sq_sqrt hq_x.le
    have hbc_sq : (gainB s x) ^ 2 + (gainC s x) ^ 2 = (2 * x * s) ^ 2 := by
      rw [hc_sq]; simp [gainA, gainB]; ring
    have hsin_β : Real.sin (gainBeta s x) = gainC s x / (2 * x * s) := by
      simp only [gainBeta]; rw [Real.sin_arctan, div_pow]
      have h1 : 1 + (gainC s x) ^ 2 / (gainB s x) ^ 2 = (2 * x * s) ^ 2 / (gainB s x) ^ 2 := by
        field_simp [hb_x.ne']; linarith [hbc_sq]
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * x * s), Real.sqrt_sq hb_x.le]
      field_simp [hb_x.ne', hx_pos.ne', hs0.ne']
    have hβ_lb : gainC s x / (2 * x * s) ≤ gainBeta s x := by rw [← hsin_β]; exact Real.sin_le hβ_x.le
    rw [(gain_derivs hs0 hs1 hx').2.2.2.2.2.deriv]
    have hnum_pos : 0 < 4 * x ^ 2 * gainC s x * gainBeta s x + (gainA s x - (gainA s x) ^ 2 - x ^ 2) := by
      have h1 : (2 * x / s) * (gainC s x) ^ 2 ≤ 4 * x ^ 2 * gainC s x * gainBeta s x := by
        have := mul_le_mul_of_nonneg_left hβ_lb (by positivity : 0 ≤ 4 * x ^ 2 * gainC s x)
        refine le_trans (le_of_eq ?_) this
        field_simp [hx_pos.ne', hs0.ne']; ring
      have h2 : 2 ≤ 2 * x / s := by rw [le_div_iff₀ hs0]; nlinarith [hx'.1, hs1]
      have h3 : 2 * (gainC s x) ^ 2 ≤ (2 * x / s) * (gainC s x) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have h4 : 0 < (1 / 2 - gainA s x) * (3 * gainA s x + 1 / 2) := by nlinarith only [ha_x, hax_lt]
      have hx_sq_ge : 1 / 4 ≤ x ^ 2 := by nlinarith only [hx'.1]
      nlinarith only [h1, h3, hc_sq, h4, hx_sq_ge]
    have hrew : 4 * x * gainBeta s x + (gainA s x - (gainA s x) ^ 2 - x ^ 2) / (x * gainC s x) =
        (4 * x ^ 2 * gainC s x * gainBeta s x + (gainA s x - (gainA s x) ^ 2 - x ^ 2)) / (x * gainC s x) := by
      field_simp [hx_pos.ne', hc_x.ne']
    rw [hrew]
    exact div_pos hnum_pos (mul_pos hx_pos hc_x)
  have hh_strict : StrictMonoOn (gainH s) (Set.Icc r_max r₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r_max r₁)
      (hh_cont.mono (Set.Icc_subset_Icc hr_max_ioo.1.le hr1_lt.le)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Set.Ioo (1 / 2) (1 / 2 + s) := ⟨lt_trans hr_max_ioo.1 hx.1, lt_trans hx.2 hr1_lt⟩
    rw [(gain_derivs hs0 hs1 hx').2.2.2.2.1.deriv]
    have hgx_pos : 0 < gainG s x := by
      rw [← hg0]; exact hg_strict ⟨le_rfl, hr1_gt.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hx_pos : 0 < x := by linarith [hx'.1]
    positivity
  have hgt := hh_strict ⟨le_rfl, hr1_gt.le⟩ ⟨hr1_gt.le, le_rfl⟩ hr1_gt
  have hle : gainH s r₁ ≤ gainH s r_max := hr_max ⟨le_trans hr_max_ioo.1.le hr1_gt.le, hr1_lt.le⟩
  exact not_lt_of_ge hle hgt

private lemma gainL_monoOn {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    MonotoneOn (gainL s) (Set.Ico (1 / 2) (1 / 2 + s)) := by
  have ha_pos_Icc : ∀ r ∈ Set.Icc (1 / 2) (1 / 2 + s), 0 < gainA s r := fun r hr => by
    simp only [gainA]; nlinarith [hr.1, hs1]
  have hb_pos_Icc : ∀ r ∈ Set.Icc (1 / 2) (1 / 2 + s), 0 < gainB s r := fun r hr => by
    simp only [gainB]; nlinarith [hr.1, hs0]
  have hc_cont : Continuous (gainC s) := by unfold gainC gainA; fun_prop
  have hα_cont : ContinuousOn (gainAlpha s) (Set.Icc (1 / 2) (1 / 2 + s)) :=
    Real.continuous_arctan.comp_continuousOn
      (hc_cont.continuousOn.div (by unfold gainA; fun_prop) fun r hr => (ha_pos_Icc r hr).ne')
  have hβ_cont : ContinuousOn (gainBeta s) (Set.Icc (1 / 2) (1 / 2 + s)) :=
    Real.continuous_arctan.comp_continuousOn
      (hc_cont.continuousOn.div (by unfold gainB; fun_prop) fun r hr => (hb_pos_Icc r hr).ne')
  have hF_cont : ContinuousOn (gainF s) (Set.Icc (1 / 2) (1 / 2 + s)) :=
    ((continuousOn_const.mul hβ_cont).add (hα_cont.div_const 4)).sub (hc_cont.continuousOn.div_const 2)
  have hh_nonpos := gainH_nonpos_on_Icc hs0 hs1
  intro r₁ hr₁ r₂ hr₂ hr12
  have hanti : AntitoneOn (fun r => gainF s r / gainBeta s r) (Set.Icc (1 / 2) r₂) := by
    have hβ_pos_Icc : ∀ r ∈ Set.Icc (1 / 2) r₂, 0 < gainBeta s r := fun r hr =>
      (gainL_ident_on_Ico hs0 hs1 hr.1 (lt_of_le_of_lt hr.2 hr₂.2)).2.2.2.2.1
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) r₂)
      ((hF_cont.mono (Set.Icc_subset_Icc_right hr₂.2.le)).div
        (hβ_cont.mono (Set.Icc_subset_Icc_right hr₂.2.le)) fun r hr => (hβ_pos_Icc r hr).ne')
      ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      have hr' : r ∈ Set.Ioo (1 / 2) (1 / 2 + s) := ⟨hr.1, lt_trans hr.2 hr₂.2⟩
      exact ((gain_derivs hs0 hs1 hr').2.2.2.1.div (gain_derivs hs0 hs1 hr').2.2.1
        (hβ_pos_Icc r ⟨hr.1.le, hr.2.le⟩).ne').differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hr' : r ∈ Set.Ioo (1 / 2) (1 / 2 + s) := ⟨hr.1, lt_trans hr.2 hr₂.2⟩
      obtain ⟨_, _, _, hc_r, hβ_r, _, _, _⟩ := gainL_ident_on_Ico hs0 hs1 hr'.1.le hr'.2
      change 0 < gainC s r at hc_r
      change 0 < gainBeta s r at hβ_r
      have hr_pos : 0 < r := by linarith [hr'.1]
      have hd_q : HasDerivAt (fun x => gainF s x / gainBeta s x)
          (gainH s r / (r * gainC s r * (gainBeta s r) ^ 2)) r := by
        have h1 := (gain_derivs hs0 hs1 hr').2.2.2.1.div (gain_derivs hs0 hs1 hr').2.2.1 hβ_r.ne'
        convert h1 using 1
        simp only [gainH]; field_simp [hr_pos.ne', hc_r.ne', hβ_r.ne']; ring
      rw [hd_q.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hh_nonpos r ⟨hr'.1.le, hr'.2.le⟩) (by positivity)
  have h1_eq : gainL s r₁ = Real.pi * s ^ 2 - Real.pi * (gainF s r₁ / gainBeta s r₁) := by
    obtain ⟨_, _, _, _, hβ1, hmov1, hdisk1, hprod1⟩ := gainL_ident_on_Ico hs0 hs1 hr₁.1 hr₁.2
    have hF1 : gainF s r₁ = (Real.pi * s ^ 2 - gainL s r₁) * (gainBeta s r₁ / Real.pi) :=
      hdisk1.symm.trans (hprod1.trans (by rw [hmov1]; rfl))
    change 0 < gainBeta s r₁ at hβ1
    field_simp [hβ1.ne', Real.pi_pos.ne'] at hF1 ⊢
    linarith
  have h2_eq : gainL s r₂ = Real.pi * s ^ 2 - Real.pi * (gainF s r₂ / gainBeta s r₂) := by
    obtain ⟨_, _, _, _, hβ2, hmov2, hdisk2, hprod2⟩ := gainL_ident_on_Ico hs0 hs1 hr₂.1 hr₂.2
    have hF2 : gainF s r₂ = (Real.pi * s ^ 2 - gainL s r₂) * (gainBeta s r₂ / Real.pi) :=
      hdisk2.symm.trans (hprod2.trans (by rw [hmov2]; rfl))
    change 0 < gainBeta s r₂ at hβ2
    field_simp [hβ2.ne', Real.pi_pos.ne'] at hF2 ⊢
    linarith
  have hle_q := hanti ⟨hr₁.1, hr12⟩ ⟨hr₂.1, le_rfl⟩ hr12
  rw [h1_eq, h2_eq]
  nlinarith [hle_q, Real.pi_pos]

private lemma diskOverlap_integral_le_pi_sq {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hbessel : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1)
    {s : ℝ} (hs : 0 < s) :
    (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η) ≤ Real.pi * s ^ 2 := by
  have hvol_s : volume (Metric.ball (0 : E2) s) = ENNReal.ofReal (Real.pi * s ^ 2) := by
    rw [EuclideanSpace.volume_ball, Fintype.card_fin]
    have hG2 : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
    rw [hG2, div_one, Real.sq_sqrt Real.pi_pos.le,
      ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hs.le, mul_comm]
  have hint := SpectralTools.integrable_diskOverlap (s := 1 / 2) (t := s) η
  have hlint_eq : ∫⁻ ξ : E2, ENNReal.ofReal (diskOverlap (1 / 2) s ‖ξ‖) ∂η =
      ENNReal.ofReal (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η) :=
    (ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ξ => SpectralTools.diskOverlap_nonneg _ _ _)).symm
  have hpt : ∀ ξ : E2, ENNReal.ofReal (diskOverlap (1 / 2) s ‖ξ‖) =
      ∫⁻ u : E2, (Metric.ball (0 : E2) s).indicator
        (fun u => (Metric.ball u (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) ξ) u ∂volume := fun ξ => by
    rw [SpectralTools.diskOverlap_comm, ← SpectralTools.volume_ball_inter_ball_eq_diskOverlap hs (by norm_num) ξ,
      Measure.real_def, ENNReal.ofReal_toReal (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_ball_lt_top).ne]
    have hrew : (fun u : E2 => (Metric.ball (0 : E2) s).indicator
        (fun u => (Metric.ball u (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) ξ) u) =
        (Metric.ball (0 : E2) s ∩ Metric.ball ξ (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext u
      by_cases h1 : u ∈ Metric.ball (0 : E2) s
      · by_cases h2 : ξ ∈ Metric.ball u (1 / 2)
        · have h2' : u ∈ Metric.ball ξ (1 / 2) := by rwa [Metric.mem_ball, dist_comm, ← Metric.mem_ball] at h2
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (show u ∈ Metric.ball (0 : E2) s ∩ Metric.ball ξ (1 / 2) from ⟨h1, h2'⟩)]
        · have h2' : u ∉ Metric.ball ξ (1 / 2) := fun hm => h2 (by rwa [Metric.mem_ball, dist_comm, ← Metric.mem_ball] at hm)
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (show u ∉ Metric.ball (0 : E2) s ∩ Metric.ball ξ (1 / 2) from fun hm => h2' hm.2)]
      · rw [Set.indicator_of_notMem h1,
          Set.indicator_of_notMem (show u ∉ Metric.ball (0 : E2) s ∩ Metric.ball ξ (1 / 2) from fun hm => h1 hm.1)]
    rw [hrew, lintegral_indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet,
      lintegral_one, Measure.restrict_apply_univ]
  have hmeas_prod : Measurable (fun p : E2 × E2 =>
      (Metric.ball (0 : E2) s).indicator
        (fun u => (Metric.ball u (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) p.1) p.2) := by
    let S : Set (E2 × E2) := {p : E2 × E2 | p.2 ∈ Metric.ball (0 : E2) s ∧ dist p.1 p.2 < 1 / 2}
    have hopen : IsOpen S :=
      (Metric.isOpen_ball.preimage continuous_snd).inter
        (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const)
    have heq : (fun p : E2 × E2 =>
        (Metric.ball (0 : E2) s).indicator
          (fun u => (Metric.ball u (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) p.1) p.2) =
        S.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ⟨ξ, u⟩
      by_cases h1 : u ∈ Metric.ball (0 : E2) s
      · by_cases h2 : dist ξ u < 1 / 2
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Metric.mem_ball.mpr h2),
            Set.indicator_of_mem (show (ξ, u) ∈ S from ⟨h1, h2⟩)]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun hm => h2 (Metric.mem_ball.mp hm)),
            Set.indicator_of_notMem (show (ξ, u) ∉ S from fun hm => h2 hm.2)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show (ξ, u) ∉ S from fun hm => h1 hm.1)]
    rw [heq]; exact measurable_const.indicator hopen.measurableSet
  have hle : ENNReal.ofReal (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η) ≤ ENNReal.ofReal (Real.pi * s ^ 2) := by
    rw [← hlint_eq]
    simp_rw [hpt]
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    calc ∫⁻ u : E2, ∫⁻ ξ : E2, (Metric.ball (0 : E2) s).indicator
            (fun u => (Metric.ball u (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) ξ) u ∂η ∂volume
        = ∫⁻ u : E2, (Metric.ball (0 : E2) s).indicator (fun u => η (Metric.ball u (1 / 2))) u ∂volume := by
            refine lintegral_congr fun u => ?_
            by_cases hu : u ∈ Metric.ball (0 : E2) s
            · simp [hu, lintegral_indicator Metric.isOpen_ball.measurableSet]
            · simp [hu]
      _ ≤ ∫⁻ u : E2, (Metric.ball (0 : E2) s).indicator (fun _ => (1 : ℝ≥0∞)) u ∂volume :=
            lintegral_mono fun u => by
              by_cases hu : u ∈ Metric.ball (0 : E2) s
              · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]; exact hbessel u
              · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      _ = volume (Metric.ball (0 : E2) s) := by
            rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_one, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal (Real.pi * s ^ 2) := hvol_s
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma volume_cos_gt_Ico {lam α₀ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hα0 : 0 ≤ α₀) (hα1 : α₀ < 2 * Real.pi) :
    volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧ lam < Real.cos (θ - α₀)} =
      ENNReal.ofReal (2 * Real.arccos lam) := by
  let P : ℝ → Prop := fun t => lam < Real.cos t
  have hP_meas : MeasurableSet {t : ℝ | P t} :=
    (isOpen_lt continuous_const Real.continuous_cos).measurableSet
  let A₁ : Set ℝ := {θ : ℝ | θ ∈ Set.Ico 0 α₀ ∧ P (θ - α₀)}
  let A₂ : Set ℝ := {θ : ℝ | θ ∈ Set.Ico α₀ (2 * Real.pi) ∧ P (θ - α₀)}
  let B₁ : Set ℝ := {u : ℝ | u ∈ Set.Ico (2 * Real.pi - α₀) (2 * Real.pi) ∧ P u}
  let B₂ : Set ℝ := {u : ℝ | u ∈ Set.Ico 0 (2 * Real.pi - α₀) ∧ P u}
  have hA_eq : {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧ P (θ - α₀)} = A₁ ∪ A₂ := by
    ext θ; simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h0, h2⟩, hP⟩
      rcases lt_or_ge θ α₀ with h | h
      · exact Or.inl ⟨⟨h0, h⟩, hP⟩
      · exact Or.inr ⟨⟨h, h2⟩, hP⟩
    · rintro (⟨⟨h0, h1⟩, hP⟩ | ⟨⟨h1, h2⟩, hP⟩)
      · exact ⟨⟨h0, lt_trans h1 hα1⟩, hP⟩
      · exact ⟨⟨le_trans hα0 h1, h2⟩, hP⟩
  have hA_disj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1.1 h1.1.2
  have hA₂_meas : MeasurableSet A₂ :=
    measurableSet_Ico.inter (hP_meas.preimage (measurable_id.sub measurable_const))
  have hB_eq : {u : ℝ | u ∈ Set.Ico 0 (2 * Real.pi) ∧ P u} = B₂ ∪ B₁ := by
    ext u; simp only [B₁, B₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨h0, h2⟩, hP⟩
      rcases lt_or_ge u (2 * Real.pi - α₀) with h | h
      · exact Or.inl ⟨⟨h0, h⟩, hP⟩
      · exact Or.inr ⟨⟨h, h2⟩, hP⟩
    · rintro (⟨⟨h0, h1⟩, hP⟩ | ⟨⟨h1, h2⟩, hP⟩)
      · exact ⟨⟨h0, by linarith⟩, hP⟩
      · exact ⟨⟨by linarith, h2⟩, hP⟩
  have hB_disj : Disjoint B₂ B₁ := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1.1 h1.1.2
  have hB₁_meas : MeasurableSet B₁ := measurableSet_Ico.inter hP_meas
  have hvol1 : volume A₁ = volume B₁ := by
    have hpre : (fun θ : ℝ => θ + (2 * Real.pi - α₀)) ⁻¹' B₁ = A₁ := by
      ext θ; simp only [Set.mem_preimage, B₁, A₁, Set.mem_ofPred_eq, Set.mem_Ico, P]
      have hcos : Real.cos (θ + (2 * Real.pi - α₀)) = Real.cos (θ - α₀) := by
        rw [show θ + (2 * Real.pi - α₀) = (θ - α₀) + 2 * Real.pi by ring, Real.cos_add_two_pi]
      rw [hcos]; constructor <;> rintro ⟨⟨h1, h2⟩, hP⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hP⟩
    rw [← hpre, measure_preimage_add_right]
  have hvol2 : volume A₂ = volume B₂ := by
    have hpre : (fun θ : ℝ => θ + (-α₀)) ⁻¹' B₂ = A₂ := by
      ext θ; simp only [Set.mem_preimage, B₂, A₂, Set.mem_ofPred_eq, Set.mem_Ico, P]
      rw [show θ + -α₀ = θ - α₀ by ring]
      constructor <;> rintro ⟨⟨h1, h2⟩, hP⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hP⟩
    rw [← hpre, measure_preimage_add_right]
  rw [hA_eq, measure_union hA_disj hA₂_meas, hvol1, hvol2, add_comm, ← measure_union hB_disj hB₁_meas, ← hB_eq]
  set ψ : ℝ := Real.arccos lam with hψ_def
  have hψ_pos : 0 < ψ := Real.arccos_pos.mpr hlam1
  have hψ_lt : ψ < Real.pi / 2 := by
    rw [hψ_def, ← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, hlam1.le⟩ hlam0
  have hcos_ψ : Real.cos ψ = lam := Real.cos_arccos (by linarith) hlam1.le
  have hset : {u : ℝ | u ∈ Set.Ico 0 (2 * Real.pi) ∧ P u} =
      Set.Ico 0 ψ ∪ Set.Ioo (2 * Real.pi - ψ) (2 * Real.pi) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioo, P]
    constructor
    · rintro ⟨⟨hu0, hu2⟩, hlt⟩
      by_cases hu_pi : u ≤ Real.pi
      · left; refine ⟨hu0, ?_⟩
        by_contra hge; push Not at hge
        have hle : Real.cos u ≤ Real.cos ψ :=
          Real.strictAntiOn_cos.antitoneOn ⟨hψ_pos.le, by linarith [hψ_lt, Real.pi_pos]⟩ ⟨hu0, hu_pi⟩ hge
        linarith [hcos_ψ]
      · push Not at hu_pi
        right; refine ⟨?_, hu2⟩
        by_contra hle; push Not at hle
        have h2u : 2 * Real.pi - u ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
        have hge : ψ ≤ 2 * Real.pi - u := by linarith
        have hcos_le : Real.cos (2 * Real.pi - u) ≤ Real.cos ψ :=
          Real.strictAntiOn_cos.antitoneOn ⟨hψ_pos.le, by linarith [hψ_lt, Real.pi_pos]⟩ h2u hge
        rw [Real.cos_two_pi_sub] at hcos_le
        linarith [hcos_ψ]
    · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
      · refine ⟨⟨h0, by linarith [hψ_lt, Real.pi_pos]⟩, ?_⟩
        rw [← hcos_ψ]
        exact Real.strictAntiOn_cos ⟨h0, by linarith [hψ_lt, Real.pi_pos]⟩
          ⟨hψ_pos.le, by linarith [hψ_lt, Real.pi_pos]⟩ h1
      · refine ⟨⟨by linarith [hψ_lt, Real.pi_pos], h2⟩, ?_⟩
        rw [← hcos_ψ, ← Real.cos_two_pi_sub u]
        exact Real.strictAntiOn_cos ⟨by linarith, by linarith [hψ_lt, Real.pi_pos]⟩
          ⟨hψ_pos.le, by linarith [hψ_lt, Real.pi_pos]⟩ (by linarith)
  have hdisj : Disjoint (Set.Ico 0 ψ) (Set.Ioo (2 * Real.pi - ψ) (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1, hψ_lt, Real.pi_pos]
  rw [hset, measure_union hdisj measurableSet_Ioo, Real.volume_Ico, Real.volume_Ioo,
    sub_zero, show 2 * Real.pi - (2 * Real.pi - ψ) = ψ by ring,
    ← ENNReal.ofReal_add hψ_pos.le hψ_pos.le, two_mul]

private lemma measurable_movingFrac_norm {s : ℝ} (hs0 : 0 < s) :
    Measurable (fun ξ : E2 => movingFrac s ‖ξ‖) := by
  have h1 : Measurable (fun r : ℝ => movingFrac s r) := by
    unfold movingFrac
    have hs0' : ¬ s ≤ 0 := not_le.mpr hs0
    simp only [hs0', false_or]
    have hm1 : MeasurableSet {r : ℝ | r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s} :=
      (isOpen_lt continuous_id continuous_const).measurableSet.union
        ((isClosed_le continuous_const continuous_id).measurableSet.union
          (isClosed_le (continuous_id.add continuous_const) continuous_const).measurableSet)
    have hm2 : MeasurableSet {r : ℝ | r + s < 1 / 2 ∨ r + s = 1 / 2 ∧ 0 < r} :=
      (isOpen_lt (continuous_id.add continuous_const) continuous_const).measurableSet.union
        ((isClosed_eq (continuous_id.add continuous_const) continuous_const).measurableSet.inter
          (isOpen_lt continuous_const continuous_id).measurableSet)
    exact Measurable.ite hm1 measurable_const (Measurable.ite hm2 measurable_const (by fun_prop))
  exact h1.comp continuous_norm.measurable

private lemma movingFrac_integral_le_one {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hbessel : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1)
    {s r₀ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hr0 : 1 / 2 ≤ r₀) (hr1 : r₀ < 1 / 2 + s) :
    let A : Set E2 := {ξ : E2 | r₀ ≤ ‖ξ‖ ∧ ‖ξ‖ < 1 / 2 + s}
    (∫ ξ in A, movingFrac s ‖ξ‖ ∂η) ≤ 1 := by
  intro A
  have hA_meas : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hA_fin : η A < ⊤ :=
    lt_of_le_of_lt (measure_mono fun ξ hξ => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2.le)
      (isCompact_closedBall (0 : E2) (1 / 2 + s)).measure_lt_top
  let u : ℝ → E2 := fun θ => WithLp.toLp 2 ![s * Real.cos θ, s * Real.sin θ]
  have hu_cont : Continuous u := by
    have : u = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘ fun θ => ![s * Real.cos θ, s * Real.sin θ] := rfl
    rw [this]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> [exact continuous_const.mul Real.continuous_cos; exact continuous_const.mul Real.continuous_sin]
  have hpt : ∀ ξ ∈ A, ENNReal.ofReal (movingFrac s ‖ξ‖) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ *
        ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
          (Metric.ball (u θ) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂volume := by
    intro ξ hξ
    set r : ℝ := ‖ξ‖ with hr_def
    have hr_lo : 1 / 2 ≤ r := le_trans hr0 hξ.1
    have hr_hi : r < 1 / 2 + s := hξ.2
    have hr_pos : 0 < r := by linarith
    obtain ⟨_, hb_pos, _, _, _, _, _, _⟩ := gainL_ident_on_Ico hs0 hs1 hr_lo hr_hi
    set lam : ℝ := (r ^ 2 + s ^ 2 - 1 / 4) / (2 * r * s) with hlam_def
    have hlam0 : 0 < lam := div_pos hb_pos (by positivity)
    have hlam1 : lam < 1 := by
      rw [hlam_def, div_lt_one (by positivity : 0 < 2 * r * s)]
      have h1 : 0 ≤ r - s := by linarith
      have h2 : r - s < 1 / 2 := by linarith
      nlinarith
    have hmov_eq : movingFrac s r = Real.arccos lam / Real.pi := by
      unfold movingFrac
      have hc1 : ¬ (s ≤ 0 ∨ r < 0 ∨ 1 / 2 + s ≤ r ∨ r + 1 / 2 ≤ s) := by
        push Not; exact ⟨hs0, by linarith, hr_hi, by linarith⟩
      have hc2 : ¬ (r + s < 1 / 2 ∨ r + s = 1 / 2 ∧ 0 < r) := by
        push Not; exact ⟨by linarith, fun _ => by linarith⟩
      rw [ite_eq_right hc1, ite_eq_right hc2]
    let z : ℂ := ⟨ξ 0, ξ 1⟩
    have hz_norm : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply, hr_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [z, Real.norm_eq_abs, sq_abs, sq]
    have hz_ne : z ≠ 0 := fun h => by rw [h, norm_zero] at hz_norm; linarith
    let α : ℝ := Complex.arg z
    let α₀ : ℝ := if 0 ≤ α then α else α + 2 * Real.pi
    have hα0_lo : 0 ≤ α₀ := by
      dsimp [α₀]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg z]
    have hα0_hi : α₀ < 2 * Real.pi := by
      dsimp [α₀]; split_ifs with h
      · linarith [Complex.arg_le_pi z, Real.pi_pos]
      · push Not at h; linarith
    have hcos_α0 : Real.cos α₀ = ξ 0 / r := by
      dsimp [α₀]; split_ifs
      · rw [← hz_norm]; exact Complex.cos_arg hz_ne
      · rw [Real.cos_add_two_pi, ← hz_norm]; exact Complex.cos_arg hz_ne
    have hsin_α0 : Real.sin α₀ = ξ 1 / r := by
      dsimp [α₀]; split_ifs
      · rw [← hz_norm]; exact Complex.sin_arg z
      · rw [Real.sin_add_two_pi, ← hz_norm]; exact Complex.sin_arg z
    have hset_ball : {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧ ξ ∈ Metric.ball (u θ) (1 / 2)} =
        {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧ lam < Real.cos (θ - α₀)} := by
      ext θ; simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
      refine and_congr_right fun _ => ?_
      have hsq : ‖ξ - u θ‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - α₀) := by
        have hξ2 : ξ 0 ^ 2 + ξ 1 ^ 2 = r ^ 2 := by
          rw [hr_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have hcs := Real.cos_sq_add_sin_sq θ
        have hsub := Real.cos_sub θ α₀
        have hx0 : ξ 0 = r * Real.cos α₀ := by rw [hcos_α0]; field_simp [hr_pos.ne']
        have hx1 : ξ 1 = r * Real.sin α₀ := by rw [hsin_α0]; field_simp [hr_pos.ne']
        simp only [u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        rw [hx0, hx1]
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq α₀ + s ^ 2 * hcs + 2 * r * s * hsub
      constructor
      · intro hlt
        have h1 : ‖ξ - u θ‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (ξ - u θ)]
        rw [hsq] at h1
        rw [hlam_def, div_lt_iff₀ (by positivity : 0 < 2 * r * s)]; linarith
      · intro hlt
        rw [hlam_def, div_lt_iff₀ (by positivity : 0 < 2 * r * s)] at hlt
        have h1 : ‖ξ - u θ‖ ^ 2 < 1 / 4 := by linarith
        nlinarith [norm_nonneg (ξ - u θ)]
    have hlint_θ : ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
        (Metric.ball (u θ) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂volume =
        ENNReal.ofReal (2 * Real.arccos lam) := by
      have hrew : ∀ θ : ℝ, (Metric.ball (u θ) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) ξ =
          {t : ℝ | ξ ∈ Metric.ball (u t) (1 / 2)}.indicator (fun _ => (1 : ℝ≥0∞)) θ := fun θ => by
        by_cases hm : ξ ∈ Metric.ball (u θ) (1 / 2)
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show θ ∈ {t : ℝ | ξ ∈ Metric.ball (u t) (1 / 2)} from hm)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (show θ ∉ {t : ℝ | ξ ∈ Metric.ball (u t) (1 / 2)} from hm)]
      simp_rw [hrew]
      have hm_set : MeasurableSet {t : ℝ | ξ ∈ Metric.ball (u t) (1 / 2)} :=
        (isOpen_lt (continuous_const.dist hu_cont) continuous_const).measurableSet
      rw [lintegral_indicator hm_set, lintegral_one, Measure.restrict_restrict hm_set,
        Measure.restrict_apply_univ, Set.inter_comm]
      exact (congrArg volume hset_ball).trans (volume_cos_gt_Ico hlam0 hlam1 hα0_lo hα0_hi)
    rw [hlint_θ, hmov_eq]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [← ENNReal.ofReal_inv_of_pos h2pi_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_pos.ne']
  have hmov_bd : ∀ ξ ∈ A, 0 ≤ movingFrac s ‖ξ‖ ∧ movingFrac s ‖ξ‖ ≤ 1 := fun ξ hξ => by
    obtain ⟨_, _, _, _, hβ_pos, hmov, _, _⟩ := gainL_ident_on_Ico hs0 hs1 (le_trans hr0 hξ.1) hξ.2
    rw [hmov]
    exact ⟨div_nonneg hβ_pos.le Real.pi_pos.le,
      (div_le_one Real.pi_pos).mpr (le_trans (Real.arctan_lt_pi_div_two _).le (by linarith [Real.pi_pos]))⟩
  have hmov_int : IntegrableOn (fun ξ : E2 => movingFrac s ‖ξ‖) A η := by
    refine (integrableOn_const (μ := η) (hs := hA_fin.ne) (C := (1 : ℝ))).mono'
      (measurable_movingFrac_norm hs0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA_meas] with ξ hξ
    rw [Real.norm_of_nonneg (hmov_bd ξ hξ).1]; exact (hmov_bd ξ hξ).2
  have hmeas_prod : Measurable (fun p : E2 × ℝ =>
      (Metric.ball (u p.2) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) p.1) := by
    let S : Set (E2 × ℝ) := {p : E2 × ℝ | dist p.1 (u p.2) < 1 / 2}
    have hopen : IsOpen S := isOpen_lt (continuous_fst.dist (hu_cont.comp continuous_snd)) continuous_const
    have heq : (fun p : E2 × ℝ => (Metric.ball (u p.2) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) p.1) =
        S.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ⟨ξ, θ⟩
      by_cases h : dist ξ (u θ) < 1 / 2
      · rw [Set.indicator_of_mem (Metric.mem_ball.mpr h), Set.indicator_of_mem (show (ξ, θ) ∈ S from h)]
      · rw [Set.indicator_of_notMem (fun hm => h (Metric.mem_ball.mp hm)), Set.indicator_of_notMem h]
    rw [heq]; exact measurable_const.indicator hopen.measurableSet
  have hle : ENNReal.ofReal (∫ ξ in A, movingFrac s ‖ξ‖ ∂η) ≤ ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hmov_int
      (by filter_upwards [ae_restrict_mem hA_meas] with ξ hξ; exact (hmov_bd ξ hξ).1)]
    have hcongr : ∫⁻ ξ in A, ENNReal.ofReal (movingFrac s ‖ξ‖) ∂η =
        ∫⁻ ξ in A, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
            (Metric.ball (u θ) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂volume ∂η :=
      setLIntegral_congr_fun hA_meas fun ξ hξ => hpt ξ hξ
    rw [hcongr, lintegral_const_mul _ (hmeas_prod.lintegral_prod_right' (ν := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)))),
      lintegral_lintegral_swap hmeas_prod.aemeasurable]
    calc (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi),
            ∫⁻ ξ in A, (Metric.ball (u θ) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) ξ ∂η ∂volume
        = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), η (Metric.ball (u θ) (1 / 2) ∩ A) ∂volume := by
            congr 1; refine setLIntegral_congr_fun measurableSet_Ico fun θ _ => ?_
            rw [lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_one,
              Measure.restrict_restrict Metric.isOpen_ball.measurableSet, Measure.restrict_apply_univ]
      _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Set.Ico (0 : ℝ) (2 * Real.pi), (1 : ℝ≥0∞) ∂volume :=
            mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ico fun θ _ =>
              le_trans (measure_mono Set.inter_subset_left) (hbessel (u θ))) bot_le
      _ = ENNReal.ofReal 1 := by
            rw [setLIntegral_one, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
              ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

private lemma diskOverlap_integral_le_sub_gainL {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hbessel : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1)
    {s r₀ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (hgap : η (Metric.ball (0 : E2) r₀) = 0) :
    (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η) ≤ Real.pi * s ^ 2 - max 0 (gainL s r₀) := by
  have hpi := diskOverlap_integral_le_pi_sq hbessel hs0
  have hae_out : ∀ᵐ ξ ∂η, r₀ ≤ ‖ξ‖ := by
    rw [ae_iff]
    have hset : {ξ : E2 | ¬ r₀ ≤ ‖ξ‖} = Metric.ball (0 : E2) r₀ := by
      ext ξ; simp [Metric.mem_ball, dist_zero_right]
    rw [hset]; exact hgap
  by_cases hle0 : gainL s r₀ ≤ 0
  · rw [max_eq_left hle0, sub_zero]; exact hpi
  · push Not at hle0
    rw [max_eq_right hle0.le]
    by_cases hr0 : r₀ < 1 / 2
    · exfalso; unfold gainL at hle0; rw [ite_eq_left (Or.inr hr0)] at hle0; linarith
    · push Not at hr0
      by_cases hr1 : 1 / 2 + s ≤ r₀
      · unfold gainL; rw [ite_eq_right (by push Not; exact ⟨hs0, hr0⟩), ite_eq_left hr1, sub_self]
        have hae : (fun ξ : E2 => diskOverlap (1 / 2) s ‖ξ‖) =ᵐ[η] (fun _ => (0 : ℝ)) := by
          filter_upwards [hae_out] with ξ hge
          unfold diskOverlap; rw [ite_eq_left (Or.inr (Or.inr (le_trans hr1 hge)))]
        rw [integral_congr_ae hae, integral_zero]
      · push Not at hr1
        let A : Set E2 := {ξ : E2 | r₀ ≤ ‖ξ‖ ∧ ‖ξ‖ < 1 / 2 + s}
        have hA_meas : MeasurableSet A :=
          (isClosed_le continuous_const continuous_norm).measurableSet.inter
            (isOpen_lt continuous_norm continuous_const).measurableSet
        have hA_fin : η A < ⊤ :=
          lt_of_le_of_lt (measure_mono fun ξ hξ => by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hξ.2.le)
            (isCompact_closedBall (0 : E2) (1 / 2 + s)).measure_lt_top
        have hcoeff_nn : 0 ≤ Real.pi * s ^ 2 - gainL s r₀ := by
          obtain ⟨_, _, _, _, hβ0, hmov0, _, hprod0⟩ := gainL_ident_on_Ico hs0 hs1 hr0 hr1
          have hmov_pos : 0 < movingFrac s r₀ := by rw [hmov0]; exact div_pos hβ0 Real.pi_pos
          have hd_nn : 0 ≤ diskOverlap (1 / 2) s r₀ := SpectralTools.diskOverlap_nonneg _ _ _
          rw [hprod0] at hd_nn
          nlinarith [hd_nn, hmov_pos]
        have hint_eq : ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η =
            ∫ ξ in A, diskOverlap (1 / 2) s ‖ξ‖ ∂η := by
          rw [← integral_indicator hA_meas]
          refine integral_congr_ae ?_
          filter_upwards [hae_out] with ξ hge
          by_cases hlt : ‖ξ‖ < 1 / 2 + s
          · rw [Set.indicator_of_mem (show ξ ∈ A from ⟨hge, hlt⟩)]
          · push Not at hlt
            rw [Set.indicator_of_notMem (show ξ ∉ A from fun hm => not_lt_of_ge hlt hm.2)]
            unfold diskOverlap; rw [ite_eq_left (Or.inr (Or.inr hlt))]
        rw [hint_eq]
        have hmov_int : IntegrableOn (fun ξ : E2 => movingFrac s ‖ξ‖) A η := by
          refine (integrableOn_const (μ := η) (hs := hA_fin.ne) (C := (1 : ℝ))).mono'
            (measurable_movingFrac_norm hs0).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem hA_meas] with ξ hξ
          obtain ⟨_, _, _, _, hβ, hmov, _, _⟩ := gainL_ident_on_Ico hs0 hs1 (le_trans hr0 hξ.1) hξ.2
          rw [hmov, Real.norm_of_nonneg (div_nonneg hβ.le Real.pi_pos.le)]
          exact (div_le_one Real.pi_pos).mpr (le_trans (Real.arctan_lt_pi_div_two _).le (by linarith [Real.pi_pos]))
        have hmono := gainL_monoOn hs0 hs1
        have hpt_le : ∀ ξ ∈ A, diskOverlap (1 / 2) s ‖ξ‖ ≤
            (Real.pi * s ^ 2 - gainL s r₀) * movingFrac s ‖ξ‖ := fun ξ hξ => by
          obtain ⟨_, _, _, _, hβ, hmov, _, hprod⟩ := gainL_ident_on_Ico hs0 hs1 (le_trans hr0 hξ.1) hξ.2
          rw [hprod]
          have hgl : gainL s r₀ ≤ gainL s ‖ξ‖ := hmono ⟨hr0, hr1⟩ ⟨le_trans hr0 hξ.1, hξ.2⟩ hξ.1
          have hmv_nn : 0 ≤ movingFrac s ‖ξ‖ := by rw [hmov]; exact div_nonneg hβ.le Real.pi_pos.le
          exact mul_le_mul_of_nonneg_right (by linarith) hmv_nn
        calc ∫ ξ in A, diskOverlap (1 / 2) s ‖ξ‖ ∂η
            ≤ ∫ ξ in A, (Real.pi * s ^ 2 - gainL s r₀) * movingFrac s ‖ξ‖ ∂η :=
              setIntegral_mono_on (SpectralTools.integrable_diskOverlap η).integrableOn
                (hmov_int.const_mul _) hA_meas hpt_le
          _ = (Real.pi * s ^ 2 - gainL s r₀) * ∫ ξ in A, movingFrac s ‖ξ‖ ∂η :=
              integral_const_mul _ _
          _ ≤ (Real.pi * s ^ 2 - gainL s r₀) * 1 :=
              mul_le_mul_of_nonneg_left (movingFrac_integral_le_one hbessel hs0 hs1 hr0 hr1) hcoeff_nn
          _ = Real.pi * s ^ 2 - gainL s r₀ := mul_one _

/-! ### Stage 2: Aggregated diffraction helpers, `ℂ⁶` Bessel, and `rot2` angle lemmas -/

private lemma continuous_sum_finset_V {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
      have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_V {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  have hpair : Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
        have hx' : Integrable (f x) μ := hf x (Finset.mem_cons_self x s)
        have hs' := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
        simp_rw [Finset.sum_cons]
        exact ⟨hx'.add hs'.1, by rw [integral_add hx' hs'.1, hs'.2]⟩
  exact hpair.2

private lemma bessel_C6_orthonormal (u : Fin 4 → PartVVectors.E6)
    (horth : ∀ r₁ r₂ : Fin 4, ⟪u r₁, u r₂⟫_ℝ = if r₁ = r₂ then 1 else 0)
    (z : Fin 6 → ℂ) :
    ∑ r : Fin 4, ‖∑ c : Fin 6, ((u r c : ℝ) : ℂ) * z c‖ ^ 2 ≤ ∑ c : Fin 6, ‖z c‖ ^ 2 := by
  let coeff : Fin 4 → ℂ := fun r => ∑ c : Fin 6, ((u r c : ℝ) : ℂ) * z c
  let w : Fin 6 → ℂ := fun c => z c - ∑ r : Fin 4, ((u r c : ℝ) : ℂ) * coeff r
  have hnn : 0 ≤ ∑ c : Fin 6, ‖w c‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdot : ∀ r₁ r₂ : Fin 4,
      (∑ c : Fin 6, ((u r₁ c : ℝ) : ℂ) * ((u r₂ c : ℝ) : ℂ)) = if r₁ = r₂ then 1 else 0 := fun r₁ r₂ => by
    have h1 := horth r₁ r₂
    rw [real_inner_comm] at h1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h1
    have hcast : ((∑ c : Fin 6, u r₁ c * u r₂ c : ℝ) : ℂ) = if r₁ = r₂ then 1 else 0 := by
      rw [h1]; split_ifs <;> simp
    simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hcast
  have hexp_c : ((∑ c : Fin 6, ‖w c‖ ^ 2 : ℝ) : ℂ) =
      ((∑ c : Fin 6, ‖z c‖ ^ 2 : ℝ) : ℂ) - ((∑ r : Fin 4, ‖coeff r‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ a : ℂ, ((‖a‖ ^ 2 : ℝ) : ℂ) = a * starRingEnd ℂ a := fun a => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [Complex.ofReal_sum, h1]
    have hterm : ∀ c : Fin 6, w c * starRingEnd ℂ (w c) =
        z c * starRingEnd ℂ (z c) -
        (∑ r : Fin 4, ((u r c : ℝ) : ℂ) * coeff r * starRingEnd ℂ (z c)) -
        (∑ r : Fin 4, z c * ((u r c : ℝ) : ℂ) * starRingEnd ℂ (coeff r)) +
        ∑ r₁ : Fin 4, ∑ r₂ : Fin 4,
          (((u r₁ c : ℝ) : ℂ) * ((u r₂ c : ℝ) : ℂ)) * (coeff r₁ * starRingEnd ℂ (coeff r₂)) := fun c => by
      set S : ℂ := ∑ r : Fin 4, ((u r c : ℝ) : ℂ) * coeff r
      have hw : w c = z c - S := rfl
      rw [hw, map_sub, sub_mul, mul_sub, mul_sub]
      have hS1 : S * starRingEnd ℂ (z c) = ∑ r : Fin 4, ((u r c : ℝ) : ℂ) * coeff r * starRingEnd ℂ (z c) := by
        dsimp [S]; rw [Finset.sum_mul]
      have hS2 : z c * starRingEnd ℂ S = ∑ r : Fin 4, z c * ((u r c : ℝ) : ℂ) * starRingEnd ℂ (coeff r) := by
        dsimp [S]; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [map_mul, Complex.conj_ofReal]; ring
      have hS3 : S * starRingEnd ℂ S =
          ∑ r₁ : Fin 4, ∑ r₂ : Fin 4,
            (((u r₁ c : ℝ) : ℂ) * ((u r₂ c : ℝ) : ℂ)) * (coeff r₁ * starRingEnd ℂ (coeff r₂)) := by
        dsimp [S]; rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ => by rw [map_mul, Complex.conj_ofReal]; ring
      rw [hS1, hS2, hS3]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hS1 : (∑ c : Fin 6, ∑ r : Fin 4, ((u r c : ℝ) : ℂ) * coeff r * starRingEnd ℂ (z c)) =
        ∑ r : Fin 4, coeff r * starRingEnd ℂ (coeff r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [coeff]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [map_mul, Complex.conj_ofReal]; ring
    have hS2 : (∑ c : Fin 6, ∑ r : Fin 4, z c * ((u r c : ℝ) : ℂ) * starRingEnd ℂ (coeff r)) =
        ∑ r : Fin 4, coeff r * starRingEnd ℂ (coeff r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [coeff]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hS3 : (∑ c : Fin 6, ∑ r₁ : Fin 4, ∑ r₂ : Fin 4,
          (((u r₁ c : ℝ) : ℂ) * ((u r₂ c : ℝ) : ℂ)) * (coeff r₁ * starRingEnd ℂ (coeff r₂))) =
        ∑ r : Fin 4, coeff r * starRingEnd ℂ (coeff r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]
      calc ∑ r₂ : Fin 4, ∑ c : Fin 6, (((u r₁ c : ℝ) : ℂ) * ((u r₂ c : ℝ) : ℂ)) * (coeff r₁ * starRingEnd ℂ (coeff r₂))
          = ∑ r₂ : Fin 4, (∑ c : Fin 6, ((u r₁ c : ℝ) : ℂ) * ((u r₂ c : ℝ) : ℂ)) * (coeff r₁ * starRingEnd ℂ (coeff r₂)) :=
              Finset.sum_congr rfl fun r₂ _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ r₂ : Fin 4, (if r₁ = r₂ then (1 : ℂ) else 0) * (coeff r₁ * starRingEnd ℂ (coeff r₂)) :=
              Finset.sum_congr rfl fun r₂ _ => by rw [hdot r₁ r₂]
        _ = coeff r₁ * starRingEnd ℂ (coeff r₁) := by simp
    rw [hS1, hS2, hS3]; ring
  have hre := congrArg Complex.re hexp_c
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith

private lemma agg_local_L1_bound {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {S : Set D.Layer} {ι : Type*} [Fintype ι]
    (a : ι → E2) (sgn : ι → D.Layer → ℂ) (hsgn : ∀ i l, ‖sgn i l‖ ≤ 1)
    {M : ℕ} (hM_pos : 0 < M)
    (hsub : ∀ i l, a i ∈ DualLattice2 (D.basis l) → l ∈ S)
    (hmult : ∀ l ∈ S, (Finset.univ.filter fun i : ι => a i ∈ DualLattice2 (D.basis l)).card = M)
    {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), PartIIHorizontal.layerWeight D l)
    (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ),
        ((M : ℝ) * Z n)⁻¹ * ∑ i : ι,
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (fun l => a i ∈ DualLattice2 (D.basis l)),
            (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 ≤ C := by
  obtain ⟨W, hW⟩ := td.weight_bounds
  obtain ⟨t, _, ht_fin, hcov⟩ := (isCompact_closedBall (0 : E2) (r : ℝ)).elim_finite_subcover_image
    (fun (c : E2) (_ : c ∈ Metric.closedBall (0 : E2) (r : ℝ)) => Metric.isOpen_ball (x := c) (ε := (1 / 4 : ℝ)))
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
  let Fcov : Finset E2 := ht_fin.toFinset
  let χB : ∀ c : E2, ContDiffBump c := fun c => ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  let χ : E2 → E2 → ℝ := fun c => χB c
  refine ⟨(Fcov.card : ℝ), Nat.cast_nonneg _, fun n => ?_⟩
  set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
  let Sn_i : ι → Finset D.Layer := fun i =>
    (td.local_finite (R n)).toFinset.filter (fun l => a i ∈ DualLattice2 (D.basis l))
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMZn_pos : 0 < (M : ℝ) * Z n := mul_pos hM_r_pos (hZ_pos n)
  let ρ : E2 → ℝ := fun ξ =>
    ((M : ℝ) * Z n)⁻¹ * ∑ i : ι,
      ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hρ_cont : Continuous ρ :=
    continuous_const.mul (continuous_sum_finset_V Finset.univ fun i _ =>
      (continuous_sum_finset_V (Sn_i i) fun l _ =>
        continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)
  have hρ_nn : ∀ ξ, 0 ≤ ρ ξ := fun ξ =>
    mul_nonneg (inv_nonneg.mpr hMZn_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_weights : ∑ i : ι, ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l = (M : ℝ) * Z n := by
    have hrew : ∀ i : ι, ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l =
        ∑ l ∈ Sn, if a i ∈ DualLattice2 (D.basis l) then PartIIHorizontal.layerWeight D l else 0 := fun i => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext l; simp only [Sn_i, Sn, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hsub i l h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    simp_rw [hrew]
    rw [Finset.sum_comm, hZ_def n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult l (Finset.mem_filter.mp hl).2]
  have hpt : ∀ ξ : E2, (Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ ξ ≤ ∑ c ∈ Fcov, χ c ξ * ρ ξ := fun ξ => by
    by_cases hmem : ξ ∈ Metric.closedBall (0 : E2) (r : ℝ)
    · rw [Set.indicator_of_mem hmem]
      have hcov_ξ := hcov hmem
      simp only [Set.mem_iUnion] at hcov_ξ
      obtain ⟨c₀, hc₀t, hξ_ball⟩ := hcov_ξ
      have h1 : χ c₀ ξ = 1 := (χB c₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hξ_ball)
      calc ρ ξ = χ c₀ ξ * ρ ξ := by rw [h1, one_mul]
        _ ≤ ∑ c ∈ Fcov, χ c ξ * ρ ξ :=
            Finset.single_le_sum (fun c _ => mul_nonneg (χB c).nonneg (hρ_nn ξ))
              ((Set.Finite.mem_toFinset ht_fin).mpr hc₀t)
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (χB c).nonneg (hρ_nn ξ)
  have hint_ind : Integrable ((Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
      (hρ_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have hint_c : ∀ c : E2, Integrable (fun ξ : E2 => χ c ξ * ρ ξ) volume := fun c =>
    ((χB c).continuous.mul hρ_cont).integrable_of_hasCompactSupport (χB c).hasCompactSupport.mul_right
  have hint_sum : Integrable (fun ξ : E2 => ∑ c ∈ Fcov, χ c ξ * ρ ξ) volume := by
    induction Fcov using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        have hrew : (fun ξ : E2 => ∑ c ∈ insert a s, χ c ξ * ρ ξ) =
            fun ξ : E2 => χ a ξ * ρ ξ + ∑ c ∈ s, χ c ξ * ρ ξ := funext fun ξ => Finset.sum_insert ha
        rw [hrew]; exact (hint_c a).add ih
  calc ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), ρ ξ
      = ∫ ξ : E2, (Metric.closedBall (0 : E2) (r : ℝ)).indicator ρ ξ :=
          (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
    _ ≤ ∫ ξ : E2, ∑ c ∈ Fcov, χ c ξ * ρ ξ := integral_mono hint_ind hint_sum hpt
    _ = ∑ c ∈ Fcov, ∫ ξ : E2, χ c ξ * ρ ξ := integral_sum_finset_V Fcov fun c _ => hint_c c
    _ ≤ ∑ _c ∈ Fcov, (1 : ℝ) := Finset.sum_le_sum fun c _ => by
          have hsupp_sub : tsupport (χ c) ⊆ Metric.ball c (1 / 2) := by
            change tsupport (χB c) ⊆ _
            rw [(χB c).tsupport_eq]
            exact Metric.closedBall_subset_ball (by norm_num : (3 / 8 : ℝ) < 1 / 2)
          have hint_i : ∀ i : ι, Integrable (fun ξ : E2 => χ c ξ *
              ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun i =>
            ((χB c).continuous.mul ((continuous_sum_finset_V (Sn_i i) fun l _ =>
              continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
              (χB c).hasCompactSupport.mul_right
          have hrew : (∫ ξ : E2, χ c ξ * ρ ξ) =
              ((M : ℝ) * Z n)⁻¹ * ∑ i : ι, ∫ ξ : E2, χ c ξ *
                ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
            rw [← integral_sum_finset_V Finset.univ fun i _ => hint_i i, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only [ρ]
            rw [mul_left_comm, Finset.mul_sum]
          rw [hrew, inv_mul_le_iff₀ hMZn_pos, mul_one, ← hsum_weights]
          refine Finset.sum_le_sum fun i _ => ?_
          let v : D.Layer → ℂ := fun l =>
            ((Real.sqrt (PartIIHorizontal.layerWeight D l) : ℝ) : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l
          have hb := SpectralTools.half_disk_bessel_smooth td (Sn_i i) v (χ c)
            (χB c).hasCompactSupport (χB c).contDiff hsupp_sub (fun ξ => ⟨(χB c).nonneg, (χB c).le_one⟩)
          have hrew_i : (∫ ξ : E2, χ c ξ *
              ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
              ∫ ξ : E2, χ c ξ * ‖∑ l ∈ Sn_i i, ((Real.sqrt (PartIIHorizontal.layerWeight D l) : ℝ) : ℂ) * v l *
                Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
            dsimp [v]
            have hsq : ((Real.sqrt (PartIIHorizontal.layerWeight D l) : ℝ) : ℂ) *
                ((Real.sqrt (PartIIHorizontal.layerWeight D l) : ℝ) : ℂ) =
                (PartIIHorizontal.layerWeight D l : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
            have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
                (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
            rw [hexp, ← hsq]; ring
          have hv_le : ∑ l ∈ Sn_i i, ‖v l‖ ^ 2 ≤ ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l := by
            refine Finset.sum_le_sum fun l _ => ?_
            dsimp [v]
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              SpectralTools.norm_layerMark, mul_one, mul_pow, Real.sq_sqrt (by linarith [(hW l).1])]
            have hm2 : ‖sgn i l‖ ^ 2 ≤ 1 := by nlinarith [hsgn i l, norm_nonneg (sgn i l)]
            nlinarith [show (0 : ℝ) ≤ PartIIHorizontal.layerWeight D l by linarith [(hW l).1]]
          rw [hrew_i]; exact le_trans hb hv_le
    _ = (Fcov.card : ℝ) := by simp

private lemma agg_bessel_ball_of_vague {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {S : Set D.Layer} {ι : Type*} [Fintype ι]
    (a : ι → E2) (sgn : ι → D.Layer → ℂ) (hsgn : ∀ i l, ‖sgn i l‖ ≤ 1)
    {M : ℕ} (hM_pos : 0 < M)
    (hsub : ∀ i l, a i ∈ DualLattice2 (D.basis l) → l ∈ S)
    (hmult : ∀ l ∈ S, (Finset.univ.filter fun i : ι => a i ∈ DualLattice2 (D.basis l)).card = M)
    {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), PartIIHorizontal.layerWeight D l)
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        ∫ ξ : E2, φ ξ * (((M : ℝ) * Z n)⁻¹ * ∑ i : ι,
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (fun l => a i ∈ DualLattice2 (D.basis l)),
            (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2))
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η)))
    (c : E2) :
    η (Metric.ball c (1 / 2)) ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine SpectralTools.radon_open_bound (η := η) Metric.isOpen_ball (B := 1) fun φ hφ_cont hφ_supp hφ_ball hφ_bd => ?_
  obtain ⟨χ, hχ_smooth, hχ_supp, hχ_ball, hχ_bd, hχ_one⟩ :=
    SpectralTools.exists_smooth_bump_of_compact_subset_open hφ_supp.isCompact Metric.isOpen_ball hφ_ball
  have hle_χ : ∫ ξ : E2, φ ξ ∂η ≤ ∫ ξ : E2, χ ξ ∂η := by
    refine integral_mono (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
      (hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_supp) fun ξ => ?_
    by_cases hm' : ξ ∈ tsupport φ
    · rw [hχ_one ξ hm']; exact (hφ_bd ξ).2
    · rw [image_eq_zero_of_notMem_tsupport hm']; exact (hχ_bd ξ).1
  refine le_trans hle_χ ?_
  obtain ⟨W, hW⟩ := td.weight_bounds
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  refine le_of_tendsto (hη_vague χ hχ_smooth.continuous hχ_supp) (Filter.Eventually.of_forall fun n => ?_)
  set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
  let Sn_i : ι → Finset D.Layer := fun i =>
    (td.local_finite (R n)).toFinset.filter (fun l => a i ∈ DualLattice2 (D.basis l))
  have hMZn_pos : 0 < (M : ℝ) * Z n := mul_pos hM_r_pos (hZ_pos n)
  have hsum_weights : ∑ i : ι, ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l = (M : ℝ) * Z n := by
    have hrew : ∀ i : ι, ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l =
        ∑ l ∈ Sn, if a i ∈ DualLattice2 (D.basis l) then PartIIHorizontal.layerWeight D l else 0 := fun i => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext l; simp only [Sn_i, Sn, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hsub i l h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    simp_rw [hrew]
    rw [Finset.sum_comm, hZ_def n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult l (Finset.mem_filter.mp hl).2]
  have hint_i : ∀ i : ι, Integrable (fun ξ : E2 => χ ξ *
      ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun i =>
    (hχ_smooth.continuous.mul ((continuous_sum_finset_V (Sn_i i) fun l _ =>
      continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
      hχ_supp.mul_right
  have hrew : (∫ ξ : E2, χ ξ * (((M : ℝ) * Z n)⁻¹ * ∑ i : ι,
      ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) =
      ((M : ℝ) * Z n)⁻¹ * ∑ i : ι, ∫ ξ : E2, χ ξ *
        ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
    rw [← integral_sum_finset_V Finset.univ fun i _ => hint_i i, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [mul_left_comm, Finset.mul_sum]
  rw [hrew, inv_mul_le_iff₀ hMZn_pos, mul_one, ← hsum_weights]
  refine Finset.sum_le_sum fun i _ => ?_
  let v : D.Layer → ℂ := fun l =>
    ((Real.sqrt (PartIIHorizontal.layerWeight D l) : ℝ) : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l
  have hb := SpectralTools.half_disk_bessel_smooth td (Sn_i i) v χ hχ_supp hχ_smooth hχ_ball hχ_bd
  have hrew_i : (∫ ξ : E2, χ ξ *
      ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * sgn i l * PartIIHorizontal.layerMark D (a i) l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
      ∫ ξ : E2, χ ξ * ‖∑ l ∈ Sn_i i, ((Real.sqrt (PartIIHorizontal.layerWeight D l) : ℝ) : ℂ) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [v]
    have hsq : ((Real.sqrt (PartIIHorizontal.layerWeight D l) : ℝ) : ℂ) *
        ((Real.sqrt (PartIIHorizontal.layerWeight D l) : ℝ) : ℂ) =
        (PartIIHorizontal.layerWeight D l : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
    have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
        (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, ← hsq]; ring
  have hv_le : ∑ l ∈ Sn_i i, ‖v l‖ ^ 2 ≤ ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l := by
    refine Finset.sum_le_sum fun l _ => ?_
    dsimp [v]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      SpectralTools.norm_layerMark, mul_one, mul_pow, Real.sq_sqrt (by linarith [(hW l).1])]
    have hm2 : ‖sgn i l‖ ^ 2 ≤ 1 := by nlinarith [hsgn i l, norm_nonneg (sgn i l)]
    nlinarith [show (0 : ℝ) ≤ PartIIHorizontal.layerWeight D l by linarith [(hW l).1]]
  rw [hrew_i]; exact le_trans hb hv_le

set_option maxHeartbeats 800000 in
private lemma agg_marked_gap_vague_zero {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {S : Set D.Layer} {ι : Type*} [Fintype ι]
    (a : ι → E2) {r_a : ℝ} (ha_ne : ∀ i, a i ≠ 0) (ha_norm : ∀ i, ‖a i‖ = r_a)
    {M : ℕ} (hM_pos : 0 < M)
    (hsub : ∀ i l, a i ∈ DualLattice2 (D.basis l) → l ∈ S)
    (hmult : ∀ l ∈ S, (Finset.univ.filter fun i : ι => a i ∈ DualLattice2 (D.basis l)).card = M)
    {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), PartIIHorizontal.layerWeight D l)
    (hFolner : ∀ w : ℝ, 0 < w →
      Tendsto (fun n =>
        (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
          (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l) / Z n)
        atTop (𝓝 0))
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        ∫ ξ : E2, φ ξ * (((M : ℝ) * Z n)⁻¹ * ∑ i : ι,
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (fun l => a i ∈ DualLattice2 (D.basis l)),
            (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2))
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η))) :
    η (Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - r_a ^ 2)))) = 0 := by
  set h_a : ℝ := Real.sqrt (max 0 (1 - r_a ^ 2))
  have hle0 : η (Metric.ball (0 : E2) h_a) ≤ ENNReal.ofReal 0 := by
    refine SpectralTools.radon_open_bound (η := η) Metric.isOpen_ball (B := 0)
      fun φ hφ_cont hφ_supp hφ_ball hφ_bd => ?_
    obtain ⟨χ, hχ_smooth, hχ_supp, hχ_ball, hχ_bd, hχ_one⟩ :=
      SpectralTools.exists_smooth_bump_of_compact_subset_open hφ_supp.isCompact Metric.isOpen_ball hφ_ball
    have hle_χ : ∫ ξ : E2, φ ξ ∂η ≤ ∫ ξ : E2, χ ξ ∂η := by
      refine integral_mono (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
        (hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_supp) fun ξ => ?_
      by_cases hm : ξ ∈ tsupport φ
      · rw [hχ_one ξ hm]; exact (hφ_bd ξ).2
      · rw [image_eq_zero_of_notMem_tsupport hm]; exact (hχ_bd ξ).1
    refine le_trans hle_χ ?_
    let f : 𝓢(E2, ℂ) :=
      (hχ_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχ_smooth)
    have hf_apply : ∀ ξ : E2, f ξ = ((χ ξ : ℝ) : ℂ) := fun _ => rfl
    have hf_supp : HasCompactSupport f := hχ_supp.comp_left Complex.ofReal_zero
    have hf_ball : tsupport f ⊆ Metric.ball (0 : E2) h_a := fun ξ hξ =>
      hχ_ball (tsupport_comp_subset Complex.ofReal_zero χ hξ)
    have hFf_decay : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : E2, ‖(𝓕 f) y‖ ≤ K * (1 + ‖y‖) ^ (-5 : ℝ) := by
      obtain ⟨C0, hC0⟩ := (𝓕 f).decay' 0 0
      obtain ⟨C5, hC5⟩ := (𝓕 f).decay' 5 0
      refine ⟨32 * (max 0 C0 + max 0 C5), by positivity, fun y => ?_⟩
      have h0 : ‖(𝓕 f) y‖ ≤ max 0 C0 := by
        have := hC0 y; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_right _ _)
      have h5 : ‖y‖ ^ 5 * ‖(𝓕 f) y‖ ≤ max 0 C5 := by
        have := hC5 y; simp only [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_right _ _)
      have hpos : (0 : ℝ) < (1 + ‖y‖) ^ 5 := by positivity
      have hpow_le : (1 + ‖y‖) ^ 5 ≤ 32 * (1 + ‖y‖ ^ 5) := by
        have hny : 0 ≤ ‖y‖ := norm_nonneg y
        by_cases h1 : ‖y‖ ≤ 1
        · calc (1 + ‖y‖) ^ 5 ≤ (1 + 1 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
            _ = 32 := by norm_num
            _ ≤ 32 * (1 + ‖y‖ ^ 5) := by nlinarith [pow_nonneg hny 5]
        · push Not at h1
          calc (1 + ‖y‖) ^ 5 ≤ (‖y‖ + ‖y‖) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
            _ = 32 * ‖y‖ ^ 5 := by ring
            _ ≤ 32 * (1 + ‖y‖ ^ 5) := by linarith
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [norm_nonneg y]),
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
      calc ‖(𝓕 f) y‖ * (1 + ‖y‖) ^ 5
          ≤ ‖(𝓕 f) y‖ * (32 * (1 + ‖y‖ ^ 5)) := mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ = 32 * (‖(𝓕 f) y‖ + ‖y‖ ^ 5 * ‖(𝓕 f) y‖) := by ring
        _ ≤ 32 * (max 0 C0 + max 0 C5) := by linarith
    obtain ⟨K, hK_nn, hK⟩ := hFf_decay
    have hK4 : ∀ y : E2, ‖(𝓕 f) y‖ ≤ K * (1 + ‖y‖) ^ (-4 : ℝ) := fun y => by
      refine le_trans (hK y) (mul_le_mul_of_nonneg_left ?_ hK_nn)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by norm_num)
    obtain ⟨C, hC_nn, hC⟩ := SpectralTools.transverse_rpow_summable_bound td
    obtain ⟨W, hW⟩ := td.weight_bounds
    have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hle_w : ∀ w : ℝ, 0 < w → ∫ ξ : E2, χ ξ ∂η ≤ K * C / (1 + w) := fun w hw => by
      have hSn_def : ∀ n,
          ∫ ξ : E2, χ ξ * (((M : ℝ) * Z n)⁻¹ * ∑ i : ι,
            ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (fun l => a i ∈ DualLattice2 (D.basis l)),
              (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤
          K * C * ((∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
              (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l) / Z n) +
          K * C / (1 + w) := fun n => by
        set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
        let Sn_i : ι → Finset D.Layer := fun i =>
          (td.local_finite (R n)).toFinset.filter (fun l => a i ∈ DualLattice2 (D.basis l))
        have hMZn_pos : 0 < (M : ℝ) * Z n := mul_pos hM_r_pos (hZ_pos n)
        have hint_i : ∀ i : ι, Integrable (fun ξ : E2 => χ ξ *
            ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun i =>
          (hχ_smooth.continuous.mul ((continuous_sum_finset_V (Sn_i i) fun l _ =>
            continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
            hχ_supp.mul_right
        have hrew : (∫ ξ : E2, χ ξ * (((M : ℝ) * Z n)⁻¹ * ∑ i : ι,
            ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) =
            ((M : ℝ) * Z n)⁻¹ * ∑ i : ι, ∫ ξ : E2, χ ξ *
              ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
          rw [← integral_sum_finset_V Finset.univ fun i _ => hint_i i, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [mul_left_comm, Finset.mul_sum]
        have hi_bound : ∀ i : ι,
            (∫ ξ : E2, χ ξ * ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤
            K * C * (∑ l ∈ (Sn_i i).filter (fun l => R n - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l) +
            (K * C / (1 + w)) * (∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l) := fun i => by
          have hexpand : ((∫ ξ : E2, χ ξ *
                ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) =
              ∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * starRingEnd ℂ (PartIIHorizontal.layerMark D (a i) l) *
                (∑ l' ∈ Sn_i i, (PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                  (𝓕 f) (D.transverse l' - D.transverse l)) := by
            have hinner : ∀ l ∈ Sn_i i,
                (PartIIHorizontal.layerWeight D l : ℂ) * starRingEnd ℂ (PartIIHorizontal.layerMark D (a i) l) *
                  (∑ l' ∈ Sn_i i, (PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                    (𝓕 f) (D.transverse l' - D.transverse l)) =
                ∫ ξ : E2, ((χ ξ : ℝ) : ℂ) *
                  ((PartIIHorizontal.layerWeight D l : ℂ) * starRingEnd ℂ (PartIIHorizontal.layerMark D (a i) l) *
                    Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
                  (∑ l' ∈ Sn_i i, (PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                    Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ))) := by
              intro l _
              rw [Finset.mul_sum]
              have hterm : ∀ l' ∈ Sn_i i,
                  (PartIIHorizontal.layerWeight D l : ℂ) * starRingEnd ℂ (PartIIHorizontal.layerMark D (a i) l) *
                    ((PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                      (𝓕 f) (D.transverse l' - D.transverse l)) =
                  ∫ ξ : E2, ((χ ξ : ℝ) : ℂ) *
                    ((PartIIHorizontal.layerWeight D l : ℂ) * starRingEnd ℂ (PartIIHorizontal.layerMark D (a i) l) *
                      Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
                    ((PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                      Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ))) := by
                intro l' _
                rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul, ← integral_const_mul]
                refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
                dsimp only; rw [smul_eq_mul, hf_apply, real_inner_comm, inner_sub_left]
                have hexp : Complex.exp (((-2 * Real.pi * (⟪D.transverse l', ξ⟫_ℝ - ⟪D.transverse l, ξ⟫_ℝ) : ℝ) : ℂ) * Complex.I) =
                    Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) *
                    Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ)) := by
                  rw [← Complex.exp_add]; congr 1; push_cast; ring
                rw [hexp]; ring
              rw [Finset.sum_congr rfl hterm, ← integral_sum_finset_V]
              · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by dsimp only; rw [← Finset.mul_sum])
              · intro l' _
                exact (((Complex.continuous_ofReal.comp hχ_smooth.continuous).mul
                  (continuous_const.mul (Continuous.cexp (by fun_prop)))).mul
                  (continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
                  (((hχ_supp.comp_left Complex.ofReal_zero).mul_right).mul_right)
            rw [Finset.sum_congr rfl hinner, ← integral_sum_finset_V]
            · have hrew2 : (fun ξ : E2 => ∑ l ∈ Sn_i i, ((χ ξ : ℝ) : ℂ) *
                  ((PartIIHorizontal.layerWeight D l : ℂ) * starRingEnd ℂ (PartIIHorizontal.layerMark D (a i) l) *
                    Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) *
                  (∑ l' ∈ Sn_i i, (PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                    Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l', ξ⟫_ℝ : ℂ)))) =
                fun ξ : E2 => ((χ ξ * ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
                funext ξ
                set T : ℂ := ∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))
                have hT_conj : starRingEnd ℂ T = ∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) *
                    starRingEnd ℂ (PartIIHorizontal.layerMark D (a i) l) *
                    Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) := by
                  dsimp [T]; rw [map_sum]
                  refine Finset.sum_congr rfl fun l _ => ?_
                  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_neg, map_ofNat]
                  congr 1; congr 1; ring
                have hfact : (∑ l ∈ Sn_i i, ((χ ξ : ℝ) : ℂ) *
                    ((PartIIHorizontal.layerWeight D l : ℂ) * starRingEnd ℂ (PartIIHorizontal.layerMark D (a i) l) *
                      Complex.exp (2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))) * T) =
                    ((χ ξ : ℝ) : ℂ) * (starRingEnd ℂ T * T) := by
                  rw [hT_conj, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun l _ => by ring
                rw [hfact, mul_comm (starRingEnd ℂ T) T, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                push_cast; ring
              rw [hrew2]
              simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm (hint_i i)).symm
            · intro l _
              exact (((Complex.continuous_ofReal.comp hχ_smooth.continuous).mul
                (continuous_const.mul (Continuous.cexp (by fun_prop)))).mul
                (continuous_sum_finset_V (Sn_i i) fun l' _ =>
                  continuous_const.mul (Continuous.cexp (by fun_prop)))).integrable_of_hasCompactSupport
                (((hχ_supp.comp_left Complex.ofReal_zero).mul_right).mul_right)
          have htail : ∀ l ∈ Sn_i i,
              ‖∑ l' ∈ Sn_i i, (PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                (𝓕 f) (D.transverse l' - D.transverse l)‖ ≤
                if R n - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w) := by
            intro l _
            let modl : E2 → ℂ := fun ξ => Complex.exp (((2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
            have hmod_smooth : ContDiff ℝ ∞ modl :=
              ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse l)).contDiff)).mul contDiff_const)
            let fl : 𝓢(E2, ℂ) := (hf_supp.mul_left (f := modl)).toSchwartzMap (hmod_smooth.mul (f.smooth ⊤))
            have hfl_supp : HasCompactSupport fl := hf_supp.mul_left
            have hfl_ball : tsupport fl ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖a i‖ ^ 2))) := by
              rw [ha_norm i]; exact fun ξ hξ => hf_ball (tsupport_mul_subset_right hξ)
            have hfl_F : ∀ y : E2, (𝓕 fl) y = (𝓕 f) (y - D.transverse l) := fun y => by
              rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
              refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
              change Complex.exp (((-2 * Real.pi * ⟪ξ, y⟫_ℝ : ℝ) : ℂ) * Complex.I) • (modl ξ * f ξ) =
                Complex.exp (((-2 * Real.pi * ⟪ξ, y - D.transverse l⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ξ
              simp only [smul_eq_mul, modl, inner_sub_right, real_inner_comm (D.transverse l) ξ]
              rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            have hgap_l := td.marked_gap (a i) (ha_ne i) fl hfl_supp hfl_ball
            simp_rw [hfl_F] at hgap_l
            let term : D.Layer → ℂ := fun l' =>
              (PartIIHorizontal.layerWeight D l' : ℂ) * SpectralTools.indMark D (a i) l' *
                (𝓕 f) (D.transverse l' - D.transverse l)
            have hterm_summable : Summable (fun l' => ‖term l'‖) := by
              refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l' => ?_)
                ((hC (D.transverse l)).1.mul_left K)
              dsimp [term]
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
              calc PartIIHorizontal.layerWeight D l' * ‖SpectralTools.indMark D (a i) l'‖ *
                    ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
                  ≤ PartIIHorizontal.layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (SpectralTools.norm_indMark_le_one D (a i) l') (by linarith [(hW l').1]))
                      (hK4 _) (norm_nonneg _) (by linarith [(hW l').1])
                _ = K * (PartIIHorizontal.layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by ring
            have hgap_l' : HasSum term 0 := hgap_l.congr_fun fun l' => by
              dsimp [term, SpectralTools.indMark]; split_ifs <;> simp
            have hsum_eq : ∑ l' ∈ Sn_i i, (PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                  (𝓕 f) (D.transverse l' - D.transverse l) =
                - ∑' l' : D.Layer, if l' ∈ Sn_i i then 0 else term l' := by
              have h1 : Summable (fun l' : D.Layer => if l' ∈ Sn_i i then term l' else 0) :=
                summable_of_ne_finset_zero (s := Sn_i i) (fun l' hl' => by simp [hl'])
              have h2 : Summable (fun l' : D.Layer => if l' ∈ Sn_i i then 0 else term l') := by
                have hsplit : (fun l' => if l' ∈ Sn_i i then (0 : ℂ) else term l') =
                    fun l' => term l' - if l' ∈ Sn_i i then term l' else 0 := funext fun l' => by split_ifs <;> simp
                rw [hsplit]; exact hgap_l'.summable.sub h1
              have hadd := h1.tsum_add h2
              have hsum0 : (∑' l', ((if l' ∈ Sn_i i then term l' else 0) + (if l' ∈ Sn_i i then 0 else term l'))) = 0 := by
                convert hgap_l'.tsum_eq using 1; congr 1; funext l'; split_ifs <;> simp
              rw [hsum0] at hadd
              have hfin_eq : (∑' l', if l' ∈ Sn_i i then term l' else 0) =
                  ∑ l' ∈ Sn_i i, (PartIIHorizontal.layerWeight D l' : ℂ) * PartIIHorizontal.layerMark D (a i) l' *
                    (𝓕 f) (D.transverse l' - D.transverse l) := by
                rw [tsum_eq_sum (s := Sn_i i) (fun l' hl' => by simp [hl'])]
                refine Finset.sum_congr rfl fun l' hl' => ?_
                rw [ite_eq_left hl']; dsimp [term, SpectralTools.indMark]
                rw [ite_eq_left (Finset.mem_filter.mp hl').2]
              rw [hfin_eq] at hadd
              exact eq_neg_of_add_eq_zero_left hadd.symm
            rw [hsum_eq, norm_neg]
            have hnorm_sum : Summable (fun l' : D.Layer => ‖if l' ∈ Sn_i i then (0 : ℂ) else term l'‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                (fun l' => by split_ifs <;> simp [norm_nonneg]) hterm_summable
            refine le_trans (norm_tsum_le_tsum_norm hnorm_sum) ?_
            split_ifs with hbdry
            · refine le_trans (hnorm_sum.tsum_le_tsum (fun l' => ?_) ((hC (D.transverse l)).1.mul_left K)) ?_
              · split_ifs
                · rw [norm_zero]; exact mul_nonneg hK_nn (mul_nonneg (by linarith [(hW l').1]) (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
                · dsimp [term]
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
                  calc PartIIHorizontal.layerWeight D l' * ‖SpectralTools.indMark D (a i) l'‖ *
                        ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
                      ≤ PartIIHorizontal.layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left (SpectralTools.norm_indMark_le_one D (a i) l') (by linarith [(hW l').1]))
                          (hK4 _) (norm_nonneg _) (by linarith [(hW l').1])
                    _ = K * (PartIIHorizontal.layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by ring
              · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hC (D.transverse l)).2 hK_nn
            · push Not at hbdry
              refine le_trans (hnorm_sum.tsum_le_tsum (fun l' => ?_) ((hC (D.transverse l)).1.mul_left (K / (1 + w)))) ?_
              · by_cases hl' : l' ∈ Sn_i i
                · rw [ite_eq_left hl', norm_zero]
                  exact mul_nonneg (div_nonneg hK_nn (by linarith))
                    (mul_nonneg (by linarith [(hW l').1]) (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
                · rw [ite_eq_right hl']
                  by_cases ha' : a i ∈ DualLattice2 (D.basis l')
                  · have hge_R : R n ≤ ‖D.transverse l'‖ := by
                      by_contra hlt; push Not at hlt
                      exact hl' (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hlt, ha'⟩)
                    have hdist_ge : w ≤ ‖D.transverse l' - D.transverse l‖ := by
                      have htri := norm_add_le (D.transverse l' - D.transverse l) (D.transverse l)
                      rw [sub_add_cancel] at htri; linarith
                    have h5_le : (1 + ‖D.transverse l' - D.transverse l‖) ^ (-5 : ℝ) ≤
                        (1 + w)⁻¹ * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ) := by
                      have hpos1 : 0 < 1 + ‖D.transverse l' - D.transverse l‖ := by linarith [norm_nonneg (D.transverse l' - D.transverse l)]
                      have hadd : (-5 : ℝ) = -1 + -4 := by norm_num
                      rw [hadd, Real.rpow_add hpos1, Real.rpow_neg_one]
                      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith)) (Real.rpow_nonneg hpos1.le _)
                    dsimp [term]
                    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l').1])]
                    calc PartIIHorizontal.layerWeight D l' * ‖SpectralTools.indMark D (a i) l'‖ *
                          ‖(𝓕 f) (D.transverse l' - D.transverse l)‖
                        ≤ PartIIHorizontal.layerWeight D l' * 1 * (K * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-5 : ℝ)) :=
                          mul_le_mul (mul_le_mul_of_nonneg_left (SpectralTools.norm_indMark_le_one D (a i) l') (by linarith [(hW l').1]))
                            (hK _) (norm_nonneg _) (by linarith [(hW l').1])
                      _ ≤ PartIIHorizontal.layerWeight D l' * 1 * (K * ((1 + w)⁻¹ * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ))) :=
                          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5_le hK_nn) (by linarith [(hW l').1])
                      _ = K / (1 + w) * (PartIIHorizontal.layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ)) := by
                          rw [div_eq_mul_inv]; ring
                  · dsimp [term, SpectralTools.indMark]; rw [ite_eq_right ha', mul_zero, zero_mul, norm_zero]
                    exact mul_nonneg (div_nonneg hK_nn (by linarith))
                      (mul_nonneg (by linarith [(hW l').1]) (Real.rpow_nonneg (by linarith [norm_nonneg (D.transverse l' - D.transverse l)]) _))
              · rw [tsum_mul_left]
                calc K / (1 + w) * (∑' l', PartIIHorizontal.layerWeight D l' * (1 + ‖D.transverse l' - D.transverse l‖) ^ (-4 : ℝ))
                    ≤ K / (1 + w) * C := mul_le_mul_of_nonneg_left (hC (D.transverse l)).2 (by positivity)
                  _ = K * C / (1 + w) := by ring
          have hI_nn : 0 ≤ ∫ ξ : E2, χ ξ * ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 :=
            integral_nonneg fun ξ => mul_nonneg (hχ_bd ξ).1 (sq_nonneg _)
          calc ∫ ξ : E2, χ ξ * ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
              = ‖((∫ ξ : E2, χ ξ * ‖∑ l ∈ Sn_i i, (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (a i) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 : ℝ) : ℂ)‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
            _ ≤ ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l *
                  (if R n - w ≤ ‖D.transverse l‖ then K * C else K * C / (1 + w)) := by
                rw [hexpand]
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l hl => ?_)
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hW l).1]),
                  Complex.norm_conj, SpectralTools.norm_layerMark, mul_one]
                exact mul_le_mul_of_nonneg_left (htail l hl) (by linarith [(hW l).1])
            _ ≤ ∑ l ∈ Sn_i i, ((if R n - w ≤ ‖D.transverse l‖ then K * C * PartIIHorizontal.layerWeight D l else 0) +
                  K * C / (1 + w) * PartIIHorizontal.layerWeight D l) := by
                refine Finset.sum_le_sum fun l _ => ?_
                have hwl : 0 ≤ PartIIHorizontal.layerWeight D l := by linarith [(hW l).1]
                split_ifs <;> nlinarith [hK_nn, hC_nn, hw, div_nonneg (mul_nonneg hK_nn hC_nn) (by linarith : 0 ≤ 1 + w)]
            _ = K * C * (∑ l ∈ (Sn_i i).filter (fun l => R n - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l) +
                (K * C / (1 + w)) * (∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l) := by
                rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
        have hsum_weights : ∑ i : ι, ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l = (M : ℝ) * Z n := by
          have hrew' : ∀ i : ι, ∑ l ∈ Sn_i i, PartIIHorizontal.layerWeight D l =
              ∑ l ∈ Sn, if a i ∈ DualLattice2 (D.basis l) then PartIIHorizontal.layerWeight D l else 0 := fun i => by
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext l; simp only [Sn_i, Sn, Finset.mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hsub i l h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
          simp_rw [hrew']; rw [Finset.sum_comm, hZ_def n, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult l (Finset.mem_filter.mp hl).2]
        have hsum_bdry : ∑ i : ι, ∑ l ∈ (Sn_i i).filter (fun l => R n - w ≤ ‖D.transverse l‖),
              PartIIHorizontal.layerWeight D l ≤
            (M : ℝ) * ∑ l ∈ (td.local_finite (R n + w)).toFinset.filter (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖),
              PartIIHorizontal.layerWeight D l := by
          set B_S := (td.local_finite (R n + w)).toFinset.filter (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖)
          have hle_i : ∀ i : ι,
              ∑ l ∈ (Sn_i i).filter (fun l => R n - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l ≤
              ∑ l ∈ B_S, if a i ∈ DualLattice2 (D.basis l) then PartIIHorizontal.layerWeight D l else 0 := fun i => by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) (fun l _ _ => by linarith [(hW l).1])
            simp only [Sn_i, B_S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hl ⊢
            exact ⟨⟨by linarith [hl.1.1], hsub i l hl.1.2, hl.2⟩, hl.1.2⟩
          calc ∑ i : ι, ∑ l ∈ (Sn_i i).filter (fun l => R n - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l
              ≤ ∑ i : ι, ∑ l ∈ B_S, if a i ∈ DualLattice2 (D.basis l) then PartIIHorizontal.layerWeight D l else 0 :=
                Finset.sum_le_sum fun i _ => hle_i i
            _ = ∑ l ∈ B_S, ∑ i : ι, if a i ∈ DualLattice2 (D.basis l) then PartIIHorizontal.layerWeight D l else 0 :=
                Finset.sum_comm
            _ = (M : ℝ) * ∑ l ∈ B_S, PartIIHorizontal.layerWeight D l := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l hl => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hmult l (Finset.mem_filter.mp hl).2.1]
        rw [hrew]
        have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi_bound i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_weights] at hsum_all
        have hstep := le_trans hsum_all (add_le_add (mul_le_mul_of_nonneg_left hsum_bdry (mul_nonneg hK_nn hC_nn)) le_rfl)
        have hdiv := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hMZn_pos.le)
        refine le_trans hdiv (le_of_eq ?_)
        have hZn_ne : Z n ≠ 0 := (hZ_pos n).ne'
        have hMr_ne : (M : ℝ) ≠ 0 := hM_r_pos.ne'
        field_simp [hZn_ne, hMr_ne]
      have hlim_rhs : Tendsto (fun n =>
          K * C * ((∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
              (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l) / Z n) +
          K * C / (1 + w)) atTop (𝓝 (K * C / (1 + w))) := by
        simpa using ((hFolner w hw).const_mul (K * C)).add_const (K * C / (1 + w))
      exact le_of_tendsto_of_tendsto (hη_vague χ hχ_smooth.continuous hχ_supp) hlim_rhs
        (Filter.Eventually.of_forall hSn_def)
    by_contra hpos
    push Not at hpos
    have hw_pos : 0 < K * C / (∫ ξ : E2, χ ξ ∂η) + 1 := by positivity
    have h1 := hle_w (K * C / (∫ ξ : E2, χ ξ ∂η) + 1) hw_pos
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (K * C / (∫ ξ : E2, χ ξ ∂η) + 1))] at h1
    have h2 : (∫ ξ : E2, χ ξ ∂η) * (1 + (K * C / (∫ ξ : E2, χ ξ ∂η) + 1)) =
        K * C + 2 * (∫ ξ : E2, χ ξ ∂η) := by field_simp [hpos.ne']; ring
    linarith
  rw [ENNReal.ofReal_zero] at hle0
  exact le_antisymm hle0 bot_le

private lemma rot2_add_V (θ₁ θ₂ : ℝ) (x : E2) : rot2 (θ₁ + θ₂) x = rot2 θ₁ (rot2 θ₂ x) := by
  ext i; fin_cases i <;> simp [rot2, rot2Map, Real.cos_add, Real.sin_add] <;> ring

private lemma rot2_zero_V (x : E2) : rot2 0 x = x := by
  ext i; fin_cases i <;> simp [rot2, rot2Map]

private lemma rot2_pi_V (x : E2) : rot2 Real.pi x = -x := by
  ext i; fin_cases i <;> simp [rot2, rot2Map]

private lemma rot2_int_mul_two_pi_V (k : ℤ) (x : E2) : rot2 ((k : ℝ) * (2 * Real.pi)) x = x := by
  have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
    rw [show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  ext i; fin_cases i <;> simp [rot2, rot2Map, hcos, hsin]

private lemma rot2_int_mul_pi_V (k : ℤ) (x : E2) :
    rot2 ((k : ℝ) * Real.pi) x = x ∨ rot2 ((k : ℝ) * Real.pi) x = -x := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    have h : (((m + m : ℤ) : ℝ) * Real.pi) = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h]; exact rot2_int_mul_two_pi_V m x
  · right
    have h : (((2 * m + 1 : ℤ) : ℝ) * Real.pi) = Real.pi + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h, rot2_add_V, rot2_int_mul_two_pi_V, rot2_pi_V]

private lemma rot2_eq_iff_two_pi {θ₁ θ₂ : ℝ} {v : E2} (hv : v ≠ 0) :
    rot2 θ₁ v = rot2 θ₂ v ↔ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro heq
    have hfix : rot2 (θ₁ - θ₂) v = v := by
      have h := congrArg (rot2 (-θ₂)) heq
      rw [← rot2_add_V, ← rot2_add_V, neg_add_cancel, rot2_zero_V, show -θ₂ + θ₁ = θ₁ - θ₂ by ring] at h
      exact h
    have h0 := congrArg (fun u : E2 => u 0) hfix
    have h1 := congrArg (fun u : E2 => u 1) hfix
    simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsq : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
      intro hz; apply hv; ext i; fin_cases i
      · change v 0 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      · change v 1 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hcos : Real.cos (θ₁ - θ₂) = 1 := by
      have : (Real.cos (θ₁ - θ₂) - 1) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h0 + v 1 * h1
      linarith [(mul_eq_zero.mp this).resolve_right hsq]
    have hsin : Real.sin (θ₁ - θ₂) = 0 := by
      have hcs := Real.cos_sq_add_sin_sq (θ₁ - θ₂)
      rw [hcos] at hcs; nlinarith [sq_nonneg (Real.sin (θ₁ - θ₂))]
    have hexp1 : Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]; simp
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, zero_mul, mul_one, add_zero, sub_zero] at him
    linarith
  · rintro ⟨k, hk⟩
    have h1 : θ₁ = (k : ℝ) * (2 * Real.pi) + θ₂ := by linarith
    rw [h1, rot2_add_V, rot2_int_mul_two_pi_V]

private lemma rot2_pm_iff_pi {θ₁ θ₂ : ℝ} {v : E2} (hv : v ≠ 0) :
    (rot2 θ₁ v = rot2 θ₂ v ∨ rot2 θ₁ v = -(rot2 θ₂ v)) ↔ ∃ k : ℤ, θ₁ - θ₂ = (k : ℝ) * Real.pi := by
  constructor
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := (rot2_eq_iff_two_pi hv).mp h
      exact ⟨2 * k, by push_cast; linarith⟩
    · have h' : rot2 θ₁ v = rot2 (θ₂ + Real.pi) v := by
        rw [rot2_add_V, show rot2 θ₂ (rot2 Real.pi v) = -(rot2 θ₂ v) by rw [rot2_pi_V, map_neg]]; exact h
      obtain ⟨k, hk⟩ := (rot2_eq_iff_two_pi hv).mp h'
      exact ⟨2 * k + 1, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    have h1 : θ₁ = (k : ℝ) * Real.pi + θ₂ := by linarith
    rw [h1, rot2_add_V]
    exact rot2_int_mul_pi_V k (rot2 θ₂ v)

/-! ### Stage 3: Four ordered slots, cycle geometry, and `partV_cycle_impossible` -/

private def qMod (n' : ℕ) : ZMod (2 * n') →+* ZMod n' :=
  ZMod.castHom (dvd_mul_left n' 2) (ZMod n')

private def liftMod (n' : ℕ) [NeZero n'] (t : ZMod n') : ZMod (2 * n') :=
  (t.val : ZMod (2 * n'))

private def slot1 (n' m' : ℕ) [NeZero n'] (t : ZMod n') (r : Fin 4) : ZMod (2 * n') :=
  match r.1 with
  | 0 => liftMod n' t
  | 1 => liftMod n' t + (m' : ZMod (2 * n'))
  | 2 => liftMod n' t + (n' : ZMod (2 * n'))
  | _ => liftMod n' t + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n'))

private def slot2 (n' m' : ℕ) [NeZero n'] (t : ZMod n') (r : Fin 4) : ZMod (2 * n') :=
  match r.1 with
  | 0 => liftMod n' t + (m' : ZMod (2 * n'))
  | 1 => liftMod n' t
  | 2 => liftMod n' t + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n'))
  | _ => liftMod n' t + (n' : ZMod (2 * n'))

private lemma qMod_liftMod {n' : ℕ} [NeZero n'] (t : ZMod n') :
    qMod n' (liftMod n' t) = t := by
  simp [qMod, liftMod]

private lemma qMod_n {n' : ℕ} : qMod n' (n' : ZMod (2 * n')) = 0 := by
  simp [qMod]

private lemma liftMod_qMod_cases {n' : ℕ} [NeZero n'] [NeZero (2 * n')] (k : ZMod (2 * n')) :
    k = liftMod n' (qMod n' k) ∨ k = liftMod n' (qMod n' k) + (n' : ZMod (2 * n')) := by
  have hk_lt : k.val < 2 * n' := ZMod.val_lt k
  by_cases hlt : k.val < n'
  · left
    have hq : qMod n' k = (k.val : ZMod n') := by
      have : k = (k.val : ZMod (2 * n')) := (ZMod.natCast_zmod_val k).symm
      conv_lhs => rw [this]
      simp [qMod]
    rw [hq]; dsimp [liftMod]; rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
  · right
    have hsub_lt : k.val - n' < n' := by omega
    have hq : qMod n' k = ((k.val - n' : ℕ) : ZMod n') := by
      have hk1 : k = ((k.val - n' + n' : ℕ) : ZMod (2 * n')) := by
        rw [show k.val - n' + n' = k.val by omega, ZMod.natCast_zmod_val]
      conv_lhs => rw [hk1]
      simp [qMod]
    rw [hq]; dsimp [liftMod]; rw [ZMod.val_natCast_of_lt hsub_lt]
    rw [← Nat.cast_add, show k.val - n' + n' = k.val by omega, ZMod.natCast_zmod_val]

private lemma zmod_ne_zero_of_lt {N a : ℕ} [NeZero N] (ha0 : 0 < a) (haN : a < N) :
    (a : ZMod N) ≠ 0 := by
  intro h
  have hdvd : N ∣ a := (ZMod.natCast_eq_zero_iff a N).mp h
  have hle : N ≤ a := Nat.le_of_dvd ha0 hdvd
  omega

private lemma slot_distinct_helpers {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (hm' : 0 < m') (h3m : 3 * m' < n') :
    (m' : ZMod (2 * n')) ≠ 0 ∧
    (n' : ZMod (2 * n')) ≠ 0 ∧
    ((n' + m' : ℕ) : ZMod (2 * n')) ≠ 0 ∧
    ((2 * m' : ℕ) : ZMod (2 * n')) ≠ 0 ∧
    ((n' - m' : ℕ) : ZMod (2 * n')) ≠ 0 ∧
    (m' : ZMod n') ≠ 0 :=
  ⟨zmod_ne_zero_of_lt hm' (by omega),
   zmod_ne_zero_of_lt (by omega) (by omega),
   zmod_ne_zero_of_lt (by omega) (by omega),
   zmod_ne_zero_of_lt (by omega) (by omega),
   zmod_ne_zero_of_lt (by omega) (by omega),
   zmod_ne_zero_of_lt hm' (by omega)⟩

private lemma slot1_inj {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (hm' : 0 < m') (h3m : 3 * m' < n') (t : ZMod n') :
    Function.Injective (slot1 n' m' t) := by
  obtain ⟨hm0, hn0, hnm0, _, hsub0, _⟩ := slot_distinct_helpers hm' h3m
  have hsub_eq : (n' : ZMod (2 * n')) - (m' : ZMod (2 * n')) = ((n' - m' : ℕ) : ZMod (2 * n')) := by
    rw [Nat.cast_sub (by omega)]
  have hadd_eq : (n' : ZMod (2 * n')) + (m' : ZMod (2 * n')) = ((n' + m' : ℕ) : ZMod (2 * n')) := by
    push_cast; rfl
  have h2n : ((2 * n' : ℕ) : ZMod (2 * n')) = 0 := ZMod.natCast_self (2 * n')
  intro r₁ r₂ h
  fin_cases r₁ <;> fin_cases r₂ <;> simp only [slot1, Fin.val_zero, Fin.val_one, Fin.val_two] at h ⊢ <;>
    try rfl
  all_goals exfalso
  · exact hm0 (by linear_combination -h)
  · exact hn0 (by linear_combination -h)
  · exact hnm0 (by linear_combination -h - hadd_eq)
  · exact hm0 (by linear_combination h)
  · exact hsub0 (by linear_combination -h - hsub_eq)
  · exact hn0 (by linear_combination -h)
  · exact hn0 (by linear_combination h)
  · exact hsub0 (by linear_combination h - hsub_eq)
  · exact hm0 (by linear_combination -h)
  · exact hnm0 (by linear_combination h - hadd_eq)
  · exact hn0 (by linear_combination h)
  · exact hm0 (by linear_combination h)

private lemma slot2_inj {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (hm' : 0 < m') (h3m : 3 * m' < n') (t : ZMod n') :
    Function.Injective (slot2 n' m' t) := by
  let swap : Fin 4 → Fin 4 := fun r => match r.1 with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  have hswap : ∀ r : Fin 4, slot2 n' m' t r = slot1 n' m' t (swap r) := fun r => by
    fin_cases r <;> rfl
  have hswap_inj : Function.Injective swap := by decide
  intro r₁ r₂ h
  rw [hswap r₁, hswap r₂] at h
  exact hswap_inj (slot1_inj hm' h3m t h)

private lemma slot_pair_inj {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (hm' : 0 < m') (h3m : 3 * m' < n') {t₁ t₂ : ZMod n'} {r₁ r₂ : Fin 4}
    (h1 : slot1 n' m' t₁ r₁ = slot1 n' m' t₂ r₂)
    (h2 : slot2 n' m' t₁ r₁ = slot2 n' m' t₂ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  obtain ⟨_, _, _, h2m0, _, _⟩ := slot_distinct_helpers hm' h3m
  have hdiff : ∀ t r, slot2 n' m' t r - slot1 n' m' t r =
      if r = 0 ∨ r = 2 then (m' : ZMod (2 * n')) else -(m' : ZMod (2 * n')) := fun t r => by
    fin_cases r <;> simp [slot1, slot2]
  have hd_eq : slot2 n' m' t₁ r₁ - slot1 n' m' t₁ r₁ = slot2 n' m' t₂ r₂ - slot1 n' m' t₂ r₂ := by
    rw [h1, h2]
  rw [hdiff, hdiff] at hd_eq
  have hm_ne_neg : (m' : ZMod (2 * n')) ≠ -(m' : ZMod (2 * n')) := by
    intro heq
    apply h2m0
    have h2 : ((2 * m' : ℕ) : ZMod (2 * n')) = (m' : ZMod (2 * n')) + (m' : ZMod (2 * n')) := by
      push_cast; ring
    rw [h2]; linear_combination heq
  have ht_eq : t₁ = t₂ := by
    by_cases hr1 : r₁ = 0 ∨ r₁ = 2
    · have hr2 : r₂ = 0 ∨ r₂ = 2 := by
        by_contra hnot; rw [ite_eq_left hr1, ite_eq_right hnot] at hd_eq; exact hm_ne_neg hd_eq
      have hq1 : qMod n' (slot1 n' m' t₁ r₁) = t₁ := by
        rcases hr1 with rfl | rfl <;> simp [slot1, qMod_liftMod, qMod_n]
      have hq2 : qMod n' (slot1 n' m' t₂ r₂) = t₂ := by
        rcases hr2 with rfl | rfl <;> simp [slot1, qMod_liftMod, qMod_n]
      rw [← hq1, h1, hq2]
    · have hr2 : ¬ (r₂ = 0 ∨ r₂ = 2) := by
        intro h2'; rw [ite_eq_right hr1, ite_eq_left h2'] at hd_eq; exact hm_ne_neg hd_eq.symm
      have hq1 : qMod n' (slot2 n' m' t₁ r₁) = t₁ := by
        fin_cases r₁
        · exact absurd (Or.inl rfl) hr1
        · simp [slot2, qMod_liftMod]
        · exact absurd (Or.inr rfl) hr1
        · simp [slot2, qMod_liftMod, qMod_n]
      have hq2 : qMod n' (slot2 n' m' t₂ r₂) = t₂ := by
        fin_cases r₂
        · exact absurd (Or.inl rfl) hr2
        · simp [slot2, qMod_liftMod]
        · exact absurd (Or.inr rfl) hr2
        · simp [slot2, qMod_liftMod, qMod_n]
      rw [← hq1, h2, hq2]
  subst ht_eq
  exact ⟨rfl, slot1_inj hm' h3m t₁ h1⟩

private lemma slot1_mem_iff {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (t : ZMod n') (k : ZMod (2 * n')) :
    (∃ r : Fin 4, slot1 n' m' t r = k) ↔ (t = qMod n' k ∨ t = qMod n' (k - (m' : ZMod (2 * n')))) := by
  constructor
  · rintro ⟨r, rfl⟩
    fin_cases r
    · left; simp [slot1, qMod_liftMod]
    · right; simp [slot1, qMod_liftMod]
    · left; simp [slot1, qMod_liftMod, qMod_n]
    · right; simp [slot1, qMod_liftMod, qMod_n]
  · rintro (rfl | rfl)
    · rcases liftMod_qMod_cases k with h | h
      · exact ⟨0, by simpa [slot1] using h.symm⟩
      · exact ⟨2, by simpa [slot1] using h.symm⟩
    · rcases liftMod_qMod_cases (k - (m' : ZMod (2 * n'))) with h | h
      · refine ⟨1, ?_⟩
        change liftMod n' (qMod n' (k - (m' : ZMod (2 * n')))) + (m' : ZMod (2 * n')) = k
        rw [← h, sub_add_cancel]
      · refine ⟨3, ?_⟩
        change liftMod n' (qMod n' (k - (m' : ZMod (2 * n')))) + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n')) = k
        rw [← h, sub_add_cancel]

private lemma slot2_mem_iff {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (t : ZMod n') (k : ZMod (2 * n')) :
    (∃ r : Fin 4, slot2 n' m' t r = k) ↔ (t = qMod n' k ∨ t = qMod n' (k - (m' : ZMod (2 * n')))) := by
  let swap : Fin 4 → Fin 4 := fun r => match r.1 with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  have hswap : ∀ r : Fin 4, slot2 n' m' t r = slot1 n' m' t (swap r) := fun r => by
    fin_cases r <;> rfl
  have hswap_inv : ∀ r : Fin 4, swap (swap r) = r := by decide
  rw [← slot1_mem_iff t k]
  exact ⟨fun ⟨r, hr⟩ => ⟨swap r, (hswap r).symm.trans hr⟩,
         fun ⟨r, hr⟩ => ⟨swap r, by rw [hswap, hswap_inv]; exact hr⟩⟩

private lemma slot2_of_slot1 {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (hm' : 0 < m') (h3m : 3 * m' < n') (t : ZMod n') (r : Fin 4) (k : ZMod (2 * n'))
    (hk : slot1 n' m' t r = k) :
    slot2 n' m' t r = if t = qMod n' k then k + (m' : ZMod (2 * n')) else k - (m' : ZMod (2 * n')) := by
  obtain ⟨_, _, _, _, _, hm_n0⟩ := slot_distinct_helpers hm' h3m
  subst hk
  fin_cases r
  · simp [slot1, slot2, qMod_liftMod]
  · have hne : t ≠ qMod n' (liftMod n' t + (m' : ZMod (2 * n'))) := by
      simp only [map_add, qMod_liftMod, map_natCast]
      intro h; exact hm_n0 (by linear_combination -h)
    change liftMod n' t = if t = qMod n' (liftMod n' t + (m' : ZMod (2 * n'))) then
      liftMod n' t + (m' : ZMod (2 * n')) + (m' : ZMod (2 * n')) else
      liftMod n' t + (m' : ZMod (2 * n')) - (m' : ZMod (2 * n'))
    rw [ite_eq_right hne, add_sub_cancel_right]
  · simp [slot1, slot2, qMod_liftMod, qMod_n]
  · have hne : t ≠ qMod n' (liftMod n' t + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n'))) := by
      simp only [map_add, qMod_liftMod, map_natCast, ZMod.natCast_self, add_zero]
      intro h; exact hm_n0 (by linear_combination -h)
    change liftMod n' t + (n' : ZMod (2 * n')) =
      if t = qMod n' (liftMod n' t + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n'))) then
        liftMod n' t + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n')) + (m' : ZMod (2 * n')) else
        liftMod n' t + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n')) - (m' : ZMod (2 * n'))
    rw [ite_eq_right hne, add_sub_cancel_right]

private lemma slot2_orthonormal {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (V : PartVVectors.CycleVectorData n' m') (t : ZMod n') (r₁ r₂ : Fin 4) :
    ⟪V.e (slot2 n' m' t r₁), V.e (slot2 n' m' t r₂)⟫_ℝ = if r₁ = r₂ then 1 else 0 := by
  have h2n : (n' : ZMod (2 * n')) + (n' : ZMod (2 * n')) = 0 := by
    have : ((2 * n' : ℕ) : ZMod (2 * n')) = 0 := ZMod.natCast_self (2 * n')
    simpa [two_mul] using this
  set k := liftMod n' t
  fin_cases r₁ <;> fin_cases r₂ <;> simp [slot2]
  · exact Or.inl (V.unit _)
  · rw [real_inner_comm]; exact V.ortho_step k
  · rw [add_right_comm k (n' : ZMod (2 * n')) (m' : ZMod (2 * n'))]; exact V.ortho_neg (k + m')
  · rw [real_inner_comm]
    have hrew : k + (m' : ZMod (2 * n')) = (k + (n' : ZMod (2 * n'))) + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n')) := by
      linear_combination -h2n
    rw [hrew]; exact V.ortho_neg_step (k + n')
  · exact V.ortho_step k
  · exact Or.inl (V.unit _)
  · exact V.ortho_neg_step k
  · exact V.ortho_neg k
  · rw [real_inner_comm, add_right_comm k (n' : ZMod (2 * n')) (m' : ZMod (2 * n'))]; exact V.ortho_neg (k + m')
  · rw [real_inner_comm]; exact V.ortho_neg_step k
  · exact Or.inl (V.unit _)
  · rw [real_inner_comm]; exact V.ortho_step (k + n')
  · have hrew : k + (m' : ZMod (2 * n')) = (k + (n' : ZMod (2 * n'))) + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n')) := by
      linear_combination -h2n
    rw [hrew]; exact V.ortho_neg_step (k + n')
  · rw [real_inner_comm]; exact V.ortho_neg k
  · exact V.ortho_step (k + n')
  · exact Or.inl (V.unit _)

private lemma slot2_inner_same_slot1 {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')]
    (hm' : 0 < m') (h3m : 3 * m' < n')
    (V : PartVVectors.CycleVectorData n' m')
    {t₁ t₂ : ZMod n'} {r₁ r₂ : Fin 4} {k : ZMod (2 * n')}
    (h1 : slot1 n' m' t₁ r₁ = k) (h2 : slot1 n' m' t₂ r₂ = k) :
    ⟪V.e (slot2 n' m' t₁ r₁), V.e (slot2 n' m' t₂ r₂)⟫_ℝ =
      V.d + (1 - V.d) * ((if t₁ = qMod n' k then (1 : ℝ) else -1) *
                          (if t₂ = qMod n' k then (1 : ℝ) else -1)) := by
  rw [slot2_of_slot1 hm' h3m t₁ r₁ k h1, slot2_of_slot1 hm' h3m t₂ r₂ k h2]
  have hunit : ∀ j, ⟪V.e j, V.e j⟫_ℝ = 1 := fun j => by
    rw [real_inner_self_eq_norm_sq, V.unit j, one_pow]
  by_cases ht1 : t₁ = qMod n' k <;> by_cases ht2 : t₂ = qMod n' k <;> simp only [ht1, ht2, ↓reduceIte]
  · rw [hunit]; ring
  · rw [V.neighbor_inner k]; ring
  · rw [real_inner_comm, V.neighbor_inner k]; ring
  · rw [hunit]; ring

private lemma conv_props_V {χ₁ χ₂ : E2 → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hχ₁_cont : Continuous χ₁) (hχ₁_supp : HasCompactSupport χ₁) (hχ₁_ball : tsupport χ₁ ⊆ Metric.ball (0 : E2) r₁)
    (hχ₂_cont : Continuous χ₂) (hχ₂_supp : HasCompactSupport χ₂) (hχ₂_ball : tsupport χ₂ ⊆ Metric.ball (0 : E2) r₂) :
    let conv : E2 → ℝ := fun ξ => ∫ u : E2, χ₁ u * χ₂ (u - ξ)
    Continuous conv ∧ HasCompactSupport conv := by
  intro conv
  let K : Set E2 := (fun p : E2 × E2 => p.1 - p.2) '' (tsupport χ₁ ×ˢ tsupport χ₂)
  have hK_comp : IsCompact K :=
    (hχ₁_supp.isCompact.prod hχ₂_supp.isCompact).image (continuous_fst.sub continuous_snd)
  have hconv_zero : ∀ ξ : E2, ξ ∉ K → conv ξ = 0 := fun ξ hξ => by
    dsimp [conv]
    have h0 : ∀ u : E2, χ₁ u * χ₂ (u - ξ) = 0 := fun u => by
      by_cases hu : u ∈ tsupport χ₁
      · by_cases hv : u - ξ ∈ tsupport χ₂
        · exfalso; exact hξ ⟨(u, u - ξ), ⟨hu, hv⟩, sub_sub_cancel u ξ⟩
        · rw [image_eq_zero_of_notMem_tsupport hv, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hu, zero_mul]
    simp_rw [h0]; exact integral_zero _ _
  have hconv_cont : Continuous conv := by
    obtain ⟨M₂, hM₂⟩ := hχ₂_supp.isCompact.exists_bound_of_continuousOn hχ₂_cont.continuousOn
    have hdom : Integrable (fun u : E2 => ‖χ₁ u‖ * max 0 M₂) volume :=
      (hχ₁_cont.norm.integrable_of_hasCompactSupport (hχ₁_supp.comp_left norm_zero)).mul_const _
    refine continuous_of_dominated (bound := fun u => ‖χ₁ u‖ * max 0 M₂)
      (fun ξ => (hχ₁_cont.mul (hχ₂_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
      (fun ξ => Filter.Eventually.of_forall fun u => ?_) hdom
      (Filter.Eventually.of_forall fun u => continuous_const.mul (hχ₂_cont.comp (continuous_const.sub continuous_id)))
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hm : u - ξ ∈ tsupport χ₂
    · exact le_trans (hM₂ _ hm) (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hm, norm_zero]; exact le_max_left _ _
  exact ⟨hconv_cont, HasCompactSupport.intro hK_comp hconv_zero⟩

private def slotMatBlock {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    {n' : ℕ} (kfn : Sn × Fin 4 → ZMod (2 * n')) (dir : ZMod (2 * n') → E2) (χ : E2 → ℝ) :
    Matrix (Sn × Fin 4) (Sn × Fin 4) ℂ :=
  fun p q =>
    if kfn p = kfn q then
      PartIIHorizontal.layerMark D (dir (kfn p)) p.1.1 *
      starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (kfn q)) q.1.1) *
      SpectralTools.samplingGram D Sn χ p.1 q.1
    else 0

private def slotMatA {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    {n' m' : ℕ} (V : PartVVectors.CycleVectorData n' m')
    (kfn : Sn × Fin 4 → ZMod (2 * n')) (χ : E2 → ℝ) :
    Matrix (Sn × Fin 4) (Sn × Fin 4) ℂ :=
  fun p q => ((⟪V.e (kfn p), V.e (kfn q)⟫_ℝ : ℝ) : ℂ) * SpectralTools.samplingGram D Sn χ p.1 q.1

private lemma slotMatBlock_isHermitian {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    {n' : ℕ} (kfn : Sn × Fin 4 → ZMod (2 * n')) (dir : ZMod (2 * n') → E2) (χ : E2 → ℝ) :
    (slotMatBlock D Sn kfn dir χ).IsHermitian := by
  ext p q
  change starRingEnd ℂ (slotMatBlock D Sn kfn dir χ q p) = slotMatBlock D Sn kfn dir χ p q
  unfold slotMatBlock
  by_cases h : kfn q = kfn p
  · rw [ite_eq_left h, ite_eq_left h.symm, map_mul, map_mul, Complex.conj_conj]
    have hT : starRingEnd ℂ (SpectralTools.samplingGram D Sn χ q.1 p.1) =
        SpectralTools.samplingGram D Sn χ p.1 q.1 := by
      have := congrFun (congrFun (SpectralTools.samplingGram_isHermitian D Sn χ).eq p.1) q.1
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
    rw [hT]; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero]

private lemma slotMatA_isHermitian {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    {n' m' : ℕ} (V : PartVVectors.CycleVectorData n' m')
    (kfn : Sn × Fin 4 → ZMod (2 * n')) (χ : E2 → ℝ) :
    (slotMatA D Sn V kfn χ).IsHermitian := by
  ext p q
  change starRingEnd ℂ (slotMatA D Sn V kfn χ q p) = slotMatA D Sn V kfn χ p q
  unfold slotMatA
  rw [map_mul, Complex.conj_ofReal, real_inner_comm]
  have hT : starRingEnd ℂ (SpectralTools.samplingGram D Sn χ q.1 p.1) =
      SpectralTools.samplingGram D Sn χ p.1 q.1 := by
    have := congrFun (congrFun (SpectralTools.samplingGram_isHermitian D Sn χ).eq p.1) q.1
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
  rw [hT]

private lemma slotMatBlock_quadForm {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    {n' : ℕ} [NeZero (2 * n')] (kfn : Sn × Fin 4 → ZMod (2 * n')) (dir : ZMod (2 * n') → E2)
    (χ : E2 → ℝ) (x : Sn × Fin 4 → ℂ) :
    star x ⬝ᵥ (slotMatBlock D Sn kfn dir χ) *ᵥ x =
      ∑ k : ZMod (2 * n'),
        star (fun i : Sn => ∑ r : Fin 4,
            if kfn (i, r) = k then starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (kfn (i, r))) i.1) * x (i, r) else 0) ⬝ᵥ
          (SpectralTools.samplingGram D Sn χ) *ᵥ
          (fun i : Sn => ∑ r : Fin 4,
            if kfn (i, r) = k then starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (kfn (i, r))) i.1) * x (i, r) else 0) := by
  let mfn : Sn × Fin 4 → ℂ := fun p => PartIIHorizontal.layerMark D (dir (kfn p)) p.1.1
  let T := SpectralTools.samplingGram D Sn χ
  have hpair : ∀ p q : Sn × Fin 4,
      slotMatBlock D Sn kfn dir χ p q =
      ∑ k : ZMod (2 * n'), (if kfn p = k then mfn p else 0) *
        (T p.1 q.1 * (if kfn q = k then starRingEnd ℂ (mfn q) else 0)) := fun p q => by
    unfold slotMatBlock
    rw [Finset.sum_eq_single (kfn p)]
    · by_cases h : kfn p = kfn q
      · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h.symm]; dsimp [mfn, T]; ring
      · rw [ite_eq_right h, ite_eq_left rfl, ite_eq_right (Ne.symm h), mul_zero, mul_zero]
    · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
  have hLHS : (∑ p : Sn × Fin 4, starRingEnd ℂ (x p) * ∑ q : Sn × Fin 4, slotMatBlock D Sn kfn dir χ p q * x q) =
      ∑ k : ZMod (2 * n'), ∑ p : Sn × Fin 4, ∑ q : Sn × Fin 4,
        (if kfn p = k then mfn p * starRingEnd ℂ (x p) else 0) *
          (T p.1 q.1 * (if kfn q = k then starRingEnd ℂ (mfn q) * x q else 0)) := by
    trans (∑ p : Sn × Fin 4, ∑ q : Sn × Fin 4, ∑ k : ZMod (2 * n'),
        (if kfn p = k then mfn p * starRingEnd ℂ (x p) else 0) *
          (T p.1 q.1 * (if kfn q = k then starRingEnd ℂ (mfn q) * x q else 0)))
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hpair p q, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Sn × Fin 4))) (t := (Finset.univ : Finset (ZMod (2 * n'))))]
  rw [hLHS]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  by_cases h1 : kfn (i, r₁) = k <;> by_cases h2 : kfn (j, r₂) = k
  · dsimp only [mfn, T]
    simp only [h1, h2, ↓reduceIte, map_mul, Complex.conj_conj]
  · dsimp only [mfn, T]; simp [h1, h2]
  · dsimp only [mfn, T]; simp [h1]
  · dsimp only [mfn, T]; simp [h1]

private lemma one_sub_slotMatBlock_posSemidef {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (Sn : Finset D.Layer)
    {n' : ℕ} [NeZero (2 * n')] (kfn : Sn × Fin 4 → ZMod (2 * n')) (dir : ZMod (2 * n') → E2)
    (hinj : ∀ i : Sn, Function.Injective (fun r : Fin 4 => kfn (i, r)))
    (χ : E2 → ℝ) (hχs : HasCompactSupport χ) (hχsm : ContDiff ℝ ∞ χ)
    (hχb : tsupport χ ⊆ Metric.ball (0 : E2) (1 / 2)) (hχbd : ∀ ξ, 0 ≤ χ ξ ∧ χ ξ ≤ 1) :
    (1 - slotMatBlock D Sn kfn dir χ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub (slotMatBlock_isHermitian D Sn kfn dir χ), fun x => ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, slotMatBlock_quadForm D Sn kfn dir χ x]
  have hT_sub := SpectralTools.one_sub_samplingGram_posSemidef td Sn χ hχs hχsm hχb hχbd
  let vk : ZMod (2 * n') → Sn → ℂ := fun k i =>
    ∑ r : Fin 4, if kfn (i, r) = k then starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (kfn (i, r))) i.1) * x (i, r) else 0
  have hterm_le : ∀ k : ZMod (2 * n'),
      (star (vk k) ⬝ᵥ (SpectralTools.samplingGram D Sn χ) *ᵥ (vk k)).re ≤ (star (vk k) ⬝ᵥ (vk k)).re ∧
      (star (vk k) ⬝ᵥ (SpectralTools.samplingGram D Sn χ) *ᵥ (vk k)).im = 0 := fun k => by
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT_sub).2 (vk k)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.le_def] at hnn
    have hq := SpectralTools.samplingGram_quadForm D Sn χ hχsm.continuous hχs (vk k)
    rw [hq] at hnn ⊢
    have hre := hnn.1
    simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hre
    exact ⟨by rw [Complex.ofReal_re]; linarith, Complex.ofReal_im _⟩
  have hnorm_sum : ∑ k : ZMod (2 * n'), (star (vk k) ⬝ᵥ (vk k)).re = (star x ⬝ᵥ x).re := by
    have hdot_x : (star x ⬝ᵥ x).re = ∑ p : Sn × Fin 4, ‖x p‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hdot_vk : ∀ k : ZMod (2 * n'), (star (vk k) ⬝ᵥ (vk k)).re = ∑ i : Sn, ‖vk k i‖ ^ 2 := fun k => by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hdot_x]
    simp_rw [hdot_vk]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_i : ∀ k : ZMod (2 * n'), ‖vk k i‖ ^ 2 = ∑ r : Fin 4, if kfn (i, r) = k then ‖x (i, r)‖ ^ 2 else 0 := fun k => by
      dsimp only [vk]
      by_cases hex : ∃ r₀ : Fin 4, kfn (i, r₀) = k
      · obtain ⟨r₀, hr₀⟩ := hex
        rw [Finset.sum_eq_single r₀, Finset.sum_eq_single r₀]
        · rw [ite_eq_left hr₀, ite_eq_left hr₀, norm_mul, Complex.norm_conj,
            SpectralTools.norm_layerMark, one_mul]
        · intro r _ hne; exact ite_eq_right fun h => hne (hinj i (h.trans hr₀.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hne; exact ite_eq_right fun h => hne (hinj i (h.trans hr₀.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hex
        have h0 : ∀ r : Fin 4,
            (if kfn (i, r) = k then starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (kfn (i, r))) i.1) * x (i, r) else 0) = 0 :=
          fun r => ite_eq_right (hex r)
        have h0' : ∀ r : Fin 4, (if kfn (i, r) = k then ‖x (i, r)‖ ^ 2 else 0) = 0 :=
          fun r => ite_eq_right (hex r)
        simp [h0, h0']
    simp_rw [hsum_i]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by simp
  have hxx_im : (star x ⬝ᵥ x).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.zero_re, Complex.sub_re, Complex.re_sum, sub_nonneg]
    rw [← hnorm_sum]
    exact Finset.sum_le_sum fun k _ => (hterm_le k).1
  · simp only [Complex.zero_im, Complex.sub_im, Complex.im_sum, hxx_im, zero_sub]
    symm; rw [neg_eq_zero]
    exact Finset.sum_eq_zero fun k _ => (hterm_le k).2

private lemma slotMatBlock_trace_re {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (Sn : Finset D.Layer)
    {n' : ℕ} (kfn : Sn × Fin 4 → ZMod (2 * n')) (dir : ZMod (2 * n') → E2)
    (χ : E2 → ℝ) (hχc : Continuous χ) (hχs : HasCompactSupport χ) :
    (slotMatBlock D Sn kfn dir χ).trace.re =
      4 * (∑ l ∈ Sn, PartIIHorizontal.layerWeight D l) * ∫ u : E2, χ u := by
  have hdiag : ∀ p : Sn × Fin 4, slotMatBlock D Sn kfn dir χ p p = SpectralTools.samplingGram D Sn χ p.1 p.1 := fun p => by
    unfold slotMatBlock
    rw [ite_eq_left rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      SpectralTools.norm_layerMark, one_pow, Complex.ofReal_one, one_mul]
  rw [Matrix.trace, Complex.re_sum]
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hT : ∑ i : Sn, (SpectralTools.samplingGram D Sn χ i i).re =
      (∑ l ∈ Sn, PartIIHorizontal.layerWeight D l) * ∫ u : E2, χ u := by
    have h := SpectralTools.samplingGram_trace_re td Sn χ hχc hχs
    rw [Matrix.trace, Complex.re_sum] at h
    simpa [Matrix.diag_apply] using h
  simp only [hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma slotMatA_trace_re {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (Sn : Finset D.Layer)
    {n' m' : ℕ} (V : PartVVectors.CycleVectorData n' m')
    (kfn : Sn × Fin 4 → ZMod (2 * n'))
    (χ : E2 → ℝ) (hχc : Continuous χ) (hχs : HasCompactSupport χ) :
    (slotMatA D Sn V kfn χ).trace.re =
      4 * (∑ l ∈ Sn, PartIIHorizontal.layerWeight D l) * ∫ u : E2, χ u := by
  have hdiag : ∀ p : Sn × Fin 4, slotMatA D Sn V kfn χ p p = SpectralTools.samplingGram D Sn χ p.1 p.1 := fun p => by
    unfold slotMatA
    rw [real_inner_self_eq_norm_sq, V.unit, one_pow, Complex.ofReal_one, one_mul]
  rw [Matrix.trace, Complex.re_sum]
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hT : ∑ i : Sn, (SpectralTools.samplingGram D Sn χ i i).re =
      (∑ l ∈ Sn, PartIIHorizontal.layerWeight D l) * ∫ u : E2, χ u := by
    have h := SpectralTools.samplingGram_trace_re td Sn χ hχc hχs
    rw [Matrix.trace, Complex.re_sum] at h
    simpa [Matrix.diag_apply] using h
  simp only [hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma slot_Ftot_dom_on_S {X : Config} {D : PlanarLayerDecomp X}
    {u : ℝ} (hu_pos : 0 < u) (hw_const : ∀ l : D.Layer, PartIIHorizontal.layerWeight D l = u⁻¹)
    {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')] (hm' : 0 < m') (h3m : 3 * m' < n')
    (V : PartVVectors.CycleVectorData n' m')
    (dir : ZMod (2 * n') → E2) (S : Set D.Layer) (typeOf : D.Layer → ZMod n')
    (hdir_iff : ∀ k l, dir k ∈ DualLattice2 (D.basis l) ↔
      l ∈ S ∧ (typeOf l = qMod n' k ∨ typeOf l = qMod n' (k - (m' : ZMod (2 * n')))))
    (fA : Fin 6 → E2 → ℂ) (fC : ZMod (2 * n') → E2 → ℂ) (l : D.Layer) (hl : l ∈ S) :
    PartIIHorizontal.layerWeight D l *
      ∑ r : Fin 4, ‖(∑ c : Fin 6, ((V.e (slot2 n' m' (typeOf l) r) c : ℝ) : ℂ) * fA c (D.transverse l)) +
        starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (slot2 n' m' (typeOf l) r)) l) *
          fC (slot2 n' m' (typeOf l) r) (D.transverse l)‖ ^ 2 ≤
    (∑ c : Fin 6, PartIIHorizontal.layerWeight D l * ‖fA c (D.transverse l)‖ ^ 2) +
    (∑ k : ZMod (2 * n'), PartIIHorizontal.layerWeight D l * ‖fC k (D.transverse l)‖ ^ 2) +
    2 * ∑ k : ZMod (2 * n'), ∑ c : Fin 6,
      V.e k c * ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir k) l *
        (fA c (D.transverse l) * starRingEnd ℂ (fC k (D.transverse l)))).re := by
  let αr : Fin 4 → ℂ := fun r => ∑ c : Fin 6, ((V.e (slot2 n' m' (typeOf l) r) c : ℝ) : ℂ) * fA c (D.transverse l)
  let βr : Fin 4 → ℂ := fun r =>
    starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (slot2 n' m' (typeOf l) r)) l) *
      fC (slot2 n' m' (typeOf l) r) (D.transverse l)
  change PartIIHorizontal.layerWeight D l * ∑ r : Fin 4, ‖αr r + βr r‖ ^ 2 ≤ _
  have hw_nn : 0 ≤ PartIIHorizontal.layerWeight D l := by rw [hw_const]; positivity
  have hexp : ∀ u₁ u₂ : ℂ, ‖u₁ + u₂‖ ^ 2 = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + 2 * (u₁ * starRingEnd ℂ u₂).re := fun u₁ u₂ => by
    have h1 : ((‖u₁ + u₂‖ ^ 2 : ℝ) : ℂ) = (u₁ + u₂) * starRingEnd ℂ (u₁ + u₂) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hc1 : u₁ * starRingEnd ℂ u₁ = ((‖u₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hc2 : u₂ * starRingEnd ℂ u₂ = ((‖u₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (u₁ + u₂) * starRingEnd ℂ (u₁ + u₂) =
        ((‖u₁‖ ^ 2 : ℝ) : ℂ) + ((‖u₂‖ ^ 2 : ℝ) : ℂ) +
          (u₁ * starRingEnd ℂ u₂ + starRingEnd ℂ (u₁ * starRingEnd ℂ u₂)) := by
      rw [map_add, map_mul, Complex.conj_conj]; linear_combination hc1 + hc2
    have hre := congrArg Complex.re (h1.trans h2)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at hre
    linarith
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_add]
  have hT1 : PartIIHorizontal.layerWeight D l * ∑ r : Fin 4, ‖αr r‖ ^ 2 ≤
      ∑ c : Fin 6, PartIIHorizontal.layerWeight D l * ‖fA c (D.transverse l)‖ ^ 2 := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (bessel_C6_orthonormal (fun r => V.e (slot2 n' m' (typeOf l) r))
        (fun r₁ r₂ => slot2_orthonormal V (typeOf l) r₁ r₂)
        (fun c => fA c (D.transverse l))) hw_nn
  have hT2 : PartIIHorizontal.layerWeight D l * ∑ r : Fin 4, ‖βr r‖ ^ 2 ≤
      ∑ k : ZMod (2 * n'), PartIIHorizontal.layerWeight D l * ‖fC k (D.transverse l)‖ ^ 2 := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    have hβ_norm : ∀ r : Fin 4, ‖βr r‖ ^ 2 = ‖fC (slot2 n' m' (typeOf l) r) (D.transverse l)‖ ^ 2 := fun r => by
      dsimp [βr]; rw [norm_mul, Complex.norm_conj, SpectralTools.norm_layerMark, one_mul]
    simp_rw [hβ_norm]
    calc ∑ r : Fin 4, ‖fC (slot2 n' m' (typeOf l) r) (D.transverse l)‖ ^ 2
        = ∑ k ∈ Finset.univ.image (slot2 n' m' (typeOf l)), ‖fC k (D.transverse l)‖ ^ 2 :=
            (Finset.sum_image (f := fun k => ‖fC k (D.transverse l)‖ ^ 2)
              fun r₁ _ r₂ _ h => slot2_inj hm' h3m (typeOf l) h).symm
      _ ≤ ∑ k : ZMod (2 * n'), ‖fC k (D.transverse l)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hT3 : PartIIHorizontal.layerWeight D l * (2 * ∑ r : Fin 4, (αr r * starRingEnd ℂ (βr r)).re) =
      2 * ∑ k : ZMod (2 * n'), ∑ c : Fin 6,
        V.e k c * ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir k) l *
          (fA c (D.transverse l) * starRingEnd ℂ (fC k (D.transverse l)))).re := by
    rw [← mul_assoc, mul_comm (PartIIHorizontal.layerWeight D l) 2, mul_assoc]; congr 1
    rw [Finset.mul_sum]
    have hrew_r : ∀ r : Fin 4, PartIIHorizontal.layerWeight D l * (αr r * starRingEnd ℂ (βr r)).re =
        ∑ c : Fin 6, V.e (slot2 n' m' (typeOf l) r) c *
          ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir (slot2 n' m' (typeOf l) r)) l *
            (fA c (D.transverse l) * starRingEnd ℂ (fC (slot2 n' m' (typeOf l) r) (D.transverse l)))).re := fun r => by
      have hmem : dir (slot2 n' m' (typeOf l) r) ∈ DualLattice2 (D.basis l) :=
        (hdir_iff _ l).mpr ⟨hl, (slot2_mem_iff (typeOf l) _).mp ⟨r, rfl⟩⟩
      dsimp only [αr, βr, SpectralTools.indMark]
      rw [ite_eq_left hmem, map_mul, Complex.conj_conj, Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hre_mul : (((V.e (slot2 n' m' (typeOf l) r) c : ℝ) : ℂ) * fA c (D.transverse l) *
          (PartIIHorizontal.layerMark D (dir (slot2 n' m' (typeOf l) r)) l *
            starRingEnd ℂ (fC (slot2 n' m' (typeOf l) r) (D.transverse l)))).re =
          V.e (slot2 n' m' (typeOf l) r) c *
            (PartIIHorizontal.layerMark D (dir (slot2 n' m' (typeOf l) r)) l *
              (fA c (D.transverse l) * starRingEnd ℂ (fC (slot2 n' m' (typeOf l) r) (D.transverse l)))).re := by
        rw [show ((V.e (slot2 n' m' (typeOf l) r) c : ℝ) : ℂ) * fA c (D.transverse l) *
              (PartIIHorizontal.layerMark D (dir (slot2 n' m' (typeOf l) r)) l *
                starRingEnd ℂ (fC (slot2 n' m' (typeOf l) r) (D.transverse l))) =
            ((V.e (slot2 n' m' (typeOf l) r) c : ℝ) : ℂ) *
              (PartIIHorizontal.layerMark D (dir (slot2 n' m' (typeOf l) r)) l *
                (fA c (D.transverse l) * starRingEnd ℂ (fC (slot2 n' m' (typeOf l) r) (D.transverse l)))) by ring,
          Complex.re_ofReal_mul]
      rw [hre_mul, mul_assoc ((PartIIHorizontal.layerWeight D l : ℂ)), Complex.re_ofReal_mul]; ring
    simp_rw [hrew_r]
    rw [← Finset.sum_image (s := (Finset.univ : Finset (Fin 4))) (g := slot2 n' m' (typeOf l))
      (f := fun k => ∑ c : Fin 6, V.e k c * ((PartIIHorizontal.layerWeight D l : ℂ) *
        SpectralTools.indMark D (dir k) l * (fA c (D.transverse l) * starRingEnd ℂ (fC k (D.transverse l)))).re)
      (fun r₁ _ r₂ _ h => slot2_inj hm' h3m (typeOf l) h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have hnot_mem : dir k ∉ DualLattice2 (D.basis l) := fun hm => by
      obtain ⟨r, hr⟩ := (slot2_mem_iff (typeOf l) k).mpr ((hdir_iff k l).mp hm).2
      exact hk (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [SpectralTools.indMark, hnot_mem]
  linarith [hT1, hT2, hT3]

private lemma slot_Ftot_hasSum {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {y s : ℝ} (hy_pos : 0 < y) (hy_lt1 : y < 1) (hs1 : s ≤ 1 / 2) (h2s : 2 * s ≤ Real.sqrt (1 - y))
    {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')] (V : PartVVectors.CycleVectorData n' m')
    (dir : ZMod (2 * n') → E2) (hdir_ne : ∀ k, dir k ≠ 0) (hdir_norm : ∀ k, ‖dir k‖ = Real.sqrt y)
    (φA : Fin 6 → 𝓢(E2, ℂ)) (hφA_supp : ∀ c, HasCompactSupport (φA c))
    (hφA_ball : ∀ c, tsupport (φA c) ⊆ Metric.ball (0 : E2) s)
    (φC : ZMod (2 * n') → 𝓢(E2, ℂ)) (hφC_supp : ∀ k, HasCompactSupport (φC k))
    (hφC_ball : ∀ k, tsupport (φC k) ⊆ Metric.ball (0 : E2) s) :
    HasSum (fun l : D.Layer =>
      (∑ c : Fin 6, PartIIHorizontal.layerWeight D l * ‖(𝓕 (φA c)) (D.transverse l)‖ ^ 2) +
      (∑ k : ZMod (2 * n'), PartIIHorizontal.layerWeight D l * ‖(𝓕 (φC k)) (D.transverse l)‖ ^ 2) +
      2 * ∑ k : ZMod (2 * n'), ∑ c : Fin 6,
        V.e k c * ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir k) l *
          ((𝓕 (φA c)) (D.transverse l) * starRingEnd ℂ ((𝓕 (φC k)) (D.transverse l)))).re)
      ((∑ c : Fin 6, ∫ ξ : E2, ‖φA c ξ‖ ^ 2) + (∑ k : ZMod (2 * n'), ∫ ξ : E2, ‖φC k ξ‖ ^ 2)) := by
  have h1y_nn : 0 ≤ 1 - y := by linarith
  have hk_gap_pos : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.mpr (by linarith)
  have hS1 : HasSum (fun l : D.Layer => ∑ c : Fin 6, PartIIHorizontal.layerWeight D l * ‖(𝓕 (φA c)) (D.transverse l)‖ ^ 2)
      (∑ c : Fin 6, ∫ ξ : E2, ‖φA c ξ‖ ^ 2) :=
    hasSum_sum fun c _ => SpectralTools.half_disk_sampling_isometry td (φA c) (hφA_supp c)
      ((hφA_ball c).trans (Metric.ball_subset_ball hs1))
  have hS2 : HasSum (fun l : D.Layer => ∑ k : ZMod (2 * n'), PartIIHorizontal.layerWeight D l * ‖(𝓕 (φC k)) (D.transverse l)‖ ^ 2)
      (∑ k : ZMod (2 * n'), ∫ ξ : E2, ‖φC k ξ‖ ^ 2) :=
    hasSum_sum fun k _ => SpectralTools.half_disk_sampling_isometry td (φC k) (hφC_supp k)
      ((hφC_ball k).trans (Metric.ball_subset_ball hs1))
  have hS3 : HasSum (fun l : D.Layer => 2 * ∑ k : ZMod (2 * n'), ∑ c : Fin 6,
      V.e k c * ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir k) l *
        ((𝓕 (φA c)) (D.transverse l) * starRingEnd ℂ ((𝓕 (φC k)) (D.transverse l)))).re) 0 := by
    have hinner : ∀ (k : ZMod (2 * n')) (c : Fin 6),
        HasSum (fun l : D.Layer =>
          V.e k c * ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir k) l *
            ((𝓕 (φA c)) (D.transverse l) * starRingEnd ℂ ((𝓕 (φC k)) (D.transverse l)))).re) 0 := by
      intro k c
      obtain ⟨hcr, hcr_supp, hcr_ball, hcr_F, _⟩ :=
        SpectralTools.exists_complex_crosscorr_E2 (φA c) (φC k) (hφA_supp c) (hφC_supp k) hk_gap_pos
          (fun p hp q hq => by
            have hp' : ‖p‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hφA_ball c hp
            have hq' : ‖q‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using hφC_ball k hq
            calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
              _ < s + s := add_lt_add hp' hq'
              _ ≤ Real.sqrt (1 - y) := by linarith)
      have hcr_ball' : tsupport hcr ⊆ Metric.ball (0 : E2) (Real.sqrt (max 0 (1 - ‖dir k‖ ^ 2))) := by
        rw [hdir_norm k, Real.sq_sqrt hy_pos.le, max_eq_right h1y_nn]; exact hcr_ball
      have hmg := Complex.reCLM.hasSum (td.marked_gap (dir k) (hdir_ne k) hcr hcr_supp hcr_ball')
      rw [Complex.reCLM_apply, Complex.zero_re] at hmg
      have hmg' : HasSum (fun l : D.Layer =>
          ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir k) l *
            ((𝓕 (φA c)) (D.transverse l) * starRingEnd ℂ ((𝓕 (φC k)) (D.transverse l)))).re) 0 := by
        refine hmg.congr_fun fun l => ?_
        rw [hcr_F]; dsimp [SpectralTools.indMark]; split_ifs <;> simp
      simpa [mul_zero] using hmg'.mul_left (V.e k c)
    have hsum_k : HasSum (fun l : D.Layer => ∑ k : ZMod (2 * n'), ∑ c : Fin 6,
        V.e k c * ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir k) l *
          ((𝓕 (φA c)) (D.transverse l) * starRingEnd ℂ ((𝓕 (φC k)) (D.transverse l)))).re) 0 := by
      have := hasSum_sum fun k (_ : k ∈ Finset.univ) => hasSum_sum fun c (_ : c ∈ Finset.univ) => hinner k c
      simpa using this
    simpa [mul_zero] using hsum_k.mul_left 2
  simpa [add_zero] using (hS1.add hS2).add hS3

private lemma slotMatA_quadForm {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    {n' m' : ℕ} (V : PartVVectors.CycleVectorData n' m')
    (k₂ : Sn × Fin 4 → ZMod (2 * n')) (ψ : E2 → ℝ) (x : Sn × Fin 4 → ℂ) :
    star x ⬝ᵥ (slotMatA D Sn V k₂ ψ) *ᵥ x =
      ∑ c : Fin 6,
        star (fun i : Sn => ∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)) ⬝ᵥ
          (SpectralTools.samplingGram D Sn ψ) *ᵥ
          (fun i : Sn => ∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)) := by
  let uA : Fin 6 → Sn → ℂ := fun c i => ∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)
  let Tψ := SpectralTools.samplingGram D Sn ψ
  have hinner6 : ∀ p q : Sn × Fin 4,
      ((⟪V.e (k₂ p), V.e (k₂ q)⟫_ℝ : ℝ) : ℂ) =
      ∑ c : Fin 6, ((V.e (k₂ p) c : ℝ) : ℂ) * ((V.e (k₂ q) c : ℝ) : ℂ) := fun p q => by
    rw [real_inner_comm]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [dotProduct, Matrix.mulVec, slotMatA, Pi.star_apply, Complex.star_def]
  have hLHS : (∑ p : Sn × Fin 4, starRingEnd ℂ (x p) * ∑ q : Sn × Fin 4,
        ((⟪V.e (k₂ p), V.e (k₂ q)⟫_ℝ : ℝ) : ℂ) * Tψ p.1 q.1 * x q) =
      ∑ c : Fin 6, ∑ p : Sn × Fin 4, ∑ q : Sn × Fin 4,
        starRingEnd ℂ (x p) * ((((V.e (k₂ p) c : ℝ) : ℂ) * ((V.e (k₂ q) c : ℝ) : ℂ)) * Tψ p.1 q.1 * x q) := by
    trans (∑ p : Sn × Fin 4, ∑ q : Sn × Fin 4, ∑ c : Fin 6,
        starRingEnd ℂ (x p) * ((((V.e (k₂ p) c : ℝ) : ℂ) * ((V.e (k₂ q) c : ℝ) : ℂ)) * Tψ p.1 q.1 * x q))
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hinner6 p q, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Sn × Fin 4))) (t := (Finset.univ : Finset (Fin 6)))]
  rw [hLHS]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  symm; rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [map_mul, Complex.conj_ofReal]; dsimp [Tψ]; ring

private lemma slot_psi_int_eq {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    (y : Sn → ℂ) (φy : 𝓢(E2, ℂ)) (hφys : HasCompactSupport φy)
    (hφy_eq : ∀ ξ, φy ξ = ((ψ ξ : ℝ) : ℂ) * starRingEnd ℂ
      (∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) :
    ((∫ ξ : E2, ψ ξ * ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i * (𝓕 φy) (D.transverse i.1) := by
  let gSum : E2 → ℂ := fun ξ =>
    ∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous gSum :=
    continuous_sum_finset_V Finset.univ fun i _ => continuous_const.mul (Continuous.cexp (by fun_prop))
  have hterm : ∀ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i * (𝓕 φy) (D.transverse i.1) =
      ∫ ξ : E2, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φy ξ := fun i => by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [smul_eq_mul, real_inner_comm]; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← integral_sum_finset_V Finset.univ]
  · have hrew : (fun ξ : E2 => ∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * φy ξ) =
      fun ξ : E2 => ((ψ ξ * ‖gSum ξ‖ ^ 2 : ℝ) : ℂ) := by
      funext ξ; rw [← Finset.sum_mul, hφy_eq ξ]
      have h1 : gSum ξ * (((ψ ξ : ℝ) : ℂ) * starRingEnd ℂ (gSum ξ)) =
          ((ψ ξ : ℝ) : ℂ) * (gSum ξ * starRingEnd ℂ (gSum ξ)) := by ring
      change gSum ξ * (((ψ ξ : ℝ) : ℂ) * starRingEnd ℂ (gSum ξ)) = _
      rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [hrew]
    have hint_r : Integrable (fun ξ : E2 => ψ ξ * ‖gSum ξ‖ ^ 2) volume :=
      (hψ_smooth.continuous.mul (hg_cont.norm.pow 2)).integrable_of_hasCompactSupport hψ_supp.mul_right
    exact (Complex.ofRealCLM.integral_comp_comm hint_r).symm
  · intro i _
    exact (((continuous_const.mul (Continuous.cexp (by fun_prop))).mul φy.continuous).integrable_of_hasCompactSupport
      hφys.mul_left)

private def slotModSchwartz {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ) (y : Sn → ℂ) : 𝓢(E2, ℂ) :=
  let g : E2 → ℂ := fun ξ => ∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
    Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hg : ContDiff ℝ ∞ g := by
    refine ContDiff.sum fun i _ => contDiff_const.mul (ContDiff.cexp ?_)
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (D.transverse i.1)).contDiff)).mul contDiff_const
  (HasCompactSupport.mul_right (f' := fun ξ => starRingEnd ℂ (g ξ)) (hψ_supp.comp_left Complex.ofReal_zero)).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp hψ_smooth).mul (Complex.conjCLE.contDiff.comp hg))

private lemma slotModSchwartz_apply {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ) (y : Sn → ℂ) (ξ : E2) :
    slotModSchwartz D Sn ψ hψ_supp hψ_smooth y ξ =
      ((ψ ξ : ℝ) : ℂ) * starRingEnd ℂ
        (∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := rfl

private lemma slotModSchwartz_hasCompactSupport {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ) (y : Sn → ℂ) :
    HasCompactSupport (slotModSchwartz D Sn ψ hψ_supp hψ_smooth y) :=
  HasCompactSupport.mul_right (hψ_supp.comp_left Complex.ofReal_zero)

private lemma slotModSchwartz_tsupport {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    {s : ℝ} (hψ_ball : tsupport ψ ⊆ Metric.ball (0 : E2) s) (y : Sn → ℂ) :
    tsupport (slotModSchwartz D Sn ψ hψ_supp hψ_smooth y) ⊆ Metric.ball (0 : E2) s := fun _ hξ =>
  hψ_ball (tsupport_comp_subset Complex.ofReal_zero ψ (tsupport_mul_subset_left hξ))

private lemma slotModSchwartz_norm_sq_le {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_bd : ∀ ξ, 0 ≤ ψ ξ ∧ ψ ξ ≤ 1) (y : Sn → ℂ) :
    ∫ ξ : E2, ‖slotModSchwartz D Sn ψ hψ_supp hψ_smooth y ξ‖ ^ 2 ≤
      ∫ ξ : E2, ψ ξ * ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have hcs : HasCompactSupport (fun ξ : E2 => ‖slotModSchwartz D Sn ψ hψ_supp hψ_smooth y ξ‖ ^ 2) :=
    (slotModSchwartz_hasCompactSupport D Sn ψ hψ_supp hψ_smooth y).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by norm_num)
  have hg_cont : Continuous (fun ξ : E2 => ∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y i *
      Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
    continuous_sum_finset_V Finset.univ fun i _ => continuous_const.mul (Continuous.cexp (by fun_prop))
  refine integral_mono (((slotModSchwartz D Sn ψ hψ_supp hψ_smooth y).continuous.norm.pow 2).integrable_of_hasCompactSupport hcs)
    ((hψ_smooth.continuous.mul (hg_cont.norm.pow 2)).integrable_of_hasCompactSupport hψ_supp.mul_right)
    fun ξ => ?_
  change ‖((ψ ξ : ℝ) : ℂ) * starRingEnd ℂ _‖ ^ 2 ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_bd ξ).1, Complex.norm_conj, mul_pow]
  have h0 := (hψ_bd ξ).1; have h1 := (hψ_bd ξ).2
  exact mul_le_mul_of_nonneg_right (by nlinarith [h0, h1]) (sq_nonneg _)

private lemma exists_slotModSchwartz_family {ι : Type*} {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    {s : ℝ} (hψ_ball : tsupport ψ ⊆ Metric.ball (0 : E2) s) (hψ_bd : ∀ ξ, 0 ≤ ψ ξ ∧ ψ ξ ≤ 1)
    (y : ι → Sn → ℂ) :
    ∃ φ : ι → 𝓢(E2, ℂ),
      (∀ a, HasCompactSupport (φ a)) ∧
      (∀ a, tsupport (φ a) ⊆ Metric.ball (0 : E2) s) ∧
      (∀ a ξ, φ a ξ = ((ψ ξ : ℝ) : ℂ) * starRingEnd ℂ
        (∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y a i *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) ∧
      (∀ a, ∫ ξ : E2, ‖φ a ξ‖ ^ 2 ≤
        ∫ ξ : E2, ψ ξ * ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * y a i *
          Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2) :=
  ⟨fun a => slotModSchwartz D Sn ψ hψ_supp hψ_smooth (y a),
    fun a => slotModSchwartz_hasCompactSupport D Sn ψ hψ_supp hψ_smooth (y a),
    fun a => slotModSchwartz_tsupport D Sn ψ hψ_supp hψ_smooth hψ_ball (y a),
    fun a => slotModSchwartz_apply D Sn ψ hψ_supp hψ_smooth (y a),
    fun a => slotModSchwartz_norm_sq_le D Sn ψ hψ_supp hψ_smooth hψ_bd (y a)⟩

private lemma slot_cauchy_schwarz_step {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ p, 0 ≤ w p) (x α β : ι → ℂ)
    {IA IC : ℝ} (hIA_nn : 0 ≤ IA) (hIC_nn : 0 ≤ IC)
    (hIA_sum : ((IA : ℝ) : ℂ) = ∑ p : ι, x p * (((Real.sqrt (w p) : ℝ) : ℂ) * α p))
    (hIC_sum : ((IC : ℝ) : ℂ) = ∑ p : ι, x p * (((Real.sqrt (w p) : ℝ) : ℂ) * β p))
    (hnorm_sum_le : ∑ p : ι, w p * ‖α p + β p‖ ^ 2 ≤ IA + IC) :
    IA + IC ≤ ∑ p : ι, ‖x p‖ ^ 2 := by
  have hsum_eq : (((IA + IC : ℝ) : ℂ)) =
      ∑ p : ι, x p * (((Real.sqrt (w p) : ℝ) : ℂ) * (α p + β p)) := by
    rw [Complex.ofReal_add, hIA_sum, hIC_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hcs : (IA + IC) ^ 2 ≤ (∑ p : ι, ‖x p‖ ^ 2) * (∑ p : ι, w p * ‖α p + β p‖ ^ 2) := by
    have hnorm_I : IA + IC = ‖((IA + IC : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (add_nonneg hIA_nn hIC_nn)]
    rw [hnorm_I, hsum_eq]
    have htri : ‖∑ p : ι, x p * (((Real.sqrt (w p) : ℝ) : ℂ) * (α p + β p))‖ ≤
        ∑ p : ι, ‖x p‖ * (Real.sqrt (w p) * ‖α p + β p‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) ?_
    have hsq_eq : (∑ p : ι, (Real.sqrt (w p) * ‖α p + β p‖) ^ 2) =
        ∑ p : ι, w p * ‖α p + β p‖ ^ 2 :=
      Finset.sum_congr rfl fun p _ => by rw [mul_pow, Real.sq_sqrt (hw p)]
    rw [← hsq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖x p‖)
      (fun p => Real.sqrt (w p) * ‖α p + β p‖)
  have hI_sq : (IA + IC) ^ 2 ≤ (∑ p : ι, ‖x p‖ ^ 2) * (IA + IC) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hnorm_sum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  by_cases h0 : IA + IC = 0
  · rw [h0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hI_sq)
      (lt_of_le_of_ne (add_nonneg hIA_nn hIC_nn) (Ne.symm h0))

private lemma slot_IA_sum_eq {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    {n' m' : ℕ} (V : PartVVectors.CycleVectorData n' m')
    (k₂ : Sn × Fin 4 → ZMod (2 * n'))
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    (x : Sn × Fin 4 → ℂ)
    (φA : Fin 6 → 𝓢(E2, ℂ)) (hφA_supp : ∀ c, HasCompactSupport (φA c))
    (hφA_apply : ∀ c ξ, φA c ξ = ((ψ ξ : ℝ) : ℂ) * starRingEnd ℂ
      (∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)) *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) :
    ((∑ c : Fin 6, ∫ ξ : E2, ψ ξ * ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)) *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Sn × Fin 4, x p * (((Real.sqrt (PartIIHorizontal.layerWeight D p.1.1) : ℝ) : ℂ) *
        (∑ c : Fin 6, ((V.e (k₂ p) c : ℝ) : ℂ) * (𝓕 (φA c)) (D.transverse p.1.1))) := by
  rw [Complex.ofReal_sum]
  have hstep : ∀ c : Fin 6,
      ((∫ ξ : E2, ψ ξ * ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)) *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)) *
        (𝓕 (φA c)) (D.transverse i.1) :=
    fun c => slot_psi_int_eq D Sn ψ hψ_supp hψ_smooth _ (φA c) (hφA_supp c) (hφA_apply c)
  simp_rw [hstep]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (∑ c : Fin 6, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
      (∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)) *
      (𝓕 (φA c)) (D.transverse i.1)) =
      ∑ c : Fin 6, ∑ r : Fin 4, x (i, r) * (((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (((V.e (k₂ (i, r)) c : ℝ) : ℂ) * (𝓕 (φA c)) (D.transverse i.1))) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum, Finset.mul_sum]

private lemma slot_IC_sum_eq {X : Config} (D : PlanarLayerDecomp X) (Sn : Finset D.Layer)
    {n' : ℕ} [NeZero (2 * n')] (dir : ZMod (2 * n') → E2)
    (k₂ : Sn × Fin 4 → ZMod (2 * n'))
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    (x : Sn × Fin 4 → ℂ)
    (φC : ZMod (2 * n') → 𝓢(E2, ℂ)) (hφC_supp : ∀ k, HasCompactSupport (φC k))
    (hφC_apply : ∀ k ξ, φC k ξ = ((ψ ξ : ℝ) : ℂ) * starRingEnd ℂ
      (∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (∑ r : Fin 4, if k₂ (i, r) = k then
          starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ (i, r))) i.1) * x (i, r) else 0) *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I))) :
    ((∑ k : ZMod (2 * n'), ∫ ξ : E2, ψ ξ * ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (∑ r : Fin 4, if k₂ (i, r) = k then
          starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ (i, r))) i.1) * x (i, r) else 0) *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : Sn × Fin 4, x p * (((Real.sqrt (PartIIHorizontal.layerWeight D p.1.1) : ℝ) : ℂ) *
        (starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p)) p.1.1) *
          (𝓕 (φC (k₂ p))) (D.transverse p.1.1))) := by
  rw [Complex.ofReal_sum]
  have hstep : ∀ k : ZMod (2 * n'),
      ((∫ ξ : E2, ψ ξ * ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (∑ r : Fin 4, if k₂ (i, r) = k then
          starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ (i, r))) i.1) * x (i, r) else 0) *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
        (∑ r : Fin 4, if k₂ (i, r) = k then
          starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ (i, r))) i.1) * x (i, r) else 0) *
        (𝓕 (φC k)) (D.transverse i.1) :=
    fun k => slot_psi_int_eq D Sn ψ hψ_supp hψ_smooth _ (φC k) (hφC_supp k) (hφC_apply k)
  simp_rw [hstep]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (∑ k : ZMod (2 * n'), ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
      (∑ r : Fin 4, if k₂ (i, r) = k then
        starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ (i, r))) i.1) * x (i, r) else 0) *
      (𝓕 (φC k)) (D.transverse i.1)) =
      ∑ k : ZMod (2 * n'), ∑ r : Fin 4,
        if k₂ (i, r) = k then x (i, r) * (((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) *
          (starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ (i, r))) i.1) *
            (𝓕 (φC k)) (D.transverse i.1))) else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => by
    rw [Finset.sum_eq_single (k₂ (i, r))]
    · rw [ite_eq_left rfl]
    · intro k _ hk; exact ite_eq_right (Ne.symm hk)
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma slot_sum_norm_sq_le {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {u y : ℝ} (hu_pos : 0 < u) (hy_pos : 0 < y) (hy_lt1 : y < 1)
    (hw_const : ∀ l : D.Layer, PartIIHorizontal.layerWeight D l = u⁻¹)
    {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')] (hm' : 0 < m') (h3m : 3 * m' < n')
    (V : PartVVectors.CycleVectorData n' m')
    (dir : ZMod (2 * n') → E2) (hdir_ne : ∀ k, dir k ≠ 0) (hdir_norm : ∀ k, ‖dir k‖ = Real.sqrt y)
    (S : Set D.Layer) (typeOf : D.Layer → ZMod n')
    (hdir_iff : ∀ k l, dir k ∈ DualLattice2 (D.basis l) ↔
      l ∈ S ∧ (typeOf l = qMod n' k ∨ typeOf l = qMod n' (k - (m' : ZMod (2 * n')))))
    (Sn : Finset D.Layer) (hSn_sub : ∀ l ∈ Sn, l ∈ S)
    {s : ℝ} (hs1 : s ≤ 1 / 2) (h2s : 2 * s ≤ Real.sqrt (1 - y))
    (φA : Fin 6 → 𝓢(E2, ℂ)) (hφA_supp : ∀ c, HasCompactSupport (φA c))
    (hφA_ball : ∀ c, tsupport (φA c) ⊆ Metric.ball (0 : E2) s)
    (φC : ZMod (2 * n') → 𝓢(E2, ℂ)) (hφC_supp : ∀ k, HasCompactSupport (φC k))
    (hφC_ball : ∀ k, tsupport (φC k) ⊆ Metric.ball (0 : E2) s)
    {IA IC : ℝ}
    (hφA_le : ∑ c : Fin 6, ∫ ξ : E2, ‖φA c ξ‖ ^ 2 ≤ IA)
    (hφC_le : ∑ k : ZMod (2 * n'), ∫ ξ : E2, ‖φC k ξ‖ ^ 2 ≤ IC) :
    ∑ p : Sn × Fin 4, PartIIHorizontal.layerWeight D p.1.1 *
      ‖(∑ c : Fin 6, ((V.e (slot2 n' m' (typeOf p.1.1) p.2) c : ℝ) : ℂ) * (𝓕 (φA c)) (D.transverse p.1.1)) +
        starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (slot2 n' m' (typeOf p.1.1) p.2)) p.1.1) *
          (𝓕 (φC (slot2 n' m' (typeOf p.1.1) p.2))) (D.transverse p.1.1)‖ ^ 2 ≤ IA + IC := by
  let fA : Fin 6 → E2 → ℂ := fun c => (𝓕 (φA c) : 𝓢(E2, ℂ))
  let fC : ZMod (2 * n') → E2 → ℂ := fun k => (𝓕 (φC k) : 𝓢(E2, ℂ))
  let αl : D.Layer → Fin 4 → ℂ := fun l r =>
    ∑ c : Fin 6, ((V.e (slot2 n' m' (typeOf l) r) c : ℝ) : ℂ) * fA c (D.transverse l)
  let βl : D.Layer → Fin 4 → ℂ := fun l r =>
    starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (slot2 n' m' (typeOf l) r)) l) *
      fC (slot2 n' m' (typeOf l) r) (D.transverse l)
  let Ftot : D.Layer → ℝ := fun l =>
    (∑ c : Fin 6, PartIIHorizontal.layerWeight D l * ‖fA c (D.transverse l)‖ ^ 2) +
    (∑ k : ZMod (2 * n'), PartIIHorizontal.layerWeight D l * ‖fC k (D.transverse l)‖ ^ 2) +
    2 * ∑ k : ZMod (2 * n'), ∑ c : Fin 6,
      V.e k c * ((PartIIHorizontal.layerWeight D l : ℂ) * SpectralTools.indMark D (dir k) l *
        (fA c (D.transverse l) * starRingEnd ℂ (fC k (D.transverse l)))).re
  have hFtot_ge_on_S : ∀ l : D.Layer, l ∈ S →
      PartIIHorizontal.layerWeight D l * ∑ r : Fin 4, ‖αl l r + βl l r‖ ^ 2 ≤ Ftot l := fun l hl =>
    slot_Ftot_dom_on_S hu_pos hw_const hm' h3m V dir S typeOf hdir_iff fA fC l hl
  have hFtot_nn : ∀ l : D.Layer, 0 ≤ Ftot l := fun l => by
    by_cases hl : l ∈ S
    · exact le_trans (mul_nonneg (by rw [hw_const]; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (hFtot_ge_on_S l hl)
    · have hzero : ∀ k : ZMod (2 * n'), SpectralTools.indMark D (dir k) l = 0 := fun k => by
        dsimp [SpectralTools.indMark]; exact ite_eq_right fun hm => hl ((hdir_iff k l).mp hm).1
      dsimp [Ftot]; simp_rw [hzero]; simp only [mul_zero, zero_mul, Complex.zero_re, Finset.sum_const_zero, add_zero]
      exact add_nonneg
        (Finset.sum_nonneg fun _ _ => mul_nonneg (by rw [hw_const]; positivity) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => mul_nonneg (by rw [hw_const]; positivity) (sq_nonneg _))
  have hFtot_hasSum : HasSum Ftot
      ((∑ c : Fin 6, ∫ ξ : E2, ‖φA c ξ‖ ^ 2) + (∑ k : ZMod (2 * n'), ∫ ξ : E2, ‖φC k ξ‖ ^ 2)) :=
    slot_Ftot_hasSum td hy_pos hy_lt1 hs1 h2s V dir hdir_ne hdir_norm φA hφA_supp hφA_ball φC hφC_supp hφC_ball
  have hstep1 : ∑ p : Sn × Fin 4, PartIIHorizontal.layerWeight D p.1.1 * ‖αl p.1.1 p.2 + βl p.1.1 p.2‖ ^ 2 =
      ∑ l ∈ Sn, PartIIHorizontal.layerWeight D l * ∑ r : Fin 4, ‖αl l r + βl l r‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_coe_sort Sn (fun l => ∑ r : Fin 4, PartIIHorizontal.layerWeight D l * ‖αl l r + βl l r‖ ^ 2)]
    exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
  have hstep2 : ∑ l ∈ Sn, PartIIHorizontal.layerWeight D l * ∑ r : Fin 4, ‖αl l r + βl l r‖ ^ 2 ≤
      ∑ l ∈ Sn, Ftot l := Finset.sum_le_sum fun l hl => hFtot_ge_on_S l (hSn_sub l hl)
  have hstep3 : ∑ l ∈ Sn, Ftot l ≤
      (∑ c : Fin 6, ∫ ξ : E2, ‖φA c ξ‖ ^ 2) + (∑ k : ZMod (2 * n'), ∫ ξ : E2, ‖φC k ξ‖ ^ 2) :=
    sum_le_hasSum Sn (fun l _ => hFtot_nn l) hFtot_hasSum
  exact le_trans (le_of_eq hstep1) (le_trans hstep2 (le_trans hstep3 (add_le_add hφA_le hφC_le)))

private lemma one_sub_slotMatA_sub_slotMatC_posSemidef {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {u y : ℝ} (hu_pos : 0 < u) (hy_pos : 0 < y) (hy_lt1 : y < 1)
    (hw_const : ∀ l : D.Layer, PartIIHorizontal.layerWeight D l = u⁻¹)
    {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')] (hm' : 0 < m') (h3m : 3 * m' < n')
    (V : PartVVectors.CycleVectorData n' m')
    (dir : ZMod (2 * n') → E2) (hdir_ne : ∀ k, dir k ≠ 0) (hdir_norm : ∀ k, ‖dir k‖ = Real.sqrt y)
    (S : Set D.Layer) (typeOf : D.Layer → ZMod n')
    (hdir_iff : ∀ k l, dir k ∈ DualLattice2 (D.basis l) ↔
      l ∈ S ∧ (typeOf l = qMod n' k ∨ typeOf l = qMod n' (k - (m' : ZMod (2 * n')))))
    (Sn : Finset D.Layer) (hSn_sub : ∀ l ∈ Sn, l ∈ S)
    {s : ℝ} (_hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (h2s : 2 * s ≤ Real.sqrt (1 - y))
    (ψ : E2 → ℝ) (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_ball : tsupport ψ ⊆ Metric.ball (0 : E2) s) (hψ_bd : ∀ ξ, 0 ≤ ψ ξ ∧ ψ ξ ≤ 1) :
    let k₂ : Sn × Fin 4 → ZMod (2 * n') := fun p => slot2 n' m' (typeOf p.1.1) p.2
    (1 - slotMatA D Sn V k₂ ψ - slotMatBlock D Sn k₂ dir ψ).PosSemidef := by
  intro k₂
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · exact (Matrix.isHermitian_one.sub (slotMatA_isHermitian D Sn V k₂ ψ)).sub
      (slotMatBlock_isHermitian D Sn k₂ dir ψ)
  · intro x
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub]
    let uA : Fin 6 → Sn → ℂ := fun c i =>
      ∑ r : Fin 4, ((V.e (k₂ (i, r)) c : ℝ) : ℂ) * x (i, r)
    let vC : ZMod (2 * n') → Sn → ℂ := fun k i =>
      ∑ r : Fin 4, if k₂ (i, r) = k then
        starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ (i, r))) i.1) * x (i, r) else 0
    obtain ⟨φA, hφA_supp, hφA_ball, hφA_apply, hφA_le_pt⟩ :=
      exists_slotModSchwartz_family D Sn ψ hψ_supp hψ_smooth hψ_ball hψ_bd uA
    obtain ⟨φC, hφC_supp, hφC_ball, hφC_apply, hφC_le_pt⟩ :=
      exists_slotModSchwartz_family D Sn ψ hψ_supp hψ_smooth hψ_ball hψ_bd vC
    let IA : ℝ := ∑ c : Fin 6, ∫ ξ : E2, ψ ξ *
      ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * uA c i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2
    let IC : ℝ := ∑ k : ZMod (2 * n'), ∫ ξ : E2, ψ ξ *
      ‖∑ i : Sn, ((Real.sqrt (PartIIHorizontal.layerWeight D i.1) : ℝ) : ℂ) * vC k i *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse i.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2
    have hIA_nn : 0 ≤ IA := Finset.sum_nonneg fun _ _ => integral_nonneg fun ξ => mul_nonneg (hψ_bd ξ).1 (sq_nonneg _)
    have hIC_nn : 0 ≤ IC := Finset.sum_nonneg fun _ _ => integral_nonneg fun ξ => mul_nonneg (hψ_bd ξ).1 (sq_nonneg _)
    have hqA_eq : star x ⬝ᵥ slotMatA D Sn V k₂ ψ *ᵥ x = ((IA : ℝ) : ℂ) := by
      rw [slotMatA_quadForm D Sn V k₂ ψ x, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun c _ =>
        SpectralTools.samplingGram_quadForm D Sn ψ hψ_smooth.continuous hψ_supp (uA c)
    have hqC_eq : star x ⬝ᵥ slotMatBlock D Sn k₂ dir ψ *ᵥ x = ((IC : ℝ) : ℂ) := by
      rw [slotMatBlock_quadForm D Sn k₂ dir ψ x, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ =>
        SpectralTools.samplingGram_quadForm D Sn ψ hψ_smooth.continuous hψ_supp (vC k)
    let fA : Fin 6 → E2 → ℂ := fun c => (𝓕 (φA c) : 𝓢(E2, ℂ))
    let fC : ZMod (2 * n') → E2 → ℂ := fun k => (𝓕 (φC k) : 𝓢(E2, ℂ))
    have hIA_sum : ((IA : ℝ) : ℂ) = ∑ p : Sn × Fin 4, x p * (((Real.sqrt (PartIIHorizontal.layerWeight D p.1.1) : ℝ) : ℂ) *
        (∑ c : Fin 6, ((V.e (k₂ p) c : ℝ) : ℂ) * fA c (D.transverse p.1.1))) :=
      slot_IA_sum_eq D Sn V k₂ ψ hψ_supp hψ_smooth x φA hφA_supp hφA_apply
    have hIC_sum : ((IC : ℝ) : ℂ) = ∑ p : Sn × Fin 4, x p * (((Real.sqrt (PartIIHorizontal.layerWeight D p.1.1) : ℝ) : ℂ) *
        (starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p)) p.1.1) *
          fC (k₂ p) (D.transverse p.1.1))) :=
      slot_IC_sum_eq D Sn dir k₂ ψ hψ_supp hψ_smooth x φC hφC_supp hφC_apply
    have hnorm_sum_le : ∑ p : Sn × Fin 4, PartIIHorizontal.layerWeight D p.1.1 *
        ‖(∑ c : Fin 6, ((V.e (k₂ p) c : ℝ) : ℂ) * fA c (D.transverse p.1.1)) +
          starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p)) p.1.1) *
            fC (k₂ p) (D.transverse p.1.1)‖ ^ 2 ≤ IA + IC :=
      slot_sum_norm_sq_le td hu_pos hy_pos hy_lt1 hw_const hm' h3m V dir hdir_ne hdir_norm
        S typeOf hdir_iff Sn hSn_sub hs1 h2s φA hφA_supp hφA_ball φC hφC_supp hφC_ball
        (IA := IA) (IC := IC) (Finset.sum_le_sum fun c _ => hφA_le_pt c) (Finset.sum_le_sum fun k _ => hφC_le_pt k)
    have hIA_IC_le : IA + IC ≤ ∑ p : Sn × Fin 4, ‖x p‖ ^ 2 :=
      slot_cauchy_schwarz_step (fun p : Sn × Fin 4 => PartIIHorizontal.layerWeight D p.1.1)
        (fun p => by rw [hw_const]; positivity) x
        (fun p => ∑ c : Fin 6, ((V.e (k₂ p) c : ℝ) : ℂ) * fA c (D.transverse p.1.1))
        (fun p => starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p)) p.1.1) *
          fC (k₂ p) (D.transverse p.1.1))
        hIA_nn hIC_nn hIA_sum hIC_sum hnorm_sum_le
    have hxx : star x ⬝ᵥ x = ((∑ p : Sn × Fin 4, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hxx, hqA_eq, hqC_eq, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.le_def]
    exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; rw [sub_sub]; exact sub_nonneg.mpr hIA_IC_le,
      by simp only [Complex.zero_im, Complex.ofReal_im]⟩

private lemma slotMatBC_trace_re {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (Sn : Finset D.Layer)
    {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')] (hm' : 0 < m') (h3m : 3 * m' < n')
    (dir : ZMod (2 * n') → E2) (typeOf : D.Layer → ZMod n')
    (φ ψ : E2 → ℝ) (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    let k₁ : Sn × Fin 4 → ZMod (2 * n') := fun p => slot1 n' m' (typeOf p.1.1) p.2
    let k₂ : Sn × Fin 4 → ZMod (2 * n') := fun p => slot2 n' m' (typeOf p.1.1) p.2
    (slotMatBlock D Sn k₁ dir φ * slotMatBlock D Sn k₂ dir ψ).trace.re =
      ∑ t : ZMod n', ∑ r : Fin 4,
        ∫ ξ : E2, (∫ v : E2, φ v * ψ (v - ξ)) *
          ‖∑ l ∈ Sn.filter (fun l => typeOf l = t),
            (PartIIHorizontal.layerWeight D l : ℂ) *
              PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
  intro k₁ k₂
  let B := slotMatBlock D Sn k₁ dir φ
  let C := slotMatBlock D Sn k₂ dir ψ
  let Tφ := SpectralTools.samplingGram D Sn φ
  let Tψ := SpectralTools.samplingGram D Sn ψ
  have hpart : ∀ g : Sn → ℂ, (∑ i : Sn, g i) =
      ∑ t : ZMod n', ∑ i : Sn.filter (fun l => typeOf l = t), g ⟨i.1, (Finset.mem_filter.mp i.2).1⟩ := fun g => by
    let g' : D.Layer → ℂ := fun l => if h : l ∈ Sn then g ⟨l, h⟩ else 0
    have h1 : (∑ i : Sn, g i) = ∑ l ∈ Sn, g' l := by
      rw [← Finset.sum_coe_sort Sn g']
      refine Finset.sum_congr rfl fun i _ => by simp [g', i.2]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Sn) (t := (Finset.univ : Finset (ZMod n')))
      (g := typeOf) (fun _ _ => Finset.mem_univ _) g']
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_coe_sort (Sn.filter (fun l => typeOf l = t)) g']
    refine Finset.sum_congr rfl fun i _ => by
      have hi : i.1 ∈ Sn := (Finset.mem_filter.mp i.2).1
      simp [g', hi]
  have htr_expand : (B * C).trace = ∑ t : ZMod n', ∑ r : Fin 4,
      let Ft := Sn.filter (fun l => typeOf l = t)
      let W : Matrix Ft Ft ℂ := Matrix.diagonal (fun i : Ft =>
        PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)) i.1)
      ((SpectralTools.samplingGram D Ft φ) * (W * SpectralTools.samplingGram D Ft ψ * Wᴴ)).trace := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply]
    have hterm_eq : ∀ p q : Sn × Fin 4, B p q * C q p =
        if typeOf p.1.1 = typeOf q.1.1 ∧ p.2 = q.2 then
          Tφ p.1 q.1 * (PartIIHorizontal.layerMark D (dir (k₂ q) - dir (k₁ q)) q.1.1 * Tψ q.1 p.1 *
            starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p) - dir (k₁ p)) p.1.1))
        else 0 := fun p q => by
      dsimp [B, C, slotMatBlock]
      by_cases h1 : k₁ p = k₁ q
      · by_cases h2 : k₂ q = k₂ p
        · obtain ⟨ht, hr⟩ := slot_pair_inj hm' h3m h1 h2.symm
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨ht, hr⟩]
          have hm_q : starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₁ q)) q.1.1) *
              PartIIHorizontal.layerMark D (dir (k₂ q)) q.1.1 =
              PartIIHorizontal.layerMark D (dir (k₂ q) - dir (k₁ q)) q.1.1 := by
            rw [mul_comm]; exact SpectralTools.layerMark_mul_conj D _ _ _
          have hm_p : PartIIHorizontal.layerMark D (dir (k₁ p)) p.1.1 *
              starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p)) p.1.1) =
              starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p) - dir (k₁ p)) p.1.1) := by
            rw [← SpectralTools.layerMark_mul_conj D (dir (k₂ p)) (dir (k₁ p)) p.1.1,
              map_mul, Complex.conj_conj]; ring
          change (PartIIHorizontal.layerMark D (dir (k₁ p)) p.1.1 *
              starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₁ q)) q.1.1) * Tφ p.1 q.1) *
            (PartIIHorizontal.layerMark D (dir (k₂ q)) q.1.1 *
              starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p)) p.1.1) * Tψ q.1 p.1) = _
          linear_combination (Tφ p.1 q.1 * Tψ q.1 p.1 *
              (PartIIHorizontal.layerMark D (dir (k₁ p)) p.1.1 * starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₂ p)) p.1.1))) * hm_q +
            (Tφ p.1 q.1 * Tψ q.1 p.1 * PartIIHorizontal.layerMark D (dir (k₂ q) - dir (k₁ q)) q.1.1) * hm_p
        · have hnot : ¬ (typeOf p.1.1 = typeOf q.1.1 ∧ p.2 = q.2) := fun ⟨ht, hr⟩ => h2 (by dsimp [k₂]; rw [ht, hr])
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hnot, mul_zero]
      · have hnot : ¬ (typeOf p.1.1 = typeOf q.1.1 ∧ p.2 = q.2) := fun ⟨ht, hr⟩ => h1 (by dsimp [k₁]; rw [ht, hr])
        rw [ite_eq_right h1, ite_eq_right hnot, zero_mul]
    simp_rw [hterm_eq]
    rw [Fintype.sum_prod_type, hpart]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_t : typeOf i.1 = t := (Finset.mem_filter.mp i.2).2
    rw [Fintype.sum_prod_type, hpart, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hj_t : typeOf j.1 = t := (Finset.mem_filter.mp j.2).2
      rw [Finset.sum_eq_single r]
      · rw [ite_eq_left ⟨hi_t.trans hj_t.symm, rfl⟩]
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Complex.star_def,
          k₁, k₂, hi_t, hj_t, Tφ, Tψ, SpectralTools.samplingGram]
      · intro r' _ hr'; rw [ite_eq_right (fun h => hr' h.2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r' _ => ?_
      have hj_t' : typeOf j.1 = t' := (Finset.mem_filter.mp j.2).2
      rw [ite_eq_right (fun h => ht' (hj_t'.symm.trans (h.1.symm.trans hi_t)))]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr_expand, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hm := SpectralTools.samplingGram_mod_mul_trace_re td (Sn.filter (fun l => typeOf l = t))
    φ ψ hφc hφs hψc hψs (PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)))
  rw [hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
  congr 1; congr 1; push_cast; ring

private lemma slotMatAB_trace_re {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D) (Sn : Finset D.Layer)
    {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')] (hm' : 0 < m') (h3m : 3 * m' < n')
    (V : PartVVectors.CycleVectorData n' m')
    (dir : ZMod (2 * n') → E2) (S : Set D.Layer) (typeOf : D.Layer → ZMod n')
    (hdir_iff : ∀ k l, dir k ∈ DualLattice2 (D.basis l) ↔
      l ∈ S ∧ (typeOf l = qMod n' k ∨ typeOf l = qMod n' (k - (m' : ZMod (2 * n')))))
    (hSn_sub : ∀ l ∈ Sn, l ∈ S)
    (φ ψ : E2 → ℝ) (hφc : Continuous φ) (hφs : HasCompactSupport φ)
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    let k₁ : Sn × Fin 4 → ZMod (2 * n') := fun p => slot1 n' m' (typeOf p.1.1) p.2
    let k₂ : Sn × Fin 4 → ZMod (2 * n') := fun p => slot2 n' m' (typeOf p.1.1) p.2
    (slotMatA D Sn V k₂ ψ * slotMatBlock D Sn k₁ dir φ).trace.re =
      V.d * (∑ k : ZMod (2 * n'),
        ∫ ξ : E2, (∫ v : E2, ψ v * φ (v - ξ)) *
          ‖∑ l ∈ Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
            (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (dir k) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) +
      (1 - V.d) * (∑ k : ZMod (2 * n'),
        ∫ ξ : E2, (∫ v : E2, ψ v * φ (v - ξ)) *
          ‖∑ l ∈ Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
            (PartIIHorizontal.layerWeight D l : ℂ) *
              ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
              PartIIHorizontal.layerMark D (dir k) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) := by
  intro k₁ k₂
  let A := slotMatA D Sn V k₂ ψ
  let B := slotMatBlock D Sn k₁ dir φ
  let Tφ := SpectralTools.samplingGram D Sn φ
  let Tψ := SpectralTools.samplingGram D Sn ψ
  have htr_c : (A * B).trace = ∑ k : ZMod (2 * n'),
      let Fk := Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l))
      let W₁ : Matrix Fk Fk ℂ := Matrix.diagonal (fun i : Fk => PartIIHorizontal.layerMark D (dir k) i.1)
      let W₂ : Matrix Fk Fk ℂ := Matrix.diagonal (fun i : Fk =>
        ((if typeOf i.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) * PartIIHorizontal.layerMark D (dir k) i.1)
      ((V.d : ℂ) * ((SpectralTools.samplingGram D Fk ψ) * (W₁ * SpectralTools.samplingGram D Fk φ * W₁ᴴ)).trace +
       ((1 - V.d : ℝ) : ℂ) * ((SpectralTools.samplingGram D Fk ψ) * (W₂ * SpectralTools.samplingGram D Fk φ * W₂ᴴ)).trace) := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply]
    have hsplit : (∑ p : Sn × Fin 4, ∑ q : Sn × Fin 4, A p q * B q p) =
        ∑ k : ZMod (2 * n'), ∑ p : Sn × Fin 4, ∑ q : Sn × Fin 4,
          if k₁ p = k ∧ k₁ q = k then
            ((⟪V.e (k₂ p), V.e (k₂ q)⟫_ℝ : ℝ) : ℂ) * Tψ p.1 q.1 *
              (PartIIHorizontal.layerMark D (dir (k₁ q)) q.1.1 *
                starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₁ p)) p.1.1) * Tφ q.1 p.1)
          else 0 := by
      trans (∑ p : Sn × Fin 4, ∑ q : Sn × Fin 4, ∑ k : ZMod (2 * n'),
          if k₁ p = k ∧ k₁ q = k then
            ((⟪V.e (k₂ p), V.e (k₂ q)⟫_ℝ : ℝ) : ℂ) * Tψ p.1 q.1 *
              (PartIIHorizontal.layerMark D (dir (k₁ q)) q.1.1 *
                starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₁ p)) p.1.1) * Tφ q.1 p.1)
          else 0)
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (k₁ p)]
        · dsimp [A, B, slotMatA, slotMatBlock]
          by_cases h : k₁ q = k₁ p
          · rw [ite_eq_left h, ite_eq_left ⟨rfl, h⟩]
          · rw [ite_eq_right h, ite_eq_right (fun hm => h hm.2), mul_zero]
        · intro k _ hk; rw [ite_eq_right (fun hm => hk hm.1.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Sn × Fin 4))) (t := (Finset.univ : Finset (ZMod (2 * n'))))]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ => ?_
    set Fk := Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l))
    have hproj_sum : ∀ g : Sn → ℂ,
        (∑ p : Sn × Fin 4, if k₁ p = k then g p.1 else 0) =
        ∑ i : Fk, g ⟨i.1, (Finset.mem_filter.mp i.2).1⟩ := fun g => by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Sn, (∑ r : Fin 4, if k₁ (i, r) = k then g i else 0) =
          if dir k ∈ DualLattice2 (D.basis i.1) then g i else 0 := fun i => by
        by_cases hm : dir k ∈ DualLattice2 (D.basis i.1)
        · obtain ⟨r₀, hr₀⟩ := (slot1_mem_iff (typeOf i.1) k).mpr ((hdir_iff k i.1).mp hm).2
          rw [ite_eq_left hm, Finset.sum_eq_single r₀]
          · exact ite_eq_left hr₀
          · intro r _ hne; exact ite_eq_right fun h => hne (slot1_inj hm' h3m (typeOf i.1) (h.trans hr₀.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hm]
          refine Finset.sum_eq_zero fun r _ => ite_eq_right fun h =>
            hm ((hdir_iff k i.1).mpr ⟨hSn_sub i.1 i.2, (slot1_mem_iff (typeOf i.1) k).mp ⟨r, h⟩⟩)
      simp_rw [hinner]
      let g' : D.Layer → ℂ := fun l => if h : l ∈ Sn then g ⟨l, h⟩ else 0
      have h1 : (∑ i : Sn, if dir k ∈ DualLattice2 (D.basis i.1) then g i else 0) =
          ∑ l ∈ Sn, if dir k ∈ DualLattice2 (D.basis l) then g' l else 0 := by
        rw [← Finset.sum_coe_sort Sn (fun l => if dir k ∈ DualLattice2 (D.basis l) then g' l else 0)]
        refine Finset.sum_congr rfl fun i _ => by simp [g', i.2]
      rw [h1, ← Finset.sum_filter, ← Finset.sum_coe_sort Fk g']
      refine Finset.sum_congr rfl fun i _ => by
        have hi : i.1 ∈ Sn := (Finset.mem_filter.mp i.2).1
        simp [g', hi]
    have hinner_p : ∀ p : Sn × Fin 4,
        (∑ q : Sn × Fin 4, if k₁ p = k ∧ k₁ q = k then
            ((⟪V.e (k₂ p), V.e (k₂ q)⟫_ℝ : ℝ) : ℂ) * Tψ p.1 q.1 *
              (PartIIHorizontal.layerMark D (dir (k₁ q)) q.1.1 *
                starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₁ p)) p.1.1) * Tφ q.1 p.1)
          else 0) =
        if k₁ p = k then
          ∑ j : Fk,
            ((V.d : ℂ) + ((1 - V.d : ℝ) : ℂ) *
              (((if typeOf p.1.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
               ((if typeOf j.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ))) *
              Tψ p.1 ⟨j.1, (Finset.mem_filter.mp j.2).1⟩ *
              (PartIIHorizontal.layerMark D (dir k) j.1 *
                starRingEnd ℂ (PartIIHorizontal.layerMark D (dir k) p.1.1) *
                Tφ ⟨j.1, (Finset.mem_filter.mp j.2).1⟩ p.1)
        else 0 := fun p => by
      by_cases hp : k₁ p = k
      · rw [ite_eq_left hp]
        have hq_rew : ∀ q : Sn × Fin 4,
            (if k₁ p = k ∧ k₁ q = k then
              ((⟪V.e (k₂ p), V.e (k₂ q)⟫_ℝ : ℝ) : ℂ) * Tψ p.1 q.1 *
                (PartIIHorizontal.layerMark D (dir (k₁ q)) q.1.1 *
                  starRingEnd ℂ (PartIIHorizontal.layerMark D (dir (k₁ p)) p.1.1) * Tφ q.1 p.1)
            else 0) =
            if k₁ q = k then
              ((V.d : ℂ) + ((1 - V.d : ℝ) : ℂ) *
                (((if typeOf p.1.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
                 ((if typeOf q.1.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ))) *
                Tψ p.1 q.1 * (PartIIHorizontal.layerMark D (dir k) q.1.1 *
                  starRingEnd ℂ (PartIIHorizontal.layerMark D (dir k) p.1.1) * Tφ q.1 p.1)
            else 0 := fun q => by
          by_cases hq : k₁ q = k
          · rw [ite_eq_left ⟨hp, hq⟩, ite_eq_left hq]
            have hinner := slot2_inner_same_slot1 hm' h3m V hp hq
            rw [hp, hq, hinner]; push_cast; rfl
          · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq]
        simp_rw [hq_rew]
        exact hproj_sum (fun j : Sn =>
          ((V.d : ℂ) + ((1 - V.d : ℝ) : ℂ) *
            (((if typeOf p.1.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
             ((if typeOf j.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ))) *
            Tψ p.1 j * (PartIIHorizontal.layerMark D (dir k) j.1 *
              starRingEnd ℂ (PartIIHorizontal.layerMark D (dir k) p.1.1) * Tφ j p.1))
      · rw [ite_eq_right hp]
        exact Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hp h.1
    simp_rw [hinner_p]
    rw [hproj_sum (fun i : Sn =>
      ∑ j : Fk,
        ((V.d : ℂ) + ((1 - V.d : ℝ) : ℂ) *
          (((if typeOf i.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
           ((if typeOf j.1 = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ))) *
          Tψ i ⟨j.1, (Finset.mem_filter.mp j.2).1⟩ *
          (PartIIHorizontal.layerMark D (dir k) j.1 *
            starRingEnd ℂ (PartIIHorizontal.layerMark D (dir k) i.1) *
            Tφ ⟨j.1, (Finset.mem_filter.mp j.2).1⟩ i))]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_apply, Pi.star_apply, Complex.star_def, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_ofReal]
    dsimp only [Tψ, Tφ, SpectralTools.samplingGram]
    ring
  rw [htr_c, Complex.re_sum]
  simp_rw [Complex.add_re, Complex.re_ofReal_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    have hm := SpectralTools.samplingGram_mod_mul_trace_re td (Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l)))
      ψ φ hψc hψs hφc hφs (PartIIHorizontal.layerMark D (dir k))
    rw [hm]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
    congr 1; congr 1; push_cast; ring
  · congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    have hm := SpectralTools.samplingGram_mod_mul_trace_re td (Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l)))
      ψ φ hψc hψs hφc hφs
      (fun l => ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) * PartIIHorizontal.layerMark D (dir k) l)
    rw [hm]; refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
    have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
        (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp]; ring

private lemma slot_operators_finite_bounds {X : Config} {D : PlanarLayerDecomp X}
    (td : PartIIHorizontal.TransverseData D)
    {u y : ℝ} (hu_pos : 0 < u) (hy_pos : 0 < y) (hy_lt1 : y < 1)
    (hw_const : ∀ l : D.Layer, PartIIHorizontal.layerWeight D l = u⁻¹)
    {n' m' : ℕ} [NeZero n'] [NeZero (2 * n')] (hm' : 0 < m') (h3m : 3 * m' < n')
    (V : PartVVectors.CycleVectorData n' m')
    (dir : ZMod (2 * n') → E2) (hdir_ne : ∀ k, dir k ≠ 0) (hdir_norm : ∀ k, ‖dir k‖ = Real.sqrt y)
    (S : Set D.Layer) (typeOf : D.Layer → ZMod n')
    (hdir_iff : ∀ k l, dir k ∈ DualLattice2 (D.basis l) ↔
      l ∈ S ∧ (typeOf l = qMod n' k ∨ typeOf l = qMod n' (k - (m' : ZMod (2 * n')))))
    (Sn : Finset D.Layer) (hSn_sub : ∀ l ∈ Sn, l ∈ S)
    {Z : ℝ} (hZ_pos : 0 < Z) (hZ_def : Z = ∑ l ∈ Sn, PartIIHorizontal.layerWeight D l)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2)
    (φ ψ : E2 → ℝ)
    (hφ_supp : HasCompactSupport φ) (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_ball : tsupport φ ⊆ Metric.ball (0 : E2) (1 / 2)) (hφ_bd : ∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ 1)
    (hψ_supp : HasCompactSupport ψ) (hψ_smooth : ContDiff ℝ ∞ ψ)
    (hψ_ball : tsupport ψ ⊆ Metric.ball (0 : E2) s) (hψ_bd : ∀ ξ, 0 ≤ ψ ξ ∧ ψ ξ ≤ 1) :
    ((∫ u : E2, φ u) + (∫ u : E2, ψ u) - u ≤
      (4 * Z)⁻¹ * ∑ t : ZMod n', ∑ r : Fin 4,
        ∫ ξ : E2, (∫ v : E2, φ v * ψ (v - ξ)) *
          ‖∑ l ∈ Sn.filter (fun l => typeOf l = t),
            (PartIIHorizontal.layerWeight D l : ℂ) *
              PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ∧
    (2 * s ≤ Real.sqrt (1 - y) →
      (∫ u : E2, φ u) + 2 * (∫ u : E2, ψ u) - u ≤
        (4 * Z)⁻¹ * (∑ t : ZMod n', ∑ r : Fin 4,
          ∫ ξ : E2, (∫ v : E2, φ v * ψ (v - ξ)) *
            ‖∑ l ∈ Sn.filter (fun l => typeOf l = t),
              (PartIIHorizontal.layerWeight D l : ℂ) *
                PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) +
        V.d * ((4 * Z)⁻¹ * ∑ k : ZMod (2 * n'),
          ∫ ξ : E2, (∫ v : E2, ψ v * φ (v - ξ)) *
            ‖∑ l ∈ Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
              (PartIIHorizontal.layerWeight D l : ℂ) *
                PartIIHorizontal.layerMark D (dir k) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) +
        (1 - V.d) * ((4 * Z)⁻¹ * ∑ k : ZMod (2 * n'),
          ∫ ξ : E2, (∫ v : E2, ψ v * φ (v - ξ)) *
            ‖∑ l ∈ Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
              (PartIIHorizontal.layerWeight D l : ℂ) *
                ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
                PartIIHorizontal.layerMark D (dir k) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)) := by
  let k₁ : Sn × Fin 4 → ZMod (2 * n') := fun p => slot1 n' m' (typeOf p.1.1) p.2
  let k₂ : Sn × Fin 4 → ZMod (2 * n') := fun p => slot2 n' m' (typeOf p.1.1) p.2
  have hcard : (Fintype.card (Sn × Fin 4) : ℝ) = 4 * u * Z := by
    have hZ_eq : Z = (Sn.card : ℝ) * u⁻¹ := by
      rw [hZ_def]; simp_rw [hw_const]; rw [Finset.sum_const, nsmul_eq_mul]
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    push_cast; rw [hZ_eq]; field_simp [hu_pos.ne']
  have hB_sub := one_sub_slotMatBlock_posSemidef td Sn k₁ dir (fun i => slot1_inj hm' h3m (typeOf i.1))
    φ hφ_supp hφ_smooth hφ_ball hφ_bd
  have hC_sub := one_sub_slotMatBlock_posSemidef td Sn k₂ dir (fun i => slot2_inj hm' h3m (typeOf i.1))
    ψ hψ_supp hψ_smooth (hψ_ball.trans (Metric.ball_subset_ball hs1)) hψ_bd
  have htrB := slotMatBlock_trace_re td Sn k₁ dir φ hφ_smooth.continuous hφ_supp
  have htrC := slotMatBlock_trace_re td Sn k₂ dir ψ hψ_smooth.continuous hψ_supp
  have htrA := slotMatA_trace_re td Sn V k₂ ψ hψ_smooth.continuous hψ_supp
  have htrBC := slotMatBC_trace_re td Sn hm' h3m dir typeOf φ ψ hφ_smooth.continuous hφ_supp hψ_smooth.continuous hψ_supp
  rw [← hZ_def] at htrB htrC htrA
  have h4Z_pos : 0 < 4 * Z := by positivity
  constructor
  · have htr := SpectralTools.contraction_two_trace hB_sub hC_sub
    rw [htrB, htrC, htrBC, hcard] at htr
    refine le_of_mul_le_mul_right ?_ h4Z_pos
    calc ((∫ u : E2, φ u) + (∫ u : E2, ψ u) - u) * (4 * Z)
        = 4 * Z * (∫ u : E2, φ u) + 4 * Z * (∫ u : E2, ψ u) - 4 * u * Z := by ring
      _ ≤ _ := htr
      _ = _ := by field_simp [h4Z_pos.ne']
  · intro h2s
    have hAC_sub := one_sub_slotMatA_sub_slotMatC_posSemidef td hu_pos hy_pos hy_lt1 hw_const
      hm' h3m V dir hdir_ne hdir_norm S typeOf hdir_iff Sn hSn_sub hs0 hs1 h2s
      ψ hψ_supp hψ_smooth hψ_ball hψ_bd
    have htrAB := slotMatAB_trace_re td Sn hm' h3m V dir S typeOf hdir_iff hSn_sub
      φ ψ hφ_smooth.continuous hφ_supp hψ_smooth.continuous hψ_supp
    have htr := SpectralTools.contraction_three_trace hAC_sub hB_sub
    have hCB : (slotMatBlock D Sn k₂ dir ψ * slotMatBlock D Sn k₁ dir φ).trace.re =
        (slotMatBlock D Sn k₁ dir φ * slotMatBlock D Sn k₂ dir ψ).trace.re := by
      rw [Matrix.trace_mul_comm]
    rw [htrA, htrC, htrB, hcard, hCB, htrBC, htrAB] at htr
    set S0 : ℝ := ∑ t : ZMod n', ∑ r : Fin 4,
      ∫ ξ : E2, (∫ v : E2, φ v * ψ (v - ξ)) *
        ‖∑ l ∈ Sn.filter (fun l => typeOf l = t),
          (PartIIHorizontal.layerWeight D l : ℂ) *
            PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
    set S1 : ℝ := ∑ k : ZMod (2 * n'),
      ∫ ξ : E2, (∫ v : E2, ψ v * φ (v - ξ)) *
        ‖∑ l ∈ Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
          (PartIIHorizontal.layerWeight D l : ℂ) *
            PartIIHorizontal.layerMark D (dir k) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
    set S2 : ℝ := ∑ k : ZMod (2 * n'),
      ∫ ξ : E2, (∫ v : E2, ψ v * φ (v - ξ)) *
        ‖∑ l ∈ Sn.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
          (PartIIHorizontal.layerWeight D l : ℂ) *
            ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
            PartIIHorizontal.layerMark D (dir k) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
    refine le_of_mul_le_mul_right ?_ h4Z_pos
    calc ((∫ u : E2, φ u) + 2 * (∫ u : E2, ψ u) - u) * (4 * Z)
        = 4 * Z * (∫ u : E2, ψ u) + 4 * Z * (∫ u : E2, ψ u) + 4 * Z * (∫ u : E2, φ u) - 4 * u * Z := by ring
      _ ≤ S0 + V.d * S1 + (1 - V.d) * S2 := by linarith [htr]
      _ = ((4 * Z)⁻¹ * S0 + V.d * ((4 * Z)⁻¹ * S1) + (1 - V.d) * ((4 * Z)⁻¹ * S2)) * (4 * Z) := by
          field_simp [h4Z_pos.ne']

set_option maxHeartbeats 600000 in
private lemma partV_cycle_angle_rational
    {X : Config} (D : PlanarLayerDecomp X) (b₀ : Frame2) (hb₀ : LinearIndependent ℝ b₀)
    (harea_lo : Real.sqrt 3 < area2 b₀) (harea_hi : area2 b₀ ≤ 2)
    (hrot : ∀ l, ∃ θ : ℝ, Lattice2 (D.basis l) = (rot2 θ) '' Lattice2 b₀)
    (R₀ : PartIIIGeometry.ReducedBasis2 (DualLattice2 b₀))
    (hx_lo : 1 / 2 < ‖R₀.v‖ ^ 2)
    (hxy_lt : ‖R₀.v‖ ^ 2 < ‖R₀.w‖ ^ 2)
    (hyz_eq : ‖R₀.w‖ ^ 2 = ‖R₀.v - R₀.w‖ ^ 2)
    (n : ℕ) (hn : 3 ≤ n) (f : Fin n → D.Layer)
    (hdist : ∀ i j : Fin n, i ≠ j → Lattice2 (D.basis (f i)) ≠ Lattice2 (D.basis (f j)))
    (hcyc : ∀ i : Fin n, ∃ a : E2, ‖a‖ = ‖R₀.w‖ ∧
      a ∈ DualLattice2 (D.basis (f i)) ∧
      a ∈ DualLattice2 (D.basis (f ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))) :
    let u := area2 b₀ / 2
    let x := ‖R₀.v‖ ^ 2
    let y := ‖R₀.w‖ ^ 2
    let θ := Real.arccos (1 - x / (2 * y))
    y ≤ 19 / 24 ∧ u ^ (-2 : ℤ) = 4 * x * y - x ^ 2 ∧
    Real.pi / 4 < θ ∧ θ < Real.pi / 3 ∧ Real.cos θ = 1 - x / (2 * y) ∧
    ∃ (wA wB : E2) (n' m' : ℕ) (φ₀ : ℝ),
      wA ∈ DualLattice2 b₀ ∧ wB ∈ DualLattice2 b₀ ∧
      ‖wA‖ = ‖R₀.w‖ ∧ ‖wB‖ = ‖R₀.w‖ ∧ rot2 θ wA = wB ∧
      (wA - wB = R₀.v ∨ wA - wB = -R₀.v) ∧
      (∀ a ∈ DualLattice2 b₀, ‖a‖ = ‖R₀.w‖ → a = wA ∨ a = -wA ∨ a = wB ∨ a = -wB) ∧
      (∀ a ∈ DualLattice2 b₀, ‖a‖ = ‖R₀.v‖ → a = R₀.v ∨ a = -R₀.v) ∧
      0 < n' ∧ 0 < m' ∧ Nat.Coprime m' n' ∧ 3 * m' < n' ∧
      θ = (m' : ℝ) * Real.pi / (n' : ℝ) ∧
      DualLattice2 (D.basis (f ⟨0, by omega⟩)) = (rot2 φ₀) '' DualLattice2 b₀ := by
  intro u x y θ
  have hu_lo : Real.sqrt 3 / 2 ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by dsimp [u]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hdb₀ := PartIIHorizontal.dualBasis2_spec b₀ hb₀
  let db₀ : Frame2 := PartIIHorizontal.dualBasis2 b₀
  have hR₀_area : area2 ![R₀.v, R₀.w] = 1 / (2 * u) := by
    have hrot0 : Lattice2 ![R₀.v, R₀.w] = (rot2 0) '' Lattice2 db₀ := by
      rw [R₀.gen, ← hdb₀.2.1]; ext z; simp [rot2_zero_V, db₀]
    rw [area2_eq_of_rot2 R₀.indep hdb₀.1 hrot0, hdb₀.2.2.1]; dsimp [u]; rw [one_div]; ring_nf
  obtain ⟨_, _, _, hdet_id⟩ := PartIIIGeometry.reduced_det_identity R₀ u hu_pos hR₀_area
  have hdet : u ^ (-2 : ℤ) = 4 * x * y - x ^ 2 := by simpa [x, y, ← hyz_eq] using hdet_id
  have hdet_le : 4 * x * y - x ^ 2 ≤ 4 / 3 := by
    rw [← hdet, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, ← one_div]
    have hsq : 3 / 4 ≤ u ^ 2 := by
      have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      nlinarith [hu_lo, Real.sqrt_nonneg 3]
    rw [div_le_iff₀ (pow_pos hu_pos 2)]; nlinarith
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hx_lt_23 : x < 2 / 3 := by nlinarith
  have hy_19_24 : y ≤ 19 / 24 := by
    have hfac : 0 < (x - 1 / 2) * (8 / 3 - x) := by nlinarith
    nlinarith [hdet_le, hfac]
  have hw_pos : 0 < ‖R₀.w‖ := by nlinarith [hy_pos, norm_nonneg R₀.w]
  have hw_lt1 : ‖R₀.w‖ < 1 := by nlinarith [hy_19_24, norm_nonneg R₀.w]
  have hv_lt1 : ‖R₀.v‖ < 1 := by nlinarith [hx_lt_23, norm_nonneg R₀.v]
  obtain ⟨hθ_lo, hθ_hi⟩ := PartIIIGeometry.longer_pair_angle_bounds x y hx_lo hxy_lt hy_19_24
  change Real.pi / 4 < θ at hθ_lo
  change θ < Real.pi / 3 at hθ_hi
  have hcos_θ : Real.cos θ = 1 - x / (2 * y) := by
    dsimp [θ]; rw [Real.cos_arccos]
    · have : x / (2 * y) < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    · have : 0 < x / (2 * y) := div_pos hx_pos (by linarith)
      linarith
  have hsin_θ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  -- Construct `wA, wB`:
  have hgen := R₀.gen
  have hlong_pair : ∃ wA wB : E2,
      wA ∈ DualLattice2 b₀ ∧ wB ∈ DualLattice2 b₀ ∧
      ‖wA‖ = ‖R₀.w‖ ∧ ‖wB‖ = ‖R₀.w‖ ∧
      rot2 θ wA = wB ∧
      (wA - wB = R₀.v ∨ wA - wB = -R₀.v) ∧
      (∀ a ∈ DualLattice2 b₀, ‖a‖ = ‖R₀.w‖ → a = wA ∨ a = -wA ∨ a = wB ∨ a = -wB) := by
    set u₀ : E2 := R₀.w - R₀.v
    have hu₀_norm : ‖u₀‖ = ‖R₀.w‖ := by
      dsimp [u₀]; rw [norm_sub_rev]
      nlinarith [hyz_eq, norm_nonneg (R₀.v - R₀.w), norm_nonneg R₀.w]
    have h2ip : 2 * ⟪R₀.v, R₀.w⟫_ℝ = x := by
      have h := norm_sub_sq_real R₀.v R₀.w; linarith [hyz_eq]
    have hip_wu : ⟪R₀.w, u₀⟫_ℝ = y * Real.cos θ := by
      dsimp [u₀]; rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm, hcos_θ]
      field_simp [hy_pos.ne']; linarith
    have hdet_sq : (det2 ![R₀.w, u₀]) ^ 2 = (y * Real.sin θ) ^ 2 := by
      have h1 : (det2 ![R₀.w, u₀]) ^ 2 = ‖R₀.w‖ ^ 2 * ‖u₀‖ ^ 2 - ⟪R₀.w, u₀⟫_ℝ ^ 2 := by
        simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs]; ring
      rw [h1, hu₀_norm, show ‖R₀.w‖ ^ 2 = y from rfl, hip_wu]
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith [hcs]
    have hrot_of_det : ∀ (a b : E2), ‖a‖ ^ 2 = y → ⟪a, b⟫_ℝ = y * Real.cos θ →
        det2 ![a, b] = y * Real.sin θ → rot2 θ a = b := by
      intro a b ha2 hip hdet_ab
      have ha_sq : a 0 ^ 2 + a 1 ^ 2 = y := by
        rw [← ha2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at hip
      simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet_ab
      ext i; fin_cases i
      · simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
          LinearMap.coe_mk, AddHom.coe_mk]
        apply mul_right_cancel₀ hy_pos.ne'
        change (Real.cos θ * a 0 - Real.sin θ * a 1) * y = b 0 * y
        linear_combination -a 0 * hip + a 1 * hdet_ab + b 0 * ha_sq
      · simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
          LinearMap.coe_mk, AddHom.coe_mk]
        apply mul_right_cancel₀ hy_pos.ne'
        change (Real.sin θ * a 0 + Real.cos θ * a 1) * y = b 1 * y
        linear_combination -a 0 * hdet_ab - a 1 * hip + b 1 * ha_sq
    have hw_mem : R₀.w ∈ DualLattice2 b₀ := (Set.ext_iff.mp R₀.gen R₀.w).mp ⟨![0, 1], by simp [shift2]⟩
    have hu_mem : u₀ ∈ DualLattice2 b₀ := (Set.ext_iff.mp R₀.gen u₀).mp ⟨![-1, 1], by simp [u₀, shift2, sub_eq_neg_add]⟩
    have hall : ∀ a ∈ DualLattice2 b₀, ‖a‖ = ‖R₀.w‖ → a = R₀.w ∨ a = -R₀.w ∨ a = u₀ ∨ a = -u₀ := by
      intro a ha hna
      have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
      rcases PartIIIGeometry.short_vectors_in_reduced R₀ hx_lo ha ha0 (by linarith) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; nlinarith [hxy_lt, hna, norm_nonneg R₀.v, norm_nonneg R₀.w]
      · exfalso; rw [norm_neg] at hna; nlinarith [hxy_lt, hna, norm_nonneg R₀.v, norm_nonneg R₀.w]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdet_sq with hd_pos | hd_neg
    · exact ⟨R₀.w, u₀, hw_mem, hu_mem, rfl, hu₀_norm, hrot_of_det R₀.w u₀ rfl hip_wu hd_pos,
        Or.inl (by dsimp [u₀]; abel), hall⟩
    · refine ⟨u₀, R₀.w, hu_mem, hw_mem, hu₀_norm, rfl,
        hrot_of_det u₀ R₀.w (by rw [hu₀_norm]) (by rw [real_inner_comm]; exact hip_wu) ?_,
        Or.inr (by dsimp [u₀]; abel), fun a ha hna => ?_⟩
      · have : det2 ![u₀, R₀.w] = -det2 ![R₀.w, u₀] := by simp [det2]; ring
        linarith
      · rcases hall a ha hna with h | h | h | h <;> tauto
  obtain ⟨wA, wB, hwA_mem, hwB_mem, hwA_norm, hwB_norm, hrot_wAB, hwAB_sub, hlong_all⟩ := hlong_pair
  have hwA_ne : wA ≠ 0 := fun h => by rw [h, norm_zero] at hwA_norm; linarith
  have hv_ne : R₀.v ≠ 0 := R₀.indep.ne_zero 0
  have hshort_all : ∀ a ∈ DualLattice2 b₀, ‖a‖ = ‖R₀.v‖ → a = R₀.v ∨ a = -R₀.v := fun a ha hna => by
    have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith [R₀.v_pos]
    rcases PartIIIGeometry.short_vectors_in_reduced R₀ hx_lo ha ha0 (by linarith) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; nlinarith [hxy_lt, hna, norm_nonneg R₀.v, norm_nonneg R₀.w]
    · exfalso; rw [norm_neg] at hna; nlinarith [hxy_lt, hna, norm_nonneg R₀.v, norm_nonneg R₀.w]
    · exfalso; rw [norm_sub_rev] at hna; nlinarith [hxy_lt, hyz_eq, hna, norm_nonneg R₀.v, norm_nonneg (R₀.v - R₀.w)]
    · exfalso; rw [norm_neg, norm_sub_rev] at hna; nlinarith [hxy_lt, hyz_eq, hna, norm_nonneg R₀.v, norm_nonneg (R₀.v - R₀.w)]
  have hdual_neg : ∀ a ∈ DualLattice2 b₀, -a ∈ DualLattice2 b₀ := fun a ha m => by
    obtain ⟨k, hk⟩ := ha m; exact ⟨-k, by rw [inner_neg_left, hk]; push_cast; ring⟩
  have hdual_eq_iff_pi : ∀ ψ₁ ψ₂ : ℝ,
      (rot2 ψ₁) '' DualLattice2 b₀ = (rot2 ψ₂) '' DualLattice2 b₀ ↔ ∃ k : ℤ, ψ₁ - ψ₂ = (k : ℝ) * Real.pi := by
    intro ψ₁ ψ₂; constructor
    · intro heq
      have hv_mem : R₀.v ∈ DualLattice2 b₀ := (Set.ext_iff.mp R₀.gen R₀.v).mp ⟨![1, 0], by simp [shift2]⟩
      have h1 : rot2 ψ₁ R₀.v ∈ (rot2 ψ₂) '' DualLattice2 b₀ := by rw [← heq]; exact ⟨R₀.v, hv_mem, rfl⟩
      obtain ⟨v', hv', hv'eq⟩ := h1
      have hnv : ‖v'‖ = ‖R₀.v‖ := by
        have := congrArg norm hv'eq
        simpa [LinearIsometryEquiv.norm_map] using this
      rcases hshort_all v' hv' hnv with rfl | rfl
      · exact (rot2_pm_iff_pi hv_ne).mp (Or.inl hv'eq.symm)
      · rw [map_neg] at hv'eq; exact (rot2_pm_iff_pi hv_ne).mp (Or.inr hv'eq.symm)
    · rintro ⟨k, hk⟩
      have hψ : ψ₁ = (k : ℝ) * Real.pi + ψ₂ := by linarith
      ext a; constructor
      · rintro ⟨v, hv, rfl⟩
        rw [hψ, rot2_add_V]
        rcases rot2_int_mul_pi_V k (rot2 ψ₂ v) with h | h
        · exact ⟨v, hv, h.symm⟩
        · exact ⟨-v, hdual_neg v hv, by rw [map_neg, h]⟩
      · rintro ⟨v, hv, rfl⟩
        rw [hψ]
        rcases rot2_int_mul_pi_V k (rot2 ψ₂ v) with h | h
        · exact ⟨v, hv, by rw [rot2_add_V, h]⟩
        · exact ⟨-v, hdual_neg v hv, by rw [rot2_add_V, map_neg, map_neg, h, neg_neg]⟩
  have hdual_rot : ∀ l : D.Layer, ∃ ψ : ℝ, DualLattice2 (D.basis l) = (rot2 ψ) '' DualLattice2 b₀ := by
    intro l; obtain ⟨ψ, hψ⟩ := hrot l; refine ⟨ψ, ?_⟩
    have hb0_rot : Lattice2 (fun i => rot2 ψ (b₀ i)) = (rot2 ψ) '' Lattice2 b₀ := by
      ext v; constructor
      · rintro ⟨m, rfl⟩; exact ⟨shift2 b₀ m, ⟨m, rfl⟩, by simp [shift2]⟩
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, by simp [shift2]⟩
    rw [dual_eq_of_lattice_eq (hψ.trans hb0_rot.symm), dual_rot2_image]
  choose φ hφ using fun i : Fin n => hdual_rot (f i)
  let next : Fin n → Fin n := fun i => ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hstep_pm : ∀ i : Fin n,
      (∃ k : ℤ, φ (next i) - φ i = θ + (k : ℝ) * Real.pi) ∨
      (∃ k : ℤ, φ (next i) - φ i = -θ + (k : ℝ) * Real.pi) := by
    intro i
    obtain ⟨a, ha_norm, ha1, ha2⟩ := hcyc i
    rw [hφ i] at ha1; rw [hφ (next i)] at ha2
    obtain ⟨u₁, hu₁, rfl⟩ := ha1
    obtain ⟨u₂, hu₂, h2eq⟩ := ha2
    have hnu1 : ‖u₁‖ = ‖R₀.w‖ := by simpa [LinearIsometryEquiv.norm_map] using ha_norm
    have hnu2 : ‖u₂‖ = ‖R₀.w‖ := by
      have := (congrArg norm h2eq).trans ha_norm; simpa [LinearIsometryEquiv.norm_map] using this
    have hne_i : i ≠ next i := by
      intro h; have hv := congrArg Fin.val h; dsimp [next] at hv
      have h1 : i.1 + 1 < n ∨ i.1 + 1 = n := by omega
      rcases h1 with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [heq, Nat.mod_self] at hv; omega
    have hne_dual : DualLattice2 (D.basis (f i)) ≠ DualLattice2 (D.basis (f (next i))) := fun h =>
      hdist i (next i) hne_i (lattice_eq_of_dual_eq (D.indep _) (D.indep _) h)
    have hnot_pi : ¬ ∃ k : ℤ, φ (next i) - φ i = (k : ℝ) * Real.pi := fun h =>
      hne_dual (by rw [hφ i, hφ (next i)]; exact ((hdual_eq_iff_pi _ _).mpr h).symm)
    have hcase1 : (rot2 (φ i) u₁ = rot2 (φ i) wA ∨ rot2 (φ i) u₁ = -(rot2 (φ i) wA)) ∨
        (rot2 (φ i) u₁ = rot2 (φ i + θ) wA ∨ rot2 (φ i) u₁ = -(rot2 (φ i + θ) wA)) := by
      rcases hlong_all u₁ hu₁ hnu1 with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (map_neg _ _))
      · exact Or.inr (Or.inl (by rw [rot2_add_V, hrot_wAB]))
      · exact Or.inr (Or.inr (by rw [map_neg, rot2_add_V, hrot_wAB]))
    have hcase2 : (rot2 (φ (next i)) u₂ = rot2 (φ (next i)) wA ∨ rot2 (φ (next i)) u₂ = -(rot2 (φ (next i)) wA)) ∨
        (rot2 (φ (next i)) u₂ = rot2 (φ (next i) + θ) wA ∨ rot2 (φ (next i)) u₂ = -(rot2 (φ (next i) + θ) wA)) := by
      rcases hlong_all u₂ hu₂ hnu2 with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (map_neg _ _))
      · exact Or.inr (Or.inl (by rw [rot2_add_V, hrot_wAB]))
      · exact Or.inr (Or.inr (by rw [map_neg, rot2_add_V, hrot_wAB]))
    have hpm_trans : ∀ {α₁ α₂ : ℝ} {v : E2},
        (v = rot2 α₁ wA ∨ v = -(rot2 α₁ wA)) → (v = rot2 α₂ wA ∨ v = -(rot2 α₂ wA)) →
        ∃ k : ℤ, α₂ - α₁ = (k : ℝ) * Real.pi := by
      intro α₁ α₂ v hv1 hv2
      refine (rot2_pm_iff_pi hwA_ne).mp ?_
      rcases hv1 with rfl | h1 <;> rcases hv2 with h2 | h2
      · exact Or.inl h2.symm
      · exact Or.inr (neg_eq_iff_eq_neg.mp h2.symm)
      · rw [h1] at h2; exact Or.inr h2.symm
      · rw [h1] at h2; exact Or.inl (neg_inj.mp h2).symm
    rw [h2eq] at hcase2
    rcases hcase1 with hc1 | hc1 <;> rcases hcase2 with hc2 | hc2
    · obtain ⟨k, hk⟩ := hpm_trans hc1 hc2; exact absurd ⟨k, hk⟩ hnot_pi
    · obtain ⟨k, hk⟩ := hpm_trans hc1 hc2; exact Or.inr ⟨k, by linarith⟩
    · obtain ⟨k, hk⟩ := hpm_trans hc1 hc2; exact Or.inl ⟨k, by linarith⟩
    · obtain ⟨k, hk⟩ := hpm_trans hc1 hc2; exact absurd ⟨k, by linarith⟩ hnot_pi
  let eps : Fin n → ℤ := fun i => if ∃ k : ℤ, φ (next i) - φ i = θ + (k : ℝ) * Real.pi then 1 else -1
  have heps_step : ∀ i : Fin n, ∃ k : ℤ, φ (next i) - φ i = (eps i : ℝ) * θ + (k : ℝ) * Real.pi := by
    intro i; dsimp [eps]; split_ifs with h
    · simpa using h
    · rcases hstep_pm i with h1 | h2
      · exact absurd h1 h
      · simpa using h2
  have heps_const_step : ∀ i : Fin n, eps (next i) = eps i := by
    intro i
    by_contra hne
    have hsum_eps : (eps i : ℝ) + (eps (next i) : ℝ) = 0 := by
      dsimp [eps] at hne ⊢
      split_ifs at hne ⊢
      · exact absurd rfl hne
      · norm_num
      · norm_num
      · exact absurd rfl hne
    obtain ⟨k₁, hk₁⟩ := heps_step i
    obtain ⟨k₂, hk₂⟩ := heps_step (next i)
    have hdiff2 : φ (next (next i)) - φ i = ((k₁ + k₂ : ℤ) : ℝ) * Real.pi := by
      push_cast; linear_combination hk₁ + hk₂ + θ * hsum_eps
    have heq_dual : DualLattice2 (D.basis (f (next (next i)))) = DualLattice2 (D.basis (f i)) := by
      rw [hφ (next (next i)), hφ i]
      exact (hdual_eq_iff_pi _ _).mpr ⟨k₁ + k₂, hdiff2⟩
    have hne2 : next (next i) ≠ i := by
      intro h; have hv := congrArg Fin.val h; dsimp [next] at hv
      have hmod : ((i.1 + 1) % n + 1) % n = (i.1 + 2) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod] at hv
      have hlt := i.2
      by_cases h1 : i.1 + 2 < n
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · have h2 : i.1 + 2 - n < n := by omega
        have h3 : (i.1 + 2) % n = i.1 + 2 - n := by
          conv_lhs => rw [show i.1 + 2 = (i.1 + 2 - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        rw [h3] at hv; omega
    exact hdist (next (next i)) i hne2 (lattice_eq_of_dual_eq (D.indep _) (D.indep _) heq_dual)
  have heps_all : ∀ i : Fin n, eps i = eps ⟨0, by omega⟩ := by
    intro ⟨j, hj⟩
    induction j with
    | zero => rfl
    | succ j ih =>
        have h1 : (⟨j + 1, hj⟩ : Fin n) = next ⟨j, by omega⟩ := by
          ext; dsimp [next]; exact (Nat.mod_eq_of_lt hj).symm
        rw [h1, heps_const_step, ih (by omega)]
  choose ki hki using heps_step
  have hnext_bij : Function.Bijective next := by
    have hinj : Function.Injective next := by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp [next] at hv
      have h1 : (a.1 + 1) % n = (b.1 + 1) % n := hv
      have ha := a.2; have hb := b.2
      by_cases ha' : a.1 + 1 < n <;> by_cases hb' : b.1 + 1 < n
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1; exact Fin.ext (by omega)
      · rw [Nat.mod_eq_of_lt ha', show b.1 + 1 = n by omega, Nat.mod_self] at h1; omega
      · rw [show a.1 + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt hb'] at h1; omega
      · exact Fin.ext (by omega)
    exact Finite.injective_iff_bijective.mp hinj
  have htele : ∑ i : Fin n, (φ (next i) - φ i) = 0 := by
    rw [Finset.sum_sub_distrib, Fintype.sum_bijective next hnext_bij _ _ (fun _ => rfl), sub_self]
  have hsum_eq : ((n : ℝ) * (eps ⟨0, by omega⟩ : ℝ)) * θ + ((∑ i : Fin n, ki i : ℤ) : ℝ) * Real.pi = 0 := by
    have h1 : ∑ i : Fin n, (φ (next i) - φ i) =
        ∑ i : Fin n, ((eps ⟨0, by omega⟩ : ℝ) * θ + (ki i : ℝ) * Real.pi) :=
      Finset.sum_congr rfl fun i _ => by rw [hki i, heps_all i]
    rw [htele, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul] at h1
    push_cast; linarith
  have hex_m : ∃ m : ℕ, 0 < m ∧ (n : ℝ) * θ = (m : ℝ) * Real.pi := by
    set K : ℤ := ∑ i : Fin n, ki i
    have he0 : eps ⟨0, by omega⟩ = 1 ∨ eps ⟨0, by omega⟩ = -1 := by
      dsimp [eps]; split_ifs <;> simp
    have h_int : ∃ mZ : ℤ, (n : ℝ) * θ = (mZ : ℝ) * Real.pi := by
      rcases he0 with h | h
      · exact ⟨-K, by rw [h] at hsum_eq; push_cast at hsum_eq ⊢; linarith⟩
      · exact ⟨K, by rw [h] at hsum_eq; push_cast at hsum_eq ⊢; linarith⟩
    obtain ⟨mZ, hmZ⟩ := h_int
    have hmZ_pos : (0 : ℝ) < (mZ : ℝ) := by
      have hnθ : 0 < (n : ℝ) * θ := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith [Real.pi_pos])
      nlinarith [hmZ, Real.pi_pos]
    have hmZ_pos' : 0 < mZ := by exact_mod_cast hmZ_pos
    refine ⟨mZ.toNat, by omega, ?_⟩
    rw [hmZ]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
  obtain ⟨m₀, hm₀_pos, hm₀_eq⟩ := hex_m
  let g : ℕ := Nat.gcd m₀ n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm₀_pos
  let m' : ℕ := m₀ / g
  let n' : ℕ := n / g
  have hcop : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm₀_pos (Nat.gcd_dvd_left m₀ n)) hg_pos
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m₀ n)) hg_pos
  have hθ_rat : θ = (m' : ℝ) * Real.pi / (n' : ℝ) := by
    have hm_r : (m' : ℝ) * (g : ℝ) = (m₀ : ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m₀ n)
    have hn_r : (n' : ℝ) * (g : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m₀ n)
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'_pos.ne'
    rw [eq_div_iff hn'_ne]
    apply mul_right_cancel₀ hg_ne
    calc θ * (n' : ℝ) * (g : ℝ) = ((n' : ℝ) * (g : ℝ)) * θ := by ring
      _ = (n : ℝ) * θ := by rw [hn_r]
      _ = (m₀ : ℝ) * Real.pi := hm₀_eq
      _ = ((m' : ℝ) * (g : ℝ)) * Real.pi := by rw [hm_r]
      _ = (m' : ℝ) * Real.pi * (g : ℝ) := by ring
  have h3m_lt : 3 * m' < n' := by
    have h1 : (m' : ℝ) * Real.pi / (n' : ℝ) < Real.pi / 3 := by rwa [← hθ_rat]
    have h2 : (m' : ℝ) * Real.pi < Real.pi / 3 * (n' : ℝ) := (div_lt_iff₀ (Nat.cast_pos.mpr hn'_pos)).mp h1
    have h3 : 3 * (m' : ℝ) < (n' : ℝ) := by nlinarith [Real.pi_pos]
    exact_mod_cast h3
  exact ⟨hy_19_24, hdet, hθ_lo, hθ_hi, hcos_θ,
    wA, wB, n', m', φ ⟨0, by omega⟩,
    hwA_mem, hwB_mem, hwA_norm, hwB_norm, hrot_wAB, hwAB_sub, hlong_all, hshort_all,
    hn'_pos, hm'_pos, hcop, h3m_lt, hθ_rat, hφ ⟨0, by omega⟩⟩

set_option maxHeartbeats 1200000 in
/-- Part V.2 + V.3 exclusion: in the `1/2 < x < y = z` case, no cycle of shared longer
directions can occur in the layer types of `D`. -/
theorem partV_cycle_impossible
    (hY : Input_Y)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (b₀ : Frame2) (hb₀ : LinearIndependent ℝ b₀)
    (harea_lo : Real.sqrt 3 < area2 b₀) (harea_hi : area2 b₀ ≤ 2)
    (hrot : ∀ l, ∃ θ : ℝ, Lattice2 (D.basis l) = (rot2 θ) '' Lattice2 b₀)
    (R₀ : PartIIIGeometry.ReducedBasis2 (DualLattice2 b₀))
    (hx_lo : 1 / 2 < ‖R₀.v‖ ^ 2)
    (hxy_lt : ‖R₀.v‖ ^ 2 < ‖R₀.w‖ ^ 2)
    (hyz_eq : ‖R₀.w‖ ^ 2 = ‖R₀.v - R₀.w‖ ^ 2)
    (n : ℕ) (hn : 3 ≤ n) (f : Fin n → D.Layer)
    (hdist : ∀ i j : Fin n, i ≠ j → Lattice2 (D.basis (f i)) ≠ Lattice2 (D.basis (f j)))
    (hcyc : ∀ i : Fin n, ∃ a : E2, ‖a‖ = ‖R₀.w‖ ∧
      a ∈ DualLattice2 (D.basis (f i)) ∧
      a ∈ DualLattice2 (D.basis (f ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))) :
    False := by
  have harea_all : ∀ l, area2 (D.basis l) = area2 b₀ := fun l => by
    obtain ⟨θ, hθ⟩ := hrot l
    exact area2_eq_of_rot2 (D.indep l) hb₀ hθ
  have harea_le2 : ∀ l, area2 (D.basis l) ≤ 2 := fun l => (harea_all l).le.trans harea_hi
  have td := PartIIHorizontal.transverse_data_of_unit_gap X hb hg D harea_le2
  set u : ℝ := area2 b₀ / 2 with hu_def
  set x : ℝ := ‖R₀.v‖ ^ 2 with hx_def
  set y : ℝ := ‖R₀.w‖ ^ 2 with hy_def
  set θ : ℝ := Real.arccos (1 - x / (2 * y)) with hθ_def
  have hu_lo : Real.sqrt 3 / 2 ≤ u := by linarith
  have hu_hi : u ≤ 1 := by linarith
  have hu_pos : 0 < u := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hw_const : ∀ l, PartIIHorizontal.layerWeight D l = u⁻¹ := fun l => by
    unfold PartIIHorizontal.layerWeight; rw [harea_all l, hu_def]; field_simp [hu_pos.ne']
  obtain ⟨hy_19_24, hdet, hθ_lo, hθ_hi, hcos_θ,
      wA, wB, n', m', φ₀, hwA_mem, hwB_mem, hwA_norm, hwB_norm, hrot_wAB, hwAB_sub, hlong_all, hshort_all,
      hn'_pos, hm'_pos, hcop, h3m_lt, hθ_rat, hf0_dual⟩ :=
    partV_cycle_angle_rational D b₀ hb₀ harea_lo harea_hi hrot R₀ hx_lo hxy_lt hyz_eq n hn f hdist hcyc
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hy_hi : y ≤ 8 / 10 := by linarith
  have hy_lt1 : y < 1 := by linarith
  have hw_pos : 0 < ‖R₀.w‖ := by nlinarith [hy_pos, norm_nonneg R₀.w]
  have hwA_ne : wA ≠ 0 := fun h => by rw [h, norm_zero] at hwA_norm; linarith
  have hv_ne : R₀.v ≠ 0 := R₀.indep.ne_zero 0
  haveI : NeZero n' := ⟨hn'_pos.ne'⟩
  haveI : NeZero (2 * n') := ⟨by omega⟩
  -- Invoke `PartVVectors.cycle_vectors_exist` and `cos_pi_div_n_ge_d0`:
  obtain ⟨V⟩ := PartVVectors.cycle_vectors_exist n' m' hn'_pos hm'_pos hcop
    (by rwa [← hθ_rat]) (by rwa [← hθ_rat])
  have hd0_le_Vd : 1 - 2 * (1 - x / y) ^ 2 ≤ V.d :=
    le_trans (PartVVectors.cos_pi_div_n_ge_d0 n' m' hn'_pos hm'_pos x y hx_pos hxy_lt
      (by rwa [← hθ_rat]) (by rwa [← hθ_rat]) (by rwa [← hθ_rat])) V.d_ge_cos
  have hVd_nn : 0 ≤ V.d := by
    have hcos_pos : 0 < Real.cos (Real.pi / (n' : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos (Nat.cast_pos.mpr hn'_pos)], by
        rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hn'_pos) (by norm_num : (0 : ℝ) < 2)]
        have : (4 : ℝ) ≤ (n' : ℝ) := by exact_mod_cast (show 4 ≤ n' by omega)
        nlinarith [Real.pi_pos]⟩
    linarith [V.d_ge_cos]
  -- Dual lattice rotation helpers:
  have hgen := R₀.gen
  have hdual_neg : ∀ a ∈ DualLattice2 b₀, -a ∈ DualLattice2 b₀ := fun a ha m => by
    obtain ⟨k, hk⟩ := ha m; exact ⟨-k, by rw [inner_neg_left, hk]; push_cast; ring⟩
  have hdual_eq_iff_pi : ∀ ψ₁ ψ₂ : ℝ,
      (rot2 ψ₁) '' DualLattice2 b₀ = (rot2 ψ₂) '' DualLattice2 b₀ ↔ ∃ k : ℤ, ψ₁ - ψ₂ = (k : ℝ) * Real.pi := by
    intro ψ₁ ψ₂; constructor
    · intro heq
      have hv_mem : R₀.v ∈ DualLattice2 b₀ := (Set.ext_iff.mp R₀.gen R₀.v).mp ⟨![1, 0], by simp [shift2]⟩
      have h1 : rot2 ψ₁ R₀.v ∈ (rot2 ψ₂) '' DualLattice2 b₀ := by rw [← heq]; exact ⟨R₀.v, hv_mem, rfl⟩
      obtain ⟨v', hv', hv'eq⟩ := h1
      have hnv : ‖v'‖ = ‖R₀.v‖ := by
        have := congrArg norm hv'eq
        simpa [LinearIsometryEquiv.norm_map] using this
      rcases hshort_all v' hv' hnv with rfl | rfl
      · exact (rot2_pm_iff_pi hv_ne).mp (Or.inl hv'eq.symm)
      · rw [map_neg] at hv'eq; exact (rot2_pm_iff_pi hv_ne).mp (Or.inr hv'eq.symm)
    · rintro ⟨k, hk⟩
      have hψ : ψ₁ = (k : ℝ) * Real.pi + ψ₂ := by linarith
      ext a; constructor
      · rintro ⟨v, hv, rfl⟩
        rw [hψ, rot2_add_V]
        rcases rot2_int_mul_pi_V k (rot2 ψ₂ v) with h | h
        · exact ⟨v, hv, h.symm⟩
        · exact ⟨-v, hdual_neg v hv, by rw [map_neg, h]⟩
      · rintro ⟨v, hv, rfl⟩
        rw [hψ]
        rcases rot2_int_mul_pi_V k (rot2 ψ₂ v) with h | h
        · exact ⟨v, hv, by rw [rot2_add_V, h]⟩
        · exact ⟨-v, hdual_neg v hv, by rw [rot2_add_V, map_neg, map_neg, h, neg_neg]⟩
  have hdual_rot : ∀ l : D.Layer, ∃ ψ : ℝ, DualLattice2 (D.basis l) = (rot2 ψ) '' DualLattice2 b₀ := by
    intro l; obtain ⟨ψ, hψ⟩ := hrot l; refine ⟨ψ, ?_⟩
    have hb0_rot : Lattice2 (fun i => rot2 ψ (b₀ i)) = (rot2 ψ) '' Lattice2 b₀ := by
      ext v; constructor
      · rintro ⟨m, rfl⟩; exact ⟨shift2 b₀ m, ⟨m, rfl⟩, by simp [shift2]⟩
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩; exact ⟨m, by simp [shift2]⟩
    rw [dual_eq_of_lattice_eq (hψ.trans hb0_rot.symm), dual_rot2_image]
  -- Cycle indexing `dir`, `TypeDual`, subfamily `S`:
  let α : ZMod (2 * n') → ℝ := fun k => φ₀ + (k.val : ℝ) * (Real.pi / (n' : ℝ))
  let dir : ZMod (2 * n') → E2 := fun k => rot2 (α k) wA
  let TypeDual : ZMod n' → Set E2 := fun t => (rot2 (α (liftMod n' t))) '' DualLattice2 b₀
  have hdir_norm : ∀ k, ‖dir k‖ = Real.sqrt y := fun k => by
    dsimp [dir]; rw [LinearIsometryEquiv.norm_map, hwA_norm, hy_def, Real.sqrt_sq (norm_nonneg R₀.w)]
  have hdir_ne : ∀ k, dir k ≠ 0 := fun k h => by
    have := hdir_norm k; rw [h, norm_zero] at this; linarith [Real.sqrt_pos.mpr hy_pos]
  have hα_step : ∀ k : ZMod (2 * n'), ∃ q : ℤ, α (k + (m' : ZMod (2 * n'))) - (α k + θ) = (q : ℝ) * (2 * Real.pi) := by
    intro k
    have hmod : ((k + (m' : ZMod (2 * n'))).val : ℤ) ≡ (k.val : ℤ) + (m' : ℤ) [ZMOD ((2 * n' : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨-q, ?_⟩
    have hq_r : ((k + (m' : ZMod (2 * n'))).val : ℝ) - (k.val : ℝ) = (m' : ℝ) + (-q : ℤ) * ((2 * n' : ℕ) : ℝ) := by
      have : ((k + (m' : ZMod (2 * n'))).val : ℤ) - (k.val : ℤ) = (m' : ℤ) + (-q) * ((2 * n' : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    dsimp [α]; rw [hθ_def, hθ_rat]
    have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'_pos.ne'
    have hdiff : φ₀ + ((k + (m' : ZMod (2 * n'))).val : ℝ) * (Real.pi / (n' : ℝ)) -
        (φ₀ + (k.val : ℝ) * (Real.pi / (n' : ℝ)) + (m' : ℝ) * Real.pi / (n' : ℝ)) =
        (((k + (m' : ZMod (2 * n'))).val : ℝ) - (k.val : ℝ) - (m' : ℝ)) * (Real.pi / (n' : ℝ)) := by ring
    rw [hdiff, hq_r]; push_cast; field_simp [hn'_ne]; ring
  have hdir_step : ∀ k : ZMod (2 * n'), dir (k + (m' : ZMod (2 * n'))) = rot2 (α k) wB := fun k => by
    obtain ⟨q, hq⟩ := hα_step k
    dsimp [dir]
    rw [(rot2_eq_iff_two_pi hwA_ne).mpr ⟨q, hq⟩, rot2_add_V, hrot_wAB]
  have hα_neg : ∀ k : ZMod (2 * n'), ∃ q : ℤ, α (k + (n' : ZMod (2 * n'))) - (α k + Real.pi) = (q : ℝ) * (2 * Real.pi) := by
    intro k
    have hmod : ((k + (n' : ZMod (2 * n'))).val : ℤ) ≡ (k.val : ℤ) + (n' : ℤ) [ZMOD ((2 * n' : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    refine ⟨-q, ?_⟩
    have hq_r : ((k + (n' : ZMod (2 * n'))).val : ℝ) - (k.val : ℝ) = (n' : ℝ) + (-q : ℤ) * ((2 * n' : ℕ) : ℝ) := by
      have : ((k + (n' : ZMod (2 * n'))).val : ℤ) - (k.val : ℤ) = (n' : ℤ) + (-q) * ((2 * n' : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    dsimp [α]
    have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'_pos.ne'
    have hdiff : φ₀ + ((k + (n' : ZMod (2 * n'))).val : ℝ) * (Real.pi / (n' : ℝ)) -
        (φ₀ + (k.val : ℝ) * (Real.pi / (n' : ℝ)) + Real.pi) =
        (((k + (n' : ZMod (2 * n'))).val : ℝ) - (k.val : ℝ) - (n' : ℝ)) * (Real.pi / (n' : ℝ)) := by
      field_simp [hn'_ne]; ring
    rw [hdiff, hq_r]; push_cast; field_simp [hn'_ne]; ring
  have hTypeDual_eq : ∀ k : ZMod (2 * n'), (rot2 (α k)) '' DualLattice2 b₀ = TypeDual (qMod n' k) := by
    intro k
    rcases liftMod_qMod_cases k with h | h
    · dsimp [TypeDual]; rw [← h]
    · dsimp [TypeDual]
      conv_lhs => rw [h]
      obtain ⟨q, hq⟩ := hα_neg (liftMod n' (qMod n' k))
      exact (hdual_eq_iff_pi _ _).mpr ⟨1 + 2 * q, by push_cast; linarith⟩
  have hTypeDual_inj : Function.Injective TypeDual := by
    intro t₁ t₂ heq
    obtain ⟨q, hq⟩ := (hdual_eq_iff_pi _ _).mp heq
    have hval : (t₁.val : ℝ) - (t₂.val : ℝ) = (q : ℝ) * (n' : ℝ) := by
      dsimp [α, liftMod] at hq
      have hlt1 : t₁.val < 2 * n' := lt_trans (ZMod.val_lt t₁) (by omega)
      have hlt2 : t₂.val < 2 * n' := lt_trans (ZMod.val_lt t₂) (by omega)
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hq
      have h1 : ((t₁.val : ℝ) - (t₂.val : ℝ)) * (Real.pi / (n' : ℝ)) = (q : ℝ) * Real.pi := by linarith
      have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'_pos.ne'
      have h2 := mul_right_cancel₀ Real.pi_pos.ne'
        (show ((t₁.val : ℝ) - (t₂.val : ℝ)) / (n' : ℝ) * Real.pi = (q : ℝ) * Real.pi by linear_combination h1)
      exact (div_eq_iff hn'_ne).mp h2
    have hz : (t₁.val : ℤ) - (t₂.val : ℤ) = q * (n' : ℤ) := by exact_mod_cast hval
    have hmod : (t₁.val : ℤ) ≡ (t₂.val : ℤ) [ZMOD (n' : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-q, by linarith⟩
    have hc := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
    simpa using hc
  let S : Set D.Layer := {l : D.Layer | ∃ t : ZMod n', DualLattice2 (D.basis l) = TypeDual t}
  let typeOf : D.Layer → ZMod n' := fun l => if h : l ∈ S then h.choose else 0
  have htypeOf_spec : ∀ l ∈ S, DualLattice2 (D.basis l) = TypeDual (typeOf l) := fun l hl => by
    dsimp [typeOf]; rw [dite_eq_left hl]; exact hl.choose_spec
  have htypeOf_eq_iff : ∀ l ∈ S, ∀ t : ZMod n', DualLattice2 (D.basis l) = TypeDual t ↔ typeOf l = t :=
    fun l hl t => ⟨fun h => hTypeDual_inj ((htypeOf_spec l hl).symm.trans h), fun h => by rw [← h]; exact htypeOf_spec l hl⟩
  have hdir_iff : ∀ k l, dir k ∈ DualLattice2 (D.basis l) ↔
      l ∈ S ∧ (typeOf l = qMod n' k ∨ typeOf l = qMod n' (k - (m' : ZMod (2 * n')))) := by
    intro k l; constructor
    · intro hmem
      obtain ⟨ψ, hψ⟩ := hdual_rot l
      rw [hψ] at hmem
      obtain ⟨u₀, hu₀, hu₀_eq⟩ := hmem
      have hnu₀ : ‖u₀‖ = ‖R₀.w‖ := by
        have := congrArg norm hu₀_eq
        rw [LinearIsometryEquiv.norm_map, hdir_norm k, hy_def, Real.sqrt_sq (norm_nonneg R₀.w)] at this
        exact this
      rcases hlong_all u₀ hu₀ hnu₀ with rfl | rfl | rfl | rfl
      · obtain ⟨q, hq⟩ := (rot2_pm_iff_pi hwA_ne).mp (Or.inl hu₀_eq)
        have hdual_eq : DualLattice2 (D.basis l) = TypeDual (qMod n' k) := by
          rw [hψ, ← hTypeDual_eq k]; exact (hdual_eq_iff_pi _ _).mpr ⟨q, hq⟩
        have hlS : l ∈ S := ⟨qMod n' k, hdual_eq⟩
        exact ⟨hlS, Or.inl ((htypeOf_eq_iff l hlS _).mp hdual_eq)⟩
      · rw [map_neg] at hu₀_eq
        obtain ⟨q, hq⟩ := (rot2_pm_iff_pi hwA_ne).mp (Or.inr (neg_eq_iff_eq_neg.mp hu₀_eq))
        have hdual_eq : DualLattice2 (D.basis l) = TypeDual (qMod n' k) := by
          rw [hψ, ← hTypeDual_eq k]; exact (hdual_eq_iff_pi _ _).mpr ⟨q, hq⟩
        have hlS : l ∈ S := ⟨qMod n' k, hdual_eq⟩
        exact ⟨hlS, Or.inl ((htypeOf_eq_iff l hlS _).mp hdual_eq)⟩
      · have h1 : rot2 (ψ + θ) wA = rot2 (α k) wA := by rw [rot2_add_V, hrot_wAB]; exact hu₀_eq
        obtain ⟨q, hq⟩ := (rot2_pm_iff_pi hwA_ne).mp (Or.inl h1)
        obtain ⟨q₂, hq₂⟩ := hα_step (k - (m' : ZMod (2 * n')))
        rw [sub_add_cancel] at hq₂
        have hdual_eq : DualLattice2 (D.basis l) = TypeDual (qMod n' (k - (m' : ZMod (2 * n')))) := by
          rw [hψ, ← hTypeDual_eq (k - (m' : ZMod (2 * n')))]
          exact (hdual_eq_iff_pi _ _).mpr ⟨q + 2 * q₂, by push_cast; linarith⟩
        have hlS : l ∈ S := ⟨qMod n' (k - (m' : ZMod (2 * n'))), hdual_eq⟩
        exact ⟨hlS, Or.inr ((htypeOf_eq_iff l hlS _).mp hdual_eq)⟩
      · have h1 : rot2 (ψ + θ) wA = -(rot2 (α k) wA) := by
          rw [rot2_add_V, hrot_wAB]; rw [map_neg] at hu₀_eq; exact neg_eq_iff_eq_neg.mp hu₀_eq
        obtain ⟨q, hq⟩ := (rot2_pm_iff_pi hwA_ne).mp (Or.inr h1)
        obtain ⟨q₂, hq₂⟩ := hα_step (k - (m' : ZMod (2 * n')))
        rw [sub_add_cancel] at hq₂
        have hdual_eq : DualLattice2 (D.basis l) = TypeDual (qMod n' (k - (m' : ZMod (2 * n')))) := by
          rw [hψ, ← hTypeDual_eq (k - (m' : ZMod (2 * n')))]
          exact (hdual_eq_iff_pi _ _).mpr ⟨q + 2 * q₂, by push_cast; linarith⟩
        have hlS : l ∈ S := ⟨qMod n' (k - (m' : ZMod (2 * n'))), hdual_eq⟩
        exact ⟨hlS, Or.inr ((htypeOf_eq_iff l hlS _).mp hdual_eq)⟩
    · rintro ⟨hlS, ht | ht⟩
      · rw [htypeOf_spec l hlS, ht, ← hTypeDual_eq k]; exact ⟨wA, hwA_mem, rfl⟩
      · rw [htypeOf_spec l hlS, ht, ← hTypeDual_eq (k - (m' : ZMod (2 * n')))]
        have hstep := hdir_step (k - (m' : ZMod (2 * n')))
        rw [sub_add_cancel] at hstep
        exact ⟨wB, hwB_mem, hstep.symm⟩
  let shortDir : ZMod n' × Fin 4 → E2 := fun p => dir (slot2 n' m' p.1 p.2) - dir (slot1 n' m' p.1 p.2)
  have hshortDir_pm : ∀ p : ZMod n' × Fin 4,
      shortDir p = rot2 (α (liftMod n' p.1)) R₀.v ∨ shortDir p = -(rot2 (α (liftMod n' p.1)) R₀.v) := by
    rintro ⟨t, r⟩
    have hsub_base : ∀ k : ZMod (2 * n'), dir (k + (m' : ZMod (2 * n'))) - dir k = -(rot2 (α k) (wA - wB)) := fun k => by
      rw [hdir_step k, map_sub]; dsimp [dir]; abel
    have hneg_v : rot2 (α (liftMod n' t + (n' : ZMod (2 * n')))) (wA - wB) = -(rot2 (α (liftMod n' t)) (wA - wB)) := by
      obtain ⟨q, hq⟩ := hα_neg (liftMod n' t)
      have h1 : α (liftMod n' t + (n' : ZMod (2 * n'))) = (q : ℝ) * (2 * Real.pi) + (Real.pi + α (liftMod n' t)) := by linarith
      rw [h1, rot2_add_V, rot2_int_mul_two_pi_V, rot2_add_V, rot2_pi_V]
    fin_cases r
    · simp only [shortDir, slot1, slot2]
      rw [hsub_base]; rcases hwAB_sub with h | h <;> rw [h]
      · exact Or.inr rfl
      · rw [map_neg, neg_neg]; exact Or.inl rfl
    · simp only [shortDir, slot1, slot2]
      have : dir (liftMod n' t) - dir (liftMod n' t + (m' : ZMod (2 * n'))) =
          -(dir (liftMod n' t + (m' : ZMod (2 * n'))) - dir (liftMod n' t)) := by abel
      rw [this, hsub_base, neg_neg]; rcases hwAB_sub with h | h <;> rw [h]
      · exact Or.inl rfl
      · rw [map_neg]; exact Or.inr rfl
    · simp only [shortDir, slot1, slot2]
      rw [hsub_base, hneg_v, neg_neg]; rcases hwAB_sub with h | h <;> rw [h]
      · exact Or.inl rfl
      · rw [map_neg]; exact Or.inr rfl
    · simp only [shortDir, slot1, slot2]
      have : dir (liftMod n' t + (n' : ZMod (2 * n'))) -
          dir (liftMod n' t + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n'))) =
          -(dir (liftMod n' t + (n' : ZMod (2 * n')) + (m' : ZMod (2 * n'))) -
            dir (liftMod n' t + (n' : ZMod (2 * n')))) := by abel
      rw [this, hsub_base, neg_neg, hneg_v]; rcases hwAB_sub with h | h <;> rw [h]
      · exact Or.inr rfl
      · rw [map_neg, neg_neg]; exact Or.inl rfl
  have hshortDir_norm : ∀ p : ZMod n' × Fin 4, ‖shortDir p‖ = Real.sqrt x := fun p => by
    rcases hshortDir_pm p with h | h <;> rw [h]
    · rw [LinearIsometryEquiv.norm_map, hx_def, Real.sqrt_sq (norm_nonneg R₀.v)]
    · rw [norm_neg, LinearIsometryEquiv.norm_map, hx_def, Real.sqrt_sq (norm_nonneg R₀.v)]
  have hshortDir_ne : ∀ p : ZMod n' × Fin 4, shortDir p ≠ 0 := fun p h => by
    have := hshortDir_norm p; rw [h, norm_zero] at this; linarith [Real.sqrt_pos.mpr hx_pos]
  have hshortDir_iff : ∀ (p : ZMod n' × Fin 4) (l : D.Layer),
      shortDir p ∈ DualLattice2 (D.basis l) ↔ l ∈ S ∧ typeOf l = p.1 := by
    intro p l; constructor
    · intro hmem
      obtain ⟨ψ, hψ⟩ := hdual_rot l
      rw [hψ] at hmem
      obtain ⟨u₀, hu₀, hu₀_eq⟩ := hmem
      have hnu₀ : ‖u₀‖ = ‖R₀.v‖ := by
        have := congrArg norm hu₀_eq
        rw [LinearIsometryEquiv.norm_map, hshortDir_norm p, hx_def, Real.sqrt_sq (norm_nonneg R₀.v)] at this
        exact this
      have hpm : rot2 ψ R₀.v = rot2 (α (liftMod n' p.1)) R₀.v ∨
          rot2 ψ R₀.v = -(rot2 (α (liftMod n' p.1)) R₀.v) := by
        rcases hshort_all u₀ hu₀ hnu₀ with rfl | rfl <;> rcases hshortDir_pm p with h | h
        · exact Or.inl (hu₀_eq.trans h)
        · exact Or.inr (hu₀_eq.trans h)
        · rw [map_neg] at hu₀_eq; exact Or.inr (neg_eq_iff_eq_neg.mp (hu₀_eq.trans h))
        · rw [map_neg] at hu₀_eq; exact Or.inl (neg_inj.mp (hu₀_eq.trans h))
      obtain ⟨q, hq⟩ := (rot2_pm_iff_pi hv_ne).mp hpm
      have hdual_eq : DualLattice2 (D.basis l) = TypeDual p.1 := by
        rw [hψ]; exact (hdual_eq_iff_pi _ _).mpr ⟨q, hq⟩
      have hlS : l ∈ S := ⟨p.1, hdual_eq⟩
      exact ⟨hlS, (htypeOf_eq_iff l hlS p.1).mp hdual_eq⟩
    · rintro ⟨hlS, ht⟩
      rw [htypeOf_spec l hlS, ht]
      have hv_mem : R₀.v ∈ DualLattice2 b₀ := (Set.ext_iff.mp R₀.gen R₀.v).mp ⟨![1, 0], by simp [shift2]⟩
      rcases hshortDir_pm p with h | h
      · exact ⟨R₀.v, hv_mem, h.symm⟩
      · exact ⟨-R₀.v, hdual_neg R₀.v hv_mem, by rw [map_neg, h]⟩
  -- `S` is infinite and admits Følner radii `R₀` and vague limit `(η_h, η_k, η_flip)`:
  have hf0_S : f ⟨0, by omega⟩ ∈ S := ⟨0, by rw [hf0_dual]; dsimp [TypeDual, α, liftMod]; simp⟩
  have hS_inf : S.Infinite := by
    let S₀ : Set D.Layer := {l : D.Layer | shortDir (0, 0) ∈ DualLattice2 (D.basis l)}
    have hS₀_sub : S₀ ⊆ S := fun l hl => ((hshortDir_iff (0, 0) l).mp hl).1
    have hS₀_ne : S₀.Nonempty := ⟨f ⟨0, by omega⟩, (hshortDir_iff (0, 0) _).mpr
      ⟨hf0_S, (htypeOf_eq_iff _ hf0_S 0).mp (by rw [hf0_dual]; dsimp [TypeDual, α, liftMod]; simp)⟩⟩
    have hh_pos : 0 < Real.sqrt (max 0 (1 - ‖shortDir (0, 0)‖ ^ 2)) := by
      rw [hshortDir_norm, Real.sq_sqrt hx_pos.le, max_eq_right (by linarith)]
      exact Real.sqrt_pos.mpr (by linarith)
    have hS₀_inf : S₀.Infinite :=
      SpectralTools.infinite_of_nonempty_marked_gap td hS₀_ne
        (m := PartIIHorizontal.layerMark D (shortDir (0, 0)))
        (fun l _ => SpectralTools.norm_layerMark D _ l) hh_pos
        fun g hg_supp hg_ball => (td.marked_gap (shortDir (0, 0)) (hshortDir_ne (0, 0)) g hg_supp hg_ball).congr_fun fun _ => rfl
    exact hS₀_inf.mono hS₀_sub
  obtain ⟨R₀_seq, _, hZ₀_pos_raw, hFol₀_raw⟩ := SpectralTools.exists_folner_radii td hS_inf
  let Z₀ : ℕ → ℝ := fun j => ∑ l ∈ (td.local_finite (R₀_seq j)).toFinset.filter (· ∈ S), PartIIHorizontal.layerWeight D l
  have hZ₀_pos : ∀ j, 0 < Z₀ j := fun j => by
    convert hZ₀_pos_raw j using 2
    ext l; simp
  have hFol₀ : ∀ w : ℝ, 0 < w → Tendsto (fun j =>
      (∑ l ∈ (td.local_finite (R₀_seq j + w)).toFinset.filter
        (fun l => l ∈ S ∧ R₀_seq j - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l) / Z₀ j)
      atTop (𝓝 0) := fun w hw => by
    refine (hFol₀_raw w hw).congr fun j => ?_
    congr 1
    · exact Finset.sum_congr (by ext l; simp) fun _ _ => rfl
    · exact Finset.sum_congr (by ext l; simp) fun _ _ => rfl
  have hmult_short : ∀ l ∈ S, (Finset.univ.filter fun p : ZMod n' × Fin 4 => shortDir p ∈ DualLattice2 (D.basis l)).card = 4 := by
    intro l hl
    have hset : (Finset.univ.filter fun p : ZMod n' × Fin 4 => shortDir p ∈ DualLattice2 (D.basis l)) =
        Finset.univ.image (fun r : Fin 4 => (typeOf l, r)) := by
      ext ⟨t, r⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hshortDir_iff]
      constructor
      · rintro ⟨_, ht⟩; exact ⟨r, by rw [ht]⟩
      · rintro ⟨r', hr'⟩; obtain ⟨ht, _⟩ := Prod.mk.inj hr'; exact ⟨hl, ht⟩
    rw [hset, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2, Finset.card_fin]
  have hmult_dir : ∀ l ∈ S, (Finset.univ.filter fun k : ZMod (2 * n') => dir k ∈ DualLattice2 (D.basis l)).card = 4 := by
    intro l hl
    have hset : (Finset.univ.filter fun k : ZMod (2 * n') => dir k ∈ DualLattice2 (D.basis l)) =
        Finset.univ.image (slot1 n' m' (typeOf l)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hdir_iff,
        ← slot1_mem_iff (typeOf l) k]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hl, h⟩⟩
    rw [hset, Finset.card_image_of_injective _ (slot1_inj hm'_pos h3m_lt (typeOf l)), Finset.card_fin]
  let ρ : Fin 3 → ℕ → E2 → ℝ := fun idx j ξ =>
    match idx.1 with
    | 0 => ((4 : ℝ) * Z₀ j)⁻¹ * ∑ p : ZMod n' × Fin 4,
        ‖∑ l ∈ (td.local_finite (R₀_seq j)).toFinset.filter (fun l => shortDir p ∈ DualLattice2 (D.basis l)),
          (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (shortDir p) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
    | 1 => ((4 : ℝ) * Z₀ j)⁻¹ * ∑ k : ZMod (2 * n'),
        ‖∑ l ∈ (td.local_finite (R₀_seq j)).toFinset.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
          (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (dir k) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
    | _ => ((4 : ℝ) * Z₀ j)⁻¹ * ∑ k : ZMod (2 * n'),
        ‖∑ l ∈ (td.local_finite (R₀_seq j)).toFinset.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
          (PartIIHorizontal.layerWeight D l : ℂ) *
            ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
            PartIIHorizontal.layerMark D (dir k) l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hρ_cont : ∀ idx j, Continuous (ρ idx j) := fun idx j => by
    fin_cases idx <;> dsimp [ρ] <;>
      exact continuous_const.mul (continuous_sum_finset_V Finset.univ fun _ _ =>
        (continuous_sum_finset_V _ fun _ _ => continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)
  have hρ_nn : ∀ idx j ξ, 0 ≤ ρ idx j ξ := fun idx j ξ => by
    have hZ0p : 0 < Z₀ j := hZ₀_pos j
    fin_cases idx <;> dsimp [ρ] <;>
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hρ_bdd : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ idx j, ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), ρ idx j ξ ≤ C := by
    intro r
    obtain ⟨C0, hC0_nn, hC0⟩ := agg_local_L1_bound td (R := R₀_seq) shortDir (fun _ _ => 1) (fun _ _ => by simp)
      (by omega : 0 < 4) (fun p l hm => ((hshortDir_iff p l).mp hm).1) hmult_short hZ₀_pos
      (fun _ => Finset.sum_congr (by ext l; simp) fun _ _ => rfl) r
    obtain ⟨C1, hC1_nn, hC1⟩ := agg_local_L1_bound td (R := R₀_seq) dir (fun _ _ => 1) (fun _ _ => by simp)
      (by omega : 0 < 4) (fun k l hm => ((hdir_iff k l).mp hm).1) hmult_dir hZ₀_pos
      (fun _ => Finset.sum_congr (by ext l; simp) fun _ _ => rfl) r
    obtain ⟨C2, hC2_nn, hC2⟩ := agg_local_L1_bound td (R := R₀_seq) dir
      (fun k l => ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ))
      (fun k l => by split_ifs <;> simp)
      (by omega : 0 < 4) (fun k l hm => ((hdir_iff k l).mp hm).1) hmult_dir hZ₀_pos
      (fun _ => Finset.sum_congr (by ext l; simp) fun _ _ => rfl) r
    refine ⟨max C0 (max C1 C2), le_trans hC0_nn (le_max_left _ _), fun idx j => ?_⟩
    fin_cases idx
    · have h0 : ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), ρ 0 j ξ ≤ C0 := by
        convert hC0 j using 1
        refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun ξ _ => ?_
        dsimp [ρ]; simp only [mul_one]
      exact le_trans h0 (le_max_left _ _)
    · have h1 : ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), ρ 1 j ξ ≤ C1 := by
        convert hC1 j using 1
        refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun ξ _ => ?_
        dsimp [ρ]; simp only [mul_one]
      exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (hC2 j) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨φ_sub, ηs, hφ_mono, hηs_fin, hηs_vague⟩ :=
    SpectralTools.exists_radon_vague_limit_fin ρ hρ_cont hρ_nn hρ_bdd
  let R : ℕ → ℝ := R₀_seq ∘ φ_sub
  let Z : ℕ → ℝ := Z₀ ∘ φ_sub
  let η_h : Measure E2 := ηs 0
  let η_k : Measure E2 := ηs 1
  let η_flip : Measure E2 := ηs 2
  haveI : IsFiniteMeasureOnCompacts η_h := hηs_fin 0
  haveI : IsFiniteMeasureOnCompacts η_k := hηs_fin 1
  haveI : IsFiniteMeasureOnCompacts η_flip := hηs_fin 2
  have hZ_pos : ∀ j, 0 < Z j := fun j => hZ₀_pos (φ_sub j)
  have hZ_def : ∀ j, Z j = ∑ l ∈ (td.local_finite (R j)).toFinset.filter (· ∈ S), PartIIHorizontal.layerWeight D l :=
    fun _ => rfl
  have hFol : ∀ w : ℝ, 0 < w → Tendsto (fun j =>
      (∑ l ∈ (td.local_finite (R j + w)).toFinset.filter
        (fun l => l ∈ S ∧ R j - w ≤ ‖D.transverse l‖), PartIIHorizontal.layerWeight D l) / Z j)
      atTop (𝓝 0) := fun w hw => (hFol₀ w hw).comp hφ_mono.tendsto_atTop
  have hbessel_h : ∀ c : E2, η_h (Metric.ball c (1 / 2)) ≤ 1 :=
    agg_bessel_ball_of_vague td (R := R) shortDir (fun _ _ => 1) (fun _ _ => by simp) (by omega : 0 < 4)
      (fun p l hm => ((hshortDir_iff p l).mp hm).1) hmult_short hZ_pos
      (fun _ => Finset.sum_congr (by ext l; simp [R]) fun _ _ => rfl)
      (fun g hg_c hg_s => (hηs_vague 0 g hg_c hg_s).congr fun j =>
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          dsimp [ρ, R, Z, Function.comp_apply]; simp only [Nat.cast_ofNat, mul_one]))
  have hbessel_k : ∀ c : E2, η_k (Metric.ball c (1 / 2)) ≤ 1 :=
    agg_bessel_ball_of_vague td (R := R) dir (fun _ _ => 1) (fun _ _ => by simp) (by omega : 0 < 4)
      (fun k l hm => ((hdir_iff k l).mp hm).1) hmult_dir hZ_pos
      (fun _ => Finset.sum_congr (by ext l; simp [R]) fun _ _ => rfl)
      (fun g hg_c hg_s => (hηs_vague 1 g hg_c hg_s).congr fun j =>
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          dsimp [ρ, R, Z, Function.comp_apply]; simp only [Nat.cast_ofNat, mul_one]))
  have hbessel_flip : ∀ c : E2, η_flip (Metric.ball c (1 / 2)) ≤ 1 :=
    agg_bessel_ball_of_vague td (R := R) dir
      (fun k l => ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ))
      (fun k l => by split_ifs <;> simp) (by omega : 0 < 4)
      (fun k l hm => ((hdir_iff k l).mp hm).1) hmult_dir hZ_pos
      (fun _ => Finset.sum_congr (by ext l; simp [R]) fun _ _ => rfl)
      (fun g hg_c hg_s => (hηs_vague 2 g hg_c hg_s).congr fun j =>
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          dsimp [ρ, R, Z, Function.comp_apply]; simp only [Nat.cast_ofNat]))
  have hgap_h : η_h (Metric.ball (0 : E2) (Real.sqrt (1 - x))) = 0 := by
    have h := agg_marked_gap_vague_zero td (R := R) shortDir hshortDir_ne hshortDir_norm (by omega : 0 < 4)
      (fun p l hm => ((hshortDir_iff p l).mp hm).1) hmult_short hZ_pos
      (fun _ => Finset.sum_congr (by ext l; simp [R]) fun _ _ => rfl)
      (fun w hw => (hFol w hw).congr fun j => by congr 1; exact Finset.sum_congr (by ext l; simp) fun _ _ => rfl)
      (fun g hg_c hg_s => (hηs_vague 0 g hg_c hg_s).congr fun j =>
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          dsimp [ρ, R, Z, Function.comp_apply]; simp only [Nat.cast_ofNat]))
    rwa [Real.sq_sqrt hx_pos.le, max_eq_right (by linarith)] at h
  have hgap_k : η_k (Metric.ball (0 : E2) (Real.sqrt (1 - y))) = 0 := by
    have h := agg_marked_gap_vague_zero td (R := R) dir hdir_ne hdir_norm (by omega : 0 < 4)
      (fun k l hm => ((hdir_iff k l).mp hm).1) hmult_dir hZ_pos
      (fun _ => Finset.sum_congr (by ext l; simp [R]) fun _ _ => rfl)
      (fun w hw => (hFol w hw).congr fun j => by congr 1; exact Finset.sum_congr (by ext l; simp) fun _ _ => rfl)
      (fun g hg_c hg_s => (hηs_vague 1 g hg_c hg_s).congr fun j =>
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
          dsimp [ρ, R, Z, Function.comp_apply]; simp only [Nat.cast_ofNat]))
    rwa [Real.sq_sqrt hy_pos.le, max_eq_right (by linarith)] at h
  have hSn_filter_short : ∀ (j : ℕ) (p : ZMod n' × Fin 4),
      ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => typeOf l = p.1) =
      (td.local_finite (R j)).toFinset.filter (fun l => shortDir p ∈ DualLattice2 (D.basis l)) := fun j p => by
    ext l; simp only [Finset.mem_filter, hshortDir_iff]; tauto
  have hSn_filter_dir : ∀ (j : ℕ) (k : ZMod (2 * n')),
      ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => dir k ∈ DualLattice2 (D.basis l)) =
      (td.local_finite (R j)).toFinset.filter (fun l => dir k ∈ DualLattice2 (D.basis l)) := fun j k => by
    ext l; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, ((hdir_iff k l).mp h2).1⟩, h2⟩⟩
  -- Single-label bound `hsingle` and attenuated double-label bound `hdouble`:
  have hsingle : Real.pi / 4 + max 0 (gainL (1 / 2) (Real.sqrt (1 - x))) ≤ u := by
    have hlim_eps : ∀ ε : ℝ, 0 < ε → Real.pi / 2 - 2 * ε - u ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η_h := by
      intro ε hε
      obtain ⟨φ, hφ_supp, hφ_smooth, hφ_ball, hφ_bd, hφ_int⟩ :=
        SpectralTools.exists_radial_bump_int_ge (s := 1 / 2) (ε := ε) (by norm_num) hε
      let conv : E2 → ℝ := fun ξ => ∫ v : E2, φ v * φ (v - ξ)
      obtain ⟨hconv_cont, hconv_supp⟩ := conv_props_V (by norm_num) (by norm_num)
        hφ_smooth.continuous hφ_supp hφ_ball hφ_smooth.continuous hφ_supp hφ_ball
      have hstep : ∀ j : ℕ, 2 * (∫ v : E2, φ v) - u ≤ ∫ ξ : E2, conv ξ * ρ 0 (φ_sub j) ξ := fun j => by
        have hfb := (slot_operators_finite_bounds td hu_pos hy_pos hy_lt1 hw_const hm'_pos h3m_lt V dir hdir_ne hdir_norm
          S typeOf hdir_iff ((td.local_finite (R j)).toFinset.filter (· ∈ S)) (fun l hl => (Finset.mem_filter.mp hl).2)
          (hZ_pos j) (hZ_def j) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl φ φ hφ_supp hφ_smooth hφ_ball hφ_bd
          hφ_supp hφ_smooth hφ_ball hφ_bd).1
        refine le_trans (le_of_eq (by ring)) (le_trans hfb (le_of_eq ?_))
        have hint_p : ∀ p : ZMod n' × Fin 4, Integrable (fun ξ : E2 => conv ξ *
            ‖∑ l ∈ (td.local_finite (R j)).toFinset.filter (fun l => shortDir p ∈ DualLattice2 (D.basis l)),
              (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (shortDir p) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun p =>
          (hconv_cont.mul ((continuous_sum_finset_V _ fun _ _ =>
            continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
            hconv_supp.mul_right
        rw [show (∑ t : ZMod n', ∑ r : Fin 4,
            ∫ ξ : E2, conv ξ * ‖∑ l ∈ ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => typeOf l = t),
              (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)) l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
            ∑ p : ZMod n' × Fin 4,
              ∫ ξ : E2, conv ξ * ‖∑ l ∈ ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => typeOf l = p.1),
                (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (shortDir p) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 by
          rw [Fintype.sum_prod_type]]
        simp_rw [hSn_filter_short j]
        rw [← integral_sum_finset_V Finset.univ fun p _ => hint_p p, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only [ρ, Z, Function.comp_apply]
        rw [← Finset.mul_sum, mul_left_comm]
        congr 2
      have hlim := ge_of_tendsto (hηs_vague 0 conv hconv_cont hconv_supp) (Filter.Eventually.of_forall hstep)
      have hconv_le : ∫ ξ : E2, conv ξ ∂η_h ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η_h :=
        integral_mono (hconv_cont.integrable_of_hasCompactSupport hconv_supp) (SpectralTools.integrable_diskOverlap η_h)
          fun ξ => SpectralTools.conv_le_diskOverlap (by norm_num) (by norm_num)
            hφ_smooth.continuous hφ_supp hφ_ball hφ_bd hφ_smooth.continuous hφ_supp hφ_ball hφ_bd ξ
      have hpi : Real.pi / 4 - ε ≤ ∫ v : E2, φ v := by
        have : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
        linarith
      linarith
    have hlow : Real.pi / 2 - u ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η_h := by
      by_contra hlt; push Not at hlt
      have := hlim_eps (((Real.pi / 2 - u) - ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η_h) / 4) (by linarith)
      linarith
    have hup := diskOverlap_integral_le_sub_gainL hbessel_h (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hgap_h
    have hpi4 : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
    linarith
  have hdouble : ∀ s : ℝ, 0 < s → 2 * s ≤ Real.sqrt (1 - y) →
      Real.pi / 4 + max 0 (gainL s (Real.sqrt (1 - x))) +
        (1 - 2 * (1 - x / y) ^ 2) * max 0 (gainL s (Real.sqrt (1 - y))) ≤ u := by
    intro s hs0 h2s
    have hs1 : s ≤ 1 / 2 := by
      have hk_lt1 : Real.sqrt (1 - y) < 1 :=
        calc Real.sqrt (1 - y) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
          _ = 1 := Real.sqrt_one
      linarith
    have hlim_eps : ∀ ε : ℝ, 0 < ε →
        Real.pi / 4 + 2 * Real.pi * s ^ 2 - 3 * ε - u ≤
          (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_h) +
          V.d * (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_k) +
          (1 - V.d) * (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_flip) := by
      intro ε hε
      obtain ⟨φ, hφ_supp, hφ_smooth, hφ_ball, hφ_bd, hφ_int⟩ :=
        SpectralTools.exists_radial_bump_int_ge (s := 1 / 2) (ε := ε) (by norm_num) hε
      obtain ⟨ψ, hψ_supp, hψ_smooth, hψ_ball, hψ_bd, hψ_int⟩ :=
        SpectralTools.exists_radial_bump_int_ge (s := s) (ε := ε) hs0 hε
      let conv1 : E2 → ℝ := fun ξ => ∫ v : E2, φ v * ψ (v - ξ)
      let conv2 : E2 → ℝ := fun ξ => ∫ v : E2, ψ v * φ (v - ξ)
      obtain ⟨hconv1_cont, hconv1_supp⟩ := conv_props_V (by norm_num) hs0
        hφ_smooth.continuous hφ_supp hφ_ball hψ_smooth.continuous hψ_supp hψ_ball
      obtain ⟨hconv2_cont, hconv2_supp⟩ := conv_props_V hs0 (by norm_num)
        hψ_smooth.continuous hψ_supp hψ_ball hφ_smooth.continuous hφ_supp hφ_ball
      have hstep : ∀ j : ℕ,
          (∫ v : E2, φ v) + 2 * (∫ v : E2, ψ v) - u ≤
            (∫ ξ : E2, conv1 ξ * ρ 0 (φ_sub j) ξ) +
            V.d * (∫ ξ : E2, conv2 ξ * ρ 1 (φ_sub j) ξ) +
            (1 - V.d) * (∫ ξ : E2, conv2 ξ * ρ 2 (φ_sub j) ξ) := fun j => by
        have hfb := (slot_operators_finite_bounds td hu_pos hy_pos hy_lt1 hw_const hm'_pos h3m_lt V dir hdir_ne hdir_norm
          S typeOf hdir_iff ((td.local_finite (R j)).toFinset.filter (· ∈ S)) (fun l hl => (Finset.mem_filter.mp hl).2)
          (hZ_pos j) (hZ_def j) hs0 hs1 φ ψ hφ_supp hφ_smooth hφ_ball hφ_bd
          hψ_supp hψ_smooth hψ_ball hψ_bd).2 h2s
        refine le_trans hfb (le_of_eq ?_)
        have hrew0 : (4 * Z j)⁻¹ * (∑ t : ZMod n', ∑ r : Fin 4,
              ∫ ξ : E2, conv1 ξ * ‖∑ l ∈ ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => typeOf l = t),
                (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
            ∫ ξ : E2, conv1 ξ * ρ 0 (φ_sub j) ξ := by
          have hint_p : ∀ p : ZMod n' × Fin 4, Integrable (fun ξ : E2 => conv1 ξ *
              ‖∑ l ∈ (td.local_finite (R j)).toFinset.filter (fun l => shortDir p ∈ DualLattice2 (D.basis l)),
                (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (shortDir p) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun p =>
            (hconv1_cont.mul ((continuous_sum_finset_V _ fun _ _ =>
              continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
              hconv1_supp.mul_right
          rw [show (∑ t : ZMod n', ∑ r : Fin 4,
              ∫ ξ : E2, conv1 ξ * ‖∑ l ∈ ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => typeOf l = t),
                (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (dir (slot2 n' m' t r) - dir (slot1 n' m' t r)) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
              ∑ p : ZMod n' × Fin 4,
                ∫ ξ : E2, conv1 ξ * ‖∑ l ∈ ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => typeOf l = p.1),
                  (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (shortDir p) l *
                    Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 by
            rw [Fintype.sum_prod_type]]
          simp_rw [hSn_filter_short j]
          rw [← integral_sum_finset_V Finset.univ fun p _ => hint_p p, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only [ρ, Z, Function.comp_apply]
          rw [← Finset.mul_sum, mul_left_comm]
          congr 2
        have hrew1 : (4 * Z j)⁻¹ * (∑ k : ZMod (2 * n'),
              ∫ ξ : E2, conv2 ξ * ‖∑ l ∈ ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
                (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (dir k) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
            ∫ ξ : E2, conv2 ξ * ρ 1 (φ_sub j) ξ := by
          have hint_k : ∀ k : ZMod (2 * n'), Integrable (fun ξ : E2 => conv2 ξ *
              ‖∑ l ∈ (td.local_finite (R j)).toFinset.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
                (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (dir k) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun k =>
            (hconv2_cont.mul ((continuous_sum_finset_V _ fun _ _ =>
              continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
              hconv2_supp.mul_right
          simp_rw [hSn_filter_dir j]
          rw [← integral_sum_finset_V Finset.univ fun k _ => hint_k k, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only [ρ, Z, Function.comp_apply]
          rw [← Finset.mul_sum, mul_left_comm]
          congr 2
        have hrew2 : (4 * Z j)⁻¹ * (∑ k : ZMod (2 * n'),
              ∫ ξ : E2, conv2 ξ * ‖∑ l ∈ ((td.local_finite (R j)).toFinset.filter (· ∈ S)).filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
                (PartIIHorizontal.layerWeight D l : ℂ) *
                  ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
                  PartIIHorizontal.layerMark D (dir k) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
            ∫ ξ : E2, conv2 ξ * ρ 2 (φ_sub j) ξ := by
          have hint_k : ∀ k : ZMod (2 * n'), Integrable (fun ξ : E2 => conv2 ξ *
              ‖∑ l ∈ (td.local_finite (R j)).toFinset.filter (fun l => dir k ∈ DualLattice2 (D.basis l)),
                (PartIIHorizontal.layerWeight D l : ℂ) *
                  ((if typeOf l = qMod n' k then (1 : ℝ) else -1 : ℝ) : ℂ) *
                  PartIIHorizontal.layerMark D (dir k) l *
                  Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) volume := fun k =>
            (hconv2_cont.mul ((continuous_sum_finset_V _ fun _ _ =>
              continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)).integrable_of_hasCompactSupport
              hconv2_supp.mul_right
          simp_rw [hSn_filter_dir j]
          rw [← integral_sum_finset_V Finset.univ fun k _ => hint_k k, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only [ρ, Z, Function.comp_apply]
          rw [← Finset.mul_sum, mul_left_comm]
          congr 2
        rw [hrew0, hrew1, hrew2]
      have htend := ((hηs_vague 0 conv1 hconv1_cont hconv1_supp).add
        ((hηs_vague 1 conv2 hconv2_cont hconv2_supp).const_mul V.d)).add
        ((hηs_vague 2 conv2 hconv2_cont hconv2_supp).const_mul (1 - V.d))
      have hlim := ge_of_tendsto htend (Filter.Eventually.of_forall hstep)
      have hc1_le : ∫ ξ : E2, conv1 ξ ∂η_h ≤ ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_h :=
        integral_mono (hconv1_cont.integrable_of_hasCompactSupport hconv1_supp) (SpectralTools.integrable_diskOverlap η_h)
          fun ξ => SpectralTools.conv_le_diskOverlap (by norm_num) hs0
            hφ_smooth.continuous hφ_supp hφ_ball hφ_bd hψ_smooth.continuous hψ_supp hψ_ball hψ_bd ξ
      have hc2_k_le : ∫ ξ : E2, conv2 ξ ∂η_k ≤ ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_k :=
        integral_mono (hconv2_cont.integrable_of_hasCompactSupport hconv2_supp) (SpectralTools.integrable_diskOverlap η_k)
          fun ξ => by
            rw [SpectralTools.diskOverlap_comm]
            exact SpectralTools.conv_le_diskOverlap hs0 (by norm_num)
              hψ_smooth.continuous hψ_supp hψ_ball hψ_bd hφ_smooth.continuous hφ_supp hφ_ball hφ_bd ξ
      have hc2_f_le : ∫ ξ : E2, conv2 ξ ∂η_flip ≤ ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_flip :=
        integral_mono (hconv2_cont.integrable_of_hasCompactSupport hconv2_supp) (SpectralTools.integrable_diskOverlap η_flip)
          fun ξ => by
            rw [SpectralTools.diskOverlap_comm]
            exact SpectralTools.conv_le_diskOverlap hs0 (by norm_num)
              hψ_smooth.continuous hψ_supp hψ_ball hψ_bd hφ_smooth.continuous hφ_supp hφ_ball hφ_bd ξ
      have hpi : Real.pi / 4 - ε ≤ ∫ v : E2, φ v := by
        have : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
        linarith
      nlinarith [hlim, hc1_le, hc2_k_le, hc2_f_le, hpi, hψ_int, hVd_nn, V.d_le_one]
    have hlow : Real.pi / 4 + 2 * Real.pi * s ^ 2 - u ≤
        (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_h) +
        V.d * (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_k) +
        (1 - V.d) * (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_flip) := by
      by_contra hlt; push Not at hlt
      set diff := (Real.pi / 4 + 2 * Real.pi * s ^ 2 - u) -
        ((∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_h) +
          V.d * (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_k) +
          (1 - V.d) * (∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂η_flip)) with hdiff_def
      have := hlim_eps (diff / 6) (by linarith [hdiff_def])
      linarith [hdiff_def]
    have hup_h := diskOverlap_integral_le_sub_gainL hbessel_h hs0 hs1 hgap_h
    have hup_k := diskOverlap_integral_le_sub_gainL hbessel_k hs0 hs1 hgap_k
    have hup_f := diskOverlap_integral_le_pi_sq hbessel_flip hs0
    have hgain_k_nn : 0 ≤ max 0 (gainL s (Real.sqrt (1 - y))) := le_max_left _ _
    have hVd_gain : (1 - 2 * (1 - x / y) ^ 2) * max 0 (gainL s (Real.sqrt (1 - y))) ≤
        V.d * max 0 (gainL s (Real.sqrt (1 - y))) :=
      mul_le_mul_of_nonneg_right hd0_le_Vd hgain_k_nn
    nlinarith [hlow, hup_h, hup_k, hup_f, hVd_nn, V.d_le_one, hVd_gain]
  exact PartVRetained.partV_no_cycle_params hY x y u hx_lo hxy_lt hy_hi hu_lo hu_hi hdet hsingle hdouble

set_option maxHeartbeats 600000 in
/-- Part III acyclic path rigidity: in the `1/2 < x < y = z` case, when no cycles of shared
longer directions occur, sign propagation along paths produces global marks for `v, w` and
`Input_Y.partIII_VI_planar_limit` + `Input_K` + `Input_H` gives `X.Rigid`. -/
theorem partIII_acyclic_rigid
    (hY : Input_Y) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (b₀ : Frame2) (hb₀ : LinearIndependent ℝ b₀)
    (harea_lo : Real.sqrt 3 < area2 b₀) (harea_hi : area2 b₀ ≤ 2)
    (hrot : ∀ l, ∃ θ : ℝ, Lattice2 (D.basis l) = (rot2 θ) '' Lattice2 b₀)
    (R₀ : PartIIIGeometry.ReducedBasis2 (DualLattice2 b₀))
    (hx_lo : 1 / 2 < ‖R₀.v‖ ^ 2)
    (hxy_lt : ‖R₀.v‖ ^ 2 < ‖R₀.w‖ ^ 2)
    (hyz_eq : ‖R₀.w‖ ^ 2 = ‖R₀.v - R₀.w‖ ^ 2)
    (hno_cyc : ∀ (n : ℕ) (hn : 3 ≤ n) (f : Fin n → D.Layer),
      (∀ i j : Fin n, i ≠ j → Lattice2 (D.basis (f i)) ≠ Lattice2 (D.basis (f j))) →
      ¬ (∀ i : Fin n, ∃ a : E2, ‖a‖ = ‖R₀.w‖ ∧
        a ∈ DualLattice2 (D.basis (f i)) ∧
        a ∈ DualLattice2 (D.basis (f ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)))) :
    X.Rigid := by
  -- Step 1: Constant area `2u`, transverse data `td`, and reduced determinant identity.
  have harea_all : ∀ l, area2 (D.basis l) = area2 b₀ := fun l => by
    obtain ⟨θ, hθ⟩ := hrot l
    exact area2_eq_of_rot2 (D.indep l) hb₀ hθ
  have harea_le2 : ∀ l, area2 (D.basis l) ≤ 2 := fun l => (harea_all l).le.trans harea_hi
  have td := PartIIHorizontal.transverse_data_of_unit_gap X hb hg D harea_le2
  set u : ℝ := area2 b₀ / 2 with hu_def
  have hu_lo : Real.sqrt 3 / 2 ≤ u := by linarith
  have hu_hi : u ≤ 1 := by linarith
  have hu_pos : 0 < u := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hweight_const : ∀ l, PartIIHorizontal.layerWeight D l = u⁻¹ := fun l => by
    unfold PartIIHorizontal.layerWeight; rw [harea_all l, hu_def]; field_simp [hu_pos.ne']
  have hdb₀ := PartIIHorizontal.dualBasis2_spec b₀ hb₀
  let db₀ : Frame2 := PartIIHorizontal.dualBasis2 b₀
  have hR₀_area : area2 ![R₀.v, R₀.w] = 1 / (2 * u) := by
    have hrot0 : Lattice2 ![R₀.v, R₀.w] = (rot2 0) '' Lattice2 db₀ := by
      have hid : ∀ x : E2, rot2 0 x = x := fun x => by ext i; fin_cases i <;> simp [rot2, rot2Map]
      rw [R₀.gen, ← hdb₀.2.1]; ext x; simp [hid, db₀]
    rw [area2_eq_of_rot2 R₀.indep hdb₀.1 hrot0, hdb₀.2.2.1, hu_def, one_div]; ring_nf
  obtain ⟨hxy, hyz, hzx, hdet_id⟩ := PartIIIGeometry.reduced_det_identity R₀ u hu_pos hR₀_area
  set x : ℝ := ‖R₀.v‖ ^ 2
  set y : ℝ := ‖R₀.w‖ ^ 2
  have hdet_y : u ^ (-2 : ℤ) = 4 * x * y - (x + y - y) ^ 2 := by
    simpa [x, y, ← hyz_eq] using hdet_id
  -- Step 2: Canonical angle representative per distinct dual lattice type + acyclic sign propagation.
  have hdual_rot : ∀ l, ∃ θ : ℝ, DualLattice2 (D.basis l) = (rot2 θ) '' Lattice2 db₀ := by
    intro l
    obtain ⟨θ, hθ⟩ := hrot l
    refine ⟨θ, ?_⟩
    have hb0_rot : Lattice2 (fun i => rot2 θ (b₀ i)) = (rot2 θ) '' Lattice2 b₀ := by
      ext v; constructor
      · rintro ⟨n, rfl⟩; exact ⟨shift2 b₀ n, ⟨n, rfl⟩, by simp [shift2]⟩
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp [shift2]⟩
    rw [dual_eq_of_lattice_eq (hθ.trans hb0_rot.symm), dual_rot2_image, hdb₀.2.1]
  let TypeSet := {L : Set E2 // ∃ l : D.Layer, DualLattice2 (D.basis l) = L}
  let layerOf : TypeSet → D.Layer := fun T => T.2.choose
  have hlayerOf : ∀ T : TypeSet, DualLattice2 (D.basis (layerOf T)) = T.1 := fun T => T.2.choose_spec
  let θType : TypeSet → ℝ := fun T => (hdual_rot (layerOf T)).choose
  have hθType : ∀ T : TypeSet, (rot2 (θType T)) '' Lattice2 db₀ = T.1 := fun T =>
    ((hdual_rot (layerOf T)).choose_spec).symm.trans (hlayerOf T)
  let Θ : Set ℝ := Set.range θType
  let R₀_db : PartIIIGeometry.ReducedBasis2 (Lattice2 db₀) :=
    { v := R₀.v, w := R₀.w, indep := R₀.indep, gen := R₀.gen.trans hdb₀.2.1.symm,
      v_pos := R₀.v_pos, le_vw := R₀.le_vw,
      inner_nonneg := R₀.inner_nonneg, inner_le_half := R₀.inner_le_half }
  have hacyc_Θ : ∀ (n : ℕ) (g : Fin n → ℝ) (hn : 3 ≤ n),
      (∀ i, g i ∈ Θ) →
      (∀ i j : Fin n, i ≠ j → (rot2 (g i)) '' Lattice2 db₀ ≠ (rot2 (g j)) '' Lattice2 db₀) →
      ¬ (∀ i : Fin n, ∃ a : E2, ‖a‖ = ‖R₀_db.w‖ ∧
          a ∈ (rot2 (g i)) '' Lattice2 db₀ ∧
          a ∈ (rot2 (g ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) '' Lattice2 db₀) := by
    intro n g hn hg_mem hg_dist hg_cyc
    choose T hT using hg_mem
    let f : Fin n → D.Layer := fun i => layerOf (T i)
    have hf_dual : ∀ i : Fin n, DualLattice2 (D.basis (f i)) = (rot2 (g i)) '' Lattice2 db₀ := fun i => by
      rw [hlayerOf (T i), ← hθType (T i), hT i]
    apply hno_cyc n hn f
    · intro i j hij heq
      exact hg_dist i j hij (by rw [← hf_dual i, ← hf_dual j]; exact dual_eq_of_lattice_eq heq)
    · intro i
      obtain ⟨a, ha_norm, ha1, ha2⟩ := hg_cyc i
      exact ⟨a, ha_norm, (hf_dual i).symm ▸ ha1, (hf_dual ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩).symm ▸ ha2⟩
  obtain ⟨vRole, wRole, hRole_gen, hRole_compat⟩ :=
    PartIIIGeometry.acyclic_path_sign_propagation db₀ hdb₀.1 R₀_db hx_lo hxy_lt hyz_eq Θ hacyc_Θ
  let typeOf : D.Layer → TypeSet := fun l => ⟨DualLattice2 (D.basis l), ⟨l, rfl⟩⟩
  let tOf : D.Layer → Θ := fun l => ⟨θType (typeOf l), ⟨typeOf l, rfl⟩⟩
  let vL : D.Layer → E2 := fun l => vRole (tOf l)
  let wL : D.Layer → E2 := fun l => wRole (tOf l)
  have htype_eq : ∀ l, (rot2 (tOf l).1) '' Lattice2 db₀ = DualLattice2 (D.basis l) := fun l =>
    hθType (typeOf l)
  have hRole_l : ∀ l, Lattice2 ![vL l, wL l] = DualLattice2 (D.basis l) ∧
      ‖vL l‖ = ‖R₀.v‖ ∧ ‖wL l‖ = ‖R₀.w‖ ∧ ‖wL l - vL l‖ = ‖R₀.w‖ := fun l => by
    have h := hRole_gen (tOf l)
    rw [htype_eq l] at h; exact h
  have hvL_mem : ∀ l, vL l ∈ DualLattice2 (D.basis l) := fun l =>
    (hRole_l l).1 ▸ ⟨![1, 0], by simp [shift2]⟩
  have hwL_mem : ∀ l, wL l ∈ DualLattice2 (D.basis l) := fun l =>
    (hRole_l l).1 ▸ ⟨![0, 1], by simp [shift2]⟩
  have hvwL_mem : ∀ l, vL l - wL l ∈ DualLattice2 (D.basis l) := fun l =>
    (hRole_l l).1 ▸ ⟨![1, -1], by simp [shift2, sub_eq_add_neg]⟩
  have hvL_norm : ∀ l, ‖vL l‖ ^ 2 = x := fun l => by rw [(hRole_l l).2.1]
  have hwL_norm : ∀ l, ‖wL l‖ ^ 2 = y := fun l => by rw [(hRole_l l).2.2.1]
  have hvwL_norm : ∀ l, ‖vL l - wL l‖ ^ 2 = y := fun l => by
    rw [norm_sub_rev, (hRole_l l).2.2.2]
  -- Helper: any vector `a ∈ DualLattice2 (D.basis l)` with `0 < ‖a‖ < 1` is one of `±vL l, ±wL l, ±(wL l - vL l)`.
  have hshort_l : ∀ (l : D.Layer) (a : E2), a ∈ DualLattice2 (D.basis l) → a ≠ 0 → ‖a‖ < 1 →
      a = vL l ∨ a = -(vL l) ∨ a = wL l ∨ a = -(wL l) ∨ a = wL l - vL l ∨ a = -(wL l - vL l) := by
    intro l a ha ha0 ha1
    -- `R₀_db` rotated by `θ = (tOf l).1` gives a reduced basis of `DualLattice2 (D.basis l)`; better:
    -- `![vL l, wL l]` itself is a reduced basis of `DualLattice2 (D.basis l)`!
    have h2ip : 2 * ⟪vL l, wL l⟫_ℝ = ‖vL l‖ ^ 2 := by
      have hsub := norm_sub_sq_real (wL l) (vL l)
      rw [real_inner_comm, (hRole_l l).2.2.2, (hRole_l l).2.2.1] at hsub; linarith
    have hind_l : LinearIndependent ℝ ![vL l, wL l] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsq : ‖c 0 • vL l + c 1 • wL l‖ ^ 2 = 0 := by
        have : c 0 • vL l + c 1 • wL l = 0 := by simpa [Fin.sum_univ_two] using hc
        rw [this, norm_zero, zero_pow (by decide)]
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, conj_trivial] at hsq
      simp only [Real.norm_eq_abs, mul_pow, sq_abs] at hsq
      have hpos_v : 0 < ‖vL l‖ ^ 2 := by rw [hvL_norm l]; linarith
      have hlt_vw : ‖vL l‖ ^ 2 < ‖wL l‖ ^ 2 := by rw [hvL_norm l, hwL_norm l]; exact hxy_lt
      have hq : (c 0 + c 1 / 2) ^ 2 * ‖vL l‖ ^ 2 + (3 / 4) * c 1 ^ 2 * ‖vL l‖ ^ 2 ≤ 0 := by
        nlinarith [hsq, h2ip, hlt_vw, sq_nonneg (c 0), sq_nonneg (c 1)]
      have hc1 : c 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c 0 + c 1 / 2), hpos_v, hq, sq_nonneg (c 1)])
      have hc0 : c 0 = 0 := sq_eq_zero_iff.mp (by rw [hc1] at hq; nlinarith [hpos_v, hq, sq_nonneg (c 0)])
      intro i; fin_cases i <;> [exact hc0; exact hc1]
    let Rl : PartIIIGeometry.ReducedBasis2 (DualLattice2 (D.basis l)) :=
      { v := vL l, w := wL l, indep := hind_l, gen := (hRole_l l).1,
        v_pos := by rw [(hRole_l l).2.1]; exact R₀.v_pos,
        le_vw := by rw [hvL_norm l, hwL_norm l]; exact hxy_lt.le,
        inner_nonneg := by linarith [sq_nonneg ‖vL l‖],
        inner_le_half := by linarith }
    exact PartIIIGeometry.short_vectors_in_reduced Rl (by change 1 / 2 < ‖vL l‖ ^ 2; rw [hvL_norm l]; exact hx_lo) ha ha0 ha1
  -- Step 3: Build planar `Config2` `ν` and marks `mv, mw`, verify `PlanarGap` & `MarkedGap`.
  let ν : Config2 := ⟨D.Layer, D.transverse, td.local_finite⟩
  have hν_tb : ν.TranslationBounded2 := by
    obtain ⟨M, hM⟩ := td.local_count
    refine ⟨M, fun t => ?_⟩
    have hsub : (ν.translate t).window 1 ⊆
        (td.local_finite (1 + ‖t‖)).toFinset.filter (fun l => ‖D.transverse l + t‖ < 1) := by
      intro l hl
      have h1 : ‖D.transverse l + t‖ < 1 := (Set.Finite.mem_toFinset _).mp hl
      refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, h1⟩
      change ‖D.transverse l‖ < 1 + ‖t‖
      have htri := norm_sub_le (D.transverse l + t) t
      rw [add_sub_cancel_right] at htri
      linarith
    exact (Finset.card_le_card hsub).trans (hM t)
  have hν_gap : ν.PlanarGap u := by
    intro f hf_supp hf_ball
    have hsum := td.unweighted_gap f hf_supp hf_ball
    have hmul := hsum.mul_left (u : ℂ)
    refine hmul.congr_fun fun l => ?_
    rw [hweight_const l, ← mul_assoc]
    have : (u : ℂ) * ((u⁻¹ : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu_pos.ne')]
    rw [this, one_mul]
  have hmark_norm : ∀ (a : E2) (l : D.Layer), ‖PartIIHorizontal.layerMark D a l‖ = 1 := fun a l => by
    dsimp only [PartIIHorizontal.layerMark]
    rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑⟪a, D.offset l⟫_ℝ =
        ↑(2 * Real.pi * ⟪a, D.offset l⟫_ℝ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  -- Generic marked-gap builder by fiberwise summation of `td.marked_gap`!
  have hmarked_of_unique : ∀ (φ : D.Layer → E2) (r : ℝ),
      0 < r →
      (∀ l, φ l ∈ DualLattice2 (D.basis l)) →
      (∀ l, ‖φ l‖ ^ 2 = r) →
      (r < 1 → ∀ l₀ l, φ l₀ ∈ DualLattice2 (D.basis l) → φ l = φ l₀) →
      ν.MarkedGap (fun l => PartIIHorizontal.layerMark D (φ l) l) (Real.sqrt (max 0 (1 - r))) := by
    intro φ r hr_pos hφ_mem hφ_norm hφ_uniq
    refine ⟨fun l => hmark_norm (φ l) l, fun f hf_supp hf_ball => ?_⟩
    by_cases hr1 : 1 ≤ r
    · have h0 : Real.sqrt (max 0 (1 - r)) = 0 := by rw [max_eq_left (by linarith), Real.sqrt_zero]
      rw [h0, Metric.ball_zero] at hf_ball
      have hf0 : ∀ x, f x = 0 := fun x =>
        image_eq_zero_of_notMem_tsupport fun hx => (Set.mem_empty_iff_false x).mp (hf_ball hx)
      have hFf0 : ∀ y, (𝓕 f) y = 0 := fun y => by
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']
        simp [hf0]
      simp_rw [hFf0, mul_zero]; exact hasSum_zero
    · push Not at hr1
      have hrad : Real.sqrt (max 0 (1 - r)) = Real.sqrt (1 - r) := by rw [max_eq_right (by linarith)]
      have hsumm : Summable fun l : D.Layer =>
          PartIIHorizontal.layerMark D (φ l) l * (𝓕 f) (D.transverse l) := by
        refine Summable.of_norm ((summable_schwartz_on_layers td (𝓕 f)).congr fun l => ?_)
        rw [norm_mul, hmark_norm, one_mul]
      suffices hts : (∑' l : D.Layer, PartIIHorizontal.layerMark D (φ l) l * (𝓕 f) (D.transverse l)) = 0 by
        rw [← hts]; exact hsumm.hasSum
      have hfib_sum : (∑' l : D.Layer, PartIIHorizontal.layerMark D (φ l) l * (𝓕 f) (D.transverse l)) =
          ∑' a : E2, ∑' l : φ ⁻¹' {a}, PartIIHorizontal.layerMark D (φ l.1) l.1 * (𝓕 f) (D.transverse l.1) := by
        have hsig : Summable fun p : Σ a : E2, (φ ⁻¹' {a}) =>
            PartIIHorizontal.layerMark D (φ p.2.1) p.2.1 * (𝓕 f) (D.transverse p.2.1) :=
          (Equiv.sigmaFiberEquiv φ).summable_iff.mpr hsumm
        rw [← (Equiv.sigmaFiberEquiv φ).tsum_eq]
        exact hsig.tsum_sigma' (fun a => hsumm.subtype _)
      rw [hfib_sum]
      have hfiber0 : ∀ a : E2,
          (∑' l : φ ⁻¹' {a}, PartIIHorizontal.layerMark D (φ l.1) l.1 * (𝓕 f) (D.transverse l.1)) = 0 := by
        intro a
        by_cases hne : ∃ l₀ : D.Layer, φ l₀ = a
        · obtain ⟨l₀, rfl⟩ := hne
          have ha_lt1 : ‖φ l₀‖ < 1 := by nlinarith [hφ_norm l₀, hr1, norm_nonneg (φ l₀)]
          have ha_ne0 : φ l₀ ≠ 0 := by
            intro h0
            have : r = 0 := by rw [← hφ_norm l₀, h0, norm_zero, zero_pow (by decide)]
            linarith
          have hmg := td.marked_gap (φ l₀) ha_ne0 f hf_supp (by rwa [hφ_norm l₀])
          have hmul := (hmg.mul_left (u : ℂ)).tsum_eq
          rw [mul_zero] at hmul
          have hfib_eq : (∑' l : φ ⁻¹' {φ l₀}, PartIIHorizontal.layerMark D (φ l.1) l.1 * (𝓕 f) (D.transverse l.1)) =
              ∑' l : D.Layer, (u : ℂ) * (if φ l₀ ∈ DualLattice2 (D.basis l) then
                (PartIIHorizontal.layerWeight D l : ℂ) * PartIIHorizontal.layerMark D (φ l₀) l * (𝓕 f) (D.transverse l)
                else 0) := by
            have hsub_eq : ∀ l : φ ⁻¹' {φ l₀},
                PartIIHorizontal.layerMark D (φ l.1) l.1 * (𝓕 f) (D.transverse l.1) =
                PartIIHorizontal.layerMark D (φ l₀) l.1 * (𝓕 f) (D.transverse l.1) := fun l => by
              have hl : φ l.1 = φ l₀ := l.2
              rw [hl]
            simp_rw [hsub_eq]
            let F0 : D.Layer → ℂ := fun l => PartIIHorizontal.layerMark D (φ l₀) l * (𝓕 f) (D.transverse l)
            change (∑' l : φ ⁻¹' {φ l₀}, F0 l.1) = _
            rw [tsum_subtype (φ ⁻¹' {φ l₀}) F0]
            refine tsum_congr fun l => ?_
            dsimp only [F0]
            by_cases hm : φ l₀ ∈ DualLattice2 (D.basis l)
            · have hfeq : φ l = φ l₀ := hφ_uniq hr1 l₀ l hm
              have hmem : l ∈ φ ⁻¹' {φ l₀} := hfeq
              rw [Set.indicator_of_mem hmem, ite_eq_left hm, hweight_const l]
              have hu1 : (u : ℂ) * ((u⁻¹ : ℝ) : ℂ) = 1 := by
                rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu_pos.ne')]
              calc PartIIHorizontal.layerMark D (φ l₀) l * (𝓕 f) (D.transverse l)
                  = ((u : ℂ) * ((u⁻¹ : ℝ) : ℂ)) * (PartIIHorizontal.layerMark D (φ l₀) l * (𝓕 f) (D.transverse l)) := by
                    rw [hu1, one_mul]
                _ = _ := by ring
            · have hnmem : l ∉ φ ⁻¹' {φ l₀} := fun heq => hm (heq.symm ▸ hφ_mem l)
              rw [Set.indicator_of_notMem hnmem, ite_eq_right hm, mul_zero]
          rw [hfib_eq, hmul]
        · have hempty : IsEmpty (φ ⁻¹' {a}) := ⟨fun ⟨l, hl⟩ => hne ⟨l, hl⟩⟩
          exact tsum_empty
      simp_rw [hfiber0, tsum_zero]
  -- Now verify uniqueness for `vL`, `wL`, `vL - wL`!
  have hv_gap : ν.MarkedGap (fun l => PartIIHorizontal.layerMark D (vL l) l) (Real.sqrt (max 0 (1 - x))) := by
    refine hmarked_of_unique vL x (by linarith) hvL_mem hvL_norm fun hx1 l₀ l hmem => ?_
    have hv0_ne : vL l₀ ≠ 0 := by intro h0; have := hvL_norm l₀; rw [h0, norm_zero, zero_pow (by decide)] at this; linarith
    have hv0_lt1 : ‖vL l₀‖ < 1 := by nlinarith [hvL_norm l₀, hx1, norm_nonneg (vL l₀)]
    have hlist := hshort_l l (vL l₀) hmem hv0_ne hv0_lt1
    have hsq : ‖vL l₀‖ ^ 2 = x := hvL_norm l₀
    have hpm : vL l₀ = vL l ∨ vL l₀ = -(vL l) := by
      rcases hlist with h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [h, hwL_norm l] at hsq; linarith
      · exfalso; rw [h, norm_neg, hwL_norm l] at hsq; linarith
      · exfalso; rw [h, norm_sub_rev, hvwL_norm l] at hsq; linarith
      · exfalso; rw [h, norm_neg, norm_sub_rev, hvwL_norm l] at hsq; linarith
    -- Show `DualLattice2 (D.basis l) = DualLattice2 (D.basis l₀)` using `rotated_type_unique_of_unique_line`!
    have hsame : DualLattice2 (D.basis l) = DualLattice2 (D.basis l₀) := by
      have ha_in0 : vL l₀ ∈ (rot2 (tOf l₀).1) '' Lattice2 db₀ := (htype_eq l₀).symm ▸ hvL_mem l₀
      have ha_in1 : vL l₀ ∈ (rot2 (tOf l).1) '' Lattice2 db₀ := (htype_eq l).symm ▸ hmem
      obtain ⟨u₀, hu₀, hu₀_eq⟩ := ha_in0
      have hu₀_ne : u₀ ≠ 0 := fun h => hv0_ne (by rw [← hu₀_eq, h, map_zero])
      have hu₀_lt1 : ‖u₀‖ < 1 := by
        have := LinearIsometryEquiv.norm_map (rot2 (tOf l₀).1) u₀; rw [hu₀_eq] at this; rw [← this]; exact hv0_lt1
      have huniq : ∀ u ∈ Lattice2 db₀, ‖u‖ = ‖u₀‖ → u = u₀ ∨ u = -u₀ := by
        intro u hu hun
        have hu_ne : u ≠ 0 := fun h => hu₀_ne (by rw [← norm_eq_zero, ← hun, h, norm_zero])
        have hu_lt1 : ‖u‖ < 1 := hun.symm ▸ hu₀_lt1
        have hlu := PartIIIGeometry.short_vectors_in_reduced R₀ hx_lo (hdb₀.2.1 ▸ hu) hu_ne hu_lt1
        have hlu0 := PartIIIGeometry.short_vectors_in_reduced R₀ hx_lo (hdb₀.2.1 ▸ hu₀) hu₀_ne hu₀_lt1
        have hsq_u : ‖u‖ ^ 2 = x := by
          rw [hun]; have := LinearIsometryEquiv.norm_map (rot2 (tOf l₀).1) u₀; rw [hu₀_eq] at this; rw [← this]; exact hsq
        have hsq_u0 : ‖u₀‖ ^ 2 = x := by
          have := LinearIsometryEquiv.norm_map (rot2 (tOf l₀).1) u₀; rw [hu₀_eq] at this; rw [← this]; exact hsq
        have hnwv : ‖R₀.w - R₀.v‖ ^ 2 = y := by rw [norm_sub_rev, ← hyz_eq]
        rcases hlu0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hlu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try simp only [norm_neg, hnwv] at hsq_u hsq_u0) <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr (neg_neg _).symm | linarith
      have heq_im := PartIIIGeometry.rotated_type_unique_of_unique_line db₀ hdb₀.1 u₀ hu₀ hu₀_ne huniq
        (tOf l₀).1 (tOf l).1 (vL l₀) (by rw [← hu₀_eq, LinearIsometryEquiv.norm_map])
        ⟨u₀, hu₀, hu₀_eq⟩ ha_in1
      rw [htype_eq l₀, htype_eq l] at heq_im; exact heq_im.symm
    have ht_eq : tOf l = tOf l₀ := by
      apply Subtype.ext; dsimp only [tOf]; congr 1; exact Subtype.ext hsame
    dsimp only [vL]; rw [ht_eq]
  have hw_gap : ν.MarkedGap (fun l => PartIIHorizontal.layerMark D (wL l) l) (Real.sqrt (max 0 (1 - y))) := by
    refine hmarked_of_unique wL y (by linarith) hwL_mem hwL_norm fun hy1 l₀ l hmem => ?_
    by_cases hsame : DualLattice2 (D.basis l) = DualLattice2 (D.basis l₀)
    · have ht_eq : tOf l = tOf l₀ := Subtype.ext (by dsimp only [tOf]; congr 1; exact Subtype.ext hsame)
      dsimp only [wL]; rw [ht_eq]
    · have hw0_ne : wL l₀ ≠ 0 := by intro h0; have := hwL_norm l₀; rw [h0, norm_zero, zero_pow (by decide)] at this; linarith
      have hw0_lt1 : ‖wL l₀‖ < 1 := by nlinarith [hwL_norm l₀, hy1, norm_nonneg (wL l₀)]
      have hlist := hshort_l l (wL l₀) hmem hw0_ne hw0_lt1
      have hsq : ‖wL l₀‖ ^ 2 = y := hwL_norm l₀
      have hne_im : (rot2 (tOf l₀).1) '' Lattice2 db₀ ≠ (rot2 (tOf l).1) '' Lattice2 db₀ := by
        rw [htype_eq l₀, htype_eq l]; exact Ne.symm hsame
      obtain ⟨h1, h2, h3, _⟩ := hRole_compat (tOf l₀) (tOf l) hne_im
      rcases hlist with h | h | h | h | h | h
      · exfalso; rw [h, hvL_norm l] at hsq; linarith
      · exfalso; rw [h, norm_neg, hvL_norm l] at hsq; linarith
      · exact h.symm
      · exact absurd h h1
      · exact absurd h h2
      · exact absurd h h3
  have hvw_gap : ν.MarkedGap (fun l => PartIIHorizontal.layerMark D (vL l) l *
      starRingEnd ℂ (PartIIHorizontal.layerMark D (wL l) l)) (Real.sqrt (max 0 (1 - y))) := by
    have hmark_eq : (fun l => PartIIHorizontal.layerMark D (vL l) l *
        starRingEnd ℂ (PartIIHorizontal.layerMark D (wL l) l)) =
        fun l => PartIIHorizontal.layerMark D (vL l - wL l) l := by
      funext l; dsimp only [PartIIHorizontal.layerMark]
      rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
      congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring
    rw [hmark_eq]
    refine hmarked_of_unique (fun l => vL l - wL l) y (by linarith) hvwL_mem hvwL_norm fun hy1 l₀ l hmem => ?_
    by_cases hsame : DualLattice2 (D.basis l) = DualLattice2 (D.basis l₀)
    · have ht_eq : tOf l = tOf l₀ := Subtype.ext (by dsimp only [tOf]; congr 1; exact Subtype.ext hsame)
      dsimp only [vL, wL]; rw [ht_eq]
    · have hmem_neg : wL l₀ - vL l₀ ∈ DualLattice2 (D.basis l) := by
        intro n; obtain ⟨k, hk⟩ := hmem n; refine ⟨-k, ?_⟩
        rw [show wL l₀ - vL l₀ = -(vL l₀ - wL l₀) by abel, inner_neg_left, hk, Int.cast_neg]
      have hu0_ne : wL l₀ - vL l₀ ≠ 0 := by
        intro h0; have := (hRole_l l₀).2.2.2; rw [h0, norm_zero] at this
        have : y = 0 := by rw [show y = ‖R₀.w‖ ^ 2 from rfl, ← this, zero_pow (by decide)]
        linarith
      have hu0_lt1 : ‖wL l₀ - vL l₀‖ < 1 := by
        have hsq : ‖wL l₀ - vL l₀‖ ^ 2 = y := by rw [norm_sub_rev]; exact hvwL_norm l₀
        nlinarith [hsq, hy1, norm_nonneg (wL l₀ - vL l₀)]
      have hlist := hshort_l l (wL l₀ - vL l₀) hmem_neg hu0_ne hu0_lt1
      have hsq : ‖wL l₀ - vL l₀‖ ^ 2 = y := by rw [norm_sub_rev]; exact hvwL_norm l₀
      have hne_im : (rot2 (tOf l).1) '' Lattice2 db₀ ≠ (rot2 (tOf l₀).1) '' Lattice2 db₀ := by
        rw [htype_eq l, htype_eq l₀]; exact hsame
      obtain ⟨_, h2, h3, h4⟩ := hRole_compat (tOf l) (tOf l₀) hne_im
      rcases hlist with h | h | h | h | h | h
      · exfalso; rw [h, hvL_norm l] at hsq; linarith
      · exfalso; rw [h, norm_neg, hvL_norm l] at hsq; linarith
      · exact absurd h.symm h2
      · exact absurd (neg_eq_iff_eq_neg.mp h.symm) h3
      · have : vL l - wL l = -(wL l - vL l) := by abel
        have : vL l₀ - wL l₀ = -(wL l₀ - vL l₀) := by abel
        rw [‹vL l - wL l = _›, ‹vL l₀ - wL l₀ = _›, h]
      · exact absurd (neg_eq_iff_eq_neg.mp h.symm) h4
  -- Step 4: Apply `hY.partIII_VI_planar_limit` and lift to a 4D translated limit via `LayerCompact`!
  obtain ⟨t, ν', bT, t₀, hV2, hbT_indep, hbT_area, hν'_inj, hν'_range⟩ :=
    hY.partIII_VI_planar_limit ν
      (fun l => PartIIHorizontal.layerMark D (vL l) l)
      (fun l => PartIIHorizontal.layerMark D (wL l) l)
      x y y u hν_tb hν_gap hx_lo.le hxy_lt.le le_rfl (by linarith) hu_lo hu_hi hdet_y hv_gap hw_gap hvw_gap
  let X0 : Config := VagueCompact.mapIsom X D.orient.symm
  have hX0_tb : X0.TranslationBounded := VagueCompact.mapIsom_translationBounded X D.orient.symm hb
  have hX0_ug : X0.UnitGap := VagueCompact.mapIsom_unitGap X D.orient.symm hg
  obtain ⟨N0, hN0⟩ := hX0_tb
  let Z : ℕ → Config := fun k => X0.translate (embed4 0 (t k))
  let D_Z : ∀ k, PlanarLayerDecomp (Z k) := fun k =>
    { orient := LinearIsometryEquiv.refl ℝ E4
      Layer := D.Layer
      transverse := fun l => D.transverse l + t k
      offset := D.offset
      basis := D.basis
      indep := D.indep
      label := D.label
      sites := fun l n => by
        change D.orient.symm (X.pos (D.label (l, n))) + embed4 0 (t k) =
          embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l + t k)
        rw [D.sites l n, D.orient.symm_apply_apply]
        ext i; fin_cases i <;> simp [embed4] }
  have hZ_win : ∀ (R : ℕ), ∃ C : ℕ, ∀ k, ((Z k).window (R : ℝ)).card ≤ C := by
    intro R
    -- Cover `B_R ⊂ ℝ⁴` by half-unit cubes `[z_j/2, (z_j+1)/2)` of radius `1/2 < 1`!
    let box4 : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(2 * R + 2 : ℤ)) (2 * R + 2 : ℤ)
    let ctr : (Fin 4 → ℤ) → E4 := fun z => WithLp.toLp 2 fun j : Fin 4 => -(((z j : ℝ) + 1 / 2) / 2)
    refine ⟨box4.card * N0, fun k => ?_⟩
    have hcov : (Z k).window (R : ℝ) ⊆ box4.biUnion fun z => ((Z k).translate (ctr z)).window 1 := by
      intro i hi
      have hnorm : ‖(Z k).pos i‖ < (R : ℝ) := (Set.Finite.mem_toFinset _).mp hi
      let z : Fin 4 → ℤ := fun j => ⌊2 * (Z k).pos i j⌋
      refine Finset.mem_biUnion.mpr ⟨z, Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, ?_⟩
      · have hj : |((Z k).pos i j)| ≤ (R : ℝ) := by
          rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ j).trans hnorm.le
        constructor
        · have : -((2 * R + 2 : ℤ) : ℝ) ≤ (z j : ℝ) := by
            push_cast; linarith [(abs_le.mp hj).1, Int.lt_floor_add_one (2 * (Z k).pos i j)]
          exact_mod_cast this
        · have : (z j : ℝ) ≤ ((2 * R + 2 : ℤ) : ℝ) := by
            push_cast; linarith [(abs_le.mp hj).2, Int.floor_le (2 * (Z k).pos i j)]
          exact_mod_cast this
      · refine (Set.Finite.mem_toFinset _).mpr ?_
        change ‖(Z k).pos i + ctr z‖ < 1
        have hsq : ‖(Z k).pos i + ctr z‖ ^ 2 < 1 := by
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, PiLp.add_apply, ctr,
            Real.norm_eq_abs, sq_abs]
          have h0 : 0 ≤ 2 * (Z k).pos i 0 - (z 0 : ℝ) ∧ 2 * (Z k).pos i 0 - (z 0 : ℝ) < 1 :=
            ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (2 * (Z k).pos i 0)]⟩
          have h1 : 0 ≤ 2 * (Z k).pos i 1 - (z 1 : ℝ) ∧ 2 * (Z k).pos i 1 - (z 1 : ℝ) < 1 :=
            ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (2 * (Z k).pos i 1)]⟩
          have h2 : 0 ≤ 2 * (Z k).pos i 2 - (z 2 : ℝ) ∧ 2 * (Z k).pos i 2 - (z 2 : ℝ) < 1 :=
            ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (2 * (Z k).pos i 2)]⟩
          have h3 : 0 ≤ 2 * (Z k).pos i 3 - (z 3 : ℝ) ∧ 2 * (Z k).pos i 3 - (z 3 : ℝ) < 1 :=
            ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (2 * (Z k).pos i 3)]⟩
          nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
        nlinarith [hsq, norm_nonneg ((Z k).pos i + ctr z)]
    refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ z ∈ box4, (((Z k).translate (ctr z)).window 1).card
        ≤ ∑ _z ∈ box4, N0 := Finset.sum_le_sum fun z _ => by
          have hcard_eq : (((Z k).translate (ctr z)).window 1).card =
              ((X0.translate (embed4 0 (t k) + ctr z)).window 1).card := by
            congr 1; ext i; simp only [Config.window, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Z, Config.translate, add_assoc]
          rw [hcard_eq]; exact hN0 _
      _ = box4.card * N0 := by rw [Finset.sum_const, smul_eq_mul]
  choose C_win hC_win using hZ_win
  obtain ⟨φ, Y, D_Y, hφ_mono, hDY_or, hV_Y, hconv⟩ :=
    LayerCompact.exists_layer_subseq_limit Z D_Z (fun _ => rfl) (fun _ l => (harea_le2 l).trans (by norm_num)) C_win hC_win
  have hZ_tb : ∀ k, ∀ s : E4, (((Z (φ k)).translate s).window 1).card ≤ N0 := fun k s => by
    have hcard_eq : (((Z (φ k)).translate s).window 1).card =
        ((X0.translate (embed4 0 (t (φ k)) + s)).window 1).card := by
      congr 1; ext i; simp only [Config.window, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Z, Config.translate, add_assoc]
    rw [hcard_eq]; exact hN0 _
  have hZ_ug : ∀ k, (Z (φ k)).UnitGap := fun k => by
    intro f hf_supp hf_ball
    let τ : E4 := embed4 0 (t (φ k))
    have hlin : ContDiff ℝ ∞ (fun ξ : E4 => -2 * Real.pi * ⟪ξ, τ⟫_ℝ) := by
      have heq : (fun ξ : E4 => -2 * Real.pi * ⟪ξ, τ⟫_ℝ) = fun ξ => (-2 * Real.pi) * (innerSL ℝ τ) ξ :=
        funext fun ξ => by simp [innerSL_apply_apply, real_inner_comm]
      rw [heq]; exact contDiff_const.mul (innerSL ℝ τ).contDiff
    have hsm_exp : ContDiff ℝ ∞ (fun ξ : E4 =>
        Complex.exp (((-2 * Real.pi * ⟪ξ, τ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
      ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp hlin).mul contDiff_const)
    have hf'_supp_fn : HasCompactSupport (fun ξ : E4 =>
        f ξ * Complex.exp (((-2 * Real.pi * ⟪ξ, τ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
      hf_supp.mul_right
    let f' : 𝓢(E4, ℂ) := hf'_supp_fn.toSchwartzMap (f.smooth'.mul hsm_exp)
    have hf'_supp : HasCompactSupport f' := hf'_supp_fn
    have hf'_ball : tsupport f' ⊆ Metric.ball (0 : E4) 1 := fun ξ hξ =>
      hf_ball (tsupport_mul_subset_left hξ)
    have hf'0 : f' 0 = f 0 := by
      change f 0 * Complex.exp (((-2 * Real.pi * ⟪(0 : E4), τ⟫_ℝ : ℝ) : ℂ) * Complex.I) = f 0
      simp
    have hsum := hX0_ug f' hf'_supp hf'_ball
    rw [hf'0] at hsum
    refine hsum.congr_fun fun i => ?_
    symm
    change (𝓕 f') (X0.pos i) = (𝓕 f) (X0.pos i + τ)
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change Complex.exp (((-2 * Real.pi * ⟪ξ, X0.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I) •
        (f ξ * Complex.exp (((-2 * Real.pi * ⟪ξ, τ⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-2 * Real.pi * ⟪ξ, X0.pos i + τ⟫_ℝ : ℝ) : ℂ) * Complex.I) • f ξ
    rw [smul_eq_mul, smul_eq_mul, inner_add_right]
    have hexp : ((-2 * Real.pi * (⟪ξ, X0.pos i⟫_ℝ + ⟪ξ, τ⟫_ℝ) : ℝ) : ℂ) * Complex.I =
        ((-2 * Real.pi * ⟪ξ, X0.pos i⟫_ℝ : ℝ) : ℂ) * Complex.I +
        ((-2 * Real.pi * ⟪ξ, τ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_add]; ring
  have hY_tb : Y.TranslationBounded := VagueCompact.vague_translationBounded hZ_tb hV_Y
  have hY_ug : Y.UnitGap := VagueCompact.vague_unitGap hZ_tb hZ_ug hV_Y
  have hY_area : ∀ s : D_Y.Layer, area2 (D_Y.basis s) ≤ 2 := fun s => by
    obtain ⟨k₀, lk, bk, _, _, hbk_area, _, _, _, hbk_tend⟩ := hconv s
    have hcont : Continuous (fun b : Frame2 => area2 b) := by unfold area2 det2; fun_prop
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp hbk_tend) (Filter.Eventually.of_forall fun k => ?_)
    dsimp only [Function.comp_apply]; rw [hbk_area k]; exact harea_le2 (lk k)
  have td_Y := PartIIHorizontal.transverse_data_of_unit_gap Y hY_tb hY_ug D_Y hY_area
  -- Every transverse site `D_Y.transverse s` lies in `Set.range ν'.pos = t₀ + Lattice2 bT`!
  have hY_mem : ∀ s : D_Y.Layer, D_Y.transverse s ∈ (fun v => t₀ + v) '' Lattice2 bT := by
    intro s
    rw [← hν'_range]
    by_contra hnot
    obtain ⟨k₀, lk, _, _, _, _, _, hytend, _, _⟩ := hconv s
    -- Find `δ > 0` such that `Metric.ball (D_Y.transverse s) δ` is disjoint from `Set.range ν'.pos`!
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ i : ν'.Site, δ ≤ ‖ν'.pos i - D_Y.transverse s‖ := by
      let F : Finset ν'.Site := (ν'.finite (‖D_Y.transverse s‖ + 1)).toFinset
      by_cases hF : F.Nonempty
      · let dmin : ℝ := (F.image fun i => ‖ν'.pos i - D_Y.transverse s‖).min' (hF.image _)
        have hdmin_pos : 0 < dmin := by
          obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp
            (Finset.min'_mem (F.image fun i => ‖ν'.pos i - D_Y.transverse s‖) (hF.image _))
          dsimp only [dmin]
          rw [← hi₀_eq, norm_pos_iff, sub_ne_zero]
          exact fun h => hnot ⟨i₀, h⟩
        refine ⟨min dmin 1, lt_min hdmin_pos zero_lt_one, fun i => ?_⟩
        by_cases hi : i ∈ F
        · exact le_trans (min_le_left _ _)
            (Finset.min'_le (F.image fun j => ‖ν'.pos j - D_Y.transverse s‖) _ (Finset.mem_image_of_mem _ hi))
        · have hge : ‖D_Y.transverse s‖ + 1 ≤ ‖ν'.pos i‖ :=
            le_of_not_gt fun h => hi ((Set.Finite.mem_toFinset _).mpr h)
          have htri := norm_add_le (ν'.pos i - D_Y.transverse s) (D_Y.transverse s)
          rw [sub_add_cancel] at htri
          exact le_trans (min_le_right _ _) (by linarith)
      · rw [Finset.not_nonempty_iff_eq_empty] at hF
        refine ⟨1, zero_lt_one, fun i => ?_⟩
        have hi : i ∉ F := by rw [hF]; simp
        have hge : ‖D_Y.transverse s‖ + 1 ≤ ‖ν'.pos i‖ :=
          le_of_not_gt fun h => hi ((Set.Finite.mem_toFinset _).mpr h)
        have htri := norm_add_le (ν'.pos i - D_Y.transverse s) (D_Y.transverse s)
        rw [sub_add_cancel] at htri; linarith
    obtain ⟨δ, hδ_pos, hδ_far⟩ := hδ_ex
    let g : E2 → ℝ := fun z => max 0 (1 - ‖z - D_Y.transverse s‖ / δ)
    have hg_cont : Continuous g :=
      continuous_const.max (continuous_const.sub ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const δ))
    have hg_supp : HasCompactSupport g :=
      HasCompactSupport.intro (isCompact_closedBall (D_Y.transverse s) δ) fun z hz => by
        have hgt : δ < ‖z - D_Y.transverse s‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have h1 : 1 < ‖z - D_Y.transverse s‖ / δ := (one_lt_div hδ_pos).mpr hgt
        exact max_eq_left (by linarith)
    have hV2_g := (hV2 g hg_cont hg_supp).comp ((hφ_mono.comp (fun a b hab => Nat.add_lt_add_right hab k₀)).tendsto_atTop)
    have hlim0 : (∑' i : ν'.Site, g (ν'.pos i)) = 0 := by
      have hzero : ∀ i : ν'.Site, g (ν'.pos i) = 0 := fun i => by
        have h1 : 1 ≤ ‖ν'.pos i - D_Y.transverse s‖ / δ := (one_le_div hδ_pos).mpr (hδ_far i)
        exact max_eq_left (by linarith)
      simp_rw [hzero, tsum_zero]
    rw [hlim0] at hV2_g
    have hge_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ ∑' l : D.Layer, g (D.transverse l + t (φ (k + k₀))) := by
      filter_upwards [Metric.tendsto_nhds.mp hytend (δ / 2) (half_pos hδ_pos)] with k hk
      have hfin_k : {l : D.Layer | g (D.transverse l + t (φ (k + k₀))) ≠ 0}.Finite :=
        ((ν.translate (t (φ (k + k₀)))).finite (‖D_Y.transverse s‖ + δ + 1)).subset fun l hl => by
          change ‖D.transverse l + t (φ (k + k₀))‖ < ‖D_Y.transverse s‖ + δ + 1
          by_contra hge; push Not at hge
          have htri := norm_add_le (D.transverse l + t (φ (k + k₀)) - D_Y.transverse s) (D_Y.transverse s)
          rw [sub_add_cancel] at htri
          have h1 : 1 ≤ ‖D.transverse l + t (φ (k + k₀)) - D_Y.transverse s‖ / δ :=
            (one_le_div hδ_pos).mpr (by linarith)
          exact hl (max_eq_left (by linarith))
      have hsumm_k : Summable fun l : D.Layer => g (D.transverse l + t (φ (k + k₀))) :=
        summable_of_ne_finset_zero (s := hfin_k.toFinset) fun l hl => by
          by_contra hne; exact hl ((Set.Finite.mem_toFinset hfin_k).mpr hne)
      have hle_sum : g (D.transverse (lk k) + t (φ (k + k₀))) ≤
          ∑' l : D.Layer, g (D.transverse l + t (φ (k + k₀))) :=
        Summable.le_tsum hsumm_k (lk k) fun _ _ => le_max_left _ _
      have hdist_lt : ‖D.transverse (lk k) + t (φ (k + k₀)) - D_Y.transverse s‖ < δ / 2 := by
        simpa [D_Z, dist_eq_norm] using hk
      have hdiv_lt : ‖D.transverse (lk k) + t (φ (k + k₀)) - D_Y.transverse s‖ / δ < 1 / 2 := by
        rw [div_lt_div_iff₀ hδ_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hval : (1 / 2 : ℝ) ≤ g (D.transverse (lk k) + t (φ (k + k₀))) :=
        le_trans (by linarith) (le_max_right 0 _)
      linarith
    have hlt_half : ∀ᶠ k in atTop, (∑' l : D.Layer, g (D.transverse l + t (φ (k + k₀)))) < 1 / 2 :=
      hV2_g.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨k, h1, h2⟩ := (hge_half.and hlt_half).exists
    linarith
  -- Step 5: Apply `hK` to `Y` -> `Y.Rigid`, map back by `D.orient`, and apply `hH` -> `X.Rigid`!
  have hY_rigid : Y.Rigid := hK Y hY_tb hY_ug D_Y bT t₀ hbT_indep hbT_area td_Y.inj hY_mem
  let Y' : Config := VagueCompact.mapIsom Y D.orient
  have hY'_rigid : Y'.Rigid := (VagueCompact.mapIsom_rigid_iff Y D.orient).mpr hY_rigid
  have hV_Y' : Config.Vague (fun k => X.translate (D.orient (embed4 0 (t (φ k))))) Y' := by
    have h1 := VagueCompact.vague_mapIsom_tendsto (O := fun _ => D.orient.symm) (O_lim := D.orient.symm)
      hV_Y (fun _ => tendsto_const_nhds)
    have hEq_Y : VagueCompact.mapIsom Y D.orient.symm.symm = Y' := rfl
    rw [hEq_Y] at h1
    intro f hf_cont hf_supp
    refine (h1 f hf_cont hf_supp).congr fun k => ?_
    change (∑' i : X.Site, f (D.orient (D.orient.symm (X.pos i) + embed4 0 (t (φ k))))) =
      ∑' i : X.Site, f (X.pos i + D.orient (embed4 0 (t (φ k))))
    refine tsum_congr fun i => by rw [map_add, D.orient.apply_symm_apply]
  exact hH X hb hg ⟨fun k => D.orient (embed4 0 (t (φ k))), Y', hV_Y', hY'_rigid⟩

private lemma nonempty_layer_of_unit_gap {X : Config} (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) : Nonempty D.Layer := by
  by_contra hemp
  have h_empty : IsEmpty X.Site := ⟨fun s => hemp ⟨(D.label.symm s).1⟩⟩
  let B : ContDiffBump (0 : E4) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : 𝓢(E4, ℂ) :=
    (B.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp B.contDiff)
  have hf_coe : (f : E4 → ℂ) = Complex.ofReal ∘ (B : E4 → ℝ) := rfl
  have hf_supp : HasCompactSupport f := by
    rw [HasCompactSupport, hf_coe]
    exact B.hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_ball : tsupport f ⊆ Metric.ball (0 : E4) 1 := by
    intro x hx
    rw [hf_coe] at hx
    have h1 : x ∈ tsupport (B : E4 → ℝ) :=
      tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) Complex.ofReal_zero (B : E4 → ℝ) hx
    rw [B.tsupport_eq] at h1
    have hnorm : ‖x‖ ≤ 1 / 2 := by
      have := Metric.mem_closedBall.mp h1
      simpa [B, dist_zero_right] using this
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hf0 : f 0 = 1 := by
    change ((B 0 : ℝ) : ℂ) = 1
    rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]; simp
  have hsum := hg f hf_supp hf_ball
  have hzero : HasSum (fun i : X.Site => (𝓕 f) (X.pos i)) 0 := by
    convert hasSum_zero (α := ℂ) (β := X.Site)
  have heq := hsum.unique hzero
  rw [hf0, mul_one] at heq
  norm_num at heq

private lemma rot6_equilateral_v {v w : E2} {x s : ℝ}
    (hx_pos : 0 < x)
    (hv : ‖v‖ ^ 2 = x) (h2ip : 2 * ⟪v, w⟫_ℝ = x)
    (hs : s = 1 ∨ s = -1)
    (hdet : det2 ![v, w] = s * (Real.sqrt 3 / 2 * x)) :
    rot2 (s * (Real.pi / 3)) v = w := by
  have hcos : Real.cos (s * (Real.pi / 3)) = 1 / 2 := by
    rcases hs with rfl | rfl <;> simp [Real.cos_pi_div_three]
  have hsin : Real.sin (s * (Real.pi / 3)) = s * (Real.sqrt 3 / 2) := by
    rcases hs with rfl | rfl <;> simp [Real.sin_pi_div_three]
  have hvn : v 0 ^ 2 + v 1 ^ 2 = x := by
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hv
  have hvip : v 0 * w 0 + v 1 * w 1 = x / 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two] at h2ip
    linarith
  have hd : v 0 * w 1 - v 1 * w 0 = s * (Real.sqrt 3 / 2 * x) := by
    simpa [det2, Matrix.cons_val_zero, Matrix.cons_val_one] using hdet
  have hr0 : (rot2 (s * (Real.pi / 3)) v) 0 = (1 / 2) * v 0 - s * (Real.sqrt 3 / 2) * v 1 := by
    simp [rot2, rot2Map, hcos, hsin]
  have hr1 : (rot2 (s * (Real.pi / 3)) v) 1 = s * (Real.sqrt 3 / 2) * v 0 + (1 / 2) * v 1 := by
    simp [rot2, rot2Map, hcos, hsin]
  have h0 : ((rot2 (s * (Real.pi / 3)) v) 0 - w 0) * x = 0 := by
    rw [hr0]; linear_combination w 0 * hvn - v 0 * hvip + v 1 * hd
  have h1 : ((rot2 (s * (Real.pi / 3)) v) 1 - w 1) * x = 0 := by
    rw [hr1]; linear_combination w 1 * hvn - v 1 * hvip - v 0 * hd
  ext j; fin_cases j
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hx_pos.ne')
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hx_pos.ne')

/-- Complete assembly of **Theorem 1** from Parts II, III, IV, and V. -/
theorem theorem_1_proof
    (hY : Input_Y) (hJ : Input_J) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (hrot : RotatedCopies X 2) :
    X.Rigid := by
  obtain ⟨D, b₀, hb₀, harea_hi, hrot_eq⟩ := hrot
  have harea_all : ∀ l, area2 (D.basis l) = area2 b₀ := fun l => by
    obtain ⟨θ, hθ⟩ := hrot_eq l
    exact area2_eq_of_rot2 (D.indep l) hb₀ hθ
  have harea_le2 : ∀ l, area2 (D.basis l) ≤ 2 := fun l => (harea_all l).le.trans harea_hi
  by_cases hsmall : area2 b₀ ≤ Real.sqrt 3
  · exact hJ X hb hg D (fun l => (harea_all l).le.trans hsmall)
  · push Not at hsmall
    -- Build reduced basis `R₀` of `DualLattice2 b₀`
    have hdual_spec := PartIIHorizontal.dualBasis2_spec b₀ hb₀
    obtain ⟨R₀', hR₀'_area⟩ :=
      PartIIIGeometry.exists_reduced_basis (PartIIHorizontal.dualBasis2 b₀) hdual_spec.1
    have hgen_dual : Lattice2 ![R₀'.v, R₀'.w] = DualLattice2 b₀ :=
      R₀'.gen.trans hdual_spec.2.1
    let R₀ : PartIIIGeometry.ReducedBasis2 (DualLattice2 b₀) :=
      { v := R₀'.v, w := R₀'.w, indep := R₀'.indep, gen := hgen_dual,
        v_pos := R₀'.v_pos, le_vw := R₀'.le_vw,
        inner_nonneg := R₀'.inner_nonneg, inner_le_half := R₀'.inner_le_half }
    have hR₀_area : area2 ![R₀.v, R₀.w] = (area2 b₀)⁻¹ := hR₀'_area.trans hdual_spec.2.2.1
    have ⟨l₀⟩ := nonempty_layer_of_unit_gap hg D
    have hdual_rot : ∀ l, ∃ θ : ℝ, DualLattice2 (D.basis l) = (rot2 θ) '' DualLattice2 b₀ := by
      intro l
      obtain ⟨θ, hθ⟩ := hrot_eq l
      refine ⟨θ, ?_⟩
      have hb0_rot : Lattice2 (fun i => rot2 θ (b₀ i)) = (rot2 θ) '' Lattice2 b₀ := by
        ext x; constructor
        · rintro ⟨n, rfl⟩; exact ⟨shift2 b₀ n, ⟨n, rfl⟩, by simp [shift2]⟩
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp [shift2]⟩
      rw [dual_eq_of_lattice_eq (hθ.trans hb0_rot.symm), dual_rot2_image]
    -- Check `‖R₀.v‖² ≤ 1/2` -> Theorem 2 part 1!
    by_cases hx_short : ‖R₀.v‖ ^ 2 ≤ 1 / 2
    · obtain ⟨θ₀, hθ₀⟩ := hdual_rot l₀
      have hv_mem : R₀.v ∈ DualLattice2 b₀ := by
        have hmem : R₀.v ∈ Lattice2 ![R₀.v, R₀.w] := ⟨![1, 0], by simp [shift2]⟩
        rwa [R₀.gen] at hmem
      have ha_mem : rot2 θ₀ R₀.v ∈ DualLattice2 (D.basis l₀) := by
        rw [hθ₀]; exact ⟨R₀.v, hv_mem, rfl⟩
      have ha_ne : rot2 θ₀ R₀.v ≠ 0 := by
        intro h0
        have := LinearIsometryEquiv.norm_map (rot2 θ₀) R₀.v
        rw [h0, norm_zero] at this; linarith [R₀.v_pos]
      have ha_norm : ‖rot2 θ₀ R₀.v‖ ≤ 1 / Real.sqrt 2 := by
        rw [LinearIsometryEquiv.norm_map]
        have hsq : ‖R₀.v‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hx_short
        have hpos2 : 0 ≤ 1 / Real.sqrt 2 := by positivity
        nlinarith [hsq, norm_nonneg R₀.v, hpos2]
      exact PartIIRecovery.theorem_2_part1_proof hY hK hH X hb hg D harea_le2
        ⟨l₀, rot2 θ₀ R₀.v, ha_mem, ha_ne, ha_norm⟩
    · push Not at hx_short
      set x := ‖R₀.v‖ ^ 2
      set y := ‖R₀.w‖ ^ 2
      set z := ‖R₀.v - R₀.w‖ ^ 2
      have hu_pos : 0 < area2 b₀ / 2 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
      have hdet_id := PartIIIGeometry.reduced_det_identity R₀ (area2 b₀ / 2) hu_pos (by
        rw [hR₀_area]; field_simp [hu_pos.ne'])
      obtain ⟨hxy, hyz, hzx, _⟩ := hdet_id
      rcases lt_or_eq_of_le hxy with hxy_lt | hxy_eq
      · rcases lt_or_eq_of_le hyz with hyz_lt | hyz_eq
        · -- Case `x < y < z`: every short vector `< 1` has a unique line of its norm -> Theorem 2 part 2!
          refine PartIIRecovery.theorem_2_part2_proof hY hK hH X hb hg D harea_le2
            ⟨l₀, hsmall.le.trans (harea_all l₀).ge, ?_⟩
          intro a ha ha0 ha1 l hal
          obtain ⟨θ₀, hθ₀⟩ := hdual_rot l₀
          obtain ⟨θ, hθ⟩ := hdual_rot l
          have ha_in0 : a ∈ (rot2 θ₀) '' Lattice2 (PartIIHorizontal.dualBasis2 b₀) := by
            rw [hdual_spec.2.1, ← hθ₀]; exact ha
          have ha_in1 : a ∈ (rot2 θ) '' Lattice2 (PartIIHorizontal.dualBasis2 b₀) := by
            rw [hdual_spec.2.1, ← hθ]; exact hal
          obtain ⟨u₀, hu₀, rfl⟩ := ha_in0
          have hu₀_ne : u₀ ≠ 0 := fun h => ha0 (by simp [h])
          have hu₀_lt1 : ‖u₀‖ < 1 := by simpa [LinearIsometryEquiv.norm_map] using ha1
          have huniq : ∀ u ∈ Lattice2 (PartIIHorizontal.dualBasis2 b₀), ‖u‖ = ‖u₀‖ → u = u₀ ∨ u = -u₀ := by
            intro u hu hun
            have hu_ne : u ≠ 0 := fun h => hu₀_ne (by rw [← norm_eq_zero, ← hun, h, norm_zero])
            have hu_lt1 : ‖u‖ < 1 := hun.symm ▸ hu₀_lt1
            have hu_mem : u ∈ DualLattice2 b₀ := hdual_spec.2.1 ▸ hu
            have hu0_mem : u₀ ∈ DualLattice2 b₀ := hdual_spec.2.1 ▸ hu₀
            have hlist_u := PartIIIGeometry.short_vectors_in_reduced R₀ hx_short hu_mem hu_ne hu_lt1
            have hlist_u0 := PartIIIGeometry.short_vectors_in_reduced R₀ hx_short hu0_mem hu₀_ne hu₀_lt1
            have hsq_eq : ‖u‖ ^ 2 = ‖u₀‖ ^ 2 := by rw [hun]
            have hnorm_wv : ‖R₀.w - R₀.v‖ ^ 2 = z := by rw [norm_sub_rev]
            rcases hlist_u0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
              rcases hlist_u with rfl | rfl | rfl | rfl | rfl | rfl <;>
              (try simp only [norm_neg, hnorm_wv] at hsq_eq) <;>
              first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr (neg_neg _).symm | linarith
          have hdual_eq := PartIIIGeometry.rotated_type_unique_of_unique_line
            (PartIIHorizontal.dualBasis2 b₀) hdual_spec.1 u₀ hu₀ hu₀_ne huniq θ₀ θ
            (rot2 θ₀ u₀) (LinearIsometryEquiv.norm_map _ _) ⟨u₀, hu₀, rfl⟩ ha_in1
          rw [hdual_spec.2.1, ← hθ₀, ← hθ] at hdual_eq
          exact lattice_eq_of_dual_eq (D.indep l) (D.indep l₀) hdual_eq.symm
        · -- Case `x < y = z`: split on existence of a cycle!
          by_cases hcyc : ∃ (n : ℕ) (hn : 3 ≤ n) (f : Fin n → D.Layer),
              (∀ i j : Fin n, i ≠ j → Lattice2 (D.basis (f i)) ≠ Lattice2 (D.basis (f j))) ∧
              (∀ i : Fin n, ∃ a : E2, ‖a‖ = ‖R₀.w‖ ∧
                a ∈ DualLattice2 (D.basis (f i)) ∧
                a ∈ DualLattice2 (D.basis (f ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)))
          · obtain ⟨n, hn, f, hdist, hf⟩ := hcyc
            exact absurd (partV_cycle_impossible hY X hb hg D b₀ hb₀ hsmall harea_hi hrot_eq R₀
              hx_short hxy_lt hyz_eq n hn f hdist hf) id
          · exact partIII_acyclic_rigid hY hK hH X hb hg D b₀ hb₀ hsmall harea_hi hrot_eq R₀
              hx_short hxy_lt hyz_eq (fun n hn f hdist hf => hcyc ⟨n, hn, f, hdist, hf⟩)
      · rcases lt_or_eq_of_le hyz with hyz_lt | hyz_eq
        · -- Case `x = y < z`: excluded by Part IV!
          exact absurd (PartIVTraces.partIV_shorter_equal_impossible hY X hb hg D b₀ hb₀
            hsmall harea_hi hrot_eq R₀ hx_short hxy_eq hyz_lt) id
        · -- Case `x = y = z` (equilateral/triangular): 6-fold rotational symmetry -> Theorem 2 part 2!
          refine PartIIRecovery.theorem_2_part2_proof hY hK hH X hb hg D harea_le2
            ⟨l₀, hsmall.le.trans (harea_all l₀).ge, ?_⟩
          intro a ha ha0 ha1 l hal
          obtain ⟨θ₀, hθ₀⟩ := hdual_rot l₀
          obtain ⟨θ, hθ⟩ := hdual_rot l
          have ha_in0 : a ∈ (rot2 θ₀) '' DualLattice2 b₀ := hθ₀ ▸ ha
          have ha_in1 : a ∈ (rot2 θ) '' DualLattice2 b₀ := hθ ▸ hal
          obtain ⟨u₀, hu₀, rfl⟩ := ha_in0
          obtain ⟨u₁, hu₁, hu₁_eq⟩ := ha_in1
          have hu₀_ne : u₀ ≠ 0 := fun h => ha0 (by simp [h])
          have hu₁_ne : u₁ ≠ 0 := fun h => ha0 (by rw [← hu₁_eq, h, map_zero])
          have hu₀_lt1 : ‖u₀‖ < 1 := by simpa [LinearIsometryEquiv.norm_map] using ha1
          have hu₁_lt1 : ‖u₁‖ < 1 := by
            have : ‖rot2 θ u₁‖ < 1 := hu₁_eq.symm ▸ ha1
            simpa [LinearIsometryEquiv.norm_map] using this
          -- `rot2 (s * π/3)` maps `R₀.v ↦ R₀.w`, `R₀.w ↦ R₀.w - R₀.v` (6-fold symmetry of equilateral lattice!)
          have h2ip : 2 * ⟪R₀.v, R₀.w⟫_ℝ = x := by
            have := norm_sub_sq_real R₀.v R₀.w; linarith
          set s : ℝ := if 0 < det2 ![R₀.v, R₀.w] then 1 else -1
          have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
          have hdet_eq : det2 ![R₀.v, R₀.w] = s * (Real.sqrt 3 / 2 * x) := by
            have hsq : (det2 ![R₀.v, R₀.w]) ^ 2 = (Real.sqrt 3 / 2 * x) ^ 2 := by
              have h1 : (det2 ![R₀.v, R₀.w]) ^ 2 = ‖R₀.v‖ ^ 2 * ‖R₀.w‖ ^ 2 - ⟪R₀.v, R₀.w⟫_ℝ ^ 2 := by
                simp [det2, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
                  dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
              rw [h1, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
              nlinarith [hxy_eq, h2ip]
            have hpos : 0 < Real.sqrt 3 / 2 * x := by positivity
            dsimp [s]; split_ifs with hd
            · nlinarith [hsq, hd, hpos]
            · push Not at hd; nlinarith [hsq, hd, hpos]
          have hs_pm : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
          have hrot6_v : rot2 (s * (Real.pi / 3)) R₀.v = R₀.w :=
            rot6_equilateral_v (by linarith) rfl h2ip hs_pm hdet_eq
          have hrot_add : ∀ α β (v : E2), rot2 (α + β) v = rot2 α (rot2 β v) := fun α β v => by
            ext i; fin_cases i <;> simp [rot2, rot2Map, Real.cos_add, Real.sin_add] <;> ring
          have hrot6_w : rot2 (s * (Real.pi / 3)) R₀.w = R₀.w - R₀.v := by
            rw [← hrot6_v, ← hrot_add]
            have hcos : Real.cos (s * (Real.pi / 3) + s * (Real.pi / 3)) = -(1 / 2) := by
              have : s * (Real.pi / 3) + s * (Real.pi / 3) = s * (2 * Real.pi / 3) := by ring
              rw [this]; dsimp [s]; split_ifs
              · simp [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
              · simp [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
            have hsin : Real.sin (s * (Real.pi / 3) + s * (Real.pi / 3)) = s * (Real.sqrt 3 / 2) := by
              have : s * (Real.pi / 3) + s * (Real.pi / 3) = s * (2 * Real.pi / 3) := by ring
              rw [this]; dsimp [s]; split_ifs
              · simp [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
              · simp [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
            have hcos1 : Real.cos (s * (Real.pi / 3)) = 1 / 2 := by
              dsimp [s]; split_ifs <;> simp [Real.cos_pi_div_three]
            have hsin1 : Real.sin (s * (Real.pi / 3)) = s * (Real.sqrt 3 / 2) := by
              dsimp [s]; split_ifs <;> simp [Real.sin_pi_div_three]
            ext i; fin_cases i <;>
              simp [rot2, rot2Map, hcos, hsin, hcos1, hsin1] <;> ring
          -- `rot2 (k * s * π / 3)` preserves `DualLattice2 b₀` for every `k : ℕ`
          have hpres_one : (rot2 (s * (Real.pi / 3))) '' DualLattice2 b₀ = DualLattice2 b₀ := by
            rw [← R₀.gen]; ext v; constructor
            · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
              refine ⟨![-(n 1), n 0 + n 1], ?_⟩
              simp only [shift2, map_add, map_smul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
                hrot6_v, hrot6_w, Int.cast_neg, Int.cast_add, neg_smul, add_smul, smul_sub]
              abel
            · rintro ⟨n, rfl⟩
              refine ⟨shift2 ![R₀.v, R₀.w] ![n 0 + n 1, -(n 0)], ⟨_, rfl⟩, ?_⟩
              simp only [shift2, map_add, map_smul, map_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
                hrot6_v, hrot6_w, Int.cast_neg, Int.cast_add, neg_smul, add_smul, smul_sub]
              abel
          have hpres_nat : ∀ k : ℕ, (rot2 ((k : ℝ) * (s * (Real.pi / 3)))) '' DualLattice2 b₀ = DualLattice2 b₀ := by
            intro k; induction k with
            | zero =>
              ext v; simp only [Nat.cast_zero, zero_mul, Set.mem_image]
              have h0 : ∀ x : E2, rot2 0 x = x := fun x => by ext i; fin_cases i <;> simp [rot2, rot2Map]
              simp [h0]
            | succ k ih =>
              have : ((k + 1 : ℕ) : ℝ) * (s * (Real.pi / 3)) =
                  (s * (Real.pi / 3)) + (k : ℝ) * (s * (Real.pi / 3)) := by push_cast; ring
              rw [this]
              have hcomp : (rot2 (s * (Real.pi / 3) + (k : ℝ) * (s * (Real.pi / 3)))) '' DualLattice2 b₀ =
                  (rot2 (s * (Real.pi / 3))) '' ((rot2 ((k : ℝ) * (s * (Real.pi / 3)))) '' DualLattice2 b₀) := by
                ext v; simp [Set.mem_image, hrot_add]
              rw [hcomp, ih, hpres_one]
          -- Every short vector `u ∈ {±v, ±w, ±(w-v)}` is `rot2 (k * s * π/3) R₀.v` for some `k : ℕ`
          have hshort_orbit : ∀ u ∈ DualLattice2 b₀, u ≠ 0 → ‖u‖ < 1 →
              ∃ k : ℕ, u = rot2 ((k : ℝ) * (s * (Real.pi / 3))) R₀.v := by
            intro u hu hu0 hu1
            have hlist := PartIIIGeometry.short_vectors_in_reduced R₀ hx_short hu hu0 hu1
            have h0 : R₀.v = rot2 ((0 : ℕ) * (s * (Real.pi / 3))) R₀.v := by
              simp; ext i; fin_cases i <;> simp [rot2, rot2Map]
            have h1 : R₀.w = rot2 ((1 : ℕ) * (s * (Real.pi / 3))) R₀.v := by
              simpa using hrot6_v.symm
            have h2 : R₀.w - R₀.v = rot2 ((2 : ℕ) * (s * (Real.pi / 3))) R₀.v := by
              have : ((2 : ℕ) : ℝ) * (s * (Real.pi / 3)) = s * (Real.pi / 3) + s * (Real.pi / 3) := by push_cast; ring
              rw [this, hrot_add, hrot6_v, hrot6_w]
            have h3 : -R₀.v = rot2 ((3 : ℕ) * (s * (Real.pi / 3))) R₀.v := by
              have : ((3 : ℕ) : ℝ) * (s * (Real.pi / 3)) = s * (Real.pi / 3) + ((2 : ℕ) : ℝ) * (s * (Real.pi / 3)) := by push_cast; ring
              rw [this, hrot_add, ← h2, map_sub, hrot6_w, hrot6_v]; abel
            have h4 : -R₀.w = rot2 ((4 : ℕ) * (s * (Real.pi / 3))) R₀.v := by
              have : ((4 : ℕ) : ℝ) * (s * (Real.pi / 3)) = s * (Real.pi / 3) + ((3 : ℕ) : ℝ) * (s * (Real.pi / 3)) := by push_cast; ring
              rw [this, hrot_add, ← h3, map_neg, hrot6_v]
            have h5 : -(R₀.w - R₀.v) = rot2 ((5 : ℕ) * (s * (Real.pi / 3))) R₀.v := by
              have : ((5 : ℕ) : ℝ) * (s * (Real.pi / 3)) = s * (Real.pi / 3) + ((4 : ℕ) : ℝ) * (s * (Real.pi / 3)) := by push_cast; ring
              rw [this, hrot_add, ← h4, map_neg, hrot6_w]
            rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨0, h0⟩
            · exact ⟨3, h3⟩
            · exact ⟨1, h1⟩
            · exact ⟨4, h4⟩
            · exact ⟨2, h2⟩
            · exact ⟨5, h5⟩
          obtain ⟨k₀, hk₀⟩ := hshort_orbit u₀ hu₀ hu₀_ne hu₀_lt1
          obtain ⟨k₁, hk₁⟩ := hshort_orbit u₁ hu₁ hu₁_ne hu₁_lt1
          -- `rot2 (θ₀ + k₀ * s * π/3) R₀.v = rot2 (θ + k₁ * s * π/3) R₀.v`, hence the two rotations agree everywhere!
          set α₀ := θ₀ + (k₀ : ℝ) * (s * (Real.pi / 3))
          set α₁ := θ + (k₁ : ℝ) * (s * (Real.pi / 3))
          have hfix : rot2 (α₀ - α₁) R₀.v = R₀.v := by
            have heq_v : rot2 α₀ R₀.v = rot2 α₁ R₀.v := by
              dsimp [α₀, α₁]; rw [hrot_add, hrot_add, ← hk₀, ← hk₁]; exact hu₁_eq.symm
            have hcomp := congrArg (rot2 (-α₁)) heq_v
            rw [← hrot_add, ← hrot_add] at hcomp
            have h0 : -α₁ + α₁ = 0 := neg_add_cancel α₁
            have hsub : -α₁ + α₀ = α₀ - α₁ := by ring
            rw [h0, hsub] at hcomp
            have hzero : rot2 0 R₀.v = R₀.v := by ext i; fin_cases i <;> simp [rot2, rot2Map]
            exact hcomp.trans hzero
          have hid : ∀ v : E2, rot2 α₀ v = rot2 α₁ v := by
            have hfix_all : ∀ v : E2, rot2 (α₀ - α₁) v = v := by
              have h0 := congrArg (fun u : E2 => u 0) hfix
              have h1 := congrArg (fun u : E2 => u 1) hfix
              simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
                LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
              have hsq : R₀.v 0 ^ 2 + R₀.v 1 ^ 2 ≠ 0 := by
                have hvn : R₀.v 0 ^ 2 + R₀.v 1 ^ 2 = x := by
                  simp [x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
                linarith
              have hcos : Real.cos (α₀ - α₁) = 1 := by
                have : (Real.cos (α₀ - α₁) - 1) * (R₀.v 0 ^ 2 + R₀.v 1 ^ 2) = 0 := by
                  linear_combination R₀.v 0 * h0 + R₀.v 1 * h1
                linarith [(mul_eq_zero.mp this).resolve_right hsq]
              have hsin : Real.sin (α₀ - α₁) = 0 := by
                have : Real.sin (α₀ - α₁) * (R₀.v 0 ^ 2 + R₀.v 1 ^ 2) = 0 := by
                  linear_combination -R₀.v 1 * h0 + R₀.v 0 * h1
                exact (mul_eq_zero.mp this).resolve_right hsq
              intro v; ext i; fin_cases i <;> simp [rot2, rot2Map, hcos, hsin]
            intro v
            have : α₀ = α₁ + (α₀ - α₁) := by ring
            rw [this, hrot_add, hfix_all]
          have hdual_eq : DualLattice2 (D.basis l) = DualLattice2 (D.basis l₀) := by
            rw [hθ, hθ₀]
            calc (rot2 θ) '' DualLattice2 b₀
                = (rot2 θ) '' ((rot2 ((k₁ : ℝ) * (s * (Real.pi / 3)))) '' DualLattice2 b₀) := by rw [hpres_nat k₁]
              _ = (rot2 α₁) '' DualLattice2 b₀ := by ext v; simp [α₁, Set.mem_image, hrot_add]
              _ = (rot2 α₀) '' DualLattice2 b₀ := by ext v; simp [Set.mem_image, hid]
              _ = (rot2 θ₀) '' ((rot2 ((k₀ : ℝ) * (s * (Real.pi / 3)))) '' DualLattice2 b₀) := by ext v; simp [α₀, Set.mem_image, hrot_add]
              _ = (rot2 θ₀) '' DualLattice2 b₀ := by rw [hpres_nat k₀]
          exact lattice_eq_of_dual_eq (D.indep l) (D.indep l₀) hdual_eq

end RotationsPlanar.PartVSlots
