-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.PartII_Horizontal
public import Rotations.PartIII_Geometry
public import Rotations.SpectralTools

/-!
# Part II.1–2: Selected-subfamily Følner normalization, sampling isometry, and diffraction equality
Version 1.00. Constructs Følner disks `B_n` for a selected subfamily `S`, establishes the
subsequential normalized diffraction measure `η_a`, verifies Bessel, joint-Bessel, and trace
inequalities normalized by `Z_n`, and deduces `DiffractionEquality` in both cases of Theorem 2.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartIISubfamily

open Real MeasureTheory Filter FourierTransform RotationsPlanar.PartIIHorizontal RotationsPlanar.SpectralTools
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical ComplexOrder

/-- Følner sequence and limiting normalized diffraction equality for a selected subfamily `S`
and nonzero reciprocal label `a` (the interface between Part II.2 and Part II.3). -/
structure SubfamilyLimitData {X : Config} (D : PlanarLayerDecomp X)
    (S : Set D.Layer) (a : E2) (k : ℕ) (h t : ℝ) where
  td : TransverseData D
  hS_nonempty : S.Nonempty
  ha_mem : ∀ l ∈ S, a ∈ DualLattice2 (D.basis l)
  ha_ne : a ≠ 0
  R : ℕ → ℝ
  hR_tendsto : Tendsto R atTop atTop
  Z : ℕ → ℝ
  hZ_pos : ∀ n, 0 < Z n
  hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l
  hFolner : ∀ w : ℝ, 0 < w →
    Tendsto (fun n =>
      (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
        (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) / Z n)
      atTop (𝓝 0)
  η : Measure E2
  hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n =>
      (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
        ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
          (layerWeight D l : ℂ) * layerMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
      atTop (𝓝 (∫ ξ : E2, φ ξ ∂η))
  heq : DiffractionEquality η k h t
  hkht : (k = 4 ∧ h = 1 / Real.sqrt 2 ∧ t = 1 / 2) ∨
         (k = 3 ∧ h = 1 / Real.sqrt 3 ∧ t = 1 / Real.sqrt 12)

/-! ### Auxiliary lemmas for Part II.2 -/

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
      have hrew : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma dual_eq_of_lattice_eq {b₁ b₂ : Frame2} (h : Lattice2 b₁ = Lattice2 b₂) :
    DualLattice2 b₁ = DualLattice2 b₂ := by
  ext a; constructor
  · intro ha n
    have hmem : shift2 b₂ n ∈ Lattice2 b₁ := by rw [h]; exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    rw [← hm]; exact ha m
  · intro ha n
    have hmem : shift2 b₁ n ∈ Lattice2 b₂ := by rw [← h]; exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    rw [← hm]; exact ha m

private lemma area2_eq_of_lattice_eq {b₁ b₂ : Frame2}
    (hb₁ : LinearIndependent ℝ b₁) (hb₂ : LinearIndependent ℝ b₂)
    (h : Lattice2 b₁ = Lattice2 b₂) : area2 b₁ = area2 b₂ := by
  have h10 : b₁ 0 ∈ Lattice2 b₂ := by
    rw [← h]; refine ⟨![1, 0], ?_⟩; simp [shift2]
  have h11 : b₁ 1 ∈ Lattice2 b₂ := by
    rw [← h]; refine ⟨![0, 1], ?_⟩; simp [shift2]
  have h20 : b₂ 0 ∈ Lattice2 b₁ := by
    rw [h]; refine ⟨![1, 0], ?_⟩; simp [shift2]
  have h21 : b₂ 1 ∈ Lattice2 b₁ := by
    rw [h]; refine ⟨![0, 1], ?_⟩; simp [shift2]
  obtain ⟨m0, hm0⟩ := h10
  obtain ⟨m1, hm1⟩ := h11
  obtain ⟨n0, hn0⟩ := h20
  obtain ⟨n1, hn1⟩ := h21
  have hdet1 : det2 b₁ = ((m0 0 * m1 1 - m0 1 * m1 0 : ℤ) : ℝ) * det2 b₂ := by
    simp only [det2, ← hm0, ← hm1, shift2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]; ring
  have hdet2 : det2 b₂ = ((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ) * det2 b₁ := by
    simp only [det2, ← hn0, ← hn1, shift2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul]; ring
  have hd1_ne : det2 b₁ ≠ 0 := by
    intro hd0
    have h1 := (dualBasis2_spec b₁ hb₁).2.2.2 0 0
    simp only [↓reduceIte] at h1
    have hdb0 : dualBasis2 b₁ 0 = 0 := by ext i; fin_cases i <;> simp [dualBasis2, hd0]
    rw [hdb0, inner_zero_left] at h1; norm_num at h1
  set d1 : ℤ := m0 0 * m1 1 - m0 1 * m1 0
  set d2 : ℤ := n0 0 * n1 1 - n0 1 * n1 0
  have hprod_r : ((d1 * d2 : ℤ) : ℝ) * det2 b₁ = 1 * det2 b₁ := by
    push_cast; rw [mul_assoc, ← hdet2, ← hdet1, one_mul]
  have hprod_eq : ((d1 * d2 : ℤ) : ℝ) = 1 := mul_right_cancel₀ hd1_ne hprod_r
  have hprod_z : d1 * d2 = 1 := by exact_mod_cast hprod_eq
  have hd1_abs : |(d1 : ℝ)| = 1 := by
    have : d1 = 1 ∨ d1 = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod_z |>.imp And.left And.left
    rcases this with h1 | h1 <;> simp [h1]
  rw [area2, area2, hdet1, abs_mul, hd1_abs, one_mul]

private lemma conv_props {χ₁ χ₂ : E2 → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hχ₁_cont : Continuous χ₁) (hχ₁_supp : HasCompactSupport χ₁) (hχ₁_ball : tsupport χ₁ ⊆ Metric.ball (0 : E2) r₁)
    (hχ₂_cont : Continuous χ₂) (hχ₂_supp : HasCompactSupport χ₂) (hχ₂_ball : tsupport χ₂ ⊆ Metric.ball (0 : E2) r₂) :
    let conv : E2 → ℝ := fun ξ => ∫ u : E2, χ₁ u * χ₂ (u - ξ)
    Continuous conv ∧ HasCompactSupport conv ∧ tsupport conv ⊆ Metric.ball (0 : E2) (r₁ + r₂) := by
  intro conv
  -- Compact set `K := {u - v | u ∈ tsupport χ₁, v ∈ tsupport χ₂} ⊆ ball 0 (r₁ + r₂)`!
  let K : Set E2 := (fun p : E2 × E2 => p.1 - p.2) '' (tsupport χ₁ ×ˢ tsupport χ₂)
  have hK_comp : IsCompact K :=
    (hχ₁_supp.isCompact.prod hχ₂_supp.isCompact).image (continuous_fst.sub continuous_snd)
  have hK_sub : K ⊆ Metric.ball (0 : E2) (r₁ + r₂) := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖u‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hχ₁_ball hu
    have h2 : ‖v‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hχ₂_ball hv
    exact lt_of_le_of_lt (norm_sub_le u v) (add_lt_add h1 h2)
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
  exact ⟨hconv_cont, HasCompactSupport.intro hK_comp hconv_zero,
    (closure_minimal (fun ξ hξ => by by_contra hnot; exact hξ (hconv_zero ξ hnot)) hK_comp.isClosed).trans hK_sub⟩

private lemma bessel_open_of_vague {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {S : Set D.Layer} {m : D.Layer → ℂ} (hm : ∀ l, ‖m l‖ ≤ 1)
    {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l)
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * m l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η)))
    {E : Set E2} (hE : IsOpen E) (hd : ∀ x ∈ E, ∀ y ∈ E, ‖x - y‖ ≤ 1) :
    η E ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine radon_open_bound (η := η) hE (B := 1) fun φ hφ_cont hφ_supp hφ_E hφ_bd => ?_
  obtain ⟨χ, hχ_smooth, hχ_supp, hχ_E, hχ_bd, hχ_one⟩ :=
    exists_smooth_bump_of_compact_subset_open hφ_supp.isCompact hE hφ_E
  have hle_χ : ∫ ξ : E2, φ ξ ∂η ≤ ∫ ξ : E2, χ ξ ∂η := by
    refine integral_mono (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
      (hχ_smooth.continuous.integrable_of_hasCompactSupport hχ_supp) fun ξ => ?_
    by_cases hm' : ξ ∈ tsupport φ
    · rw [hχ_one ξ hm']; exact (hφ_bd ξ).2
    · rw [image_eq_zero_of_notMem_tsupport hm']; exact (hχ_bd ξ).1
  refine le_trans hle_χ ?_
  obtain ⟨W, hW⟩ := td.weight_bounds
  refine le_of_tendsto (hη_vague χ hχ_smooth.continuous hχ_supp) (Filter.Eventually.of_forall fun n => ?_)
  set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
  let v : D.Layer → ℂ := fun l => ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * m l
  have hb := half_disk_bessel_smooth_diam td Sn v hE hd χ hχ_supp hχ_smooth hχ_E hχ_bd
  have hrew : (∫ ξ : E2, χ ξ *
      ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * m l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) =
      ∫ ξ : E2, χ ξ * ‖∑ l ∈ Sn, ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * v l *
        Complex.exp (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [v]
    have hsq : ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) * ((Real.sqrt (layerWeight D l) : ℝ) : ℂ) =
        (layerWeight D l : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [(hW l).1])]
    have hexp : (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ)) =
        (((-2 * Real.pi * ⟪D.transverse l, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hexp, ← hsq]; ring
  have hsum_v : ∑ l ∈ Sn, ‖v l‖ ^ 2 ≤ Z n := by
    rw [hZ_def n]; refine Finset.sum_le_sum fun l _ => ?_
    dsimp [v]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith [(hW l).1])]
    have hm2 : ‖m l‖ ^ 2 ≤ 1 := by nlinarith [hm l, norm_nonneg (m l)]
    nlinarith [show (0 : ℝ) ≤ layerWeight D l by linarith [(hW l).1]]
  rw [hrew, inv_mul_le_iff₀ (hZ_pos n), mul_one]
  exact le_trans hb hsum_v

/-- Helper: unitary conjugation preserves `PosSemidef`, `1 - ·` `PosSemidef`, and `trace.re`. -/
private lemma conj_diag_posSemidef {F : Type*} [Fintype F] [DecidableEq F]
    (m : F → ℂ) {T : Matrix F F ℂ} (hT : T.PosSemidef) :
    (Matrix.diagonal m * T * (Matrix.diagonal m)ᴴ).PosSemidef := by
  exact hT.mul_mul_conjTranspose_same (Matrix.diagonal m)

private lemma conj_diag_one_sub_posSemidef {F : Type*} [Fintype F] [DecidableEq F]
    (m : F → ℂ) (hm : ∀ i, ‖m i‖ = 1) {T : Matrix F F ℂ} (hT : (1 - T).PosSemidef) :
    (1 - Matrix.diagonal m * T * (Matrix.diagonal m)ᴴ).PosSemidef := by
  let W : Matrix F F ℂ := Matrix.diagonal m
  have hWW : W * Wᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm i]
      norm_num
    · rfl
  have heq : 1 - W * T * Wᴴ = W * (1 - T) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hWW]
  rw [heq]
  exact hT.mul_mul_conjTranspose_same W

private lemma conj_diag_trace_re {F : Type*} [Fintype F] [DecidableEq F]
    (m : F → ℂ) (hm : ∀ i, ‖m i‖ = 1) (T : Matrix F F ℂ) :
    (Matrix.diagonal m * T * (Matrix.diagonal m)ᴴ).trace.re = T.trace.re := by
  let W : Matrix F F ℂ := Matrix.diagonal m
  have hWW : Wᴴ * W = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hm i]
      norm_num
    · rfl
  rw [Matrix.trace_mul_cycle, hWW, Matrix.one_mul]

/-- Two-contraction lens bound: `π/2 - U ≤ ∫ diskOverlap (1/2) (1/2) ‖ξ‖ ∂η`. -/
private lemma two_trace_diskOverlap_lower {X : Config} {D : PlanarLayerDecomp X}
    (td : TransverseData D) {S : Set D.Layer} {a : E2}
    {R Z : ℕ → ℝ} (hZ_pos : ∀ n, 0 < Z n)
    (hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l)
    {U : ℝ}
    (hU_tend : Tendsto (fun n => (((td.local_finite (R n)).toFinset.filter (· ∈ S)).card : ℝ) / Z n)
      atTop (𝓝 U))
    {η : Measure E2} [IsFiniteMeasureOnCompacts η]
    (hη_vague : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n =>
        (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, φ ξ ∂η))) :
    Real.pi / 2 - U ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η := by
  -- For every `ε > 0`, show `π/2 - 2*ε - U ≤ ∫ diskOverlap (1/2) (1/2) ‖ξ‖ ∂η`, then send `ε → 0`!
  have hε : ∀ ε : ℝ, 0 < ε → Real.pi / 2 - 2 * ε - U ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η := by
    intro ε hε_pos
    obtain ⟨χ, hχ_supp, hχ_smooth, hχ_ball, hχ_bd, hχ_int⟩ :=
      exists_radial_bump_int_ge (s := 1 / 2) (ε := ε) (by norm_num) hε_pos
    let conv : E2 → ℝ := fun ξ => ∫ u : E2, χ u * χ (u - ξ)
    obtain ⟨hconv_cont, hconv_supp, _⟩ :=
      conv_props (by norm_num) (by norm_num) hχ_smooth.continuous hχ_supp hχ_ball
        hχ_smooth.continuous hχ_supp hχ_ball
    have hstep : ∀ n : ℕ,
        2 * (∫ u : E2, χ u) - (((td.local_finite (R n)).toFinset.filter (· ∈ S)).card : ℝ) / Z n ≤
        (Z n)⁻¹ * ∫ ξ : E2, conv ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := fun n => by
      set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
      let T := samplingGram D Sn χ
      let W : Matrix Sn Sn ℂ := Matrix.diagonal (fun i : Sn => layerMark D a i.1)
      have hT_sub : (1 - T).PosSemidef := one_sub_samplingGram_posSemidef td Sn χ hχ_supp hχ_smooth hχ_ball hχ_bd
      have hW_sub : (1 - W * T * Wᴴ).PosSemidef :=
        conj_diag_one_sub_posSemidef (fun i : Sn => layerMark D a i.1) (fun i => norm_layerMark D a i.1) hT_sub
      have htr := contraction_two_trace hT_sub hW_sub
      rw [Fintype.card_coe] at htr
      have htrT : T.trace.re = Z n * ∫ u : E2, χ u := by
        rw [samplingGram_trace_re td Sn χ hχ_smooth.continuous hχ_supp, ← hZ_def n]
      have htrW : (W * T * Wᴴ).trace.re = Z n * ∫ u : E2, χ u := by
        rw [conj_diag_trace_re (fun i : Sn => layerMark D a i.1) (fun i => norm_layerMark D a i.1), htrT]
      have htrTW : (T * (W * T * Wᴴ)).trace.re =
          ∫ ξ : E2, conv ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
        rw [samplingGram_mod_mul_trace_re td Sn χ χ hχ_smooth.continuous hχ_supp hχ_smooth.continuous hχ_supp]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => ?_
        congr 1; congr 1; push_cast; ring
      rw [htrT, htrW, htrTW] at htr
      have hZn_pos := hZ_pos n
      have hZn_ne : Z n ≠ 0 := hZn_pos.ne'
      set J : ℝ := ∫ ξ : E2, conv ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
      refine le_of_mul_le_mul_right ?_ hZn_pos
      calc (2 * (∫ u : E2, χ u) - (Sn.card : ℝ) / Z n) * Z n
          = 2 * (Z n * ∫ u : E2, χ u) - (Sn.card : ℝ) := by field_simp [hZn_ne]
        _ ≤ J := by linarith [htr]
        _ = (Z n)⁻¹ * J * Z n := by field_simp [hZn_ne]
    have hlim_lhs : Tendsto (fun n => 2 * (∫ u : E2, χ u) -
        (((td.local_finite (R n)).toFinset.filter (· ∈ S)).card : ℝ) / Z n)
        atTop (𝓝 (2 * (∫ u : E2, χ u) - U)) :=
      tendsto_const_nhds.sub hU_tend
    have hlim := le_of_tendsto_of_tendsto hlim_lhs (hη_vague conv hconv_cont hconv_supp)
      (Filter.Eventually.of_forall hstep)
    have hconv_le : ∫ ξ : E2, conv ξ ∂η ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η :=
      integral_mono (hconv_cont.integrable_of_hasCompactSupport hconv_supp) (integrable_diskOverlap η)
        (fun ξ => conv_le_diskOverlap (by norm_num) (by norm_num) hχ_smooth.continuous hχ_supp hχ_ball hχ_bd
          hχ_smooth.continuous hχ_supp hχ_ball hχ_bd ξ)
    have hpi : Real.pi / 4 - ε ≤ ∫ u : E2, χ u := by
      have : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
      linarith
    linarith
  by_contra hlt
  push Not at hlt
  have h1 := hε (((Real.pi / 2 - U) - ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η) / 4) (by linarith)
  linarith

/-- Part II.2 Case 1: if one layer has a nonzero reciprocal vector `a` of length `≤ 1/√2`,
selecting `S = {l | a ∈ DualLattice2 (D.basis l)}` yields `SubfamilyLimitData` at the
square equality `(k, h, t) = (4, 1/√2, 1/2)`. -/
theorem subfamily_case1_equality
    (hY : Input_Y)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hshort : HasShortReciprocal D (1 / Real.sqrt 2)) :
    ∃ (S : Set D.Layer) (a : E2),
      Nonempty (SubfamilyLimitData D S a 4 (1 / Real.sqrt 2) (1 / 2)) := by
  have td := transverse_data_of_unit_gap X hb hg D harea
  obtain ⟨l₀, a, ha_mem₀, ha_ne, ha_norm⟩ := hshort
  let S : Set D.Layer := {l : D.Layer | a ∈ DualLattice2 (D.basis l)}
  have hS_ne : S.Nonempty := ⟨l₀, ha_mem₀⟩
  have hS_iff : ∀ l : D.Layer, a ∈ DualLattice2 (D.basis l) ↔ l ∈ S := fun _ => Iff.rfl
  -- Compute gap radius `h_a = √(1 - ‖a‖²) ∈ [1/√2, 1)`:
  have ha_sq_le : ‖a‖ ^ 2 ≤ 1 / 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg a) ha_norm 2
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    exact h1
  have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
  set h_a : ℝ := Real.sqrt (max 0 (1 - ‖a‖ ^ 2))
  have hh_eq : h_a = Real.sqrt (1 - ‖a‖ ^ 2) := by
    dsimp [h_a]; rw [max_eq_right (by linarith)]
  have hh_lo : 1 / Real.sqrt 2 ≤ h_a := by
    rw [hh_eq, one_div, ← Real.sqrt_inv (2 : ℝ)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hh_lt1 : h_a < 1 := by
    have hnn : 0 ≤ 1 - ‖a‖ ^ 2 := by linarith [ha_sq_le]
    have hlt : 1 - ‖a‖ ^ 2 < 1 := by linarith [ha_sq_pos]
    calc h_a = Real.sqrt (1 - ‖a‖ ^ 2) := hh_eq
      _ < Real.sqrt 1 := (Real.sqrt_lt_sqrt_iff hnn).mpr hlt
      _ = 1 := Real.sqrt_one
  have hh_pos : 0 < h_a := lt_of_lt_of_le (by positivity) hh_lo
  -- `S` is infinite by `infinite_of_nonempty_marked_gap`:
  have hS_inf : S.Infinite := by
    refine infinite_of_nonempty_marked_gap td hS_ne (m := layerMark D a)
      (fun l _ => norm_layerMark D a l) hh_pos fun f hf_supp hf_ball => ?_
    exact (td.marked_gap a ha_ne f hf_supp hf_ball).congr_fun fun l => rfl
  -- Extract Følner radii `R₀` on `S`:
  obtain ⟨R₀, hR₀_tend, hZ₀_pos, hFol₀⟩ := exists_folner_radii td hS_inf
  let Z₀ : ℕ → ℝ := fun n => ∑ l ∈ (td.local_finite (R₀ n)).toFinset.filter (· ∈ S), layerWeight D l
  -- Extract subsequential vague limit `η` via `exists_radon_vague_limit_fin`:
  let ρ : Fin 1 → ℕ → E2 → ℝ := fun _ n ξ =>
    (Z₀ n)⁻¹ * ‖∑ l ∈ (td.local_finite (R₀ n)).toFinset.filter (· ∈ S),
      (layerWeight D l : ℂ) * layerMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hρ_cont : ∀ j n, Continuous (ρ j n) := fun _ n =>
    continuous_const.mul ((continuous_sum_finset _ fun l _ =>
      continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)
  have hρ_nn : ∀ j n ξ, 0 ≤ ρ j n ξ := fun _ n ξ =>
    mul_nonneg (inv_nonneg.mpr (hZ₀_pos n).le) (sq_nonneg _)
  have hρ_bdd : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j n, ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), ρ j n ξ ≤ C := by
    intro r
    obtain ⟨C, hC_nn, hC⟩ := local_L1_bound_of_bessel td (S := S) hZ₀_pos (fun _ => rfl) r
    exact ⟨C, hC_nn, fun _ n => hC (layerMark D a) (fun l => (norm_layerMark D a l).le) n⟩
  obtain ⟨φ₁, ηs, hφ₁_mono, hηs_fin, hηs_vague⟩ := exists_radon_vague_limit_fin ρ hρ_cont hρ_nn hρ_bdd
  -- Further subsequence along which `#(S ∩ B_{R_n}) / Z_n → U ∈ [1/W, 1]`:
  obtain ⟨W, hW⟩ := td.weight_bounds
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one ((hW l₀).1.trans (hW l₀).2)
  have hratio_mem : ∀ k : ℕ,
      (((td.local_finite (R₀ (φ₁ k))).toFinset.filter (· ∈ S)).card : ℝ) / Z₀ (φ₁ k) ∈ Set.Icc (1 / W) 1 := by
    intro k
    set Sn := (td.local_finite (R₀ (φ₁ k))).toFinset.filter (· ∈ S)
    have hZ_lo : (Sn.card : ℝ) ≤ Z₀ (φ₁ k) := by
      calc (Sn.card : ℝ) = ∑ _l ∈ Sn, (1 : ℝ) := by simp
        _ ≤ ∑ l ∈ Sn, layerWeight D l := Finset.sum_le_sum fun l _ => (hW l).1
    have hZ_hi : Z₀ (φ₁ k) ≤ W * (Sn.card : ℝ) := by
      calc Z₀ (φ₁ k) = ∑ l ∈ Sn, layerWeight D l := rfl
        _ ≤ ∑ _l ∈ Sn, W := Finset.sum_le_sum fun l _ => (hW l).2
        _ = W * (Sn.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ hW_pos (hZ₀_pos (φ₁ k))]; linarith
    · rw [div_le_one (hZ₀_pos (φ₁ k))]; exact hZ_lo
  obtain ⟨U, hU_mem, φ₂, hφ₂_mono, hU_tend⟩ := isCompact_Icc.tendsto_subseq hratio_mem
  have hU_pos : 0 < U := lt_of_lt_of_le (by positivity) hU_mem.1
  have hU_le1 : U ≤ 1 := hU_mem.2
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  let R : ℕ → ℝ := R₀ ∘ φ
  let Z : ℕ → ℝ := Z₀ ∘ φ
  let η : Measure E2 := ηs 0
  haveI : IsFiniteMeasureOnCompacts η := hηs_fin 0
  have hR_tend : Tendsto R atTop atTop := hR₀_tend.comp hφ_mono.tendsto_atTop
  have hZ_pos : ∀ n, 0 < Z n := fun n => hZ₀_pos (φ n)
  have hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l := fun _ => rfl
  have hFol : ∀ w : ℝ, 0 < w →
      Tendsto (fun n =>
        (∑ l ∈ (td.local_finite (R n + w)).toFinset.filter
          (fun l => l ∈ S ∧ R n - w ≤ ‖D.transverse l‖), layerWeight D l) / Z n)
        atTop (𝓝 0) := fun w hw => (hFol₀ w hw).comp hφ_mono.tendsto_atTop
  have hη_vague : ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n =>
        (Z n)⁻¹ * ∫ ξ : E2, f ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D a l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, f ξ ∂η)) := fun f hf_cont hf_supp => by
    have h1 := (hηs_vague 0 f hf_cont hf_supp).comp hφ₂_mono.tendsto_atTop
    refine h1.congr fun n => ?_
    dsimp [ρ, R, Z, φ]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  -- Verify the three hypotheses of `hY.partII_case1`:
  have hgap0 : η (Metric.ball (0 : E2) h_a) = 0 :=
    marked_gap_vague_zero td ha_ne hS_iff hR_tend hZ_pos hZ_def hFol hη_vague
  have hbessel : ∀ c : E2, η (Metric.ball c (1 / 2)) ≤ 1 :=
    bessel_ball_of_vague td (fun l => (norm_layerMark D a l).le) hZ_pos hZ_def hη_vague
  have htr : Real.pi / 2 - U ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂η :=
    two_trace_diskOverlap_lower td hZ_pos hZ_def hU_tend hη_vague
  obtain ⟨_, _, heq⟩ := hY.partII_case1 η U h_a hU_pos hU_le1 hh_lo hh_lt1 hgap0 hbessel htr
  exact ⟨S, a, ⟨⟨td, hS_ne, fun _ hl => hl, ha_ne, R, hR_tend, Z, hZ_pos, hZ_def, hFol, η, hη_vague, heq,
    Or.inl ⟨rfl, rfl, rfl⟩⟩⟩⟩

set_option maxHeartbeats 800000 in
/-- Part II.2 Case 2: if an occurring type of area `≥ √3` shares no nonzero reciprocal vector
of length `< 1` with any other type, selecting all layers of that type yields
`SubfamilyLimitData` at either square `(4, 1/√2, 1/2)` or triangular `(3, 1/√3, 1/√12)`. -/
theorem subfamily_case2_equality
    (hY : Input_Y)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hiso : HasIsolatedLargeType D) :
    ∃ (S : Set D.Layer) (a : E2) (k : ℕ) (h t : ℝ),
      Nonempty (SubfamilyLimitData D S a k h t) := by
  obtain ⟨l₀, harea₀_lo, hiso_spec⟩ := hiso
  have harea₀_hi : area2 (D.basis l₀) ≤ 2 := harea l₀
  obtain ⟨hbD_indep, hbD_lat, hbD_area, _⟩ := dualBasis2_spec (D.basis l₀) (D.indep l₀)
  obtain ⟨R₀, hR₀_area⟩ := PartIIIGeometry.exists_reduced_basis (dualBasis2 (D.basis l₀)) hbD_indep
  set v : E2 := R₀.v
  set w : E2 := R₀.w
  set d : E2 := v - w
  set x : ℝ := ‖v‖ ^ 2
  set y : ℝ := ‖w‖ ^ 2
  set z : ℝ := ‖d‖ ^ 2
  set u : ℝ := area2 (D.basis l₀) / 2
  have hu_lo : Real.sqrt 3 / 2 ≤ u := by dsimp [u]; linarith
  have hu_hi : u ≤ 1 := by dsimp [u]; linarith
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_lo
  have hR₀_area_u : area2 ![R₀.v, R₀.w] = 1 / (2 * u) := by
    rw [hR₀_area, hbD_area, one_div]; congr 1; dsimp [u]; ring
  have hred := PartIIIGeometry.reduced_det_identity R₀ u hu_pos hR₀_area_u
  have hxy : x ≤ y := hred.1
  have hyz : y ≤ z := hred.2.1
  have hzxy : z ≤ x + y := hred.2.2.1
  have hu_eq : u ^ (-2 : ℤ) = 4 * x * y - (x + y - z) ^ 2 := hred.2.2.2
  have hv_mem : v ∈ DualLattice2 (D.basis l₀) := by
    rw [← hbD_lat, ← R₀.gen]; exact ⟨![1, 0], by simp [shift2, v]⟩
  have hw_mem : w ∈ DualLattice2 (D.basis l₀) := by
    rw [← hbD_lat, ← R₀.gen]; exact ⟨![0, 1], by simp [shift2, w]⟩
  have hd_mem : d ∈ DualLattice2 (D.basis l₀) := by
    rw [← hbD_lat, ← R₀.gen]; exact ⟨![1, -1], by simp [shift2, d, v, w, sub_eq_add_neg]⟩
  have hv_ne : v ≠ 0 := norm_pos_iff.mp R₀.v_pos
  have hw_ne : w ≠ 0 := by
    intro h0; have : ‖w‖ ^ 2 = 0 := by simp [h0]
    have : 0 < x := sq_pos_of_pos R₀.v_pos
    linarith [hxy]
  have hd_ne : d ≠ 0 := by
    intro h0; have : ‖d‖ ^ 2 = 0 := by simp [h0]
    have : 0 < x := sq_pos_of_pos R₀.v_pos
    linarith [hxy, hyz]
  -- If `x ≤ 1/2`, Case 1 applies immediately!
  by_cases hx_le : x ≤ 1 / 2
  · have hv_norm : ‖v‖ ≤ 1 / Real.sqrt 2 := by
      have h1 : ‖v‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hx_le
      nlinarith [norm_nonneg v, Real.sqrt_nonneg 2, show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
    obtain ⟨S, a, hL⟩ := subfamily_case1_equality hY X hb hg D harea ⟨l₀, v, hv_mem, hv_ne, hv_norm⟩
    exact ⟨S, a, 4, 1 / Real.sqrt 2, 1 / 2, hL⟩
  push Not at hx_le
  -- Now `1/2 < x ≤ y ≤ z ≤ x + y`, and `x ≤ 2/3 < 1`!
  have hx_lt1 : x < 1 := by
    have hu2 : u ^ (-2 : ℤ) ≤ 4 / 3 := by
      have hinv : u ^ (-2 : ℤ) = (u ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      rw [hinv]
      have hsq : 3 / 4 ≤ u ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hu_lo 2
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1; norm_num at h1; exact h1
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hsq
      norm_num at this; exact this
    have h3x2 : 3 * x ^ 2 ≤ 4 * x * y - (x + y - z) ^ 2 := by
      have hsub : |x + y - z| ≤ x := by
        rw [abs_le]; exact ⟨by linarith [hyz, hzxy], by linarith [hyz, hxy]⟩
      have hsq : (x + y - z) ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
      nlinarith [hxy, sq_nonneg x]
    have hx_le23 : x ^ 2 ≤ 4 / 9 := by linarith
    nlinarith [sq_nonneg x]
  have hv_lt1 : ‖v‖ < 1 := by nlinarith [norm_nonneg v, hx_lt1]
  have td := transverse_data_of_unit_gap X hb hg D harea
  let S : Set D.Layer := {l : D.Layer | Lattice2 (D.basis l) = Lattice2 (D.basis l₀)}
  have hS_ne : S.Nonempty := ⟨l₀, rfl⟩
  have hS_dual : ∀ l ∈ S, DualLattice2 (D.basis l) = DualLattice2 (D.basis l₀) := fun l hl =>
    dual_eq_of_lattice_eq hl
  have hS_weight : ∀ l ∈ S, layerWeight D l = 1 / u := fun l hl => by
    dsimp [layerWeight, u]
    rw [area2_eq_of_lattice_eq (D.indep l) (D.indep l₀) hl]
    have ha_ne : area2 (D.basis l₀) ≠ 0 := by linarith [harea₀_lo, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    field_simp [ha_ne]
  have hS_iff_short : ∀ a ∈ DualLattice2 (D.basis l₀), a ≠ 0 → ‖a‖ < 1 →
      ∀ l : D.Layer, a ∈ DualLattice2 (D.basis l) ↔ l ∈ S := fun a ha ha0 ha1 l =>
    ⟨fun hal => hiso_spec a ha ha0 ha1 l hal, fun hl => by rw [hS_dual l hl]; exact ha⟩
  set hv : ℝ := Real.sqrt (max 0 (1 - x))
  set hw : ℝ := Real.sqrt (max 0 (1 - y))
  set hd : ℝ := Real.sqrt (max 0 (1 - z))
  have hhv_pos : 0 < hv := Real.sqrt_pos.mpr (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  -- `S` is infinite using marked gap of `v`:
  have hS_inf : S.Infinite := by
    refine infinite_of_nonempty_marked_gap td hS_ne (m := layerMark D v)
      (fun l _ => norm_layerMark D v l) hhv_pos fun f hf_supp hf_ball => ?_
    exact (td.marked_gap v hv_ne f hf_supp hf_ball).congr_fun fun l => by
      by_cases hl : l ∈ S
      · rw [if_pos hl, if_pos ((hS_iff_short v hv_mem hv_ne hv_lt1 l).mpr hl)]
      · rw [if_neg hl, if_neg (fun hm => hl ((hS_iff_short v hv_mem hv_ne hv_lt1 l).mp hm))]
  -- Extract Følner radii `R₀_f` on `S`:
  obtain ⟨Rf, hRf_tend, hZf_pos, hFolf⟩ := exists_folner_radii td hS_inf
  let Zf : ℕ → ℝ := fun n => ∑ l ∈ (td.local_finite (Rf n)).toFinset.filter (· ∈ S), layerWeight D l
  -- Simultaneous vague limit for the 3 labels `![v, w, d]`:
  let lbl : Fin 3 → E2 := ![v, w, d]
  let ρ : Fin 3 → ℕ → E2 → ℝ := fun j n ξ =>
    (Zf n)⁻¹ * ‖∑ l ∈ (td.local_finite (Rf n)).toFinset.filter (· ∈ S),
      (layerWeight D l : ℂ) * layerMark D (lbl j) l *
        Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
  have hρ_cont : ∀ j n, Continuous (ρ j n) := fun j n =>
    continuous_const.mul ((continuous_sum_finset _ fun l _ =>
      continuous_const.mul (Continuous.cexp (by fun_prop))).norm.pow 2)
  have hρ_nn : ∀ j n ξ, 0 ≤ ρ j n ξ := fun j n ξ =>
    mul_nonneg (inv_nonneg.mpr (hZf_pos n).le) (sq_nonneg _)
  have hρ_bdd : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j n, ∫ ξ in Metric.closedBall (0 : E2) (r : ℝ), ρ j n ξ ≤ C := by
    intro r
    obtain ⟨C, hC_nn, hC⟩ := local_L1_bound_of_bessel td (S := S) hZf_pos (fun _ => rfl) r
    exact ⟨C, hC_nn, fun j n => hC (layerMark D (lbl j)) (fun l => (norm_layerMark D (lbl j) l).le) n⟩
  obtain ⟨φ, ηs, hφ_mono, hηs_fin, hηs_vague⟩ := exists_radon_vague_limit_fin ρ hρ_cont hρ_nn hρ_bdd
  let R : ℕ → ℝ := Rf ∘ φ
  let Z : ℕ → ℝ := Zf ∘ φ
  let ηv : Measure E2 := ηs 0
  let ηw : Measure E2 := ηs 1
  let ηd : Measure E2 := ηs 2
  haveI : IsFiniteMeasureOnCompacts ηv := hηs_fin 0
  haveI : IsFiniteMeasureOnCompacts ηw := hηs_fin 1
  haveI : IsFiniteMeasureOnCompacts ηd := hηs_fin 2
  have hR_tend : Tendsto R atTop atTop := hRf_tend.comp hφ_mono.tendsto_atTop
  have hZ_pos : ∀ n, 0 < Z n := fun n => hZf_pos (φ n)
  have hZ_def : ∀ n, Z n = ∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S), layerWeight D l := fun _ => rfl
  have hFol : ∀ w' : ℝ, 0 < w' →
      Tendsto (fun n =>
        (∑ l ∈ (td.local_finite (R n + w')).toFinset.filter
          (fun l => l ∈ S ∧ R n - w' ≤ ‖D.transverse l‖), layerWeight D l) / Z n)
        atTop (𝓝 0) := fun w' hw' => (hFolf w' hw').comp hφ_mono.tendsto_atTop
  have hvague_j : ∀ j : Fin 3, ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n =>
        (Z n)⁻¹ * ∫ ξ : E2, f ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D (lbl j) l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
        atTop (𝓝 (∫ ξ : E2, f ξ ∂(ηs j))) := fun j f hf_cont hf_supp => by
    refine (hηs_vague j f hf_cont hf_supp).congr fun n => ?_
    dsimp [ρ, R, Z]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  have hηv_vague := hvague_j 0
  have hηw_vague := hvague_j 1
  have hηd_vague := hvague_j 2
  -- Ratio `#(S ∩ B_n) / Z_n = u` identically!
  have hratio_eq : ∀ n, (((td.local_finite (R n)).toFinset.filter (· ∈ S)).card : ℝ) / Z n = u := fun n => by
    set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
    have hZ_val : Z n = (Sn.card : ℝ) * (1 / u) := by
      rw [hZ_def n]
      calc ∑ l ∈ Sn, layerWeight D l
          = ∑ _l ∈ Sn, (1 / u) := Finset.sum_congr rfl fun l hl => hS_weight l (Finset.mem_filter.mp hl).2
        _ = (Sn.card : ℝ) * (1 / u) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (Sn.card : ℝ) ≠ 0 := by
      intro h0; have := hZ_pos n; rw [hZ_val, h0, zero_mul] at this; exact lt_irrefl _ this
    rw [hZ_val]; field_simp [hu_pos.ne', hcard_ne]
  have hU_tend : Tendsto (fun n => (((td.local_finite (R n)).toFinset.filter (· ∈ S)).card : ℝ) / Z n)
      atTop (𝓝 u) := by simp_rw [hratio_eq]; exact tendsto_const_nhds
  -- 1. Gap persistence for `ηv, ηw, ηd`:
  have hgap_v : ηv (Metric.ball (0 : E2) hv) = 0 :=
    marked_gap_vague_zero td hv_ne (hS_iff_short v hv_mem hv_ne hv_lt1) hR_tend hZ_pos hZ_def hFol hηv_vague
  have hgap_w : ηw (Metric.ball (0 : E2) hw) = 0 := by
    by_cases hy1 : y < 1
    · have hw_lt1 : ‖w‖ < 1 := by nlinarith [norm_nonneg w, hy1]
      exact marked_gap_vague_zero td hw_ne (hS_iff_short w hw_mem hw_ne hw_lt1) hR_tend hZ_pos hZ_def hFol hηw_vague
    · push Not at hy1
      have hhw0 : hw = 0 := by dsimp [hw]; rw [max_eq_left (by linarith), Real.sqrt_zero]
      rw [hhw0, Metric.ball_zero, measure_empty]
  have hgap_d : ηd (Metric.ball (0 : E2) hd) = 0 := by
    by_cases hz1 : z < 1
    · have hd_lt1 : ‖d‖ < 1 := by nlinarith [norm_nonneg d, hz1]
      exact marked_gap_vague_zero td hd_ne (hS_iff_short d hd_mem hd_ne hd_lt1) hR_tend hZ_pos hZ_def hFol hηd_vague
    · push Not at hz1
      have hhd0 : hd = 0 := by dsimp [hd]; rw [max_eq_left (by linarith), Real.sqrt_zero]
      rw [hhd0, Metric.ball_zero, measure_empty]
  -- 2. Single-ball Bessel bounds:
  have hbessel : ∀ c : E2,
      ηv (Metric.ball c (1 / 2)) ≤ 1 ∧ ηw (Metric.ball c (1 / 2)) ≤ 1 ∧ ηd (Metric.ball c (1 / 2)) ≤ 1 :=
    fun c => ⟨bessel_ball_of_vague td (fun l => (norm_layerMark D v l).le) hZ_pos hZ_def hηv_vague c,
      bessel_ball_of_vague td (fun l => (norm_layerMark D w l).le) hZ_pos hZ_def hηw_vague c,
      bessel_ball_of_vague td (fun l => (norm_layerMark D d l).le) hZ_pos hZ_def hηd_vague c⟩
  -- 3. Joint Bessel `ηv E + ηd F ≤ 1`:
  have hjoint : ∀ E F : Set E2, IsOpen E → IsOpen F →
      (∀ p ∈ E, ∀ q ∈ E, ‖p - q‖ ≤ 1) → (∀ p ∈ F, ∀ q ∈ F, ‖p - q‖ ≤ 1) →
      (∀ ξ ∈ E, ∀ s ∈ F, ‖ξ - s‖ < hw) → ηv E + ηd F ≤ 1 := by
    intro E F hE hF hdE hdF hdist
    by_cases hE_ne : E.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hE_ne, measure_empty, zero_add]
      exact bessel_open_of_vague td (fun l => (norm_layerMark D d l).le) hZ_pos hZ_def hηd_vague hF hdF
    by_cases hF_ne : F.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hF_ne, measure_empty, add_zero]
      exact bessel_open_of_vague td (fun l => (norm_layerMark D v l).le) hZ_pos hZ_def hηv_vague hE hdE
    -- Both nonempty, hence `0 < hw`, so `‖w‖ < 1` and `‖-w‖ < 1`!
    obtain ⟨ξ₀, hξ₀⟩ := hE_ne
    obtain ⟨s₀, hs₀⟩ := hF_ne
    have hhw_pos : 0 < hw := lt_of_le_of_lt (norm_nonneg _) (hdist ξ₀ hξ₀ s₀ hs₀)
    have hy1 : y < 1 := by
      by_contra hge; push Not at hge
      have : hw = 0 := by dsimp [hw]; rw [max_eq_left (by linarith), Real.sqrt_zero]
      linarith
    have hw_lt1 : ‖w‖ < 1 := by nlinarith [norm_nonneg w, hy1]
    have hnw_mem : -w ∈ DualLattice2 (D.basis l₀) := fun n => by
      obtain ⟨k, hk⟩ := hw_mem n; exact ⟨-k, by rw [inner_neg_left, hk, Int.cast_neg]⟩
    have hnw_ne : -w ≠ 0 := neg_ne_zero.mpr hw_ne
    have hnw_lt1 : ‖-w‖ < 1 := by rw [norm_neg]; exact hw_lt1
    have hprod : ∀ l : D.Layer, starRingEnd ℂ (indMark D v l) * indMark D d l = indMark D (-w) l := fun l => by
      by_cases hl : l ∈ S
      · have hv_l : v ∈ DualLattice2 (D.basis l) := (hS_iff_short v hv_mem hv_ne hv_lt1 l).mpr hl
        have hd_l : d ∈ DualLattice2 (D.basis l) := by rw [hS_dual l hl]; exact hd_mem
        have hnw_l : -w ∈ DualLattice2 (D.basis l) := (hS_iff_short (-w) hnw_mem hnw_ne hnw_lt1 l).mpr hl
        simp only [indMark, if_pos hv_l, if_pos hd_l, if_pos hnw_l]
        rw [mul_comm, layerMark_mul_conj]; congr 1; dsimp [d]; abel
      · have hv_l : v ∉ DualLattice2 (D.basis l) := fun hm => hl ((hS_iff_short v hv_mem hv_ne hv_lt1 l).mp hm)
        have hnw_l : -w ∉ DualLattice2 (D.basis l) := fun hm => hl ((hS_iff_short (-w) hnw_mem hnw_ne hnw_lt1 l).mp hm)
        simp only [indMark, if_neg hv_l, if_neg hnw_l, map_zero, zero_mul]
    have hηv_ind : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun n => (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * indMark D v l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
          atTop (𝓝 (∫ ξ : E2, φ ξ ∂ηv)) := fun φ hφc hφs =>
      (hηv_vague φ hφc hφs).congr fun n =>
        congrArg ((Z n)⁻¹ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
          congrArg (fun z : ℂ => φ ξ * ‖z‖ ^ 2) (Finset.sum_congr rfl fun l hl => by
            have hvl : v ∈ DualLattice2 (D.basis l) := (hS_iff_short v hv_mem hv_ne hv_lt1 l).mpr (Finset.mem_filter.mp hl).2
            simp [lbl, indMark, hvl])))
    have hηd_ind : ∀ φ : E2 → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun n => (Z n)⁻¹ * ∫ ξ : E2, φ ξ *
          ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * indMark D d l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2)
          atTop (𝓝 (∫ ξ : E2, φ ξ ∂ηd)) := fun φ hφc hφs =>
      (hηd_vague φ hφc hφs).congr fun n =>
        congrArg ((Z n)⁻¹ * ·) (integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
          congrArg (fun z : ℂ => φ ξ * ‖z‖ ^ 2) (Finset.sum_congr rfl fun l hl => by
            have hdl : d ∈ DualLattice2 (D.basis l) := by rw [hS_dual l (Finset.mem_filter.mp hl).2]; exact hd_mem
            simp [lbl, indMark, hdl])))
    refine joint_bessel_open_of_vague td (norm_indMark_le_one D v) (norm_indMark_le_one D d)
      hnw_ne hprod hZ_pos hZ_def hηv_ind hηd_ind hE hF hdE hdF ?_
    intro ξ hξ s hs
    have : Real.sqrt (max 0 (1 - ‖-w‖ ^ 2)) = hw := by rw [norm_neg]
    rw [this]; exact hdist ξ hξ s hs
  -- 4. Scalar lens bound for `ηv`:
  have htr1 : Real.pi / 2 - u ≤ ∫ ξ : E2, diskOverlap (1 / 2) (1 / 2) ‖ξ‖ ∂ηv :=
    two_trace_diskOverlap_lower td hZ_pos hZ_def hU_tend hηv_vague
  -- 5. Three-projection inequality 1 (`0 < s`, `2*s ≤ hd`):
  have htr2 : ∀ s : ℝ, 0 < s → 2 * s ≤ hd →
      Real.pi / 4 + 2 * Real.pi * s ^ 2 -
        ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂ηv -
        ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂ηw ≤ u := by
    intro s hs h2s
    have hhd_pos : 0 < hd := by linarith
    have hz1 : z < 1 := by
      by_contra hge; push Not at hge
      have : hd = 0 := by dsimp [hd]; rw [max_eq_left (by linarith), Real.sqrt_zero]
      linarith
    have hy1 : y < 1 := lt_of_le_of_lt hyz hz1
    have hw_lt1 : ‖w‖ < 1 := by nlinarith [norm_nonneg w, hy1]
    have hd_lt1 : ‖d‖ < 1 := by nlinarith [norm_nonneg d, hz1]
    have hs_le_half : s ≤ 1 / 2 := by
      have hhd_le1 : hd ≤ 1 := by
        have h1 : max 0 (1 - z) ≤ 1 := max_le zero_le_one (by have : 0 ≤ z := sq_nonneg ‖d‖; linarith)
        calc hd = Real.sqrt (max 0 (1 - z)) := rfl
          _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
          _ = 1 := Real.sqrt_one
      linarith
    have hprod_vw : ∀ l : D.Layer, indMark D v l * starRingEnd ℂ (indMark D w l) = indMark D d l := fun l => by
      by_cases hl : l ∈ S
      · have hvl := (hS_iff_short v hv_mem hv_ne hv_lt1 l).mpr hl
        have hwl := (hS_iff_short w hw_mem hw_ne hw_lt1 l).mpr hl
        have hdl := (hS_iff_short d hd_mem hd_ne hd_lt1 l).mpr hl
        simp only [indMark, if_pos hvl, if_pos hwl, if_pos hdl]
        exact layerMark_mul_conj D v w l
      · have hvl : v ∉ DualLattice2 (D.basis l) := fun hm => hl ((hS_iff_short v hv_mem hv_ne hv_lt1 l).mp hm)
        have hdl : d ∉ DualLattice2 (D.basis l) := fun hm => hl ((hS_iff_short d hd_mem hd_ne hd_lt1 l).mp hm)
        simp only [indMark, if_neg hvl, if_neg hdl, zero_mul]
    -- Show with `ε > 0`, then send `ε → 0`:
    have hε : ∀ ε : ℝ, 0 < ε →
        Real.pi / 4 + 2 * Real.pi * s ^ 2 - 3 * ε -
          ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂ηv -
          ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂ηw ≤ u := by
      intro ε hε_pos
      obtain ⟨χ₁, hχ₁_supp, hχ₁_smooth, hχ₁_ball, hχ₁_bd, hχ₁_int⟩ :=
        exists_radial_bump_int_ge (s := 1 / 2) (ε := ε) (by norm_num) hε_pos
      obtain ⟨χs, hχs_supp, hχs_smooth, hχs_ball, hχs_bd, hχs_int⟩ :=
        exists_radial_bump_int_ge (s := s) (ε := ε) hs hε_pos
      let conv : E2 → ℝ := fun ξ => ∫ u' : E2, χ₁ u' * χs (u' - ξ)
      obtain ⟨hconv_cont, hconv_supp, _⟩ :=
        conv_props (by norm_num) hs hχ₁_smooth.continuous hχ₁_supp hχ₁_ball hχs_smooth.continuous hχs_supp hχs_ball
      have hstep : ∀ n : ℕ,
          (∫ u' : E2, χ₁ u') + 2 * (∫ u' : E2, χs u') -
          (Z n)⁻¹ * (∫ ξ : E2, conv ξ * ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D v l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) -
          (Z n)⁻¹ * (∫ ξ : E2, conv ξ * ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D w l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤ u := fun n => by
        set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
        let Wv : Matrix Sn Sn ℂ := Matrix.diagonal (fun i : Sn => indMark D v i.1)
        let Ww : Matrix Sn Sn ℂ := Matrix.diagonal (fun i : Sn => indMark D w i.1)
        let Ts := samplingGram D Sn χs
        let T1 := samplingGram D Sn χ₁
        have hWv_eq : Wv = Matrix.diagonal (fun i : Sn => layerMark D v i.1) := by
          ext i j; simp only [Wv, Matrix.diagonal_apply]; split_ifs
          · have hvl := (hS_iff_short v hv_mem hv_ne hv_lt1 i.1).mpr (Finset.mem_filter.mp i.2).2
            simp [indMark, hvl]
          · rfl
        have hWw_eq : Ww = Matrix.diagonal (fun i : Sn => layerMark D w i.1) := by
          ext i j; simp only [Ww, Matrix.diagonal_apply]; split_ifs
          · have hwl := (hS_iff_short w hw_mem hw_ne hw_lt1 i.1).mpr (Finset.mem_filter.mp i.2).2
            simp [indMark, hwl]
          · rfl
        have hP3_sub : (1 - T1).PosSemidef :=
          one_sub_samplingGram_posSemidef td Sn χ₁ hχ₁_supp hχ₁_smooth hχ₁_ball hχ₁_bd
        have hBs_diam : ∀ p ∈ Metric.ball (0 : E2) s, ∀ q ∈ Metric.ball (0 : E2) s, ‖p - q‖ ≤ 1 := fun p hp q hq => by
          rw [Metric.mem_ball, dist_zero_right] at hp hq
          calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
            _ ≤ s + s := by linarith
            _ ≤ 1 := by linarith
        have hBs_dist : ∀ ξ ∈ Metric.ball (0 : E2) s, ∀ ξ' ∈ Metric.ball (0 : E2) s,
            ‖ξ - ξ'‖ < Real.sqrt (max 0 (1 - ‖d‖ ^ 2)) := fun ξ hξ ξ' hξ' => by
          rw [Metric.mem_ball, dist_zero_right] at hξ hξ'
          calc ‖ξ - ξ'‖ ≤ ‖ξ‖ + ‖ξ'‖ := norm_sub_le ξ ξ'
            _ < s + s := add_lt_add hξ hξ'
            _ ≤ hd := by linarith
        have hP12_sub : (1 - Wv * Ts * Wvᴴ - Ww * Ts * Wwᴴ).PosSemidef :=
          joint_bessel_gram_orth td Sn (norm_indMark_le_one D v) (norm_indMark_le_one D w)
            hd_ne hprod_vw Metric.isOpen_ball Metric.isOpen_ball hBs_diam hBs_diam hBs_dist
            hχs_supp hχs_smooth hχs_ball hχs_bd hχs_supp hχs_smooth hχs_ball hχs_bd
        have htr := contraction_three_trace hP12_sub hP3_sub
        rw [Fintype.card_coe] at htr
        have htr1_eq : (Wv * Ts * Wvᴴ).trace.re = Z n * ∫ u' : E2, χs u' := by
          rw [hWv_eq, conj_diag_trace_re (fun i : Sn => layerMark D v i.1) (fun i => norm_layerMark D v i.1),
            samplingGram_trace_re td Sn χs hχs_smooth.continuous hχs_supp, ← hZ_def n]
        have htr2_eq : (Ww * Ts * Wwᴴ).trace.re = Z n * ∫ u' : E2, χs u' := by
          rw [hWw_eq, conj_diag_trace_re (fun i : Sn => layerMark D w i.1) (fun i => norm_layerMark D w i.1),
            samplingGram_trace_re td Sn χs hχs_smooth.continuous hχs_supp, ← hZ_def n]
        have htr3_eq : T1.trace.re = Z n * ∫ u' : E2, χ₁ u' := by
          rw [samplingGram_trace_re td Sn χ₁ hχ₁_smooth.continuous hχ₁_supp, ← hZ_def n]
        have htr13_eq : (Wv * Ts * Wvᴴ * T1).trace.re =
            ∫ ξ : E2, conv ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D v l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
          rw [Matrix.trace_mul_comm, hWv_eq,
            samplingGram_mod_mul_trace_re td Sn χ₁ χs hχ₁_smooth.continuous hχ₁_supp hχs_smooth.continuous hχs_supp]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by congr 1; congr 1; push_cast; ring
        have htr23_eq : (Ww * Ts * Wwᴴ * T1).trace.re =
            ∫ ξ : E2, conv ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D w l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
          rw [Matrix.trace_mul_comm, hWw_eq,
            samplingGram_mod_mul_trace_re td Sn χ₁ χs hχ₁_smooth.continuous hχ₁_supp hχs_smooth.continuous hχs_supp]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by congr 1; congr 1; push_cast; ring
        rw [htr1_eq, htr2_eq, htr3_eq, htr13_eq, htr23_eq] at htr
        have hZn_pos := hZ_pos n
        have hZn_ne : Z n ≠ 0 := hZn_pos.ne'
        have hcard_eq : (Sn.card : ℝ) = u * Z n := by
          have := hratio_eq n; rw [div_eq_iff hZn_ne] at this; exact this
        set Jv : ℝ := ∫ ξ : E2, conv ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D v l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
        set Jw : ℝ := ∫ ξ : E2, conv ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D w l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
        refine le_of_mul_le_mul_right ?_ hZn_pos
        calc ((∫ u' : E2, χ₁ u') + 2 * (∫ u' : E2, χs u') - (Z n)⁻¹ * Jv - (Z n)⁻¹ * Jw) * Z n
            = Z n * (∫ u' : E2, χs u') + Z n * (∫ u' : E2, χs u') + Z n * (∫ u' : E2, χ₁ u') - Jv - Jw := by
              field_simp [hZn_ne]; ring
          _ ≤ (Sn.card : ℝ) := by linarith [htr]
          _ = u * Z n := hcard_eq
      have hlim_lhs := ((tendsto_const_nhds (x := (∫ u' : E2, χ₁ u') + 2 * (∫ u' : E2, χs u'))).sub
        (hηv_vague conv hconv_cont hconv_supp)).sub (hηw_vague conv hconv_cont hconv_supp)
      have hlim := le_of_tendsto hlim_lhs (Filter.Eventually.of_forall hstep)
      have hle_v : ∫ ξ : E2, conv ξ ∂ηv ≤ ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂ηv :=
        integral_mono (hconv_cont.integrable_of_hasCompactSupport hconv_supp) (integrable_diskOverlap ηv)
          (fun ξ => conv_le_diskOverlap (by norm_num) hs hχ₁_smooth.continuous hχ₁_supp hχ₁_ball hχ₁_bd
            hχs_smooth.continuous hχs_supp hχs_ball hχs_bd ξ)
      have hle_w : ∫ ξ : E2, conv ξ ∂ηw ≤ ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂ηw :=
        integral_mono (hconv_cont.integrable_of_hasCompactSupport hconv_supp) (integrable_diskOverlap ηw)
          (fun ξ => conv_le_diskOverlap (by norm_num) hs hχ₁_smooth.continuous hχ₁_supp hχ₁_ball hχ₁_bd
            hχs_smooth.continuous hχs_supp hχs_ball hχs_bd ξ)
      have hpi1 : Real.pi / 4 - ε ≤ ∫ u' : E2, χ₁ u' := by
        have : Real.pi * (1 / 2 : ℝ) ^ 2 = Real.pi / 4 := by ring
        linarith
      linarith
    by_contra hgt; push Not at hgt
    have h1 := hε (((Real.pi / 4 + 2 * Real.pi * s ^ 2 -
      ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂ηv - ∫ ξ : E2, diskOverlap (1 / 2) s ‖ξ‖ ∂ηw) - u) / 6) (by linarith)
    linarith
  -- 6. Three-projection inequality 2 (`0 ≤ r, s, t ≤ 1/2`, `r + s ≤ hv`, `r + t ≤ hw`):
  have htr3 : ∀ r s t : ℝ, 0 ≤ r → r ≤ 1 / 2 → 0 ≤ s → s ≤ 1 / 2 → 0 ≤ t → t ≤ 1 / 2 →
      r + s ≤ hv → r + t ≤ hw →
      Real.pi * (r ^ 2 + s ^ 2 + t ^ 2) - ∫ ξ : E2, diskOverlap s t ‖ξ‖ ∂ηd ≤ u := by
    intro r s t hr_nn hr_le hs_nn hs_le ht_nn ht_le hrs hrt
    -- Helper: for any `a_r, a_s > 0` with `a_r ≤ 1/2, a_s ≤ 1/2, a_r + a_s ≤ h_lbl`,
    -- `π * (a_r² + a_s²) ≤ u` (via `P₁ + P₂ ≤ I` and taking trace!).
    have htwo_orth : ∀ (r₁ r₂ : ℝ) (lbl' : E2),
        0 < r₁ → r₁ ≤ 1 / 2 → 0 < r₂ → r₂ ≤ 1 / 2 →
        lbl' ∈ DualLattice2 (D.basis l₀) → lbl' ≠ 0 →
        r₁ + r₂ ≤ Real.sqrt (max 0 (1 - ‖lbl'‖ ^ 2)) →
        Real.pi * (r₁ ^ 2 + r₂ ^ 2) ≤ u := by
      intro r₁ r₂ lbl' hr₁ hr₁_le hr₂ hr₂_le hlbl_mem hlbl_ne hsum_le
      have hε : ∀ ε : ℝ, 0 < ε → Real.pi * (r₁ ^ 2 + r₂ ^ 2) - 2 * ε ≤ u := by
        intro ε hε_pos
        obtain ⟨χ₁, hχ₁_supp, hχ₁_smooth, hχ₁_ball, hχ₁_bd, hχ₁_int⟩ :=
          exists_radial_bump_int_ge hr₁ hε_pos
        obtain ⟨χ₂, hχ₂_supp, hχ₂_smooth, hχ₂_ball, hχ₂_bd, hχ₂_int⟩ :=
          exists_radial_bump_int_ge hr₂ hε_pos
        set Sn := (td.local_finite (R 0)).toFinset.filter (· ∈ S)
        have hnlbl_ne : -lbl' ≠ 0 := neg_ne_zero.mpr hlbl_ne
        have hprod1 : ∀ l : D.Layer, (1 : ℂ) * starRingEnd ℂ (indMark D lbl' l) = indMark D (-lbl') l := fun l => by
          rw [one_mul]; dsimp [indMark]
          have hiff : lbl' ∈ DualLattice2 (D.basis l) ↔ -lbl' ∈ DualLattice2 (D.basis l) :=
            ⟨fun h n => by obtain ⟨k, hk⟩ := h n; exact ⟨-k, by rw [inner_neg_left, hk, Int.cast_neg]⟩,
             fun h n => by obtain ⟨k, hk⟩ := h n; exact ⟨-k, by rw [← neg_neg lbl', inner_neg_left, hk, Int.cast_neg]⟩⟩
          by_cases hm : lbl' ∈ DualLattice2 (D.basis l)
          · rw [if_pos hm, if_pos (hiff.mp hm), layerMark_conj]
          · rw [if_neg hm, if_neg (mt hiff.mpr hm), map_zero]
        have hB1_diam : ∀ p ∈ Metric.ball (0 : E2) r₁, ∀ q ∈ Metric.ball (0 : E2) r₁, ‖p - q‖ ≤ 1 := fun p hp q hq => by
          rw [Metric.mem_ball, dist_zero_right] at hp hq
          calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
            _ ≤ r₁ + r₁ := by linarith
            _ ≤ 1 := by linarith
        have hB2_diam : ∀ p ∈ Metric.ball (0 : E2) r₂, ∀ q ∈ Metric.ball (0 : E2) r₂, ‖p - q‖ ≤ 1 := fun p hp q hq => by
          rw [Metric.mem_ball, dist_zero_right] at hp hq
          calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
            _ ≤ r₂ + r₂ := by linarith
            _ ≤ 1 := by linarith
        have hB12_dist : ∀ ξ ∈ Metric.ball (0 : E2) r₁, ∀ ξ' ∈ Metric.ball (0 : E2) r₂,
            ‖ξ - ξ'‖ < Real.sqrt (max 0 (1 - ‖-lbl'‖ ^ 2)) := fun ξ hξ ξ' hξ' => by
          rw [Metric.mem_ball, dist_zero_right] at hξ hξ'; rw [norm_neg]
          calc ‖ξ - ξ'‖ ≤ ‖ξ‖ + ‖ξ'‖ := norm_sub_le ξ ξ'
            _ < r₁ + r₂ := add_lt_add hξ hξ'
            _ ≤ _ := hsum_le
        let W1 : Matrix Sn Sn ℂ := Matrix.diagonal (fun _ : Sn => (1 : ℂ))
        let W2 : Matrix Sn Sn ℂ := Matrix.diagonal (fun i : Sn => indMark D lbl' i.1)
        let T1 := samplingGram D Sn χ₁
        let T2 := samplingGram D Sn χ₂
        have hpsd := joint_bessel_gram_orth td Sn (m₁ := fun _ => 1) (m₂ := indMark D lbl')
          (fun _ => by simp) (norm_indMark_le_one D lbl') hnlbl_ne hprod1
          Metric.isOpen_ball Metric.isOpen_ball hB1_diam hB2_diam hB12_dist
          hχ₁_supp hχ₁_smooth hχ₁_ball hχ₁_bd hχ₂_supp hχ₂_smooth hχ₂_ball hχ₂_bd
        have htr_nn : 0 ≤ (1 - W1 * T1 * W1ᴴ - W2 * T2 * W2ᴴ).trace.re := by
          have h1 := posSemidef_trace_mul_re_nonneg hpsd Matrix.PosSemidef.one
          rw [Matrix.mul_one] at h1; exact h1
        have hW1_eq : W1 = 1 := by ext i j; simp [W1, Matrix.one_apply]
        have hW2_eq : W2 = Matrix.diagonal (fun i : Sn => layerMark D lbl' i.1) := by
          ext i j; simp only [W2, Matrix.diagonal_apply]; split_ifs
          · have hm : lbl' ∈ DualLattice2 (D.basis i.1) := by
              rw [hS_dual i.1 (Finset.mem_filter.mp i.2).2]; exact hlbl_mem
            simp [indMark, hm]
          · rfl
        have htr1 : (W1 * T1 * W1ᴴ).trace.re = Z 0 * ∫ u' : E2, χ₁ u' := by
          rw [hW1_eq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
            samplingGram_trace_re td Sn χ₁ hχ₁_smooth.continuous hχ₁_supp, ← hZ_def 0]
        have htr2 : (W2 * T2 * W2ᴴ).trace.re = Z 0 * ∫ u' : E2, χ₂ u' := by
          rw [hW2_eq, conj_diag_trace_re (fun i : Sn => layerMark D lbl' i.1) (fun i => norm_layerMark D lbl' i.1),
            samplingGram_trace_re td Sn χ₂ hχ₂_smooth.continuous hχ₂_supp, ← hZ_def 0]
        have htr_1 : ((1 : Matrix Sn Sn ℂ).trace).re = (Sn.card : ℝ) := by
          simp [Matrix.trace]
        rw [Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re, htr_1, htr1, htr2] at htr_nn
        have hZ0_pos := hZ_pos 0
        have hcard0 : (Sn.card : ℝ) = u * Z 0 := by
          have := hratio_eq 0; rw [div_eq_iff hZ0_pos.ne'] at this; exact this
        have hle_u : (∫ u' : E2, χ₁ u') + (∫ u' : E2, χ₂ u') ≤ u := by
          rw [← mul_le_mul_iff_right₀ hZ0_pos]; linarith
        linarith
      by_contra hgt; push Not at hgt
      have := hε ((Real.pi * (r₁ ^ 2 + r₂ ^ 2) - u) / 4) (by linarith)
      linarith
    -- Case split on whether any of `r, s, t` is `0`:
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hs0 : s = 0
      · subst hs0
        have hdo0 : ∀ ξ : E2, diskOverlap 0 t ‖ξ‖ = 0 := fun ξ => by unfold diskOverlap; simp
        simp_rw [hdo0, integral_zero, sub_zero]
        have ht_sq : Real.pi * (0 ^ 2 + 0 ^ 2 + t ^ 2) ≤ Real.pi / 4 := by
          have : t ^ 2 ≤ 1 / 4 := by nlinarith [ht_nn, ht_le]
          have h0 : (0 : ℝ) ^ 2 + 0 ^ 2 + t ^ 2 = t ^ 2 := by ring
          rw [h0]; nlinarith [Real.pi_pos]
        have hpi4_le : Real.pi / 4 ≤ u := by
          have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
          have hsq3 : (1.73 : ℝ) < Real.sqrt 3 := by
            rw [Real.lt_sqrt (by norm_num)]; norm_num
          linarith [hu_lo, hpi_lt, hsq3]
        linarith
      by_cases ht0 : t = 0
      · subst ht0
        have hdo0 : ∀ ξ : E2, diskOverlap s 0 ‖ξ‖ = 0 := fun ξ => by unfold diskOverlap; simp
        simp_rw [hdo0, integral_zero, sub_zero]
        have hs_sq : Real.pi * (0 ^ 2 + s ^ 2 + 0 ^ 2) ≤ Real.pi / 4 := by
          have : s ^ 2 ≤ 1 / 4 := by nlinarith [hs_nn, hs_le]
          have h0 : (0 : ℝ) ^ 2 + s ^ 2 + 0 ^ 2 = s ^ 2 := by ring
          rw [h0]; nlinarith [Real.pi_pos]
        have hpi4_le : Real.pi / 4 ≤ u := by
          have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
          have hsq3 : (1.73 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          linarith [hu_lo, hpi_lt, hsq3]
        linarith
      -- `r = 0, s > 0, t > 0`: use two-contraction `0 ≤ Re tr((1 - P₂)(1 - P₃))`!
      have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      have hε : ∀ ε : ℝ, 0 < ε → Real.pi * (0 ^ 2 + s ^ 2 + t ^ 2) - 2 * ε -
          ∫ ξ : E2, diskOverlap s t ‖ξ‖ ∂ηd ≤ u := by
        intro ε hε_pos
        obtain ⟨χs, hχs_supp, hχs_smooth, hχs_ball, hχs_bd, hχs_int⟩ := exists_radial_bump_int_ge hs_pos hε_pos
        obtain ⟨χt, hχt_supp, hχt_smooth, hχt_ball, hχt_bd, hχt_int⟩ := exists_radial_bump_int_ge ht_pos hε_pos
        let conv : E2 → ℝ := fun ξ => ∫ u' : E2, χt u' * χs (u' - ξ)
        obtain ⟨hconv_cont, hconv_supp, _⟩ :=
          conv_props ht_pos hs_pos hχt_smooth.continuous hχt_supp hχt_ball hχs_smooth.continuous hχs_supp hχs_ball
        have hstep : ∀ n : ℕ,
            (∫ u' : E2, χs u') + (∫ u' : E2, χt u') -
            (Z n)⁻¹ * (∫ ξ : E2, conv ξ * ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
              (layerWeight D l : ℂ) * layerMark D d l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤ u := fun n => by
          set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
          let Ts := samplingGram D Sn χs
          let Tt := samplingGram D Sn χt
          let Wd : Matrix Sn Sn ℂ := Matrix.diagonal (fun i : Sn => layerMark D d i.1)
          have hTt_sub := one_sub_samplingGram_posSemidef td Sn χt hχt_supp hχt_smooth
            (hχt_ball.trans (Metric.ball_subset_ball ht_le)) hχt_bd
          have hTs_sub := one_sub_samplingGram_posSemidef td Sn χs hχs_supp hχs_smooth
            (hχs_ball.trans (Metric.ball_subset_ball hs_le)) hχs_bd
          have hW_sub := conj_diag_one_sub_posSemidef (fun i : Sn => layerMark D d i.1)
            (fun i => norm_layerMark D d i.1) hTs_sub
          have htr := contraction_two_trace hTt_sub hW_sub
          rw [Fintype.card_coe] at htr
          have htr1 : Tt.trace.re = Z n * ∫ u' : E2, χt u' := by
            rw [samplingGram_trace_re td Sn χt hχt_smooth.continuous hχt_supp, ← hZ_def n]
          have htr2 : (Wd * Ts * Wdᴴ).trace.re = Z n * ∫ u' : E2, χs u' := by
            rw [conj_diag_trace_re (fun i : Sn => layerMark D d i.1) (fun i => norm_layerMark D d i.1),
              samplingGram_trace_re td Sn χs hχs_smooth.continuous hχs_supp, ← hZ_def n]
          have htr12 : (Tt * (Wd * Ts * Wdᴴ)).trace.re =
              ∫ ξ : E2, conv ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D d l *
                Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
            rw [samplingGram_mod_mul_trace_re td Sn χt χs hχt_smooth.continuous hχt_supp hχs_smooth.continuous hχs_supp]
            refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
            dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by congr 1; congr 1; push_cast; ring
          rw [htr1, htr2, htr12] at htr
          have hZn_pos := hZ_pos n
          have hZn_ne : Z n ≠ 0 := hZn_pos.ne'
          have hcard_eq : (Sn.card : ℝ) = u * Z n := by
            have := hratio_eq n; rw [div_eq_iff hZn_ne] at this; exact this
          set Jd : ℝ := ∫ ξ : E2, conv ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D d l *
            Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
          refine le_of_mul_le_mul_right ?_ hZn_pos
          calc ((∫ u' : E2, χs u') + (∫ u' : E2, χt u') - (Z n)⁻¹ * Jd) * Z n
              = Z n * (∫ u' : E2, χt u') + Z n * (∫ u' : E2, χs u') - Jd := by field_simp [hZn_ne]; ring
            _ ≤ (Sn.card : ℝ) := by linarith [htr]
            _ = u * Z n := hcard_eq
        have hlim := le_of_tendsto ((tendsto_const_nhds (x := (∫ u' : E2, χs u') + (∫ u' : E2, χt u'))).sub
          (hηd_vague conv hconv_cont hconv_supp)) (Filter.Eventually.of_forall hstep)
        have hle_d : ∫ ξ : E2, conv ξ ∂ηd ≤ ∫ ξ : E2, diskOverlap s t ‖ξ‖ ∂ηd :=
          integral_mono (hconv_cont.integrable_of_hasCompactSupport hconv_supp) (integrable_diskOverlap ηd)
            (fun ξ => by
              rw [diskOverlap_comm s t ‖ξ‖]
              exact conv_le_diskOverlap ht_pos hs_pos hχt_smooth.continuous hχt_supp hχt_ball hχt_bd
                hχs_smooth.continuous hχs_supp hχs_ball hχs_bd ξ)
        linarith
      by_contra hgt; push Not at hgt
      have := hε ((Real.pi * (0 ^ 2 + s ^ 2 + t ^ 2) - ∫ ξ : E2, diskOverlap s t ‖ξ‖ ∂ηd - u) / 4) (by linarith)
      linarith
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    by_cases hs0 : s = 0
    · subst hs0
      have hdo0 : ∀ ξ : E2, diskOverlap 0 t ‖ξ‖ = 0 := fun ξ => by unfold diskOverlap; simp
      simp_rw [hdo0, integral_zero, sub_zero]
      by_cases ht0 : t = 0
      · subst ht0
        have hr_sq : Real.pi * (r ^ 2 + 0 ^ 2 + 0 ^ 2) ≤ Real.pi / 4 := by
          have : r ^ 2 ≤ 1 / 4 := by nlinarith [hr_nn, hr_le]
          have h0 : r ^ 2 + (0 : ℝ) ^ 2 + 0 ^ 2 = r ^ 2 := by ring
          rw [h0]; nlinarith [Real.pi_pos]
        have hpi4_le : Real.pi / 4 ≤ u := by
          have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
          have hsq3 : (1.73 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          linarith [hu_lo, hpi_lt, hsq3]
        linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
        simpa [add_zero] using htwo_orth r t w hr_pos hr_le ht_pos ht_le hw_mem hw_ne hrt
    have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    by_cases ht0 : t = 0
    · subst ht0
      have hdo0 : ∀ ξ : E2, diskOverlap s 0 ‖ξ‖ = 0 := fun ξ => by unfold diskOverlap; simp
      simp_rw [hdo0, integral_zero, sub_zero]
      simpa [add_zero] using htwo_orth r s v hr_pos hr_le hs_pos hs_le hv_mem hv_ne hrs
    have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
    -- Main case: `r > 0, s > 0, t > 0`! Use `P₁ = T_r`, `P₂ = W_v T_s W_vᴴ`, `P₃ = W_w T_t W_wᴴ`!
    have hε : ∀ ε : ℝ, 0 < ε → Real.pi * (r ^ 2 + s ^ 2 + t ^ 2) - 3 * ε -
        ∫ ξ : E2, diskOverlap s t ‖ξ‖ ∂ηd ≤ u := by
      intro ε hε_pos
      obtain ⟨χr, hχr_supp, hχr_smooth, hχr_ball, hχr_bd, hχr_int⟩ := exists_radial_bump_int_ge hr_pos hε_pos
      obtain ⟨χs, hχs_supp, hχs_smooth, hχs_ball, hχs_bd, hχs_int⟩ := exists_radial_bump_int_ge hs_pos hε_pos
      obtain ⟨χt, hχt_supp, hχt_smooth, hχt_ball, hχt_bd, hχt_int⟩ := exists_radial_bump_int_ge ht_pos hε_pos
      let conv_rt : E2 → ℝ := fun ξ => ∫ u' : E2, χr u' * χt (u' - ξ)
      let conv_ts : E2 → ℝ := fun ξ => ∫ u' : E2, χt u' * χs (u' - ξ)
      obtain ⟨hrt_cont, hrt_supp, hrt_ball⟩ :=
        conv_props hr_pos ht_pos hχr_smooth.continuous hχr_supp hχr_ball hχt_smooth.continuous hχt_supp hχt_ball
      obtain ⟨hts_cont, hts_supp, _⟩ :=
        conv_props ht_pos hs_pos hχt_smooth.continuous hχt_supp hχt_ball hχs_smooth.continuous hχs_supp hχs_ball
      -- `∫ conv_rt ∂ηw = 0` since `tsupport conv_rt ⊆ ball 0 (r + t) ⊆ ball 0 hw` and `ηw (ball 0 hw) = 0`!
      have hrt_zero : ∫ ξ : E2, conv_rt ξ ∂ηw = 0 := by
        have hae : conv_rt =ᵐ[ηw] 0 := by
          have hnull : ηw (Metric.ball (0 : E2) (r + t)) = 0 :=
            measure_mono_null (Metric.ball_subset_ball hrt) hgap_w
          filter_upwards [compl_mem_ae_iff.mpr hnull] with ξ hξ
          exact image_eq_zero_of_notMem_tsupport (fun hm => hξ (hrt_ball hm))
        rw [integral_congr_ae hae]; exact integral_zero _ _
      have hnv_ne : -v ≠ 0 := neg_ne_zero.mpr hv_ne
      have hprod1v : ∀ l : D.Layer, (1 : ℂ) * starRingEnd ℂ (indMark D v l) = indMark D (-v) l := fun l => by
        rw [one_mul]; dsimp [indMark]
        have hiff : v ∈ DualLattice2 (D.basis l) ↔ -v ∈ DualLattice2 (D.basis l) :=
          ⟨fun h n => by obtain ⟨k, hk⟩ := h n; exact ⟨-k, by rw [inner_neg_left, hk, Int.cast_neg]⟩,
           fun h n => by obtain ⟨k, hk⟩ := h n; exact ⟨-k, by rw [← neg_neg v, inner_neg_left, hk, Int.cast_neg]⟩⟩
        by_cases hm : v ∈ DualLattice2 (D.basis l)
        · rw [if_pos hm, if_pos (hiff.mp hm), layerMark_conj]
        · rw [if_neg hm, if_neg (mt hiff.mpr hm), map_zero]
      have hstep : ∀ n : ℕ,
          (∫ u' : E2, χr u') + (∫ u' : E2, χs u') + (∫ u' : E2, χt u') -
          (Z n)⁻¹ * (∫ ξ : E2, conv_rt ξ * ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D w l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) -
          (Z n)⁻¹ * (∫ ξ : E2, conv_ts ξ * ‖∑ l ∈ (td.local_finite (R n)).toFinset.filter (· ∈ S),
            (layerWeight D l : ℂ) * layerMark D d l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2) ≤ u := fun n => by
        set Sn := (td.local_finite (R n)).toFinset.filter (· ∈ S)
        let Tr := samplingGram D Sn χr
        let Ts := samplingGram D Sn χs
        let Tt := samplingGram D Sn χt
        let W1 : Matrix Sn Sn ℂ := Matrix.diagonal (fun _ : Sn => (1 : ℂ))
        let Wv : Matrix Sn Sn ℂ := Matrix.diagonal (fun i : Sn => indMark D v i.1)
        let Ww : Matrix Sn Sn ℂ := Matrix.diagonal (fun i : Sn => layerMark D w i.1)
        have hW1_eq : W1 = 1 := by ext i j; simp [W1, Matrix.one_apply]
        have hWv_eq : Wv = Matrix.diagonal (fun i : Sn => layerMark D v i.1) := by
          ext i j; simp only [Wv, Matrix.diagonal_apply]; split_ifs
          · have hvl := (hS_iff_short v hv_mem hv_ne hv_lt1 i.1).mpr (Finset.mem_filter.mp i.2).2
            simp [indMark, hvl]
          · rfl
        have hP3_sub : (1 - Ww * Tt * Wwᴴ).PosSemidef :=
          conj_diag_one_sub_posSemidef (fun i : Sn => layerMark D w i.1) (fun i => norm_layerMark D w i.1)
            (one_sub_samplingGram_posSemidef td Sn χt hχt_supp hχt_smooth
              (hχt_ball.trans (Metric.ball_subset_ball ht_le)) hχt_bd)
        have hBr_diam : ∀ p ∈ Metric.ball (0 : E2) r, ∀ q ∈ Metric.ball (0 : E2) r, ‖p - q‖ ≤ 1 := fun p hp q hq => by
          rw [Metric.mem_ball, dist_zero_right] at hp hq
          calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
            _ ≤ r + r := by linarith
            _ ≤ 1 := by linarith
        have hBs_diam : ∀ p ∈ Metric.ball (0 : E2) s, ∀ q ∈ Metric.ball (0 : E2) s, ‖p - q‖ ≤ 1 := fun p hp q hq => by
          rw [Metric.mem_ball, dist_zero_right] at hp hq
          calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
            _ ≤ s + s := by linarith
            _ ≤ 1 := by linarith
        have hBrs_dist : ∀ ξ ∈ Metric.ball (0 : E2) r, ∀ ξ' ∈ Metric.ball (0 : E2) s,
            ‖ξ - ξ'‖ < Real.sqrt (max 0 (1 - ‖-v‖ ^ 2)) := fun ξ hξ ξ' hξ' => by
          rw [Metric.mem_ball, dist_zero_right] at hξ hξ'; rw [norm_neg]
          calc ‖ξ - ξ'‖ ≤ ‖ξ‖ + ‖ξ'‖ := norm_sub_le ξ ξ'
            _ < r + s := add_lt_add hξ hξ'
            _ ≤ hv := hrs
        have hP12_sub : (1 - W1 * Tr * W1ᴴ - Wv * Ts * Wvᴴ).PosSemidef :=
          joint_bessel_gram_orth td Sn (m₁ := fun _ => 1) (m₂ := indMark D v)
            (fun _ => by simp) (norm_indMark_le_one D v) hnv_ne hprod1v
            Metric.isOpen_ball Metric.isOpen_ball hBr_diam hBs_diam hBrs_dist
            hχr_supp hχr_smooth hχr_ball hχr_bd hχs_supp hχs_smooth hχs_ball hχs_bd
        have htr := contraction_three_trace hP12_sub hP3_sub
        rw [Fintype.card_coe] at htr
        have htr1 : (W1 * Tr * W1ᴴ).trace.re = Z n * ∫ u' : E2, χr u' := by
          rw [hW1_eq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
            samplingGram_trace_re td Sn χr hχr_smooth.continuous hχr_supp, ← hZ_def n]
        have htr2 : (Wv * Ts * Wvᴴ).trace.re = Z n * ∫ u' : E2, χs u' := by
          rw [hWv_eq, conj_diag_trace_re (fun i : Sn => layerMark D v i.1) (fun i => norm_layerMark D v i.1),
            samplingGram_trace_re td Sn χs hχs_smooth.continuous hχs_supp, ← hZ_def n]
        have htr3 : (Ww * Tt * Wwᴴ).trace.re = Z n * ∫ u' : E2, χt u' := by
          rw [conj_diag_trace_re (fun i : Sn => layerMark D w i.1) (fun i => norm_layerMark D w i.1),
            samplingGram_trace_re td Sn χt hχt_smooth.continuous hχt_supp, ← hZ_def n]
        have htr13 : (W1 * Tr * W1ᴴ * (Ww * Tt * Wwᴴ)).trace.re =
            ∫ ξ : E2, conv_rt ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D w l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
          rw [hW1_eq, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
            samplingGram_mod_mul_trace_re td Sn χr χt hχr_smooth.continuous hχr_supp hχt_smooth.continuous hχt_supp]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by congr 1; congr 1; push_cast; ring
        have htr23 : (Wv * Ts * Wvᴴ * (Ww * Tt * Wwᴴ)).trace.re =
            ∫ ξ : E2, conv_ts ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D d l *
              Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2 := by
          let Wd : Matrix Sn Sn ℂ := Matrix.diagonal (fun i : Sn => layerMark D d i.1)
          have hWwHv : Wwᴴ * Wv = Wd := by
            rw [hWv_eq, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Wd, Matrix.diagonal_apply]; split_ifs
            · rw [Pi.star_apply, Complex.star_def, mul_comm, layerMark_mul_conj]
            · rfl
          have hcyc : (Wv * Ts * Wvᴴ * (Ww * Tt * Wwᴴ)).trace = (Tt * (Wd * Ts * Wdᴴ)).trace := by
            calc (Wv * Ts * Wvᴴ * (Ww * Tt * Wwᴴ)).trace
                = (Ww * Tt * Wwᴴ * (Wv * Ts * Wvᴴ)).trace := Matrix.trace_mul_comm _ _
              _ = (Tt * (Wwᴴ * Wv * Ts * Wvᴴ * Ww)).trace := by
                  rw [Matrix.mul_assoc Ww Tt, Matrix.mul_assoc Ww, Matrix.trace_mul_comm Ww]
                  simp only [Matrix.mul_assoc]
              _ = (Tt * (Wd * Ts * Wdᴴ)).trace := by
                  have hH : Wvᴴ * Ww = Wdᴴ := by
                    rw [← hWwHv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
                  congr 2
                  calc Wwᴴ * Wv * Ts * Wvᴴ * Ww
                      = (Wwᴴ * Wv) * Ts * (Wvᴴ * Ww) := by simp only [Matrix.mul_assoc]
                    _ = Wd * Ts * Wdᴴ := by rw [hWwHv, hH]
          rw [hcyc, samplingGram_mod_mul_trace_re td Sn χt χs hχt_smooth.continuous hχt_supp hχs_smooth.continuous hχs_supp]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only; congr 3; refine Finset.sum_congr rfl fun l _ => by congr 1; congr 1; push_cast; ring
        rw [htr1, htr2, htr3, htr13, htr23] at htr
        have hZn_pos := hZ_pos n
        have hZn_ne : Z n ≠ 0 := hZn_pos.ne'
        have hcard_eq : (Sn.card : ℝ) = u * Z n := by
          have := hratio_eq n; rw [div_eq_iff hZn_ne] at this; exact this
        set Jrt : ℝ := ∫ ξ : E2, conv_rt ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D w l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
        set Jts : ℝ := ∫ ξ : E2, conv_ts ξ * ‖∑ l ∈ Sn, (layerWeight D l : ℂ) * layerMark D d l *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2
        refine le_of_mul_le_mul_right ?_ hZn_pos
        calc ((∫ u' : E2, χr u') + (∫ u' : E2, χs u') + (∫ u' : E2, χt u') - (Z n)⁻¹ * Jrt - (Z n)⁻¹ * Jts) * Z n
            = Z n * (∫ u' : E2, χr u') + Z n * (∫ u' : E2, χs u') + Z n * (∫ u' : E2, χt u') - Jrt - Jts := by
              field_simp [hZn_ne]
          _ ≤ (Sn.card : ℝ) := by linarith [htr]
          _ = u * Z n := hcard_eq
      have hlim_lhs := ((tendsto_const_nhds (x := (∫ u' : E2, χr u') + (∫ u' : E2, χs u') + (∫ u' : E2, χt u'))).sub
        (hηw_vague conv_rt hrt_cont hrt_supp)).sub (hηd_vague conv_ts hts_cont hts_supp)
      have hlim := le_of_tendsto hlim_lhs (Filter.Eventually.of_forall hstep)
      rw [hrt_zero, sub_zero] at hlim
      have hle_d : ∫ ξ : E2, conv_ts ξ ∂ηd ≤ ∫ ξ : E2, diskOverlap s t ‖ξ‖ ∂ηd :=
        integral_mono (hts_cont.integrable_of_hasCompactSupport hts_supp) (integrable_diskOverlap ηd)
          (fun ξ => by
            rw [diskOverlap_comm s t ‖ξ‖]
            exact conv_le_diskOverlap ht_pos hs_pos hχt_smooth.continuous hχt_supp hχt_ball hχt_bd
              hχs_smooth.continuous hχs_supp hχs_ball hχs_bd ξ)
      linarith
    by_contra hgt; push Not at hgt
    have := hε ((Real.pi * (r ^ 2 + s ^ 2 + t ^ 2) - ∫ ξ : E2, diskOverlap s t ‖ξ‖ ∂ηd - u) / 6) (by linarith)
    linarith
  -- Invoke `hY.partIV_VI_equality`!
  have hres := hY.partIV_VI_equality x y z u ηv ηw ηd hx_le.le hxy hyz hzxy hu_lo hu_hi hu_eq
    hgap_v hgap_w hgap_d hbessel hjoint htr1 htr2 htr3
  rcases hres with hsq | htri
  · exact ⟨S, v, 4, 1 / Real.sqrt 2, 1 / 2,
      ⟨⟨td, hS_ne, fun l hl => (hS_iff_short v hv_mem hv_ne hv_lt1 l).mpr hl, hv_ne,
        R, hR_tend, Z, hZ_pos, hZ_def, hFol, ηv, hηv_vague, hsq, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩⟩
  · exact ⟨S, v, 3, 1 / Real.sqrt 3, 1 / Real.sqrt 12,
      ⟨⟨td, hS_ne, fun l hl => (hS_iff_short v hv_mem hv_ne hv_lt1 l).mpr hl, hv_ne,
        R, hR_tend, Z, hZ_pos, hZ_def, hFol, ηv, hηv_vague, htri, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩⟩

end RotationsPlanar.PartIISubfamily
