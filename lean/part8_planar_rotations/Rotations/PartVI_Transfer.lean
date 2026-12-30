-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.VagueCompact
public import Rotations.LayerCompact
public import Rotations.PartII_Horizontal
public import Rotations.PartII_Recovery
public import Rotations.PartV_Slots

/-!
# Part VI: High-density Gaussian energy transfer (Theorem 3)
Version 1.00. Proves Theorem 3 by applying `Input_G` (companion paper G, Theorem 2) to the
sequence of displaced classes with `ε = σ = 1 / (j + 1)`, proving compactness of
displacements, layer plane orientations, layer bases, and reference lattices, and
invoking Theorems 1 and 2 on the resulting unit-gap vague limit.
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartVITransfer

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

/-! ## 1. Helper lemmas on convergent planar frames and rotations -/

/-- If `bk → b` and `ck → c` are convergent sequences of frames with `det2 b ≠ 0`, `det2 c ≠ 0`,
and `∀ k, Lattice2 (bk k) = Lattice2 (ck k)`, then `Lattice2 b = Lattice2 c`. -/
private lemma lattice2_eq_of_tendsto {bk ck : ℕ → Frame2} {b c : Frame2}
    (hb : LinearIndependent ℝ b) (hc : LinearIndependent ℝ c)
    (hbk : Tendsto bk atTop (𝓝 b)) (hck : Tendsto ck atTop (𝓝 c))
    (heq : ∀ k, Lattice2 (bk k) = Lattice2 (ck k)) :
    Lattice2 b = Lattice2 c := by
  have hsub : ∀ {fk gk : ℕ → Frame2} {f g : Frame2},
      LinearIndependent ℝ g →
      Tendsto fk atTop (𝓝 f) → Tendsto gk atTop (𝓝 g) →
      (∀ k, Lattice2 (fk k) ⊆ Lattice2 (gk k)) →
      Lattice2 f ⊆ Lattice2 g := by
    intro fk gk f g hg hfk hgk hinc
    have hgspec := PartIIHorizontal.dualBasis2_spec g hg
    have hdet_g : det2 g ≠ 0 := by
      intro h0
      have h1 : area2 g = 0 := by rw [area2, h0, abs_zero]
      have h2 : area2 (PartIIHorizontal.dualBasis2 g) = 0 := by rw [hgspec.2.2.1, h1, inv_zero]
      have h3 := PartIIIGeometry.exists_reduced_basis (PartIIHorizontal.dualBasis2 g) hgspec.1
      obtain ⟨R, hR⟩ := h3
      have hdet_sq : (area2 ![R.v, R.w]) ^ 2 = ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 - ⟪R.v, R.w⟫_ℝ ^ 2 := by
        rw [area2, sq_abs]
        simp [det2, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
      rw [hR, h2] at hdet_sq
      have : (3 / 4 : ℝ) * ‖R.v‖ ^ 4 ≤ 0 := by nlinarith [R.le_vw, R.inner_nonneg, R.inner_le_half, R.v_pos]
      have : 0 < ‖R.v‖ ^ 4 := pow_pos R.v_pos 4
      linarith
    have hcont_det : Continuous (fun u : Frame2 => det2 u) := by unfold det2; fun_prop
    have hdet_ev : ∀ᶠ k in atTop, det2 (gk k) ≠ 0 :=
      (hcont_det.continuousAt.tendsto.comp hgk).eventually_ne hdet_g
    have hcont_dual : ∀ j : Fin 2, ContinuousAt (fun u : Frame2 => PartIIHorizontal.dualBasis2 u j) g := by
      intro j
      have hne : det2 g ≠ 0 := hdet_g
      fin_cases j
      · change ContinuousAt (fun u : Frame2 => WithLp.toLp 2 ![u 1 1 / det2 u, -u 1 0 / det2 u]) g
        have hc0 : ContinuousAt (fun u : Frame2 => u 1 1 / det2 u) g :=
          (by fun_prop : Continuous (fun u : Frame2 => u 1 1)).continuousAt.div
            hcont_det.continuousAt hne
        have hc1 : ContinuousAt (fun u : Frame2 => -u 1 0 / det2 u) g :=
          (by fun_prop : Continuous (fun u : Frame2 => -u 1 0)).continuousAt.div
            hcont_det.continuousAt hne
        have hpi : ContinuousAt (fun u : Frame2 => ![u 1 1 / det2 u, -u 1 0 / det2 u]) g := by
          rw [continuousAt_pi]; intro i; fin_cases i <;> [exact hc0; exact hc1]
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp hpi
      · change ContinuousAt (fun u : Frame2 => WithLp.toLp 2 ![-u 0 1 / det2 u, u 0 0 / det2 u]) g
        have hc0 : ContinuousAt (fun u : Frame2 => -u 0 1 / det2 u) g :=
          (by fun_prop : Continuous (fun u : Frame2 => -u 0 1)).continuousAt.div
            hcont_det.continuousAt hne
        have hc1 : ContinuousAt (fun u : Frame2 => u 0 0 / det2 u) g :=
          (by fun_prop : Continuous (fun u : Frame2 => u 0 0)).continuousAt.div
            hcont_det.continuousAt hne
        have hpi : ContinuousAt (fun u : Frame2 => ![-u 0 1 / det2 u, u 0 0 / det2 u]) g := by
          rw [continuousAt_pi]; intro i; fin_cases i <;> [exact hc0; exact hc1]
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp hpi
    -- Show each `f i ∈ Lattice2 g`!
    have hmem_gen : ∀ i : Fin 2, f i ∈ Lattice2 g := by
      intro i
      -- For each `k`, `fk k i = shift2 (gk k) (m k)` so `⟪dualBasis2 (gk k) j, fk k i⟫ = m k j` (an integer!)
      have hint_j : ∀ j : Fin 2, ∃ m : ℤ, ⟪PartIIHorizontal.dualBasis2 g j, f i⟫_ℝ = (m : ℝ) := by
        intro j
        have htend : Tendsto (fun k => ⟪PartIIHorizontal.dualBasis2 (gk k) j, fk k i⟫_ℝ) atTop
            (𝓝 ⟪PartIIHorizontal.dualBasis2 g j, f i⟫_ℝ) :=
          ((hcont_dual j).tendsto.comp hgk).inner (((continuous_apply i).continuousAt.tendsto).comp hfk)
        have hisInt : ∀ᶠ k in atTop, ∃ m : ℤ, ⟪PartIIHorizontal.dualBasis2 (gk k) j, fk k i⟫_ℝ = (m : ℝ) := by
          filter_upwards [hdet_ev] with k hdk
          have hmem_k : fk k i ∈ Lattice2 (gk k) := hinc k (by
            fin_cases i
            · exact ⟨![1, 0], by simp [shift2]⟩
            · exact ⟨![0, 1], by simp [shift2]⟩)
          obtain ⟨m, hm⟩ := hmem_k
          refine ⟨m j, ?_⟩
          rw [← hm]
          have hgk_indep : LinearIndependent ℝ (gk k) := by
            rw [Fintype.linearIndependent_iff]; intro a ha r
            have h0 := congrArg (fun v : E2 => v 0) ha
            have h1 := congrArg (fun v : E2 => v 1) ha
            simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
            have ha0 : a 0 * det2 (gk k) = 0 := by dsimp [det2]; linear_combination gk k 1 1 * h0 - gk k 1 0 * h1
            have ha1 : a 1 * det2 (gk k) = 0 := by dsimp [det2]; linear_combination -gk k 0 1 * h0 + gk k 0 0 * h1
            fin_cases r
            · exact (mul_eq_zero.mp ha0).resolve_right hdk
            · exact (mul_eq_zero.mp ha1).resolve_right hdk
          have hsp := PartIIHorizontal.dualBasis2_spec (gk k) hgk_indep
          simp only [shift2, inner_add_right, inner_smul_right, hsp.2.2.2]
          fin_cases j <;> simp
        -- A limit of integers in `ℝ` is an integer (`round` is eventually equal to it)!
        let m₀ : ℤ := round ⟪PartIIHorizontal.dualBasis2 g j, f i⟫_ℝ
        refine ⟨m₀, ?_⟩
        have hclose := Metric.tendsto_nhds.mp htend (1 / 4) (by norm_num)
        have hev : ∀ᶠ k in atTop, ⟪PartIIHorizontal.dualBasis2 (gk k) j, fk k i⟫_ℝ = (m₀ : ℝ) := by
          filter_upwards [hisInt, hclose] with k ⟨m_k, hm_k⟩ hdist
          rw [hm_k, Real.dist_eq] at hdist
          have hr : |⟪PartIIHorizontal.dualBasis2 g j, f i⟫_ℝ - (m₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
          have hdiff : |(m_k : ℝ) - (m₀ : ℝ)| < 1 := by
            have := abs_add_le ((m_k : ℝ) - ⟪PartIIHorizontal.dualBasis2 g j, f i⟫_ℝ)
              (⟪PartIIHorizontal.dualBasis2 g j, f i⟫_ℝ - (m₀ : ℝ))
            simp only [sub_add_sub_cancel] at this; linarith
          have hdiff_i : |m_k - m₀| < 1 := by exact_mod_cast hdiff
          have hm_k_eq : m_k = m₀ := by
            have := Int.abs_lt_one_iff.mp hdiff_i; omega
          rw [hm_k, hm_k_eq]
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      obtain ⟨m0, hm0⟩ := hint_j 0
      obtain ⟨m1, hm1⟩ := hint_j 1
      refine ⟨![m0, m1], ?_⟩
      -- Show `shift2 g ![m0, m1] = f i` via biorthogonality with `dualBasis2 g`!
      set d := shift2 g ![m0, m1] - f i
      have hd0 : ⟪PartIIHorizontal.dualBasis2 g 0, d⟫_ℝ = 0 := by
        dsimp [d]; rw [inner_sub_right, hm0]
        simp [shift2, inner_add_right, inner_smul_right, hgspec.2.2.2]
      have hd1 : ⟪PartIIHorizontal.dualBasis2 g 1, d⟫_ℝ = 0 := by
        dsimp [d]; rw [inner_sub_right, hm1]
        simp [shift2, inner_add_right, inner_smul_right, hgspec.2.2.2]
      have hdet_dual : det2 (PartIIHorizontal.dualBasis2 g) ≠ 0 := by
        have hpos : 0 < area2 (PartIIHorizontal.dualBasis2 g) := by
          rw [hgspec.2.2.1]; exact inv_pos.mpr (abs_pos.mpr hdet_g)
        exact abs_pos.mp hpos
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at hd0 hd1
      have h0 : d 0 * det2 (PartIIHorizontal.dualBasis2 g) = 0 := by
        dsimp [det2]; linear_combination PartIIHorizontal.dualBasis2 g 1 1 * hd0 - PartIIHorizontal.dualBasis2 g 0 1 * hd1
      have h1 : d 1 * det2 (PartIIHorizontal.dualBasis2 g) = 0 := by
        dsimp [det2]; linear_combination -PartIIHorizontal.dualBasis2 g 1 0 * hd0 + PartIIHorizontal.dualBasis2 g 0 0 * hd1
      exact sub_eq_zero.mp (by
        ext r; fin_cases r
        · exact (mul_eq_zero.mp h0).resolve_right hdet_dual
        · exact (mul_eq_zero.mp h1).resolve_right hdet_dual)
    rintro _ ⟨n, rfl⟩
    obtain ⟨m0, hm0⟩ := hmem_gen 0
    obtain ⟨m1, hm1⟩ := hmem_gen 1
    refine ⟨![n 0 * m0 0 + n 1 * m1 0, n 0 * m0 1 + n 1 * m1 1], ?_⟩
    simp only [shift2, ← hm0, ← hm1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_add, Int.cast_mul, add_smul, mul_smul, smul_add]
    abel
  exact Set.Subset.antisymm
    (hsub hc hbk hck fun k => (heq k).subset)
    (hsub hb hck hbk fun k => (heq k).symm.subset)

/-- Compactness of `SO(2)`: every sequence of angles `θ : ℕ → ℝ` has a subsequence along which
`rot2 (θ (σ k))` converges pointwise to `rot2 θ_*`. -/
private lemma rot2_subseq_compact (θ : ℕ → ℝ) :
    ∃ (σ : ℕ → ℕ) (θ0 : ℝ), StrictMono σ ∧
      ∀ x : E2, Tendsto (fun k => rot2 (θ (σ k)) x) atTop (𝓝 (rot2 θ0 x)) := by
  let cs : ℕ → ℝ × ℝ := fun k => (Real.cos (θ k), Real.sin (θ k))
  have hmem : ∀ k, cs k ∈ Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℝ) 1 := fun k =>
    ⟨by simpa [Metric.mem_closedBall, Real.dist_eq] using Real.abs_cos_le_one (θ k),
     by simpa [Metric.mem_closedBall, Real.dist_eq] using Real.abs_sin_le_one (θ k)⟩
  obtain ⟨⟨c, s⟩, _, σ, hσ_mono, hσ_tend⟩ :=
    ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : ℝ) 1)).tendsto_subseq hmem
  have hc : Tendsto (fun k => Real.cos (θ (σ k))) atTop (𝓝 c) :=
    continuous_fst.continuousAt.tendsto.comp hσ_tend
  have hs : Tendsto (fun k => Real.sin (θ (σ k))) atTop (𝓝 s) :=
    continuous_snd.continuousAt.tendsto.comp hσ_tend
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    have h1 := (hc.pow 2).add (hs.pow 2)
    have h2 : (fun k => Real.cos (θ (σ k)) ^ 2 + Real.sin (θ (σ k)) ^ 2) = fun _ => (1 : ℝ) :=
      funext fun k => Real.cos_sq_add_sin_sq _
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Find `θ0` with `cos θ0 = c` and `sin θ0 = s` via `Complex.arg ⟨c, s⟩`!
  let z : ℂ := ⟨c, s⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← sq, hcs_sq]
  let θ0 : ℝ := Complex.arg z
  have hcos_star : Real.cos θ0 = c := by
    have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
    rw [hz_norm, div_one] at h; exact h
  have hsin_star : Real.sin θ0 = s := by
    have h := Complex.sin_arg z
    rw [hz_norm, div_one] at h; exact h
  refine ⟨σ, θ0, hσ_mono, fun x => ?_⟩
  have hcoord : ∀ i : Fin 2, Tendsto (fun k => (rot2 (θ (σ k)) x) i) atTop (𝓝 ((rot2 θ0 x) i)) := by
    intro i; fin_cases i
    · simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, hcos_star, hsin_star]
      exact (hc.mul_const (x 0)).sub (hs.mul_const (x 1))
    · simp only [rot2, rot2Map, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one, hcos_star, hsin_star]
      exact (hs.mul_const (x 0)).add (hc.mul_const (x 1))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hcoord)

set_option maxHeartbeats 600000 in
/-- Proof of **Theorem 3** from `Input_G`, Theorem 1 (`PartVSlots.theorem_1_proof`),
and Theorem 2 (`PartIIRecovery.theorem_2_part1_proof`). -/
theorem theorem_3_proof
    (hG : Input_G) (hY : Input_Y) (hJ : Input_J) (hK : Input_K) (hH : Input_H) :
    ∃ ε σ a₀ : ℝ, 0 < ε ∧ 0 < σ ∧ 0 < a₀ ∧
      ∀ X₀ X : Config, X₀.HalfDensity →
        (PerturbedRotatedCopies X₀ σ ε ∨ AllShortReciprocal X₀ σ ε) →
        X₀.Displaced X ε →
        ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison X a := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ_le1 : ∀ n, δ n ≤ 1 := fun n => by
    dsimp [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δ, one_div] using h1
  let C : ℕ → Set Config := fun n =>
    { X : Config | ∃ X₀ : Config, X₀.HalfDensity ∧
      (PerturbedRotatedCopies X₀ (δ n) (δ n) ∨ AllShortReciprocal X₀ (δ n) (δ n)) ∧
      X₀.Displaced X (δ n) }
  have hA : ∀ n, ∀ X ∈ C n, X.HalfDensity := by
    rintro n X ⟨X₀, h0, _, hdisp⟩
    exact VagueCompact.halfDensity_of_displaced h0 hdisp (hδ_pos n).le
  have hB : GapLimits C := by
    intro m X t Y hm_inf hXC hV hYb hYg
    choose X₀ hX₀_hd hX₀_alt hX₀_disp using hXC
    have hδm_tend : Tendsto (fun j => δ (m j)) atTop (𝓝 0) := hδ_tend.comp hm_inf
    have hV0 : Config.Vague (fun j => (X₀ j).translate (t j)) Y :=
      VagueCompact.vague_displaced hV hδm_tend fun j => VagueCompact.displaced_translate (hX₀_disp j) (t j)
    -- Pigeonhole on the two alternatives `PerturbedRotatedCopies` vs `AllShortReciprocal`!
    have hpig : (∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
          ∀ k, PerturbedRotatedCopies (X₀ (φ₁ k)) (δ (m (φ₁ k))) (δ (m (φ₁ k)))) ∨
        (∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
          ∀ k, AllShortReciprocal (X₀ (φ₁ k)) (δ (m (φ₁ k))) (δ (m (φ₁ k)))) := by
      by_cases hinf1 : ∀ N : ℕ, ∃ j ≥ N, PerturbedRotatedCopies (X₀ j) (δ (m j)) (δ (m j))
      · let φ₁ : ℕ → ℕ := Nat.rec (hinf1 0).choose fun _ prev => (hinf1 (prev + 1)).choose
        have hmono : StrictMono φ₁ := strictMono_nat_of_lt_succ fun n => by
          change φ₁ n < (hinf1 (φ₁ n + 1)).choose
          have := (hinf1 (φ₁ n + 1)).choose_spec.1; omega
        refine Or.inl ⟨φ₁, hmono, fun k => ?_⟩
        cases k with
        | zero => exact (hinf1 0).choose_spec.2
        | succ n => exact (hinf1 (φ₁ n + 1)).choose_spec.2
      · push Not at hinf1
        obtain ⟨N, hN⟩ := hinf1
        refine Or.inr ⟨fun k => k + N, fun a b hab => Nat.add_lt_add_right hab N, fun k => ?_⟩
        exact (hX₀_alt (k + N)).resolve_left (hN (k + N) (Nat.le_add_left N k))
    -- Shared reduction helper: given a strictly increasing subsequence `φ₁` and decompositions `D k`
    -- of `X₀ (φ₁ k)` with `area2 ≤ 2 + δ (m (φ₁ k))`, align orientations and extract a limiting
    -- decomposition `D_Y'` of `Y' = mapIsom Y O_lim.symm`!
    have hExtract : ∀ (φ₁ : ℕ → ℕ) (hφ₁ : StrictMono φ₁)
        (D : ∀ k, PlanarLayerDecomp (X₀ (φ₁ k)))
        (harea_k : ∀ k l, area2 ((D k).basis l) ≤ 2 + δ (m (φ₁ k))),
        ∃ (ψ : ℕ → ℕ) (O_lim : E4 ≃ₗᵢ[ℝ] E4) (D_Y' : PlanarLayerDecomp (VagueCompact.mapIsom Y O_lim.symm)),
          StrictMono ψ ∧
          (∀ l : D_Y'.Layer, area2 (D_Y'.basis l) ≤ 2) ∧
          (∀ l : D_Y'.Layer,
            ∃ (N₀ : ℕ) (lk : ∀ k, (D (ψ (k + N₀))).Layer) (bk : ℕ → Frame2),
              (∀ k, Lattice2 (bk k) = Lattice2 ((D (ψ (k + N₀))).basis (lk k))) ∧
              Tendsto bk atTop (𝓝 (D_Y'.basis l))) := by
      intro φ₁ hφ₁ D harea_k
      obtain ⟨φ₂, O_lim, hφ₂_mono, hO_tend⟩ := VagueCompact.orthogonal_subseq_compact (fun k => (D k).orient)
      let Z : ℕ → Config := fun k =>
        VagueCompact.mapIsom ((X₀ (φ₁ (φ₂ k))).translate (t (φ₁ (φ₂ k)))) (D (φ₂ k)).orient.symm
      let Y' : Config := VagueCompact.mapIsom Y O_lim.symm
      have hV1 : Config.Vague (fun k => (X₀ (φ₁ (φ₂ k))).translate (t (φ₁ (φ₂ k)))) Y := by
        intro f hf hfc; exact (hV0 f hf hfc).comp (hφ₁.comp hφ₂_mono).tendsto_atTop
      have hVZ : Config.Vague Z Y' := VagueCompact.vague_mapIsom_tendsto hV1 hO_tend
      let DZ : ∀ k, PlanarLayerDecomp (Z k) := fun k =>
        { orient := LinearIsometryEquiv.refl ℝ E4
          Layer := (D (φ₂ k)).Layer
          transverse := fun l => (D (φ₂ k)).transverse l + projT ((D (φ₂ k)).orient.symm (t (φ₁ (φ₂ k))))
          offset := fun l => (D (φ₂ k)).offset l + projH ((D (φ₂ k)).orient.symm (t (φ₁ (φ₂ k))))
          basis := (D (φ₂ k)).basis
          indep := (D (φ₂ k)).indep
          label := (D (φ₂ k)).label
          sites := fun l n => by
            change (D (φ₂ k)).orient.symm ((X₀ (φ₁ (φ₂ k))).pos ((D (φ₂ k)).label (l, n)) + t (φ₁ (φ₂ k))) = _
            rw [map_add, (D (φ₂ k)).sites l n, LinearIsometryEquiv.symm_apply_apply]
            ext i; fin_cases i <;> simp [embed4, projH, projT] <;> ring }
      -- Build uniform integer window bound `C_win : ℕ → ℕ` from `vague_window_bound hVZ`!
      have hwin_ex : ∀ R : ℕ, ∃ C_R : ℕ, ∀ k, ((Z k).window (R : ℝ)).card ≤ C_R := by
        intro R
        obtain ⟨C₀, _, hC₀⟩ := VagueCompact.vague_window_bound hVZ (R : ℝ)
        obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hC₀
        let initMax : ℕ := ((Finset.range K₀).image fun k => ((Z k).window (R : ℝ)).card).sup id
        refine ⟨max initMax (Nat.ceil C₀), fun k => ?_⟩
        by_cases hk : k < K₀
        · refine le_trans ?_ (le_max_left _ _)
          have hmem : ((Z k).window (R : ℝ)).card ∈ (Finset.range K₀).image fun j => ((Z j).window (R : ℝ)).card :=
            Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
          exact Finset.le_sup (f := id) hmem
        · push Not at hk
          refine le_trans ?_ (le_max_right _ _)
          have hlt : (((Z k).window (R : ℝ)).card : ℝ) ≤ (Nat.ceil C₀ : ℝ) :=
            le_trans (hK₀ k hk).le (Nat.le_ceil C₀)
          exact_mod_cast hlt
      choose C_win hC_win using hwin_ex
      have harea3 : ∀ k l, area2 ((DZ k).basis l) ≤ 3 := fun k l => by
        dsimp [DZ]; linarith [harea_k (φ₂ k) l, hδ_le1 (m (φ₁ (φ₂ k)))]
      obtain ⟨φ₃, Y_lim, D_lim, hφ₃_mono, _, hVZ_lim, hlayer_conv⟩ :=
        LayerCompact.exists_layer_subseq_limit Z DZ (fun _ => rfl) harea3 C_win hC_win
      have hVZ_sub : Config.Vague (fun k => Z (φ₃ k)) Y' := by
        intro f hf hfc; exact (hVZ f hf hfc).comp hφ₃_mono.tendsto_atTop
      obtain ⟨eY, heY⟩ := VagueCompact.vague_unique_equiv hVZ_lim hVZ_sub
      let D_Y' : PlanarLayerDecomp Y' :=
        { orient := D_lim.orient
          Layer := D_lim.Layer
          transverse := D_lim.transverse
          offset := D_lim.offset
          basis := D_lim.basis
          indep := D_lim.indep
          label := D_lim.label.trans eY
          sites := fun l n => by
            change Y'.pos (eY (D_lim.label (l, n))) = _
            rw [← heY, D_lim.sites l n] }
      refine ⟨φ₂ ∘ φ₃, O_lim, D_Y', hφ₂_mono.comp hφ₃_mono, ?_, ?_⟩
      · intro l
        obtain ⟨N₀, lk, bk, _, _, harea_bk, _, _, _, hbk_tend⟩ := hlayer_conv l
        have hcont_area : Continuous (fun u : Frame2 => area2 u) := by unfold area2 det2; fun_prop
        have hlim_a : Tendsto (fun k => area2 (bk k)) atTop (𝓝 (area2 (D_Y'.basis l))) :=
          hcont_area.continuousAt.tendsto.comp hbk_tend
        have hlim_2 : Tendsto (fun k => (2 : ℝ) + δ (m (φ₁ (φ₂ (φ₃ (k + N₀)))))) atTop (𝓝 2) := by
          have h1 := hδm_tend.comp ((hφ₁.comp (hφ₂_mono.comp hφ₃_mono)).comp
            (fun a b hab => Nat.add_lt_add_right hab N₀ : StrictMono (· + N₀))).tendsto_atTop
          simpa using tendsto_const_nhds.add h1
        exact le_of_tendsto_of_tendsto hlim_a hlim_2 (Filter.Eventually.of_forall fun k => by
          dsimp only; rw [harea_bk k]; exact harea_k (φ₂ (φ₃ (k + N₀))) (lk k))
      · intro l
        obtain ⟨N₀, lk, bk, _, hlat_bk, _, _, _, _, hbk_tend⟩ := hlayer_conv l
        exact ⟨N₀, lk, bk, hlat_bk, hbk_tend⟩
    -- Now dispatch the two alternatives!
    rcases hpig with ⟨φ₁, hφ₁, hPert⟩ | ⟨φ₁, hφ₁, hShort⟩
    · -- Alternative 1: `PerturbedRotatedCopies` -> `RotatedCopies Y' 2` -> Theorem 1 (`theorem_1_proof`)!
      choose D b₀ hb₀ harea_k hrot_k using hPert
      obtain ⟨ψ, O_lim, D_Y', hψ_mono, harea_Y', hconv⟩ := hExtract φ₁ hφ₁ D harea_k
      let Y' := VagueCompact.mapIsom Y O_lim.symm
      have hY'b : Y'.TranslationBounded := VagueCompact.mapIsom_translationBounded Y O_lim.symm hYb
      have hY'g : Y'.UnitGap := VagueCompact.mapIsom_unitGap Y O_lim.symm hYg
      have ⟨s₀⟩ := VagueCompact.nonempty_of_unit_gap hY'g
      let l₀ : D_Y'.Layer := (D_Y'.label.symm s₀).1
      -- Build the reference limit lattice `b_* := D_Y'.basis l₀` (area ≤ 2, linearly independent)!
      -- Wait: every layer `l` is related to `l₀` via `(T_l ∘ rot2 θ_l) ∘ (T_{l₀} ∘ rot2 θ_{l₀})⁻¹`,
      -- whose limit is `rot2 (θ_l - θ_{l₀})`! So we don't even need a separate `b_*` — `b_* := D_Y'.basis l₀` WORKS DIRECTLY!!
      have hY'_rot : RotatedCopies Y' 2 := by
        refine ⟨D_Y', D_Y'.basis l₀, D_Y'.indep l₀, harea_Y' l₀, fun l => ?_⟩
        obtain ⟨N₀, lk0, bk0, hlat0, hbk0_tend⟩ := hconv l₀
        obtain ⟨N₁, lk1, bk1, hlat1, hbk1_tend⟩ := hconv l
        let N : ℕ := max N₀ N₁
        let kk : ℕ → ℕ := fun k => ψ (k + N)
        have hkk_mono : StrictMono kk := hψ_mono.comp fun a b hab => by omega
        -- At index `k + N`, unpack `θ0, T0` (for `l₀`) and `θ1, T1` (for `l`)!
        let k0 (k : ℕ) : ℕ := k + (N - N₀)
        let k1 (k : ℕ) : ℕ := k + (N - N₁)
        have hk0_eq : ∀ k, k0 k + N₀ = k + N := fun k => by dsimp [k0, N]; omega
        have hk1_eq : ∀ k, k1 k + N₁ = k + N := fun k => by dsimp [k1, N]; omega
        choose θ0 T0 hT0 hlat_T0 using fun k => hrot_k (ψ (k0 k + N₀)) (lk0 (k0 k))
        choose θ1 T1 hT1 hlat_T1 using fun k => hrot_k (ψ (k1 k + N₁)) (lk1 (k1 k))
        -- Pass to a subsequence `σ` where `rot2 (θ1 (σ k) - θ0 (σ k)) → rot2 θstar`!
        obtain ⟨σ, θstar, hσ_mono, hrot_tend⟩ := rot2_subseq_compact (fun k => θ1 k - θ0 k)
        refine ⟨θstar, ?_⟩
        -- For large `k`, `T0 k` is invertible (`‖T0 k - id‖ ≤ δ_k < 1/2`), and
        -- `ck k := fun i => T1 (σ k) (rot2 (θ1 (σ k) - θ0 (σ k)) ((T0 (σ k))⁻¹ (bk0 (k0 (σ k)) i)))`
        -- generates `Lattice2 (bk1 (k1 (σ k)))` AND converges to `fun i => rot2 θ_* (D_Y'.basis l₀ i)`!
        have hδ_sub : Tendsto (fun k => δ (m (φ₁ (ψ (k0 (σ k) + N₀))))) atTop (𝓝 0) := by
          have hmono : StrictMono (fun k => φ₁ (ψ (k0 (σ k) + N₀))) :=
            hφ₁.comp (hψ_mono.comp (fun a b hab => by have := hσ_mono hab; dsimp [k0]; omega))
          exact hδm_tend.comp hmono.tendsto_atTop
        have hδ_lt : ∀ᶠ k in atTop, δ (m (φ₁ (ψ (k0 (σ k) + N₀)))) < 1 / 2 :=
          hδ_sub.eventually_lt tendsto_const_nhds (by norm_num)
        obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hδ_lt
        let shiftK : ℕ → ℕ := fun k => k + K₀
        have hshiftK_mono : StrictMono shiftK := fun a b hab => by dsimp [shiftK]; omega
        -- Invert `T0` for `k ≥ K₀`: `‖(T0 - id) x‖ ≤ (1/2) ‖x‖` implies `‖T0 x‖ ≥ (1/2) ‖x‖`!
        have hT0_inv : ∀ k : ℕ, ∃ S : E2 ≃L[ℝ] E2,
            (∀ x, S.symm x = T0 (σ (shiftK k)) x) ∧
            ∀ x, ‖S x - x‖ ≤ 2 * δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀)))) * ‖x‖ := by
          intro k
          set j := σ (shiftK k)
          set εk := δ (m (φ₁ (ψ (k0 j + N₀))))
          have hε_lt : εk < 1 / 2 := hK₀ (shiftK k) (Nat.le_add_left K₀ k)
          have hT0_bd : ∀ x : E2, ‖T0 j x - x‖ ≤ εk * ‖x‖ := fun x => by
            have := ContinuousLinearMap.le_opNorm (T0 j - ContinuousLinearMap.id ℝ E2) x
            exact le_trans this (mul_le_mul_of_nonneg_right (hT0 j) (norm_nonneg x))
          have hlow : ∀ x : E2, (1 / 2) * ‖x‖ ≤ ‖T0 j x‖ := fun x => by
            have h1 := hT0_bd x
            have h2 := norm_add_le (x - T0 j x) (T0 j x)
            rw [sub_add_cancel, norm_sub_rev] at h2
            nlinarith [h1, h2, hε_lt, norm_nonneg x]
          have hinj : Function.Injective (T0 j) := fun x y hxy => by
            have h0 : ‖T0 j (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
            have hle := hlow (x - y); rw [h0] at hle
            exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))
          have hsurj : Function.Surjective (T0 j).toLinearMap :=
            LinearMap.injective_iff_surjective.mp hinj
          let eT : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofBijective (T0 j).toLinearMap ⟨hinj, hsurj⟩
          let S : E2 ≃L[ℝ] E2 := eT.symm.toContinuousLinearEquiv
          refine ⟨S, fun x => rfl, fun x => ?_⟩
          have hSx : T0 j (S x) = x := eT.apply_symm_apply x
          have hnorm_S : ‖S x‖ ≤ 2 * ‖x‖ := by
            have := hlow (S x); rw [hSx] at this; linarith
          have hdiff : ‖S x - x‖ = ‖T0 j (S x) - S x‖ := by rw [hSx, norm_sub_rev]
          rw [hdiff]
          exact le_trans (hT0_bd (S x)) (by nlinarith [hnorm_S, hδ_pos (m (φ₁ (ψ (k0 j + N₀))))])
        choose S0 hS0_symm hS0_bd using hT0_inv
        let ck : ℕ → Frame2 := fun k i =>
          T1 (σ (shiftK k)) (rot2 (θ1 (σ (shiftK k)) - θ0 (σ (shiftK k))) (S0 k (bk0 (k0 (σ (shiftK k))) i)))
        let fk : ℕ → Frame2 := fun k => bk1 (k1 (σ (shiftK k)))
        let c_lim : Frame2 := fun i => rot2 θstar (D_Y'.basis l₀ i)
        have hck_lat : ∀ k, Lattice2 (fk k) = Lattice2 (ck k) := by
          intro k
          set j := σ (shiftK k)
          have hidx_eq : ψ (k1 j + N₁) = ψ (k0 j + N₀) := by rw [hk1_eq j, hk0_eq j]
          -- `Lattice2 (fk k) = (T1 j ∘ rot2 (θ1 j)) '' Lattice2 (b₀ (ψ (k1 j + N₁)))`
          -- and `Lattice2 (bk0 (k0 j)) = (T0 j ∘ rot2 (θ0 j)) '' Lattice2 (b₀ (ψ (k0 j + N₀)))`!
          have h0_lat : Lattice2 (bk0 (k0 j)) = (fun x => T0 j (rot2 (θ0 j) x)) '' Lattice2 (b₀ (ψ (k0 j + N₀))) :=
            (hlat0 (k0 j)).trans (hlat_T0 j)
          have h1_lat : Lattice2 (fk k) = (fun x => T1 j (rot2 (θ1 j) x)) '' Lattice2 (b₀ (ψ (k0 j + N₀))) := by
            have h1 := (hlat1 (k1 j)).trans (hlat_T1 j)
            -- transport along `hidx_eq`!
            have h0_eq : Lattice2 (b₀ (ψ (k1 j + N₁))) = Lattice2 (b₀ (ψ (k0 j + N₀))) := by
              congr 2
            rwa [h0_eq] at h1
          have hrot_sub : ∀ α β (x : E2), rot2 (α - β) (rot2 β x) = rot2 α x := fun α β x => by
            have hcs := Real.cos_sq_add_sin_sq β
            ext r; fin_cases r <;> simp [rot2, rot2Map, Real.cos_sub, Real.sin_sub]
            · calc (Real.cos α * Real.cos β + Real.sin α * Real.sin β) * (Real.cos β * x 0 - Real.sin β * x 1) -
                    (Real.sin α * Real.cos β - Real.cos α * Real.sin β) * (Real.sin β * x 0 + Real.cos β * x 1)
                  = (Real.cos β ^ 2 + Real.sin β ^ 2) * (Real.cos α * x 0 - Real.sin α * x 1) := by ring
                _ = Real.cos α * x 0 - Real.sin α * x 1 := by rw [hcs, one_mul]
            · calc (Real.sin α * Real.cos β - Real.cos α * Real.sin β) * (Real.cos β * x 0 - Real.sin β * x 1) +
                    (Real.cos α * Real.cos β + Real.sin α * Real.sin β) * (Real.sin β * x 0 + Real.cos β * x 1)
                  = (Real.cos β ^ 2 + Real.sin β ^ 2) * (Real.sin α * x 0 + Real.cos α * x 1) := by ring
                _ = Real.sin α * x 0 + Real.cos α * x 1 := by rw [hcs, one_mul]
          have hck_img : Lattice2 (ck k) =
              (fun x => T1 j (rot2 (θ1 j - θ0 j) (S0 k x))) '' Lattice2 (bk0 (k0 j)) := by
            ext y; constructor
            · rintro ⟨n, rfl⟩
              refine ⟨shift2 (bk0 (k0 j)) n, ⟨n, rfl⟩, ?_⟩
              dsimp only [ck, shift2]; simp only [map_add, map_smul]; rfl
            · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
              refine ⟨n, ?_⟩
              dsimp only [ck, shift2]; simp only [map_add, map_smul]; rfl
          rw [h1_lat, hck_img, h0_lat]
          ext y; constructor
          · rintro ⟨u, hu, rfl⟩
            refine ⟨T0 j (rot2 (θ0 j) u), ⟨u, hu, rfl⟩, ?_⟩
            have hS : S0 k (T0 j (rot2 (θ0 j) u)) = rot2 (θ0 j) u := by
              rw [← hS0_symm k (rot2 (θ0 j) u)]; exact (S0 k).apply_symm_apply _
            dsimp only; rw [hS, hrot_sub]
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            refine ⟨u, hu, ?_⟩
            have hS : S0 k (T0 j (rot2 (θ0 j) u)) = rot2 (θ0 j) u := by
              rw [← hS0_symm k (rot2 (θ0 j) u)]; exact (S0 k).apply_symm_apply _
            dsimp only; rw [hS, hrot_sub]
        have hfk_tend : Tendsto fk atTop (𝓝 (D_Y'.basis l)) := by
          have hmono : StrictMono (fun k => k1 (σ (shiftK k))) := fun a b hab => by
            have := hσ_mono (hshiftK_mono hab); dsimp [k1]; omega
          exact hbk1_tend.comp hmono.tendsto_atTop
        have hck_tend : Tendsto ck atTop (𝓝 c_lim) := by
          rw [tendsto_pi_nhds]; intro i
          have hbk0_i : Tendsto (fun k => bk0 (k0 (σ (shiftK k))) i) atTop (𝓝 (D_Y'.basis l₀ i)) := by
            have hmono : StrictMono (fun k => k0 (σ (shiftK k))) := fun a b hab => by
              have := hσ_mono (hshiftK_mono hab); dsimp [k0]; omega
            exact ((continuous_apply i).continuousAt.tendsto.comp hbk0_tend).comp hmono.tendsto_atTop
          have hδ_k : Tendsto (fun k => δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀))))) atTop (𝓝 0) :=
            hδ_sub.comp hshiftK_mono.tendsto_atTop
          have hS0_i : Tendsto (fun k => S0 k (bk0 (k0 (σ (shiftK k))) i)) atTop (𝓝 (D_Y'.basis l₀ i)) := by
            rw [Metric.tendsto_nhds]; intro ε hε
            have h1 := Metric.tendsto_nhds.mp hbk0_i (ε / 2) (by linarith)
            have h2 := Metric.tendsto_nhds.mp hbk0_i 1 zero_lt_one
            have h3_t : Tendsto (fun k => (2 * (‖D_Y'.basis l₀ i‖ + 1)) *
                δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀))))) atTop (𝓝 0) := by
              simpa only [mul_zero] using hδ_k.const_mul (2 * (‖D_Y'.basis l₀ i‖ + 1))
            have h3 := h3_t.eventually_lt tendsto_const_nhds (by linarith : (0 : ℝ) < ε / 2)
            filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
            have hnorm : ‖bk0 (k0 (σ (shiftK k))) i‖ ≤ ‖D_Y'.basis l₀ i‖ + 1 := by
              rw [dist_eq_norm] at hk2
              have := norm_add_le (bk0 (k0 (σ (shiftK k))) i - D_Y'.basis l₀ i) (D_Y'.basis l₀ i)
              rw [sub_add_cancel] at this; linarith
            have hSbd := hS0_bd k (bk0 (k0 (σ (shiftK k))) i)
            have htri := dist_triangle (S0 k (bk0 (k0 (σ (shiftK k))) i))
              (bk0 (k0 (σ (shiftK k))) i) (D_Y'.basis l₀ i)
            rw [dist_eq_norm (S0 k (bk0 (k0 (σ (shiftK k))) i)) (bk0 (k0 (σ (shiftK k))) i)] at htri
            have hmul : 2 * δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀)))) * ‖bk0 (k0 (σ (shiftK k))) i‖ ≤
                2 * (‖D_Y'.basis l₀ i‖ + 1) * δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀)))) := by
              nlinarith [hnorm, hδ_pos (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀))))]
            linarith
          have hR_i : Tendsto (fun k => rot2 (θ1 (σ (shiftK k)) - θ0 (σ (shiftK k)))
              (S0 k (bk0 (k0 (σ (shiftK k))) i))) atTop (𝓝 (c_lim i)) := by
            rw [Metric.tendsto_nhds]; intro ε hε
            have h1 := Metric.tendsto_nhds.mp hS0_i (ε / 2) (by linarith)
            have h2 := Metric.tendsto_nhds.mp ((hrot_tend (D_Y'.basis l₀ i)).comp hshiftK_mono.tendsto_atTop)
              (ε / 2) (by linarith)
            filter_upwards [h1, h2] with k hk1 hk2
            have htri := dist_triangle
              (rot2 (θ1 (σ (shiftK k)) - θ0 (σ (shiftK k))) (S0 k (bk0 (k0 (σ (shiftK k))) i)))
              (rot2 (θ1 (σ (shiftK k)) - θ0 (σ (shiftK k))) (D_Y'.basis l₀ i)) (c_lim i)
            have hiso : dist (rot2 (θ1 (σ (shiftK k)) - θ0 (σ (shiftK k))) (S0 k (bk0 (k0 (σ (shiftK k))) i)))
                (rot2 (θ1 (σ (shiftK k)) - θ0 (σ (shiftK k))) (D_Y'.basis l₀ i)) =
                dist (S0 k (bk0 (k0 (σ (shiftK k))) i)) (D_Y'.basis l₀ i) :=
              (rot2 _).dist_map _ _
            have hk2' : dist (rot2 (θ1 (σ (shiftK k)) - θ0 (σ (shiftK k))) (D_Y'.basis l₀ i)) (c_lim i) < ε / 2 := hk2
            linarith
          -- Finally apply `T1 (σ (shiftK k))` which satisfies `‖T1 - id‖ ≤ δ_k → 0`!
          rw [Metric.tendsto_nhds]; intro ε hε
          have h1 := Metric.tendsto_nhds.mp hR_i (ε / 2) (by linarith)
          have h2 := Metric.tendsto_nhds.mp hR_i 1 zero_lt_one
          have h3_t : Tendsto (fun k => (‖c_lim i‖ + 1) *
              δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀))))) atTop (𝓝 0) := by
            simpa only [mul_zero] using hδ_k.const_mul (‖c_lim i‖ + 1)
          have h3 := h3_t.eventually_lt tendsto_const_nhds (by linarith : (0 : ℝ) < ε / 2)
          filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
          set v := rot2 (θ1 (σ (shiftK k)) - θ0 (σ (shiftK k))) (S0 k (bk0 (k0 (σ (shiftK k))) i))
          have hnorm_v : ‖v‖ ≤ ‖c_lim i‖ + 1 := by
            rw [dist_eq_norm] at hk2
            have := norm_add_le (v - c_lim i) (c_lim i); rw [sub_add_cancel] at this; linarith
          have hT1_bd : ‖T1 (σ (shiftK k)) v - v‖ ≤ δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀)))) * ‖v‖ := by
            have hidx_eq : ψ (k1 (σ (shiftK k)) + N₁) = ψ (k0 (σ (shiftK k)) + N₀) := by
              rw [hk1_eq, hk0_eq]
            have hop : ‖T1 (σ (shiftK k)) v - v‖ ≤ ‖T1 (σ (shiftK k)) - ContinuousLinearMap.id ℝ E2‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm (T1 (σ (shiftK k)) - ContinuousLinearMap.id ℝ E2) v
            have hT1' := hT1 (σ (shiftK k))
            rw [hidx_eq] at hT1'
            exact le_trans hop (mul_le_mul_of_nonneg_right hT1' (norm_nonneg v))
          have htri := dist_triangle (T1 (σ (shiftK k)) v) v (c_lim i)
          rw [dist_eq_norm (T1 (σ (shiftK k)) v) v] at htri
          have hmul : δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀)))) * ‖v‖ ≤
              (‖c_lim i‖ + 1) * δ (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀)))) := by
            nlinarith [hnorm_v, hδ_pos (m (φ₁ (ψ (k0 (σ (shiftK k)) + N₀))))]
          linarith
        have hc_indep : LinearIndependent ℝ c_lim :=
          (D_Y'.indep l₀).map' (rot2 θstar).toLinearMap (LinearMap.ker_eq_bot.mpr (rot2 θstar).injective)
        have hlat_eq := lattice2_eq_of_tendsto (D_Y'.indep l) hc_indep hfk_tend hck_tend hck_lat
        have hc_img : Lattice2 c_lim = (rot2 θstar) '' Lattice2 (D_Y'.basis l₀) := by
          ext y; constructor
          · rintro ⟨n, rfl⟩; exact ⟨shift2 (D_Y'.basis l₀) n, ⟨n, rfl⟩, by simp [c_lim, shift2]⟩
          · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, by simp [c_lim, shift2]⟩
        exact hlat_eq.trans hc_img
      exact (VagueCompact.mapIsom_rigid_iff Y O_lim.symm).mp
        (PartVSlots.theorem_1_proof hY hJ hK hH Y' hY'b hY'g hY'_rot)
    · -- Alternative 2: `AllShortReciprocal` -> `HasShortReciprocal D_Y' (1/√2)` -> Theorem 2 part 1!
      choose D harea_k hshort_k using hShort
      obtain ⟨ψ, O_lim, D_Y', hψ_mono, harea_Y', hconv⟩ := hExtract φ₁ hφ₁ D harea_k
      let Y' := VagueCompact.mapIsom Y O_lim.symm
      have hY'b : Y'.TranslationBounded := VagueCompact.mapIsom_translationBounded Y O_lim.symm hYb
      have hY'g : Y'.UnitGap := VagueCompact.mapIsom_unitGap Y O_lim.symm hYg
      have ⟨s₀⟩ := VagueCompact.nonempty_of_unit_gap hY'g
      let l₀ : D_Y'.Layer := (D_Y'.label.symm s₀).1
      obtain ⟨N₀, lk, bk, hlat_bk, hbk_tend⟩ := hconv l₀
      -- Extract a short nonzero reciprocal vector `a_* ∈ DualLattice2 (D_Y'.basis l₀)` of norm `≤ 1/√2`!
      have hshort_Y' : HasShortReciprocal D_Y' (1 / Real.sqrt 2) := by
        choose ak hak_mem hak_ne hak_norm using fun k => hshort_k (ψ (k + N₀)) (lk k)
        have hak_in_bk : ∀ k, ak k ∈ DualLattice2 (bk k) := fun k => by
          intro n
          have hmem : shift2 (bk k) n ∈ Lattice2 ((D (ψ (k + N₀))).basis (lk k)) := by
            rw [← hlat_bk k]; exact ⟨n, rfl⟩
          obtain ⟨m', hm'⟩ := hmem
          rw [← hm']; exact hak_mem k m'
        -- Each `ak k` lies in `closedBall (0 : E2) 2`, so pass to a convergent subsequence `ak (σ k) → a_*`!
        have hmem_ball : ∀ k, ak k ∈ Metric.closedBall (0 : E2) 2 := fun k => by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hrt : 1 / Real.sqrt 2 ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
          linarith [hak_norm k, hδ_le1 (m (φ₁ (ψ (k + N₀)))), hrt]
        obtain ⟨astar, _, σ, hσ_mono, ha_tend⟩ := (isCompact_closedBall (0 : E2) 2).tendsto_subseq hmem_ball
        have ha_norm : ‖astar‖ ≤ 1 / Real.sqrt 2 := by
          have h1 := continuous_norm.continuousAt.tendsto.comp ha_tend
          have h2 : Tendsto (fun k => 1 / Real.sqrt 2 + δ (m (φ₁ (ψ (σ k + N₀))))) atTop (𝓝 (1 / Real.sqrt 2)) := by
            have hmono : StrictMono (fun k => φ₁ (ψ (σ k + N₀))) :=
              hφ₁.comp (hψ_mono.comp (fun a b hab => by have := hσ_mono hab; omega))
            simpa using tendsto_const_nhds.add (hδm_tend.comp hmono.tendsto_atTop)
          exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun k => hak_norm (σ k))
        -- Show `astar ∈ DualLattice2 (D_Y'.basis l₀)` AND `astar ≠ 0`!
        have ha_mem : astar ∈ DualLattice2 (D_Y'.basis l₀) := by
          intro n
          have htend : Tendsto (fun k => ⟪ak (σ k), shift2 (bk (σ k)) n⟫_ℝ) atTop
              (𝓝 ⟪astar, shift2 (D_Y'.basis l₀) n⟫_ℝ) := by
            have hshift_tend : Tendsto (fun k => shift2 (bk (σ k)) n) atTop (𝓝 (shift2 (D_Y'.basis l₀) n)) := by
              have hcont : Continuous (fun u : Frame2 => shift2 u n) := by unfold shift2; fun_prop
              exact hcont.continuousAt.tendsto.comp (hbk_tend.comp hσ_mono.tendsto_atTop)
            exact ha_tend.inner hshift_tend
          let m₀ : ℤ := round ⟪astar, shift2 (D_Y'.basis l₀) n⟫_ℝ
          refine ⟨m₀, ?_⟩
          have hclose := Metric.tendsto_nhds.mp htend (1 / 4) (by norm_num)
          have hev : ∀ᶠ k in atTop, ⟪ak (σ k), shift2 (bk (σ k)) n⟫_ℝ = (m₀ : ℝ) := by
            filter_upwards [hclose] with k hdist
            obtain ⟨m_k, hm_k⟩ := hak_in_bk (σ k) n
            rw [hm_k, Real.dist_eq] at hdist
            have hr : |⟪astar, shift2 (D_Y'.basis l₀) n⟫_ℝ - (m₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
            have hdiff : |(m_k : ℝ) - (m₀ : ℝ)| < 1 := by
              have := abs_add_le ((m_k : ℝ) - ⟪astar, shift2 (D_Y'.basis l₀) n⟫_ℝ)
                (⟪astar, shift2 (D_Y'.basis l₀) n⟫_ℝ - (m₀ : ℝ))
              simp only [sub_add_sub_cancel] at this; linarith
            have hdiff_i : |m_k - m₀| < 1 := by exact_mod_cast hdiff
            have : m_k = m₀ := by have := Int.abs_lt_one_iff.mp hdiff_i; omega
            rw [hm_k, this]
          exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
        have ha_ne : astar ≠ 0 := by
          -- Every nonzero `ak k ∈ DualLattice2 (bk k)` has `‖ak k‖ * max ‖bk k 0‖ ‖bk k 1‖ ≥ 1`!
          have hlow : ∀ k, 1 ≤ ‖ak k‖ * max ‖bk k 0‖ ‖bk k 1‖ := fun k => by
            obtain ⟨m0, hm0⟩ := hak_in_bk k ![1, 0]
            obtain ⟨m1, hm1⟩ := hak_in_bk k ![0, 1]
            simp only [shift2, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero,
              one_smul, zero_smul, add_zero, zero_add] at hm0 hm1
            have hnotboth : m0 ≠ 0 ∨ m1 ≠ 0 := by
              by_contra hboth; push Not at hboth
              rw [hboth.1, Int.cast_zero] at hm0; rw [hboth.2, Int.cast_zero] at hm1
              have hdet_ne : det2 (bk k) ≠ 0 := by
                intro h0
                have hspan : ∀ i : Fin 2, ((D (ψ (k + N₀))).basis (lk k) i) ∈ Lattice2 (bk k) := fun i => by
                  rw [hlat_bk k]; fin_cases i
                  · exact ⟨![1, 0], by simp [shift2]⟩
                  · exact ⟨![0, 1], by simp [shift2]⟩
                obtain ⟨n0, hn0⟩ := hspan 0; obtain ⟨n1, hn1⟩ := hspan 1
                have hdet_D : det2 ((D (ψ (k + N₀))).basis (lk k)) =
                    ((n0 0 * n1 1 - n0 1 * n1 0 : ℤ) : ℝ) * det2 (bk k) := by
                  unfold det2; rw [← hn0, ← hn1]; simp [shift2]; push_cast; ring
                rw [h0, mul_zero] at hdet_D
                obtain ⟨R, hR⟩ := PartIIIGeometry.exists_reduced_basis _ ((D (ψ (k + N₀))).indep (lk k))
                have hsq : (area2 ![R.v, R.w]) ^ 2 = ‖R.v‖ ^ 2 * ‖R.w‖ ^ 2 - ⟪R.v, R.w⟫_ℝ ^ 2 := by
                  rw [area2, sq_abs]
                  simp [det2, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
                    dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
                rw [hR, area2, hdet_D, abs_zero] at hsq
                have : (3 / 4 : ℝ) * ‖R.v‖ ^ 4 ≤ 0 := by nlinarith [R.le_vw, R.inner_nonneg, R.inner_le_half, R.v_pos]
                have : 0 < ‖R.v‖ ^ 4 := pow_pos R.v_pos 4
                linarith
              simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at hm0 hm1
              have h0 : ak k 0 * det2 (bk k) = 0 := by dsimp [det2]; linear_combination bk k 1 1 * hm0 - bk k 0 1 * hm1
              have h1 : ak k 1 * det2 (bk k) = 0 := by dsimp [det2]; linear_combination -bk k 1 0 * hm0 + bk k 0 0 * hm1
              exact hak_ne k (by ext i; fin_cases i <;> [exact (mul_eq_zero.mp h0).resolve_right hdet_ne;
                exact (mul_eq_zero.mp h1).resolve_right hdet_ne])
            rcases hnotboth with hm0_ne | hm1_ne
            · have h1 : (1 : ℝ) ≤ |(m0 : ℝ)| := by exact_mod_cast Int.one_le_abs hm0_ne
              have h2 : |(m0 : ℝ)| ≤ ‖ak k‖ * ‖bk k 0‖ := by rw [← hm0]; exact abs_real_inner_le_norm _ _
              exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
            · have h1 : (1 : ℝ) ≤ |(m1 : ℝ)| := by exact_mod_cast Int.one_le_abs hm1_ne
              have h2 : |(m1 : ℝ)| ≤ ‖ak k‖ * ‖bk k 1‖ := by rw [← hm1]; exact abs_real_inner_le_norm _ _
              exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
          have hlim_prod : Tendsto (fun k => ‖ak (σ k)‖ * max ‖bk (σ k) 0‖ ‖bk (σ k) 1‖) atTop
              (𝓝 (‖astar‖ * max ‖D_Y'.basis l₀ 0‖ ‖D_Y'.basis l₀ 1‖)) := by
            have hb0 : Tendsto (fun k => ‖bk (σ k) 0‖) atTop (𝓝 ‖D_Y'.basis l₀ 0‖) :=
              (((continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hbk_tend).norm).comp hσ_mono.tendsto_atTop
            have hb1 : Tendsto (fun k => ‖bk (σ k) 1‖) atTop (𝓝 ‖D_Y'.basis l₀ 1‖) :=
              (((continuous_apply (1 : Fin 2)).continuousAt.tendsto.comp hbk_tend).norm).comp hσ_mono.tendsto_atTop
            exact (ha_tend.norm).mul (hb0.max hb1)
          have hge1 : 1 ≤ ‖astar‖ * max ‖D_Y'.basis l₀ 0‖ ‖D_Y'.basis l₀ 1‖ :=
            ge_of_tendsto hlim_prod (Filter.Eventually.of_forall fun k => hlow (σ k))
          intro h0; rw [h0, norm_zero, zero_mul] at hge1; norm_num at hge1
        exact ⟨l₀, astar, ha_mem, ha_ne, ha_norm⟩
      exact (VagueCompact.mapIsom_rigid_iff Y O_lim.symm).mp
        (PartIIRecovery.theorem_2_part1_proof hY hK hH Y' hY'b hY'g D_Y' harea_Y' hshort_Y')
  -- Apply `hG : Input_G` to `C`, obtaining `n₀` and `a₀ > 0`!
  obtain ⟨n₀, a₀, ha₀_pos, hcomp⟩ := hG C hA hB
  refine ⟨δ n₀, δ n₀, a₀, hδ_pos n₀, hδ_pos n₀, ha₀_pos, fun X₀ X h0 halt hdisp a ha_pos ha_le => ?_⟩
  exact hcomp n₀ le_rfl X ⟨X₀, h0, halt, hdisp⟩ a ha_pos ha_le

end RotationsPlanar.PartVITransfer
