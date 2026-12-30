-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Density

@[expose] public section
noncomputable section

namespace Layers.Extraction.LayerCompact
open D4GaussianOptimality FourierGaps Real MeasureTheory Filter
open scoped InnerProductSpace Matrix Topology ENNReal Classical

private lemma tendsto_sum_finset {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k => ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons x s hx ih =>
    simp_rw [Finset.sum_cons]
    exact (hf x (Finset.mem_cons_self x s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- General Cantor diagonalization on `ℕ`-indexed properties preserved under strictly increasing
subsequences. -/
theorem cantor_diagonal
    {P : ℕ → (ℕ → ℕ) → Prop}
    (hmono : ∀ j ψ τ, StrictMono τ → P j ψ → P j (ψ ∘ τ))
    (hstep : ∀ j ψ, StrictMono ψ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P j (ψ ∘ σ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P j (fun k => φ (k + (j + 1))) := by
  choose next hnext_mono hnext_P using fun (j : ℕ) (ψ : {f : ℕ → ℕ // StrictMono f}) =>
    hstep j ψ.1 ψ.2
  let seq : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec ⟨id, strictMono_id⟩ fun j prev =>
      ⟨prev.1 ∘ next j prev, prev.2.comp (hnext_mono j prev)⟩
  have hseq_succ : ∀ j, (seq (j + 1)).1 = (seq j).1 ∘ next j (seq j) := fun _ => rfl
  have hseq_P : ∀ j, P j (seq (j + 1)).1 := fun j => hnext_P j (seq j)
  -- For `m ≤ n`, `seq n` factors through `seq m` via a strictly increasing map `tail m n`!
  have hfactor : ∀ m n : ℕ, m ≤ n →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq n).1 = (seq m).1 ∘ τ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih
      refine ⟨τ ∘ next k (seq k), hτ_mono.comp (hnext_mono k (seq k)), ?_⟩
      rw [hseq_succ k, hτ_eq]; rfl
  let φ : ℕ → ℕ := fun n => (seq n).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (seq n).1 n < (seq (n + 1)).1 (n + 1)
    rw [hseq_succ n, Function.comp_apply]
    exact (seq n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) ((hnext_mono n (seq n)).id_le (n + 1)))
  refine ⟨φ, hφ_mono, fun j => ?_⟩
  -- For `k ≥ 0`, `φ (k + (j + 1)) = (seq (j + 1)).1 (τ_tail k)` for a strictly increasing `τ_tail`!
  choose τOf hτOf_mono hτOf_eq using fun k : ℕ => hfactor (j + 1) (k + (j + 1)) (Nat.le_add_left _ _)
  let τ : ℕ → ℕ := fun k => τOf k (k + (j + 1))
  have hτ_eq : (fun k => φ (k + (j + 1))) = (seq (j + 1)).1 ∘ τ := by
    funext k; change (seq (k + (j + 1))).1 (k + (j + 1)) = (seq (j + 1)).1 (τOf k (k + (j + 1)))
    rw [hτOf_eq k]; rfl
  have hτ_mono : StrictMono τ := by
    intro a b hab
    have hlt : φ (a + (j + 1)) < φ (b + (j + 1)) := hφ_mono (Nat.add_lt_add_right hab (j + 1))
    have ha := congrFun hτ_eq a
    have hb := congrFun hτ_eq b
    dsimp only [Function.comp_apply] at ha hb
    rw [ha, hb] at hlt
    exact (seq (j + 1)).2.lt_iff_lt.mp hlt
  rw [hτ_eq]
  exact hmono j (seq (j + 1)).1 τ hτ_mono (hseq_P j)

/-- Compact data for a single planar layer: `(transverse, recentered offset, reduced basis)`. -/
abbrev LayerTuple := E2 × E2 × Frame2

/-- Nearest lattice point to origin in a planar layer (with `orient = refl`). -/
private lemma exists_nearest_site_in_layer {X : Config} (D : PlanarLayerDecomp X)
    (hor : D.orient = LinearIsometryEquiv.refl ℝ E4) (l : D.Layer) :
    ∃ n₀ : Fin 2 → ℤ, ∀ n : Fin 2 → ℤ,
      ‖embed4 (D.offset l + shift2 (D.basis l) n₀) (D.transverse l)‖ ≤
        ‖embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l)‖ := by
  set r : ℝ := ‖embed4 (D.offset l + shift2 (D.basis l) 0) (D.transverse l)‖ + 1
  have hfin_n : {n : Fin 2 → ℤ | ‖embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l)‖ < r}.Finite := by
    have hinj : Function.Injective (fun n : Fin 2 → ℤ => D.label (l, n)) := fun a b h =>
      (Prod.mk.inj (D.label.injective h)).2
    refine (X.finite r).preimage hinj.injOn |>.subset fun n hn => ?_
    change ‖X.pos (D.label (l, n))‖ < r
    rw [D.sites l n, hor]; exact hn
  let S : Finset (Fin 2 → ℤ) := hfin_n.toFinset
  have h0S : (0 : Fin 2 → ℤ) ∈ S := (Set.Finite.mem_toFinset hfin_n).mpr (by dsimp [r]; linarith)
  obtain ⟨n₀, hn₀S, hmin⟩ := S.exists_min_image
    (fun n => ‖embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l)‖) ⟨0, h0S⟩
  refine ⟨n₀, fun n => ?_⟩
  by_cases hn : n ∈ S
  · exact hmin n hn
  · have hge : r ≤ ‖embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l)‖ :=
      le_of_not_gt fun h => hn ((Set.Finite.mem_toFinset hfin_n).mpr h)
    have h0 := hmin 0 h0S
    dsimp [r] at hge; linarith

/-- Lower bound on nonzero lattice vectors of a layer meeting `B_R` from a `B_{R+1}` window bound. -/
private lemma layer_period_min_of_window {X : Config} (D : PlanarLayerDecomp X)
    (hor : D.orient = LinearIsometryEquiv.refl ℝ E4) (l : D.Layer)
    {R : ℝ} {C : ℕ} (hwin : (X.window (R + 1)).card ≤ C)
    {n₀ : Fin 2 → ℤ}
    (hn₀ : ‖embed4 (D.offset l + shift2 (D.basis l) n₀) (D.transverse l)‖ < R) :
    ∀ m : Fin 2 → ℤ, m ≠ 0 → 1 / ((C : ℝ) + 1) ≤ ‖shift2 (D.basis l) m‖ := by
  intro m hm
  have hshift_ne : shift2 (D.basis l) m ≠ 0 := by
    intro h0
    have hli := Fintype.linearIndependent_iff.mp (D.indep l)
    have hlin : ∑ i : Fin 2, ((m i : ℝ)) • D.basis l i = 0 := by
      simpa [shift2, Fin.sum_univ_two] using h0
    apply hm; ext i; exact_mod_cast hli (fun j => (m j : ℝ)) hlin i
  by_contra hlt; push Not at hlt
  have hmul : ((C : ℝ) + 1) * ‖shift2 (D.basis l) m‖ < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (C : ℝ) + 1)).mp hlt
  let f : ℕ → X.Site := fun k => D.label (l, fun i => n₀ i + (k : ℤ) * m i)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have heq := (Prod.mk.inj (D.label.injective hab)).2
    have hdiff : (a : ℤ) • m = (b : ℤ) • m := by
      ext i; have hi := congrFun heq i; simp only [Pi.smul_apply, smul_eq_mul]; linarith
    have hm_i : ∃ i : Fin 2, m i ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    obtain ⟨i, hi⟩ := hm_i
    have := congrFun hdiff i; simp only [Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast mul_right_cancel₀ hi this
  have hcard : C + 1 ≤ (X.window (R + 1)).card := by
    rw [← Finset.card_range (C + 1)]
    refine Finset.card_le_card_of_injOn f (fun k hk => ?_) hf_inj.injOn
    rw [Finset.mem_coe, Config.mem_window, D.sites, hor]
    have hrew : embed4 (D.offset l + shift2 (D.basis l) (fun i => n₀ i + (k : ℤ) * m i)) (D.transverse l) =
        embed4 (D.offset l + shift2 (D.basis l) n₀) (D.transverse l) +
          (k : ℝ) • embed4 (shift2 (D.basis l) m) 0 := by
      ext j; fin_cases j <;> simp [embed4, shift2] <;> ring
    change ‖embed4 (D.offset l + shift2 (D.basis l) (fun i => n₀ i + (k : ℤ) * m i)) (D.transverse l)‖ < R + 1
    rw [hrew]
    have htri := norm_add_le (embed4 (D.offset l + shift2 (D.basis l) n₀) (D.transverse l))
      ((k : ℝ) • embed4 (shift2 (D.basis l) m) 0)
    have hkn : ‖(k : ℝ) • embed4 (shift2 (D.basis l) m) 0‖ = (k : ℝ) * ‖shift2 (D.basis l) m‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
      congr 1
      have hsq : ‖embed4 (shift2 (D.basis l) m) 0‖ ^ 2 = ‖shift2 (D.basis l) m‖ ^ 2 := by
        simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs]
      nlinarith [hsq, norm_nonneg (embed4 (shift2 (D.basis l) m) 0), norm_nonneg (shift2 (D.basis l) m)]
    have hk_lt : (k : ℝ) < (C : ℝ) + 1 := by exact_mod_cast Finset.mem_range.mp hk
    have hprod : (k : ℝ) * ‖shift2 (D.basis l) m‖ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk_lt.le (norm_nonneg _)) hmul
    linarith
  omega

/-- Uniform Cramer-box truncation of a planar lattice sum for a test function vanishing outside `B_M`. -/
private lemma cramer_box_cut {f : E4 → ℝ} {M_rad R_o M_b ha_lo : ℝ}
    (hM_nn : 0 ≤ M_rad) (hRo_nn : 0 ≤ R_o) (hMb_nn : 0 ≤ M_b) (ha_lo_pos : 0 < ha_lo)
    (hf0 : ∀ x : E4, M_rad ≤ ‖x‖ → f x = 0)
    (u : LayerTuple) (hu_o : ‖u.2.1‖ ≤ R_o) (hu_b0 : ‖u.2.2 0‖ ≤ M_b) (hu_b1 : ‖u.2.2 1‖ ≤ M_b)
    (hu_area : ha_lo ≤ area2 u.2.2) :
    let B_box : ℝ := (M_rad + R_o) * (2 * M_b) / ha_lo + 1
    let N_box : ℕ := Nat.ceil (max 0 B_box)
    let box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N_box : ℤ)) (N_box : ℤ)
    (∑' n : Fin 2 → ℤ, f (embed4 (u.2.1 + shift2 u.2.2 n) u.1)) =
      ∑ n ∈ box, f (embed4 (u.2.1 + shift2 u.2.2 n) u.1) := by
  intro B_box N_box box
  refine tsum_eq_sum fun n hn => hf0 _ ?_
  by_contra hlt; push Not at hlt
  apply hn; refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
  have hsq : ‖embed4 (u.2.1 + shift2 u.2.2 n) u.1‖ ^ 2 =
      ‖u.2.1 + shift2 u.2.2 n‖ ^ 2 + ‖u.1‖ ^ 2 := by
    simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
      Real.norm_eq_abs, sq_abs]; ring
  have h1 : ‖u.2.1 + shift2 u.2.2 n‖ < M_rad := by
    nlinarith [hsq, hlt, norm_nonneg (u.2.1 + shift2 u.2.2 n), norm_nonneg u.1,
      norm_nonneg (embed4 (u.2.1 + shift2 u.2.2 n) u.1)]
  have hshift_lt : ‖shift2 u.2.2 n‖ < M_rad + R_o := by
    have := norm_sub_le (u.2.1 + shift2 u.2.2 n) u.2.1
    simp only [add_sub_cancel_left] at this; linarith
  set v := shift2 u.2.2 n
  have h0 : (n 0 : ℝ) * u.2.2 0 0 + (n 1 : ℝ) * u.2.2 1 0 = v 0 := by simp [v, shift2]
  have h1' : (n 0 : ℝ) * u.2.2 0 1 + (n 1 : ℝ) * u.2.2 1 1 = v 1 := by simp [v, shift2]
  have hc0 : (n 0 : ℝ) * det2 u.2.2 = v 0 * u.2.2 1 1 - v 1 * u.2.2 1 0 := by
    dsimp [det2]; linear_combination u.2.2 1 1 * h0 - u.2.2 1 0 * h1'
  have hc1 : (n 1 : ℝ) * det2 u.2.2 = -(v 0 * u.2.2 0 1) + v 1 * u.2.2 0 0 := by
    dsimp [det2]; linear_combination -u.2.2 0 1 * h0 + u.2.2 0 0 * h1'
  have hle_B : |(n j : ℝ)| ≤ B_box := by
    dsimp [B_box]
    fin_cases j
    · simp only [Fin.zero_eta]
      have hcs : |v 0 * u.2.2 1 1 - v 1 * u.2.2 1 0| ≤ ‖v‖ * ‖u.2.2 1‖ := by
        have hsq' : (v 0 * u.2.2 1 1 - v 1 * u.2.2 1 0) ^ 2 ≤ (‖v‖ * ‖u.2.2 1‖) ^ 2 := by
          rw [mul_pow]; simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (v 0 * u.2.2 1 0 + v 1 * u.2.2 1 1)]
        rw [← sq_abs] at hsq'
        nlinarith [hsq', abs_nonneg (v 0 * u.2.2 1 1 - v 1 * u.2.2 1 0), mul_nonneg (norm_nonneg v) (norm_nonneg (u.2.2 1))]
      have hmul : |(n 0 : ℝ)| * ha_lo ≤ (M_rad + R_o) * (2 * M_b) := by
        have h1 := mul_le_mul_of_nonneg_left hu_area (abs_nonneg (n 0 : ℝ))
        rw [area2, ← abs_mul, hc0] at h1
        have h2 : ‖v‖ * ‖u.2.2 1‖ ≤ (M_rad + R_o) * (2 * M_b) :=
          mul_le_mul hshift_lt.le (by linarith) (norm_nonneg _) (by linarith)
        linarith
      linarith [(le_div_iff₀ ha_lo_pos).mpr hmul]
    · simp only [Fin.mk_one]
      have hcs : |-(v 0 * u.2.2 0 1) + v 1 * u.2.2 0 0| ≤ ‖v‖ * ‖u.2.2 0‖ := by
        have hsq' : (-(v 0 * u.2.2 0 1) + v 1 * u.2.2 0 0) ^ 2 ≤ (‖v‖ * ‖u.2.2 0‖) ^ 2 := by
          rw [mul_pow]; simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (v 0 * u.2.2 0 0 + v 1 * u.2.2 0 1)]
        rw [← sq_abs] at hsq'
        nlinarith [hsq', abs_nonneg (-(v 0 * u.2.2 0 1) + v 1 * u.2.2 0 0), mul_nonneg (norm_nonneg v) (norm_nonneg (u.2.2 0))]
      have hmul : |(n 1 : ℝ)| * ha_lo ≤ (M_rad + R_o) * (2 * M_b) := by
        have h1 := mul_le_mul_of_nonneg_left hu_area (abs_nonneg (n 1 : ℝ))
        rw [area2, ← abs_mul, hc1] at h1
        have h2 : ‖v‖ * ‖u.2.2 0‖ ≤ (M_rad + R_o) * (2 * M_b) :=
          mul_le_mul hshift_lt.le (by linarith) (norm_nonneg _) (by linarith)
        linarith
      linarith [(le_div_iff₀ ha_lo_pos).mpr hmul]
  have hnj : |(n j : ℝ)| ≤ (N_box : ℝ) := le_trans hle_B (le_trans (le_max_right 0 B_box) (Nat.le_ceil _))
  exact ⟨by exact_mod_cast (abs_le.mp hnj).1, by exact_mod_cast (abs_le.mp hnj).2⟩

-- Track a layer meeting the unit ball.
set_option maxHeartbeats 750000 in
/-- Main planar-layer compactness theorem: given parallel planar-layer configurations `Z k`
with `orient = refl`, layer areas `≤ 8`, and uniform window bounds `C : ℕ → ℕ`, extracts a
strictly increasing subsequence `φ`, a limiting `Config` `Y` with `PlanarLayerDecomp Y`
(`orient = refl`), `Config.Vague (Z ∘ φ) Y`, and layer-by-layer convergence of
`(transverse, recentered offset, reduced basis)`. -/
theorem exists_layer_subseq_limit_with_tag
    (Z : ℕ → Config) (D : ∀ k, PlanarLayerDecomp (Z k))
    (hor : ∀ k, (D k).orient = LinearIsometryEquiv.refl ℝ E4)
    (harea_bd : ∀ k l, area2 ((D k).basis l) ≤ 8)
    (C : ℕ → ℕ) (hwin : ∀ (R : ℕ) (k : ℕ), ((Z k).window (R : ℝ)).card ≤ C R) :
    ∃ (φ : ℕ → ℕ) (Y : Config) (D_Y : PlanarLayerDecomp Y),
      StrictMono φ ∧
      D_Y.orient = LinearIsometryEquiv.refl ℝ E4 ∧
      Config.Vague (fun k => Z (φ k)) Y ∧
      (∀ tag : ∀ k, (D k).Layer,
        (∀ k, ∃ n, ‖(Z k).pos ((D k).label (tag k, n))‖ < 1) →
        ∃ (q : ℕ → ℕ) (i : D_Y.Layer) (b : ℕ → Frame2),
          StrictMono q ∧ (∀ k, LinearIndependent ℝ (b k)) ∧
          (∀ k, Lattice2 (b k) = Lattice2 ((D (φ (q k))).basis (tag (φ (q k))))) ∧
          Tendsto b atTop (𝓝 (D_Y.basis i))) ∧
      (∀ l : D_Y.Layer,
        ∃ (N₀ : ℕ) (lk : ∀ k, (D (φ (k + N₀))).Layer) (bk : ℕ → Frame2) (ok : ℕ → E2),
          (∀ k, Lattice2 (bk k) = Lattice2 ((D (φ (k + N₀))).basis (lk k))) ∧
          (∀ k, area2 (bk k) = area2 ((D (φ (k + N₀))).basis (lk k))) ∧
          (∀ k, ok k - (D (φ (k + N₀))).offset (lk k) ∈ Lattice2 ((D (φ (k + N₀))).basis (lk k))) ∧
          Tendsto (fun k => (D (φ (k + N₀))).transverse (lk k)) atTop (𝓝 (D_Y.transverse l)) ∧
          Tendsto ok atTop (𝓝 (D_Y.offset l)) ∧
          Tendsto bk atTop (𝓝 (D_Y.basis l))) := by
  -- Step 1: For each `k` and `l : (D k).Layer`, pick nearest site `n_min k l`, recentered offset `o_min k l`,
  -- minimal distance `d_min k l`, and reduced basis `b_red k l`!
  choose n_min hn_min using fun k l => exists_nearest_site_in_layer (D k) (hor k) l
  let o_min : ∀ k, (D k).Layer → E2 := fun k l => (D k).offset l + shift2 ((D k).basis l) (n_min k l)
  let d_min : ∀ k, (D k).Layer → ℝ := fun k l => ‖embed4 (o_min k l) ((D k).transverse l)‖
  choose R_red hR_area using fun k l => Layers.exists_reduced_basis ((D k).basis l) ((D k).indep l)
  let b_red : ∀ k, (D k).Layer → Frame2 := fun k l => ![(R_red k l).v, (R_red k l).w]
  -- Shell `R : ℕ`: layers with `R ≤ d_min k l < R + 1` form a finite set of cardinality `≤ C (R + 1)`!
  have hshell_fin : ∀ (k R : ℕ),
      ({l : (D k).Layer | (R : ℝ) ≤ d_min k l ∧ d_min k l < ((R + 1 : ℕ) : ℝ)}).Finite ∧
      ({l : (D k).Layer | (R : ℝ) ≤ d_min k l ∧ d_min k l < ((R + 1 : ℕ) : ℝ)}).ncard ≤ C (R + 1) := by
    intro k R
    let emb : (D k).Layer → (Z k).Site := fun l => (D k).label (l, n_min k l)
    have hemb_inj : Function.Injective emb := fun a b h => (Prod.mk.inj ((D k).label.injective h)).1
    have hsub : emb '' {l : (D k).Layer | (R : ℝ) ≤ d_min k l ∧ d_min k l < ((R + 1 : ℕ) : ℝ)} ⊆
        ((Z k).window ((R + 1 : ℕ) : ℝ) : Set (Z k).Site) := by
      rintro _ ⟨l, hl, rfl⟩
      rw [Finset.mem_coe, Config.mem_window, (D k).sites, hor k]
      exact hl.2
    have hfin : ({l : (D k).Layer | (R : ℝ) ≤ d_min k l ∧ d_min k l < ((R + 1 : ℕ) : ℝ)}).Finite :=
      (((Z k).window ((R + 1 : ℕ) : ℝ)).finite_toSet.subset hsub).of_finite_image hemb_inj.injOn
    refine ⟨hfin, ?_⟩
    calc ({l : (D k).Layer | (R : ℝ) ≤ d_min k l ∧ d_min k l < ((R + 1 : ℕ) : ℝ)}).ncard
        = (emb '' _).ncard := (Set.ncard_image_of_injective _ hemb_inj).symm
      _ ≤ (((Z k).window ((R + 1 : ℕ) : ℝ) : Finset (Z k).Site) : Set (Z k).Site).ncard :=
          Set.ncard_le_ncard hsub ((Z k).window _).finite_toSet
      _ = ((Z k).window ((R + 1 : ℕ) : ℝ)).card := Set.ncard_coe_finset _
      _ ≤ C (R + 1) := hwin (R + 1) k
  -- Slot index type `Slot := Σ R : ℕ, Fin (C (R + 1))` (countable!), with partial surjection `slot k : Slot → Option ((D k).Layer)`!
  let Slot := Σ R : ℕ, Fin (C (R + 1))
  have hslot_ex : ∀ k : ℕ, ∃ slot : Slot → Option ((D k).Layer),
      (∀ s₁ s₂ l, slot s₁ = some l → slot s₂ = some l → s₁ = s₂) ∧
      (∀ l : (D k).Layer, ∃ s : Slot, slot s = some l) ∧
      (∀ (R : ℕ) (i : Fin (C (R + 1))) (l : (D k).Layer),
        slot ⟨R, i⟩ = some l → (R : ℝ) ≤ d_min k l ∧ d_min k l < ((R + 1 : ℕ) : ℝ)) := by
    intro k
    have hR : ∀ R : ℕ, ∃ f : Fin (C (R + 1)) → Option ((D k).Layer),
        (∀ i j l, f i = some l → f j = some l → i = j) ∧
        (∀ l, (R : ℝ) ≤ d_min k l ∧ d_min k l < ((R + 1 : ℕ) : ℝ) → ∃ i, f i = some l) ∧
        (∀ i l, f i = some l → (R : ℝ) ≤ d_min k l ∧ d_min k l < ((R + 1 : ℕ) : ℝ)) := by
      intro R
      let L := (hshell_fin k R).1.toFinset.toList
      have hL_len : L.length ≤ C (R + 1) := by
        rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card _ (hshell_fin k R).1]
        exact (hshell_fin k R).2
      have hL_nd : L.Nodup := Finset.nodup_toList _
      let f : Fin (C (R + 1)) → Option ((D k).Layer) := fun i => L[i.1]?
      refine ⟨f, ?_, ?_, ?_⟩
      · intro i j l hi hj
        simp only [f, List.getElem?_eq_some_iff] at hi hj
        obtain ⟨hi1, hi2⟩ := hi; obtain ⟨hj1, hj2⟩ := hj
        have : i.1 = j.1 := (List.Nodup.getElem_inj_iff hL_nd).mp (hi2.trans hj2.symm)
        exact Fin.ext this
      · intro l hl
        have hmem : l ∈ L := by
          rw [Finset.mem_toList, Set.Finite.mem_toFinset]; exact hl
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
        refine ⟨⟨idx, lt_of_lt_of_le hidx_lt hL_len⟩, ?_⟩
        simp [f, List.getElem?_eq_getElem hidx_lt, hidx_eq]
      · intro i l hi
        simp only [f, List.getElem?_eq_some_iff] at hi
        obtain ⟨hi1, hi2⟩ := hi
        have hmem : l ∈ L := hi2 ▸ List.getElem_mem hi1
        rwa [Finset.mem_toList, Set.Finite.mem_toFinset] at hmem
    choose fR hfR_inj hfR_surj hfR_mem using hR
    refine ⟨fun s => fR s.1 s.2, ?_, ?_, fun R i l h => hfR_mem R i l h⟩
    · rintro ⟨R₁, i₁⟩ ⟨R₂, i₂⟩ l h1 h2
      have hm1 := hfR_mem R₁ i₁ l h1
      have hm2 := hfR_mem R₂ i₂ l h2
      have hR_eq : R₁ = R₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((R₁ + 1 : ℕ) : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast hlt
          linarith [hm1.2, hm2.1]
        · have : ((R₂ + 1 : ℕ) : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hgt
          linarith [hm2.2, hm1.1]
      subst hR_eq
      exact Sigma.ext rfl (heq_of_eq (hfR_inj R₁ i₁ i₂ l h1 h2))
    · intro l
      let R : ℕ := Nat.floor (d_min k l)
      have hnn : 0 ≤ d_min k l := norm_nonneg _
      have h1 : (R : ℝ) ≤ d_min k l := Nat.floor_le hnn
      have h2 : d_min k l < ((R + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
      obtain ⟨i, hi⟩ := hfR_surj R l ⟨h1, h2⟩
      exact ⟨⟨R, i⟩, hi⟩
  choose slot hslot_inj hslot_surj hslot_shell using hslot_ex
  -- Uniform compact box bounds for every slot `s = ⟨R, i⟩`!
  let δR : ℕ → ℝ := fun R => 1 / ((C (R + 2) : ℝ) + 1)
  have hδR_pos : ∀ R, 0 < δR R := fun R => by dsimp [δR]; positivity
  let MR : ℕ → ℝ := fun R => 16 / (Real.sqrt 3 * δR R)
  have hbox_mem : ∀ (k : ℕ) (s : Slot) (l : (D k).Layer), slot k s = some l →
      ‖(D k).transverse l‖ ≤ ((s.1 + 1 : ℕ) : ℝ) ∧
      ‖o_min k l‖ ≤ ((s.1 + 1 : ℕ) : ℝ) ∧
      δR s.1 ≤ ‖b_red k l 0‖ ∧ ‖b_red k l 0‖ ≤ MR s.1 ∧
      δR s.1 ≤ ‖b_red k l 1‖ ∧ ‖b_red k l 1‖ ≤ MR s.1 ∧
      Real.sqrt 3 / 2 * (δR s.1) ^ 2 ≤ area2 (b_red k l) ∧
      area2 (b_red k l) ≤ 8 := by
    intro k ⟨R, i⟩ l hEq
    have hsh := hslot_shell k R i l hEq
    have hsq_d : (d_min k l) ^ 2 = ‖o_min k l‖ ^ 2 + ‖(D k).transverse l‖ ^ 2 := by
      simp [d_min, embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]; ring
    have hy_le : ‖(D k).transverse l‖ ≤ ((R + 1 : ℕ) : ℝ) := by
      nlinarith [hsq_d, hsh.2, norm_nonneg (o_min k l), norm_nonneg ((D k).transverse l),
        norm_nonneg (embed4 (o_min k l) ((D k).transverse l))]
    have ho_le : ‖o_min k l‖ ≤ ((R + 1 : ℕ) : ℝ) := by
      nlinarith [hsq_d, hsh.2, norm_nonneg (o_min k l), norm_nonneg ((D k).transverse l),
        norm_nonneg (embed4 (o_min k l) ((D k).transverse l))]
    have hmin_p := layer_period_min_of_window (D k) (hor k) l
      (R := ((R + 1 : ℕ) : ℝ)) (C := C (R + 2))
      (by rw [← Nat.cast_succ]; exact hwin (R + 2) k) hsh.2
    have hR_v_ge : δR R ≤ ‖(R_red k l).v‖ := by
      have hv_mem : (R_red k l).v ∈ Lattice2 ((D k).basis l) :=
        (R_red k l).gen.subset ⟨![1, 0], by simp [shift2]⟩
      obtain ⟨m, hm⟩ := hv_mem
      have hm0 : m ≠ 0 := fun h => by
        rw [h, shift2] at hm; simp at hm
        have hp := (R_red k l).v_pos; rw [← hm, norm_zero] at hp; linarith
      rw [← hm]; exact hmin_p m hm0
    have hvw_le : ‖(R_red k l).v‖ ≤ ‖(R_red k l).w‖ := by
      nlinarith [(R_red k l).le_vw, (R_red k l).v_pos, norm_nonneg (R_red k l).w]
    have hR_w_ge : δR R ≤ ‖(R_red k l).w‖ := le_trans hR_v_ge hvw_le
    have hR_area_eq : area2 (b_red k l) = area2 ((D k).basis l) := hR_area k l
    have hR_area_le : area2 (b_red k l) ≤ 8 := hR_area_eq.le.trans (harea_bd k l)
    -- `area2 ![v, w]² = ‖v‖² ‖w‖² - ⟪v, w⟫² ≥ (3/4) ‖v‖² ‖w‖²` since `0 ≤ ⟪v, w⟫ ≤ ‖v‖²/2 ≤ ‖v‖ ‖w‖ / 2`!
    have hdet_ge : (Real.sqrt 3 / 2) * ‖(R_red k l).v‖ * ‖(R_red k l).w‖ ≤ area2 (b_red k l) := by
      have hsq : (area2 (b_red k l)) ^ 2 = ‖(R_red k l).v‖ ^ 2 * ‖(R_red k l).w‖ ^ 2 -
          ⟪(R_red k l).v, (R_red k l).w⟫_ℝ ^ 2 := by
        rw [area2, sq_abs]
        simp [b_red, det2, EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; ring
      have h2ip : ⟪(R_red k l).v, (R_red k l).w⟫_ℝ ≤ (1 / 2) * ‖(R_red k l).v‖ * ‖(R_red k l).w‖ := by
        have h1 := (R_red k l).inner_le_half
        nlinarith [h1, hvw_le, (R_red k l).v_pos]
      have hip_sq : ⟪(R_red k l).v, (R_red k l).w⟫_ℝ ^ 2 ≤ (1 / 4) * ‖(R_red k l).v‖ ^ 2 * ‖(R_red k l).w‖ ^ 2 := by
        have hnn := (R_red k l).inner_nonneg
        nlinarith [h2ip, hnn, (R_red k l).v_pos, norm_nonneg (R_red k l).w]
      have hsq_ge : ((Real.sqrt 3 / 2) * ‖(R_red k l).v‖ * ‖(R_red k l).w‖) ^ 2 ≤ (area2 (b_red k l)) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        nlinarith [hsq, hip_sq]
      have ha_nn : 0 ≤ area2 (b_red k l) := abs_nonneg _
      have hl_nn : 0 ≤ (Real.sqrt 3 / 2) * ‖(R_red k l).v‖ * ‖(R_red k l).w‖ := by positivity
      nlinarith [hsq_ge, ha_nn, hl_nn]
    have hR_w_le : ‖(R_red k l).w‖ ≤ MR R := by
      dsimp [MR]
      have hpos : 0 < Real.sqrt 3 * δR R := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hδR_pos R)
      rw [le_div_iff₀ hpos]
      have h1 : (Real.sqrt 3 / 2) * δR R * ‖(R_red k l).w‖ ≤ area2 (b_red k l) := by
        refine le_trans ?_ hdet_ge
        have : 0 ≤ (Real.sqrt 3 / 2) * ‖(R_red k l).w‖ := by positivity
        nlinarith [hR_v_ge, this]
      linarith
    have hR_v_le : ‖(R_red k l).v‖ ≤ MR R := le_trans hvw_le hR_w_le
    have harea_ge : Real.sqrt 3 / 2 * (δR R) ^ 2 ≤ area2 (b_red k l) := by
      refine le_trans ?_ hdet_ge
      have h1 : (δR R) ^ 2 ≤ ‖(R_red k l).v‖ * ‖(R_red k l).w‖ := by
        nlinarith [hR_v_ge, hR_w_ge, hδR_pos R]
      have h2 : 0 ≤ Real.sqrt 3 / 2 := by positivity
      nlinarith [h1, h2]
    exact ⟨hy_le, ho_le, hR_v_ge, hR_v_le, hR_w_ge, hR_w_le, harea_ge, hR_area_le⟩
  -- Step 2: Enumerate `Slot` by `ℕ` and apply `cantor_diagonal`!
  have hcount : Countable Slot := inferInstance
  obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat Slot
  -- Map `n : ℕ` to `Option Slot` (`dec n = some s` if `enc s = n`)
  let dec : ℕ → Option Slot := fun n =>
    if h : ∃ s : Slot, enc s = n then some h.choose else none
  let tup : ℕ → Slot → LayerTuple → LayerTuple := fun k s d =>
    match slot k s with
    | some l => ((D k).transverse l, o_min k l, b_red k l)
    | none => d
  let P : ℕ → (ℕ → ℕ) → Prop := fun j ψ =>
    match dec j with
    | none => True
    | some s =>
        (∀ k, slot (ψ k) s = none) ∨
        ∃ (t : LayerTuple),
          (∀ k, ∃ l, slot (ψ k) s = some l) ∧
          Tendsto (fun k => tup (ψ k) s t) atTop (𝓝 t) ∧
          Real.sqrt 3 / 2 * (δR s.1) ^ 2 ≤ area2 t.2.2 ∧
          δR s.1 ≤ ‖t.2.2 0‖ ∧ δR s.1 ≤ ‖t.2.2 1‖ ∧
          ‖t.2.2 0‖ ≤ MR s.1 ∧ ‖t.2.2 1‖ ≤ MR s.1
  have hP_mono : ∀ j ψ τ, StrictMono τ → P j ψ → P j (ψ ∘ τ) := by
    intro j ψ τ hτ_mono hP
    dsimp [P] at hP ⊢
    cases hdec : dec j with
    | none => trivial
    | some s =>
      rw [hdec] at hP
      rcases hP with hnone | ⟨t, hsome, htend, hbd⟩
      · exact Or.inl fun k => hnone (τ k)
      · exact Or.inr ⟨t, fun k => hsome (τ k), htend.comp hτ_mono.tendsto_atTop, hbd⟩
  have hP_step : ∀ j ψ, StrictMono ψ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P j (ψ ∘ σ) := by
    intro j ψ _
    dsimp [P]
    cases hdec : dec j with
    | none => exact ⟨id, strictMono_id, trivial⟩
    | some s =>
      by_cases hinf : ∀ N : ℕ, ∃ k ≥ N, (slot (ψ k) s).isSome
      · -- Infinitely many `k` have `slot (ψ k) s = some l`!
        let τ1 : ℕ → ℕ := Nat.rec (hinf 0).choose fun _ prev => (hinf (prev + 1)).choose
        have hτ1_mono : StrictMono τ1 := strictMono_nat_of_lt_succ fun n => by
          change τ1 n < (hinf (τ1 n + 1)).choose
          have := (hinf (τ1 n + 1)).choose_spec.1; omega
        have hτ1_some : ∀ k, (slot (ψ (τ1 k)) s).isSome := fun k => by
          cases k with
          | zero => exact (hinf 0).choose_spec.2
          | succ n => exact (hinf (τ1 n + 1)).choose_spec.2
        choose lOf hlOf using fun k => Option.isSome_iff_exists.mp (hτ1_some k)
        let seqT : ℕ → LayerTuple := fun k =>
          ((D (ψ (τ1 k))).transverse (lOf k), o_min (ψ (τ1 k)) (lOf k), b_red (ψ (τ1 k)) (lOf k))
        let Kbox : Set LayerTuple :=
          Metric.closedBall (0 : E2) ((s.1 + 1 : ℕ) : ℝ) ×ˢ
          (Metric.closedBall (0 : E2) ((s.1 + 1 : ℕ) : ℝ) ×ˢ
          Set.pi Set.univ (fun _ : Fin 2 => Metric.closedBall (0 : E2) (MR s.1)))
        have hKbox_comp : IsCompact Kbox :=
          (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
            (isCompact_univ_pi fun _ => isCompact_closedBall _ _))
        have hseq_mem : ∀ k, seqT k ∈ Kbox := fun k => by
          have hb := hbox_mem (ψ (τ1 k)) s (lOf k) (hlOf k)
          refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hb.1,
            by simpa [Metric.mem_closedBall, dist_zero_right] using hb.2.1, fun i _ => ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          fin_cases i
          · exact hb.2.2.2.1
          · exact hb.2.2.2.2.2.1
        obtain ⟨t, _, τ2, hτ2_mono, hτ2_tend⟩ := hKbox_comp.tendsto_subseq hseq_mem
        refine ⟨τ1 ∘ τ2, hτ1_mono.comp hτ2_mono, Or.inr ⟨t, fun k => ⟨lOf (τ2 k), hlOf (τ2 k)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        · refine hτ2_tend.congr fun k => ?_
          dsimp [Function.comp_apply, seqT, tup]; rw [hlOf (τ2 k)]
        · have hcont_area : Continuous (fun u : LayerTuple => area2 u.2.2) := by
            unfold area2 det2; fun_prop
          exact ge_of_tendsto (hcont_area.continuousAt.tendsto.comp hτ2_tend)
            (Filter.Eventually.of_forall fun k => (hbox_mem _ s _ (hlOf (τ2 k))).2.2.2.2.2.2.1)
        · have hc : Continuous (fun u : LayerTuple => ‖u.2.2 0‖) :=
            continuous_norm.comp ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
          exact ge_of_tendsto (hc.continuousAt.tendsto.comp hτ2_tend)
            (Filter.Eventually.of_forall fun k => (hbox_mem _ s _ (hlOf (τ2 k))).2.2.1)
        · have hc : Continuous (fun u : LayerTuple => ‖u.2.2 1‖) :=
            continuous_norm.comp ((continuous_apply 1).comp (continuous_snd.comp continuous_snd))
          exact ge_of_tendsto (hc.continuousAt.tendsto.comp hτ2_tend)
            (Filter.Eventually.of_forall fun k => (hbox_mem _ s _ (hlOf (τ2 k))).2.2.2.2.1)
        · have hc : Continuous (fun u : LayerTuple => ‖u.2.2 0‖) :=
            continuous_norm.comp ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
          exact le_of_tendsto (hc.continuousAt.tendsto.comp hτ2_tend)
            (Filter.Eventually.of_forall fun k => (hbox_mem _ s _ (hlOf (τ2 k))).2.2.2.1)
        · have hc : Continuous (fun u : LayerTuple => ‖u.2.2 1‖) :=
            continuous_norm.comp ((continuous_apply 1).comp (continuous_snd.comp continuous_snd))
          exact le_of_tendsto (hc.continuousAt.tendsto.comp hτ2_tend)
            (Filter.Eventually.of_forall fun k => (hbox_mem _ s _ (hlOf (τ2 k))).2.2.2.2.2.1)
      · push Not at hinf
        obtain ⟨N, hN⟩ := hinf
        refine ⟨fun k => k + N, fun a b hab => Nat.add_lt_add_right hab N, Or.inl fun k => ?_⟩
        exact Option.not_isSome_iff_eq_none.mp (hN (k + N) (Nat.le_add_left N k))
  obtain ⟨φ, hφ_mono, hφ_P⟩ := cantor_diagonal hP_mono hP_step
  -- Step 3: Build the limiting `Config` `Y` and `PlanarLayerDecomp Y` from surviving slots!
  let IsSurv (s : Slot) : Prop :=
    ∃ (t : LayerTuple),
      (∀ k, ∃ l, slot (φ (k + (enc s + 1))) s = some l) ∧
      Tendsto (fun k => tup (φ (k + (enc s + 1))) s t) atTop (𝓝 t) ∧
      Real.sqrt 3 / 2 * (δR s.1) ^ 2 ≤ area2 t.2.2 ∧
      δR s.1 ≤ ‖t.2.2 0‖ ∧ δR s.1 ≤ ‖t.2.2 1‖ ∧
      ‖t.2.2 0‖ ≤ MR s.1 ∧ ‖t.2.2 1‖ ≤ MR s.1
  have hslot_dich : ∀ s : Slot,
      (∀ k, slot (φ (k + (enc s + 1))) s = none) ∨ IsSurv s := by
    intro s
    have hP := hφ_P (enc s)
    dsimp only [P] at hP
    have hdec_s : dec (enc s) = some s := by
      dsimp [dec]
      rw [dite_eq_left ⟨s, rfl⟩]
      congr 1; exact henc_inj (Exists.choose_spec (⟨s, rfl⟩ : ∃ s', enc s' = enc s))
    rw [hdec_s] at hP
    exact hP
  let Surv := {s : Slot // IsSurv s}
  let limT : Surv → LayerTuple := fun s => s.2.choose
  have hlimT_spec : ∀ s : Surv,
      (∀ k, ∃ l, slot (φ (k + (enc s.1 + 1))) s.1 = some l) ∧
      Tendsto (fun k => tup (φ (k + (enc s.1 + 1))) s.1 (limT s)) atTop (𝓝 (limT s)) ∧
      Real.sqrt 3 / 2 * (δR s.1.1) ^ 2 ≤ area2 (limT s).2.2 ∧
      δR s.1.1 ≤ ‖(limT s).2.2 0‖ ∧ δR s.1.1 ≤ ‖(limT s).2.2 1‖ ∧
      ‖(limT s).2.2 0‖ ≤ MR s.1.1 ∧ ‖(limT s).2.2 1‖ ≤ MR s.1.1 := fun s => s.2.choose_spec
  -- Every surviving slot has `s.1.1 ≤ ‖embed4 (o_s + shift2 b_s n) y_s‖` for ALL `n : Fin 2 → ℤ`!
  have hlim_dist_ge : ∀ (s : Surv) (n : Fin 2 → ℤ),
      (s.1.1 : ℝ) ≤ ‖embed4 ((limT s).2.1 + shift2 (limT s).2.2 n) (limT s).1‖ := by
    intro s n
    have hcont : Continuous (fun u : LayerTuple => ‖embed4 (u.2.1 + shift2 u.2.2 n) u.1‖) := by
      unfold embed4 shift2; fun_prop
    refine ge_of_tendsto (hcont.continuousAt.tendsto.comp (hlimT_spec s).2.1) (Filter.Eventually.of_forall fun k => ?_)
    obtain ⟨l, hl⟩ := (hlimT_spec s).1 k
    dsimp only [Function.comp_apply, tup]; rw [hl]
    -- After adjoining the transverse coordinate, the full site has norm at least `d_min k l`.
    have hmem : shift2 (b_red (φ (k + (enc s.1 + 1))) l) n ∈
        Lattice2 ((D (φ (k + (enc s.1 + 1)))).basis l) := by
      rw [← (R_red _ l).gen]; exact ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := hmem
    have hge_d : d_min (φ (k + (enc s.1 + 1))) l ≤
        ‖embed4 (o_min (φ (k + (enc s.1 + 1))) l + shift2 (b_red (φ (k + (enc s.1 + 1))) l) n)
          ((D (φ (k + (enc s.1 + 1)))).transverse l)‖ := by
      rw [← hm]
      have hsum : o_min (φ (k + (enc s.1 + 1))) l + shift2 ((D (φ (k + (enc s.1 + 1)))).basis l) m =
          (D (φ (k + (enc s.1 + 1)))).offset l +
            shift2 ((D (φ (k + (enc s.1 + 1)))).basis l) (n_min (φ (k + (enc s.1 + 1))) l + m) := by
        simp only [o_min, shift2, Pi.add_apply, Int.cast_add, add_smul]; abel
      rw [hsum]; exact hn_min _ l _
    exact le_trans (hslot_shell _ s.1.1 s.1.2 l hl).1 hge_d
  have hlim_indep : ∀ s : Surv, LinearIndependent ℝ (limT s).2.2 := fun s => by
    have ha_pos : 0 < area2 (limT s).2.2 := lt_of_lt_of_le (by positivity) (hlimT_spec s).2.2.1
    have hdet_ne : det2 (limT s).2.2 ≠ 0 := abs_pos.mp ha_pos
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : E2 => v 0) hc
    have h1 := congrArg (fun v : E2 => v 1) hc
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    have hc0 : c 0 * det2 (limT s).2.2 = 0 := by dsimp [det2]; linear_combination (limT s).2.2 1 1 * h0 - (limT s).2.2 1 0 * h1
    have hc1 : c 1 * det2 (limT s).2.2 = 0 := by dsimp [det2]; linear_combination -(limT s).2.2 0 1 * h0 + (limT s).2.2 0 0 * h1
    fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_right hdet_ne
    · exact (mul_eq_zero.mp hc1).resolve_right hdet_ne
  -- Local finiteness of the limiting `Config` `Y`!
  have hY_fin : ∀ r : ℝ, {p : Surv × (Fin 2 → ℤ) |
      ‖embed4 ((limT p.1).2.1 + shift2 (limT p.1).2.2 p.2) (limT p.1).1‖ < r}.Finite := by
    intro r
    let M : ℕ := Nat.ceil (max 0 r)
    have hM_ge : r ≤ (M : ℝ) := le_trans (le_max_right 0 r) (Nat.le_ceil _)
    -- Only slots `s` with `s.1.1 < M` can have sites in `B_r` (finitely many slots!)
    let S_fin : Finset Slot := (Finset.range M).sigma fun R => Finset.univ
    have hSurv_fin : {s : Surv | s.1.1 < M}.Finite := by
      refine (S_fin.finite_toSet.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset fun s hs => ?_
      change s.1 ∈ (S_fin : Set Slot)
      rw [Finset.mem_coe, Finset.mem_sigma]; exact ⟨Finset.mem_range.mpr hs, Finset.mem_univ _⟩
    have hsub : {p : Surv × (Fin 2 → ℤ) |
        ‖embed4 ((limT p.1).2.1 + shift2 (limT p.1).2.2 p.2) (limT p.1).1‖ < r} ⊆
        ⋃ s ∈ {s : Surv | s.1.1 < M},
          (fun n : Fin 2 → ℤ => (s, n)) ''
            {n : Fin 2 → ℤ | ‖embed4 ((limT s).2.1 + shift2 (limT s).2.2 n) (limT s).1‖ < r} := by
      rintro ⟨s, n⟩ hlt
      have hsM : s.1.1 < M := by
        have h1 := hlim_dist_ge s n
        have hlt_M : (s.1.1 : ℝ) < (M : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hlt hM_ge)
        exact_mod_cast hlt_M
      exact Set.mem_biUnion hsM ⟨n, hlt, rfl⟩
    refine (hSurv_fin.biUnion fun s _ => Set.Finite.image _ ?_).subset hsub
    -- For fixed `s`, `det2 (limT s).2.2 ≠ 0` bounds `|n 0|, |n 1|` linearly by `r + ‖(limT s).2.1‖`!
    have ha_pos : 0 < area2 (limT s).2.2 := lt_of_lt_of_le (by positivity) (hlimT_spec s).2.2.1
    have hdet_ne : det2 (limT s).2.2 ≠ 0 := abs_pos.mp ha_pos
    let b := (limT s).2.2
    let B : ℝ := (r + ‖(limT s).2.1‖) * (‖b 0‖ + ‖b 1‖) / area2 b + 1
    let N : ℕ := Nat.ceil (max 0 B)
    let box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)
    refine box.finite_toSet.subset fun n hn => ?_
    refine Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_)
    have hshift_lt : ‖shift2 b n‖ < r + ‖(limT s).2.1‖ := by
      have hn' : ‖embed4 ((limT s).2.1 + shift2 b n) (limT s).1‖ < r := hn
      have hsq : ‖embed4 ((limT s).2.1 + shift2 b n) (limT s).1‖ ^ 2 =
          ‖(limT s).2.1 + shift2 b n‖ ^ 2 + ‖(limT s).1‖ ^ 2 := by
        simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs]; ring
      have h1 : ‖(limT s).2.1 + shift2 b n‖ < r := by
        nlinarith [hsq, hn', norm_nonneg ((limT s).2.1 + shift2 b n), norm_nonneg (limT s).1,
          norm_nonneg (embed4 ((limT s).2.1 + shift2 b n) (limT s).1)]
      have h2 := norm_sub_le ((limT s).2.1 + shift2 b n) (limT s).2.1
      simp only [add_sub_cancel_left] at h2; linarith
    -- Solve `n 0 * b 0 + n 1 * b 1 = v` by Cramer's rule!
    set v := shift2 b n
    have h0 : (n 0 : ℝ) * b 0 0 + (n 1 : ℝ) * b 1 0 = v 0 := by simp [v, shift2]
    have h1 : (n 0 : ℝ) * b 0 1 + (n 1 : ℝ) * b 1 1 = v 1 := by simp [v, shift2]
    have hcram0 : (n 0 : ℝ) * det2 b = v 0 * b 1 1 - v 1 * b 1 0 := by dsimp [det2]; linear_combination b 1 1 * h0 - b 1 0 * h1
    have hcram1 : (n 1 : ℝ) * det2 b = -(v 0 * b 0 1) + v 1 * b 0 0 := by dsimp [det2]; linear_combination -b 0 1 * h0 + b 0 0 * h1
    have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    have hb00 : |b 0 0| ≤ ‖b 0‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b 0) 0
    have hb01 : |b 0 1| ≤ ‖b 0‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b 0) 1
    have hb10 : |b 1 0| ≤ ‖b 1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b 1) 0
    have hb11 : |b 1 1| ≤ ‖b 1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b 1) 1
    have hnj : |(n j : ℝ)| ≤ (N : ℝ) := by
      have hle_B : |(n j : ℝ)| ≤ B := by
        dsimp [B]
        fin_cases j
        · simp only [Fin.zero_eta]
          have hcs : |v 0 * b 1 1 - v 1 * b 1 0| ≤ ‖v‖ * ‖b 1‖ := by
            have hsq : (v 0 * b 1 1 - v 1 * b 1 0) ^ 2 ≤ (‖v‖ * ‖b 1‖) ^ 2 := by
              rw [mul_pow]
              simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
              nlinarith [sq_nonneg (v 0 * b 1 0 + v 1 * b 1 1)]
            rw [← sq_abs] at hsq
            nlinarith [hsq, abs_nonneg (v 0 * b 1 1 - v 1 * b 1 0), mul_nonneg (norm_nonneg v) (norm_nonneg (b 1))]
          have hmul : |(n 0 : ℝ)| * area2 b ≤ (r + ‖(limT s).2.1‖) * (‖b 0‖ + ‖b 1‖) := by
            rw [area2, ← abs_mul, hcram0]
            exact le_trans hcs (mul_le_mul hshift_lt.le (by linarith [norm_nonneg (b 0)])
              (norm_nonneg _) (by linarith [norm_nonneg v]))
          have hdiv : |(n 0 : ℝ)| ≤ (r + ‖(limT s).2.1‖) * (‖b 0‖ + ‖b 1‖) / area2 b :=
            (le_div_iff₀ ha_pos).mpr hmul
          linarith
        · simp only [Fin.mk_one]
          have hcs : |-(v 0 * b 0 1) + v 1 * b 0 0| ≤ ‖v‖ * ‖b 0‖ := by
            have hsq : (-(v 0 * b 0 1) + v 1 * b 0 0) ^ 2 ≤ (‖v‖ * ‖b 0‖) ^ 2 := by
              rw [mul_pow]
              simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
              nlinarith [sq_nonneg (v 0 * b 0 0 + v 1 * b 0 1)]
            rw [← sq_abs] at hsq
            nlinarith [hsq, abs_nonneg (-(v 0 * b 0 1) + v 1 * b 0 0), mul_nonneg (norm_nonneg v) (norm_nonneg (b 0))]
          have hmul : |(n 1 : ℝ)| * area2 b ≤ (r + ‖(limT s).2.1‖) * (‖b 0‖ + ‖b 1‖) := by
            rw [area2, ← abs_mul, hcram1]
            exact le_trans hcs (mul_le_mul hshift_lt.le (by linarith [norm_nonneg (b 1)])
              (norm_nonneg _) (by linarith [norm_nonneg v]))
          have hdiv : |(n 1 : ℝ)| ≤ (r + ‖(limT s).2.1‖) * (‖b 0‖ + ‖b 1‖) / area2 b :=
            (le_div_iff₀ ha_pos).mpr hmul
          linarith
      exact le_trans hle_B (le_trans (le_max_right 0 B) (Nat.le_ceil _))
    exact ⟨by exact_mod_cast (abs_le.mp hnj).1, by exact_mod_cast (abs_le.mp hnj).2⟩
  let Y : Config :=
    { Site := Surv × (Fin 2 → ℤ)
      pos := fun p => embed4 ((limT p.1).2.1 + shift2 (limT p.1).2.2 p.2) (limT p.1).1
      finite := hY_fin }
  let D_Y : PlanarLayerDecomp Y :=
    { orient := LinearIsometryEquiv.refl ℝ E4
      Layer := Surv
      transverse := fun s => (limT s).1
      offset := fun s => (limT s).2.1
      basis := fun s => (limT s).2.2
      indep := hlim_indep
      label := Equiv.refl _
      sites := fun _ _ => rfl }
  -- Step 4: Verify `Config.Vague (fun k => Z (φ k)) Y`!
  have hVague : Config.Vague (fun k => Z (φ k)) Y := by
    intro f hf_cont hf_supp
    obtain ⟨r₀, hr₀⟩ := hf_supp.isCompact.isBounded.subset_ball (0 : E4)
    let M : ℕ := Nat.ceil (max 1 r₀)
    have hM_ge : r₀ ≤ (M : ℝ) := le_trans (le_max_right 1 r₀) (Nat.le_ceil _)
    have hf0 : ∀ x : E4, (M : ℝ) ≤ ‖x‖ → f x = 0 := fun x hx => by
      apply image_eq_zero_of_notMem_tsupport; intro hm
      have hlt := Metric.mem_ball.mp (hr₀ hm); rw [dist_zero_right] at hlt; linarith
    -- Active finite set of slots `S_M = {⟨R, i⟩ | R < M}`!
    let S_M : Finset Slot := (Finset.range M).sigma fun R => Finset.univ
    let K_start : ℕ := (S_M.image fun s => enc s + 1).fold max 0 id
    -- For `k ≥ K_start`, every `s ∈ S_M` has `k = (k - (enc s + 1)) + (enc s + 1)`!
    -- For each `k`, split `∑' i : (Z (φ k)).Site, f ((Z (φ k)).pos i)` over `s ∈ S_M`!
    have hZ_split : ∀ k : ℕ,
        (∑' i : (Z (φ k)).Site, f ((Z (φ k)).pos i)) =
          ∑ s ∈ S_M,
            match slot (φ k) s with
            | none => 0
            | some l => ∑' n : Fin 2 → ℤ,
                f (embed4 (o_min (φ k) l + shift2 (b_red (φ k) l) n) ((D (φ k)).transverse l)) := by
      intro k
      -- First rewrite `∑' i` as sum over layers `l` in shells `R < M` (which is the image of `slot (φ k)` on `S_M`)!
      have hfin_supp : {i : (Z (φ k)).Site | f ((Z (φ k)).pos i) ≠ 0}.Finite :=
        ((Z (φ k)).finite (M : ℝ)).subset fun i hi => by
          change ‖(Z (φ k)).pos i‖ < (M : ℝ)
          by_contra hge; push Not at hge; exact hi (hf0 _ hge)
      have hsum_Z : Summable fun i : (Z (φ k)).Site => f ((Z (φ k)).pos i) :=
        summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun i hi => by
          by_contra hne; exact hi ((Set.Finite.mem_toFinset hfin_supp).mpr hne)
      -- Reindex via `(D (φ k)).label : Layer × (Fin 2 → ℤ) ≃ Site`, then reindex each layer's lattice via `R_red`!
      rw [← (D (φ k)).label.tsum_eq]
      have hsum_prod : Summable fun p : (D (φ k)).Layer × (Fin 2 → ℤ) => f ((Z (φ k)).pos ((D (φ k)).label p)) :=
        (D (φ k)).label.summable_iff.mpr hsum_Z
      rw [hsum_prod.tsum_prod' (fun l => hsum_prod.comp_injective (i := fun n => (l, n)) (fun _ _ h => (Prod.mk.inj h).2))]
      -- Each layer `l` has `∑' n, f(offset + shift2 basis n, y) = ∑' n, f(o_min + shift2 b_red n, y)`!
      have hlayer_reidx : ∀ l : (D (φ k)).Layer,
          (∑' n : Fin 2 → ℤ, f ((Z (φ k)).pos ((D (φ k)).label (l, n)))) =
            ∑' n : Fin 2 → ℤ,
              f (embed4 (o_min (φ k) l + shift2 (b_red (φ k) l) n) ((D (φ k)).transverse l)) := by
        intro l
        -- Bijection `σ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ)` with `shift2 b_red n = shift2 basis (σ n)`
        have hbij : ∃ σ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ), ∀ n,
            o_min (φ k) l + shift2 (b_red (φ k) l) n =
              (D (φ k)).offset l + shift2 ((D (φ k)).basis l) (σ n) := by
          have h1 : ∀ n, ∃ m, shift2 (b_red (φ k) l) n = shift2 ((D (φ k)).basis l) m := fun n => by
            have : shift2 (b_red (φ k) l) n ∈ Lattice2 ((D (φ k)).basis l) := by
              rw [← (R_red (φ k) l).gen]; exact ⟨n, rfl⟩
            obtain ⟨m, hm⟩ := this; exact ⟨m, hm.symm⟩
          have h2 : ∀ m, ∃ n, shift2 ((D (φ k)).basis l) m = shift2 (b_red (φ k) l) n := fun m => by
            have : shift2 ((D (φ k)).basis l) m ∈ Lattice2 (b_red (φ k) l) := by
              rw [(R_red (φ k) l).gen]; exact ⟨m, rfl⟩
            obtain ⟨n, hn⟩ := this; exact ⟨n, hn.symm⟩
          choose g1 hg1 using h1
          choose g2 hg2 using h2
          have hinj_b : Function.Injective (shift2 ((D (φ k)).basis l)) := fun a b hab => by
            have h0 : shift2 ((D (φ k)).basis l) (a - b) = 0 := by
              simp only [shift2, Pi.sub_apply, Int.cast_sub, sub_smul]
              have : ((a 0 : ℝ) • (D (φ k)).basis l 0 + (a 1 : ℝ) • (D (φ k)).basis l 1) -
                  ((b 0 : ℝ) • (D (φ k)).basis l 0 + (b 1 : ℝ) • (D (φ k)).basis l 1) = 0 := sub_eq_zero.mpr hab
              rw [← this]; abel
            have hli := Fintype.linearIndependent_iff.mp ((D (φ k)).indep l)
            have hlin : ∑ i : Fin 2, (((a - b) i : ℝ)) • (D (φ k)).basis l i = 0 := by
              simpa [shift2, Fin.sum_univ_two] using h0
            ext i; have : ((a - b) i : ℝ) = 0 := hli _ hlin i
            have : (a - b) i = 0 := by exact_mod_cast this
            exact sub_eq_zero.mp this
          have hinj_r : Function.Injective (shift2 (b_red (φ k) l)) := fun a b hab => by
            have h0 : shift2 (b_red (φ k) l) (a - b) = 0 := by
              simp only [shift2, Pi.sub_apply, Int.cast_sub, sub_smul]
              have : ((a 0 : ℝ) • b_red (φ k) l 0 + (a 1 : ℝ) • b_red (φ k) l 1) -
                  ((b 0 : ℝ) • b_red (φ k) l 0 + (b 1 : ℝ) • b_red (φ k) l 1) = 0 := sub_eq_zero.mpr hab
              rw [← this]; abel
            have hli := Fintype.linearIndependent_iff.mp (R_red (φ k) l).indep
            have hlin : ∑ i : Fin 2, (((a - b) i : ℝ)) • b_red (φ k) l i = 0 := by
              simpa [shift2, Fin.sum_univ_two] using h0
            ext i; have : ((a - b) i : ℝ) = 0 := hli _ hlin i
            have : (a - b) i = 0 := by exact_mod_cast this
            exact sub_eq_zero.mp this
          let e0 : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
            { toFun := g1
              invFun := g2
              left_inv := fun n => hinj_r (by rw [← hg2, ← hg1])
              right_inv := fun m => hinj_b (by rw [← hg1, ← hg2]) }
          refine ⟨e0.trans (Equiv.addLeft (n_min (φ k) l)), fun n => ?_⟩
          change (D (φ k)).offset l + shift2 ((D (φ k)).basis l) (n_min (φ k) l) + shift2 (b_red (φ k) l) n =
            (D (φ k)).offset l + shift2 ((D (φ k)).basis l) (n_min (φ k) l + g1 n)
          have hadd : shift2 ((D (φ k)).basis l) (n_min (φ k) l + g1 n) =
              shift2 ((D (φ k)).basis l) (n_min (φ k) l) + shift2 ((D (φ k)).basis l) (g1 n) := by
            simp only [shift2, Pi.add_apply, Int.cast_add, add_smul]; abel
          rw [hadd, ← hg1 n, add_assoc]
        obtain ⟨σ, hσ⟩ := hbij
        rw [← σ.tsum_eq]
        refine tsum_congr fun n => ?_
        rw [(D (φ k)).sites, hor (φ k), ← hσ n]; rfl
      simp_rw [hlayer_reidx]
      -- Only layers in `S_M` have nonzero sum!
      let ActiveL : Finset (D (φ k)).Layer := S_M.biUnion fun s => (slot (φ k) s).toFinset
      rw [tsum_eq_sum (s := ActiveL)]
      · -- Rewrite `∑ l ∈ ActiveL` as `∑ s ∈ S_M` using injectivity of `slot (φ k)`!
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun s _ => ?_
          cases h : slot (φ k) s <;> simp
        · intro s₁ _ s₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro l h1 h2
          simp only [Option.mem_toFinset] at h1 h2
          exact hne (hslot_inj (φ k) s₁ s₂ l h1 h2)
      · intro l hl
        have hterm0 : ∀ n : Fin 2 → ℤ,
            f (embed4 (o_min (φ k) l + shift2 (b_red (φ k) l) n) ((D (φ k)).transverse l)) = 0 := fun n => by
          apply hf0
          obtain ⟨s, hs⟩ := hslot_surj (φ k) l
          have hs_not : s ∉ S_M := fun hm => hl (Finset.mem_biUnion.mpr ⟨s, hm, by simp [hs]⟩)
          have hsM : M ≤ s.1 := by
            by_contra hlt; push Not at hlt
            exact hs_not (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩)
          have hmem : shift2 (b_red (φ k) l) n ∈ Lattice2 ((D (φ k)).basis l) :=
            (R_red (φ k) l).gen.subset ⟨n, rfl⟩
          obtain ⟨m, hm⟩ := hmem
          have hge_d : d_min (φ k) l ≤ ‖embed4 (o_min (φ k) l + shift2 (b_red (φ k) l) n) ((D (φ k)).transverse l)‖ := by
            rw [← hm]
            have hsum : o_min (φ k) l + shift2 ((D (φ k)).basis l) m =
                (D (φ k)).offset l + shift2 ((D (φ k)).basis l) (n_min (φ k) l + m) := by
              simp only [o_min, shift2, Pi.add_apply, Int.cast_add, add_smul]; abel
            rw [hsum]; exact hn_min (φ k) l _
          have h1 : (M : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast hsM
          linarith [(hslot_shell (φ k) s.1 s.2 l hs).1, hge_d]
        simp_rw [hterm0, tsum_zero]
    -- Similarly split `∑' i : Y.Site, f (Y.pos i)` over `s ∈ S_M`!
    have hY_split : (∑' i : Y.Site, f (Y.pos i)) =
        ∑ s ∈ S_M,
          if h : IsSurv s then
            ∑' n : Fin 2 → ℤ, f (embed4 ((limT ⟨s, h⟩).2.1 + shift2 (limT ⟨s, h⟩).2.2 n) (limT ⟨s, h⟩).1)
          else 0 := by
      have hfin_supp : {i : Y.Site | f (Y.pos i) ≠ 0}.Finite :=
        (Y.finite (M : ℝ)).subset fun i hi => by
          change ‖Y.pos i‖ < (M : ℝ)
          by_contra hge; push Not at hge; exact hi (hf0 _ hge)
      have hsum_Y : Summable fun i : Y.Site => f (Y.pos i) :=
        summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun i hi => by
          by_contra hne; exact hi ((Set.Finite.mem_toFinset hfin_supp).mpr hne)
      rw [hsum_Y.tsum_prod' (fun s => hsum_Y.comp_injective (i := fun n => (s, n)) (fun _ _ h => (Prod.mk.inj h).2))]
      let SurvM : Finset Surv := (S_M.attach).biUnion fun ⟨s, _⟩ =>
        if h : IsSurv s then {⟨s, h⟩} else ∅
      rw [tsum_eq_sum (s := SurvM)]
      · rw [Finset.sum_biUnion]
        · rw [← Finset.sum_attach S_M]
          refine Finset.sum_congr rfl fun ⟨s, _⟩ _ => ?_
          by_cases h : IsSurv s
          · dsimp only; simp only [dite_eq_left h, Finset.sum_singleton]; rfl
          · dsimp only; simp only [dite_eq_right h, Finset.sum_empty]
        · intro ⟨s₁, _⟩ _ ⟨s₂, _⟩ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro x h1 h2
          split_ifs at h1 with hs1 <;> split_ifs at h2 with hs2
          · simp only [Finset.mem_singleton] at h1 h2
            exact hne (Subtype.ext (congrArg (Subtype.val : Surv → Slot) (h1.symm.trans h2)))
          · simp at h2
          · simp at h1
          · simp at h1
      · intro s hs
        have hterm0 : ∀ n : Fin 2 → ℤ,
            f (Y.pos (s, n)) = 0 := fun n => by
          apply hf0
          have hs_not : s.1 ∉ S_M := fun hm =>
            hs (Finset.mem_biUnion.mpr ⟨⟨s.1, hm⟩, Finset.mem_attach _ _, by dsimp only; rw [dite_eq_left s.2]; exact Finset.mem_singleton_self _⟩)
          have hsM : M ≤ s.1.1 := by
            by_contra hlt; push Not at hlt
            exact hs_not (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_univ _⟩)
          have h1 : (M : ℝ) ≤ (s.1.1 : ℝ) := by exact_mod_cast hsM
          linarith [hlim_dist_ge s n]
        simp_rw [hterm0, tsum_zero]
    -- Show each slot `s ∈ S_M` converges termwise!
    simp_rw [hZ_split, hY_split]
    refine tendsto_sum_finset S_M fun s _ => ?_
    by_cases hs : IsSurv s
    · rw [dite_eq_left hs]
      let s' : Surv := ⟨s, hs⟩
      -- Uniform Cramer box `N_box` valid for ALL `k ≥ enc s + 1` AND for the limit `limT s'`!
      set ha_lo : ℝ := Real.sqrt 3 / 2 * (δR s.1) ^ 2
      have ha_lo_pos : 0 < ha_lo := by dsimp [ha_lo]; positivity
      have hMR_nn : 0 ≤ MR s.1 := by dsimp [MR]; positivity
      let B_box : ℝ := ((M : ℝ) + ((s.1 + 1 : ℕ) : ℝ)) * (2 * MR s.1) / ha_lo + 1
      let N_box : ℕ := Nat.ceil (max 0 B_box)
      let box : Finset (Fin 2 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N_box : ℤ)) (N_box : ℤ)
      have hbox_cut : ∀ (u : LayerTuple),
          ‖u.2.1‖ ≤ ((s.1 + 1 : ℕ) : ℝ) → ‖u.2.2 0‖ ≤ MR s.1 → ‖u.2.2 1‖ ≤ MR s.1 →
          ha_lo ≤ area2 u.2.2 →
          (∑' n : Fin 2 → ℤ, f (embed4 (u.2.1 + shift2 u.2.2 n) u.1)) =
            ∑ n ∈ box, f (embed4 (u.2.1 + shift2 u.2.2 n) u.1) := fun u hu_o hu_b0 hu_b1 hu_area =>
        cramer_box_cut (Nat.cast_nonneg M) (Nat.cast_nonneg (s.1 + 1)) hMR_nn ha_lo_pos hf0
          u hu_o hu_b0 hu_b1 hu_area
      -- Shift index by `enc s + 1` via `tendsto_add_atTop_iff_nat`!
      rw [← tendsto_add_atTop_iff_nat (enc s + 1)]
      have hlim_o : ‖(limT s').2.1‖ ≤ ((s.1 + 1 : ℕ) : ℝ) := by
        have hc : Continuous (fun u : LayerTuple => ‖u.2.1‖) :=
          continuous_norm.comp (continuous_fst.comp continuous_snd)
        refine le_of_tendsto (hc.continuousAt.tendsto.comp (hlimT_spec s').2.1) (Filter.Eventually.of_forall fun k => ?_)
        obtain ⟨l, hl⟩ := (hlimT_spec s').1 k
        dsimp only [Function.comp_apply, tup]; rw [hl]
        exact (hbox_mem _ s l hl).2.1
      rw [hbox_cut (limT s') hlim_o (hlimT_spec s').2.2.2.2.2.1 (hlimT_spec s').2.2.2.2.2.2 (hlimT_spec s').2.2.1]
      have hmain : Tendsto (fun k => ∑ n ∈ box, f (embed4 ((tup (φ (k + (enc s + 1))) s (limT s')).2.1 +
            shift2 (tup (φ (k + (enc s + 1))) s (limT s')).2.2 n)
          (tup (φ (k + (enc s + 1))) s (limT s')).1)) atTop
          (𝓝 (∑ n ∈ box, f (embed4 ((limT s').2.1 + shift2 (limT s').2.2 n) (limT s').1))) := by
        refine tendsto_sum_finset box fun n _ => ?_
        have hcont_n : Continuous (fun u : LayerTuple => f (embed4 (u.2.1 + shift2 u.2.2 n) u.1)) := by
          have h2 : Continuous (fun u : LayerTuple => embed4 (u.2.1 + shift2 u.2.2 n) u.1) := by
            unfold embed4 shift2; fun_prop
          exact hf_cont.comp h2
        exact hcont_n.continuousAt.tendsto.comp (hlimT_spec s').2.1
      refine hmain.congr fun k => ?_
      obtain ⟨l, hl⟩ := (hlimT_spec s').1 k
      dsimp only [tup]
      rw [hl]
      have hb := hbox_mem _ s l hl
      exact (hbox_cut ((D (φ (k + (enc s + 1)))).transverse l, o_min (φ (k + (enc s + 1))) l, b_red (φ (k + (enc s + 1))) l)
        hb.2.1 hb.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1).symm
    · rw [dite_eq_right hs]
      have hnone : ∀ k, slot (φ (k + (enc s + 1))) s = none := (hslot_dich s).resolve_right hs
      rw [← tendsto_add_atTop_iff_nat (enc s + 1)]
      refine tendsto_const_nhds.congr fun k => ?_
      simp [hnone k]
  -- Step 5: Package the layer convergence witnesses for every `s : D_Y.Layer`!
  refine ⟨φ, Y, D_Y, hφ_mono, rfl, hVague, ?_, fun s => ?_⟩
  · intro tag htag
    -- A marked layer meeting the unit ball must occupy a slot of shell zero.
    have hfinite : ∀ k, ∃ i : Fin (C (0 + 1)),
        slot (φ k) ⟨0, i⟩ = some (tag (φ k)) := by
      intro k
      obtain ⟨n, hn⟩ := htag (φ k)
      rw [(D _).sites, hor] at hn
      have hlt : d_min (φ k) (tag (φ k)) < 1 :=
        (hn_min _ _ n).trans_lt hn
      obtain ⟨⟨R, i⟩, hi⟩ := hslot_surj (φ k) (tag (φ k))
      have hR : (R : ℝ) < 1 := (hslot_shell _ R i _ hi).1.trans_lt hlt
      have hzero : R = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast hR))
      subst R
      exact ⟨i, hi⟩
    -- One slot is tagged infinitely often, hence survives the diagonal extraction.
    obtain ⟨i, hi⟩ := (frequently_exists (l := atTop)).mp (Eventually.of_forall hfinite).frequently
    let u : Slot := ⟨0, i⟩
    have hsurv : IsSurv u := by
      refine (hslot_dich u).resolve_left fun hnone => ?_
      obtain ⟨k, hk, hle⟩ := (hi.and_eventually (eventually_ge_atTop (enc u + 1))).exists
      obtain ⟨m, rfl⟩ : ∃ m, k = m + (enc u + 1) :=
        ⟨k - (enc u + 1), (Nat.sub_add_cancel hle).symm⟩
      cases hk.symm.trans (hnone m)
    let s : Surv := ⟨u, hsurv⟩
    obtain ⟨q, hq, htagged⟩ := extraction_of_frequently_atTop hi
    refine ⟨q, s, fun k => b_red (φ (q k)) (tag (φ (q k))), hq, ?_, ?_, ?_⟩
    · exact fun k => (R_red (φ (q k)) (tag (φ (q k)))).indep
    · exact fun k => (R_red (φ (q k)) (tag (φ (q k)))).gen
    · have ht : Tendsto (fun k => tup (φ k) u (limT s)) atTop (𝓝 (limT s)) := by
        rw [← tendsto_add_atTop_iff_nat (enc u + 1)]
        exact (hlimT_spec s).2.1
      have hb := ((continuous_snd.comp continuous_snd).continuousAt.tendsto).comp
        (ht.comp hq.tendsto_atTop)
      refine hb.congr fun k => ?_
      dsimp only [Function.comp_apply, tup, u]
      rw [htagged k]
  choose lk hlk using (hlimT_spec s).1
  refine ⟨enc s.1 + 1, lk, fun k => b_red (φ (k + (enc s.1 + 1))) (lk k),
    fun k => o_min (φ (k + (enc s.1 + 1))) (lk k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact (R_red _ (lk k)).gen
  · intro k; exact hR_area _ (lk k)
  · intro k
    refine ⟨n_min _ (lk k), ?_⟩
    dsimp [o_min]; abel
  · have h1 := (continuous_fst.continuousAt.tendsto).comp (hlimT_spec s).2.1
    refine h1.congr fun k => ?_
    dsimp only [Function.comp_apply, tup]; rw [hlk k]
  · have h1 := ((continuous_fst.comp continuous_snd).continuousAt.tendsto).comp (hlimT_spec s).2.1
    refine h1.congr fun k => ?_
    dsimp only [Function.comp_apply, tup]; rw [hlk k]
  · have h1 := ((continuous_snd.comp continuous_snd).continuousAt.tendsto).comp (hlimT_spec s).2.1
    refine h1.congr fun k => ?_
    dsimp only [Function.comp_apply, tup]; rw [hlk k]

/-- Original unmarked compactness statement, by forgetting the extra conclusion. -/
theorem exists_layer_subseq_limit
    (Z : ℕ → Config) (D : ∀ k, PlanarLayerDecomp (Z k))
    (hor : ∀ k, (D k).orient = LinearIsometryEquiv.refl ℝ E4)
    (harea_bd : ∀ k l, area2 ((D k).basis l) ≤ 8)
    (C : ℕ → ℕ) (hwin : ∀ (R : ℕ) (k : ℕ), ((Z k).window (R : ℝ)).card ≤ C R) :
    ∃ (φ : ℕ → ℕ) (Y : Config) (D_Y : PlanarLayerDecomp Y),
      StrictMono φ ∧
      D_Y.orient = LinearIsometryEquiv.refl ℝ E4 ∧
      Config.Vague (fun k => Z (φ k)) Y ∧
      (∀ l : D_Y.Layer,
        ∃ (N₀ : ℕ) (lk : ∀ k, (D (φ (k + N₀))).Layer) (bk : ℕ → Frame2) (ok : ℕ → E2),
          (∀ k, Lattice2 (bk k) = Lattice2 ((D (φ (k + N₀))).basis (lk k))) ∧
          (∀ k, area2 (bk k) = area2 ((D (φ (k + N₀))).basis (lk k))) ∧
          (∀ k, ok k - (D (φ (k + N₀))).offset (lk k) ∈ Lattice2 ((D (φ (k + N₀))).basis (lk k))) ∧
          Tendsto (fun k => (D (φ (k + N₀))).transverse (lk k)) atTop (𝓝 (D_Y.transverse l)) ∧
          Tendsto ok atTop (𝓝 (D_Y.offset l)) ∧
          Tendsto bk atTop (𝓝 (D_Y.basis l))) := by
  obtain ⟨φ, Y, B, hφ, horY, hv, _, hB⟩ :=
    exists_layer_subseq_limit_with_tag Z D hor harea_bd C hwin
  exact ⟨φ, Y, B, hφ, horY, hv, hB⟩

end Layers.Extraction.LayerCompact
