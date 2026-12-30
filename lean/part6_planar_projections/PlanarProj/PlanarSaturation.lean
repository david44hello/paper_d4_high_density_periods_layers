-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanarProj.Lattice2D

/-!
# Section 2: Planar Saturation Argument

Elementary proof of Section 2 without Bochner's theorem or stationary random measures:
1. Centered-disk density `∑_{W_s} w_i / (π s²) → ρ` from the planar unit gap.
2. Packing energy upper bound `(3)` via direct Fourier inversion on finite windows + smooth cutoff.
3. Planar density lower bound `ρ ≥ α` for counting measures given `PlanarPackingCert` (used in Section 7.1).
4. Deterministic Fubini window-error average `→ 0` for both Case 1 and Case 2 of `(2)`.
5. Exact triangular-lattice classification (`N = y₀ + T`, `w = ρ / α`) whenever the window error
   vanishes on all centered disks.
-/

@[expose] public section
noncomputable section

namespace PlanarProj

open Real MeasureTheory Filter FourierTransform
open scoped InnerProductSpace SchwartzMap Topology Classical

/-- Nonnegative local window error on `t + D_R` measuring deviation of slot weights from `ρ / α`
and off-diagonal packing certificate energy. -/
def planarWindowError (f : 𝓢(E2, ℂ)) (ρ : ℝ) (P : PlanarWeighted) (R : ℝ) (t : E2) : ℝ :=
  (∑ i ∈ (P.translate (-t)).N.window R, |P.w i - ρ / alpha|) +
  ∑ i ∈ (P.translate (-t)).N.window R,
    ∑ j ∈ ((P.translate (-t)).N.window R).erase i,
      ((𝓕 f) (P.N.pos i - P.N.pos j)).re

/-! ### Elementary 2D Volume & Tail-Decay Helpers -/

private theorem volume_ball_e2 (x : E2) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  have hgam : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 1) = 1 := by
    have : (((2 : ℕ) : ℝ) / 2 + 1) = (1 : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, one_mul]
  rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : (∑ b ∈ t a ∪ s.biUnion t, f b) ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private theorem schwartz_e2_norm_decay (g : 𝓢(E2, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E2, ‖g x‖ ≤ C / (1 + ‖x‖ ^ 6) := by
  obtain ⟨C0, hC0⟩ := g.decay' 0 0
  obtain ⟨C6, hC6⟩ := g.decay' 6 0
  refine ⟨max 0 (C0 + C6), le_max_left _ _, fun x => ?_⟩
  have h0 : ‖g x‖ ≤ C0 := by
    have := hC0 x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this; exact this
  have h6 : ‖x‖ ^ 6 * ‖g x‖ ≤ C6 := by
    have := hC6 x; rw [norm_iteratedFDeriv_zero] at this; exact this
  rw [le_div_iff₀ (by positivity)]
  have : ‖g x‖ * (1 + ‖x‖ ^ 6) ≤ C0 + C6 := by linarith
  exact this.trans (le_max_right _ _)

/-- For a mass-bounded `PlanarWeighted` and any `g : 𝓢(E2, ℂ)`, the weighted sum of `‖g (pos i - t)‖`
over sites at distance `≥ R` from `t` is summable and decays uniformly as `C / (1 + R)`! -/
private theorem massBounded_tail_bound {P : PlanarWeighted} (hm : P.MassBounded) (g : 𝓢(E2, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : E2) (R : ℝ), 0 ≤ R →
      Summable (fun i : P.N.Site => if R ≤ ‖P.N.pos i - t‖ then P.w i * ‖g (P.N.pos i - t)‖ else 0) ∧
      (∑' i : P.N.Site, if R ≤ ‖P.N.pos i - t‖ then P.w i * ‖g (P.N.pos i - t)‖ else 0) ≤
        C / (1 + R) := by
  obtain ⟨M, hM0, hM⟩ := hm
  obtain ⟨Cg, hCg0, hCg⟩ := schwartz_e2_norm_decay g
  -- Use `PlanarWeighted.poly_mass_bound` on `P.translate (-t)`!
  -- Actually shell decomposition by integer shells `k ≤ ‖pos i - t‖ < k + 1`:
  -- mass in `window (k + 1)` of `P.translate (-t)` is `≤ C_M * (k + 2)^2`!
  have hpoly (t : E2) (k : ℕ) :
      ∑ i ∈ (P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ), P.w i ≤
        M * ((2 * (k + 2) + 1 : ℕ) : ℝ) ^ 2 := by
    let K : ℕ := k + 2
    let G : Finset (ℤ × ℤ) :=
      (Finset.Icc (-(K : ℤ)) (K : ℤ)) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))
    have hsub : (P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ) ⊆
        G.biUnion fun p => (P.N.translate (-t - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1 := by
      intro i hi
      rw [Config2.mem_window] at hi
      have hni : ‖P.N.pos i - t‖ < ((k + 1 : ℕ) : ℝ) := by
        change ‖P.N.pos i + -t‖ < ((k + 1 : ℕ) : ℝ) at hi
        rwa [← sub_eq_add_neg] at hi
      let w : E2 := P.N.pos i - t
      let p0 : ℤ := ⌊w 0 + 1 / 2⌋
      let p1 : ℤ := ⌊w 1 + 1 / 2⌋
      refine Finset.mem_biUnion.mpr ⟨(p0, p1), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩
        · have hw0 : |w 0| ≤ ((k + 1 : ℕ) : ℝ) := by
            have h1 := PiLp.norm_apply_le w 0; rw [Real.norm_eq_abs] at h1; exact h1.trans hni.le
          have hK : ((k + 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith
          exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hw0).1]),
            Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hw0).2])⟩
        · have hw1 : |w 1| ≤ ((k + 1 : ℕ) : ℝ) := by
            have h1 := PiLp.norm_apply_le w 1; rw [Real.norm_eq_abs] at h1; exact h1.trans hni.le
          have hK : ((k + 1 : ℕ) : ℝ) + 1 ≤ (K : ℝ) := by dsimp only [K]; push_cast; linarith
          exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hw1).1]),
            Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hw1).2])⟩
      · refine Config2.mem_window.mpr ?_
        change ‖P.N.pos i + (-t - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])‖ < 1
        have hdiff : P.N.pos i + (-t - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]) =
            w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)] := by dsimp only [w]; abel
        rw [hdiff]
        have h0 : |w 0 - (p0 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [p0]; linarith [Int.floor_le (w.ofLp 0 + 1 / 2)],
          by dsimp only [p0]; linarith [Int.lt_floor_add_one (w.ofLp 0 + 1 / 2)]⟩
        have h1 : |w 1 - (p1 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [p1]; linarith [Int.floor_le (w.ofLp 1 + 1 / 2)],
          by dsimp only [p1]; linarith [Int.lt_floor_add_one (w.ofLp 1 + 1 / 2)]⟩
        have hsq : ‖w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]‖ ^ 2 ≤ 1 / 2 := by
          rw [norm_sq_e2]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2]
        nlinarith [norm_nonneg (w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])]
    have hcardG : (G.card : ℝ) = ((2 * K + 1 : ℕ) : ℝ) ^ 2 := by
      have hI : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
        rw [Int.card_Icc]; omega
      simp [G, Finset.card_product, hI, sq]
    calc (∑ i ∈ (P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ), P.w i)
        ≤ ∑ i ∈ G.biUnion (fun p => (P.N.translate (-t - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1), P.w i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => P.w_nonneg _
      _ ≤ ∑ p ∈ G, ∑ i ∈ (P.N.translate (-t - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1, P.w i :=
          sum_biUnion_le_of_nonneg fun _ => P.w_nonneg _
      _ ≤ ∑ _p ∈ G, M := Finset.sum_le_sum fun p _ => hM _
      _ = (G.card : ℝ) * M := by simp
      _ = M * ((2 * (k + 2) + 1 : ℕ) : ℝ) ^ 2 := by rw [hcardG]; ring
  have hsum_nat : Summable (fun k : ℕ => ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) := by
    have h1 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have h0 : Summable (fun k : ℕ => if k = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk =>
        ite_eq_right (fun h => hk (Finset.mem_singleton.mpr h))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (h1.add h0)
    by_cases hk : k = 0
    · simp [hk]
    · simp only [ite_eq_right hk, add_zero]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr hk)) (by linarith)
  let S2 : ℝ := ∑' k : ℕ, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  refine ⟨300 * Cg * M * S2, by positivity, fun t R hR => ?_⟩
  -- Bound each site `i` by its shell `k = ⌊‖pos i - t‖⌋₊`.
  have hshell_le (k : ℕ) :
      (∑ i ∈ ((P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ)).filter (fun i => (k : ℝ) ≤ ‖P.N.pos i - t‖ ∧ R ≤ ‖P.N.pos i - t‖),
        (1 + R) * (P.w i * ‖g (P.N.pos i - t)‖)) ≤
      300 * Cg * M * ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ := by
    have hterm (i : P.N.Site) (hi : i ∈ ((P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ)).filter
        (fun i => (k : ℝ) ≤ ‖P.N.pos i - t‖ ∧ R ≤ ‖P.N.pos i - t‖)) :
        (1 + R) * (P.w i * ‖g (P.N.pos i - t)‖) ≤
          P.w i * (Cg * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6)) := by
      rcases Finset.mem_filter.mp hi with ⟨hwin, hk_le, hR_le⟩
      have hlt : ‖P.N.pos i - t‖ < ((k + 1 : ℕ) : ℝ) := by
        have h1 := Config2.mem_window.mp hwin
        change ‖P.N.pos i + -t‖ < _ at h1; rwa [← sub_eq_add_neg] at h1
      have h1R : 1 + R ≤ (k : ℝ) + 2 := by push_cast at hlt; linarith
      have h6 : 1 + (k : ℝ) ^ 6 ≤ 1 + ‖P.N.pos i - t‖ ^ 6 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 6; linarith
      have hg_le : ‖g (P.N.pos i - t)‖ ≤ Cg / (1 + (k : ℝ) ^ 6) :=
        (hCg _).trans (div_le_div_of_nonneg_left hCg0 (by positivity) h6)
      have hmul : (1 + R) * ‖g (P.N.pos i - t)‖ ≤ Cg * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6) := by
        calc (1 + R) * ‖g (P.N.pos i - t)‖
            ≤ ((k : ℝ) + 2) * (Cg / (1 + (k : ℝ) ^ 6)) :=
              mul_le_mul h1R hg_le (norm_nonneg _) (by positivity)
          _ = Cg * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6) := by ring
      have := mul_le_mul_of_nonneg_left hmul (P.w_nonneg i)
      linarith
    calc (∑ i ∈ ((P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ)).filter
            (fun i => (k : ℝ) ≤ ‖P.N.pos i - t‖ ∧ R ≤ ‖P.N.pos i - t‖),
            (1 + R) * (P.w i * ‖g (P.N.pos i - t)‖))
        ≤ ∑ i ∈ ((P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ)).filter
            (fun i => (k : ℝ) ≤ ‖P.N.pos i - t‖ ∧ R ≤ ‖P.N.pos i - t‖),
            P.w i * (Cg * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6)) := Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ (P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ),
            P.w i * (Cg * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (P.w_nonneg _) (by positivity)
      _ = (∑ i ∈ (P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ), P.w i) *
            (Cg * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (M * ((2 * (k + 2) + 1 : ℕ) : ℝ) ^ 2) * (Cg * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6)) :=
          mul_le_mul_of_nonneg_right (hpoly t k) (by positivity)
      _ ≤ 300 * Cg * M * ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ := by
          have hrat : ((2 * (k + 2) + 1 : ℕ) : ℝ) ^ 2 * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6) ≤
              300 * ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ := by
            rw [div_le_iff₀ (by positivity), mul_assoc, mul_comm _ (1 + (k : ℝ) ^ 6),
              ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
            push_cast
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have hpow (m : ℕ) (hm : m ≤ 6) : (k : ℝ) ^ m ≤ 1 + (k : ℝ) ^ 6 := by
              by_cases h1 : (k : ℝ) ≤ 1
              · linarith [pow_le_one₀ hk_nn h1 (n := m), pow_nonneg hk_nn 6]
              · push Not at h1
                linarith [pow_le_pow_right₀ h1.le hm]
            have h1 := hpow 1 (by omega); have h2 := hpow 2 (by omega)
            have h3 := hpow 3 (by omega); have h4 := hpow 4 (by omega); have h5 := hpow 5 (by omega)
            simp only [pow_one] at h1
            nlinarith
          have hrew : (M * ((2 * (k + 2) + 1 : ℕ) : ℝ) ^ 2) * (Cg * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6)) =
              (Cg * M) * (((2 * (k + 2) + 1 : ℕ) : ℝ) ^ 2 * ((k : ℝ) + 2) / (1 + (k : ℝ) ^ 6)) := by ring
          rw [hrew]
          have := mul_le_mul_of_nonneg_left hrat (mul_nonneg hCg0 hM0)
          linarith
  -- Sum over finite sets `F : Finset P.N.Site` to deduce summability and the `tsum` bound!
  have hsum_shells : Summable (fun k : ℕ => 300 * Cg * M * ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) :=
    hsum_nat.mul_left _
  have htsum_shells : (∑' k : ℕ, 300 * Cg * M * ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹) = 300 * Cg * M * S2 :=
    tsum_mul_left
  have hfin_le (F : Finset P.N.Site) :
      (∑ i ∈ F, (if R ≤ ‖P.N.pos i - t‖ then P.w i * ‖g (P.N.pos i - t)‖ else 0) * (1 + R)) ≤
      300 * Cg * M * S2 := by
    let K : ℕ := F.sup (fun i => Nat.floor ‖P.N.pos i - t‖) + 1
    let shell (k : ℕ) : Finset P.N.Site :=
      ((P.N.translate (-t)).window ((k + 1 : ℕ) : ℝ)).filter
        (fun i => (k : ℝ) ≤ ‖P.N.pos i - t‖ ∧ R ≤ ‖P.N.pos i - t‖)
    have hF_sub : F.filter (fun i => R ≤ ‖P.N.pos i - t‖) ⊆ (Finset.range K).biUnion shell := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiF, hRi⟩
      let k := Nat.floor ‖P.N.pos i - t‖
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by
        have := Finset.le_sup (f := fun i => Nat.floor ‖P.N.pos i - t‖) hiF; omega), ?_⟩
      refine Finset.mem_filter.mpr ⟨Config2.mem_window.mpr ?_, Nat.floor_le (norm_nonneg _), hRi⟩
      change ‖P.N.pos i + -t‖ < ((k + 1 : ℕ) : ℝ)
      rw [← sub_eq_add_neg]; push_cast; exact Nat.lt_floor_add_one _
    calc (∑ i ∈ F, (if R ≤ ‖P.N.pos i - t‖ then P.w i * ‖g (P.N.pos i - t)‖ else 0) * (1 + R))
        = ∑ i ∈ F.filter (fun i => R ≤ ‖P.N.pos i - t‖), (1 + R) * (P.w i * ‖g (P.N.pos i - t)‖) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ => ?_; split <;> ring
      _ ≤ ∑ i ∈ (Finset.range K).biUnion shell, (1 + R) * (P.w i * ‖g (P.N.pos i - t)‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ =>
            mul_nonneg (by positivity) (mul_nonneg (P.w_nonneg _) (norm_nonneg _))
      _ ≤ ∑ k ∈ Finset.range K, ∑ i ∈ shell k, (1 + R) * (P.w i * ‖g (P.N.pos i - t)‖) :=
          sum_biUnion_le_of_nonneg fun _ =>
            mul_nonneg (by positivity) (mul_nonneg (P.w_nonneg _) (norm_nonneg _))
      _ ≤ ∑ k ∈ Finset.range K, 300 * Cg * M * ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun k _ => hshell_le k
      _ ≤ ∑' k : ℕ, 300 * Cg * M * ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ :=
          hsum_shells.sum_le_tsum (Finset.range K) fun _ _ => by positivity
      _ = 300 * Cg * M * S2 := htsum_shells
  have hsummable : Summable (fun i : P.N.Site =>
      (if R ≤ ‖P.N.pos i - t‖ then P.w i * ‖g (P.N.pos i - t)‖ else 0) * (1 + R)) :=
    summable_of_sum_le (fun i => by split <;> [exact mul_nonneg (mul_nonneg (P.w_nonneg i) (norm_nonneg _)) (by positivity); exact by simp]) hfin_le
  have hsummable0 : Summable (fun i : P.N.Site =>
      if R ≤ ‖P.N.pos i - t‖ then P.w i * ‖g (P.N.pos i - t)‖ else 0) := by
    have h1 := hsummable.mul_right ((1 + R)⁻¹)
    refine h1.congr fun i => ?_
    field_simp [(by positivity : 1 + R ≠ 0)]
  refine ⟨hsummable0, ?_⟩
  rw [le_div_iff₀ (by positivity), ← tsum_mul_right]
  exact hsummable.tsum_le_of_sum_le hfin_le

/-- A mass-bounded weighted atomic measure with planar unit gap `ρ` has centered-disk intensity `ρ`. -/
theorem planar_density_of_gap {P : PlanarWeighted} {ρ : ℝ}
    (hm : P.MassBounded) (hg : P.UnitGap ρ) :
    Tendsto (fun s : ℝ => (∑ i ∈ P.N.window s, P.w i) / (Real.pi * s ^ 2))
      atTop (𝓝 ρ) := by
  obtain ⟨φ, hφc, hφs, hφ0, hφF, _⟩ := positive_probe_2d (r := 1) zero_lt_one
  let K : E2 → ℝ := fun x => ((𝓕 φ) x).re
  have hK_nn (x : E2) : 0 ≤ K x := (hφF x).2
  have hK_int : Integrable K volume := (Complex.reCLM.integrable_comp ((𝓕 φ).integrable (μ := volume)))
  have hK_mass : (∫ x : E2, K x) = 1 := by
    let Fφ : 𝓢(E2, ℂ) := 𝓕 φ
    have hinv : (𝓕⁻ Fφ : 𝓢(E2, ℂ)) 0 = φ 0 :=
      congrArg (fun F : 𝓢(E2, ℂ) => F 0) (FourierTransform.fourierInv_fourier_eq φ)
    have h0 : (𝓕⁻ Fφ : 𝓢(E2, ℂ)) 0 = ∫ x : E2, Fφ x := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq (Fφ : E2 → ℂ) 0]
      simp
    rw [h0, hφ0] at hinv
    have hre := congrArg Complex.re hinv
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM (Fφ.integrable (μ := volume))
    rw [Complex.one_re] at hre
    simpa [K, Fφ, Complex.reCLM_apply] using hcomm.trans hre
  -- For every `t : E2`, `HasSum (fun i => P.w i * K (P.N.pos i - t)) ρ`!
  have hgap_t (t : E2) : HasSum (fun i : P.N.Site => P.w i * K (P.N.pos i - t)) ρ := by
    have ht := (hg.translate (-t)) φ hφc hφs
    have hre := Complex.reCLM.hasSum ht
    rw [hφ0, mul_one, Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine hre.congr_fun fun i => ?_
    simp [K, PlanarWeighted.translate, Config2.translate, Complex.reCLM_apply, Complex.mul_re, sub_eq_add_neg]
  -- Tail mass of `K` outside `B_R(0)` tends to `0`, and tail sum of `P` against `K` decays as `C / (1 + R)`!
  obtain ⟨Ctail, hCtail0, hCtail⟩ := massBounded_tail_bound hm (𝓕 φ)
  have hK_tail : Tendsto (fun R : ℝ => ∫ x in Metric.ball (0 : E2) R, K x) atTop (𝓝 1) := by
    rw [← hK_mass]
    have hlim : Tendsto (fun R : ℝ => ∫ x : E2, (Metric.ball (0 : E2) R).indicator K x) atTop
        (𝓝 (∫ x : E2, K x)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence K ?_ ?_ hK_int ?_
      · exact Eventually.of_forall fun R => (hK_int.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
      · exact Eventually.of_forall fun R => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hK_nn _) _)]
          exact Set.indicator_le_self' (fun _ _ => hK_nn _) x
      · refine Eventually.of_forall fun x => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ‖x‖] with R hR
        rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right]; exact hR)]
    exact hlim.congr fun R => MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet
  -- Use `Metric.tendsto_atTop`: given `ε > 0`, pick large `R`, then large `s`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hρ_nn : 0 ≤ ρ := (hgap_t 0).nonneg fun i => mul_nonneg (P.w_nonneg i) (hK_nn _)
  -- Pick `R ≥ 1` so `∫_{B_R} K ≥ 1 - δ` and `Ctail / (1 + R) ≤ ε / 4`.
  let δ : ℝ := min (1 / 2) (ε / (4 * (ρ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hR_ev := (hK_tail.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))).and
    (eventually_ge_atTop (max 1 (4 * Ctail / ε)))
  obtain ⟨R, hR_int, hR_ge⟩ := hR_ev.exists
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR_ge
  have hR_tail : Ctail / (1 + R) ≤ ε / 4 := by
    have h1 : 4 * Ctail / ε ≤ R := (le_max_right _ _).trans hR_ge
    rw [div_le_iff₀ (by positivity)]
    have h2 : 4 * Ctail ≤ R * ε := (div_le_iff₀ hε).mp h1
    nlinarith
  -- Step A: Upper bound for `s > 0`: `(1 - δ) * (∑_{window s} w_i) ≤ ρ * π (s + R)²`.
  have hupper (s : ℝ) (hs : 0 < s) :
      (1 - δ) * (∑ i ∈ P.N.window s, P.w i) ≤ ρ * (Real.pi * (s + R) ^ 2) := by
    have hint_i (i : P.N.Site) : IntegrableOn (fun t : E2 => P.w i * K (P.N.pos i - t))
        (Metric.ball (0 : E2) (s + R)) volume := by
      have hcont : Continuous (fun t : E2 => P.w i * K (P.N.pos i - t)) :=
        continuous_const.mul (Complex.continuous_re.comp ((𝓕 φ).continuous.comp (continuous_const.sub continuous_id)))
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (s + R))).mono_set Metric.ball_subset_closedBall
    have hfin_int : (∑ i ∈ P.N.window s, P.w i * ∫ t in Metric.ball (0 : E2) (s + R), K (P.N.pos i - t)) ≤
        ∫ t in Metric.ball (0 : E2) (s + R), ρ := by
      have hsum_eq : (∑ i ∈ P.N.window s, P.w i * ∫ t in Metric.ball (0 : E2) (s + R), K (P.N.pos i - t)) =
          ∫ t in Metric.ball (0 : E2) (s + R), ∑ i ∈ P.N.window s, P.w i * K (P.N.pos i - t) := by
        rw [MeasureTheory.integral_finsetSum _ fun i _ => hint_i i]
        refine Finset.sum_congr rfl fun i _ => (MeasureTheory.integral_const_mul _ _).symm
      rw [hsum_eq]
      refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrable_finsetSum _ fun i _ => hint_i i)
        (integrableOn_const (by rw [volume_ball_e2 0 (by linarith)]; exact ENNReal.ofReal_lt_top.ne))
        Metric.isOpen_ball.measurableSet fun t _ => ?_
      calc (∑ i ∈ P.N.window s, P.w i * K (P.N.pos i - t))
          ≤ ∑' i : P.N.Site, P.w i * K (P.N.pos i - t) :=
            (hgap_t t).summable.sum_le_tsum (P.N.window s) fun j _ => mul_nonneg (P.w_nonneg j) (hK_nn _)
        _ = ρ := (hgap_t t).tsum_eq
    have hrhs_eq : (∫ _t in Metric.ball (0 : E2) (s + R), ρ) = ρ * (Real.pi * (s + R) ^ 2) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_ball_e2 0 (by linarith),
        ENNReal.toReal_ofReal (by positivity), mul_comm]
    rw [hrhs_eq] at hfin_int
    have hlhs_ge : (1 - δ) * (∑ i ∈ P.N.window s, P.w i) ≤
        ∑ i ∈ P.N.window s, P.w i * ∫ t in Metric.ball (0 : E2) (s + R), K (P.N.pos i - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hni : ‖P.N.pos i‖ < s := Config2.mem_window.mp hi
      have hsub : Metric.ball (P.N.pos i) R ⊆ Metric.ball (0 : E2) (s + R) := by
        intro t ht; rw [Metric.mem_ball, dist_eq_norm] at ht; rw [Metric.mem_ball, dist_zero_right]
        calc ‖t‖ = ‖(t - P.N.pos i) + P.N.pos i‖ := by rw [sub_add_cancel]
          _ ≤ ‖t - P.N.pos i‖ + ‖P.N.pos i‖ := norm_add_le _ _
          _ < s + R := by linarith
      have hint_ge : 1 - δ ≤ ∫ t in Metric.ball (0 : E2) (s + R), K (P.N.pos i - t) := by
        have hmp : MeasurePreserving (fun u : E2 => P.N.pos i - u) volume volume :=
          (measurePreserving_add_left volume (P.N.pos i)).comp (Measure.measurePreserving_neg volume)
        have hball_eq : (fun u : E2 => P.N.pos i - u) ⁻¹' Metric.ball (0 : E2) R = Metric.ball (P.N.pos i) R := by
          ext u; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
        have hchg : (∫ t in Metric.ball (P.N.pos i) R, K (P.N.pos i - t)) = ∫ u in Metric.ball (0 : E2) R, K u := by
          rw [← hball_eq]
          exact hmp.setIntegral_preimage_emb (MeasurableEquiv.subLeft (P.N.pos i)).measurableEmbedding K (Metric.ball (0 : E2) R)
        have hcontK : Continuous (fun t : E2 => K (P.N.pos i - t)) :=
          Complex.continuous_re.comp ((𝓕 φ).continuous.comp (continuous_const.sub continuous_id))
        have hmono : (∫ t in Metric.ball (P.N.pos i) R, K (P.N.pos i - t)) ≤
            ∫ t in Metric.ball (0 : E2) (s + R), K (P.N.pos i - t) :=
          MeasureTheory.setIntegral_mono_set
            ((hcontK.continuousOn.integrableOn_compact (isCompact_closedBall 0 (s + R))).mono_set Metric.ball_subset_closedBall)
            (Eventually.of_forall fun _ => hK_nn _) (Eventually.of_forall hsub)
        linarith
      have := mul_le_mul_of_nonneg_left hint_ge (P.w_nonneg i)
      linarith
    exact hlhs_ge.trans hfin_int
  -- Step B: Lower bound for `s > R`: `(ρ - ε / 4) * π (s - R)² ≤ ∑_{window s} w_i`.
  have hlower (s : ℝ) (hs : R < s) :
      (ρ - ε / 4) * (Real.pi * (s - R) ^ 2) ≤ ∑ i ∈ P.N.window s, P.w i := by
    have hpt (t : E2) (ht : t ∈ Metric.ball (0 : E2) (s - R)) :
        ρ - ε / 4 ≤ ∑ i ∈ P.N.window s, P.w i * K (P.N.pos i - t) := by
      have htn : ‖t‖ < s - R := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have hsplit : ρ = (∑ i ∈ P.N.window s, P.w i * K (P.N.pos i - t)) +
          ∑' i : P.N.Site, if i ∉ P.N.window s then P.w i * K (P.N.pos i - t) else 0 := by
        have htot := (hgap_t t).tsum_eq
        rw [← htot]
        have h1 := (hgap_t t).summable
        have hcomp : (∑ i ∈ P.N.window s, P.w i * K (P.N.pos i - t)) +
            (∑' i : {i : P.N.Site // i ∉ P.N.window s}, P.w i.val * K (P.N.pos i.val - t)) =
            ∑' i : P.N.Site, P.w i * K (P.N.pos i - t) :=
          h1.sum_add_tsum_subtype_compl (P.N.window s)
        rw [← hcomp]; congr 1
        have hsub_eq : (∑' i : {i : P.N.Site // i ∉ P.N.window s}, P.w i.val * K (P.N.pos i.val - t)) =
            ∑' i : P.N.Site, ({i : P.N.Site | i ∉ P.N.window s}).indicator (fun i => P.w i * K (P.N.pos i - t)) i :=
          tsum_subtype ({i : P.N.Site | i ∉ P.N.window s}) (fun i => P.w i * K (P.N.pos i - t))
        rw [hsub_eq]; refine tsum_congr fun i => ?_
        by_cases hi : i ∈ P.N.window s <;> simp [Set.indicator, hi]
      have htail_le : (∑' i : P.N.Site, if i ∉ P.N.window s then P.w i * K (P.N.pos i - t) else 0) ≤
          Ctail / (1 + R) := by
        refine le_trans ?_ (hCtail t R (by linarith)).2
        have hsum2 := (hCtail t R (by linarith)).1
        have hsum1 : Summable (fun i : P.N.Site =>
            if i ∉ P.N.window s then P.w i * K (P.N.pos i - t) else 0) :=
          Summable.of_nonneg_of_le (fun i => by split <;> [exact mul_nonneg (P.w_nonneg i) (hK_nn _); exact le_rfl])
            (fun i => by split <;> [exact le_rfl; exact mul_nonneg (P.w_nonneg i) (hK_nn _)]) (hgap_t t).summable
        refine hsum1.tsum_le_tsum (fun i => ?_) hsum2
        by_cases hi : i ∈ P.N.window s
        · simp only [hi, not_true_eq_false, ↓reduceIte]; split <;> [exact mul_nonneg (P.w_nonneg i) (norm_nonneg _); exact le_rfl]
        · have hge_s : s ≤ ‖P.N.pos i‖ := le_of_not_gt fun hlt => hi (Config2.mem_window.mpr hlt)
          have hge_R : R ≤ ‖P.N.pos i - t‖ := by
            have htri : ‖P.N.pos i‖ ≤ ‖P.N.pos i - t‖ + ‖t‖ :=
              calc ‖P.N.pos i‖ = ‖(P.N.pos i - t) + t‖ := by rw [sub_add_cancel]
                _ ≤ ‖P.N.pos i - t‖ + ‖t‖ := norm_add_le _ _
            linarith
          simp only [hi, not_false_eq_true, ↓reduceIte, hge_R]
          have hKeq : ‖(𝓕 φ) (P.N.pos i - t)‖ = K (P.N.pos i - t) := by
            dsimp only [K]; rw [Complex.norm_eq_sqrt_sq_add_sq, (hφF _).1, zero_pow (by norm_num),
              add_zero, Real.sqrt_sq (hφF _).2]
          rw [hKeq]
      linarith
    have hint_i (i : P.N.Site) : IntegrableOn (fun t : E2 => P.w i * K (P.N.pos i - t))
        (Metric.ball (0 : E2) (s - R)) volume := by
      have hcont : Continuous (fun t : E2 => P.w i * K (P.N.pos i - t)) :=
        continuous_const.mul (Complex.continuous_re.comp ((𝓕 φ).continuous.comp (continuous_const.sub continuous_id)))
      exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (s - R))).mono_set Metric.ball_subset_closedBall
    have hint_le : (∫ _t in Metric.ball (0 : E2) (s - R), (ρ - ε / 4)) ≤
        ∫ t in Metric.ball (0 : E2) (s - R), ∑ i ∈ P.N.window s, P.w i * K (P.N.pos i - t) :=
      MeasureTheory.setIntegral_mono_on (integrableOn_const (by
        rw [volume_ball_e2 0 (by linarith)]; exact ENNReal.ofReal_lt_top.ne))
        (MeasureTheory.integrable_finsetSum _ fun i _ => hint_i i)
        Metric.isOpen_ball.measurableSet hpt
    have hlhs_eq : (∫ _t in Metric.ball (0 : E2) (s - R), (ρ - ε / 4)) =
        (ρ - ε / 4) * (Real.pi * (s - R) ^ 2) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_ball_e2 0 (by linarith),
        ENNReal.toReal_ofReal (by positivity), mul_comm]
    rw [hlhs_eq, MeasureTheory.integral_finsetSum _ fun i _ => hint_i i] at hint_le
    refine hint_le.trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have h1 : (∫ t in Metric.ball (0 : E2) (s - R), K (P.N.pos i - t)) ≤ 1 := by
      rw [← hK_mass]
      let e := MeasurableEquiv.subLeft (P.N.pos i)
      have hmp : MeasurePreserving e volume volume :=
        (measurePreserving_add_left volume (P.N.pos i)).comp (Measure.measurePreserving_neg volume)
      have heq_all : (∫ t : E2, K (P.N.pos i - t)) = ∫ u : E2, K u := hmp.integral_comp' K
      rw [← heq_all]
      exact MeasureTheory.setIntegral_le_integral (hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hK_int)
        (Eventually.of_forall fun _ => hK_nn _)
    have := mul_le_mul_of_nonneg_left h1 (P.w_nonneg i); linarith
  -- Combine Step A and Step B for large `s`!
  have hrat_hi : Tendsto (fun s : ℝ => (ρ / (1 - δ)) * ((s + R) / s) ^ 2) atTop (𝓝 (ρ / (1 - δ))) := by
    have h1 : Tendsto (fun s : ℝ => (s + R) / s) atTop (𝓝 1) := by
      have hrew : (fun s : ℝ => (s + R) / s) =ᶠ[atTop] fun s : ℝ => 1 + R * s⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; field_simp [hs.ne']
      have ht : Tendsto (fun s : ℝ => (1 : ℝ) + R * s⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul R)
      exact ht.congr' hrew.symm
    simpa using (h1.pow 2).const_mul (ρ / (1 - δ))
  have hrat_lo : Tendsto (fun s : ℝ => (ρ - ε / 4) * ((s - R) / s) ^ 2) atTop (𝓝 (ρ - ε / 4)) := by
    have h1 : Tendsto (fun s : ℝ => (s - R) / s) atTop (𝓝 1) := by
      have hrew : (fun s : ℝ => (s - R) / s) =ᶠ[atTop] fun s : ℝ => 1 - R * s⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; field_simp [hs.ne']
      have ht : Tendsto (fun s : ℝ => (1 : ℝ) - R * s⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul R)
      exact ht.congr' hrew.symm
    simpa using (h1.pow 2).const_mul (ρ - ε / 4)
  have hhi_lt : ρ / (1 - δ) < ρ + ε := by
    rw [div_lt_iff₀ (by linarith)]
    have hδ_le : δ ≤ ε / (4 * (ρ + 1)) := min_le_right _ _
    have hmul : δ * (ρ + 1) ≤ ε / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (ρ + 1))).mp hδ_le; linarith
    nlinarith
  have hev := ((hrat_hi.eventually (gt_mem_nhds hhi_lt)).and
    (hrat_lo.eventually (lt_mem_nhds (by linarith : ρ - ε < ρ - ε / 4)))).and
    (eventually_gt_atTop R)
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨S₀, fun s hs => ?_⟩
  rcases hS₀ s hs with ⟨⟨h1, h2⟩, hsR⟩
  have hs0 : 0 < s := by linarith
  have hup := hupper s hs0
  have hlo := hlower s hsR
  have hdiv_up : (∑ i ∈ P.N.window s, P.w i) / (Real.pi * s ^ 2) ≤ (ρ / (1 - δ)) * ((s + R) / s) ^ 2 := by
    have h1' : (∑ i ∈ P.N.window s, P.w i) ≤ (ρ / (1 - δ)) * (Real.pi * (s + R) ^ 2) := by
      have := (le_div_iff₀' (show (0 : ℝ) < 1 - δ by linarith)).mpr hup
      convert this using 1; ring
    rw [div_le_iff₀ (by positivity)]
    have heq : (ρ / (1 - δ)) * ((s + R) / s) ^ 2 * (Real.pi * s ^ 2) =
        (ρ / (1 - δ)) * (Real.pi * (s + R) ^ 2) := by field_simp [hs0.ne']
    linarith
  have hdiv_lo : (ρ - ε / 4) * ((s - R) / s) ^ 2 ≤ (∑ i ∈ P.N.window s, P.w i) / (Real.pi * s ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have heq : (ρ - ε / 4) * ((s - R) / s) ^ 2 * (Real.pi * s ^ 2) =
        (ρ - ε / 4) * (Real.pi * (s - R) ^ 2) := by field_simp [hs0.ne']
    linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Finite-window pair sum identity: `∑_{i,j ∈ W_s} w_i w_j (𝓕 F)(x_i - x_j).re = ∫ ‖g_s‖² (F).re`. -/
private theorem pairSum_eq_integral (P : PlanarWeighted) (F : 𝓢(E2, ℂ)) (s : ℝ) :
    (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 F) (P.N.pos i - P.N.pos j)).re) =
      ∫ x : E2, ‖∑ i ∈ P.N.window s, (P.w i : ℂ) * (Real.fourierChar (-⟪x, P.N.pos i⟫_ℝ) : ℂ)‖ ^ 2 *
        (F x).re := by
  let g_s (x : E2) : ℂ := ∑ i ∈ P.N.window s, (P.w i : ℂ) * (Real.fourierChar (-⟪x, P.N.pos i⟫_ℝ) : ℂ)
  have hexpand (x : E2) :
      ((‖g_s x‖ ^ 2 : ℝ) : ℂ) * F x =
        ∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
          ((P.w i * P.w j : ℝ) : ℂ) * (Real.fourierChar (-⟪x, P.N.pos i - P.N.pos j⟫_ℝ) • F x) := by
    have hsq : ((‖g_s x‖ ^ 2 : ℝ) : ℂ) = g_s x * starRingEnd ℂ (g_s x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsq]
    dsimp only [g_s]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have hconj : starRingEnd ℂ (Real.fourierChar (-⟪x, P.N.pos j⟫_ℝ) : ℂ) =
        (Real.fourierChar (⟪x, P.N.pos j⟫_ℝ) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1; simp [map_ofNat]
    rw [hconj, Circle.smul_def, smul_eq_mul, inner_sub_right, neg_sub, sub_eq_add_neg,
      AddChar.map_add_eq_mul, Circle.coe_mul]
    push_cast; ring
  have hint_term (i j : P.N.Site) : Integrable (fun x : E2 =>
      ((P.w i * P.w j : ℝ) : ℂ) * (Real.fourierChar (-⟪x, P.N.pos i - P.N.pos j⟫_ℝ) • F x)) volume := by
    refine (F.integrable (μ := volume)).norm.const_mul |P.w i * P.w j| |>.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hc : Continuous (fun x : E2 => Real.fourierChar (-⟪x, P.N.pos i - P.N.pos j⟫_ℝ)) :=
        Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))
      exact (continuous_const.mul (hc.smul F.continuous)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.smul_def, smul_eq_mul,
        norm_mul, Circle.norm_coe, one_mul]
  have hsum_int :
      (∫ x : E2, ((‖g_s x‖ ^ 2 : ℝ) : ℂ) * F x) =
        ∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
          ((P.w i * P.w j : ℝ) : ℂ) * (𝓕 F) (P.N.pos i - P.N.pos j) := by
    simp_rw [hexpand]
    rw [MeasureTheory.integral_finsetSum _ fun i _ => MeasureTheory.integrable_finsetSum _ fun j _ => hint_term i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => hint_term i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hre := congrArg Complex.re hsum_int
  have hint_lhs : Integrable (fun x : E2 => ((‖g_s x‖ ^ 2 : ℝ) : ℂ) * F x) volume := by
    simp_rw [hexpand]
    exact MeasureTheory.integrable_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => hint_term i j
  have hlhs_re : (∫ x : E2, ((‖g_s x‖ ^ 2 : ℝ) : ℂ) * F x).re =
      ∫ x : E2, ‖g_s x‖ ^ 2 * (F x).re := by
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_lhs
    have hfn : (fun x : E2 => Complex.reCLM (((‖g_s x‖ ^ 2 : ℝ) : ℂ) * F x)) =
        fun x : E2 => ‖g_s x‖ ^ 2 * (F x).re := by
      funext x; rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hfn] at hcomm
    exact hcomm.symm
  have hrhs_re : (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
      ((P.w i * P.w j : ℝ) : ℂ) * (𝓕 F) (P.N.pos i - P.N.pos j)).re =
      ∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
        P.w i * P.w j * ((𝓕 F) (P.N.pos i - P.N.pos j)).re := by
    simp [Complex.mul_re]
  rw [hlhs_re, hrhs_re] at hre
  exact hre.symm

/-- Smooth nonnegative Schwartz majorant `G : 𝓢(E2, ℂ)` with `G.re ≥ 1` on `closedBall 0 1`
and `‖(𝓕 G)(-y)‖ = ‖(𝓕 G) y‖`. -/
private theorem packing_majorant_G :
    ∃ G : 𝓢(E2, ℂ),
      (∀ x : E2, (G x).im = 0) ∧
      (∀ x : E2, 0 ≤ (G x).re) ∧
      (∀ x : E2, ‖x‖ ≤ 1 → 1 ≤ (G x).re) ∧
      (∀ y : E2, ‖(𝓕 G) (-y)‖ = ‖(𝓕 G) y‖) := by
  obtain ⟨φ0, _, _, _, hφ0F, hφ0_pos⟩ := positive_probe_2d (r := 1) zero_lt_one
  have hcont_re : Continuous (fun u : E2 => ((𝓕 φ0) u).re) :=
    Complex.continuous_re.comp (𝓕 φ0).continuous
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hcont_re.continuousAt (x := (0 : E2))) (((𝓕 φ0) 0).re / 2) (by positivity)
  let scaleG : E2 →L[ℝ] E2 := (δ₀ / 2) • ContinuousLinearMap.id ℝ E2
  have hscaleG_anti : AntilipschitzWith ‖(δ₀ / 2)⁻¹‖₊ (scaleG : E2 → E2) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    change ‖x - y‖ ≤ ‖(δ₀ / 2)⁻¹‖ * ‖(δ₀ / 2) • x - (δ₀ / 2) • y‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    field_simp [(by positivity : δ₀ / 2 ≠ 0)]; rfl
  let cG : ℝ := 2 / ((𝓕 φ0) 0).re
  have hcG_pos : 0 < cG := by dsimp only [cG]; positivity
  let G : 𝓢(E2, ℂ) := cG •
    SchwartzMap.compCLMOfAntilipschitz (𝕜 := ℝ) scaleG.hasTemperateGrowth hscaleG_anti (𝓕 φ0)
  have hG_re (x : E2) : (G x).re = cG * ((𝓕 φ0) ((δ₀ / 2) • x)).re := by
    change (cG • (𝓕 φ0) ((δ₀ / 2) • x)).re = _
    simp [Complex.real_smul, Complex.mul_re]
  have hG_im (x : E2) : (G x).im = 0 := by
    change (cG • (𝓕 φ0) ((δ₀ / 2) • x)).im = 0
    simp [Complex.real_smul, Complex.mul_im, (hφ0F _).1]
  have hG_nn (x : E2) : 0 ≤ (G x).re := by rw [hG_re]; exact mul_nonneg hcG_pos.le (hφ0F _).2
  have hG_ge1 (x : E2) (hx : ‖x‖ ≤ 1) : 1 ≤ (G x).re := by
    rw [hG_re]
    have hd : dist ((δ₀ / 2) • x) 0 < δ₀ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
    have hdiff := hδ₀ hd
    rw [Real.dist_eq, abs_lt] at hdiff
    have hge : ((𝓕 φ0) 0).re / 2 ≤ ((𝓕 φ0) ((δ₀ / 2) • x)).re := by linarith
    have := mul_le_mul_of_nonneg_left hge hcG_pos.le
    have h1 : cG * (((𝓕 φ0) 0).re / 2) = 1 := by dsimp only [cG]; field_simp [hφ0_pos.ne']
    linarith
  refine ⟨G, hG_im, hG_nn, hG_ge1, fun y => ?_⟩
  have hGconj : (𝓕 G) (-y) = starRingEnd ℂ ((𝓕 G) y) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hintG : Integrable (fun u : E2 => Real.fourierChar (-⟪u, y⟫_ℝ) • G u) volume := by
      refine (G.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun u => ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul G.continuous).aestronglyMeasurable
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hintG
    change _ = Complex.conjCLE.toContinuousLinearMap _
    rw [← hcomm]
    congr 1; funext u
    change _ = starRingEnd ℂ _
    rw [Circle.smul_def, smul_eq_mul, Circle.smul_def, smul_eq_mul, map_mul,
      Complex.conj_eq_iff_im.mpr (hG_im u), Real.fourierChar_apply, Real.fourierChar_apply,
      ← Complex.exp_conj]
    congr 1; simp [inner_neg_right, map_ofNat]
  rw [hGconj, Complex.norm_conj]

/-- Row-sum bound for a compactly supported `h : 𝓢(E2, ℂ)` inside `ball 0 1` with `h 0 = 2 / √3`. -/
private theorem packing_row_h_le {P : PlanarWeighted} {ρ : ℝ}
    (hm : P.MassBounded) (hg : P.UnitGap ρ)
    (h : 𝓢(E2, ℂ)) (hh_supp : HasCompactSupport h) (hh_tsupp : tsupport h ⊆ Metric.ball (0 : E2) 1)
    (hh0 : h 0 = ((2 / Real.sqrt 3 : ℝ) : ℂ)) :
    ∃ Ch_tail : ℝ, 0 ≤ Ch_tail ∧
      ∀ (s R : ℝ), 0 ≤ R → ∀ i : P.N.Site, ‖P.N.pos i‖ + R ≤ s →
        (∑ j ∈ P.N.window s, P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) ≤
          ρ / alpha + Ch_tail / (1 + R) := by
  let negMap : E2 →L[ℝ] E2 := -ContinuousLinearMap.id ℝ E2
  have hneg_anti : AntilipschitzWith 1 (negMap : E2 → E2) := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    change ‖x - y‖ ≤ 1 * ‖-x - -y‖; rw [one_mul, neg_sub_neg, norm_sub_rev]
  let hneg : 𝓢(E2, ℂ) := SchwartzMap.compCLMOfAntilipschitz (𝕜 := ℝ) negMap.hasTemperateGrowth hneg_anti h
  have hhneg_supp : HasCompactSupport hneg := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) 1) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx; push Not at hx
    change h (-x) = 0
    by_contra hne; have hm := hh_tsupp (subset_tsupport _ hne)
    rw [Metric.mem_ball, dist_zero_right, norm_neg] at hm; linarith
  have hhneg_tsupp : tsupport hneg ⊆ Metric.ball (0 : E2) 1 := by
    have hclosed : IsClosed ((fun x : E2 => -x) '' tsupport h) :=
      (hh_supp.isCompact.image continuous_neg).isClosed
    refine (closure_minimal (t := (fun x : E2 => -x) '' tsupport h)
      (fun x hx => ⟨-x, subset_tsupport _ (by simpa [hneg, negMap] using hx), neg_neg x⟩) hclosed).trans ?_
    rintro _ ⟨u, hu, rfl⟩; have := hh_tsupp hu; simpa [Metric.mem_ball, dist_zero_right] using this
  have hFhneg (y : E2) : (𝓕 hneg) y = (𝓕 h) (-y) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    have hmp : MeasurePreserving (MeasurableEquiv.neg E2) volume volume := Measure.measurePreserving_neg volume
    rw [← hmp.integral_comp' (g := fun x : E2 => Real.fourierChar (-⟪x, -y⟫_ℝ) • h x)]
    congr 1; funext x; simp [hneg, negMap]
  obtain ⟨Ch_tail, hCh_nn, hCh_tail⟩ := massBounded_tail_bound hm (𝓕 hneg)
  refine ⟨Ch_tail, hCh_nn, fun s R hR i hi => ?_⟩
  have hgap_neg := (hg.translate (-P.N.pos i)) hneg hhneg_supp hhneg_tsupp
  have hre0 := Complex.reCLM.hasSum hgap_neg
  have hre : HasSum (fun j : P.N.Site => P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) (ρ / alpha) := by
    have hrhs_eq : Complex.reCLM ((ρ : ℂ) * hneg 0) = ρ / alpha := by
      have h0 : hneg 0 = h 0 := by change h (-0) = h 0; rw [neg_zero]
      rw [h0, hh0, Complex.reCLM_apply, Complex.mul_re]; simp [alpha]; field_simp
    rw [hrhs_eq] at hre0
    refine hre0.congr_fun fun j => ?_
    simp only [PlanarWeighted.translate, Config2.translate, Complex.reCLM_apply]
    rw [hFhneg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg, Complex.mul_re]; simp
  have hsplit : (∑ j ∈ P.N.window s, P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) +
      (∑' j : {j : P.N.Site // j ∉ P.N.window s}, P.w j.val * ((𝓕 h) (P.N.pos i - P.N.pos j.val)).re) =
      ρ / alpha := by
    rw [hre.summable.sum_add_tsum_subtype_compl (P.N.window s), hre.tsum_eq]
  obtain ⟨hsum_tail, hbd_tail⟩ := hCh_tail (P.N.pos i) R hR
  have htail_le : -(∑' j : {j : P.N.Site // j ∉ P.N.window s}, P.w j.val * ((𝓕 h) (P.N.pos i - P.N.pos j.val)).re) ≤
      Ch_tail / (1 + R) := by
    have hneg_sum : -(∑' j : {j : P.N.Site // j ∉ P.N.window s}, P.w j.val * ((𝓕 h) (P.N.pos i - P.N.pos j.val)).re) =
        ∑' j : P.N.Site, if j ∉ P.N.window s then -(P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) else 0 := by
      rw [← tsum_neg]
      have hsub_eq : (∑' j : {j : P.N.Site // j ∉ P.N.window s}, -(P.w j.val * ((𝓕 h) (P.N.pos i - P.N.pos j.val)).re)) =
          ∑' j : P.N.Site, ({j : P.N.Site | j ∉ P.N.window s}).indicator
            (fun j => -(P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re)) j :=
        tsum_subtype ({j : P.N.Site | j ∉ P.N.window s}) (fun j => -(P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re))
      rw [hsub_eq]; refine tsum_congr fun j => ?_
      by_cases hj : j ∈ P.N.window s <;> simp [Set.indicator, hj]
    rw [hneg_sum]
    have hsum_lhs : Summable (fun j : P.N.Site =>
        if j ∉ P.N.window s then -(P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) else 0) := by
      have h2 := (hre.summable.indicator ({j : P.N.Site | j ∉ P.N.window s})).neg
      refine h2.congr fun j => ?_
      by_cases hj : j ∈ P.N.window s <;> simp [Set.indicator, hj]
    refine (hsum_lhs.tsum_le_tsum (fun j => ?_) hsum_tail).trans hbd_tail
    by_cases hj : j ∈ P.N.window s
    · simp only [hj, not_true_eq_false, ↓reduceIte]; split <;> [exact mul_nonneg (P.w_nonneg j) (norm_nonneg _); exact le_rfl]
    · have hge_s : s ≤ ‖P.N.pos j‖ := le_of_not_gt fun hlt => hj (Config2.mem_window.mpr hlt)
      have hge_R : R ≤ ‖P.N.pos j - P.N.pos i‖ := by
        have htri : ‖P.N.pos j‖ ≤ ‖P.N.pos j - P.N.pos i‖ + ‖P.N.pos i‖ :=
          calc ‖P.N.pos j‖ = ‖(P.N.pos j - P.N.pos i) + P.N.pos i‖ := by rw [sub_add_cancel]
            _ ≤ ‖P.N.pos j - P.N.pos i‖ + ‖P.N.pos i‖ := norm_add_le _ _
        linarith
      simp only [hj, not_false_eq_true, ↓reduceIte, hge_R]
      rw [hFhneg, neg_sub]
      have h1 : -((𝓕 h) (P.N.pos i - P.N.pos j)).re ≤ ‖(𝓕 h) (P.N.pos i - P.N.pos j)‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      have := mul_le_mul_of_nonneg_left h1 (P.w_nonneg j); linarith
  linarith

/-- **Inequality (3):** for the planar packing certificate `f`, the normalized pair sum on `D_s`
has limsup at most `ρ² / α`. -/
theorem packing_energy_upper_bound {P : PlanarWeighted} {ρ : ℝ}
    (hm : P.MassBounded) (hg : P.UnitGap ρ)
    (f : 𝓢(E2, ℂ))
    (hf_real : ∀ x : E2, (f x).im = 0)
    (hf0 : (f 0).re = 2 / Real.sqrt 3)
    (hf_le : ∀ x : E2, 1 ≤ ‖x‖ → (f x).re ≤ 0)
    (_hF_nonneg : ∀ ξ : E2, ((𝓕 f) ξ).im = 0 ∧ 0 ≤ ((𝓕 f) ξ).re) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in atTop,
      (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
        P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) / (Real.pi * s ^ 2) ≤
        ρ ^ 2 / alpha + ε := by
  intro ε hε
  obtain ⟨G, _hG_im, hG_nn, hG_ge1, hFG_norm_neg⟩ := packing_majorant_G
  obtain ⟨CG_tail, hCG_nn, hCG_tail⟩ := massBounded_tail_bound hm (𝓕 G)
  have hdens := planar_density_of_gap hm hg
  have hρ_nn : 0 ≤ ρ := by
    refine ge_of_tendsto hdens (Eventually.of_forall fun s => ?_)
    exact div_nonneg (Finset.sum_nonneg fun i _ => P.w_nonneg i) (by positivity)
  have hM_small : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ x : E2, 1 - δ ≤ ‖x‖ → ‖x‖ ≤ 1 → (f x).re ≤ ε / (3 * (CG_tail * (ρ + 1) + 1)) := by
    let η : ℝ := ε / (3 * (CG_tail * (ρ + 1) + 1))
    have hη_pos : 0 < η := by positivity
    have huc : UniformContinuousOn (fun x : E2 => (f x).re) (Metric.closedBall 0 2) :=
      (isCompact_closedBall (0 : E2) 2).uniformContinuousOn_of_continuous
        (Complex.continuous_re.comp f.continuous).continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
    refine ⟨min (1 / 4) (δ / 2), lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), fun x hx1 hx2 => ?_⟩
    have hx_pos : 0 < ‖x‖ := by
      have : min (1 / 4) (δ / 2) ≤ 1 / 4 := min_le_left _ _; linarith
    let u : E2 := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hdist : dist x u < δ := by
      rw [dist_eq_norm]
      have hdiff : x - u = (1 - ‖x‖⁻¹) • x := by dsimp only [u]; rw [sub_smul, one_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs]
      have h1 : |1 - ‖x‖⁻¹| * ‖x‖ = |‖x‖ - 1| := by
        rw [← abs_of_pos hx_pos, ← abs_mul]
        congr 1; rw [abs_of_pos hx_pos]; field_simp [hx_pos.ne']
      rw [h1, abs_of_nonpos (by linarith)]
      have : min (1 / 4) (δ / 2) ≤ δ / 2 := min_le_right _ _; linarith
    have hdiff_f := hδ x (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
      u (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm]; norm_num) hdist
    rw [Real.dist_eq, abs_lt] at hdiff_f
    linarith [hf_le u hu_norm.ge]
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_bound⟩ := hM_small
  let η : ℝ := ε / (3 * (CG_tail * (ρ + 1) + 1))
  have hη_pos : 0 < η := by positivity
  let cut : ContDiffBump (0 : ℝ) :=
    { rIn := (1 - δ) ^ 2
      rOut := (1 - δ / 2) ^ 2
      rIn_pos := by nlinarith
      rIn_lt_rOut := by nlinarith }
  let χ : 𝓢(E2, ℂ) := radialBumpSchwartz2 cut
  have hχ_apply (x : E2) : χ x = ((cut (‖x‖ ^ 2) : ℝ) : ℂ) := rfl
  let h : 𝓢(E2, ℂ) := SchwartzMap.smulLeftCLM ℂ (χ : E2 → ℂ) f
  have hh_apply (x : E2) : h x = ((cut (‖x‖ ^ 2) : ℝ) : ℂ) * f x := by
    change (SchwartzMap.smulLeftCLM ℂ (χ : E2 → ℂ) f) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul, hχ_apply]
  have hh_supp : HasCompactSupport h := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (1 - δ / 2)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx; push Not at hx
    have h0 : cut (‖x‖ ^ 2) = 0 := cut.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
      exact pow_le_pow_left₀ (by linarith) hx.le 2)
    rw [hh_apply, h0, Complex.ofReal_zero, zero_mul]
  have hh_tsupp : tsupport h ⊆ Metric.ball (0 : E2) 1 := by
    refine (closure_minimal (t := Metric.closedBall (0 : E2) (1 - δ / 2)) ?_ Metric.isClosed_closedBall).trans ?_
    · intro x hx; by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right] at hnot; push Not at hnot
      have h0 : cut (‖x‖ ^ 2) = 0 := cut.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
        exact pow_le_pow_left₀ (by linarith) hnot.le 2)
      exact hx (by rw [hh_apply, h0, Complex.ofReal_zero, zero_mul])
    · exact Metric.closedBall_subset_ball (by linarith)
  have hh0 : h 0 = ((2 / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [hh_apply, norm_zero, zero_pow (by norm_num), cut.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_self]; exact cut.rIn_pos.le), Complex.ofReal_one, one_mul]
    exact Complex.ext hf0 (hf_real 0)
  have hdom (x : E2) : (f x).re ≤ (h x).re + η * (G x).re := by
    have hh_re : (h x).re = cut (‖x‖ ^ 2) * (f x).re := by rw [hh_apply, Complex.mul_re]; simp
    rw [hh_re]
    by_cases h1 : ‖x‖ ≤ 1 - δ
    · have hc1 : cut (‖x‖ ^ 2) = 1 := cut.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
        exact pow_le_pow_left₀ (norm_nonneg x) h1 2)
      rw [hc1, one_mul]; linarith [mul_nonneg hη_pos.le (hG_nn x)]
    · by_cases h2 : ‖x‖ ≤ 1
      · push Not at h1
        have hcut0 : 0 ≤ cut (‖x‖ ^ 2) := cut.nonneg
        have hcut1 : cut (‖x‖ ^ 2) ≤ 1 := cut.le_one
        have hf_le_η : (f x).re ≤ η := hδ_bound x h1.le h2
        have hG1 : 1 ≤ (G x).re := hG_ge1 x h2
        by_cases hfn : 0 ≤ (f x).re
        · nlinarith
        · nlinarith [mul_nonneg hη_pos.le (hG_nn x)]
      · push Not at h2
        have h0 : cut (‖x‖ ^ 2) = 0 := cut.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
          have : 1 - δ / 2 ≤ ‖x‖ := by linarith
          exact pow_le_pow_left₀ (by linarith) this 2)
        rw [h0, zero_mul, zero_add]
        exact (hf_le x h2.le).trans (mul_nonneg hη_pos.le (hG_nn x))
  have hdom_sum (s : ℝ) :
      (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) ≤
      (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) +
      η * (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 G) (P.N.pos i - P.N.pos j)).re) := by
    rw [pairSum_eq_integral P f s, pairSum_eq_integral P h s, pairSum_eq_integral P G s,
      ← MeasureTheory.integral_const_mul]
    let gs (x : E2) : ℝ := ‖∑ i ∈ P.N.window s, (P.w i : ℂ) * (Real.fourierChar (-⟪x, P.N.pos i⟫_ℝ) : ℂ)‖ ^ 2
    have hgs_bd : ∃ B : ℝ, ∀ x : E2, gs x ≤ B := by
      refine ⟨(∑ i ∈ P.N.window s, P.w i) ^ 2, fun x => ?_⟩
      dsimp only [gs]
      have h1 : ‖∑ i ∈ P.N.window s, (P.w i : ℂ) * (Real.fourierChar (-⟪x, P.N.pos i⟫_ℝ) : ℂ)‖ ≤
          ∑ i ∈ P.N.window s, P.w i := by
        calc ‖∑ i ∈ P.N.window s, _‖
            ≤ ∑ i ∈ P.N.window s, ‖(P.w i : ℂ) * (Real.fourierChar (-⟪x, P.N.pos i⟫_ℝ) : ℂ)‖ := norm_sum_le _ _
          _ = ∑ i ∈ P.N.window s, P.w i := Finset.sum_congr rfl fun i _ => by
              rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (P.w_nonneg i)]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    obtain ⟨B, hB⟩ := hgs_bd
    have hint_gs (F : 𝓢(E2, ℂ)) : Integrable (fun x : E2 => gs x * (F x).re) volume := by
      refine (F.integrable (μ := volume)).norm.const_mul (max 0 B) |>.mono' ?_ (Eventually.of_forall fun x => ?_)
      · have hgs_c : Continuous gs := by
          dsimp only [gs]; refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun i _ => ?_)) 2
          exact continuous_const.mul (continuous_subtypeVal.comp
            (Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))))
        exact (hgs_c.mul (Complex.continuous_re.comp F.continuous)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul ((hB x).trans (le_max_right 0 B)) (Complex.abs_re_le_norm _) (abs_nonneg _) (le_max_left 0 B)
    rw [← MeasureTheory.integral_add (hint_gs h) ((hint_gs G).const_mul η)]
    refine MeasureTheory.integral_mono (hint_gs f) ((hint_gs h).add ((hint_gs G).const_mul η)) fun x => ?_
    have hgs_nn : 0 ≤ gs x := by dsimp only [gs]; positivity
    have := mul_le_mul_of_nonneg_left (hdom x) hgs_nn; linarith
  -- Step 5: Bound the `h` and `G` pair sums using `packing_row_h_le` + `massBounded_tail_bound`!
  obtain ⟨Ch_tail, hCh_nn, hrow_h_le⟩ := packing_row_h_le hm hg h hh_supp hh_tsupp hh0
  have hG_sum_le (s : ℝ) :
      (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 G) (P.N.pos i - P.N.pos j)).re) ≤
        CG_tail * ∑ i ∈ P.N.window s, P.w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinner : (∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 G) (P.N.pos i - P.N.pos j)).re) ≤
        P.w i * CG_tail := by
      have hfactor : (∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 G) (P.N.pos i - P.N.pos j)).re) =
          P.w i * ∑ j ∈ P.N.window s, P.w j * ((𝓕 G) (P.N.pos i - P.N.pos j)).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (P.w_nonneg i)
      obtain ⟨hsumG, hbdG⟩ := hCG_tail (P.N.pos i) 0 le_rfl
      calc (∑ j ∈ P.N.window s, P.w j * ((𝓕 G) (P.N.pos i - P.N.pos j)).re)
          ≤ ∑ j ∈ P.N.window s, (if (0 : ℝ) ≤ ‖P.N.pos j - P.N.pos i‖ then P.w j * ‖(𝓕 G) (P.N.pos j - P.N.pos i)‖ else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [ite_eq_left (norm_nonneg _), ← neg_sub (P.N.pos i) (P.N.pos j), hFG_norm_neg]
            exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (P.w_nonneg j)
        _ ≤ ∑' j : P.N.Site, (if (0 : ℝ) ≤ ‖P.N.pos j - P.N.pos i‖ then P.w j * ‖(𝓕 G) (P.N.pos j - P.N.pos i)‖ else 0) :=
            hsumG.sum_le_tsum _ fun j _ => by split <;> [exact mul_nonneg (P.w_nonneg j) (norm_nonneg _); exact le_rfl]
        _ ≤ CG_tail / (1 + 0) := hbdG
        _ = CG_tail := by ring
    linarith
  -- Step 6: Split `i ∈ P.N.window s` into inner `window (s - R)` and boundary ring `window s \ window (s - R)`!
  let R : ℝ := max 1 (6 * Ch_tail * (ρ + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCh_R : Ch_tail / (1 + R) * (ρ + 1) ≤ ε / 6 := by
    have h1 : 6 * Ch_tail * (ρ + 1) / ε ≤ R := le_max_right _ _
    have h2 : 6 * Ch_tail * (ρ + 1) ≤ R * ε := (div_le_iff₀ hε).mp h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hCh_nn (show 0 ≤ ρ + 1 by linarith)]
  have hdens_shift : Tendsto (fun s : ℝ => (∑ i ∈ P.N.window (s - R), P.w i) / (Real.pi * s ^ 2))
      atTop (𝓝 ρ) := by
    have h1 : Tendsto (fun s : ℝ => (∑ i ∈ P.N.window (s - R), P.w i) / (Real.pi * (s - R) ^ 2)) atTop (𝓝 ρ) :=
      hdens.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun s : ℝ => ((s - R) / s) ^ 2) atTop (𝓝 1) := by
      have hr : Tendsto (fun s : ℝ => (s - R) / s) atTop (𝓝 1) := by
        have hrew : (fun s : ℝ => (s - R) / s) =ᶠ[atTop] fun s : ℝ => 1 - R * s⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; field_simp [hs.ne']
        have ht : Tendsto (fun s : ℝ => (1 : ℝ) - R * s⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul R)
        exact ht.congr' hrew.symm
      simpa using hr.pow 2
    have hmul : Tendsto (fun s : ℝ => ((∑ i ∈ P.N.window (s - R), P.w i) / (Real.pi * (s - R) ^ 2)) *
        ((s - R) / s) ^ 2) atTop (𝓝 ρ) := by simpa using h1.mul h2
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop R] with s hs
    have hs0 : s ≠ 0 := by linarith
    have hsR0 : s - R ≠ 0 := by linarith
    field_simp [Real.pi_pos.ne', hs0, hsR0]
  have hring_zero : Tendsto (fun s : ℝ =>
      ((∑ i ∈ P.N.window s, P.w i) - (∑ i ∈ P.N.window (s - R), P.w i)) / (Real.pi * s ^ 2))
      atTop (𝓝 0) := by
    have hsub := hdens.sub hdens_shift
    rw [sub_self] at hsub
    refine hsub.congr fun s => by ring
  have hα_pos : 0 < alpha := by unfold alpha; positivity
  have hev_all :=
    ((hdens.eventually (gt_mem_nhds (by linarith : ρ < ρ + 1))).and
      (hdens.eventually (gt_mem_nhds (by
        have : 0 < ε * alpha / (6 * (ρ + 1)) := by positivity
        linarith : ρ < ρ + ε * alpha / (6 * (ρ + 1)))))).and
    ((hring_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (6 * (Ch_tail + 1))))).and
      (eventually_gt_atTop R))
  refine hev_all.mono fun s ⟨⟨hs_ρ1, hs_ρclose⟩, ⟨hs_ring, hsR⟩⟩ => ?_
  have hs_pos : 0 < s := by linarith
  have hpi_pos : 0 < Real.pi * s ^ 2 := by positivity
  -- Bound the `h` double sum via inner `window (s - R)` + ring `window s \ window (s - R)`!
  have hsub_win : P.N.window (s - R) ⊆ P.N.window s := fun i hi =>
    Config2.mem_window.mpr (lt_trans (Config2.mem_window.mp hi) (by linarith))
  have hh_sum_le :
      (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) ≤
        (ρ / alpha + Ch_tail / (1 + R)) * (∑ i ∈ P.N.window s, P.w i) +
        Ch_tail * ((∑ i ∈ P.N.window s, P.w i) - (∑ i ∈ P.N.window (s - R), P.w i)) := by
    have hsplit_s :
        (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s, P.w i * P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) =
        (∑ i ∈ P.N.window (s - R), P.w i * ∑ j ∈ P.N.window s, P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) +
        (∑ i ∈ P.N.window s \ P.N.window (s - R), P.w i * ∑ j ∈ P.N.window s, P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_win]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit_s]
    have h1 : (∑ i ∈ P.N.window (s - R), P.w i * ∑ j ∈ P.N.window s, P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) ≤
        (ρ / alpha + Ch_tail / (1 + R)) * (∑ i ∈ P.N.window (s - R), P.w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : ‖P.N.pos i‖ + R ≤ s := by linarith [Config2.mem_window.mp hi]
      have := mul_le_mul_of_nonneg_left (hrow_h_le s R hR_pos.le i hi') (P.w_nonneg i)
      linarith
    have h2 : (∑ i ∈ P.N.window s \ P.N.window (s - R), P.w i * ∑ j ∈ P.N.window s, P.w j * ((𝓕 h) (P.N.pos i - P.N.pos j)).re) ≤
        (ρ / alpha + Ch_tail) * (∑ i ∈ P.N.window s \ P.N.window (s - R), P.w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : ‖P.N.pos i‖ + 0 ≤ s := by
        rw [add_zero]; exact (Config2.mem_window.mp (Finset.mem_sdiff.mp hi).1).le
      have hrow0 := hrow_h_le s 0 le_rfl i hi'
      rw [add_zero, div_one] at hrow0
      have := mul_le_mul_of_nonneg_left hrow0 (P.w_nonneg i)
      linarith
    have hdiff_eq : (∑ i ∈ P.N.window s \ P.N.window (s - R), P.w i) =
        (∑ i ∈ P.N.window s, P.w i) - (∑ i ∈ P.N.window (s - R), P.w i) :=
      Finset.sum_sdiff_eq_sub hsub_win
    have hnn_diff : 0 ≤ (∑ i ∈ P.N.window s \ P.N.window (s - R), P.w i) :=
      Finset.sum_nonneg fun _ _ => P.w_nonneg _
    have hnn_R : 0 ≤ Ch_tail / (1 + R) := by positivity
    rw [hdiff_eq] at h2 hnn_diff
    nlinarith
  have htot := (hdom_sum s).trans (add_le_add hh_sum_le (mul_le_mul_of_nonneg_left (hG_sum_le s) hη_pos.le))
  have hdiv := div_le_div_of_nonneg_right htot hpi_pos.le
  refine hdiv.trans ?_
  let D : ℝ := (∑ i ∈ P.N.window s, P.w i) / (Real.pi * s ^ 2)
  let Rring : ℝ := ((∑ i ∈ P.N.window s, P.w i) - (∑ i ∈ P.N.window (s - R), P.w i)) / (Real.pi * s ^ 2)
  have hrew : ((ρ / alpha + Ch_tail / (1 + R)) * (∑ i ∈ P.N.window s, P.w i) +
      Ch_tail * ((∑ i ∈ P.N.window s, P.w i) - (∑ i ∈ P.N.window (s - R), P.w i)) +
      η * (CG_tail * ∑ i ∈ P.N.window s, P.w i)) / (Real.pi * s ^ 2) =
      (ρ / alpha) * D + (Ch_tail / (1 + R)) * D + Ch_tail * Rring + η * CG_tail * D := by
    dsimp only [D, Rring]; ring
  rw [hrew]
  have hD_nn : 0 ≤ D := div_nonneg (Finset.sum_nonneg fun _ _ => P.w_nonneg _) hpi_pos.le
  have hterm1 : (ρ / alpha) * D ≤ ρ ^ 2 / alpha + ε / 6 := by
    have h1 : D < ρ + ε * alpha / (6 * (ρ + 1)) := hs_ρclose
    have hmul : (ρ / alpha) * D ≤ (ρ / alpha) * (ρ + ε * alpha / (6 * (ρ + 1))) :=
      mul_le_mul_of_nonneg_left h1.le (by positivity)
    have h2 : (ρ / alpha) * (ρ + ε * alpha / (6 * (ρ + 1))) = ρ ^ 2 / alpha + (ρ / (ρ + 1)) * (ε / 6) := by
      field_simp [hα_pos.ne', (show ρ + 1 ≠ 0 by linarith)]
    have h3 : ρ / (ρ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hterm2 : (Ch_tail / (1 + R)) * D ≤ ε / 6 := by
    have : (Ch_tail / (1 + R)) * D ≤ (Ch_tail / (1 + R)) * (ρ + 1) :=
      mul_le_mul_of_nonneg_left hs_ρ1.le (by positivity)
    linarith
  have hterm3 : Ch_tail * Rring ≤ ε / 6 := by
    have h1 : Rring < ε / (6 * (Ch_tail + 1)) := hs_ring
    have h2 : Ch_tail * Rring ≤ Ch_tail * (ε / (6 * (Ch_tail + 1))) :=
      mul_le_mul_of_nonneg_left h1.le hCh_nn
    have h3 : Ch_tail * (ε / (6 * (Ch_tail + 1))) = (Ch_tail / (Ch_tail + 1)) * (ε / 6) := by
      field_simp [(show Ch_tail + 1 ≠ 0 by linarith)]
    have h4 : Ch_tail / (Ch_tail + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hterm4 : η * CG_tail * D ≤ ε / 3 := by
    have h1 : η * CG_tail * D ≤ η * CG_tail * (ρ + 1) :=
      mul_le_mul_of_nonneg_left hs_ρ1.le (mul_nonneg hη_pos.le hCG_nn)
    have h2 : η * (CG_tail * (ρ + 1)) ≤ ε / 3 := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hε, hCG_nn, hρ_nn]
    linarith only [h1, h2]
  linarith only [hterm1, hterm2, hterm3, hterm4, hε]

/-- **Planar density lower bound** (given the packing certificate `PlanarPackingCert`, used in Section 7.1):
any translation-bounded planar counting configuration with unit gap `ρ > 0` satisfies `α ≤ ρ`. -/
theorem planar_density_lower_bound (hPack : PlanarPackingCert)
    {N : Config2} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : N.TranslationBounded) (hg : (PlanarWeighted.ofConfig2 N).UnitGap ρ) :
    alpha ≤ ρ := by
  obtain ⟨f, hf_real, _, hf0, hf_le, hF0, hF_nn, _⟩ := hPack
  have hm : (PlanarWeighted.ofConfig2 N).MassBounded := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨(M : ℝ), Nat.cast_nonneg M, fun t => by
      simpa [PlanarWeighted.ofConfig2] using (by exact_mod_cast hM t : (((N.translate t).window 1).card : ℝ) ≤ (M : ℝ))⟩
  have hdens := planar_density_of_gap hm hg
  have hup := packing_energy_upper_bound hm hg f hf_real hf0 hf_le hF_nn
  have hρ_le : ρ ≤ ρ ^ 2 / alpha := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev' := (hup (ε / 2) (by positivity)).and
      ((hdens.eventually (lt_mem_nhds (by linarith : ρ - ε / 2 < ρ))).and (eventually_gt_atTop (0 : ℝ)))
    obtain ⟨s, hs_up, hs_lo, hs_pos⟩ := hev'.exists
    have hdiag : (∑ i ∈ N.window s, (1 : ℝ)) ≤
        ∑ i ∈ N.window s, ∑ j ∈ N.window s, (1 : ℝ) * 1 * ((𝓕 f) (N.pos i - N.pos j)).re := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hmem := Finset.single_le_sum (f := fun j => (1 : ℝ) * 1 * ((𝓕 f) (N.pos i - N.pos j)).re)
        (fun j _ => by simp [(hF_nn _).2]) hi
      simpa [sub_self, hF0] using hmem
    have h1 : (∑ i ∈ N.window s, (1 : ℝ)) / (Real.pi * s ^ 2) ≤ ρ ^ 2 / alpha + ε / 2 :=
      (div_le_div_of_nonneg_right hdiag (by positivity)).trans hs_up
    have h2 : ρ - ε / 2 < (∑ i ∈ N.window s, (1 : ℝ)) / (Real.pi * s ^ 2) := by
      simpa [PlanarWeighted.ofConfig2] using hs_lo
    linarith
  have hα_pos : 0 < alpha := by unfold alpha; positivity
  have hmul := (le_div_iff₀ hα_pos).mp hρ_le
  nlinarith

/-- Shared Fubini bound for integrating `planarWindowError` over `Metric.ball 0 s`. -/
private theorem integral_planarWindowError_le (f : 𝓢(E2, ℂ)) (ρ : ℝ) (P : PlanarWeighted)
    (hF_nn : ∀ ξ : E2, 0 ≤ ((𝓕 f) ξ).re) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    0 ≤ (∫ t in Metric.ball (0 : E2) s, planarWindowError f ρ P R t) ∧
    (∫ t in Metric.ball (0 : E2) s, planarWindowError f ρ P R t) ≤
      (Real.pi * R ^ 2) *
        ((∑ i ∈ P.N.window (s + R), |P.w i - ρ / alpha|) +
          ∑ i ∈ P.N.window (s + R),
            ∑ j ∈ (P.N.window (s + R)).erase i,
              if ‖P.N.pos i - P.N.pos j‖ < 2 * R then ((𝓕 f) (P.N.pos i - P.N.pos j)).re else 0) := by
  let W : Finset P.N.Site := P.N.window (s + R)
  have hmem_W {t : E2} (ht : t ∈ Metric.ball (0 : E2) s) {i : P.N.Site}
      (hi : i ∈ (P.translate (-t)).N.window R) : i ∈ W := by
    have htn : ‖t‖ < s := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hni : ‖P.N.pos i - t‖ < R := by
      have h1 := Config2.mem_window.mp hi
      change ‖P.N.pos i + -t‖ < R at h1; rwa [← sub_eq_add_neg] at h1
    refine Config2.mem_window.mpr ?_
    calc ‖P.N.pos i‖ = ‖(P.N.pos i - t) + t‖ := by rw [sub_add_cancel]
      _ ≤ ‖P.N.pos i - t‖ + ‖t‖ := norm_add_le _ _
      _ < s + R := by linarith
  -- Rewrite `planarWindowError f ρ P R t` on `Metric.ball 0 s` as a fixed finite sum over `W`!
  let g1 (i : P.N.Site) (t : E2) : ℝ :=
    (Metric.ball (P.N.pos i) R).indicator (fun _ => |P.w i - ρ / alpha|) t
  let g2 (i j : P.N.Site) (t : E2) : ℝ :=
    (Metric.ball (P.N.pos i) R ∩ Metric.ball (P.N.pos j) R).indicator
      (fun _ => ((𝓕 f) (P.N.pos i - P.N.pos j)).re) t
  have heq_on {t : E2} (ht : t ∈ Metric.ball (0 : E2) s) :
      planarWindowError f ρ P R t =
        (∑ i ∈ W, g1 i t) + ∑ i ∈ W, ∑ j ∈ W.erase i, g2 i j t := by
    unfold planarWindowError
    have hsub : (P.translate (-t)).N.window R ⊆ W := fun i hi => hmem_W ht hi
    have hiff (i : (P.translate (-t)).N.Site) : i ∈ (P.translate (-t)).N.window R ↔ t ∈ Metric.ball (P.N.pos i) R := by
      rw [Config2.mem_window, Metric.mem_ball, dist_eq_norm]
      change ‖P.N.pos i + -t‖ < R ↔ ‖t - P.N.pos i‖ < R
      rw [← sub_eq_add_neg, norm_sub_rev]
    congr 1
    · calc (∑ i ∈ (P.translate (-t)).N.window R, |P.w i - ρ / alpha|)
          = ∑ i ∈ (P.translate (-t)).N.window R, g1 i t :=
            Finset.sum_congr rfl fun i hi => by
              simp only [g1, Set.indicator_of_mem ((hiff i).mp hi)]
        _ = ∑ i ∈ W, g1 i t :=
            Finset.sum_subset hsub fun i _ hi => by
              simp only [g1, Set.indicator_of_notMem (mt (hiff i).mpr hi)]
    · calc (∑ i ∈ (P.translate (-t)).N.window R,
            ∑ j ∈ ((P.translate (-t)).N.window R).erase i, ((𝓕 f) (P.N.pos i - P.N.pos j)).re)
          = ∑ i ∈ (P.translate (-t)).N.window R, ∑ j ∈ W.erase i, g2 i j t := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hsub_e : ((P.translate (-t)).N.window R).erase i ⊆ W.erase i := Finset.erase_subset_erase i hsub
            calc (∑ j ∈ ((P.translate (-t)).N.window R).erase i, ((𝓕 f) (P.N.pos i - P.N.pos j)).re)
                = ∑ j ∈ ((P.translate (-t)).N.window R).erase i, g2 i j t :=
                  Finset.sum_congr rfl fun j hj => by
                    simp only [g2, Set.indicator_of_mem (Set.mem_inter ((hiff i).mp hi) ((hiff j).mp (Finset.mem_erase.mp hj).2))]
              _ = ∑ j ∈ W.erase i, g2 i j t :=
                  Finset.sum_subset hsub_e fun j hj hnot => by
                    have hnotj : j ∉ (P.translate (-t)).N.window R := fun h =>
                      hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, h⟩)
                    simp only [g2, Set.indicator_of_notMem (fun h : t ∈ Metric.ball (P.N.pos i) R ∩ Metric.ball (P.N.pos j) R => hnotj ((hiff j).mpr h.2))]
        _ = ∑ i ∈ W, ∑ j ∈ W.erase i, g2 i j t :=
            Finset.sum_subset hsub fun i _ hi =>
              Finset.sum_eq_zero fun j _ => by
                simp only [g2, Set.indicator_of_notMem (fun h : t ∈ Metric.ball (P.N.pos i) R ∩ Metric.ball (P.N.pos j) R => hi ((hiff i).mpr h.1))]
  have hint_g1 (i : P.N.Site) : IntegrableOn (g1 i) (Metric.ball (0 : E2) s) volume :=
    (integrableOn_const (by rw [volume_ball_e2 0 hs.le]; exact ENNReal.ofReal_lt_top.ne)).indicator
      Metric.isOpen_ball.measurableSet
  have hint_g2 (i j : P.N.Site) : IntegrableOn (g2 i j) (Metric.ball (0 : E2) s) volume :=
    (integrableOn_const (by rw [volume_ball_e2 0 hs.le]; exact ENNReal.ofReal_lt_top.ne)).indicator
      (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet
  have hint_eq : (∫ t in Metric.ball (0 : E2) s, planarWindowError f ρ P R t) =
      (∑ i ∈ W, ∫ t in Metric.ball (0 : E2) s, g1 i t) +
      ∑ i ∈ W, ∑ j ∈ W.erase i, ∫ t in Metric.ball (0 : E2) s, g2 i j t := by
    rw [MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun t ht => heq_on ht),
      MeasureTheory.integral_add (MeasureTheory.integrable_finsetSum _ fun i _ => hint_g1 i)
        (MeasureTheory.integrable_finsetSum _ fun i _ => MeasureTheory.integrable_finsetSum _ fun j _ => hint_g2 i j),
      MeasureTheory.integral_finsetSum _ fun i _ => hint_g1 i,
      MeasureTheory.integral_finsetSum _ fun i _ => MeasureTheory.integrable_finsetSum _ fun j _ => hint_g2 i j]
    congr 1; refine Finset.sum_congr rfl fun i _ => MeasureTheory.integral_finsetSum _ fun j _ => hint_g2 i j
  constructor
  · exact MeasureTheory.setIntegral_nonneg Metric.isOpen_ball.measurableSet fun t _ => by
      unfold planarWindowError
      exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF_nn _)
  · rw [hint_eq, mul_add]
    refine add_le_add ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : (∫ t in Metric.ball (0 : E2) s, g1 i t) ≤ ∫ t in Metric.ball (P.N.pos i) R, |P.w i - ρ / alpha| := by
        dsimp only [g1]
        rw [MeasureTheory.setIntegral_indicator Metric.isOpen_ball.measurableSet]
        exact MeasureTheory.setIntegral_mono_set (integrableOn_const (by
          rw [volume_ball_e2 _ hR.le]; exact ENNReal.ofReal_lt_top.ne))
          (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall Set.inter_subset_right)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_ball_e2 _ hR.le,
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hnear : ‖P.N.pos i - P.N.pos j‖ < 2 * R
      · rw [ite_eq_left hnear]
        have h1 : (∫ t in Metric.ball (0 : E2) s, g2 i j t) ≤
            ∫ t in Metric.ball (P.N.pos i) R, ((𝓕 f) (P.N.pos i - P.N.pos j)).re := by
          dsimp only [g2]
          rw [MeasureTheory.setIntegral_indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet]
          exact MeasureTheory.setIntegral_mono_set (integrableOn_const (by
            rw [volume_ball_e2 _ hR.le]; exact ENNReal.ofReal_lt_top.ne))
            (Eventually.of_forall fun _ => hF_nn _)
            (Eventually.of_forall (Set.inter_subset_right.trans Set.inter_subset_left))
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, volume_ball_e2 _ hR.le,
          ENNReal.toReal_ofReal (by positivity)] at h1
        exact h1
      · rw [ite_eq_right hnear, mul_zero]
        have hempty : Metric.ball (P.N.pos i) R ∩ Metric.ball (P.N.pos j) R = ∅ := by
          ext t; simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hi, hj⟩
          have ht := dist_triangle (P.N.pos i) t (P.N.pos j)
          rw [dist_comm (P.N.pos i) t] at ht
          rw [dist_eq_norm] at ht; exact hnear (by linarith)
        have h0 : (fun t => g2 i j t) = fun _ => 0 := by funext t; simp [g2, hempty]
        rw [h0, MeasureTheory.integral_zero]

/-- **Case 1 of Section 2 (Fubini window-error vanishing):**
if `N` has upper centered-disk density `≤ α`, the spatial average of `planarWindowError` over
`t ∈ D_s` tends to `0` for every fixed radius `R > 0`. -/
theorem planar_window_error_avg_zero_case1
    {P : PlanarWeighted} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : P.N.TranslationBounded) (hm : P.MassBounded) (hg : P.UnitGap ρ)
    (hcase1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : ℝ in atTop,
      ((P.N.window s).card : ℝ) / (Real.pi * s ^ 2) ≤ alpha + ε)
    (f : 𝓢(E2, ℂ))
    (hf_real : ∀ x : E2, (f x).im = 0)
    (hf0 : (f 0).re = 2 / Real.sqrt 3)
    (hf_le : ∀ x : E2, 1 ≤ ‖x‖ → (f x).re ≤ 0)
    (hF0 : ((𝓕 f) 0).re = 1)
    (hF_nonneg : ∀ ξ : E2, ((𝓕 f) ξ).im = 0 ∧ 0 ≤ ((𝓕 f) ξ).re)
    (R : ℝ) (hR : 0 < R) :
    Tendsto (fun s : ℝ =>
      (∫ t in Metric.ball (0 : E2) s, planarWindowError f ρ P R t) / (Real.pi * s ^ 2))
      atTop (𝓝 0) := by
  have hα_pos : 0 < alpha := by unfold alpha; positivity
  let c : ℝ := ρ / alpha
  have hc_pos : 0 < c := div_pos hρ hα_pos
  have hdens := planar_density_of_gap hm hg
  have hup := packing_energy_upper_bound hm hg f hf_real hf0 hf_le hF_nonneg
  -- Step 1: Total excess `E(s) := (∑ (w_i - c)² + ∑_{i ≠ j} w_i w_j (𝓕 f)(pos i - pos j).re) / (π s²) → 0`!
  let E (s : ℝ) : ℝ :=
    ((∑ i ∈ P.N.window s, (P.w i - c) ^ 2) +
      ∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
        P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) / (Real.pi * s ^ 2)
  have hE_nn (s : ℝ) : 0 ≤ E s := by
    dsimp only [E]
    refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (P.w_nonneg _) (P.w_nonneg _)) (hF_nonneg _).2)) (by positivity)
  have hE_zero : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hev := ((hup (ε / 3) (by positivity)).and
      (hdens.eventually (lt_mem_nhds (by
        have : 0 < ε / (6 * c) := by positivity
        linarith : ρ - ε / (6 * c) < ρ)))).and
      ((hcase1 (ε / (3 * c ^ 2)) (by positivity)).and (eventually_gt_atTop (0 : ℝ)))
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨S₀, fun s hs => ?_⟩
    rcases hS₀ s hs with ⟨⟨hs_up, hs_lo⟩, ⟨hs_c1, hs_pos⟩⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn s)]
    have hid : (∑ i ∈ P.N.window s, (P.w i - c) ^ 2) +
        (∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
          P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) =
        (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
          P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) -
        2 * c * (∑ i ∈ P.N.window s, P.w i) + c ^ 2 * ((P.N.window s).card : ℝ) := by
      have hdiag : (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
          P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) =
          (∑ i ∈ P.N.window s, P.w i ^ 2) +
          ∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
            P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.add_sum_erase _ _ hi, sub_self, hF0, mul_one, sq]
      rw [hdiag]
      have hsq_exp : (∑ i ∈ P.N.window s, (P.w i - c) ^ 2) =
          (∑ i ∈ P.N.window s, P.w i ^ 2) - 2 * c * (∑ i ∈ P.N.window s, P.w i) +
          c ^ 2 * ((P.N.window s).card : ℝ) := by
        have h1 : (∑ i ∈ P.N.window s, (P.w i - c) ^ 2) =
            ∑ i ∈ P.N.window s, (P.w i ^ 2 - 2 * c * P.w i + c ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          nsmul_eq_mul, mul_comm ((P.N.window s).card : ℝ)]
      linarith
    have hE_eq : E s =
        (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
          P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) / (Real.pi * s ^ 2) -
        2 * c * ((∑ i ∈ P.N.window s, P.w i) / (Real.pi * s ^ 2)) +
        c ^ 2 * (((P.N.window s).card : ℝ) / (Real.pi * s ^ 2)) := by
      dsimp only [E]; rw [hid]; ring
    rw [hE_eq]
    have hc_id : ρ ^ 2 / alpha - 2 * c * ρ + c ^ 2 * alpha = 0 := by
      dsimp only [c]; field_simp [hα_pos.ne']; ring
    have h1 : -2 * c * ((∑ i ∈ P.N.window s, P.w i) / (Real.pi * s ^ 2)) <
        -2 * c * ρ + ε / 3 := by
      have hmul := mul_lt_mul_of_pos_left hs_lo (show 0 < 2 * c by positivity)
      have : 2 * c * (ε / (6 * c)) = ε / 3 := by field_simp [hc_pos.ne']; ring
      linarith
    have h2 : c ^ 2 * (((P.N.window s).card : ℝ) / (Real.pi * s ^ 2)) ≤ c ^ 2 * alpha + ε / 3 := by
      have hmul := mul_le_mul_of_nonneg_left hs_c1 (sq_nonneg c)
      have : c ^ 2 * (ε / (3 * c ^ 2)) = ε / 3 := by field_simp [hc_pos.ne']
      linarith
    linarith
  -- Step 2: Uniform neighbor-count bound `M2R` in balls of radius `2 R` and `‖𝓕 f‖_∞ ≤ CF`.
  obtain ⟨MN, hMN⟩ := hb
  let K2 : ℕ := Nat.ceil (2 * R) + 1
  let G2 : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(K2 : ℤ)) (K2 : ℤ)) ×ˢ (Finset.Icc (-(K2 : ℤ)) (K2 : ℤ))
  have hnbhd (y : E2) : ((P.N.translate (-y)).window (2 * R)).card ≤ G2.card * MN := by
    have hsub : (P.N.translate (-y)).window (2 * R) ⊆
        G2.biUnion fun p => (P.N.translate (-y - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1 := by
      intro i hi
      rw [Config2.mem_window] at hi
      have hni : ‖P.N.pos i - y‖ < 2 * R := by
        change ‖P.N.pos i + -y‖ < 2 * R at hi; rwa [← sub_eq_add_neg] at hi
      let w : E2 := P.N.pos i - y
      let p0 : ℤ := ⌊w 0 + 1 / 2⌋; let p1 : ℤ := ⌊w 1 + 1 / 2⌋
      refine Finset.mem_biUnion.mpr ⟨(p0, p1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩
      · have hw0 : |w 0| ≤ 2 * R := by
          have h1 := PiLp.norm_apply_le w 0; rw [Real.norm_eq_abs] at h1; exact h1.trans hni.le
        have hK : 2 * R + 1 ≤ (K2 : ℝ) := by dsimp only [K2]; push_cast; linarith [Nat.le_ceil (2 * R)]
        exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hw0).1]),
          Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hw0).2])⟩
      · have hw1 : |w 1| ≤ 2 * R := by
          have h1 := PiLp.norm_apply_le w 1; rw [Real.norm_eq_abs] at h1; exact h1.trans hni.le
        have hK : 2 * R + 1 ≤ (K2 : ℝ) := by dsimp only [K2]; push_cast; linarith [Nat.le_ceil (2 * R)]
        exact ⟨Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hw1).1]),
          Int.floor_le_iff.mpr (by push_cast; linarith [(abs_le.mp hw1).2])⟩
      · refine Config2.mem_window.mpr ?_
        change ‖P.N.pos i + (-y - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])‖ < 1
        have : P.N.pos i + (-y - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]) =
            w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)] := by dsimp only [w]; abel
        rw [this]
        have h0 : |w 0 - (p0 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [p0]; linarith [Int.floor_le (w.ofLp 0 + 1 / 2)],
          by dsimp only [p0]; linarith [Int.lt_floor_add_one (w.ofLp 0 + 1 / 2)]⟩
        have h1 : |w 1 - (p1 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp only [p1]; linarith [Int.floor_le (w.ofLp 1 + 1 / 2)],
          by dsimp only [p1]; linarith [Int.lt_floor_add_one (w.ofLp 1 + 1 / 2)]⟩
        have hsq : ‖w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)]‖ ^ 2 ≤ 1 / 2 := by
          rw [norm_sq_e2]; simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [(abs_le.mp h0).1, (abs_le.mp h0).2, (abs_le.mp h1).1, (abs_le.mp h1).2]
        nlinarith [norm_nonneg (w - WithLp.toLp 2 ![(p0 : ℝ), (p1 : ℝ)])]
    calc ((P.N.translate (-y)).window (2 * R)).card
        ≤ (G2.biUnion fun p => (P.N.translate (-y - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ G2, ((P.N.translate (-y - WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).window 1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ G2, MN := Finset.sum_le_sum fun p _ => hMN _
      _ = G2.card * MN := by simp
  obtain ⟨CF, hCF0, hCF⟩ := schwartz_e2_norm_decay (𝓕 f)
  have hF_bd (ξ : E2) : ((𝓕 f) ξ).re ≤ CF := by
    have h1 := (Complex.re_le_norm _).trans (hCF ξ)
    have h2 : CF / (1 + ‖ξ‖ ^ 6) ≤ CF := div_le_self hCF0 (by linarith [pow_nonneg (norm_nonneg ξ) 6])
    exact h1.trans h2
  -- Step 3: Bound `∑_{W_s} |w_i - c|` and `∑_{i≠j, ‖pos i - pos j‖ < 2R} (𝓕 f)(pos i - pos j).re` by `E(s)`!
  have hL1_zero : Tendsto (fun s : ℝ => (∑ i ∈ P.N.window s, |P.w i - c|) / (Real.pi * s ^ 2)) atTop (𝓝 0) := by
    have hcs (s : ℝ) (hs : 0 < s) :
        ((∑ i ∈ P.N.window s, |P.w i - c|) / (Real.pi * s ^ 2)) ^ 2 ≤
          (((P.N.window s).card : ℝ) / (Real.pi * s ^ 2)) * E s := by
      have hsq : (∑ i ∈ P.N.window s, |P.w i - c|) ^ 2 ≤
          ((P.N.window s).card : ℝ) * ∑ i ∈ P.N.window s, (P.w i - c) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (P.N.window s) (fun _ => (1 : ℝ)) (fun i => |P.w i - c|)
        simpa [sq_abs] using h1
      have hE_ge : (∑ i ∈ P.N.window s, (P.w i - c) ^ 2) / (Real.pi * s ^ 2) ≤ E s := by
        dsimp only [E]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith [Finset.sum_nonneg (s := P.N.window s) fun i _ =>
          Finset.sum_nonneg (s := (P.N.window s).erase i) fun j _ =>
            mul_nonneg (mul_nonneg (P.w_nonneg i) (P.w_nonneg j)) (hF_nonneg (P.N.pos i - P.N.pos j)).2]
      have hpi2 : 0 < (Real.pi * s ^ 2) ^ 2 := by positivity
      calc ((∑ i ∈ P.N.window s, |P.w i - c|) / (Real.pi * s ^ 2)) ^ 2
          = (∑ i ∈ P.N.window s, |P.w i - c|) ^ 2 / (Real.pi * s ^ 2) ^ 2 := div_pow _ _ 2
        _ ≤ (((P.N.window s).card : ℝ) * ∑ i ∈ P.N.window s, (P.w i - c) ^ 2) / (Real.pi * s ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hsq hpi2.le
        _ = (((P.N.window s).card : ℝ) / (Real.pi * s ^ 2)) * ((∑ i ∈ P.N.window s, (P.w i - c) ^ 2) / (Real.pi * s ^ 2)) := by ring
        _ ≤ (((P.N.window s).card : ℝ) / (Real.pi * s ^ 2)) * E s :=
            mul_le_mul_of_nonneg_left hE_ge (by positivity)
    have hsq_zero : Tendsto (fun s : ℝ => ((∑ i ∈ P.N.window s, |P.w i - c|) / (Real.pi * s ^ 2)) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ (by simpa using hE_zero.const_mul (alpha + 1))
      filter_upwards [(hcase1 1 zero_lt_one).and (eventually_gt_atTop (0 : ℝ))] with s ⟨hc1, hs⟩
      exact (hcs s hs).trans (mul_le_mul_of_nonneg_right hc1 (hE_nn s))
    have hsqrt := hsq_zero.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  -- Step 4: Bound the good-pair + bad-pair sum on `W_{s+R}` and squeeze to `0`!
  let Cbad : ℝ := 2 * ((G2.card * MN : ℕ) : ℝ) * CF * (2 / c)
  have hCbad_nn : 0 ≤ Cbad := by dsimp only [Cbad]; positivity
  have hpair_bd (s : ℝ) :
      (∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
        if ‖P.N.pos i - P.N.pos j‖ < 2 * R then ((𝓕 f) (P.N.pos i - P.N.pos j)).re else 0) ≤
      (4 / c ^ 2) * (∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
        P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) +
      Cbad * (∑ i ∈ P.N.window s, |P.w i - c|) := by
    let W := P.N.window s
    -- Pointwise split for each `i ∈ W`, `j ∈ W.erase i` with `‖pos i - pos j‖ < 2 R`:
    -- either both `w_i, w_j ≥ c/2` (good), or `|w_i - c| ≥ c/2` (i bad), or `|w_j - c| ≥ c/2` (j bad)!
    have hpt (i j : P.N.Site) :
        (if ‖P.N.pos i - P.N.pos j‖ < 2 * R then ((𝓕 f) (P.N.pos i - P.N.pos j)).re else 0) ≤
        (4 / c ^ 2) * (P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) +
        (if ‖P.N.pos i - P.N.pos j‖ < 2 * R then CF * (2 / c) * (|P.w i - c| + |P.w j - c|) else 0) := by
      by_cases hnear : ‖P.N.pos i - P.N.pos j‖ < 2 * R
      · rw [ite_eq_left hnear, ite_eq_left hnear]
        by_cases hgood : c / 2 ≤ P.w i ∧ c / 2 ≤ P.w j
        · have h1 : c ^ 2 / 4 ≤ P.w i * P.w j := by nlinarith
          have h2 : 1 ≤ (4 / c ^ 2) * (P.w i * P.w j) := by
            have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / c ^ 2 by positivity)
            have heq : 4 / c ^ 2 * (c ^ 2 / 4) = 1 := by field_simp [hc_pos.ne']
            linarith
          have h3 : ((𝓕 f) (P.N.pos i - P.N.pos j)).re ≤
              (4 / c ^ 2) * (P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) := by
            have := mul_le_mul_of_nonneg_right h2 (hF_nonneg (P.N.pos i - P.N.pos j)).2
            linarith
          linarith [mul_nonneg (mul_nonneg hCF0 (by positivity : 0 ≤ 2 / c))
            (add_nonneg (abs_nonneg (P.w i - c)) (abs_nonneg (P.w j - c)))]
        · have hbad : c / 2 ≤ |P.w i - c| + |P.w j - c| := by
            push Not at hgood
            by_cases hi : c / 2 ≤ P.w i
            · have hj := hgood hi
              have : c / 2 ≤ |P.w j - c| := by rw [abs_of_neg (by linarith)]; linarith
              linarith [abs_nonneg (P.w i - c)]
            · push Not at hi
              have : c / 2 ≤ |P.w i - c| := by rw [abs_of_neg (by linarith)]; linarith
              linarith [abs_nonneg (P.w j - c)]
          have h1 : 1 ≤ (2 / c) * (|P.w i - c| + |P.w j - c|) := by
            have := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 2 / c by positivity)
            have heq : 2 / c * (c / 2) = 1 := by field_simp [hc_pos.ne']
            linarith
          have h2 : ((𝓕 f) (P.N.pos i - P.N.pos j)).re ≤ CF * (2 / c) * (|P.w i - c| + |P.w j - c|) :=
            (hF_bd _).trans (by nlinarith)
          have hnn : 0 ≤ (4 / c ^ 2) * (P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) :=
            mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (P.w_nonneg i) (P.w_nonneg j)) (hF_nonneg _).2)
          linarith
      · rw [ite_eq_right hnear, ite_eq_right hnear, add_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (P.w_nonneg i) (P.w_nonneg j)) (hF_nonneg _).2)
    have hsum_pt := Finset.sum_le_sum (s := W) fun i _ =>
      Finset.sum_le_sum (s := W.erase i) fun j _ => hpt i j
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
    refine hsum_pt.trans (add_le_add_right ?_ _)
    -- Bound the `bad` double sum by `Cbad * ∑_{i ∈ W} |w_i - c|`!
    have hbad_sum : (∑ i ∈ W, ∑ j ∈ W.erase i,
        if ‖P.N.pos i - P.N.pos j‖ < 2 * R then CF * (2 / c) * (|P.w i - c| + |P.w j - c|) else 0) ≤
        Cbad * ∑ i ∈ W, |P.w i - c| := by
      -- Split into `|w_i - c|` part + `|w_j - c|` part (symmetric by swapping `i ↔ j`)!
      have hsplit : (∑ i ∈ W, ∑ j ∈ W.erase i,
          if ‖P.N.pos i - P.N.pos j‖ < 2 * R then CF * (2 / c) * (|P.w i - c| + |P.w j - c|) else 0) =
          (∑ i ∈ W, ∑ j ∈ W.erase i, if ‖P.N.pos i - P.N.pos j‖ < 2 * R then CF * (2 / c) * |P.w i - c| else 0) +
          (∑ i ∈ W, ∑ j ∈ W.erase i, if ‖P.N.pos i - P.N.pos j‖ < 2 * R then CF * (2 / c) * |P.w j - c| else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split <;> ring
      have hsymm : (∑ i ∈ W, ∑ j ∈ W.erase i, if ‖P.N.pos i - P.N.pos j‖ < 2 * R then CF * (2 / c) * |P.w j - c| else 0) =
          ∑ i ∈ W, ∑ j ∈ W.erase i, if ‖P.N.pos i - P.N.pos j‖ < 2 * R then CF * (2 / c) * |P.w i - c| else 0 := by
        have h1 (g : P.N.Site → P.N.Site → ℝ) :
            (∑ i ∈ W, ∑ j ∈ W.erase i, g i j) = ∑ i ∈ W, ∑ j ∈ W, if j ≠ i then g i j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_erase_eq_sub (by assumption : i ∈ W)]
          rw [← Finset.sum_filter]
          have : W.filter (· ≠ i) = W.erase i := by ext x; simp [Finset.mem_erase, and_comm]
          rw [this, Finset.sum_erase_eq_sub (by assumption : i ∈ W)]
        rw [h1, Finset.sum_comm, h1]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : j = i
        · simp [hij]
        · have hij' : i ≠ j := Ne.symm hij
          simp only [hij, hij', ne_eq, not_false_eq_true, ↓reduceIte, norm_sub_rev]
      rw [hsplit, hsymm, ← two_mul]
      have hhalf : (∑ i ∈ W, ∑ j ∈ W.erase i,
          if ‖P.N.pos i - P.N.pos j‖ < 2 * R then CF * (2 / c) * |P.w i - c| else 0) ≤
          ((G2.card * MN : ℕ) : ℝ) * (CF * (2 / c)) * ∑ i ∈ W, |P.w i - c| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsub_nb : (W.erase i).filter (fun j => ‖P.N.pos i - P.N.pos j‖ < 2 * R) ⊆
            (P.N.translate (-P.N.pos i)).window (2 * R) := by
          intro j hj
          have hlt := (Finset.mem_filter.mp hj).2
          refine Config2.mem_window.mpr ?_
          change ‖P.N.pos j + -P.N.pos i‖ < 2 * R
          rw [← sub_eq_add_neg, norm_sub_rev]; exact hlt
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (((W.erase i).filter (fun j => ‖P.N.pos i - P.N.pos j‖ < 2 * R)).card : ℝ) ≤
            ((G2.card * MN : ℕ) : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_nb).trans (hnbhd (P.N.pos i))
        have := mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg hCF0 (by positivity : 0 ≤ 2 / c)) (abs_nonneg (P.w i - c)))
        linarith
      dsimp only [Cbad]; linarith
    exact hbad_sum
  -- Squeeze `(∫_{B_s} planarWindowError) / (π s²) → 0`!
  have hrhs_zero : Tendsto (fun s : ℝ =>
      (Real.pi * R ^ 2) * (((s + R) / s) ^ 2) *
        ((1 + Cbad) * ((∑ i ∈ P.N.window (s + R), |P.w i - c|) / (Real.pi * (s + R) ^ 2)) +
          (4 / c ^ 2) * E (s + R))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun s : ℝ => s + R) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
    have hrat : Tendsto (fun s : ℝ => ((s + R) / s) ^ 2) atTop (𝓝 1) := by
      have hr : Tendsto (fun s : ℝ => (s + R) / s) atTop (𝓝 1) := by
        have hrew : (fun s : ℝ => (s + R) / s) =ᶠ[atTop] fun s : ℝ => 1 + R * s⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; field_simp [hs.ne']
        have ht : Tendsto (fun s : ℝ => (1 : ℝ) + R * s⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul R)
        exact ht.congr' hrew.symm
      simpa using hr.pow 2
    have h1 := ((hL1_zero.comp hshift).const_mul (1 + Cbad)).add ((hE_zero.comp hshift).const_mul (4 / c ^ 2))
    simpa using ((hrat.const_mul (Real.pi * R ^ 2)).mul h1)
  refine squeeze_zero' ?_ ?_ hrhs_zero
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_nonneg (integral_planarWindowError_le f ρ P (fun ξ => (hF_nonneg ξ).2) hR hs).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h1 := (integral_planarWindowError_le f ρ P (fun ξ => (hF_nonneg ξ).2) hR hs).2
    have h2 := hpair_bd (s + R)
    have hE_ge : (∑ i ∈ P.N.window (s + R), ∑ j ∈ (P.N.window (s + R)).erase i,
        P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) ≤
        E (s + R) * (Real.pi * (s + R) ^ 2) := by
      dsimp only [E]; rw [div_mul_cancel₀ _ (by positivity)]
      linarith [Finset.sum_nonneg (s := P.N.window (s + R)) fun i _ => sq_nonneg (P.w i - c)]
    have hcomb : (∫ t in Metric.ball (0 : E2) s, planarWindowError f ρ P R t) ≤
        (Real.pi * R ^ 2) * ((1 + Cbad) * (∑ i ∈ P.N.window (s + R), |P.w i - c|) +
          (4 / c ^ 2) * (E (s + R) * (Real.pi * (s + R) ^ 2))) := by
      have h3 : (∑ i ∈ P.N.window (s + R), |P.w i - c|) +
          (∑ i ∈ P.N.window (s + R), ∑ j ∈ (P.N.window (s + R)).erase i,
            if ‖P.N.pos i - P.N.pos j‖ < 2 * R then ((𝓕 f) (P.N.pos i - P.N.pos j)).re else 0) ≤
          (1 + Cbad) * (∑ i ∈ P.N.window (s + R), |P.w i - c|) +
          (4 / c ^ 2) * (E (s + R) * (Real.pi * (s + R) ^ 2)) := by
        have := mul_le_mul_of_nonneg_left hE_ge (show 0 ≤ 4 / c ^ 2 by positivity)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    refine (div_le_div_of_nonneg_right hcomb (by positivity)).trans_eq ?_
    have hsR_ne : s + R ≠ 0 := by linarith
    field_simp [Real.pi_pos.ne', hs.ne', hsR_ne]

/-- **Case 2 of Section 2 (Fubini window-error vanishing):**
if every slot weight satisfies `w_i ≥ ρ / α`, the spatial average of `planarWindowError` over
`t ∈ D_s` tends to `0` for every fixed radius `R > 0`. -/
theorem planar_window_error_avg_zero_case2
    {P : PlanarWeighted} {ρ : ℝ} (hρ : 0 < ρ)
    (_hb : P.N.TranslationBounded) (hm : P.MassBounded) (hg : P.UnitGap ρ)
    (hcase2 : ∀ i : P.N.Site, ρ / alpha ≤ P.w i)
    (f : 𝓢(E2, ℂ))
    (hf_real : ∀ x : E2, (f x).im = 0)
    (hf0 : (f 0).re = 2 / Real.sqrt 3)
    (hf_le : ∀ x : E2, 1 ≤ ‖x‖ → (f x).re ≤ 0)
    (hF0 : ((𝓕 f) 0).re = 1)
    (hF_nonneg : ∀ ξ : E2, ((𝓕 f) ξ).im = 0 ∧ 0 ≤ ((𝓕 f) ξ).re)
    (R : ℝ) (hR : 0 < R) :
    Tendsto (fun s : ℝ =>
      (∫ t in Metric.ball (0 : E2) s, planarWindowError f ρ P R t) / (Real.pi * s ^ 2))
      atTop (𝓝 0) := by
  have hα_pos : 0 < alpha := by unfold alpha; positivity
  let c : ℝ := ρ / alpha
  have hc_pos : 0 < c := div_pos hρ hα_pos
  have hdens := planar_density_of_gap hm hg
  have hup := packing_energy_upper_bound hm hg f hf_real hf0 hf_le hF_nonneg
  -- Excess `E2(s) := ((∑_{W_s} ∑_{W_s} w_i w_j (𝓕 f)(pos i - pos j).re) - c * ∑_{W_s} w_i) / (π s²) → 0`!
  let E2 (s : ℝ) : ℝ :=
    ((∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
        P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) -
      c * (∑ i ∈ P.N.window s, P.w i)) / (Real.pi * s ^ 2)
  have hE2_ge (s : ℝ) (hs : 0 < s) :
      (c * (∑ i ∈ P.N.window s, |P.w i - c|) +
        c ^ 2 * (∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
          ((𝓕 f) (P.N.pos i - P.N.pos j)).re)) / (Real.pi * s ^ 2) ≤ E2 s := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hdiag : (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
        P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) =
        (∑ i ∈ P.N.window s, P.w i ^ 2) +
        ∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
          P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase _ _ hi, sub_self, hF0, mul_one, sq]
    rw [hdiag]
    have h1 : c * (∑ i ∈ P.N.window s, |P.w i - c|) ≤
        (∑ i ∈ P.N.window s, P.w i ^ 2) - c * (∑ i ∈ P.N.window s, P.w i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : c ≤ P.w i := hcase2 i
      rw [abs_of_nonneg (sub_nonneg.mpr hi)]; nlinarith
    have h2 : c ^ 2 * (∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
        ((𝓕 f) (P.N.pos i - P.N.pos j)).re) ≤
        ∑ i ∈ P.N.window s, ∑ j ∈ (P.N.window s).erase i,
          P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hprod : c ^ 2 ≤ P.w i * P.w j := by nlinarith [hcase2 i, hcase2 j]
      have := mul_le_mul_of_nonneg_right hprod (hF_nonneg (P.N.pos i - P.N.pos j)).2
      linarith
    linarith
  have hE2_zero : Tendsto E2 atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hev := ((hup (ε / 2) (by positivity)).and
      (hdens.eventually (lt_mem_nhds (by
        have : 0 < ε / (2 * c) := by positivity
        linarith : ρ - ε / (2 * c) < ρ)))).and (eventually_gt_atTop (0 : ℝ))
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨S₀, fun s hs => ?_⟩
    rcases hS₀ s hs with ⟨⟨hs_up, hs_lo⟩, hs_pos⟩
    have hnn : 0 ≤ E2 s := (div_nonneg (add_nonneg
      (mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (sq_nonneg c) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => (hF_nonneg _).2))) (by positivity)).trans (hE2_ge s hs_pos)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hrew : E2 s =
        (∑ i ∈ P.N.window s, ∑ j ∈ P.N.window s,
          P.w i * P.w j * ((𝓕 f) (P.N.pos i - P.N.pos j)).re) / (Real.pi * s ^ 2) -
        c * ((∑ i ∈ P.N.window s, P.w i) / (Real.pi * s ^ 2)) := by dsimp only [E2]; ring
    rw [hrew]
    have hcρ : c * ρ = ρ ^ 2 / alpha := by dsimp only [c]; ring
    have hmul := mul_lt_mul_of_pos_left hs_lo hc_pos
    have h2 : c * (ε / (2 * c)) = ε / 2 := by field_simp [hc_pos.ne']
    linarith
  let Cinv : ℝ := max (c⁻¹) ((c ^ 2)⁻¹)
  have hCinv_pos : 0 < Cinv := lt_of_lt_of_le (inv_pos.mpr hc_pos) (le_max_left _ _)
  have hrhs_zero : Tendsto (fun s : ℝ =>
      (Real.pi * R ^ 2) * (((s + R) / s) ^ 2) * (Cinv * E2 (s + R))) atTop (𝓝 0) := by
    have hshift : Tendsto (fun s : ℝ => s + R) atTop atTop := tendsto_id.atTop_add tendsto_const_nhds
    have hrat : Tendsto (fun s : ℝ => ((s + R) / s) ^ 2) atTop (𝓝 1) := by
      have hr : Tendsto (fun s : ℝ => (s + R) / s) atTop (𝓝 1) := by
        have hrew : (fun s : ℝ => (s + R) / s) =ᶠ[atTop] fun s : ℝ => 1 + R * s⁻¹ := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; field_simp [hs.ne']
        have ht : Tendsto (fun s : ℝ => (1 : ℝ) + R * s⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul R)
        exact ht.congr' hrew.symm
      simpa using hr.pow 2
    simpa using ((hrat.const_mul (Real.pi * R ^ 2)).mul ((hE2_zero.comp hshift).const_mul Cinv))
  refine squeeze_zero' ?_ ?_ hrhs_zero
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact div_nonneg (integral_planarWindowError_le f ρ P (fun ξ => (hF_nonneg ξ).2) hR hs).1 (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    have h1 := (integral_planarWindowError_le f ρ P (fun ξ => (hF_nonneg ξ).2) hR hs).2
    have hdrop : (∑ i ∈ P.N.window (s + R), ∑ j ∈ (P.N.window (s + R)).erase i,
        if ‖P.N.pos i - P.N.pos j‖ < 2 * R then ((𝓕 f) (P.N.pos i - P.N.pos j)).re else 0) ≤
        ∑ i ∈ P.N.window (s + R), ∑ j ∈ (P.N.window (s + R)).erase i,
          ((𝓕 f) (P.N.pos i - P.N.pos j)).re :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
        split <;> [exact le_rfl; exact (hF_nonneg _).2]
    have hA_nn : 0 ≤ ∑ i ∈ P.N.window (s + R), |P.w i - c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB_nn : 0 ≤ ∑ i ∈ P.N.window (s + R), ∑ j ∈ (P.N.window (s + R)).erase i,
        ((𝓕 f) (P.N.pos i - P.N.pos j)).re :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF_nonneg _).2
    have hbound : (∑ i ∈ P.N.window (s + R), |P.w i - c|) +
        (∑ i ∈ P.N.window (s + R), ∑ j ∈ (P.N.window (s + R)).erase i,
          ((𝓕 f) (P.N.pos i - P.N.pos j)).re) ≤
        Cinv * (E2 (s + R) * (Real.pi * (s + R) ^ 2)) := by
      have hge := hE2_ge (s + R) (by linarith)
      have hmul := (div_le_iff₀ (show (0 : ℝ) < Real.pi * (s + R) ^ 2 by positivity)).mp hge
      have h1' : (∑ i ∈ P.N.window (s + R), |P.w i - c|) ≤ Cinv * (c * ∑ i ∈ P.N.window (s + R), |P.w i - c|) := by
        have : 1 ≤ Cinv * c := by
          have := mul_le_mul_of_nonneg_right (le_max_left (c⁻¹) ((c ^ 2)⁻¹)) hc_pos.le
          rwa [inv_mul_cancel₀ hc_pos.ne'] at this
        nlinarith
      have h2' : (∑ i ∈ P.N.window (s + R), ∑ j ∈ (P.N.window (s + R)).erase i,
          ((𝓕 f) (P.N.pos i - P.N.pos j)).re) ≤
          Cinv * (c ^ 2 * ∑ i ∈ P.N.window (s + R), ∑ j ∈ (P.N.window (s + R)).erase i,
            ((𝓕 f) (P.N.pos i - P.N.pos j)).re) := by
        have : 1 ≤ Cinv * c ^ 2 := by
          have := mul_le_mul_of_nonneg_right (le_max_right (c⁻¹) ((c ^ 2)⁻¹)) (sq_nonneg c)
          rwa [inv_mul_cancel₀ (sq_pos_of_pos hc_pos).ne'] at this
        nlinarith
      have := mul_le_mul_of_nonneg_left hmul hCinv_pos.le
      linarith
    have htot := h1.trans (mul_le_mul_of_nonneg_left ((add_le_add_right hdrop _).trans hbound) (by positivity))
    refine (div_le_div_of_nonneg_right htot (by positivity)).trans_eq ?_
    have hsR_ne : s + R ≠ 0 := by linarith
    field_simp [Real.pi_pos.ne', hs.ne', hsR_ne]

/-- **Zero-error triangular rigidity (Section 2 conclusion):**
if a translation-bounded, mass-bounded `PlanarWeighted` with unit gap `ρ > 0` has zero
`planarWindowError` on every centered disk `D_R`, then `N` is a single translate of a triangular
lattice of minimum `2 / √3` and every slot has weight `ρ / α`. -/
theorem triangular_of_zero_window_error
    {P : PlanarWeighted} {ρ : ℝ} (hρ : 0 < ρ)
    (_hb : P.N.TranslationBounded) (hm : P.MassBounded) (hg : P.UnitGap ρ)
    (f : 𝓢(E2, ℂ))
    (_hF0 : ((𝓕 f) 0).re = 1)
    (hF_nonneg : ∀ ξ : E2, ((𝓕 f) ξ).im = 0 ∧ 0 ≤ ((𝓕 f) ξ).re)
    (hF_zeros : ∀ ξ : E2, ((𝓕 f) ξ).re = 0 →
      ∃ k : ℕ, 0 < k ∧ ‖ξ‖ ^ 2 = (4 / 3 : ℝ) * (k : ℝ))
    (hzero : ∀ R : ℝ, 0 < R → planarWindowError f ρ P R 0 = 0) :
    ∃ (y₀ : E2) (b : Fin 2 → E2) (e : P.N.Site ≃ (Fin 2 → ℤ)),
      IsTriangularLattice2 b (2 / Real.sqrt 3) ∧
      (∀ i : P.N.Site, P.N.pos i = y₀ + shift2 b (e i)) ∧
      (∀ i : P.N.Site, P.w i = ρ / alpha) := by
  -- Step 1: Extract `P.w i = ρ / α` for all `i`, and `((𝓕 f)(pos i - pos j)).re = 0` for all `i ≠ j`!
  have hP_w (i : P.N.Site) : P.w i = ρ / alpha := by
    let R := ‖P.N.pos i‖ + 1
    have h0 := hzero R (by positivity)
    unfold planarWindowError at h0
    have h1_nn : 0 ≤ ∑ j ∈ (P.translate (-0)).N.window R, |P.w j - ρ / alpha| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2_nn : 0 ≤ ∑ a ∈ (P.translate (-0)).N.window R,
        ∑ b ∈ ((P.translate (-0)).N.window R).erase a, ((𝓕 f) (P.N.pos a - P.N.pos b)).re :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF_nonneg _).2
    have h1_zero : (∑ j ∈ (P.translate (-0)).N.window R, |P.w j - ρ / alpha|) = 0 := by linarith
    have hi_mem : i ∈ (P.translate (-0)).N.window R := by
      refine Config2.mem_window.mpr ?_; change ‖P.N.pos i + -0‖ < ‖P.N.pos i‖ + 1; simp
    have habs0 : |P.w i - ρ / alpha| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h1_zero i hi_mem
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  have hP_dist (i j : P.N.Site) (hij : i ≠ j) :
      ∃ k : ℕ, 0 < k ∧ ‖P.N.pos i - P.N.pos j‖ ^ 2 = (4 / 3 : ℝ) * (k : ℝ) := by
    let R := max ‖P.N.pos i‖ ‖P.N.pos j‖ + 1
    have h0 := hzero R (by positivity)
    unfold planarWindowError at h0
    have h1_nn : 0 ≤ ∑ a ∈ (P.translate (-0)).N.window R, |P.w a - ρ / alpha| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2_nn : 0 ≤ ∑ a ∈ (P.translate (-0)).N.window R,
        ∑ b ∈ ((P.translate (-0)).N.window R).erase a, ((𝓕 f) (P.N.pos a - P.N.pos b)).re :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hF_nonneg _).2
    have h2_zero : (∑ a ∈ (P.translate (-0)).N.window R,
        ∑ b ∈ ((P.translate (-0)).N.window R).erase a, ((𝓕 f) (P.N.pos a - P.N.pos b)).re) = 0 := by linarith
    have hi_mem : i ∈ (P.translate (-0)).N.window R := Config2.mem_window.mpr (by
      change ‖P.N.pos i + -0‖ < _; simp only [neg_zero, add_zero]; linarith [le_max_left ‖P.N.pos i‖ ‖P.N.pos j‖])
    have hj_mem : j ∈ ((P.translate (-0)).N.window R).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Config2.mem_window.mpr (by
        change ‖P.N.pos j + -0‖ < _; simp only [neg_zero, add_zero]; linarith [le_max_right ‖P.N.pos i‖ ‖P.N.pos j‖])⟩
    have hsum_i : (∑ b ∈ ((P.translate (-0)).N.window R).erase i, ((𝓕 f) (P.N.pos i - P.N.pos b)).re) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => (hF_nonneg _).2)).mp h2_zero i hi_mem
    have hF0' : ((𝓕 f) (P.N.pos i - P.N.pos j)).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => (hF_nonneg _).2)).mp hsum_i j hj_mem
    exact hF_zeros _ hF0'
  have hsimple : Function.Injective P.N.pos := by
    intro i j hij; by_contra hne
    obtain ⟨k, hk_pos, hk⟩ := hP_dist i j hne
    rw [hij, sub_self, norm_zero, zero_pow (by norm_num)] at hk
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    linarith
  have hdens_lim : Tendsto (fun s : ℝ => ((P.N.window s).card : ℝ) / (Real.pi * s ^ 2)) atTop (𝓝 alpha) := by
    have hd := planar_density_of_gap hm hg
    have hrew (s : ℝ) : (∑ i ∈ P.N.window s, P.w i) / (Real.pi * s ^ 2) =
        (ρ / alpha) * (((P.N.window s).card : ℝ) / (Real.pi * s ^ 2)) := by
      simp_rw [hP_w, Finset.sum_const, nsmul_eq_mul]; ring
    simp_rw [hrew] at hd
    have hα_pos : 0 < alpha := by unfold alpha; positivity
    have := hd.const_mul (alpha / ρ)
    have hlim : (alpha / ρ) * ρ = alpha := by field_simp [hρ.ne']
    rw [hlim] at this
    refine this.congr fun s => ?_
    field_simp [hρ.ne', hα_pos.ne']
  have hdens_lb : ∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧
      (alpha - ε) * Real.pi * R ^ 2 ≤ ((P.N.window R).card : ℝ) := by
    intro ε hε R₀
    have hev := (hdens_lim.eventually (lt_mem_nhds (by linarith : alpha - ε < alpha))).and
      (eventually_ge_atTop (max R₀ 1))
    obtain ⟨R, hR_lt, hR_ge⟩ := hev.exists
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hR_ge)
    refine ⟨R, (le_max_left R₀ 1).trans hR_ge, ?_⟩
    have := (lt_div_iff₀ (show (0 : ℝ) < Real.pi * R ^ 2 by positivity)).mp hR_lt
    linarith
  obtain ⟨y₀, b, htri, hsub⟩ := gram_det_three_triangular hsimple hdens_lb hP_dist
  -- Step 2: Surjectivity onto `y₀ + shift2 b (ℤ²)` via `poisson_summation_2d` + `positive_probe_2d`!
  choose toZ htoZ using hsub
  have hsh_inj : Function.Injective (shift2 b) := by
    intro n m hnm
    have h0 : ∑ i : Fin 2, ((n - m) i : ℝ) • b i = 0 := by
      rw [Fin.sum_univ_two]; change shift2 b (n - m) = 0
      have : shift2 b (n - m) = shift2 b n - shift2 b m := by simp [shift2]; module
      rw [this, hnm, sub_self]
    have hlin := Fintype.linearIndependent_iff.mp htri.linIndep _ h0
    funext i; have : ((n i - m i : ℤ) : ℝ) = 0 := by simpa using hlin i
    have : n i - m i = 0 := Int.cast_eq_zero.mp this; omega
  have htoZ_inj : Function.Injective toZ := fun i j h =>
    hsimple (by rw [htoZ i, htoZ j, h])
  have htoZ_surj : Function.Surjective toZ := by
    intro n₀; by_contra hmiss; push Not at hmiss
    obtain ⟨φ, hφc, hφs, hφ0, hφF, hφF0⟩ := positive_probe_2d (r := 1) zero_lt_one
    -- Dual lattice `dualBasis2 b` has minimum `1`, so `φ (shift2 (dualBasis2 b) m) = 0` for `m ≠ 0`!
    obtain ⟨Λ', hΛ'_tri, hΛ'_range⟩ := htri.dual
    have h1_eq : 2 / (Real.sqrt 3 * (2 / Real.sqrt 3)) = 1 := by
      have : Real.sqrt 3 ≠ 0 := by positivity
      field_simp
    rw [h1_eq] at hΛ'_tri
    have hdual_min (m : Fin 2 → ℤ) (hm : m ≠ 0) : 1 ≤ ‖shift2 (dualBasis2 b) m‖ := by
      have hmem : shift2 (dualBasis2 b) m ∈ Set.range (shift2 Λ') := by rw [hΛ'_range]; exact ⟨m, rfl⟩
      obtain ⟨k, hk⟩ := hmem
      have hk_ne : k ≠ 0 := by
        intro h0; rw [h0] at hk; simp [shift2] at hk
        have hlin := Fintype.linearIndependent_iff.mp (dualBasis2_linIndep htri.linIndep)
          (fun i => (m i : ℝ)) (by rw [Fin.sum_univ_two]; exact hk.symm)
        apply hm; funext i; exact Int.cast_eq_zero.mp (hlin i)
      rw [← hk]; exact hΛ'_tri.min_norm hk_ne
    -- Poisson summation on `shift2 b` shifted by `-shift2 b n₀` gives `HasSum (fun n => (𝓕 φ)(shift2 b n - shift2 b n₀)) α`!
    have hpois := poisson_summation_2d htri.linIndep (-shift2 b n₀) φ
    have htsum_dual : (∑' m : Fin 2 → ℤ,
        Complex.exp (-2 * Real.pi * Complex.I * (⟪-shift2 b n₀, shift2 (dualBasis2 b) m⟫_ℝ : ℂ)) *
          φ (shift2 (dualBasis2 b) m)) = 1 := by
      rw [tsum_eq_single (0 : Fin 2 → ℤ)]
      · simp [shift2, hφ0]
      · intro m hm
        have hge := hdual_min m hm
        have h0 : φ (shift2 (dualBasis2 b) m) = 0 := by
          by_contra hne; have hmem := hφs (subset_tsupport _ hne)
          rw [Metric.mem_ball, dist_zero_right] at hmem; linarith
        rw [h0, mul_zero]
    rw [htsum_dual, mul_one] at hpois
    have hcov_inv : ((covol2 b)⁻¹ : ℂ) = (alpha : ℂ) := by
      rw [htri.covol]; unfold alpha
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h3ne : Real.sqrt 3 ≠ 0 := by positivity
      have hreal : ((Real.sqrt 3 / 2) * (2 / Real.sqrt 3) ^ 2)⁻¹ = Real.sqrt 3 / 2 := by
        field_simp
      exact_mod_cast hreal
    rw [hcov_inv] at hpois
    have hpois_re : HasSum (fun n : Fin 2 → ℤ => ((𝓕 φ) (shift2 b n - shift2 b n₀)).re) alpha := by
      have := Complex.reCLM.hasSum hpois
      refine this.congr_fun fun n => ?_
      simp [sub_eq_add_neg, add_comm]
    -- Meanwhile, `P.UnitGap ρ` translated by `-(y₀ + shift2 b n₀)` gives `∑' i, (ρ/α) * (𝓕 φ)(shift2 b (toZ i) - shift2 b n₀) = ρ`!
    have hgap_n0 := (hg.translate (-(y₀ + shift2 b n₀))) φ hφc hφs
    have hgap_re : HasSum (fun i : P.N.Site => ((𝓕 φ) (shift2 b (toZ i) - shift2 b n₀)).re) alpha := by
      have hre0 := Complex.reCLM.hasSum hgap_n0
      rw [hφ0, mul_one, Complex.reCLM_apply, Complex.ofReal_re] at hre0
      have h1 : HasSum (fun i : P.N.Site => (ρ / alpha) * ((𝓕 φ) (shift2 b (toZ i) - shift2 b n₀)).re) ρ := by
        refine hre0.congr_fun fun i => ?_
        simp only [PlanarWeighted.translate, Config2.translate, Complex.reCLM_apply]
        rw [hP_w i, htoZ i, Complex.mul_re]
        have : y₀ + shift2 b (toZ i) + -(y₀ + shift2 b n₀) = shift2 b (toZ i) - shift2 b n₀ := by abel
        rw [this]; simp
      have hα_pos : 0 < alpha := by unfold alpha; positivity
      have hmul := h1.mul_left (alpha / ρ)
      have hrew : (alpha / ρ) * ρ = alpha := by field_simp [hρ.ne']
      rw [hrew] at hmul
      refine hmul.congr_fun fun i => ?_
      field_simp [hρ.ne', hα_pos.ne']
    -- Subtract `n₀` from `hpois_re`: since `n₀ ∉ range toZ`, `∑' i ≤ ∑'_{n ≠ n₀} = α - (𝓕 φ 0).re < α`!
    have hle_sub : (∑' i : P.N.Site, ((𝓕 φ) (shift2 b (toZ i) - shift2 b n₀)).re) ≤
        ∑' n : Fin 2 → ℤ, if n ≠ n₀ then ((𝓕 φ) (shift2 b n - shift2 b n₀)).re else 0 := by
      have hsum_ite : Summable (fun n : Fin 2 → ℤ =>
          if n ≠ n₀ then ((𝓕 φ) (shift2 b n - shift2 b n₀)).re else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split <;> [exact (hφF _).2; exact le_rfl])
          (fun _ => by split <;> [exact le_rfl; exact (hφF _).2]) hpois_re.summable
      refine hgap_re.summable.tsum_le_of_sum_le fun F => ?_
      let gφ (n : Fin 2 → ℤ) : ℝ := if n ≠ n₀ then ((𝓕 φ) (shift2 b n - shift2 b n₀)).re else 0
      have hsum_eq : (∑ i ∈ F, ((𝓕 φ) (shift2 b (toZ i) - shift2 b n₀)).re) =
          ∑ n ∈ F.image toZ, gφ n := by
        rw [Finset.sum_image (fun a _ b _ h => htoZ_inj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [gφ]; simp only [hmiss i, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [hsum_eq]
      exact hsum_ite.sum_le_tsum (F.image toZ) fun _ _ => by dsimp only [gφ]; split <;> [exact (hφF _).2; exact le_rfl]
    have hsplit_n0 : (∑' n : Fin 2 → ℤ, if n ≠ n₀ then ((𝓕 φ) (shift2 b n - shift2 b n₀)).re else 0) +
        ((𝓕 φ) 0).re = alpha := by
      have hsum_ite : Summable (fun n : Fin 2 → ℤ =>
          if n ≠ n₀ then ((𝓕 φ) (shift2 b n - shift2 b n₀)).re else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split <;> [exact (hφF _).2; exact le_rfl])
          (fun _ => by split <;> [exact le_rfl; exact (hφF _).2]) hpois_re.summable
      have hsum_pt : HasSum (fun n : Fin 2 → ℤ =>
          if n = n₀ then ((𝓕 φ) (shift2 b n - shift2 b n₀)).re else 0) ((𝓕 φ) 0).re := by
        have h0 := hasSum_ite_eq n₀ ((𝓕 φ) 0).re
        exact h0.congr_fun fun n => by by_cases hn : n = n₀ <;> simp [hn]
      have hadd := hsum_ite.hasSum.add hsum_pt
      have hfn_eq : (fun n : Fin 2 → ℤ =>
          (if n ≠ n₀ then ((𝓕 φ) (shift2 b n - shift2 b n₀)).re else 0) +
          (if n = n₀ then ((𝓕 φ) (shift2 b n - shift2 b n₀)).re else 0)) =
          fun n => ((𝓕 φ) (shift2 b n - shift2 b n₀)).re := by
        funext n; by_cases hn : n = n₀ <;> simp [hn]
      rw [hfn_eq] at hadd
      exact hadd.unique hpois_re
    rw [hgap_re.tsum_eq] at hle_sub
    linarith
  exact ⟨y₀, b, Equiv.ofBijective toZ ⟨htoZ_inj, htoZ_surj⟩, htri, htoZ, hP_w⟩

private theorem injective_of_vague_window_error_zero
    {P : ℕ → PlanarWeighted} {Q : PlanarWeighted} {ρ : ℝ}
    (hv : PlanarWeighted.Vague P Q)
    (f : 𝓢(E2, ℂ))
    (hF0 : 0 < ((𝓕 f) 0).re)
    (hF_nonneg : ∀ ξ : E2, ((𝓕 f) ξ).im = 0 ∧ 0 ≤ ((𝓕 f) ξ).re)
    (hvan : ∀ R : ℝ, 0 < R →
      Tendsto (fun k => planarWindowError f ρ (P k) R 0) atTop (𝓝 0)) :
    Function.Injective Q.N.pos := by
  intro i j hij; by_contra hne
  let x : E2 := Q.N.pos i
  have hcont : Continuous (fun ξ : E2 => ((𝓕 f) ξ).re) := Complex.continuous_re.comp (𝓕 f).continuous
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : E2))) (((𝓕 f) 0).re / 2) (by positivity)
  let δ : ℝ := min (1 / 2) (δ0 / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let φ : E2 → ℝ := fun p => max 0 (1 - dist p x / δ)
  have hφc : Continuous φ :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const δ))
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall x δ) fun p hp => ?_
    rw [Metric.mem_closedBall] at hp; push Not at hp
    exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hp.le])
  have hQ_ge2 : (2 : ℝ) ≤ ∑' l : Q.N.Site, φ (Q.N.pos l) := by
    have hfin : (Function.support fun l : Q.N.Site => φ (Q.N.pos l)).Finite := by
      refine (Q.N.finite (‖x‖ + δ + 1)).subset fun l hl => ?_
      change φ (Q.N.pos l) ≠ 0 at hl; change ‖Q.N.pos l‖ < ‖x‖ + δ + 1
      have hlt : dist (Q.N.pos l) x < δ := by
        by_contra hge; push Not at hge; exact hl (max_eq_left (by linarith [(one_le_div hδ_pos).mpr hge]))
      have ht := dist_triangle (Q.N.pos l) x (0 : E2); simp only [dist_zero_right] at ht; linarith
    have hsum : Summable (fun l : Q.N.Site => φ (Q.N.pos l)) :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun l hl => by
        by_contra hne'; exact hl (hfin.mem_toFinset.mpr hne')
    have hle := hsum.sum_le_tsum ({i, j} : Finset Q.N.Site) fun _ _ => le_max_left 0 _
    rw [Finset.sum_pair hne] at hle
    have h1 : φ (Q.N.pos i) = 1 := by simp [φ, x]
    have h2 : φ (Q.N.pos j) = 1 := by rw [← hij]; simp [φ, x]
    linarith
  let R := ‖x‖ + δ + 1
  have hev := ((hv.1 φ hφc hφs).eventually (lt_mem_nhds (by linarith : (3 / 2 : ℝ) < ∑' l : Q.N.Site, φ (Q.N.pos l)))).and
    ((hvan R (by positivity)).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ((𝓕 f) 0).re / 2)))
  obtain ⟨k, hk_sum, hk_err⟩ := hev.exists
  let S : Finset (P k).N.Site := ((P k).N.window R).filter fun l => dist ((P k).N.pos l) x < δ
  have hS_ge2 : 2 ≤ S.card := by
    have hsum_S : (∑' l : (P k).N.Site, φ ((P k).N.pos l)) ≤ (S.card : ℝ) := by
      rw [tsum_eq_sum (s := S) fun l hl => by
        by_cases hlt : dist ((P k).N.pos l) x < δ
        · exfalso; apply hl; refine Finset.mem_filter.mpr ⟨Config2.mem_window.mpr ?_, hlt⟩
          have ht := dist_triangle ((P k).N.pos l) x (0 : E2); simp only [dist_zero_right] at ht; linarith
        · push Not at hlt; exact max_eq_left (by linarith [(one_le_div hδ_pos).mpr hlt])]
      calc (∑ l ∈ S, φ ((P k).N.pos l)) ≤ ∑ _l ∈ S, (1 : ℝ) :=
            Finset.sum_le_sum fun l _ => max_le zero_le_one (by
              have hd : 0 ≤ dist ((P k).N.pos l) x := dist_nonneg
              linarith [div_nonneg hd hδ_pos.le])
        _ = (S.card : ℝ) := by simp
    have : (3 / 2 : ℝ) < (S.card : ℝ) := hk_sum.trans_le hsum_S
    by_contra hlt2; have : S.card ≤ 1 := by omega
    have : (S.card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have ha_win : a ∈ ((P k).translate (-0)).N.window R := by
    refine Config2.mem_window.mpr ?_
    change ‖(P k).N.pos a + -0‖ < R
    rw [neg_zero, add_zero]
    exact Config2.mem_window.mp (Finset.mem_filter.mp ha).1
  have hb_win : b ∈ (((P k).translate (-0)).N.window R).erase a := by
    refine Finset.mem_erase.mpr ⟨hab.symm, Config2.mem_window.mpr ?_⟩
    change ‖(P k).N.pos b + -0‖ < R
    rw [neg_zero, add_zero]
    exact Config2.mem_window.mp (Finset.mem_filter.mp hb).1
  have hdiff_lt : ‖(P k).N.pos a - (P k).N.pos b‖ < δ0 := by
    have hda := (Finset.mem_filter.mp ha).2
    have hdb := (Finset.mem_filter.mp hb).2
    have ht := dist_triangle ((P k).N.pos a) x ((P k).N.pos b)
    rw [dist_comm x _] at ht
    have hδ_le : δ ≤ δ0 / 2 := min_le_right _ _
    rw [← dist_eq_norm]; linarith
  have hF_ge : ((𝓕 f) 0).re / 2 < ((𝓕 f) ((P k).N.pos a - (P k).N.pos b)).re := by
    have h1 := hδ0 (by simpa [dist_zero_right] using hdiff_lt)
    rw [Real.dist_eq, abs_lt] at h1; linarith
  have herr_ge : ((𝓕 f) ((P k).N.pos a - (P k).N.pos b)).re ≤ planarWindowError f ρ (P k) R 0 := by
    unfold planarWindowError
    have h1 : 0 ≤ ∑ l ∈ ((P k).translate (-0)).N.window R, |(P k).w l - ρ / alpha| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : ((𝓕 f) ((P k).N.pos a - (P k).N.pos b)).re ≤
        ∑ l ∈ (((P k).translate (-0)).N.window R).erase a, ((𝓕 f) ((P k).N.pos a - (P k).N.pos l)).re :=
      Finset.single_le_sum (f := fun l => ((𝓕 f) ((P k).N.pos a - (P k).N.pos l)).re)
        (fun _ _ => (hF_nonneg _).2) hb_win
    have h3 : (∑ l ∈ (((P k).translate (-0)).N.window R).erase a, ((𝓕 f) ((P k).N.pos a - (P k).N.pos l)).re) ≤
        ∑ m ∈ ((P k).translate (-0)).N.window R,
          ∑ l ∈ (((P k).translate (-0)).N.window R).erase m, ((𝓕 f) ((P k).N.pos m - (P k).N.pos l)).re :=
      Finset.single_le_sum (f := fun m => ∑ l ∈ (((P k).translate (-0)).N.window R).erase m,
        ((𝓕 f) ((P k).N.pos m - (P k).N.pos l)).re)
        (fun m _ => Finset.sum_nonneg (f := fun l => ((𝓕 f) ((P k).N.pos m - (P k).N.pos l)).re) fun _ _ => (hF_nonneg _).2) ha_win
    linarith
  linarith

/-- Passing `planarWindowError → 0` under joint vague convergence. -/
theorem zero_window_error_of_vague_tendsto
    {P : ℕ → PlanarWeighted} {Q : PlanarWeighted} {ρ : ℝ}
    (hv : PlanarWeighted.Vague P Q)
    (f : 𝓢(E2, ℂ))
    (hF0 : 0 < ((𝓕 f) 0).re)
    (hF_nonneg : ∀ ξ : E2, ((𝓕 f) ξ).im = 0 ∧ 0 ≤ ((𝓕 f) ξ).re)
    (hvan : ∀ R : ℝ, 0 < R →
      Tendsto (fun k => planarWindowError f ρ (P k) R 0) atTop (𝓝 0)) :
    ∀ R : ℝ, 0 < R → planarWindowError f ρ Q R 0 = 0 := by
  have hQ_inj : Function.Injective Q.N.pos :=
    injective_of_vague_window_error_zero hv f hF0 hF_nonneg hvan
  -- Step 2: Each site `i : Q.N.Site` is isolated and approximated by a unique site `ik k` of `P k`,
  -- giving `Q.w i = ρ / α` and `((𝓕 f)(Q.N.pos i - Q.N.pos j)).re = 0` for all `i ≠ j`!
  have hisol (i : Q.N.Site) : ∃ δ : ℝ, 0 < δ ∧ ∀ l : Q.N.Site, l ≠ i → δ ≤ dist (Q.N.pos l) (Q.N.pos i) := by
    let x := Q.N.pos i
    let near : Finset E2 := ((Q.N.window (‖x‖ + 1)).image Q.N.pos).filter (· ≠ x)
    by_cases hne : near.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := near.exists_min_image (fun p => dist p x) hne
      have hp₀_ne : p₀ ≠ x := (Finset.mem_filter.mp hp₀).2
      refine ⟨min (1 / 2) (dist p₀ x), lt_min (by norm_num) (dist_pos.mpr hp₀_ne), fun l hl => ?_⟩
      by_cases hwin : l ∈ Q.N.window (‖x‖ + 1)
      · exact (min_le_right _ _).trans (hmin (Q.N.pos l) (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hwin, fun h => hl (hQ_inj h)⟩))
      · have hge : ‖x‖ + 1 ≤ ‖Q.N.pos l‖ := le_of_not_gt fun h => hwin (Config2.mem_window.mpr h)
        have ht := dist_triangle (Q.N.pos l) x (0 : E2); simp only [dist_zero_right] at ht
        linarith [min_le_left (1 / 2) (dist p₀ x)]
    · refine ⟨1 / 2, by norm_num, fun l hl => ?_⟩
      have hwin : l ∉ Q.N.window (‖x‖ + 1) := fun h =>
        hne ⟨Q.N.pos l, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h, fun he => hl (hQ_inj he)⟩⟩
      have hge : ‖x‖ + 1 ≤ ‖Q.N.pos l‖ := le_of_not_gt fun h => hwin (Config2.mem_window.mpr h)
      have ht := dist_triangle (Q.N.pos l) x (0 : E2); simp only [dist_zero_right] at ht; linarith
  -- For any `i : Q.N.Site` and any `ε ∈ (0, δ_i)`, eventually `P k` has a site inside `B_ε(Q.N.pos i)`!
  have happrox_site (i : Q.N.Site) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ k in atTop, ∃ l : (P k).N.Site, dist ((P k).N.pos l) (Q.N.pos i) < r := by
    let φ : E2 → ℝ := fun p => max 0 (1 - dist p (Q.N.pos i) / r)
    have hφc : Continuous φ :=
      continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))
    have hφs : HasCompactSupport φ := by
      refine HasCompactSupport.intro (isCompact_closedBall (Q.N.pos i) r) fun p hp => ?_
      rw [Metric.mem_closedBall] at hp; push Not at hp
      exact max_eq_left (by linarith [(one_le_div hr).mpr hp.le])
    have hge1 : (1 : ℝ) ≤ ∑' l : Q.N.Site, φ (Q.N.pos l) := by
      have hfin : (Function.support fun l : Q.N.Site => φ (Q.N.pos l)).Finite := by
        refine (Q.N.finite (‖Q.N.pos i‖ + r + 1)).subset fun l hl => ?_
        change φ (Q.N.pos l) ≠ 0 at hl; change ‖Q.N.pos l‖ < ‖Q.N.pos i‖ + r + 1
        have hlt : dist (Q.N.pos l) (Q.N.pos i) < r := by
          by_contra hge; push Not at hge; exact hl (max_eq_left (by linarith [(one_le_div hr).mpr hge]))
        have ht := dist_triangle (Q.N.pos l) (Q.N.pos i) (0 : E2); simp only [dist_zero_right] at ht; linarith
      have hsum : Summable (fun l : Q.N.Site => φ (Q.N.pos l)) :=
        summable_of_ne_finset_zero (s := hfin.toFinset) fun l hl => by
          by_contra hne'; exact hl (hfin.mem_toFinset.mpr hne')
      simpa [φ] using hsum.le_tsum i fun _ _ => le_max_left 0 _
    have ht := (hv.1 φ hφc hφs).eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ∑' l : Q.N.Site, φ (Q.N.pos l)))
    refine ht.mono fun k hk => ?_
    by_contra hall; push Not at hall
    have h0 : (∑' l : (P k).N.Site, φ ((P k).N.pos l)) = 0 := by
      have hfn : (fun l : (P k).N.Site => φ ((P k).N.pos l)) = fun _ => 0 :=
        funext fun l => max_eq_left (by linarith [(one_le_div hr).mpr (hall l)])
      rw [hfn, tsum_zero]
    linarith
  have hQ_w (i : Q.N.Site) : Q.w i = ρ / alpha := by
    obtain ⟨δ, hδ_pos, hδ⟩ := hisol i
    -- Use a plateau bump `φ = 1` on `B_{δ/2}(x)`, `0` outside `B_δ(x)`!
    let x := Q.N.pos i
    let φ : E2 → ℝ := fun p => max 0 (min 1 (2 - 2 * dist p x / δ))
    have hφc : Continuous φ :=
      continuous_const.max (continuous_const.min (continuous_const.sub
        ((continuous_const.mul (continuous_id.dist continuous_const)).div_const δ)))
    have hφs : HasCompactSupport φ := by
      refine HasCompactSupport.intro (isCompact_closedBall x δ) fun p hp => ?_
      rw [Metric.mem_closedBall] at hp; push Not at hp
      have : 2 ≤ 2 * dist p x / δ := by rw [le_div_iff₀ hδ_pos]; linarith
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have hQ_unw : (∑' l : Q.N.Site, φ (Q.N.pos l)) = 1 := by
      rw [tsum_eq_single i]
      · simp [φ, x]
      · intro l hl
        have hge := hδ l hl
        have : 2 ≤ 2 * dist (Q.N.pos l) x / δ := by rw [le_div_iff₀ hδ_pos]; linarith
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
    have hQ_wt : (∑' l : Q.N.Site, Q.w l * φ (Q.N.pos l)) = Q.w i := by
      rw [tsum_eq_single i]
      · simp [φ, x]
      · intro l hl
        have hge := hδ l hl
        have : 2 ≤ 2 * dist (Q.N.pos l) x / δ := by rw [le_div_iff₀ hδ_pos]; linarith
        dsimp only [φ]
        rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
    let R := ‖x‖ + δ + 1
    have hdiff_zero : Tendsto (fun k =>
        (∑' l : (P k).N.Site, (P k).w l * φ ((P k).N.pos l)) -
        (ρ / alpha) * (∑' l : (P k).N.Site, φ ((P k).N.pos l))) atTop (𝓝 0) := by
      have hbound (k : ℕ) :
          |(∑' l : (P k).N.Site, (P k).w l * φ ((P k).N.pos l)) -
            (ρ / alpha) * (∑' l : (P k).N.Site, φ ((P k).N.pos l))| ≤
          planarWindowError f ρ (P k) R 0 := by
        let W : Finset (P k).N.Site := ((P k).translate (-0)).N.window R
        have hout (l : (P k).N.Site) (hl : l ∉ W) : φ ((P k).N.pos l) = 0 := by
          have hge : R ≤ ‖(P k).N.pos l‖ := le_of_not_gt fun hlt =>
            hl (Config2.mem_window.mpr (by simpa [PlanarWeighted.translate, Config2.translate] using hlt))
          have ht := dist_triangle ((P k).N.pos l) x (0 : E2); simp only [dist_zero_right] at ht
          have hdx : δ ≤ dist ((P k).N.pos l) x := by linarith
          have : 2 ≤ 2 * dist ((P k).N.pos l) x / δ := by rw [le_div_iff₀ hδ_pos]; linarith
          exact max_eq_left ((min_le_right _ _).trans (by linarith))
        rw [tsum_eq_sum (s := W) fun l hl => by rw [hout l hl, mul_zero],
          tsum_eq_sum (s := W) fun l hl => hout l hl, Finset.mul_sum, ← Finset.sum_sub_distrib]
        calc |∑ l ∈ W, ((P k).w l * φ ((P k).N.pos l) - ρ / alpha * φ ((P k).N.pos l))|
            ≤ ∑ l ∈ W, |((P k).w l - ρ / alpha) * φ ((P k).N.pos l)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ => ?_)
              congr 1; ring
          _ ≤ ∑ l ∈ W, |(P k).w l - ρ / alpha| := by
              refine Finset.sum_le_sum fun l _ => ?_
              rw [abs_mul]
              have hφ1 : |φ ((P k).N.pos l)| ≤ 1 := by
                rw [abs_of_nonneg (le_max_left 0 _)]; exact max_le zero_le_one (min_le_left _ _)
              nlinarith [abs_nonneg ((P k).w l - ρ / alpha)]
          _ ≤ planarWindowError f ρ (P k) R 0 := by
              unfold planarWindowError; dsimp only [W]
              exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
                Finset.sum_nonneg fun b _ => (hF_nonneg ((P k).N.pos a - (P k).N.pos b)).2)
      exact squeeze_zero_norm hbound (hvan R (by positivity))
    have hlim2 : Tendsto (fun k =>
        (∑' l : (P k).N.Site, (P k).w l * φ ((P k).N.pos l)) -
        (ρ / alpha) * (∑' l : (P k).N.Site, φ ((P k).N.pos l))) atTop (𝓝 (Q.w i - ρ / alpha)) := by
      have h1 := hv.2 φ hφc hφs; rw [hQ_wt] at h1
      have h2 := (hv.1 φ hφc hφs).const_mul (ρ / alpha); rw [hQ_unw, mul_one] at h2
      exact h1.sub h2
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim2 hdiff_zero)
  have hQ_pair (i j : Q.N.Site) (hij : i ≠ j) : ((𝓕 f) (Q.N.pos i - Q.N.pos j)).re = 0 := by
    refine le_antisymm ?_ (hF_nonneg _).2
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hcont : Continuous (fun ξ : E2 => ((𝓕 f) ξ).re) := Complex.continuous_re.comp (𝓕 f).continuous
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := Q.N.pos i - Q.N.pos j)) (ε / 2) (by positivity)
    let δ : ℝ := min (dist (Q.N.pos i) (Q.N.pos j) / 4) (δ0 / 4)
    have hdist_pos : 0 < dist (Q.N.pos i) (Q.N.pos j) := dist_pos.mpr (fun h => hij (hQ_inj h))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    let R := max ‖Q.N.pos i‖ ‖Q.N.pos j‖ + δ + 1
    have hev := ((happrox_site i δ hδ_pos).and (happrox_site j δ hδ_pos)).and
      ((hvan R (by positivity)).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))
    obtain ⟨k, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hk_err⟩ := hev.exists
    have hab : a ≠ b := by
      intro heq; subst heq
      have ht := dist_triangle (Q.N.pos i) ((P k).N.pos a) (Q.N.pos j)
      rw [dist_comm (Q.N.pos i) ((P k).N.pos a)] at ht
      have hδ1 : δ ≤ dist (Q.N.pos i) (Q.N.pos j) / 4 := min_le_left _ _
      linarith
    have ha_win : a ∈ ((P k).translate (-0)).N.window R := Config2.mem_window.mpr (by
      change ‖(P k).N.pos a + -0‖ < _; simp only [neg_zero, add_zero]
      have ht := dist_triangle ((P k).N.pos a) (Q.N.pos i) (0 : E2); simp only [dist_zero_right] at ht
      linarith [le_max_left ‖Q.N.pos i‖ ‖Q.N.pos j‖])
    have hb_win : b ∈ (((P k).translate (-0)).N.window R).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Config2.mem_window.mpr (by
        change ‖(P k).N.pos b + -0‖ < _; simp only [neg_zero, add_zero]
        have ht := dist_triangle ((P k).N.pos b) (Q.N.pos j) (0 : E2); simp only [dist_zero_right] at ht
        linarith [le_max_right ‖Q.N.pos i‖ ‖Q.N.pos j‖])⟩
    have hdiff_dist : dist ((P k).N.pos a - (P k).N.pos b) (Q.N.pos i - Q.N.pos j) < δ0 := by
      rw [dist_eq_norm]
      have heq : ((P k).N.pos a - (P k).N.pos b) - (Q.N.pos i - Q.N.pos j) =
          ((P k).N.pos a - Q.N.pos i) - ((P k).N.pos b - Q.N.pos j) := by abel
      rw [heq]
      have hδ2 : δ ≤ δ0 / 4 := min_le_right _ _
      calc ‖((P k).N.pos a - Q.N.pos i) - ((P k).N.pos b - Q.N.pos j)‖
          ≤ ‖(P k).N.pos a - Q.N.pos i‖ + ‖(P k).N.pos b - Q.N.pos j‖ := norm_sub_le _ _
        _ < δ + δ := by simpa [dist_eq_norm] using add_lt_add ha hb
        _ < δ0 := by linarith
    have hF_close := hδ0 hdiff_dist
    rw [Real.dist_eq, abs_lt] at hF_close
    have hF_le : ((𝓕 f) ((P k).N.pos a - (P k).N.pos b)).re ≤ planarWindowError f ρ (P k) R 0 := by
      unfold planarWindowError
      have h1 : 0 ≤ ∑ l ∈ ((P k).translate (-0)).N.window R, |(P k).w l - ρ / alpha| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : ((𝓕 f) ((P k).N.pos a - (P k).N.pos b)).re ≤
          ∑ l ∈ (((P k).translate (-0)).N.window R).erase a, ((𝓕 f) ((P k).N.pos a - (P k).N.pos l)).re :=
        Finset.single_le_sum (f := fun l => ((𝓕 f) ((P k).N.pos a - (P k).N.pos l)).re)
          (fun _ _ => (hF_nonneg _).2) hb_win
      have h3 : (∑ l ∈ (((P k).translate (-0)).N.window R).erase a, ((𝓕 f) ((P k).N.pos a - (P k).N.pos l)).re) ≤
          ∑ m ∈ ((P k).translate (-0)).N.window R,
            ∑ l ∈ (((P k).translate (-0)).N.window R).erase m, ((𝓕 f) ((P k).N.pos m - (P k).N.pos l)).re :=
        Finset.single_le_sum (f := fun m => ∑ l ∈ (((P k).translate (-0)).N.window R).erase m,
          ((𝓕 f) ((P k).N.pos m - (P k).N.pos l)).re)
          (fun m _ => Finset.sum_nonneg (f := fun l => ((𝓕 f) ((P k).N.pos m - (P k).N.pos l)).re) fun _ _ => (hF_nonneg _).2) ha_win
      linarith
    linarith
  -- Step 3: Every term of `planarWindowError f ρ Q R 0` is `0`!
  intro R _
  unfold planarWindowError
  have h1 : (∑ i ∈ (Q.translate (-0)).N.window R, |Q.w i - ρ / alpha|) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hQ_w i, sub_self, abs_zero]
  have h2 : (∑ i ∈ (Q.translate (-0)).N.window R,
      ∑ j ∈ ((Q.translate (-0)).N.window R).erase i, ((𝓕 f) (Q.N.pos i - Q.N.pos j)).re) = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
      hQ_pair i j (Finset.mem_erase.mp hj).1.symm
  rw [h1, h2, add_zero]

end PlanarProj
