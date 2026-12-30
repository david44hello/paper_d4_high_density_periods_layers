-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Detection

/-!
# The diagonal selection of Section 5
Version 1.00. Recover translates of original competitors after periodization and simultaneous testing.
-/
@[expose] public section
noncomputable section

namespace FourierGaps
open D4GaussianOptimality Filter Real MeasureTheory
open scoped Topology

private theorem tolerances {C K ε b e q J g : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hε : 0 < ε) (hb : 0 < b) (hg : 0 ≤ g)
    (h : J + g ≤ C * b)
    (he : e ≤ (2 * K * C * (1 + ε⁻¹))⁻¹ * J)
    (hq : q ≤ (2 * K * C * (1 + ε⁻¹))⁻¹ * g) :
    K * (q + (1 + ε⁻¹) * e) < b := by
  let δ := (2 * K * C * (1 + ε⁻¹))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hq' : q ≤ δ * g := hq
  have he' : e ≤ δ * J := he
  have hcap : J + g + ε⁻¹ * J ≤ (1 + ε⁻¹) * (C * b) := by
    have h1 := mul_le_mul_of_nonneg_left (show J ≤ C * b by linarith) (inv_nonneg.mpr hε.le)
    linarith
  calc
    K * (q + (1 + ε⁻¹) * e) ≤ K * (δ * g + (1 + ε⁻¹) * (δ * J)) :=
      mul_le_mul_of_nonneg_left (add_le_add hq' (mul_le_mul_of_nonneg_left he' (by positivity))) hK.le
    _ = (K * δ) * (J + g + ε⁻¹ * J) := by ring
    _ ≤ (K * δ) * ((1 + ε⁻¹) * (C * b)) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = b / 2 := by unfold δ; field_simp
    _ < b := by linarith

/-- The matching assertion needed only at a rigid limit. -/
def Matching : Prop :=
  ∀ {X : ℕ → Config} {Y : Config}, Config.Vague X Y → Y.Rigid →
    ∀ {θ : ℝ}, 0 < θ → ∀ᶠ k in atTop, (X k).Good θ

private theorem choose_window {θ c C T₁ K : ℝ} {φ : ℕ → Probe}
    (hc : 0 < c) (hC : 0 < C) (hT : T₀ ≤ T₁) (hK : 0 < K)
    (hest : ∀ T ≥ T₁, ∀ (Y : Config) (P : Presentation Y), Y.HalfDensity →
      c * P.strain θ - C * P.badMass θ ≤ P.signedExcess T ∧
      (P.badMass θ = 0 → P.strain θ = 0 → Y.Rigid))
    (hd : Detecting φ K) (pc : Collar) (pf : PeriodicFourier)
    (X : ℕ → Config) (a : ℕ → ℝ) (hx : ∀ i, (X i).HalfDensity)
    (ha : ∀ i, 0 < a i) (hzero : Tendsto a atTop (𝓝 0))
    (hbad : ∀ i, Counterexample (X i) (a i)) (m : ℕ) :
    ∀ᶠ i in atTop, ∃ (Y : Config) (u : E4) (d : ℝ),
      Y.Periodic ∧ Y.HalfDensity ∧ ¬ Y.Good θ ∧ observed φ m Y < step m ∧ |d - 1| ≤ step m ∧
      LocalCopy ((X i).translate u) Y d ((m : ℝ) + 1) := by
  let δ := (2 * K * C * (1 + (step m)⁻¹))⁻¹
  have hε := step_pos m
  have hδ : 0 < δ := by unfold δ; positivity
  have hlim := scale_atTop ha hzero
  filter_upwards [hlim.eventually (eventually_ge_atTop T₁),
    hlim.eventually (pf φ m δ hδ)] with i hi hf
  obtain ⟨Y, P, q, d, gain, hy, hg, hn, hbetter, _, hdist, hq, hj, hseam, hcopy⟩ :=
    pc (X i) (a i) (hx i) (ha i) (hT.trans hi) (hbad i)
      (m + 1) (min δ (step m)) (by positivity) (lt_min hδ hε)
  obtain ⟨hJ, hint, he⟩ := hf Y P hy
  obtain ⟨hs, hr⟩ := hest _ hi Y P hy
  obtain ⟨hb, hcst, _, _⟩ := positive_bad_mass hc hC (P.strain_nonneg θ) hJ hg hs hbetter
    (fun h₁ h₂ => hn (hr h₁ h₂))
  have hp : Y.Periodic := (periodic_iff Y).mpr ⟨P⟩
  have ht := tolerances hC hK hε hb hg
    (le_trans (le_add_of_nonneg_right (mul_nonneg hc.le (P.strain_nonneg θ))) hcst)
    he (hseam.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hg))
  obtain ⟨t, hnt, hqt, het⟩ := select_translation P hK hε
    (fun t => observed_nonneg φ m (Y.translate t)) hq
    (integrable_of_positive_bad_mass P θ hb) hint hj
    (fun t => hd.1 _ (hp.translate t) (hy.translate t) m) ht
  obtain ⟨u, hu⟩ := hcopy t hqt
  exact ⟨_, u, d, hp.translate t, hy.translate t, hnt, het, hdist.trans (min_le_right _ _), hu⟩

private theorem extraction_of_eventually {Q : ℕ → ℕ → Prop}
    (h : ∀ m, ∀ᶠ i in atTop, Q m i) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ m, Q m (s m) := by
  choose n hn using fun m => eventually_atTop.1 (h m)
  let s := Nat.rec (motive := fun _ => ℕ) (n 0) (fun m z => max (n (m + 1)) (z + 1))
  refine ⟨s, strictMono_nat_of_lt_succ (fun m => ?_), fun m => hn m _ ?_⟩
  · exact Nat.lt_of_succ_le (le_max_right _ _)
  · cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_left _ _

theorem extraction_from_estimates (hs : SignedEstimate) (pc : Collar)
    (pf : PeriodicFourier) (tests : ∃ (φ : ℕ → Probe) (K : ℝ), 0 < K ∧ Detecting φ K)
    (matchRig : Matching) : Extraction := by
  obtain ⟨θ, c, C, T₁, hθ, hc, hC, hT, hest⟩ := hs
  obtain ⟨φ, K, hK, hd⟩ := tests
  intro X a hx ha hzero hbad
  have hwin := choose_window hc hC hT hK hest hd pc pf X a hx ha hzero hbad
  obtain ⟨s, hs, hw⟩ := extraction_of_eventually hwin
  choose Y u d hp hdens hng he hd' hl using hw
  obtain ⟨r, Z, hr, hv, hb, hg⟩ := hd.2 Y hp hdens he
  have hdlim : Tendsto d atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [step_zero.eventually (gt_mem_nhds hε)] with i hi
    rw [Real.dist_eq]
    exact (hd' i).trans_lt hi
  have hrlim : Tendsto (fun k => (r k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop)
  refine ⟨s ∘ r, u ∘ r, Z, hs.comp hr, ?_, hb, hg, ?_⟩
  · exact undo_dilation hv (hdlim.comp hr.tendsto_atTop) hrlim (fun k => hl (r k))
  · intro hrig
    obtain ⟨k, hgood⟩ := (matchRig hv hrig hθ).exists
    exact hng (r k) hgood

end FourierGaps
