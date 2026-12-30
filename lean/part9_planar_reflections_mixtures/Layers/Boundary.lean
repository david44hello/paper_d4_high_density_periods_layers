-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.ShortPair
public import Layers.MarkTests

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter FourierTransform MeasureTheory
open scoped InnerProductSpace Topology Classical SchwartzMap ComplexConjugate ENNReal ContDiff
open Sampling ShortPair

namespace Boundary

/-! # Selected diffraction and restoration of the second endpoint

For §8.1, `scalar_gap` applies to any common subsequence on the given
windows. For §8.2, `zBoundary` constructs both limiting measures.
The proof uses `aggregate_gap` for both applications. The only counting
bound on the labels is at a fixed first endpoint, so a single label
need not have positive relative density or its own boundary estimate.

`vagueCompactness` proves the single-sequence extraction used here and
can also be passed to the finite-family subsequence construction. -/

variable {P I : Type} {pos : P → E2} {u d : ℝ}

/-! ## Uniform tails for translated Schwartz kernels

Group any finite sum by the unit squares of the *displacements*. Their
centers translate with the first endpoint, so one local count works for
all endpoints. A summable product majorant controls every finite tail. -/

private def weight (k : ℤ) : ℝ := ((1 + |(k : ℝ)|) ^ 2)⁻¹

private theorem summable_weight : Summable weight := by
  have hp : Summable fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hn : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹ := by
    refine (hp.comp_injective Nat.succ_injective).congr fun n => ?_
    simp [Nat.succ_eq_add_one, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hn.congr fun n => by simp [weight], hn.congr fun n => by simp [weight]⟩

private def cell (v : E2) : ℤ × ℤ := (⌊v 0⌋, ⌊v 1⌋)
private def center (z : ℤ × ℤ) : E2 :=
  WithLp.toLp 2 ![(z.1 : ℝ) + 1/2, (z.2 : ℝ) + 1/2]

private theorem near_center (v : E2) : ‖v - center (cell v)‖ < 1 := by
  have h (a : ℝ) : (a - ((⌊a⌋ : ℝ) + 1/2)) ^ 2 ≤ 1/4 := by
    nlinarith [Int.floor_le a, Int.lt_floor_add_one a]
  have hsq : ‖v - center (cell v)‖ ^ 2 ≤ 1/2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
      center, cell, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [h (v 0), h (v 1)]
  nlinarith

private theorem majorant (g : 𝓢(E2, ℂ)) :
    ∃ b : ℤ × ℤ → ℝ, Summable b ∧ (∀ z, 0 ≤ b z) ∧ ∀ v, ‖g v‖ ≤ b (cell v) := by
  let B : ℝ := 2 ^ 4 * ((Finset.Iic (4, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) g
  have hB : 0 ≤ B := by positivity
  have hprod := summable_weight.mul_of_nonneg summable_weight
    (fun _ => by unfold weight; positivity) (fun _ => by unfold weight; positivity)
  refine ⟨fun z => (B * 2^4) * (weight z.1 * weight z.2), hprod.mul_left _,
    fun _ => by unfold weight; positivity, fun v => ?_⟩
  have hdec : (1 + ‖v‖) ^ 4 * ‖g v‖ ≤ B := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) le_rfl le_rfl g v
    simpa only [norm_iteratedFDeriv_zero] using h
  have h (i : Fin 2) : 1 + |(⌊v i⌋ : ℝ)| ≤ 2 * (1 + ‖v‖) := by
    have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hf : |(⌊v i⌋ : ℝ)| ≤ 1 + ‖v‖ := abs_le.mpr (by
      constructor <;> linarith [Int.floor_le (v i), Int.lt_floor_add_one (v i),
        (abs_le.mp hvi).1, (abs_le.mp hvi).2])
    linarith [norm_nonneg v]
  simp only [cell, weight]
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖g v‖ * ((2 * (1 + ‖v‖)) ^ 2 * (2 * (1 + ‖v‖)) ^ 2) := by
      gcongr
      · exact h 0
      · exact h 1
    _ = (1 + ‖v‖) ^ 4 * ‖g v‖ * 2 ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hdec (by norm_num)

/-- Both bounds are uniform in the center and in the finite set, with
no injectivity or global density assumption on the occurrence map. -/
theorem uniform_tails (hc : LocalCounts pos) (g : 𝓢(E2, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (a : E2) (s : Finset P), ∑ q ∈ s, ‖g (pos q - a)‖ ≤ C) ∧
      ∀ ε : ℝ, 0 < ε → ∃ w : ℝ, 0 < w ∧
        ∀ (a : E2) (s : Finset P), (∀ q ∈ s, w ≤ ‖pos q - a‖) →
          ∑ q ∈ s, ‖g (pos q - a)‖ ≤ ε := by
  obtain ⟨N, hN⟩ := hc
  obtain ⟨b, hb, hb0, hbg⟩ := majorant g
  let F (a : E2) (q : P) := cell (pos q - a)
  let B (z : ℤ × ℤ) := (N : ℝ) * b z
  have hB : Summable B := hb.mul_left _
  have hB0 (z) : 0 ≤ B z := mul_nonneg (by positivity) (hb0 z)
  have hsum (a : E2) (s : Finset P) :
      ∑ q ∈ s, ‖g (pos q - a)‖ ≤ ∑ z ∈ s.image (F a), B z := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem (F a) hq)]
    refine Finset.sum_le_sum fun z _ => ?_
    let t := s.filter fun q => F a q = z
    have ht : t.card ≤ N := by
      apply hN (a + center z)
      intro q hq
      rw [← (Finset.mem_filter.mp hq).2, ← sub_sub]
      exact near_center _
    calc
      _ ≤ ∑ _q ∈ t, b z := Finset.sum_le_sum fun q hq => by
        rw [← (Finset.mem_filter.mp hq).2]
        exact hbg _
      _ = (t.card : ℝ) * b z := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (hb0 z)
  refine ⟨∑' z, B z, tsum_nonneg hB0, fun a s =>
    (hsum a s).trans (hB.sum_le_tsum _ (fun z _ => hB0 z)), fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := summable_iff_vanishing.mp hB (Set.Iio ε) (Iio_mem_nhds hε)
  obtain ⟨R, hR⟩ := T.finite_toSet.isCompact.exists_bound_of_continuousOn
    (f := fun z => center z) (continuous_of_discreteTopology.continuousOn)
  refine ⟨|R| + 1, by positivity, fun a s hs => (hsum a s).trans (le_of_lt (hT _ ?_))⟩
  refine Finset.disjoint_left.mpr ?_
  intro z hz hzt
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
  have hnear : ‖pos q - a - center (F a q)‖ < 1 := near_center _
  have htri := norm_le_norm_sub_add (pos q - a) (center (F a q))
  linarith [hs q hq, hR (F a q) hzt, le_abs_self R]

/-! ## Restoring the unrestricted endpoint -/

/-- Translation of the Fourier kernel is modulation of the test and
therefore preserves its support. -/
theorem shifted_gap {m : P → ℂ} (hg : Gap pos d m)
    {φ : 𝓢(E2, ℂ)} (hφ : Test d φ) (a : E2) :
    HasSum (fun q => (𝓕 φ) (pos q - a) * m q) 0 := by
  let f : E2 → ℂ := fun ξ => Marks.chi a ξ
  have hf : ContDiff ℝ ∞ f := by
    have h : ContDiff ℝ ∞ (fun ξ : E2 => 2 * π * ⟪ξ, a⟫_ℝ) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
    exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp
  let ψ : 𝓢(E2, ℂ) := (hφ.1.mul_left (f := f)).toSchwartzMap (hf.mul φ.smooth')
  have hψ : Test d ψ := ⟨hφ.1.mul_left (f := f),
    Set.Subset.trans (tsupport_mul_subset_right (f := f) (g := (φ : E2 → ℂ))) hφ.2⟩
  have hshift (b : E2) : (𝓕 ψ) b = (𝓕 φ) (b - a) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [smul_eq_mul, inner_sub_right]
    change _ * (Marks.phase (2 * π * ⟪ξ,a⟫_ℝ) * φ ξ) = _
    rw [Marks.phase, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simpa only [hshift] using hg ψ hψ

/-- The sum on the window equals the negative of the omitted sum.
Pass to the limit over finite supersets, so only finite tail estimates
are needed, even for an arbitrary occurrence type. -/
theorem restore_endpoint {g : E2 → ℂ} {m : P → ℂ} {s : Finset P} {a : E2}
    {B : ℝ} (hm : ∀ q, ‖m q‖ ≤ 2)
    (hz : HasSum (fun q => g (pos q - a) * m q) 0)
    (ht : ∀ t : Finset P, (∀ q ∈ t, q ∉ s) → ∑ q ∈ t, ‖g (pos q - a)‖ ≤ B) :
    ‖∑ q ∈ s, g (pos q - a) * m q‖ ≤ B * 2 := by
  let F (q : P) := g (pos q - a) * m q
  have hlim : Tendsto (fun t : Finset P => (∑ q ∈ t, F q) - ∑ q ∈ s, F q)
      atTop (𝓝 (0 - ∑ q ∈ s, F q)) := hz.sub_const _
  rw [zero_sub] at hlim
  rw [← norm_neg]
  apply le_of_tendsto hlim.norm
  filter_upwards [eventually_ge_atTop s] with t hst
  rw [← Finset.sum_sdiff_eq_sub hst]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ t \ s, ‖g (pos q - a)‖ * 2 := Finset.sum_le_sum fun q _ => by
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hm q) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (ht _ fun q hq => (Finset.mem_sdiff.mp hq).2)
        (by norm_num)

/-- Autocorrelation tested on the Fourier transform, with the conjugated
endpoint first. The finite label set can change with each window. -/
def corr (pos : P → E2) (m : I → P → ℂ) (T : Finset I) (s : Finset P)
    (g : E2 → ℂ) : ℂ :=
  ∑ i ∈ T, ∑ p ∈ s, conj (m i p) * ∑ q ∈ s, g (pos q - pos p) * m i q

/-- Pointwise multiplicity controls the full sum and the rim sum.
For scalar marks the same bound allows one coefficient of norm ≤ 2. -/
theorem corr_bound (W : Windows pos) (n : ℕ) {m : I → P → ℂ} {T : Finset I}
    {g : E2 → ℂ} {C ε w : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hfull : ∀ a s, ∑ q ∈ s, ‖g (pos q - a)‖ ≤ C)
    (htail : ∀ a s, (∀ q ∈ s, w ≤ ‖pos q - a‖) → ∑ q ∈ s, ‖g (pos q - a)‖ ≤ ε)
    (hm : ∀ i q, ‖m i q‖ ≤ 2) (hcost : ∀ p ∈ W.S n, ∑ i ∈ T, ‖m i p‖ ≤ 4)
    (hg : ∀ i p, HasSum (fun q => g (pos q - pos p) * m i q) 0) :
    ‖corr pos m T (W.S n) g‖ ≤
      8 * ((W.S n).card * ε + (rim pos (W.S n) (W.R n) w).card * C) := by
  let B (p : P) := ε + if W.R n - w ≤ ‖pos p‖ then C else 0
  have he (i : I) (p : P) : ‖∑ q ∈ W.S n, g (pos q - pos p) * m i q‖ ≤ B p * 2 := by
    apply restore_endpoint (hm i) (hg i p)
    intro t ht
    unfold B
    split
    · exact (hfull _ _).trans (le_add_of_nonneg_left hε.le)
    · rename_i hp
      rw [add_zero]
      refine htail _ _ fun q hq => ?_
      have hq' := mt (W.disks n q).mpr (ht q hq)
      linarith [norm_le_norm_sub_add (pos q) (pos p)]
  unfold corr
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ W.S n, 8 * B p := Finset.sum_le_sum fun p hp => by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i ∈ T, ‖m i p‖ * (B p * 2) := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (he i p) (norm_nonneg _)
        _ ≤ 4 * (B p * 2) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hcost p hp) (by unfold B; split <;> positivity)
        _ = _ := by ring
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [B, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, rim]

/-- On every compactly supported gap test the normalized autocorrelation
vanishes in the limit. First choose one uniform tail cutoff, then take
the relative boundary limit with that width fixed. -/
theorem corr_tendsto (hu : 0 < u) (hc : LocalCounts pos) (W : Windows pos)
    {m : I → P → ℂ} {T : ℕ → Finset I} (hm : ∀ i q, ‖m i q‖ ≤ 2)
    (hcost : ∀ n, ∀ p ∈ W.S n, ∑ i ∈ T n, ‖m i p‖ ≤ 4)
    (hg : ∀ i, Gap pos d (m i)) {φ : 𝓢(E2, ℂ)} (hφ : Test d φ) :
    Tendsto (fun n => ‖corr pos m (T n) (W.S n) (𝓕 φ : 𝓢(E2, ℂ))‖ / (u * (W.S n).card))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hfull, htail⟩ := uniform_tails hc (𝓕 φ)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ * u / 16
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨w, hw, ht⟩ := htail ε hε
  have hlim := (W.boundary w hw).mul_const C
  rw [zero_mul] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  have hcard : 0 < ((W.S n).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (W.ne n)
  have hb := corr_bound (g := (𝓕 φ : 𝓢(E2, ℂ))) W n hC hε hfull ht hm (hcost n)
    (fun i p => shifted_gap (hg i) hφ (pos p))
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
  refine hb.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hcard] at hn
  unfold ε at hn ⊢
  linarith

/-! ## Finite Fourier identities -/

private theorem chi_cont (a : E2) : Continuous (fun ξ => Marks.chi a ξ) := by
  unfold Marks.chi Marks.phase
  fun_prop

private theorem wave (a ξ : E2) :
    conj (Marks.chi a ξ) = Complex.exp ((-2 * π * ⟪a,ξ⟫_ℝ : ℝ) * Complex.I) := by
  rw [Marks.chi, ← Marks.phase_neg, real_inner_comm, Marks.phase]
  congr 3
  ring

private theorem kernel_integral (φ : 𝓢(E2, ℂ)) (b : E2) :
    (𝓕 φ) b = ∫ ξ, conj (Marks.chi b ξ) * φ ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [smul_eq_mul, wave, real_inner_comm]

private theorem wave_sub (a b ξ : E2) :
    conj (Marks.chi (a - b) ξ) = Marks.chi b ξ * conj (Marks.chi a ξ) := by
  rw [Marks.chi, inner_sub_right, mul_sub, Marks.phase_sub, map_mul, starRingEnd_self_apply,
    mul_comm]
  rfl

def power (pos : P → E2) (m : I → P → ℂ) (T : Finset I) (s : Finset P) (ξ : E2) : ℝ :=
  ∑ i ∈ T, ‖∑ p ∈ s, m i p * conj (Marks.chi (pos p) ξ)‖ ^ 2

theorem power_cont (pos : P → E2) (m : I → P → ℂ) (T : Finset I) (s : Finset P) :
    Continuous (power pos m T s) := by
  unfold power
  exact continuous_finsetSum _ fun i _ => Continuous.pow
    (continuous_finsetSum _ fun p _ => continuous_const.mul
      (Complex.continuous_conj.comp (chi_cont _))).norm _

theorem power_nonneg (pos : P → E2) (m : I → P → ℂ) (T : Finset I) (s : Finset P) (ξ : E2) :
    0 ≤ power pos m T s ξ := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The finite identity uses no information about gaps or sampling. -/
theorem power_integral (pos : P → E2) (m : I → P → ℂ) (T : Finset I) (s : Finset P)
    (φ : 𝓢(E2, ℂ)) (hφ : HasCompactSupport φ) :
    (∫ ξ, (power pos m T s ξ : ℂ) * φ ξ) = corr pos m T s (𝓕 φ : 𝓢(E2, ℂ)) := by
  let D (i : I) (p q : P) (ξ : E2) :=
    conj (m i p) * (conj (Marks.chi (pos q - pos p) ξ) * φ ξ * m i q)
  have hD (i p q) : Integrable (D i p q) := by
    have h := ((Complex.continuous_conj.comp (chi_cont (pos q - pos p))).mul
      φ.continuous).integrable_of_hasCompactSupport (μ := volume)
        (hφ.mul_left (f := fun ξ => conj (Marks.chi (pos q - pos p) ξ)))
    exact (h.mul_const _).const_mul _
  have he (ξ : E2) :
      (power pos m T s ξ : ℂ) * φ ξ = ∑ i ∈ T, ∑ p ∈ s, ∑ q ∈ s, D i p q ξ := by
    rw [power, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm _ (conj _),
      map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, starRingEnd_self_apply]
    unfold D
    rw [wave_sub]
    ring
  simp_rw [he]
  rw [integral_finsetSum T (fun i _ => integrable_finsetSum s
    (fun p _ => integrable_finsetSum s (fun q _ => hD i p q)))]
  unfold corr
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum s (fun p _ => integrable_finsetSum s (fun q _ => hD i p q))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum s (fun q _ => hD i p q), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold D
  rw [integral_const_mul, integral_mul_const, kernel_integral]

/-- Normalization is by `u * card`. For the aggregate use `4 * u` as
the parameter here, since `4 * u² * Z = (4 * u) * card`. -/
def diffraction (pos : P → E2) (u : ℝ) (m : I → P → ℂ) (T : Finset I) (s : Finset P) :
    Measure E2 :=
  volume.withDensity fun ξ => ENNReal.ofReal (power pos m T s ξ / (u * s.card))

theorem diffraction_test (hu : 0 < u) (pos : P → E2) (m : I → P → ℂ) (T : Finset I)
    (s : Finset P) (φ : 𝓢(E2, ℂ)) (hφ : HasCompactSupport φ) :
    (∫ ξ, φ ξ ∂diffraction pos u m T s) =
      corr pos m T s (𝓕 φ : 𝓢(E2, ℂ)) / ((u * s.card : ℝ) : ℂ) := by
  unfold diffraction
  rw [integral_withDensity_eq_integral_toReal_smul
    ((power_cont pos m T s).div_const _).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← power_integral _ _ _ _ _ hφ,
    ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hn := power_nonneg pos m T s ξ
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div]

/-! ## Passage to arbitrary locally finite vague limits -/

private theorem measure_gap {η : Measure E2} [IsLocallyFiniteMeasure η]
    (hz : ∀ B : ContDiffBump (0 : E2), B.rOut < MarkTests.radius d →
      (∫ ξ, B ξ ∂η) = 0) :
    η (MarkTests.disk (MarkTests.radius d)) = 0 := by
  rw [MarkTests.disk, Metric.isOpen_ball.measure_eq_iSup_isCompact η]
  apply nonpos_iff_eq_zero.mp
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
  have hxr : ‖x‖ < MarkTests.radius d := by
    simpa only [Metric.mem_ball, dist_zero_right] using hK hx
  obtain ⟨s, hs, hsr⟩ := exists_between hxr
  obtain ⟨t, ht, htr⟩ := exists_between hsr
  let B : ContDiffBump (0 : E2) := ⟨s, t, lt_of_le_of_lt (norm_nonneg _) hs, ht⟩
  have h1 (y) (hy : y ∈ K) : B y = 1 := B.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (hmax hy) hs.le)
  have hle : η K ≤ ENNReal.ofReal (∫ ξ, B ξ ∂η) :=
    (B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport).measure_le_integral
      (Eventually.of_forall fun _ => B.nonneg) (fun y hy => (h1 y hy).ge)
  simpa only [hz B htr, ENNReal.ofReal_zero] using hle

/-- Gap persistence for a varying finite aggregate. Uniform control at
each first endpoint suffices, independently of the number of labels. -/
theorem aggregate_gap {m : I → P → ℂ} {T : ℕ → Finset I} {η : Measure E2}
    [IsLocallyFiniteMeasure η] (hu : 0 < u) (hc : LocalCounts pos)
    (W : Windows pos) {k : ℕ → ℕ} (hk : StrictMono k)
    (hm : ∀ i q, ‖m i q‖ ≤ 2) (hcost : ∀ n, ∀ p ∈ W.S n, ∑ i ∈ T n, ‖m i p‖ ≤ 4)
    (hg : ∀ i, Gap pos d (m i))
    (hv : VagueLimit atTop
      (fun j => diffraction pos u m (T (k j)) (W.S (k j))) η) :
    η (MarkTests.disk (MarkTests.radius d)) = 0 := by
  refine measure_gap fun B hB => ?_
  let φ : 𝓢(E2, ℂ) := (B.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp B.contDiff)
  have hφ : Test d φ := by
    refine ⟨B.hasCompactSupport.comp_left Complex.ofReal_zero, fun ξ hξ => ?_⟩
    have hx := tsupport_comp_subset (g := (Complex.ofReal : ℝ → ℂ)) Complex.ofReal_zero
      (B : E2 → ℝ) hξ
    rw [B.tsupport_eq] at hx
    exact Metric.closedBall_subset_ball hB hx
  have h0 := (corr_tendsto hu hc W hm hcost hg hφ).comp hk.tendsto_atTop
  have hlim := (hv B B.continuous B.hasCompactSupport).norm
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique hlim
  refine h0.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [Function.comp_apply]
  rw [← Complex.norm_real, ← integral_complex_ofReal]
  change _ = ‖∫ ξ, φ ξ ∂diffraction pos u m (T (k j)) (W.S (k j))‖
  rw [diffraction_test hu _ _ _ _ _ hφ.1, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem scalar_eq (pos : P → E2) (u : ℝ) (s : Finset P) (m : P → ℂ) :
    MarkTests.sectionMeasure pos u s m =
      diffraction pos u (fun _ : Unit => m) {()} s := by
  simp only [MarkTests.sectionMeasure, diffraction, power, Finset.sum_singleton, wave]

/-- The scalar specialization accepts the original subsequence of any
finite family, including coefficients bounded by two. -/
theorem scalar_gap {m : P → ℂ} {η : Measure E2} [IsLocallyFiniteMeasure η]
    (hu : 0 < u) (hc : LocalCounts pos)
    (W : Windows pos) {k : ℕ → ℕ} (hk : StrictMono k)
    (hm : ∀ p, ‖m p‖ ≤ 2) (hg : MarkTests.ScalarGap pos d m)
    (hv : VagueLimit atTop (fun j => MarkTests.sectionMeasure pos u (W.S (k j)) m) η) :
    η (MarkTests.disk (MarkTests.radius d)) = 0 := by
  simp_rw [scalar_eq] at hv
  exact aggregate_gap (m := fun _ : Unit => m) (T := fun _ => {()}) hu hc W hk
    (fun _ => hm) (fun _ p _ => by simpa using (hm p).trans (by norm_num : (2 : ℝ) ≤ 4))
    (fun _ => hg) hv

/-! ## The two selected aggregate measures of §8.2 -/

theorem diffraction_apply (hu : 0 < u) (pos : P → E2) (m : I → P → ℂ)
    (T : Finset I) (s : Finset P) {E : Set E2} (hE : MeasurableSet E)
    (hb : Bornology.IsBounded E) :
    diffraction pos u m T s E =
      ENNReal.ofReal ((∑ i ∈ T, energy pos s (m i) E) / (u * s.card)) := by
  have hi {f : E2 → ℝ} (hf : Continuous f) : Integrable f (volume.restrict E) :=
    (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hn (ξ : E2) : 0 ≤ power pos m T s ξ / (u * s.card) :=
    div_nonneg (power_nonneg _ _ _ _ _) (by positivity)
  rw [diffraction, withDensity_apply _ hE, ← ofReal_integral_eq_lintegral_ofReal
    (hi ((power_cont pos m T s).div_const _)) (Eventually.of_forall hn), integral_div]
  unfold power energy
  rw [integral_finsetSum T (f := fun i ξ =>
    ‖∑ p ∈ s, m i p * conj (Marks.chi (pos p) ξ)‖ ^ 2)]
  exact fun i _ => hi ((continuous_finsetSum s fun p _ =>
    continuous_const.mul (Complex.continuous_conj.comp (chi_cont (pos p)))).norm.pow 2)

theorem diffraction_local (hu : 0 < u) (pos : P → E2) (m : I → P → ℂ)
    (T : Finset I) (s : Finset P) :
    IsLocallyFiniteMeasure (diffraction pos u m T s) := by
  have : IsFiniteMeasureOnCompacts (diffraction pos u m T s) := by
    constructor
    intro K hK
    rw [diffraction_apply hu _ _ _ _ hK.measurableSet hK.isBounded]
    exact ENNReal.ofReal_lt_top
  exact isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

/-- Local finiteness on each finite scalar window holds for arbitrary
coefficients, as required by `MarkTests.Sections.localFinite`. -/
theorem scalar_local (hu : 0 < u) (pos : P → E2) (s : Finset P) (m : P → ℂ) :
    IsLocallyFiniteMeasure (MarkTests.sectionMeasure pos u s m) := by
  rw [scalar_eq]
  exact diffraction_local hu _ _ _ _

private theorem region_bounded {E : Set E2} (hE : Region E) : Bornology.IsBounded E := by
  rcases E.eq_empty_or_nonempty with rfl|⟨a, ha⟩
  · exact Bornology.isBounded_empty
  exact (Metric.isBounded_ball (x := a) (r := 1)).subset fun b hb =>
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hE.2 b hb a ha)

variable {x z : ℝ} {f : P → Frame x z} {r : P → E2}

def pairLabels (f : P → Frame x z) (s : Finset P) : Finset (E2 × E2) :=
  ((labelsOn f s) ×ˢ (labelsOn f s)).filter (fun ab => Partner f ab.1 ab.2)

private theorem denom (hu : 0 < u) (s : Finset P) :
    4 * u ^ 2 * Z u s = 4 * u * s.card := by
  unfold Z
  field_simp

theorem ordinary_apply (hu : 0 < u) (pos r : P → E2) (f : P → Frame x z)
    (s : Finset P) (E : Set E2) (hE : Region E) :
    diffraction pos (4*u) (mark f r) (labelsOn f s) s E =
      ENNReal.ofReal (ordinaryMass pos r f u s E) := by
  rw [diffraction_apply (by positivity) _ _ _ _ hE.1.measurableSet (region_bounded hE),
    ordinaryMass, denom hu]

theorem pairs_apply (hu : 0 < u) (pos r : P → E2) (f : P → Frame x z)
    (s : Finset P) (E : Set E2) (hE : Region E) :
    diffraction pos (4*u) (difference f r) (pairLabels f s) s E =
      ENNReal.ofReal (pairMass pos r f u s E) := by
  rw [diffraction_apply (by positivity) _ _ _ _ hE.1.measurableSet (region_bounded hE),
    pairMass, denom hu, pairLabels, Finset.sum_filter, Finset.sum_product]
  simp only [partnersOn, Finset.sum_filter]

private theorem cost_of_four {m : I → ℂ} {A : Finset I} (hA : A.card = 4)
    (hm : ∀ i, ‖m i‖ ≤ 1) (hs : ∀ i ∉ A, m i = 0) (T : Finset I) :
    ∑ i ∈ T, ‖m i‖ ≤ 4 := by
  calc
    _ = ∑ i ∈ T ∩ A, ‖m i‖ := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi h
      rw [hs i (fun ha => h (Finset.mem_inter.mpr ⟨hi, ha⟩)), norm_zero]
    _ ≤ ∑ _i ∈ T ∩ A, (1 : ℝ) := Finset.sum_le_sum fun i _ => hm i
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := A))).trans
        hA.le

private theorem mark_bound (f : P → Frame x z) (r : P → E2) (i : E2) (p : P) :
    ‖mark f r i p‖ ≤ 1 := by
  unfold mark
  split <;> simp

private theorem pair_bound (f : P → Frame x z) (r : P → E2) (i : E2 × E2) (p : P) :
    ‖difference f r i p‖ ≤ 1 := by
  unfold difference
  split <;> simp

theorem ordinary_gap {η : Measure E2} [IsLocallyFiniteMeasure η] (hu : 0 < u)
    (hc : LocalCounts pos) (W : Windows pos) {k : ℕ → ℕ} (hk : StrictMono k)
    (hg : Gaps pos r f)
    (hv : VagueLimit atTop (fun j => diffraction pos (4*u) (mark f r)
      (labelsOn f (W.S (k j))) (W.S (k j))) η) :
    η (Metric.ball 0 (√(1-x))) = 0 := by
  have hrad : √(1-x) = MarkTests.radius x := by
    unfold MarkTests.radius
    rcases le_total 0 (1-x) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]
  rw [hrad]
  refine aggregate_gap (u := 4*u) (T := fun n => labelsOn f (W.S n))
    (by positivity) hc W hk (fun i p => (mark_bound f r i p).trans (by norm_num))
    (fun n p _ => ?_) hg.single hv
  exact cost_of_four (f p).size (fun i => mark_bound f r i p)
    (fun i hi => by simp [mark, hi]) _

theorem pairs_gap {ζ : Measure E2} [IsLocallyFiniteMeasure ζ] (hu : 0 < u)
    (hc : LocalCounts pos) (W : Windows pos) {k : ℕ → ℕ} (hk : StrictMono k)
    (hg : Gaps pos r f)
    (hv : VagueLimit atTop (fun j => diffraction pos (4*u) (difference f r)
      (pairLabels f (W.S (k j))) (W.S (k j))) ζ) :
    ζ (Metric.ball 0 (√(max 0 (1-z)))) = 0 := by
  by_cases hz : z < 1
  · refine aggregate_gap (u := 4*u) (T := fun n => pairLabels f (W.S n))
      (by positivity) hc W hk (fun i p => (pair_bound f r i p).trans (by norm_num))
      (fun n p _ => ?_) (hg.double hz) hv
    exact cost_of_four (f p).pair_size (fun i => pair_bound f r i p)
      (fun i hi => by simp [difference, hi]) _
  · simp [max_eq_left (show 1 - z ≤ 0 by linarith)]

/-- Single-sequence compactness with a uniform half-disk bound.
This formulation also covers the bound four for scalar coefficients. -/
def Compactness : Prop :=
  ∀ (μ : ℕ → Measure E2), (∀ n, IsLocallyFiniteMeasure (μ n)) →
    (∀ n c, μ n (Metric.ball c (1/2)) ≤ 4) →
    ∃ (s : ℕ → ℕ) (η : Measure E2), StrictMono s ∧ IsLocallyFiniteMeasure η ∧
      VagueLimit atTop (μ ∘ s) η

/-- Extract one vague limit, then extract the other along a further
subsequence. Pointwise multiplicity and `Windows.boundary` directly
control the rim, so the two additional small-boundary premises in
`ZBoundary` are redundant. -/
theorem zBoundary_of_compactness (h : Compactness) : ShortPair.ZBoundary := by
  intro P pos r u x z f hu hc _ _ hg _ _ W _ _ h₁ h₂
  let μ := fun n => diffraction pos (4*u) (mark f r) (labelsOn f (W.S n)) (W.S n)
  let ν := fun n => diffraction pos (4*u) (difference f r) (pairLabels f (W.S n)) (W.S n)
  have hb {a : ℝ} (ha : a ≤ 1) : ENNReal.ofReal a ≤ 4 :=
    (ENNReal.ofReal_le_ofReal ha).trans (by norm_num)
  obtain ⟨s, η, hs, hη, hμ⟩ := h μ (fun _ => diffraction_local (by positivity) _ _ _ _)
    (fun n c => (ordinary_apply hu pos r f _ _ (ball_region c)).le.trans
      (hb (h₁ n _ (ball_region c))))
  obtain ⟨t, ζ, ht, hζ, hν⟩ := h (ν ∘ s) (fun _ => diffraction_local (by positivity) _ _ _ _)
    (fun n c => (pairs_apply hu pos r f _ _ (ball_region c)).le.trans
      (hb (h₂ (s n) _ (ball_region c))))
  have hv : VagueLimit atTop (μ ∘ (s ∘ t)) η :=
    fun g hgc hgs => (hμ g hgc hgs).comp ht.tendsto_atTop
  exact ⟨⟨s ∘ t, hs.comp ht, μ ∘ (s ∘ t), ν ∘ (s ∘ t), η, ζ, inferInstance,
    inferInstance, hη, hζ, fun j => ordinary_apply hu pos r f (W.S (s (t j))),
    fun j => pairs_apply hu pos r f (W.S (s (t j))), hv, hν,
    ordinary_gap hu hc W (hs.comp ht) hg hv, pairs_gap hu hc W (hs.comp ht) hg hν⟩⟩

/-! ## Local weak compactness on the plane

A countable dense family on the plane, restricted to each of the
closed disks of integer radius, gives a single diagonal subsequence.
Uniform mass bounds on those disks extend convergence to all continuous
compactly supported tests. Riesz representation supplies the limit. -/

open scoped CompactlySupported

private theorem bounded_mass {μ : ℕ → Measure E2}
    (hb : ∀ n c, μ n (Metric.ball c (1/2)) ≤ 4) {K : Set E2} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (μ n).real K ≤ C := by
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun c => Metric.ball c (1/2))
    (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.mpr
      ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  let A := ∑ _c ∈ T, (4 : ℝ≥0∞)
  have hA : A ≠ ⊤ := by
    apply ne_of_lt
    exact ENNReal.sum_lt_top.mpr fun _ _ => by norm_num
  refine ⟨A.toReal + 1, by positivity, fun n => ?_⟩
  have hle : μ n K ≤ A := (measure_mono hT).trans
    ((measure_biUnion_finset_le T _).trans (Finset.sum_le_sum fun c _ => hb n c))
  exact (ENNReal.toReal_mono hA hle).trans (le_add_of_nonneg_right zero_le_one)

private def tests := TopologicalSpace.denseSeq C(E2, ℝ)

private theorem approx_test {K : Set E2} (hK : IsCompact K)
    (f : C(E2, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, ∀ x ∈ K, ‖f x - tests j x‖ ≤ δ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U := (ContinuousMap.restrict K) ⁻¹' Metric.ball (f.restrict K) δ
  have ho : IsOpen U := Metric.isOpen_ball.preimage (ContinuousMap.continuous_restrict K)
  obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq C(E2, ℝ)).exists_mem_open ho
    ⟨f, Metric.mem_ball_self hδ⟩
  have hdist : dist (f.restrict K) ((tests j).restrict K) < δ := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hj
  refine ⟨j, fun x hx => ?_⟩
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := f.restrict K) (g := (tests j).restrict K)
    ⟨x, hx⟩).trans hdist.le

private theorem approx_integral {μ : Measure E2} [IsLocallyFiniteMeasure μ]
    {K : Set E2} (hK : IsCompact K) (f g : C(E2, ℝ)) {δ : ℝ}
    (h : ∀ x ∈ K, ‖f x - g x‖ ≤ δ) :
    dist (∫ x in K, f x ∂μ) (∫ x in K, g x ∂μ) ≤ δ * μ.real K := by
  rw [dist_eq_norm, ← integral_sub (f.continuous.continuousOn.integrableOn_compact hK)
    (g.continuous.continuousOn.integrableOn_compact hK)]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top h

private theorem extend_convergence {μ : ℕ → Measure E2}
    (hl : ∀ n, IsLocallyFiniteMeasure (μ n))
    {K : Set E2} (hK : IsCompact K) {C : ℝ} (hC : 0 < C)
    (hb : ∀ n, (μ n).real K ≤ C)
    (ht : ∀ j, CauchySeq (fun n => ∫ x in K, tests j x ∂μ n))
    (f : C(E2, ℝ)) : CauchySeq (fun n => ∫ x in K, f x ∂μ n) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := (ε / 3) / C
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨j, hj⟩ := approx_test hK f hδ
  have he (n : ℕ) : dist (∫ x in K, f x ∂μ n) (∫ x in K, tests j x ∂μ n) ≤ ε / 3 := by
    let := hl n
    refine (approx_integral hK f (tests j) hj).trans ?_
    exact (mul_le_mul_of_nonneg_left (hb n) hδ.le).trans (div_mul_cancel₀ _ hC.ne').le
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (ht j) (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hn' := he n
  rw [dist_comm] at hn'
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (he m) (hN m hm n hn)) hn').trans_le
      (by linarith))

private theorem test_subsequence (μ : ℕ → Measure E2)
    (hl : ∀ n, IsLocallyFiniteMeasure (μ n))
    (hb : ∀ n c, μ n (Metric.ball c (1/2)) ≤ 4) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ f : C_c(E2, ℝ),
      CauchySeq (fun n => ∫ x, f x ∂μ (s n)) := by
  let K (j : ℕ) := Metric.closedBall (0 : E2) j
  have hK (j : ℕ) : IsCompact (K j) := isCompact_closedBall _ _
  choose C hC hbound using fun j => bounded_mass hb (hK j)
  let F (n : ℕ) (i : ℕ × ℕ) := ∫ x in K i.1, tests i.2 x ∂μ n
  have hf (i : ℕ × ℕ) : ∃ M : ℝ, ∀ n, F n i ∈ Set.Icc (-M) M := by
    obtain ⟨B, hB⟩ := (hK i.1).exists_bound_of_continuousOn (tests i.2).continuous.continuousOn
    refine ⟨|B| * C i.1, fun n => ?_⟩
    let := hl n
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (hK i.1).measure_lt_top
      (fun x hx => (hB x hx).trans (le_abs_self B))).trans ?_
    exact mul_le_mul_of_nonneg_left (hbound i.1 n) (abs_nonneg _)
  choose M hM using hf
  have hprod : IsCompact {y : ℕ × ℕ → ℝ | ∀ i, y i ∈ Set.Icc (-(M i)) (M i)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨y, _, s, hs, hy⟩ := hprod.tendsto_subseq (x := F) (fun n i => hM i n)
  refine ⟨s, hs, fun f => ?_⟩
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E2)
  obtain ⟨j, hj⟩ := exists_nat_gt R
  have he : ∀ x ∉ K j, f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
    (fun h => hx (Metric.closedBall_subset_closedBall hj.le (hR h)))
  have heq : (fun n => ∫ x, f x ∂μ (s n)) = fun n => ∫ x in K j, f x ∂μ (s n) :=
    funext fun _ => (setIntegral_eq_integral_of_forall_compl_eq_zero he).symm
  rw [heq]
  exact extend_convergence (μ := μ ∘ s) (fun n => hl (s n)) (hK j) (hC j)
    (fun n => hbound j (s n)) (fun i => (tendsto_pi_nhds.mp hy (j, i)).cauchySeq)
    f.toContinuousMap

/-- The compactness argument of Z II extended to locally finite
positive measures with a common half-disk bound of four. -/
theorem vagueCompactness : Compactness := by
  intro μ hl hb
  obtain ⟨s, hs, hsub⟩ := test_subsequence μ hl hb
  choose L hL using fun f => cauchySeq_tendsto_of_complete (hsub f)
  have hint (n) (f : C_c(E2, ℝ)) : Integrable f (μ (s n)) := by
    let := hl (s n)
    exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  let Λ : C_c(E2, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := L
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hL (f + g))
        refine ((hL f).add (hL g)).congr' (Eventually.of_forall fun n => ?_)
        exact (integral_add (hint n f) (hint n g)).symm
      map_smul' := by
        intro c f
        apply tendsto_nhds_unique (hL (c • f))
        refine ((hL f).const_smul c).congr' (Eventually.of_forall fun n => ?_)
        exact (integral_smul c (f : E2 → ℝ)).symm
      monotone' := fun f g hfg => le_of_tendsto_of_tendsto' (hL f) (hL g) fun n =>
        integral_mono (hint n f) (hint n g) hfg }
  refine ⟨s, RealRMK.rieszMeasure Λ, hs, inferInstance, fun f hf hfc => ?_⟩
  let g : C_c(E2, ℝ) := ⟨⟨f, hf⟩, hfc⟩
  change Tendsto (fun n => ∫ x, g x ∂μ (s n)) atTop
    (𝓝 (∫ x, g x ∂RealRMK.rieszMeasure Λ))
  rw [RealRMK.integral_rieszMeasure]
  exact hL g

/-- Selected two-aggregate diffraction and gap persistence, §8.2. -/
theorem zBoundary : ShortPair.ZBoundary :=
  zBoundary_of_compactness vagueCompactness

end Boundary
end Layers
