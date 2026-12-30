-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Vague
public import FourierGaps.Reference

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter
open scoped SchwartzMap Topology Classical

/-- One extra power of the radius controls the error of a radial cutoff. -/
private def schwartzWeight (f : 𝓢(E4, ℂ)) (x : E4) : ℝ :=
  (1 + ‖x‖) * ‖f x‖

private theorem schwartz_sq_series :
    Summable (fun j : ℕ => (1 : ℝ) / (1 + (j : ℝ)) ^ 2) := by
  have hr := (Real.summable_one_div_nat_rpow
    (p := ((2 : ℕ) : ℝ))).mpr (by norm_num)
  have hs : Summable (fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) := by
    simpa only [Real.rpow_natCast] using hr
  have ht := (summable_nat_add_iff 1
    (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)).mpr hs
  refine ht.congr fun j => ?_
  simp only [Nat.cast_add, Nat.cast_one, add_comm]

/-- The weighted sum on any finite subset of the shell
`j ≤ ‖x‖ < j + 1` has a summable majorant independent of the configuration. -/
private theorem schwartz_shell_le {C B : ℝ} {d : ℕ}
    (hC : 0 < C) (hB : 0 ≤ B) (f : 𝓢(E4, ℂ))
    (hdec : ∀ x : E4,
      (1 + ‖x‖) ^ (d + 2) * schwartzWeight f x ≤ B)
    (W : Config)
    (hW : ∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (j : ℕ) (s : Finset W.Site)
    (hs : ∀ i ∈ s, ⌊‖W.pos i‖⌋₊ = j) :
    (∑ i ∈ s, schwartzWeight f (W.pos i)) ≤
      (C * 2 ^ d * B) * (1 / (1 + (j : ℝ)) ^ 2) := by
  have hsub : s ⊆ W.window ((j + 1 : ℕ) : ℝ) := by
    intro i hi
    rw [Config.mem_window, Nat.cast_add, Nat.cast_one, ← hs i hi]
    exact Nat.lt_floor_add_one ‖W.pos i‖
  have hcard : (s.card : ℝ) ≤ C * (2 * (1 + (j : ℝ))) ^ d := by
    have hcs : (s.card : ℝ) ≤
        ((W.window ((j + 1 : ℕ) : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have h := hcs.trans (hW (j + 1))
    push_cast at h
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ d) hC.le
    have hj : 0 ≤ (j : ℝ) := by positivity
    linarith only [hj]
  have hpoint (i : W.Site) (hi : i ∈ s) :
      schwartzWeight f (W.pos i) ≤ B / (1 + (j : ℝ)) ^ (d + 2) := by
    have hj : (j : ℝ) ≤ ‖W.pos i‖ := by
      rw [← hs i hi]
      exact Nat.floor_le (norm_nonneg (W.pos i))
    have hp : (1 + (j : ℝ)) ^ (d + 2) ≤
        (1 + ‖W.pos i‖) ^ (d + 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hj]) (d + 2)
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ (hdec (W.pos i))
    refine mul_le_mul_of_nonneg_right hp ?_
    unfold schwartzWeight
    positivity
  calc
    (∑ i ∈ s, schwartzWeight f (W.pos i)) ≤
        ∑ _i ∈ s, B / (1 + (j : ℝ)) ^ (d + 2) :=
      Finset.sum_le_sum hpoint
    _ = (s.card : ℝ) * (B / (1 + (j : ℝ)) ^ (d + 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * (2 * (1 + (j : ℝ))) ^ d) *
        (B / (1 + (j : ℝ)) ^ (d + 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (C * 2 ^ d * B) * (1 / (1 + (j : ℝ)) ^ 2) := by
      have hp : 0 < 1 + (j : ℝ) := by positivity
      rw [mul_pow, pow_add]
      field_simp [hp.ne']

/-- A common polynomial window bound gives a common bound for all finite
partial sums of the weighted absolute values. -/
private theorem schwartz_weight_bound {C : ℝ} {d : ℕ}
    (hC : 0 < C) (f : 𝓢(E4, ℂ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ W : Config,
      (∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) →
      ∀ s : Finset W.Site,
        (∑ i ∈ s, schwartzWeight f (W.pos i)) ≤ M := by
  let B : ℝ := (2 : ℝ) ^ (d + 3) *
    ((Finset.Iic (d + 3, 0)).sup
      (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hdec (x : E4) :
      (1 + ‖x‖) ^ (d + 2) * schwartzWeight f x ≤ B := by
    unfold schwartzWeight B
    rw [← mul_assoc, ← pow_succ]
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (m := (d + 3, 0)) (k := d + 3) (n := 0)
        le_rfl le_rfl f x)
  have hB : 0 ≤ B := by
    refine le_trans ?_ (hdec (0 : E4))
    unfold schwartzWeight
    positivity
  let q : ℕ → ℝ := fun j =>
    (C * 2 ^ d * B) * (1 / (1 + (j : ℝ)) ^ 2)
  have hq : Summable q :=
    schwartz_sq_series.mul_left (C * 2 ^ d * B)
  have hq0 (j : ℕ) : 0 ≤ q j := by
    unfold q
    positivity
  let M : ℝ := ∑' j : ℕ, q j
  have hM : 0 ≤ M := tsum_nonneg hq0
  refine ⟨M + 1, add_pos_of_nonneg_of_pos hM zero_lt_one, ?_⟩
  intro W hW s
  let k : W.Site → ℕ := fun i => ⌊‖W.pos i‖⌋₊
  let J : Finset ℕ := s.image k
  have hsplit : (∑ i ∈ s, schwartzWeight f (W.pos i)) =
      ∑ j ∈ J, ∑ i ∈ s.filter (fun i => k i = j),
        schwartzWeight f (W.pos i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := k)
      (fun i hi => Finset.mem_image_of_mem k hi)]
  calc
    (∑ i ∈ s, schwartzWeight f (W.pos i)) =
        ∑ j ∈ J, ∑ i ∈ s.filter (fun i => k i = j),
          schwartzWeight f (W.pos i) := hsplit
    _ ≤ ∑ j ∈ J, q j := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine schwartz_shell_le (d := d) hC hB f hdec W hW j
        (s.filter (fun i => k i = j)) ?_
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    _ ≤ M := hq.sum_le_tsum J (fun j _ => hq0 j)
    _ ≤ M + 1 := le_add_of_nonneg_right zero_le_one

private theorem schwartz_test_summable (W : Config)
    (g : E4 → ℂ) (R : ℝ)
    (hz : ∀ x : E4, R ≤ ‖x‖ → g x = 0) :
    Summable (fun i : W.Site => g (W.pos i)) := by
  refine summable_of_ne_finset_zero (s := W.window R) ?_
  intro i hi
  exact hz (W.pos i)
    (le_of_not_gt fun h => hi (Config.mem_window.mpr h))

/-- Apply real vague convergence separately to the two components
of a compactly supported complex test. -/
private theorem schwartz_complex_test_limit {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) (g : E4 → ℂ) (hg : Continuous g)
    (R : ℝ) (hz : ∀ x : E4, R ≤ ‖x‖ → g x = 0) :
    Tendsto (fun n => ∑' i : (X n).Site, g ((X n).pos i)) atTop
      (𝓝 (∑' i : Y.Site, g (Y.pos i))) := by
  have hk (p : ℂ → ℝ) (hp : p 0 = 0) :
      HasCompactSupport (fun x : E4 => p (g x)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) R) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (congrArg p (hz x (lt_of_not_ge hx).le)).trans hp
  let S : Config → ℂ := fun W => ∑' i : W.Site, g (W.pos i)
  have hre (W : Config) :
      (S W).re = ∑' i : W.Site, (g (W.pos i)).re :=
    Complex.re_tsum (schwartz_test_summable W g R hz)
  have him (W : Config) :
      (S W).im = ∑' i : W.Site, (g (W.pos i)).im :=
    Complex.im_tsum (schwartz_test_summable W g R hz)
  have hr : Tendsto (fun n : ℕ => (S (X n)).re) atTop
      (𝓝 ((S Y).re)) := by
    simp only [hre]
    exact hv (fun x => (g x).re) (Complex.continuous_re.comp hg)
      (hk Complex.re rfl)
  have hi : Tendsto (fun n : ℕ => (S (X n)).im) atTop
      (𝓝 ((S Y).im)) := by
    simp only [him]
    exact hv (fun x => (g x).im) (Complex.continuous_im.comp hg)
      (hk Complex.im rfl)
  have hr' : Tendsto (fun n : ℕ => ((S (X n)).re : ℂ)) atTop
      (𝓝 ((S Y).re : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (S Y).re).comp hr
  have hi' : Tendsto (fun n : ℕ => ((S (X n)).im : ℂ)) atTop
      (𝓝 ((S Y).im : ℂ)) :=
    (Complex.continuous_ofReal.tendsto (S Y).im).comp hi
  have hI : Tendsto (fun _ : ℕ => Complex.I) atTop (𝓝 Complex.I) :=
    tendsto_const_nhds
  change Tendsto (fun n : ℕ => S (X n)) atTop (𝓝 (S Y))
  simpa only [Complex.re_add_im] using hr'.add (hi'.mul hI)

/-- The radial cutoff `max 0 (1 - a * ‖x‖)` approximates a Schwartz
function with pointwise error at most `a` times its weighted norm. -/
private theorem schwartz_cutoff (f : 𝓢(E4, ℂ)) {a : ℝ} (ha : 0 < a) :
    ∃ g : E4 → ℂ, Continuous g ∧
      (∀ x : E4, 1 / a ≤ ‖x‖ → g x = 0) ∧
      (∀ x : E4, dist (f x) (g x) ≤ a * schwartzWeight f x) := by
  let χ : E4 → ℝ := fun x => max 0 (1 - a * ‖x‖)
  have hχ : Continuous χ := by
    unfold χ
    exact continuous_const.max
      (continuous_const.sub (continuous_const.mul continuous_norm))
  refine ⟨fun x => χ x • f x, hχ.smul f.continuous, ?_, ?_⟩
  · intro x hx
    have hax : 1 ≤ ‖x‖ * a := (div_le_iff₀ ha).mp hx
    have hzero : χ x = 0 := by
      unfold χ
      exact max_eq_left (by linarith only [hax])
    change χ x • f x = 0
    rw [hzero, zero_smul]
  · intro x
    have hupper : χ x ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (mul_nonneg ha.le (norm_nonneg x)))
    have hlower : 1 - a * ‖x‖ ≤ χ x :=
      le_max_right 0 (1 - a * ‖x‖)
    have hdiff : 1 - χ x ≤ a * (1 + ‖x‖) := by
      linarith only [hlower, ha]
    calc
      dist (f x) (χ x • f x) = ‖((1 : ℝ) - χ x) • f x‖ := by
        rw [dist_eq_norm, sub_smul, one_smul]
      _ = (1 - χ x) * ‖f x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hupper)]
      _ ≤ (a * (1 + ‖x‖)) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hdiff (norm_nonneg (f x))
      _ = a * schwartzWeight f x := mul_assoc a (1 + ‖x‖) ‖f x‖

/-- Vague convergence extends to Schwartz tests under a common
polynomial bound on the numbers of occurrences in integer windows. -/
theorem schwartz_vague_limit {X : ℕ → Config} {Y : Config}
    (hv : Config.Vague X Y) {C : ℝ} {d : ℕ} (hC : 0 < C)
    (hX : ∀ (n j : ℕ), (((X n).window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (hY : ∀ j : ℕ, ((Y.window j).card : ℝ) ≤ C * (1 + j) ^ d)
    (f : 𝓢(E4, ℂ)) :
    Summable (fun i : Y.Site => f (Y.pos i)) ∧
      Tendsto (fun n => ∑' i : (X n).Site, f ((X n).pos i)) atTop
        (𝓝 (∑' i : Y.Site, f (Y.pos i))) := by
  obtain ⟨M, hM, hbound⟩ := schwartz_weight_bound (d := d) hC f
  have hs (W : Config)
      (hW : ∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) :
      Summable (fun i : W.Site => f (W.pos i)) := by
    refine Summable.of_norm ?_
    refine summable_of_sum_le (fun i => norm_nonneg _) (c := M) ?_
    intro s
    refine le_trans (Finset.sum_le_sum ?_) (hbound W hW s)
    intro i _
    unfold schwartzWeight
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨hs Y hY, ?_⟩
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  let a : ℝ := (ε / 3) / M
  have ha : 0 < a := div_pos hε3 hM
  have haM : a * M = ε / 3 := div_mul_cancel₀ (ε / 3) hM.ne'
  obtain ⟨g, hg, hz, herr⟩ := schwartz_cutoff f ha
  let F : Config → ℂ := fun W => ∑' i : W.Site, f (W.pos i)
  let G : Config → ℂ := fun W => ∑' i : W.Site, g (W.pos i)
  have hdist (W : Config)
      (hW : ∀ j : ℕ, ((W.window j).card : ℝ) ≤ C * (1 + j) ^ d) :
      dist (F W) (G W) ≤ ε / 3 := by
    have htf : Tendsto
        (fun s : Finset W.Site => ∑ i ∈ s, f (W.pos i))
        atTop (𝓝 (F W)) :=
      (hs W hW).hasSum
    have htg : Tendsto
        (fun s : Finset W.Site => ∑ i ∈ s, g (W.pos i))
        atTop (𝓝 (G W)) :=
      (schwartz_test_summable W g (1 / a) hz).hasSum
    refine le_of_tendsto_of_tendsto (htf.dist htg) tendsto_const_nhds ?_
    refine Eventually.of_forall fun s => ?_
    calc
      dist (∑ i ∈ s, f (W.pos i)) (∑ i ∈ s, g (W.pos i)) ≤
          ∑ i ∈ s, a * schwartzWeight f (W.pos i) := by
        refine dist_sum_sum_le_of_le s ?_
        intro i _
        exact herr (W.pos i)
      _ = a * (∑ i ∈ s, schwartzWeight f (W.pos i)) := by
        rw [Finset.mul_sum]
      _ ≤ a * M := mul_le_mul_of_nonneg_left (hbound W hW s) ha.le
      _ = ε / 3 := haM
  have hlim : Tendsto (fun n : ℕ => G (X n)) atTop (𝓝 (G Y)) :=
    schwartz_complex_test_limit hv g hg (1 / a) hz
  have hlast : dist (G Y) (F Y) ≤ ε / 3 := by
    rw [dist_comm]
    exact hdist Y hY
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) hε3] with n hn
  change dist (G (X n)) (G Y) < ε / 3 at hn
  change dist (F (X n)) (F Y) < ε
  calc
    dist (F (X n)) (F Y) ≤
        dist (F (X n)) (G (X n)) + dist (G (X n)) (F Y) :=
      dist_triangle (F (X n)) (G (X n)) (F Y)
    _ ≤ ε / 3 + (dist (G (X n)) (G Y) + dist (G Y) (F Y)) :=
      add_le_add (hdist (X n) (hX n))
        (dist_triangle (G (X n)) (G Y) (F Y))
    _ < ε := by linarith only [hn, hlast]

end FourierGaps
