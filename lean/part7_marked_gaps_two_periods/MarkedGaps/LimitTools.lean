-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.Foundation
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Displacement and vague convergence
Version 1.00. Selected lemmas from Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory Filter Real FourierTransform
open scoped Classical Topology ENNReal SchwartzMap InnerProductSpace

/-- Volume scaling of Euclidean balls in `E4`. -/
private lemma volume_ball_e4_kernel (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : E4) r)).toReal =
      r ^ 4 * (volume (Metric.ball (0 : E4) 1)).toReal := by
  rw [InnerProductSpace.volume_ball (0 : E4) r, InnerProductSpace.volume_ball (0 : E4) 1]
  have hdim : Module.finrank ℝ E4 = 4 := by simp [finrank_euclideanSpace]
  rw [hdim]
  simp only [one_pow, ENNReal.ofReal_one, one_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

private lemma volume_ball1_e4_kernel_pos : 0 < (volume (Metric.ball (0 : E4) 1)).toReal := by
  have hne0 : volume (Metric.ball (0 : E4) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
  have hneTop : volume (Metric.ball (0 : E4) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  exact ENNReal.toReal_pos hne0 hneTop

theorem ball_volume_ratio (s : ℝ) :
    Tendsto (fun r : ℝ => volume.real (Metric.ball (0 : E4) (r + s)) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 1) := by
  have hr : Tendsto (fun r : ℝ => 1 + s / r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := s) |>.div_atTop tendsto_id)
  have hl := hr.pow 4
  rw [one_pow] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-s)] with r hr0 hrs
  simp only [measureReal_def, volume_ball_e4_kernel _ hr0.le,
    volume_ball_e4_kernel (r + s) (by linarith : 0 ≤ r + s)]
  have hV := volume_ball1_e4_kernel_pos
  field_simp

open scoped Topology Classical

private theorem density_shifted_limit (X : Config) (hx : X.HalfDensity) (a : ℝ) :
    Tendsto (fun r : ℝ => ((X.window (r + a)).card : ℝ) /
      volume.real (Metric.ball (0 : E4) r)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hshift : Tendsto (fun r : ℝ => r + a) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b - a)] with r hr
    exact sub_le_iff_le_add.mp hr
  unfold Config.HalfDensity at hx
  have h := (hx.comp hshift).mul (ball_volume_ratio a)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hshift.eventually (eventually_gt_atTop (0 : ℝ))] with r hr
  have hv : 0 < volume.real (Metric.ball (0 : E4) (r + a)) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne'
      measure_ball_lt_top.ne
  exact div_mul_div_cancel₀ hv.ne'

private theorem density_window_card_le (X Y : Config) (ε : ℝ)
    (e : X.Site ≃ Y.Site)
    (he : ∀ i : X.Site, dist (X.pos i) (Y.pos (e i)) ≤ ε) (r : ℝ) :
    (X.window r).card ≤ (Y.window (r + ε)).card := by
  have hsub : (X.window r).map e.toEmbedding ⊆ Y.window (r + ε) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    apply Config.mem_window.mpr
    change ‖Y.pos (e i)‖ < r + ε
    have hi' : ‖X.pos i‖ < r := Config.mem_window.mp hi
    have hnorm : ‖Y.pos (e i)‖ - ‖X.pos i‖ ≤ ‖Y.pos (e i) - X.pos i‖ :=
      norm_sub_norm_le (Y.pos (e i)) (X.pos i)
    rw [← dist_eq_norm, dist_comm (Y.pos (e i)) (X.pos i)] at hnorm
    linarith only [hi', hnorm, he i]
  simpa only [Finset.card_map] using Finset.card_le_card hsub

/-- A uniformly bounded displacement preserves half-density, including multiplicities. -/
theorem Config.Displaced.halfDensity {X Y : Config} {ε : ℝ}
    (h : X.Displaced Y ε) (hx : X.HalfDensity) : Y.HalfDensity := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ j : Y.Site, dist (Y.pos j) (X.pos (e.symm j)) ≤ ε := by
    intro j
    rw [dist_comm]
    simpa only [e.apply_symm_apply] using he (e.symm j)
  have hinner : ∀ r : ℝ, (X.window (r + -ε)).card ≤ (Y.window r).card := by
    intro r
    have hc := density_window_card_le X Y ε e he (r + -ε)
    rw [show r + -ε + ε = r by ring] at hc
    exact hc
  have houter : ∀ r : ℝ, (Y.window r).card ≤ (X.window (r + ε)).card :=
    density_window_card_le Y X ε e.symm he'
  have hvol : ∀ r : ℝ, 0 ≤ volume.real (Metric.ball (0 : E4) r) := by
    intro r
    exact ENNReal.toReal_nonneg
  unfold Config.HalfDensity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (density_shifted_limit X hx (-ε)) (density_shifted_limit X hx ε) ?_ ?_
  · intro r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hinner r)) (hvol r)
  · intro r
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (houter r)) (hvol r)


/-- A continuous radial cutoff bounds the number of sites in a fixed window. -/
theorem vague_window_bound {Y : ℕ → Config} {Z : Config}
    (h : Config.Vague Y Z) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (((Y n).window r).card : ℝ) < C := by
  let g : E4 → ℝ := fun x => max 0 (min 1 (r + 1 - ‖x‖))
  have hg : Continuous g := by
    unfold g
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hg0 (x : E4) (hx : r + 1 ≤ ‖x‖) : g x = 0 := by
    unfold g
    exact max_eq_left ((min_le_right (1 : ℝ) (r + 1 - ‖x‖)).trans (sub_nonpos.mpr hx))
  have hg1 (x : E4) (hx : ‖x‖ < r) : g x = 1 := by
    have h1 : (1 : ℝ) ≤ r + 1 - ‖x‖ := by linarith only [hx]
    unfold g
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hgn (x : E4) : 0 ≤ g x :=
    le_max_left 0 (min 1 (r + 1 - ‖x‖))
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E4) (r + 1)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hg0 x (lt_of_not_ge hx).le
  have hcard (W : Config) :
      ((W.window r).card : ℝ) ≤ ∑' i : W.Site, g (W.pos i) := by
    have hsub : W.window r ⊆ W.window (r + 1) := by
      intro i hi
      exact Config.mem_window.mpr
        (lt_add_of_lt_of_nonneg (Config.mem_window.mp hi) zero_le_one)
    calc
      ((W.window r).card : ℝ) = ∑ _i ∈ W.window r, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ i ∈ W.window r, g (W.pos i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (hg1 (W.pos i) (Config.mem_window.mp hi)).symm
      _ ≤ ∑ i ∈ W.window (r + 1), g (W.pos i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i _ _
        exact hgn (W.pos i)
      _ = ∑' i : W.Site, g (W.pos i) := by
        symm
        refine tsum_eq_sum ?_
        intro i hi
        exact hg0 (W.pos i) (le_of_not_gt fun hi' => hi (Config.mem_window.mpr hi'))
  let L : ℝ := ∑' i : Z.Site, g (Z.pos i)
  have hL : L < |L| + 1 :=
    lt_add_of_le_of_pos (le_abs_self L) zero_lt_one
  have hbound : ∀ᶠ n in atTop, (∑' i : (Y n).Site, g ((Y n).pos i)) < |L| + 1 :=
    (h g hg hgc).eventually_lt tendsto_const_nhds hL
  refine ⟨|L| + 1, add_pos_of_nonneg_of_pos (abs_nonneg L) zero_lt_one, ?_⟩
  filter_upwards [hbound] with n hn
  exact (hcard (Y n)).trans_lt hn

/-- Reindex the displaced sum and estimate both sums on the same finite window. -/
private theorem displaced_test_sum_le (V W : Config) {f : E4 → ℝ}
    {r ε a : ℝ} (hr : ∀ x : E4, r ≤ ‖x‖ → f x = 0)
    (hVW : V.Displaced W ε) (hε : ε < 1)
    (hu : ∀ x y : E4, dist x y ≤ ε → dist (f x) (f y) ≤ a) :
    dist (∑' i : V.Site, f (V.pos i)) (∑' j : W.Site, f (W.pos j)) ≤
      ((W.window (r + 1)).card : ℝ) * a := by
  obtain ⟨e, he⟩ := hVW
  let p : W.Site → E4 := fun j => V.pos (e.symm j)
  have hd (j : W.Site) : dist (p j) (W.pos j) ≤ ε := by
    have hj := he (e.symm j)
    rw [Equiv.apply_symm_apply] at hj
    exact hj
  have hout (j : W.Site) (hj : j ∉ W.window (r + 1)) :
      f (p j) = 0 ∧ f (W.pos j) = 0 := by
    have hw : r + 1 ≤ ‖W.pos j‖ :=
      le_of_not_gt fun hj' => hj (Config.mem_window.mpr hj')
    have ht := dist_triangle (W.pos j) (p j) (0 : E4)
    rw [dist_comm (W.pos j) (p j)] at ht
    simp only [dist_zero_right] at ht
    constructor
    · apply hr (p j)
      linarith only [hw, ht, hd j, hε]
    · apply hr (W.pos j)
      linarith only [hw]
  have hV : (∑' i : V.Site, f (V.pos i)) =
      ∑ j ∈ W.window (r + 1), f (p j) := by
    calc
      (∑' i : V.Site, f (V.pos i)) = ∑' j : W.Site, f (p j) :=
        (e.symm.tsum_eq (fun i : V.Site => f (V.pos i))).symm
      _ = ∑ j ∈ W.window (r + 1), f (p j) := by
        refine tsum_eq_sum ?_
        intro j hj
        exact (hout j hj).1
  have hW : (∑' j : W.Site, f (W.pos j)) =
      ∑ j ∈ W.window (r + 1), f (W.pos j) := by
    refine tsum_eq_sum ?_
    intro j hj
    exact (hout j hj).2
  rw [hV, hW]
  calc
    dist (∑ j ∈ W.window (r + 1), f (p j))
        (∑ j ∈ W.window (r + 1), f (W.pos j)) ≤
        ∑ _j ∈ W.window (r + 1), a := by
      refine dist_sum_sum_le_of_le (W.window (r + 1)) ?_
      intro j _
      exact hu (p j) (W.pos j) (hd j)
    _ = ((W.window (r + 1)).card : ℝ) * a := by
      rw [Finset.sum_const, nsmul_eq_mul]

theorem Config.Vague.displaced {X Y : ℕ → Config} {Z : Config} {ε : ℕ → ℝ}
    (h : Config.Vague Y Z)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hxy : ∀ n, (X n).Displaced (Y n) (ε n)) :
    Config.Vague X Z := by
  intro f hf hfc
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_ball (0 : E4)
  have hz (x : E4) (hx : r ≤ ‖x‖) : f x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxs
    have hlt := Metric.mem_ball.mp (hr hxs)
    rw [dist_zero_right] at hlt
    exact (not_lt_of_ge hx) hlt
  obtain ⟨C, hC, hcount⟩ := vague_window_bound h (r + 1)
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  have hhalf : 0 < η / 2 := half_pos hη
  let a : ℝ := (η / 2) / C
  have ha : 0 < a := div_pos hhalf hC
  obtain ⟨δ, hδ, hu⟩ :=
    Metric.uniformContinuous_iff.mp (hfc.uniformContinuous_of_continuous hf) a ha
  have hsmall : ∀ᶠ n in atTop, ε n < min 1 δ :=
    hε.eventually_lt tendsto_const_nhds (lt_min zero_lt_one hδ)
  have htest := Metric.tendsto_nhds.mp (h f hf hfc) (η / 2) hhalf
  filter_upwards [hcount, hsmall, htest] with n hn hεn hfn
  have h1 : ε n < 1 := lt_of_lt_of_le hεn (min_le_left 1 δ)
  have hδn : ε n < δ := lt_of_lt_of_le hεn (min_le_right 1 δ)
  have hpair (x y : E4) (hd : dist x y ≤ ε n) : dist (f x) (f y) ≤ a :=
    (hu (lt_of_le_of_lt hd hδn)).le
  have herr := displaced_test_sum_le (X n) (Y n) hz (hxy n) h1 hpair
  have hprod : (((Y n).window (r + 1)).card : ℝ) * a < η / 2 := by
    calc
      (((Y n).window (r + 1)).card : ℝ) * a < C * a :=
        mul_lt_mul_of_pos_right hn ha
      _ = η / 2 := by
        rw [mul_comm C a]
        exact div_mul_cancel₀ (η / 2) hC.ne'
  refine lt_of_le_of_lt
    (dist_triangle _ (∑' i : (Y n).Site, f ((Y n).pos i)) _) ?_
  calc
    _ < η / 2 + η / 2 := add_lt_add (herr.trans_lt hprod) hfn
    _ = η := add_halves η

def step (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_zero : Tendsto step atTop (𝓝 0) :=
  by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop

theorem Config.Displaced.translate {X Y : Config} {ε : ℝ} (h : X.Displaced Y ε) (t : E4) :
    (X.translate t).Displaced (Y.translate t) ε := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => (dist_add_right _ _ t).le.trans (he i)⟩

def perturb (C : ℕ → Set Config) (k : ℕ) : Set Config :=
  {Y | ∃ X ∈ C k, X.Displaced Y (step k)}

/-- The source need have no uniform separation or uniform local population bound. -/
theorem GapLimits.perturb {C : ℕ → Set Config} (h : GapLimits C) :
    GapLimits (FourierGaps.perturb C) := by
  intro n Y t Z hn hY hv hb hg
  have hp : ∀ j, ∃ X ∈ C (n j), X.Displaced (Y j) (step (n j)) := hY
  choose X hx hxy using hp
  exact h n X t Z hn hx
    (hv.displaced (step_zero.comp hn) (fun j => (hxy j).translate (t j))) hb hg

/-- The limit hypothesis on the unperturbed sequence gives an entire stable
class at every sufficiently large index. -/
theorem stable_tail (red : GapReduction) {C : ℕ → Set Config}
    (hd : ∀ k, ∀ X ∈ C k, X.HalfDensity) (hl : GapLimits C) :
    ∃ (k₀ : ℕ) (a₀ : ℝ), 0 < a₀ ∧ ∀ k ≥ k₀, ∀ X ∈ C k, ∀ Y : Config,
      X.Displaced Y (step k) → ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison Y a := by
  have hd' : ∀ k, ∀ Y ∈ perturb C k, Y.HalfDensity := by
    rintro k Y ⟨X, hx, hxy⟩
    exact hxy.halfDensity (hd k X hx)
  obtain ⟨k₀, a₀, ha₀, hop⟩ := red _ hd' hl.perturb
  exact ⟨k₀, a₀, ha₀, fun k hk X hx Y hxy => hop k hk Y ⟨X, hx, hxy⟩⟩

theorem Config.Vague.comp {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Config.Vague (X ∘ s) Z :=
  fun f hf hk => (hv f hf hk).comp hs

theorem Config.Vague.translate {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    (t : E4) : Config.Vague (fun i => (X i).translate t) (Z.translate t) := by
  intro f hf hk
  have ht : HasCompactSupport (fun x => f (x + t)) := by
    apply HasCompactSupport.intro (hk.isCompact.image (continuous_id.sub (continuous_const (y := t))))
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx ⟨x + t, h, add_sub_cancel_right _ _⟩
  exact hv (fun x => f (x + t)) (hf.comp (continuous_id.add continuous_const)) ht

/-- A translating sequence of periods gives a second specified vague limit. -/
theorem Config.Vague.limit_shift {X : ℕ → Config} {Z : Config} (hv : Config.Vague X Z)
    {p : ℕ → E4} {v : E4} (hp : Tendsto p atTop (𝓝 v))
    (h : ∀ k, IsPeriod (X k) (p k)) : Config.Vague X (Z.translate v) := by
  have he : Tendsto (fun n => dist (p n) v) atTop (𝓝 0) := by
    simpa using hp.dist (tendsto_const_nhds (x := v))
  apply (hv.translate v).displaced he
  intro n
  obtain ⟨e, he⟩ := h n
  refine ⟨e.symm, fun i => ?_⟩
  have hi := he (e.symm i)
  rw [e.apply_symm_apply] at hi
  change dist ((X n).pos i) ((X n).pos (e.symm i) + v) ≤ dist (p n) v
  rw [hi, dist_add_left]

/-- Translating a configuration preserves every period. -/
theorem IsPeriod.translate {X : Config} {v : E4}
    (hp : IsPeriod X v) (t : E4) : IsPeriod (X.translate t) v := by
  obtain ⟨e, he⟩ := hp
  refine ⟨e, ?_⟩
  intro i
  change X.pos (e i) + t = X.pos i + t + v
  rw [he i, add_right_comm (X.pos i) v t]

/-- The first M iterates of a sufficiently short nonzero period,
together with the initial occurrence, lie in the enlarged window
and have pairwise distinct positions. -/
private theorem period_window_lower_bound {X : Config} {r : ℝ} {t : E4}
    (M : ℕ) (hw : (X.window r).Nonempty) (hp : IsPeriod X t)
    (ht : t ≠ 0) (hsmall : (M : ℝ) * ‖t‖ < 1) :
    M + 1 ≤ (X.window (r + 1)).card := by
  classical
  obtain ⟨i, hi⟩ := hw
  obtain ⟨e, he⟩ := hp
  let f : ℕ → X.Site := fun n => (e : X.Site → X.Site)^[n] i

  have hpos (n : ℕ) : X.pos (f n) = X.pos i + (n : ℝ) • t := by
    induction n with
    | zero =>
      simp [f]
    | succ n ih =>
      have hnext : f (Nat.succ n) = e (f n) :=
        Function.iterate_succ_apply' (e : X.Site → X.Site) n i
      rw [hnext, he (f n), ih, Nat.cast_succ, add_smul, one_smul,
        add_assoc]

  have hnorm (n : ℕ) : ‖(n : ℝ) • t‖ = (n : ℝ) * ‖t‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]

  have hinj : Function.Injective f := by
    intro m n hmn
    have heq : X.pos (f m) = X.pos (f n) := congrArg X.pos hmn
    rw [hpos m, hpos n] at heq
    have hshift : (m : ℝ) • t = (n : ℝ) • t :=
      add_left_cancel heq
    have hmul : (m : ℝ) * ‖t‖ = (n : ℝ) * ‖t‖ := by
      rw [← hnorm m, ← hnorm n, hshift]
    have hcast : (m : ℝ) = (n : ℝ) :=
      mul_right_cancel₀ (norm_pos_iff.mpr ht).ne' hmul
    exact_mod_cast hcast

  have hsub : (Finset.range (M + 1)).image f ⊆ X.window (r + 1) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    have hnM : n ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hcast : (n : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hnM
    have hdist : ‖(n : ℝ) • t‖ < 1 := by
      rw [hnorm n]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right hcast (norm_nonneg t)) hsmall
    apply Config.mem_window.mpr
    rw [hpos n]
    calc
      ‖X.pos i + (n : ℝ) • t‖ ≤ ‖X.pos i‖ + ‖(n : ℝ) • t‖ :=
        norm_add_le (X.pos i) ((n : ℝ) • t)
      _ < r + 1 := add_lt_add (Config.mem_window.mp hi) hdist

  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective (Finset.range (M + 1)) hinj,
    Finset.card_range] at hcard
  exact hcard

/-- Under vague convergence, eventual occupancy of a fixed window
gives a uniform positive lower bound on all nonzero periods. -/
theorem uniform_period_separation {Y : ℕ → Config} {Z : Config} {r : ℝ}
    (h : Config.Vague Y Z)
    (hp : ∀ᶠ k in atTop, ((Y k).window r).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      ∀ t : E4, IsPeriod (Y k) t → t ≠ 0 → δ ≤ ‖t‖ := by
  obtain ⟨C, hC, hbound⟩ := vague_window_bound h (r + 1)
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hMpos : 0 < (M : ℝ) := hC.trans hM
  refine ⟨1 / (M : ℝ), div_pos zero_lt_one hMpos, ?_⟩
  filter_upwards [hp, hbound] with k hk hcount
  intro t hper ht
  refine le_of_not_gt ?_
  intro hlt
  have hsmall : (M : ℝ) * ‖t‖ < 1 := by
    rw [mul_comm (M : ℝ) ‖t‖]
    exact (lt_div_iff₀ hMpos).mp hlt
  have hcard : M + 1 ≤ ((Y k).window (r + 1)).card :=
    period_window_lower_bound (X := Y k) (r := r) (t := t)
      M hk hper ht hsmall
  have hlower : M ≤ ((Y k).window (r + 1)).card :=
    (Nat.le_succ M).trans hcard
  have hreal : (M : ℝ) ≤ (((Y k).window (r + 1)).card : ℝ) := by
    exact_mod_cast hlower
  exact (not_lt_of_ge hreal) (hcount.trans hM)

/-- Smooth radial compactly supported Schwartz function from a `ContDiffBump` on `ℝ`. -/
def radialBumpSchwartz (b : ContDiffBump (0 : ℝ)) : 𝓢(E4, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : E4 => ((b (‖ξ‖ ^ 2) : ℝ) : ℂ))
    (by
      rw [HasCompactSupport]
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) (Real.sqrt b.rOut))
        (isClosed_tsupport _) ?_
      refine closure_minimal (fun ξ hξ => ?_) Metric.isClosed_closedBall
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hξ
      have hlt : ‖ξ‖ ^ 2 < b.rOut := by
        by_contra hge; push Not at hge
        exact hξ (b.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖ξ‖)] using hge))
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt_of_sq_le hlt.le))
    (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (Function.hasTemperateGrowth_norm_sq E4).1))

/-- A cutoff vanishing outside an open ball has compact support contained
in the corresponding closed ball. -/
private theorem cutoff_support {F : Type} [Zero F] (f : E4 → F) (r : ℝ)
    (hz : ∀ x : E4, r ≤ ‖x‖ → f x = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ Metric.closedBall (0 : E4) r := by
  have hs : tsupport f ⊆ Metric.closedBall (0 : E4) r := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    change f x ≠ 0 at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hxr => hx (hz x hxr.le)
  refine ⟨?_, hs⟩
  rw [HasCompactSupport]
  exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E4) r)
    (isClosed_tsupport f) hs

/-- The unit gap forces the configuration to have at least one site. -/
theorem gap_site {X : Config} (h : X.UnitGap) : Nonempty X.Site := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := (1 / 4) ^ 2
      rOut := (1 / 2) ^ 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let f : 𝓢(E4, ℂ) := radialBumpSchwartz b
  have hf (x : E4) : f x = ((b (‖x‖ ^ 2) : ℝ) : ℂ) := rfl
  have hf0 : f 0 = 1 := by
    have hb0 : b 0 = 1 := by
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_self]
      exact b.rIn_pos.le
    simp [hf, hb0]
  have hz (x : E4) (hx : 1 / 2 ≤ ‖x‖) : f x = 0 := by
    rw [hf, Complex.ofReal_eq_zero]
    apply b.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg ‖x‖)]
    change (1 / 2 : ℝ) ^ 2 ≤ ‖x‖ ^ 2
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hx 2
  obtain ⟨hc, hs⟩ := cutoff_support (f : E4 → ℂ) (1 / 2) hz
  have hball : tsupport f ⊆ Metric.ball (0 : E4) 1 := by
    intro x hx
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp (hs hx))
        (by norm_num : (1 / 2 : ℝ) < 1))
  have hsum := h f hc hball
  by_contra hempty
  have hzero : (fun i : X.Site => (𝓕 f) (X.pos i)) =
      (fun _ : X.Site => (0 : ℂ)) := by
    funext i
    exact (hempty ⟨i⟩).elim
  rw [hzero, hf0, mul_one] at hsum
  have hbad : (1 / 2 : ℂ) = 0 := hsum.unique hasSum_zero
  norm_num at hbad

/-- A site of the vague limit ensures that a fixed bounded window is
eventually nonempty along the sequence. -/
theorem Config.Vague.eventually_site {Y : ℕ → Config} {Z : Config}
    (hv : Config.Vague Y Z) (hne : Nonempty Z.Site) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop, ((Y k).window r).Nonempty := by
  obtain ⟨i₀⟩ := hne
  let r : ℝ := ‖Z.pos i₀‖ + 1
  have hi : ‖Z.pos i₀‖ < r := lt_add_of_pos_right _ zero_lt_one
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg (Z.pos i₀)) hi
  let f : E4 → ℝ := fun x => max (r - ‖x‖) 0
  have hcont : Continuous f := by
    unfold f
    exact (continuous_const.sub continuous_norm).max continuous_const
  have hz (x : E4) (hx : r ≤ ‖x‖) : f x = 0 :=
    max_eq_right (sub_nonpos.mpr hx)
  have hc : HasCompactSupport f := (cutoff_support f r hz).1
  have hsum (W : Config) :
      (∑' i : W.Site, f (W.pos i)) = ∑ i ∈ W.window r, f (W.pos i) := by
    refine tsum_eq_sum fun i hi' => ?_
    apply hz
    exact le_of_not_gt fun hlt => hi' (Config.mem_window.mpr hlt)
  have hpos : 0 < ∑' i : Z.Site, f (Z.pos i) := by
    rw [hsum Z]
    refine Finset.sum_pos ?_ ⟨i₀, Config.mem_window.mpr hi⟩
    intro i himem
    have hlt : ‖Z.pos i‖ < r := Config.mem_window.mp himem
    exact lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_left (r - ‖Z.pos i‖) 0)
  have hev : ∀ᶠ k in atTop, 0 < ∑' i : (Y k).Site, f ((Y k).pos i) :=
    (hv f hcont hc).eventually (Ioi_mem_nhds hpos)
  refine ⟨r, hr, hev.mono ?_⟩
  intro k hk
  rw [hsum (Y k)] at hk
  apply Finset.ne_empty_iff_nonempty.mp
  intro he
  rw [he, Finset.sum_empty] at hk
  exact (lt_irrefl (0 : ℝ)) hk

private theorem separatingRadius (X : Config) (x : E4) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : X.Site, X.pos i ≠ x → r ≤ dist (X.pos i) x := by
  let s : Set X.Site := {i | ‖X.pos i‖ < ‖x‖ + 1 ∧ X.pos i ≠ x}
  have hs : s.Finite :=
    (X.finite (‖x‖ + 1)).subset fun _ hi => hi.1
  have hx : x ∈ (X.pos '' s)ᶜ := by
    rintro ⟨i, hi, hix⟩
    exact hi.2 hix
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp (hs.image X.pos).isClosed.isOpen_compl x hx
  refine ⟨min 1 r, lt_min zero_lt_one hr, ?_⟩
  intro i hix
  apply le_of_not_gt
  intro hd
  have hd₁ : dist (X.pos i) x < 1 :=
    lt_of_lt_of_le hd (min_le_left 1 r)
  have hdr : dist (X.pos i) x < r :=
    lt_of_lt_of_le hd (min_le_right 1 r)
  have hi : ‖X.pos i‖ < ‖x‖ + 1 := by
    calc
      ‖X.pos i‖ ≤ dist (X.pos i) x + ‖x‖ := by
        simpa only [dist_zero_right] using dist_triangle (X.pos i) x (0 : E4)
      _ < 1 + ‖x‖ := add_lt_add_of_lt_of_le hd₁ le_rfl
      _ = ‖x‖ + 1 := add_comm _ _
  have hb : X.pos i ∈ Metric.ball x r := Metric.mem_ball.mpr hdr
  exact (hball hb) ⟨i, ⟨hi, hix⟩, rfl⟩

/-- A continuous compactly supported tent of height one at its center. -/
private theorem compactTent (x : E4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ f : E4 → ℝ, Continuous f ∧ HasCompactSupport f ∧ f x = 1 ∧
      ∀ y : E4, δ ≤ dist y x → f y = 0 := by
  let f : E4 → ℝ := fun y => max (δ - dist y x) 0 / δ
  have hf : Continuous f := by
    have hd : Continuous (fun y : E4 => dist y x) :=
      continuous_id.dist continuous_const
    have hsub : Continuous (fun y : E4 => δ - dist y x) :=
      continuous_const.sub hd
    have hmax : Continuous (fun y : E4 => max (δ - dist y x) 0) :=
      hsub.max continuous_const
    exact hmax.div_const δ
  have hone : f x = 1 := by
    change max (δ - dist x x) 0 / δ = 1
    rw [dist_self, sub_zero, max_eq_left hδ.le, div_self hδ.ne']
  have hzero (y : E4) (hy : δ ≤ dist y x) : f y = 0 := by
    change max (δ - dist y x) 0 / δ = 0
    rw [max_eq_right (sub_nonpos.mpr hy), zero_div]
  have hs : Function.support f ⊆ Metric.closedBall x δ := by
    intro y hy
    change f y ≠ 0 at hy
    apply Metric.mem_closedBall.mpr
    exact le_of_not_gt fun hlt => hy (hzero y hlt.le)
  have hc : HasCompactSupport f := by
    have hK : IsCompact (Metric.closedBall x δ) :=
      isCompact_closedBall x δ
    change IsCompact (closure (Function.support f))
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal hs hK.isClosed)
  exact ⟨f, hf, hc, hone, hzero⟩

/-- Each position has only finitely many occurrences. -/
private theorem finiteSiteFiber (X : Config) (x : E4) :
    {i : X.Site | X.pos i = x}.Finite := by
  refine (X.finite (‖x‖ + 1)).subset ?_
  intro i hi
  change X.pos i = x at hi
  change ‖X.pos i‖ < ‖x‖ + 1
  rw [hi]
  exact lt_add_of_pos_right _ zero_lt_one

/-- A test equal to one on the fiber and zero elsewhere counts its occurrences. -/
private theorem testSumFiber (X : Config) (x : E4)
    [Fintype {i : X.Site // X.pos i = x}]
    (f : E4 → ℝ) (hone : f x = 1)
    (hzero : ∀ i : X.Site, X.pos i ≠ x → f (X.pos i) = 0) :
    (∑' i : X.Site, f (X.pos i)) =
      (Fintype.card {i : X.Site // X.pos i = x} : ℝ) := by
  let v : {i : X.Site // X.pos i = x} ↪ X.Site :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let s : Finset X.Site := Finset.univ.map v
  have hmem (i : X.Site) : i ∈ s ↔ X.pos i = x := by
    constructor
    · intro hi
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
      rw [← hj]
      exact j.property
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  calc
    (∑' i : X.Site, f (X.pos i)) = ∑ i ∈ s, f (X.pos i) := by
      apply tsum_eq_sum
      intro i hi
      exact hzero i fun hix => hi ((hmem i).mpr hix)
    _ = ∑ _i ∈ s, (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [(hmem i).mp hi, hone]
    _ = (Fintype.card {i : X.Site // X.pos i = x} : ℝ) := by
      simp [s]

theorem sameTestSums {X Y : Config}
    (h : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      (∑' i : X.Site, f (X.pos i)) = ∑' j : Y.Site, f (Y.pos j)) :
    ∃ e : X.Site ≃ Y.Site, ∀ i, Y.pos (e i) = X.pos i := by
  have hfiber (x : E4) :
      Nonempty ({i : X.Site // X.pos i = x} ≃
        {j : Y.Site // Y.pos j = x}) := by
    obtain ⟨r, hr, hX⟩ := separatingRadius X x
    obtain ⟨s, hs, hY⟩ := separatingRadius Y x
    obtain ⟨f, hf, hc, hone, hzero⟩ :=
      compactTent x (min r s) (lt_min hr hs)
    have hzeroX (i : X.Site) (hi : X.pos i ≠ x) :
        f (X.pos i) = 0 :=
      hzero (X.pos i) (le_trans (min_le_left r s) (hX i hi))
    have hzeroY (j : Y.Site) (hj : Y.pos j ≠ x) :
        f (Y.pos j) = 0 :=
      hzero (Y.pos j) (le_trans (min_le_right r s) (hY j hj))
    let _ : Fintype {i : X.Site // X.pos i = x} :=
      (finiteSiteFiber X x).fintype
    let _ : Fintype {j : Y.Site // Y.pos j = x} :=
      (finiteSiteFiber Y x).fintype
    have ht := h f hf hc
    rw [testSumFiber X x f hone hzeroX,
      testSumFiber Y x f hone hzeroY] at ht
    have hcard : Fintype.card {i : X.Site // X.pos i = x} =
        Fintype.card {j : Y.Site // Y.pos j = x} := by
      exact_mod_cast ht
    exact ⟨Fintype.equivOfCardEq hcard⟩
  let e (x : E4) :
      {i : X.Site // X.pos i = x} ≃ {j : Y.Site // Y.pos j = x} :=
    Classical.choice (hfiber x)
  refine ⟨(Equiv.sigmaFiberEquiv X.pos).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv Y.pos)), ?_⟩
  intro i
  exact (e (X.pos i) ⟨i, rfl⟩).property

theorem period_of_limits (X : ℕ → Config) (Z : Config) (v : E4)
    (h : Config.Vague X Z) (h' : Config.Vague X (Z.translate v)) :
    IsPeriod Z v := by
  obtain ⟨e, he⟩ := sameTestSums (X := Z.translate v) (Y := Z)
    (fun f hf hk => tendsto_nhds_unique (h' f hf hk) (h f hf hk))
  exact ⟨e, he⟩



end FourierGaps
