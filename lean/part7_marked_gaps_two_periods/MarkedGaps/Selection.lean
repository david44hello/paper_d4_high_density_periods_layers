-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Topology.UrysohnsLemma
public import MarkedGaps.Fields
public import MarkedGaps.SquareExample

/-!
# Selecting translates by averaging over integer squares

Version 1.00. Bound the average local error by the error on one expanding disk,
then select a common translate for each finite initial segment of observations.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.Selection

open Filter SquareExample
open scoped Topology

variable {X : Marked} {ε : ℕ → ℝ} {R : ℝ} {q : Fields.Observation}

/-- Integer translation parameters in the closed square of half-side `N`. -/
def box (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

theorem card_box (N : ℕ) : (box N).card = (2 * N + 1)^2 := by
  have h : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  rw [box, Finset.card_product, h, sq]

theorem box_nonempty (N : ℕ) : (box N).Nonempty := by
  rw [← Finset.card_pos, card_box]
  positivity

theorem card_box_pos (N : ℕ) : 0 < ((box N).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr (box_nonempty N))

/-- The box size depends only on the window parameter. -/
def scale (e : ℝ) : ℕ := ⌊1 / (32 * e)⌋₊

theorem scale_bounds {e : ℝ} (he : 0 < e) :
    (scale e : ℝ) ≤ 1 / (32 * e) ∧ 1 / (32 * e) < (scale e : ℝ) + 1 := by
  unfold scale
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

theorem tendsto_scale (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => scale (ε n)) atTop atTop := by
  have h : Tendsto (fun n => 32 * ε n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n => ?_)⟩
    · simpa using he.const_mul 32
    · exact mul_pos (by norm_num) (hp n)
  simpa only [scale, one_div, Function.comp_def] using
    tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp h)

/-- Normalized counting average over the square of integer shifts. -/
def average (N : ℕ) (f : Plane → ℝ) : ℝ :=
  (∑ z ∈ box N, f (site z)) / (box N).card

theorem average_const (N : ℕ) (c : ℝ) : average N (fun _ => c) = c := by
  rw [average, Finset.sum_const, nsmul_eq_mul, div_eq_iff (card_box_pos N).ne', mul_comm]

theorem average_mono (N : ℕ) {f g : Plane → ℝ} (h : ∀ t, f t ≤ g t) :
    average N f ≤ average N g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h (site z)) (card_box_pos N).le

theorem average_nonneg (N : ℕ) {f : Plane → ℝ} (hf : ∀ t, 0 ≤ f t) :
    0 ≤ average N f :=
  (average_const N 0).symm.trans_le (average_mono N hf)

theorem exists_lt_of_average_lt {N : ℕ} {f : Plane → ℝ} {b : ℝ}
    (h : average N f < b) : ∃ z ∈ box N, f (site z) < b := by
  apply Finset.exists_lt_of_sum_lt
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact (div_lt_iff₀ (card_box_pos N)).mp h

theorem average_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → Plane → ℝ) :
    average N (fun t => ∑ j ∈ s, f j t) = ∑ j ∈ s, average N (f j) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

section Counting

variable {N : ℕ} {e : ℝ}

/-- The central row and column give a lower bound even at scale zero. -/
theorem card_box_lower (he : 0 < e) :
    (1 / (32 * e))^2 ≤ ((box (scale e)).card : ℝ) := by
  have h : 1 / (32 * e) ≤ 2 * (scale e : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) (scale e), (scale_bounds he).2]
  rw [card_box]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h 2

theorem inv_card_le (he : 0 < e) :
    ((box (scale e)).card : ℝ)⁻¹ ≤ 1024 * e^2 := by
  calc
    _ ≤ ((1 / (32 * e))^2)⁻¹ := inv_anti₀ (by positivity) (card_box_lower he)
    _ = 1024 * e^2 := by
      rw [one_div, ← inv_pow, inv_inv]
      ring

theorem norm_site_le {z : ℤ × ℤ} (hz : z ∈ box N) : ‖site z‖ ≤ 2 * (N : ℝ) := by
  have bound (m : ℤ) (hm : m ∈ Finset.Icc (-(N : ℤ)) N) : (m : ℝ)^2 ≤ (N : ℝ)^2 := by
    have ha : |(m : ℝ)| ≤ (N : ℝ) := by
      apply abs_le.mpr
      exact_mod_cast Finset.mem_Icc.mp hm
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (z.1 : ℝ)^2 + (z.2 : ℝ)^2 ≤ (2 * (N : ℝ))^2
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hz
  nlinarith only [bound _ h₁, bound _ h₂, sq_nonneg (N : ℝ)]

theorem norm_site_scale (he : 0 < e) {z : ℤ × ℤ} (hz : z ∈ box (scale e)) :
    ‖site z‖ ≤ 1 / (16 * e) := by
  calc
    _ ≤ 2 * (scale e : ℝ) := norm_site_le hz
    _ ≤ 2 * (1 / (32 * e)) := mul_le_mul_of_nonneg_left (scale_bounds he).1 (by norm_num)
    _ = _ := by ring

theorem norm_site_lt_window (he : 0 < e) {z : ℤ × ℤ} (hz : z ∈ box (scale e)) :
    ‖site z‖ < 1 / (8 * e) :=
  (norm_site_scale he hz).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))

/-- Record translated occurrences with their original index type. -/
abbrev localSites (X : Marked) (R : ℝ) (t : Plane) : Finset X.Site :=
  ((X.translate t).finite R).toFinset

theorem mem_localSites (X : Marked) (R : ℝ) (t : Plane) (i : X.Site) :
    i ∈ localSites X R t ↔ ‖X.pos i + t‖ < R :=
  ((X.translate t).finite R).mem_toFinset

/-- A shifted open disk fits inside the window once its radius fits in
half the window. The strict inequality comes from the open disk. -/
theorem subset_window (he : 0 < e) (hR : R ≤ 1 / (16 * e))
    {z : ℤ × ℤ} (hz : z ∈ box (scale e)) :
    localSites X R (site z) ⊆ Fields.window X e := by
  intro i hi
  have hi' := (mem_localSites X R (site z) i).mp hi
  apply (X.finite _).mem_toFinset.mpr
  change ‖X.pos i‖ < 1 / (8 * e)
  calc
    _ ≤ ‖X.pos i + site z‖ + ‖site z‖ := by
      simpa using norm_sub_le (X.pos i + site z) (site z)
    _ < 1 / (16 * e) + 1 / (16 * e) :=
      add_lt_add_of_lt_of_le (hi'.trans_le hR) (norm_site_scale he hz)
    _ = _ := by ring

theorem eventually_radius (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hR : 0 < R) : ∀ᶠ n in atTop, R ≤ 1 / (16 * ε n) := by
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < 1 / (16 * R) by positivity))]
    with n hn
  rw [le_div_iff₀ (mul_pos (by norm_num) (hp n))]
  linarith only [(lt_div_iff₀ (by positivity : 0 < 16 * R)).mp hn]

/-- A uniform bound on the number of integer shifts seeing one occurrence. -/
def multiplicityBound (R : ℝ) : ℕ := (2 * ⌈R⌉₊ + 3)^2

/-- In each coordinate the difference of any two admissible shifts is
bounded by the diameter of the disk. Taking the two coordinate minima
separately gives a containing integer rectangle. -/
theorem card_centers_le (x : Plane) (R : ℝ) (s : Finset (ℤ × ℤ))
    (hs : ∀ k ∈ s, ‖x + site k‖ < R) :
    s.card ≤ (2 * ⌈R⌉₊ + 3)^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have bounds (k : ℤ × ℤ) (hk : k ∈ s) (j : Fin 2) :
      |x j + site k j| < R := by
    simpa only [PiLp.add_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x + site k) j).trans_lt (hs k hk)
  have diff (k l : ℤ × ℤ) (hk : k ∈ s) (hl : l ∈ s) (j : Fin 2) :
      site k j - site l j ≤ 2 * (⌈R⌉₊ : ℝ) := by
    linarith only [(abs_lt.mp (bounds k hk j)).2,
      (abs_lt.mp (bounds l hl j)).1, Nat.le_ceil R]
  have upper (a b : ℤ) (h : (a : ℝ) - (b : ℝ) ≤ 2 * (⌈R⌉₊ : ℝ)) :
      a ≤ b + 2 * (⌈R⌉₊ : ℤ) := by
    have h' : (a : ℝ) ≤ (b : ℝ) + 2 * (⌈R⌉₊ : ℝ) := by
      linarith only [h]
    exact_mod_cast h'
  obtain ⟨u, hu, hmin₁⟩ :=
    Finset.exists_min_image s (fun k => k.1) hne
  obtain ⟨v, hv, hmin₂⟩ :=
    Finset.exists_min_image s (fun k => k.2) hne
  let J (m : ℤ) := Finset.Icc m (m + 2 * (⌈R⌉₊ : ℤ))
  have hcard (m : ℤ) : (J m).card ≤ 2 * ⌈R⌉₊ + 3 := by
    simp only [J, Int.card_Icc]
    omega
  have hsub : s ⊆ J u.1 ×ˢ J v.2 := by
    intro k hk
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_Icc.mpr
        ⟨hmin₁ k hk, upper k.1 u.1 (diff k u hk hu 0)⟩
    · exact Finset.mem_Icc.mpr
        ⟨hmin₂ k hk, upper k.2 v.2 (diff k v hk hv 1)⟩
  calc
    s.card ≤ (J u.1 ×ˢ J v.2).card := Finset.card_le_card hsub
    _ ≤ (2 * ⌈R⌉₊ + 3)^2 := by
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul (hcard _) (hcard _)

theorem multiplicity_le (x : Plane) (R : ℝ) (s : Finset (ℤ × ℤ)) :
    (s.filter (fun z => ‖x + site z‖ < R)).card ≤ multiplicityBound R :=
  card_centers_le x R _ (fun _ hz => (Finset.mem_filter.mp hz).2)

/-- Count incidences between occurrences and integer shifts in either order.
The site type is unchanged under translation, so coincident sites contribute
separately on both sides. -/
theorem double_count (s : Finset (ℤ × ℤ)) (w : Finset X.Site)
    (hw : ∀ z ∈ s, localSites X R (site z) ⊆ w) (a : X.Site → ℝ) :
    (∑ z ∈ s, ∑ i ∈ localSites X R (site z), a i) =
      ∑ i ∈ w, ((s.filter fun z => ‖X.pos i + site z‖ < R).card : ℝ) * a i := by
  calc
    _ = ∑ z ∈ s, ∑ i ∈ w, if ‖X.pos i + site z‖ < R then a i else 0 := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [← Finset.sum_filter]
      have hfilter : localSites X R (site z) = w.filter (fun i => ‖X.pos i + site z‖ < R) := by
        ext i
        rw [Finset.mem_filter, ← mem_localSites]
        exact ⟨fun hi => ⟨hw z hz hi, hi⟩, And.right⟩
      rw [hfilter]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem sum_local_le (he : 0 < e) (hR : R ≤ 1 / (16 * e))
    (a : X.Site → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ z ∈ box (scale e), ∑ i ∈ localSites X R (site z), a i) ≤
      (multiplicityBound R : ℝ) * ∑ i ∈ Fields.window X e, a i := by
  rw [double_count _ _ (fun _ hz => subset_window he hR hz) a, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (multiplicity_le _ _ _)) (ha i)

theorem average_le (he : 0 < e) (hR : R ≤ 1 / (16 * e))
    (a : X.Site → ℝ) (ha : ∀ i, 0 ≤ a i) :
    average (scale e) (fun t => ∑ i ∈ ((X.translate t).finite R).toFinset, a i) ≤
      (1024 * (multiplicityBound R : ℝ)) * (e^2 * ∑ i ∈ Fields.window X e, a i) := by
  rw [average, div_eq_mul_inv]
  have hs : 0 ≤ ∑ i ∈ Fields.window X e, a i := Finset.sum_nonneg fun i _ => ha i
  refine (mul_le_mul (sum_local_le he hR a ha) (inv_card_le he) (by positivity)
    (by positivity)).trans_eq ?_
  ring

end Counting

/-- For each fixed radius, the normalized sum of local sums over the
integer shifts tends to zero. Neither the shifts nor the normalization
depend on the marked configuration. -/
theorem tendsto_average (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hR : 0 < R) (a : X.Site → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hv : Tendsto (fun n => (ε n)^2 * ∑ i ∈ Fields.window X (ε n), a i) atTop (𝓝 0)) :
    Tendsto (fun n => average (scale (ε n)) (fun t =>
      ∑ i ∈ ((X.translate t).finite R).toFinset, a i)) atTop (𝓝 0) := by
  have hlim := hv.const_mul (1024 * (multiplicityBound R : ℝ))
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n =>
    average_nonneg _ (fun _ => Finset.sum_nonneg fun i _ => ha i)) ?_ hlim
  filter_upwards [eventually_radius hp he hR] with n hn
  exact average_le (hp n) hn a ha

/-- The sum of squared errors over occurrences in a fixed open disk. -/
def localError (q : Fields.Observation) (R : ℝ) (X : Marked) : ℝ :=
  ∑ i ∈ (X.finite R).toFinset, ‖Fields.error X q i‖^2

theorem localError_nonneg (q : Fields.Observation) (R : ℝ) (X : Marked) :
    0 ≤ localError q R X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem error_translate (X : Marked) (t : Plane) (q : Fields.Observation) (i : X.Site) :
    Fields.error (X.translate t) q i = Fields.error X q i := by
  simp only [Fields.error, Fields.value, Marked.translate, add_sub_add_right_eq_sub]

theorem localError_translate (q : Fields.Observation) (R : ℝ) (X : Marked) (t : Plane) :
    localError q R (X.translate t) =
      ∑ i ∈ ((X.translate t).finite R).toFinset, ‖Fields.error X q i‖^2 := by
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun c : ℂ => ‖c‖^2) (error_translate X t q i)

/-- A vanishing mean-square error gives a vanishing box average of the
same local observable evaluated on translated configurations. -/
theorem tendsto_average_error (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hR : 0 < R) (hv : Fields.Vanishes X ε q) :
    Tendsto (fun n => average (scale (ε n)) (fun t => localError q R (X.translate t)))
      atTop (𝓝 0) := by
  simp_rw [localError_translate]
  exact tendsto_average hp he hR (fun i => ‖Fields.error X q i‖^2)
    (fun _ => sq_nonneg _) hv

theorem sq_error_le_localError {t : Plane} {i : X.Site} (hi : ‖X.pos i + t‖ < R) :
    ‖Fields.error X q i‖^2 ≤ localError q R (X.translate t) := by
  rw [localError_translate]
  exact Finset.single_le_sum (f := fun j : X.Site => ‖Fields.error X q j‖^2)
    (fun _ _ => sq_nonneg _) (((X.translate t).finite R).mem_toFinset.mpr hi)

/-- A countable collection of scalar tests suffices for agreement everywhere. -/
theorem matches_iff_localError_eq_zero :
    Fields.Matches X q ↔ ∀ n : ℕ, localError q (n + 1) X = 0 := by
  constructor
  · intro h n
    simp [localError, show ∀ i, Fields.error X q i = 0 from h]
  · intro h i
    obtain ⟨n, hn⟩ := exists_nat_gt ‖X.pos i‖
    have hi : i ∈ (X.finite (n + 1)).toFinset :=
      (X.finite _).mem_toFinset.mpr (hn.trans_le (le_add_of_nonneg_right zero_le_one))
    have hz : ‖Fields.error X q i‖^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => ‖Fields.error X q j‖^2)
        (fun _ _ => sq_nonneg _)).mp (h n) i hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- At a fixed radius, a finite family with vanishing averages has a common
good shift in every sufficiently large box of the specified sequence. -/
theorem eventually_good_center {N : ℕ → ℕ} (Q : ℕ → Fields.Observation)
    (s : Finset ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hv : ∀ j ∈ s, Tendsto (fun n =>
      average (N n) (fun t => localError (Q j) R (X.translate t))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ z ∈ box (N n), ∀ j ∈ s, ∀ i : X.Site,
      ‖X.pos i + site z‖ < R → ‖Fields.error X (Q j) i‖ < δ := by
  let F (j : ℕ) (t : Plane) := localError (Q j) R (X.translate t)
  have hsum : Tendsto (fun n => ∑ j ∈ s, average (N n) (F j)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s hv
  filter_upwards [hsum.eventually (gt_mem_nhds (sq_pos_of_pos hδ))] with n hn
  have havg : average (N n) (fun t => ∑ j ∈ s, F j t) < δ^2 := by
    rw [average_sum]
    exact hn
  obtain ⟨z, hz, hgood⟩ := exists_lt_of_average_lt havg
  refine ⟨z, hz, fun j hj i hi => ?_⟩
  have hle : F j (site z) ≤ ∑ l ∈ s, F l (site z) :=
    Finset.single_le_sum (f := fun l => F l (site z))
      (fun _ _ => localError_nonneg _ _ _) hj
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    ((sq_error_le_localError hi).trans_lt (hle.trans_lt hgood))

/-- Diagonal choice from any common sequence of averaging boxes. The chosen
indices increase strictly, and each integer shift controls every earlier test. -/
theorem select_centers {N : ℕ → ℕ} (Q : ℕ → Fields.Observation)
    (hv : ∀ j, ∀ R : ℝ, 0 < R → Tendsto (fun n =>
      average (N n) (fun t => localError (Q j) R (X.translate t))) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (z : ℕ → ℤ × ℤ), StrictMono φ ∧ ∀ k, z k ∈ box (N (φ k)) ∧
      ∀ j ≤ k, ∀ i : X.Site, ‖X.pos i + site (z k)‖ < (k : ℝ) + 1 →
        ‖Fields.error X (Q j) i‖ < 1 / ((k : ℝ) + 1) := by
  have h (k : ℕ) := eventually_good_center (N := N) Q (Finset.range (k + 1))
    (show 0 < 1 / ((k : ℝ) + 1) by positivity)
    (fun j _ => hv j (k + 1) (by positivity))
  obtain ⟨φ, hφ, hz⟩ := extraction_forall_of_eventually h
  choose z hzmem hzgood using hz
  exact ⟨φ, z, hφ, fun k => ⟨hzmem k, fun j hj =>
    hzgood k j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩⟩

private theorem eventually_small {t : ℕ → Plane} {Q : ℕ → Fields.Observation}
    (h : ∀ k, ∀ j ≤ k, ∀ i : X.Site, ‖X.pos i + t k‖ < (k : ℝ) + 1 →
        ‖Fields.error X (Q j) i‖ < 1 / ((k : ℝ) + 1))
    (j : ℕ) (R δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i : X.Site, ‖X.pos i + t n‖ < R → ‖Fields.error X (Q j) i‖ < δ := by
  have hR : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)
  filter_upwards [eventually_ge_atTop j, hR,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hj hn he
  have hn' : R ≤ (n : ℝ) + 1 := hn.trans (le_add_of_nonneg_right zero_le_one)
  exact fun i hi => (h n j hj i (hi.trans_le hn')).trans he

/-- One sequence of translates makes the errors of countably many observations
converge to zero uniformly on the occurrences in each bounded disk. -/
theorem exists_translations (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (Q : ℕ → Fields.Observation) (hv : ∀ j, Fields.Vanishes X ε (Q j)) :
    ∃ t : ℕ → Plane, ∀ j, ∀ R δ : ℝ, 0 < R → 0 < δ →
      ∀ᶠ n in atTop, ∀ i : X.Site, ‖X.pos i + t n‖ < R → ‖Fields.error X (Q j) i‖ < δ := by
  obtain ⟨_, z, _, hz⟩ := select_centers (N := fun n => scale (ε n)) Q
    (fun j _ hR => tendsto_average_error hp he hR (hv j))
  exact ⟨fun k => site (z k), fun j R δ _ hδ =>
    eventually_small (t := fun k => site (z k)) (fun k => (hz k).2) j R δ hδ⟩

end MarkedGaps.Selection
