-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic
public import MarkedGaps.LimitTools
public import MarkedGaps.D4Sites

/-!
# Rigidity from a rigid limit of translates

Version 1.10. Part VII uses Theorem 2 of *One regular ball forces global rigidity
at a Fourier gap in four dimensions*. We extract the neighbor test and the
proof of `rigid_window` from that work. Only the one-ball implication at some
positive tolerance and radius is assumed in `rigid_of_vague_translate`.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.BallPassage

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Real
open scoped Topology Classical

theorem RegularAt.mono {X : Config} {i : X.Site} {e e' : ℝ}
    (h : RegularAt X e i) (he : e ≤ e') : RegularAt X e' i := by
  obtain ⟨hmin, F, hc, hi, hmax⟩ := h
  exact ⟨fun j hj => (sub_le_sub_left he 2).trans (hmin j hj), F, hc, hi,
    fun j hj => (hmax j hj).trans (by linarith)⟩

theorem RegularAt.translate_iff (X : Config) (t : E4) (e : ℝ) (i : X.Site) :
    RegularAt (X.translate t) e i ↔ RegularAt X e i := by
  simp only [RegularAt, Config.translate, dist_add_right]
  rfl

theorem Window.translate_iff (X : Config) (t : E4) (e r : ℝ) (x : E4) :
    Window (X.translate t) e r (x + t) ↔ Window X e r x := by
  unfold Window
  change (∀ i : X.Site, dist (X.pos i + t) (x + t) < r →
    RegularAt (X.translate t) e i) ↔ _
  simp only [dist_add_right, RegularAt.translate_iff]

/-! ## The first shell (Defs, Witnesses, LatticeD4 and RigidShell)

Only membership and cardinality of the first shell are needed. The lower
distance bound follows from parity for arbitrary lattice differences.
-/

/-- Even-sum integer vectors in the box `[-B, B]⁴`. -/
private def d4IntBox (B : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    fun z => (∑ i : Fin 4, z i) % 2 = 0

/-- The finite shell `{v ∈ D₄ : |v|² = 2m}` as a `Finset E4`. -/
private def d4Shell (m : ℕ) : Finset E4 :=
  ((d4IntBox m).filter fun z => ∑ i : Fin 4, z i ^ 2 = (2 * m : ℤ)).image intVec

/-- `intVec` is injective. -/
private theorem intVec_injective : Function.Injective intVec := by
  intro a b h
  ext i
  have hi := congrFun (congrArg WithLp.ofLp h) i
  simp only [intVec, WithLp.ofLp_toLp] at hi
  exact_mod_cast hi

/-- `d4Shell 1` has exactly 24 elements (the `D₄` roots). -/
private theorem card_d4Shell_one : (d4Shell 1).card = 24 := by
  rw [d4Shell, Finset.card_image_of_injective _ intVec_injective]
  decide

private theorem first_shell_spec {v : E4} (h : v ∈ d4Shell 1) :
    v ∈ D4 ∧ ‖v‖ ^ 2 = 2 := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hb, hsq⟩ := Finset.mem_filter.mp hz
  refine ⟨⟨z, fun _ => rfl, Int.even_iff.mpr (Finset.mem_filter.mp hb).2⟩, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hcast : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = (2 : ℝ) := by exact_mod_cast hsq
  simpa [intVec, Real.norm_eq_abs, sq_abs] using hcast

/-- Every vector of `D₄` has even integer squared norm `2m`. -/
private theorem d4_norm_sq_even (v : E4) (hv : v ∈ D4) : ∃ m : ℕ, ‖v‖ ^ 2 = 2 * (m : ℝ) := by
  rcases hv with ⟨z, hz, ⟨k, hk⟩⟩
  have hpar : ∀ a : ℤ, Even (a ^ 2 - a) := fun a => by
    rcases Int.even_or_odd a with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨2 * q ^ 2 - q, by ring⟩
    · exact ⟨2 * q ^ 2 + q, by ring⟩
  have hdiff : Even (∑ i : Fin 4, (z i ^ 2 - z i)) :=
    Finset.even_sum _ fun i _ => hpar (z i)
  rw [Finset.sum_sub_distrib] at hdiff
  have hev : Even (∑ i : Fin 4, z i ^ 2) := by
    simpa only [sub_add_cancel] using hdiff.add (show Even (∑ i : Fin 4, z i) from ⟨k, hk⟩)
  rcases hev with ⟨m, hm⟩
  have hnn : 0 ≤ ∑ i : Fin 4, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm0 : 0 ≤ m := by omega
  refine ⟨m.toNat, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hcast : ((∑ i : Fin 4, z i ^ 2 : ℤ) : ℝ) = 2 * (m.toNat : ℝ) := by
    have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    have : ∑ i : Fin 4, z i ^ 2 = 2 * (m.toNat : ℤ) := by omega
    exact_mod_cast this
  simpa [hz, Real.norm_eq_abs, sq_abs] using hcast

/-- The images of the 24 roots supply the required neighbors at every site. -/
theorem rigid_regular {X : Config} (hr : X.Rigid) : ∀ i, RegularAt X 0 i := by
  obtain ⟨g, e, hpos⟩ := hr
  intro i
  let d : X.Site → E4 := fun j => (e i : E4) - (e j : E4)
  have hd (j : X.Site) : dist (X.pos i) (X.pos j) = ‖d j‖ := by
    rw [hpos i, hpos j, g.dist_eq, dist_eq_norm]
  constructor
  · intro j hji
    have hne : d j ≠ 0 := by
      change (e i : E4) - (e j : E4) ≠ 0
      apply sub_ne_zero.mpr
      intro h
      exact hji (e.injective (Subtype.ext h.symm))
    have hmem : d j ∈ D4 := D4Sites.d4_sub_mem (e i).property (e j).property
    obtain ⟨m, hm⟩ := d4_norm_sq_even (d j) hmem
    have hp : (0 : ℝ) < (m : ℝ) := by
      linarith only [hm, pow_pos (norm_pos_iff.mpr hne) 2]
    have hm1 : 1 ≤ m :=
      Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hp.ne')
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    rw [sub_zero, hd j, hm]
    linarith only [hm1']
  · let φ : ↥(d4Shell 1) → X.Site := fun r =>
      e.symm ⟨(e i : E4) - r.val,
        D4Sites.d4_sub_mem (e i).property (first_shell_spec r.property).1⟩
    have hφ (r : ↥(d4Shell 1)) : d (φ r) = r.val := by
      simp only [d, φ, Equiv.apply_symm_apply, sub_sub_cancel]
    have hinj : Function.Injective φ := by
      intro r s hrs
      apply Subtype.ext
      exact (hφ r).symm.trans ((congrArg d hrs).trans (hφ s))
    let F : Finset X.Site := (d4Shell 1).attach.image φ
    have hF (j : X.Site) (hj : j ∈ F) :
        dist (X.pos i) (X.pos j) ^ 2 = 2 := by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
      rw [hd, hφ]
      exact (first_shell_spec r.property).2
    refine ⟨F, ?_, ?_, ?_⟩
    · unfold F
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, card_d4Shell_one]
    · intro hi
      have h := hF i hi
      norm_num [dist_self] at h
    · intro j hj
      simpa only [add_zero] using (hF j hj).le

/-! ## Matching occurrences in enlarged windows (WindowMatch) -/

private theorem window_norm_le (x y : E4) :
    ‖x‖ ≤ dist x y + ‖y‖ := by
  simpa only [dist_zero_right] using dist_triangle x y (0 : E4)

/-- A continuous cutoff counts every occurrence in the inner closed ball
and is bounded above by the number of occurrences in the outer open ball. -/
private theorem window_cutoff (p : E4) (a b : ℝ) (hab : a < b) :
    ∃ f : E4 → ℝ, Continuous f ∧ HasCompactSupport f ∧
      (∀ (W : Config) (s : Finset W.Site),
        (∀ i ∈ s, dist (W.pos i) p ≤ a) →
          (s.card : ℝ) ≤ ∑' i : W.Site, f (W.pos i)) ∧
      (∀ (W : Config) (s : Finset W.Site),
        (∀ i, dist (W.pos i) p < b → i ∈ s) →
          (∑' i : W.Site, f (W.pos i)) ≤ (s.card : ℝ)) := by
  let f : E4 → ℝ := fun x => max 0 (min 1 ((b - dist x p) / (b - a)))
  have hd : 0 < b - a := sub_pos.mpr hab
  have hf : Continuous f := by
    have hc : Continuous (fun x : E4 => dist x p) :=
      continuous_id.dist continuous_const
    unfold f
    exact continuous_const.max
      (continuous_const.min ((continuous_const.sub hc).div_const (b - a)))
  have hf0 (x : E4) (hx : b ≤ dist x p) : f x = 0 := by
    have h : (b - dist x p) / (b - a) ≤ 0 := by
      apply (div_le_iff₀ hd).mpr
      rw [zero_mul]
      exact sub_nonpos.mpr hx
    unfold f
    exact max_eq_left
      ((min_le_right (1 : ℝ) ((b - dist x p) / (b - a))).trans h)
  have hf1 (x : E4) (hx : dist x p ≤ a) : f x = 1 := by
    have h : (1 : ℝ) ≤ (b - dist x p) / (b - a) := by
      apply (le_div_iff₀ hd).mpr
      linarith only [hx]
    unfold f
    rw [min_eq_left h, max_eq_right zero_le_one]
  have hfn (x : E4) : 0 ≤ f x :=
    le_max_left 0 (min 1 ((b - dist x p) / (b - a)))
  have hfu (x : E4) : f x ≤ 1 :=
    max_le zero_le_one (min_le_left (1 : ℝ) ((b - dist x p) / (b - a)))
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall p b) ?_
    intro x hx
    rw [Metric.mem_closedBall] at hx
    exact hf0 x (lt_of_not_ge hx).le
  have hsum (W : Config) (s : Finset W.Site)
      (hs : ∀ i, dist (W.pos i) p < b → i ∈ s) :
      (∑' i : W.Site, f (W.pos i)) = ∑ i ∈ s, f (W.pos i) := by
    refine tsum_eq_sum ?_
    intro i hi
    exact hf0 (W.pos i) (le_of_not_gt fun h => hi (hs i h))
  refine ⟨f, hf, hfc, ?_, ?_⟩
  · intro W s hs
    have hw (i : W.Site) (hi : dist (W.pos i) p < b) :
        i ∈ W.window (b + ‖p‖) := by
      apply Config.mem_window.mpr
      linarith only [window_norm_le (W.pos i) p, hi]
    have hsub : s ⊆ W.window (b + ‖p‖) := by
      intro i hi
      exact hw i ((hs i hi).trans_lt hab)
    rw [hsum W (W.window (b + ‖p‖)) hw]
    calc
      (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ i ∈ s, f (W.pos i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact (hf1 (W.pos i) (hs i hi)).symm
      _ ≤ ∑ i ∈ W.window (b + ‖p‖), f (W.pos i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro i _ _
        exact hfn (W.pos i)
  · intro W s hs
    rw [hsum W s hs]
    calc
      (∑ i ∈ s, f (W.pos i)) ≤ ∑ _i ∈ s, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact hfu (W.pos i)
      _ = (s.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem window_nat_le {m n : ℕ}
    (h : (m : ℝ) < (n : ℝ) + 1) : m ≤ n := by
  have hnat : m < n + 1 := by
    exact_mod_cast h
  exact Nat.le_of_lt_succ hnat

/-- The radial cutoff bounds the total population of the smaller window. -/
private theorem window_card_upper {X : ℕ → Config} {Y : Config}
    (h : Config.Vague X Y) (S : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ((X n).window (S - r)).card ≤ (Y.window S).card := by
  obtain ⟨f, hf, hfc, hlo, hup⟩ :=
    window_cutoff (0 : E4) (S - r) S (sub_lt_self S hr)
  have hY : (∑' i : Y.Site, f (Y.pos i)) ≤ ((Y.window S).card : ℝ) := by
    apply hup Y (Y.window S)
    intro i hi
    rw [dist_zero_right] at hi
    exact Config.mem_window.mpr hi
  have hev : ∀ᶠ n in atTop,
      (∑' j : (X n).Site, f ((X n).pos j)) < ((Y.window S).card : ℝ) + 1 :=
    (h f hf hfc).eventually_lt tendsto_const_nhds
      (lt_add_of_le_of_pos hY zero_lt_one)
  filter_upwards [hev] with n hn
  have hX : (((X n).window (S - r)).card : ℝ) ≤
      ∑' j : (X n).Site, f ((X n).pos j) := by
    apply hlo (X n) ((X n).window (S - r))
    intro j hj
    rw [dist_zero_right]
    exact (Config.mem_window.mp hj).le
  exact window_nat_le (hX.trans_lt hn)

/-- A tent centered at a limit position detects its full multiplicity. -/
private theorem window_card_near {X : ℕ → Config} {Y : Config}
    (h : Config.Vague X Y) (S : ℝ) {r : ℝ} (hr : 0 < r)
    (p : E4) (hp : ‖p‖ + r ≤ S - r) :
    ∀ᶠ n in atTop,
      ((Y.window S).filter (fun i => Y.pos i = p)).card ≤
        (((X n).window (S - r)).filter
          (fun j => dist ((X n).pos j) p < r)).card := by
  obtain ⟨f, hf, hfc, hlo, hup⟩ := window_cutoff p 0 r hr
  let s := (Y.window S).filter (fun i => Y.pos i = p)
  have hY : (s.card : ℝ) ≤ ∑' i : Y.Site, f (Y.pos i) := by
    apply hlo Y s
    intro i hi
    have heq : Y.pos i = p := (Finset.mem_filter.mp hi).2
    exact le_of_eq (by rw [heq, dist_self])
  have hev : ∀ᶠ n in atTop, (s.card : ℝ) <
      (∑' j : (X n).Site, f ((X n).pos j)) + 1 :=
    tendsto_const_nhds.eventually_lt ((h f hf hfc).add_const 1)
      (lt_add_of_le_of_pos hY zero_lt_one)
  filter_upwards [hev] with n hn
  let t := ((X n).window (S - r)).filter
    (fun j => dist ((X n).pos j) p < r)
  have hX : (∑' j : (X n).Site, f ((X n).pos j)) ≤ (t.card : ℝ) := by
    apply hup (X n) t
    intro j hj
    have hjmem : j ∈ (X n).window (S - r) := by
      apply Config.mem_window.mpr
      linarith only [window_norm_le ((X n).pos j) p, hj, hp]
    exact Finset.mem_filter.mpr ⟨hjmem, hj⟩
  exact window_nat_le (hn.trans_le (add_le_add hX (le_refl (1 : ℝ))))

/-- Separate the finitely many distinct limit positions, leaving enough
room around each of them for its ball to lie in the smaller window. -/
private theorem window_radius (Y : Config) (S ε : ℝ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < ε ∧
      (∀ p : ↥((Y.window S).image Y.pos), ‖p.val‖ + r ≤ S - r) ∧
      ∀ p q : ↥((Y.window S).image Y.pos),
        dist p.val q.val < r + r → p = q := by
  let P := (Y.window S).image Y.pos
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r :=
    self_mem_nhdsWithin
  have hsmall (a : ℝ) (ha : 0 < a) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r < a :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
  have hmargin : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ p : ↥P, ‖p.val‖ + r ≤ S - r := by
    refine Filter.eventually_all.mpr fun p => ?_
    have hp : ‖p.val‖ < S := by
      obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp p.property
      rw [← hip]
      exact Config.mem_window.mp hi
    filter_upwards [hsmall ((S - ‖p.val‖) / 2)
      (half_pos (sub_pos.mpr hp))] with r hr
    linarith only [hr]
  have hsep : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ p q : ↥P, dist p.val q.val < r + r → p = q := by
    refine Filter.eventually_all.mpr fun p => ?_
    refine Filter.eventually_all.mpr fun q => ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall (fun _ _ => hpq)
    have hd : 0 < dist p.val q.val :=
      dist_pos.mpr (fun heq => hpq (Subtype.ext heq))
    filter_upwards [hsmall (dist p.val q.val / 2)
      (half_pos hd)] with r hr
    intro h
    exfalso
    linarith only [hr, h]
  exact (hpos.and ((hsmall 1 zero_lt_one).and
    ((hsmall ε he).and (hmargin.and hsep)))).exists

/-- Embed each fiber of occurrences into its nearby ball. Separation makes
the combined map injective, and the total count makes it surjective. -/
private theorem window_equiv {I J : Type} (s : Finset I) (t : Finset J)
    (u : I → E4) (v : J → E4) (r : ℝ)
    (hsep : ∀ p q : ↥(s.image u), dist p.val q.val < r + r → p = q)
    (hcount : ∀ p : ↥(s.image u),
      (s.filter (fun i => u i = p.val)).card ≤
        (t.filter (fun j => dist (v j) p.val < r)).card)
    (ht : t.card ≤ s.card) :
    ∃ e : ↥s ≃ ↥t, ∀ i : ↥s, dist (u i.val) (v (e i).val) < r := by
  let P := s.image u
  let F (p : ↥P) : Finset I := s.filter (fun i => u i = p.val)
  let G (p : ↥P) : Finset J := t.filter (fun j => dist (v j) p.val < r)
  have hemb (p : ↥P) : Nonempty (↥(F p) ↪ ↥(G p)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe]
    exact hcount p
  let g (p : ↥P) : ↥(F p) ↪ ↥(G p) := Classical.choice (hemb p)
  let c (i : ↥s) : ↥P :=
    ⟨u i.val, Finset.mem_image_of_mem u i.property⟩
  let a (i : ↥s) : ↥(F (c i)) :=
    ⟨i.val, Finset.mem_filter.mpr ⟨i.property, rfl⟩⟩
  let b (i : ↥s) : ↥(G (c i)) := g (c i) (a i)
  have hb (i : ↥s) :
      (b i).val ∈ t ∧ dist (v (b i).val) (c i).val < r :=
    Finset.mem_filter.mp (b i).property
  let f (i : ↥s) : ↥t := ⟨(b i).val, (hb i).1⟩
  have hnear (i : ↥s) : dist (v (f i).val) (c i).val < r :=
    (hb i).2
  have hsame (p q : ↥P) (hpq : p = q) :
      ∀ (k : ↥(F p)) (l : ↥(F q)),
        (g p k).val = (g q l).val → k.val = l.val := by
    subst q
    intro k l hkl
    have heq : g p k = g p l := Subtype.ext hkl
    exact congrArg Subtype.val ((g p).injective heq)
  have hinj : Function.Injective f := by
    intro i j hij
    have hc : c i = c j := by
      apply hsep (c i) (c j)
      have hi := hnear i
      rw [hij, dist_comm] at hi
      exact (dist_triangle (c i).val (v (f j).val) (c j).val).trans_lt
        (add_lt_add hi (hnear j))
    have hval : (f i).val = (f j).val := congrArg Subtype.val hij
    apply Subtype.ext
    exact hsame (c i) (c j) hc (a i) (a j) hval
  have hcard : Fintype.card ↥t ≤ Fintype.card ↥s := by
    rw [Fintype.card_coe, Fintype.card_coe]
    exact ht
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hcard⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro i
  rw [dist_comm]
  exact hnear i

/-- Under vague convergence, for each radius and ε > 0 an eventual ε-matching
covers all occurrences in the window on both sides. Partners may lie outside. -/
theorem window_match {X : ℕ → Config} {Y : Config} (h : Config.Vague X Y)
    (R ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
    ∃ (A : Set Y.Site) (B : Set (X n).Site) (e : A ≃ B),
      (∀ i, ‖Y.pos i‖ < R → i ∈ A) ∧
      (∀ j, ‖(X n).pos j‖ < R → j ∈ B) ∧
      ∀ i : A, dist (Y.pos i.val) ((X n).pos (e i).val) < ε := by
  -- The radial cutoff vanishes on the outer sphere, so sites on that
  -- sphere do not require any additional boundary assumption.
  let S := R + 1
  obtain ⟨r, hr, hr1, hre, hmargin, hsep⟩ := window_radius Y S ε he
  have hnear : ∀ᶠ n in atTop, ∀ p : ↥((Y.window S).image Y.pos),
      ((Y.window S).filter (fun i => Y.pos i = p.val)).card ≤
        (((X n).window (S - r)).filter
          (fun j => dist ((X n).pos j) p.val < r)).card := by
    refine Filter.eventually_all.mpr fun p => ?_
    exact window_card_near h S hr p.val (hmargin p)
  filter_upwards [hnear, window_card_upper h S hr] with n hn ht
  obtain ⟨e, hclose⟩ := window_equiv (Y.window S) ((X n).window (S - r))
    Y.pos (X n).pos r hsep hn ht
  refine ⟨{i : Y.Site | i ∈ Y.window S},
    {j : (X n).Site | j ∈ (X n).window (S - r)}, e, ?_, ?_, ?_⟩
  · intro i hi
    change i ∈ Y.window S
    exact Config.mem_window.mpr (lt_add_of_lt_of_nonneg hi zero_le_one)
  · intro j hj
    change j ∈ (X n).window (S - r)
    apply Config.mem_window.mpr
    dsimp only [S]
    linarith only [hj, hr1]
  · intro i
    exact (hclose i).trans hre

/-! ## Transport of the neighbor test (Transport and Passage) -/

/-- Matching occurrences in an enlarged ball controls both distance bounds.
Use the inverse match to rule out a closer neighbor and the forward match
to transport all 24 witnesses. -/
theorem regular_transport {X Y : Config} {A : Set X.Site} {B : Set Y.Site}
    {r e ε : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 < ε) (hs : ε ≤ 1 / 4)
    (hA : ∀ i, ‖X.pos i‖ < r + 4 → i ∈ A) (hB : ∀ j, ‖Y.pos j‖ < r + 4 → j ∈ B)
    (f : A ≃ B) (hf : ∀ i : A, dist (X.pos i.val) (Y.pos (f i).val) < ε)
    (i : A) (hi : ‖X.pos i.val‖ < r) (h : RegularAt X e i.val) :
    RegularAt Y (e + 12 * ε) (f i).val := by
  have hnorm (x y : E4) : ‖y‖ ≤ dist x y + ‖x‖ := by
    rw [dist_comm x y]
    simpa only [dist_zero_right] using dist_triangle y x (0 : E4)
  have hmove {x y u v : E4} (hx : dist x u < ε) (hy : dist y v < ε)
      (hd : dist x y ≤ 2) :
      dist u v ^ 2 ≤ dist x y ^ 2 + 12 * ε := by
    rw [dist_comm x u] at hx
    have ht : dist u v ≤ dist x y + 2 * ε := by
      linarith only [dist_triangle u x v, dist_triangle x y v, hx, hy]
    have hb : dist x y + ε ≤ 3 := by
      linarith only [hd, hs]
    refine (pow_le_pow_left₀ dist_nonneg ht 2).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hb hp.le]
  obtain ⟨hlo, F, hcard, hnot, hup⟩ := h
  constructor
  · intro j hj
    rcases lt_or_ge (dist (Y.pos (f i).val) (Y.pos j)) 2 with hd | hd
    · have hjB : j ∈ B := by
        apply hB
        linarith only [hi, hs, hf i, hd,
          hnorm (X.pos i.val) (Y.pos (f i).val),
          hnorm (Y.pos (f i).val) (Y.pos j)]
      obtain ⟨k, hk⟩ := f.surjective ⟨j, hjB⟩
      have hkj : (f k).val = j := congrArg (fun b : B => b.val) hk
      rw [← hkj] at hj hd ⊢
      have hki : k.val ≠ i.val := by
        intro heq
        exact hj (congrArg (fun a : A => (f a).val) (Subtype.ext heq))
      have hi' := hf i
      have hk' := hf k
      rw [dist_comm] at hi' hk'
      linarith only [hlo k.val hki, hmove hi' hk' hd.le]
    · nlinarith only [he, hp, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hd 2]
  · have hnear (j : X.Site) (hj : j ∈ F) : dist (X.pos i.val) (X.pos j) ≤ 2 := by
      nlinarith only [hup j hj, he', sq_nonneg (dist (X.pos i.val) (X.pos j) - 2)]
    have hmem (j : X.Site) (hj : j ∈ F) : j ∈ A := by
      apply hA
      linarith only [hi, hnear j hj, hnorm (X.pos i.val) (X.pos j)]
    let g : {j : X.Site // j ∈ F} ↪ Y.Site :=
      ⟨fun ⟨j, hj⟩ => (f ⟨j, hmem j hj⟩).val, by
        rintro ⟨j, hj⟩ ⟨k, hk⟩ hjk
        have heq : f ⟨j, hmem j hj⟩ = f ⟨k, hmem k hk⟩ := Subtype.ext hjk
        have hval : j = k := congrArg (fun a : A => a.val) (f.injective heq)
        exact Subtype.ext hval⟩
    refine ⟨F.attach.map g, ?_, ?_, ?_⟩
    · rw [Finset.card_map, Finset.card_attach, hcard]
    · intro hiF
      obtain ⟨⟨j, hj⟩, _, hji⟩ := Finset.mem_map.mp hiF
      have heq : f ⟨j, hmem j hj⟩ = f i := Subtype.ext hji
      have hval : j = i.val := congrArg (fun a : A => a.val) (f.injective heq)
      exact hnot (hval ▸ hj)
    · intro j hj
      obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_map.mp hj
      rw [← add_assoc]
      exact (hmove (hf i) (hf ⟨k, hmem k hk⟩) (hnear k hk)).trans
        (add_le_add (hup k hk) le_rfl)

/-- At a rigid limit the test holds eventually in every fixed ball about zero. -/
theorem rigid_window {X : ℕ → Config} {Y : Config} (hv : Config.Vague X Y)
    (hr : Y.Rigid) {e : ℝ} (he : 0 < e) (r : ℝ) :
    ∀ᶠ n in atTop, Window (X n) e r 0 := by
  let ε := min (1/4 : ℝ) (e/12)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hε2 : ε ≤ e/12 := min_le_right _ _
  filter_upwards [window_match hv (r + 1 + 4) ε hε] with n hn
  obtain ⟨A, B, g, hA, hB, hg⟩ := hn
  intro i hi
  rw [dist_zero_right] at hi
  let j : B := ⟨i, hB i (by linarith)⟩
  have hpos := hg (g.symm j)
  rw [Equiv.apply_symm_apply] at hpos
  change dist (Y.pos (g.symm j).val) ((X n).pos i) < ε at hpos
  have hin : ‖Y.pos (g.symm j).val‖ < r + 1 := by
    have ht := dist_triangle (Y.pos (g.symm j).val) ((X n).pos i) 0
    simp only [dist_zero_right] at ht
    linarith
  have hreg := regular_transport (r := r+1) le_rfl zero_le_one hε hε1 hA hB g hg
    (g.symm j) hin (rigid_regular hr _)
  rw [Equiv.apply_symm_apply] at hreg
  exact hreg.mono (by linarith)

/-- Part VII. A rigid vague limit of translates provides a ball on which the
original configuration satisfies the neighbor test of Theorem 2. -/
theorem rigid_of_vague_translate
    (hH : ∃ e r : ℝ, 0 < e ∧ 0 < r ∧ OneBall e r)
    {X Z : Config} (hb : X.TranslationBounded) (hg : X.UnitGap)
    {t : ℕ → E4} (hv : Config.Vague (fun n => X.translate (t n)) Z) (hz : Z.Rigid) :
    X.Rigid := by
  obtain ⟨e, r, he, _, hball⟩ := hH
  obtain ⟨n, hn⟩ := (rigid_window hv hz he r).exists
  -- Translation adds `t n` to positions, so the original center is `-t n`.
  refine hball X hb hg ⟨-t n, (Window.translate_iff X (t n) e r (-t n)).mp ?_⟩
  rw [neg_add_cancel]
  exact hn

end MarkedGaps.BallPassage
