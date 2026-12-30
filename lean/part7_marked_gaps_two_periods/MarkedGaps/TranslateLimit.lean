-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Topology.UrysohnsLemma
public import MarkedGaps.Foundation
public import MarkedGaps.Stationary

/-!
# Vague compactness for marked configurations
Version 1.00. Integer windows give countably many slots, each with a position,
a unit mark and an occupancy flag. Distinct slots can converge to the same
marked point. Finite sets of limit occurrences lift injectively along a tail.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.TranslateLimit

open Filter
open scoped Classical Topology

set_option autoImplicit false

/-- All occurrences in a given finite set can be followed simultaneously.
The tail may depend on the finite set. -/
def FiniteMatching (X : ℕ → Marked) (Y : Marked) : Prop :=
  ∀ S : Finset Y.Site, ∃ (k : ℕ) (e : ∀ n : ℕ, ↥S ↪ (X (n + k)).Site),
    ∀ i : ↥S,
      Tendsto (fun n => (X (n + k)).pos (e n i)) atTop (𝓝 (Y.pos i)) ∧
      Tendsto (fun n => (X (n + k)).mark (e n i)) atTop (𝓝 (Y.mark i))

/-- A finite matching transfers a bound on the number of occurrences in
each open unit disk, including disks whose boundary contains limit sites. -/
theorem FiniteMatching.unit_bound {X : ℕ → Marked} {Y : Marked} {N : ℕ}
    (hm : FiniteMatching X Y)
    (h : ∀ n : ℕ, ∀ t : Plane, (((X n).translate t).finite 1).toFinset.card ≤ N)
    (t : Plane) : ((Y.translate t).finite 1).toFinset.card ≤ N := by
  let S : Finset Y.Site := ((Y.translate t).finite 1).toFinset
  obtain ⟨k, e, he⟩ := hm S
  have hall : ∀ᶠ n in atTop, ∀ i : ↥S, ‖(X (n + k)).pos (e n i) + t‖ < 1 := by
    refine eventually_all.mpr fun i => ?_
    have hi : ‖Y.pos i + t‖ < 1 := (Set.Finite.mem_toFinset _).mp i.property
    exact ((he i).1.add_const t).norm.eventually (gt_mem_nhds hi)
  obtain ⟨n, hn⟩ := hall.exists
  let T : Finset (X (n + k)).Site := (((X (n + k)).translate t).finite 1).toFinset
  let g : ↥S → ↥T := fun i => ⟨e n i, (Set.Finite.mem_toFinset _).mpr (hn i)⟩
  have hg : Function.Injective g :=
    fun _ _ h' => (e n).injective (congrArg Subtype.val h')
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, Fintype.card_coe] at hc
  exact hc.trans (h (n + k) t)

/-- A finite cover by open unit disks gives a common count bound on any fixed window. -/
private theorem uniform_windows {X : ℕ → Marked} {N : ℕ}
    (h : ∀ n : ℕ, ∀ t : Plane, (((X n).translate t).finite 1).toFinset.card ≤ N)
    (j : ℕ) : ∃ B : ℕ, ∀ n, ((X n).finite (j : ℝ)).toFinset.card ≤ B := by
  obtain ⟨s, _, hs⟩ := (isCompact_closedBall (0 : Plane) (j : ℝ)).elim_nhds_subcover
    (fun x => Metric.ball x 1) (fun _ _ => Metric.ball_mem_nhds _ zero_lt_one)
  refine ⟨s.card * N, fun n => ?_⟩
  let cover : Plane → Finset (X n).Site := fun x => (((X n).translate (-x)).finite 1).toFinset
  have hc := Finset.card_biUnion_le_card_mul s cover N (fun x _ => h n (-x))
  refine le_trans (Finset.card_le_card (t := s.biUnion cover) ?_) hc
  intro i hi
  have hi' : ‖(X n).pos i‖ < (j : ℝ) := (Set.Finite.mem_toFinset _).mp hi
  have hmem : (X n).pos i ∈ Metric.closedBall (0 : Plane) (j : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hi'.le
  obtain ⟨x, hx, hball⟩ := Set.mem_iUnion₂.mp (hs hmem)
  refine Finset.mem_biUnion.mpr ⟨x, hx, (Set.Finite.mem_toFinset _).mpr ?_⟩
  change ‖(X n).pos i + -x‖ < 1
  rw [← sub_eq_add_neg, ← dist_eq_norm]
  exact Metric.mem_ball.mp hball

namespace Slots

variable {B : ℕ → ℕ}

private abbrev Index (B : ℕ → ℕ) := Σ j : ℕ, Fin (B j)
private abbrev Entry := Bool × Plane × ℂ
private abbrev Family (B : ℕ → ℕ) := Index B → Entry
private abbrev Live (F : Family B) := {i : Index B // (F i).1 = true}

private def Represents (F : Family B) (X : Marked) : Prop :=
  ∃ e : Live F ≃ X.Site, ∀ i : Live F, (X.pos (e i), X.mark (e i)) = (F i.val).2

private def InBounds (F : Family B) : Prop :=
  ∀ i : Index B, ‖(F i).2.1‖ ≤ (i.1 : ℝ) ∧ ‖(F i).2.2‖ = 1

private structure Valid (F : Family B) : Prop where
  upper : InBounds F
  far : ∀ i : Index B, (F i).1 = true → (i.1 : ℝ) ≤ ‖(F i).2.1‖ + 1

/-- Label an occurrence by the least integer strictly above its radius
and its number in an enumeration of that window. -/
private theorem labels (X : Marked)
    (hB : ∀ j : ℕ, (X.finite (j : ℝ)).toFinset.card ≤ B j) :
    ∃ l : X.Site ↪ Index B, ∀ i : X.Site,
      ‖X.pos i‖ < ((l i).1 : ℝ) ∧ ((l i).1 : ℝ) ≤ ‖X.pos i‖ + 1 := by
  let r (i : X.Site) : ℕ := ⌊‖X.pos i‖⌋₊ + 1
  have hr (i : X.Site) : ‖X.pos i‖ < (r i : ℝ) := by
    simpa only [r, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ‖X.pos i‖
  let W (j : ℕ) : Finset X.Site := (X.finite (j : ℝ)).toFinset
  let number (j : ℕ) : ↥(W j) ↪ Fin (B j) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (W j))).toEmbedding.trans
      (Fin.castLEEmb (hB j))
  have decode (j k : ℕ) (x : ↥(W j)) (y : ↥(W k))
      (h : (⟨j, number j x⟩ : Index B) = ⟨k, number k y⟩) : x.val = y.val := by
    have hjk : j = k := congrArg Sigma.fst h
    subst k
    exact congrArg Subtype.val ((number j).injective (Sigma.mk.inj h).2.eq)
  let a (i : X.Site) : ↥(W (r i)) := ⟨i, (Set.Finite.mem_toFinset _).mpr (hr i)⟩
  let label (i : X.Site) : Index B := ⟨r i, number (r i) (a i)⟩
  have hinj : Function.Injective label := fun i k h => decode (r i) (r k) (a i) (a k) h
  refine ⟨⟨label, hinj⟩, fun i => ⟨hr i, ?_⟩⟩
  change (r i : ℝ) ≤ ‖X.pos i‖ + 1
  simp only [r, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (norm_nonneg _)) 1

/-- Unused slots have a false flag, zero position and unit mark. -/
private theorem encode (X : Marked)
    (hB : ∀ j : ℕ, (X.finite (j : ℝ)).toFinset.card ≤ B j) :
    ∃ F : Family B, Valid F ∧ Represents F X := by
  obtain ⟨l, hl⟩ := labels X hB
  let F : Family B := fun a =>
    if h : ∃ i : X.Site, l i = a then
      (true, X.pos h.choose, X.mark h.choose)
    else
      (false, 0, 1)
  have hon (i : X.Site) : F (l i) = (true, X.pos i, X.mark i) := by
    have h : ∃ j : X.Site, l j = l i := ⟨i, rfl⟩
    unfold F
    rw [dite_eq_left h, l.injective h.choose_spec]
  have ho (a : Index B) (ha : (F a).1 = true) : ∃ i : X.Site, l i = a := by
    by_contra h
    simp [F, h] at ha
  refine ⟨F, ?_, ?_⟩
  · constructor
    · intro a
      by_cases h : ∃ i : X.Site, l i = a
      · obtain ⟨i, rfl⟩ := h
        rw [hon]
        exact ⟨(hl i).1.le, X.unit i⟩
      · simp [F, h]
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      rw [hon]
      exact (hl i).2
  · let g : X.Site → Live F := fun i => ⟨l i, by rw [hon]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j h
        exact l.injective (congrArg Subtype.val h)
      · intro a
        obtain ⟨i, hi⟩ := ho a.val a.property
        exact ⟨i, Subtype.ext hi⟩
    let E := Equiv.ofBijective g hg
    refine ⟨E.symm, ?_⟩
    intro a
    obtain ⟨i, rfl⟩ := E.surjective a
    rw [E.symm_apply_apply]
    change (X.pos i, X.mark i) = (F (l i)).2
    rw [hon]

/-- A compact product with one discrete flag, bounded position and unit
complex mark for each label. -/
private theorem compact_family (B : ℕ → ℕ) :
    IsCompact {F : Family B | InBounds F} := by
  let K (i : Index B) : Set Entry :=
    Set.univ ×ˢ (Metric.closedBall (0 : Plane) (i.1 : ℝ) ×ˢ Metric.sphere (0 : ℂ) 1)
  have he : {F : Family B | InBounds F} = Set.univ.pi K := by
    ext F
    simp [InBounds, K, Set.mem_pi, Metric.mem_closedBall]
  rw [he]
  exact isCompact_univ_pi fun i =>
    isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))

private theorem live_eventually {F : ℕ → Family B} {G : Family B}
    (ht : Tendsto F atTop (𝓝 G)) (i : Index B) :
    ∀ᶠ n in atTop, (F n i).1 = (G i).1 := by
  have hb : Tendsto (fun n => (F n i).1) atTop (𝓝 (G i).1) :=
    (tendsto_pi_nhds.mp ht i).fst_nhds
  exact hb.eventually
    ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))

private theorem point_limit {F : ℕ → Family B} {G : Family B}
    (ht : Tendsto F atTop (𝓝 G)) (i : Index B) :
    Tendsto (fun n => (F n i).2) atTop (𝓝 (G i).2) :=
  (tendsto_pi_nhds.mp ht i).snd_nhds

/-- The weak lower bound on radius survives when a point reaches an integer sphere. -/
private theorem valid_limit {F : ℕ → Family B} {G : Family B}
    (ht : Tendsto F atTop (𝓝 G)) (hb : InBounds G)
    (h : ∀ n, Valid (F n)) : Valid G := by
  refine ⟨hb, fun i hi => ?_⟩
  apply ge_of_tendsto ((point_limit ht i).fst_nhds.norm.add_const 1)
  filter_upwards [live_eventually ht i] with n hn
  exact (h n).far i (hn.trans hi)

/-- Slots in the first M windows. The rank bound in each window is
built into the index type. -/
private def front (B : ℕ → ℕ) (M : ℕ) : Finset (Index B) :=
  (Finset.range M).sigma fun j => (Finset.univ : Finset (Fin (B j)))

private theorem Valid.in_front {F : Family B}
    (h : Valid F) {i : Index B} (hi : (F i).1 = true)
    {M : ℕ} (hx : ‖(F i).2.1‖ + 1 < (M : ℝ)) : i ∈ front B M :=
  Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr (by exact_mod_cast (h.far i hi).trans_lt hx), Finset.mem_univ _⟩

/-- Distinct live slots remain distinct occurrences even at coincident marked points. -/
private theorem represented {F : Family B} (h : Valid F) :
    ∃ Y : Marked, Represents F Y := by
  have fin (r : ℝ) : {i : Live F | ‖(F i.val).2.1‖ < r}.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    let A := (Subtype.val : Live F → Index B) ⁻¹' ↑(front B M)
    have hA : A.Finite :=
      (front B M).finite_toSet.preimage Subtype.val_injective.injOn
    refine hA.subset fun i hi => ?_
    change ‖(F i.val).2.1‖ < r at hi
    exact h.in_front i.property ((add_lt_add_left hi 1).trans hM)
  let Y : Marked := ⟨Live F, fun i => (F i.val).2.1, fin,
    fun i => (F i.val).2.2, fun i => (h.upper i.val).2⟩
  exact ⟨Y, Equiv.refl _, fun _ => rfl⟩

private def onSlot (F : Family B) (f : Plane × ℂ → ℝ) (i : Index B) : ℝ :=
  if (F i).1 = true then f (F i).2 else 0

/-- A test supported in a bounded position window is a sum over a fixed
finite set of slots. -/
private theorem window_sum {F : Family B} {X : Marked}
    (h : Valid F) (hr : Represents F X)
    {f : Plane × ℂ → ℝ} {M : ℕ}
    (hf : ∀ x : Plane × ℂ, f x ≠ 0 → ‖x.1‖ + 1 < (M : ℝ)) :
    Marked.test f X = ∑ i ∈ front B M, onSlot F f i := by
  obtain ⟨e, he⟩ := hr
  rw [Marked.test, ← e.tsum_eq (fun i => f (X.pos i, X.mark i))]
  simp_rw [he]
  let A := {i : Index B | (F i).1 = true}
  have heq : (∑' i : Live F, f (F i.val).2) = ∑' i : Index B, onSlot F f i := by
    refine (tsum_subtype A (fun i => f (F i).2)).trans ?_
    refine tsum_congr fun i => ?_
    by_cases hi : (F i).1 = true <;> simp [Set.indicator, A, onSlot, hi]
  rw [heq]
  refine tsum_eq_sum fun i hi => ?_
  unfold onSlot
  split
  · rename_i hact
    by_contra hn
    exact hi (h.in_front hact (hf _ hn))
  · rfl

private theorem slot_limit {F : ℕ → Family B} {G : Family B}
    (ht : Tendsto F atTop (𝓝 G))
    (f : Plane × ℂ → ℝ) (hc : Continuous f) (i : Index B) :
    Tendsto (fun n => onSlot (F n) f i) atTop (𝓝 (onSlot G f i)) := by
  by_cases hi : (G i).1 = true
  · have hp : Tendsto (fun n => f (F n i).2) atTop (𝓝 (f (G i).2)) :=
      (hc.tendsto _).comp (point_limit ht i)
    rw [onSlot, ite_eq_left hi]
    refine hp.congr' ?_
    filter_upwards [live_eventually ht i] with n hn
    simp [onSlot, hn, hi]
  · rw [onSlot, ite_eq_right hi]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [live_eventually ht i] with n hn
    simp [onSlot, hn, hi]

private theorem vague_of_tendsto {F : ℕ → Family B} {G : Family B}
    {X : ℕ → Marked} {Y : Marked}
    (ht : Tendsto F atTop (𝓝 G))
    (hg : Valid G) (hy : Represents G Y)
    (h : ∀ n : ℕ, Valid (F n)) (hr : ∀ n : ℕ, Represents (F n) (X n))
    (f : Plane × ℂ → ℝ) (hc : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun n => Marked.test f (X n)) atTop (𝓝 (Marked.test f Y)) := by
  obtain ⟨R, hR⟩ := hk.isCompact.exists_bound_of_continuousOn
    (f := fun p : Plane × ℂ => p.1) continuous_fst.continuousOn
  obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
  have hm (x : Plane × ℂ) (hx : f x ≠ 0) : ‖x.1‖ + 1 < (M : ℝ) :=
    (add_le_add_left (hR x (subset_tsupport _ hx)) 1).trans_lt hM
  rw [window_sum hg hy hm]
  have hlim := tendsto_finsetSum (front B M) (fun i _ => slot_limit ht f hc i)
  exact hlim.congr (fun n => (window_sum (h n) (hr n) hm).symm)

/-- Eventual occupancy holds simultaneously on finitely many limit slots.
The same labels then give injections into every configuration on the tail. -/
private theorem matching_of_tendsto {F : ℕ → Family B} {G : Family B}
    {X : ℕ → Marked} {Y : Marked}
    (ht : Tendsto F atTop (𝓝 G)) (hy : Represents G Y)
    (hr : ∀ n : ℕ, Represents (F n) (X n)) : FiniteMatching X Y := by
  obtain ⟨d, hd⟩ := hy
  choose e he using hr
  intro S
  let a : ↥S → Index B := fun i => (d.symm i.val).val
  have ha : Function.Injective a := by
    intro i j hij
    exact Subtype.ext (d.symm.injective (Subtype.ext hij))
  have hocc : ∀ᶠ n in atTop, ∀ i : ↥S, (F n (a i)).1 = true := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [live_eventually ht (a i)] with n hn
    exact hn.trans (d.symm i.val).property
  obtain ⟨k, hk⟩ := eventually_atTop.1 hocc
  let b (n : ℕ) (i : ↥S) : Live (F (n + k)) :=
    ⟨a i, hk (n + k) (Nat.le_add_left k n) i⟩
  let g (n : ℕ) : ↥S ↪ (X (n + k)).Site :=
    ⟨fun i => e (n + k) (b n i),
      fun _ _ h => ha (congrArg (Subtype.val : Live (F (n + k)) → Index B)
        ((e (n + k)).injective h))⟩
  refine ⟨k, g, fun i => ?_⟩
  have hlim : Tendsto (fun n =>
      ((X (n + k)).pos (g n i), (X (n + k)).mark (g n i))) atTop
      (𝓝 (Y.pos i, Y.mark i)) := by
    have hdi : (Y.pos i, Y.mark i) = (G (a i)).2 := by
      simpa only [Equiv.apply_symm_apply] using hd (d.symm i.val)
    rw [hdi]
    refine ((point_limit ht (a i)).comp (tendsto_add_atTop_nat k)).congr fun n => ?_
    exact (he (n + k) (b n i)).symm
  exact ⟨hlim.fst_nhds, hlim.snd_nhds⟩

end Slots

/-- A uniform unit count bound is preserved by a vaguely convergent
subsequence with simultaneous approximation of every finite set of sites. -/
theorem vague_compact_marked_with_bound (X : ℕ → Marked) {N : ℕ}
    (h : ∀ n : ℕ, ∀ t : Plane, (((X n).translate t).finite 1).toFinset.card ≤ N) :
    ∃ (φ : ℕ → ℕ) (Y : Marked), StrictMono φ ∧
      (∀ t : Plane, ((Y.translate t).finite 1).toFinset.card ≤ N) ∧
      (∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => Marked.test f (X (φ n))) atTop (𝓝 (Marked.test f Y))) ∧
      FiniteMatching (X ∘ φ) Y := by
  choose B hB using uniform_windows h
  have enc (n : ℕ) : ∃ F : Slots.Family B, Slots.Valid F ∧ Slots.Represents F (X n) :=
    Slots.encode (X n) (fun j => hB j n)
  choose F hF hr using enc
  obtain ⟨G, hG, φ, hφ, ht⟩ :=
    (Slots.compact_family B).tendsto_subseq (x := F) (fun n => (hF n).upper)
  have hv : Slots.Valid G := Slots.valid_limit ht hG (fun n => hF (φ n))
  obtain ⟨Y, hy⟩ := Slots.represented hv
  have hm : FiniteMatching (X ∘ φ) Y :=
    Slots.matching_of_tendsto (F := F ∘ φ) ht hy (fun n => hr (φ n))
  refine ⟨φ, Y, hφ, hm.unit_bound (fun n => h (φ n)), ?_, hm⟩
  exact Slots.vague_of_tendsto (F := F ∘ φ) (X := X ∘ φ) ht hv hy
    (fun n => hF (φ n)) (fun n => hr (φ n))

/-- Follow one specified occurrence, allowing the initial configurations to be empty. -/
theorem FiniteMatching.site {X : ℕ → Marked} {Y : Marked}
    (hm : FiniteMatching X Y) (i : Y.Site) :
    ∃ (k : ℕ) (j : ∀ n : ℕ, (X (n + k)).Site),
      Tendsto (fun n => (X (n + k)).pos (j n)) atTop (𝓝 (Y.pos i)) ∧
      Tendsto (fun n => (X (n + k)).mark (j n)) atTop (𝓝 (Y.mark i)) := by
  obtain ⟨k, e, he⟩ := hm {i}
  let a : ↥({i} : Finset Y.Site) := ⟨i, Finset.mem_singleton_self i⟩
  exact ⟨k, fun n => e n a, he a⟩

/-- Marked vague compactness with convergence to each limit occurrence
of both the position and the complex mark along a tail of the subsequence. -/
theorem vague_compact_marked (X : ℕ → Marked)
    (h : ∃ N : ℕ, ∀ n : ℕ, ∀ t : Plane,
      (((X n).translate t).finite 1).toFinset.card ≤ N) :
    ∃ (φ : ℕ → ℕ) (Y : Marked), StrictMono φ ∧ Y.TranslationBounded ∧
      (∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => Marked.test f (X (φ n))) atTop (𝓝 (Marked.test f Y))) ∧
      ∀ i : Y.Site, ∃ (k : ℕ) (j : ∀ n : ℕ, (X (φ (n + k))).Site),
        Tendsto (fun n => (X (φ (n + k))).pos (j n)) atTop (𝓝 (Y.pos i)) ∧
        Tendsto (fun n => (X (φ (n + k))).mark (j n)) atTop (𝓝 (Y.mark i)) := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨φ, Y, hφ, hb, hv, hm⟩ := vague_compact_marked_with_bound X hN
  exact ⟨φ, Y, hφ, ⟨N, hb⟩, hv, hm.site⟩

/-- Any prescribed sequence of translates has a subsequence witnessing
a translated limit, with finite occurrence matching along that same subsequence. -/
theorem translated_limit_subseq (X : Marked) (hX : X.TranslationBounded) (t : ℕ → Plane) :
    ∃ (φ : ℕ → ℕ) (Y : Marked), StrictMono φ ∧ Y.TranslationBounded ∧ X.TranslatedLimit Y ∧
      (∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => Marked.test f (X.translate (t (φ n)))) atTop (𝓝 (Marked.test f Y))) ∧
      FiniteMatching (fun n => X.translate (t (φ n))) Y := by
  obtain ⟨N, hN⟩ := hX
  have hb (n : ℕ) (s : Plane) :
      (((X.translate (t n)).translate s).finite 1).toFinset.card ≤ N := by
    rw [Stationary.translate_translate]
    exact hN (t n + s)
  obtain ⟨φ, Y, hφ, hY, hv, hm⟩ :=
    vague_compact_marked_with_bound (fun n => X.translate (t n)) hb
  exact ⟨φ, Y, hφ, ⟨N, hY⟩, ⟨t ∘ φ, hv⟩, hv, hm⟩

end MarkedGaps.TranslateLimit
