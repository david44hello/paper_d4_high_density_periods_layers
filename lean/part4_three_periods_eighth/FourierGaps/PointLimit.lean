-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Definitions

@[expose] public section
noncomputable section

namespace FourierGaps

open D4GaussianOptimality Filter
open scoped Topology Classical

set_option autoImplicit false

namespace PointLimit

abbrev Index := ℕ × ℕ
abbrev Entry := Bool × E4
abbrev Family := Index → Entry
abbrev Live (F : Family) := {i : Index // (F i).1 = true}

def Represents (F : Family) (X : Config) : Prop :=
  ∃ e : Live F ≃ X.Site, ∀ i : Live F, X.pos (e i) = (F i.val).2

def InBounds (F : Family) : Prop :=
  ∀ i : Index, ‖(F i).2‖ ≤ (i.1 : ℝ)

structure Valid (N : ℕ → ℕ) (F : Family) : Prop where
  upper : InBounds F
  rank : ∀ i : Index, (F i).1 = true → i.2 < N i.1
  far : ∀ i : Index, (F i).1 = true → (i.1 : ℝ) ≤ ‖(F i).2‖ + 1

/-- Label each occurrence by its least open integer window and its
number in an enumeration of that window. -/
theorem labels (X : Config) :
    ∃ l : X.Site ↪ Index,
      (∀ i : X.Site, ‖X.pos i‖ < ((l i).1 : ℝ)) ∧
      (∀ i : X.Site, (l i).2 < (X.window (l i).1).card) ∧
      ∀ i : X.Site, ((l i).1 : ℝ) ≤ ‖X.pos i‖ + 1 := by
  classical
  have hex (i : X.Site) : ∃ j : ℕ, ‖X.pos i‖ < (j : ℝ) :=
    exists_nat_gt ‖X.pos i‖
  let r (i : X.Site) : ℕ := Nat.find (hex i)
  have hr (i : X.Site) : ‖X.pos i‖ < (r i : ℝ) :=
    Nat.find_spec (hex i)
  let W (j : ℕ) : Finset X.Site := X.window (j : ℝ)
  let number (j : ℕ) : ↥(W j) ≃ Fin (W j).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (W j))
  have decode (j k : ℕ) (x : ↥(W j)) (y : ↥(W k))
      (h : (j, (number j x).val) = (k, (number k y).val)) :
      x.val = y.val := by
    have hjk : j = k := congrArg Prod.fst h
    subst k
    have hxy : (number j x).val = (number j y).val :=
      congrArg Prod.snd h
    exact congrArg Subtype.val ((number j).injective (Fin.ext hxy))
  let a (i : X.Site) : ↥(W (r i)) :=
    ⟨i, Config.mem_window.mpr (hr i)⟩
  let label (i : X.Site) : Index :=
    (r i, (number (r i) (a i)).val)
  have hinj : Function.Injective label := by
    intro i k h
    exact decode (r i) (r k) (a i) (a k) h
  let l : X.Site ↪ Index := ⟨label, hinj⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i
    exact hr i
  · intro i
    exact (number (r i) (a i)).isLt
  · intro i
    change (r i : ℝ) ≤ ‖X.pos i‖ + 1
    cases he : r i with
    | zero =>
        rw [Nat.cast_zero]
        exact add_nonneg (norm_nonneg _) zero_le_one
    | succ j =>
        have hj : (j : ℝ) ≤ ‖X.pos i‖ := by
          apply le_of_not_gt
          intro hlt
          have hle : r i ≤ j := Nat.find_min' (hex i) hlt
          rw [he] at hle
          exact (Nat.lt_succ_self j).not_ge hle
        rw [Nat.cast_succ]
        exact add_le_add hj (le_refl (1 : ℝ))

/-- Unused slots carry a false flag and the zero vector. -/
theorem encode (X : Config) (N : ℕ → ℕ)
    (hN : ∀ j : ℕ, (X.window (j : ℝ)).card ≤ N j) :
    ∃ F : Family, Valid N F ∧ Represents F X := by
  obtain ⟨l, hp, hr, hf⟩ := labels X
  let F : Family := fun a =>
    if h : ∃ i : X.Site, l i = a then
      (true, X.pos h.choose)
    else
      (false, 0)
  have hon (i : X.Site) : F (l i) = (true, X.pos i) := by
    have h : ∃ j : X.Site, l j = l i := ⟨i, rfl⟩
    unfold F
    rw [dite_eq_left h, l.injective h.choose_spec]
  have ho (a : Index) (ha : (F a).1 = true) :
      ∃ i : X.Site, l i = a := by
    by_contra h
    simp [F, h] at ha
  refine ⟨F, ?_, ?_⟩
  · constructor
    · intro a
      by_cases h : ∃ i : X.Site, l i = a
      · obtain ⟨i, rfl⟩ := h
        rw [hon]
        exact (hp i).le
      · simp [F, h]
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      exact (hr i).trans_le (hN (l i).1)
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      rw [hon]
      exact hf i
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
    change X.pos i = (F (l i)).2
    rw [hon]

/-- The closed upper bounds put all encodings in one compact product. -/
theorem compact_family : IsCompact {F : Family | InBounds F} := by
  let K (i : Index) : Set Entry :=
    Set.univ ×ˢ Metric.closedBall (0 : E4) (i.1 : ℝ)
  have he : {F : Family | InBounds F} = Set.univ.pi K := by
    ext F
    simp [InBounds, K, Set.mem_pi, Metric.mem_closedBall]
  rw [he]
  exact isCompact_univ_pi fun i =>
    isCompact_univ.prod (isCompact_closedBall _ _)

theorem live_eventually {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (i : Index) :
    ∀ᶠ n in atTop, (F n i).1 = (G i).1 := by
  have hb : Tendsto (fun n => (F n i).1) atTop (𝓝 (G i).1) :=
    (continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp ht i)
  exact hb.eventually
    ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))

theorem position_limit {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (i : Index) :
    Tendsto (fun n => (F n i).2) atTop (𝓝 (G i).2) :=
  (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp ht i)

/-- The weak lower bound survives even when a point reaches an
integer sphere in the limit. -/
theorem valid_limit {N : ℕ → ℕ} {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G)) (hb : InBounds G)
    (h : ∀ n : ℕ, Valid N (F n)) : Valid N G := by
  have ha (i : Index) (hi : (G i).1 = true) :
      ∀ᶠ n in atTop, (F n i).1 = true := by
    simpa only [hi] using live_eventually ht i
  refine ⟨hb, ?_, ?_⟩
  · intro i hi
    obtain ⟨n, hn⟩ := (ha i hi).exists
    exact (h n).rank i hn
  · intro i hi
    exact ge_of_tendsto ((position_limit ht i).norm.add_const 1)
      ((ha i hi).mono fun n hn => (h n).far i hn)

/-- A common finite set of slots for bounded windows. -/
def front (N : ℕ → ℕ) (M : ℕ) : Finset Index :=
  (Finset.range M).biUnion fun j =>
    (Finset.range (N j)).image fun k => (j, k)

theorem Valid.in_front {N : ℕ → ℕ} {F : Family}
    (h : Valid N F) {i : Index} (hi : (F i).1 = true)
    {M : ℕ} (hx : ‖(F i).2‖ + 1 < (M : ℝ)) :
    i ∈ front N M :=
  Finset.mem_biUnion.mpr
    ⟨i.1, Finset.mem_range.mpr (by exact_mod_cast (h.far i hi).trans_lt hx),
      Finset.mem_image.mpr
        ⟨i.2, Finset.mem_range.mpr (h.rank i hi), rfl⟩⟩

/-- Each live slot gives a separate occurrence, including at positions
shared by several slots. -/
theorem represented {N : ℕ → ℕ} {F : Family} (h : Valid N F) :
    ∃ Y : Config, Represents F Y := by
  have fin (r : ℝ) : {i : Live F | ‖(F i.val).2‖ < r}.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    let A := (Subtype.val : Live F → Index) ⁻¹' ↑(front N M)
    have hA : A.Finite :=
      (front N M).finite_toSet.preimage Subtype.val_injective.injOn
    refine hA.subset ?_
    intro i hi
    change ‖(F i.val).2‖ < r at hi
    change i.val ∈ front N M
    exact h.in_front i.property (by linarith)
  let Y : Config := ⟨Live F, fun i => (F i.val).2, fin⟩
  exact ⟨Y, Equiv.refl _, fun _ => rfl⟩

def onSlot (F : Family) (f : E4 → ℝ) (i : Index) : ℝ :=
  if (F i).1 = true then f (F i).2 else 0

/-- A test vanishing outside a bounded ball is a sum over a fixed
finite set of slots. -/
theorem window_sum {N : ℕ → ℕ} {F : Family} {X : Config}
    (h : Valid N F) (hr : Represents F X)
    {f : E4 → ℝ} {M : ℕ}
    (hf : ∀ x : E4, f x ≠ 0 → ‖x‖ + 1 < (M : ℝ)) :
    (∑' i : X.Site, f (X.pos i)) =
      ∑ i ∈ front N M, onSlot F f i := by
  obtain ⟨e, he⟩ := hr
  rw [← e.tsum_eq (fun i => f (X.pos i))]
  simp_rw [he]
  let A := {i : Index | (F i).1 = true}
  have heq : (∑' i : Live F, f (F i.val).2) =
      ∑' i : Index, onSlot F f i := by
    refine (tsum_subtype A (fun i => f (F i).2)).trans ?_
    refine tsum_congr fun i => ?_
    by_cases hi : (F i).1 = true
    · simp [Set.indicator, A, onSlot, hi]
    · simp [Set.indicator, A, onSlot, hi]
  rw [heq]
  refine tsum_eq_sum fun i hi => ?_
  unfold onSlot
  split
  · rename_i hact
    by_contra hn
    exact hi (h.in_front hact (hf _ hn))
  · rfl

theorem slot_limit {F : ℕ → Family} {G : Family}
    (ht : Tendsto F atTop (𝓝 G))
    (f : E4 → ℝ) (hc : Continuous f) (i : Index) :
    Tendsto (fun n => onSlot (F n) f i) atTop (𝓝 (onSlot G f i)) := by
  have hl := live_eventually ht i
  by_cases hi : (G i).1 = true
  · have hp : Tendsto (fun n => f (F n i).2) atTop (𝓝 (f (G i).2)) :=
      (hc.tendsto _).comp (position_limit ht i)
    rw [onSlot, ite_eq_left hi]
    refine hp.congr' ?_
    filter_upwards [hl] with n hn
    simp [onSlot, hn, hi]
  · rw [onSlot, ite_eq_right hi]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with n hn
    simp [onSlot, hn, hi]

theorem vague_of_tendsto {N : ℕ → ℕ} {F : ℕ → Family} {G : Family}
    {X : ℕ → Config} {Y : Config}
    (ht : Tendsto F atTop (𝓝 G))
    (hg : Valid N G) (hy : Represents G Y)
    (h : ∀ n : ℕ, Valid N (F n))
    (hr : ∀ n : ℕ, Represents (F n) (X n)) :
    Config.Vague X Y := by
  intro f hc hk
  obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E4)
  obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
  have hm (x : E4) (hx : f x ≠ 0) : ‖x‖ + 1 < (M : ℝ) := by
    have he := hR (subset_tsupport _ hx)
    rw [Metric.mem_ball, dist_zero_right] at he
    linarith
  rw [window_sum hg hy hm]
  have hlim := tendsto_finsetSum (front N M)
    (fun i _ => slot_limit ht f hc i)
  exact hlim.congr (fun n => (window_sum (h n) (hr n) hm).symm)

end PointLimit

open PointLimit

/-- Uniform counting bounds on all integer windows give a vaguely
convergent subsequence of locally finite counting configurations. -/
theorem vague_compact_counting {X : ℕ → Config}
    (hn : ∀ j : ℕ, ∃ N : ℕ, ∀ k, ((X k).window (j : ℝ)).card ≤ N) :
    ∃ (s : ℕ → ℕ) (Y : Config), StrictMono s ∧ Config.Vague (X ∘ s) Y := by
  choose N hN using hn
  have hh (k : ℕ) :
      ∃ F : Family, Valid N F ∧ Represents F (X k) :=
    PointLimit.encode (X k) N (fun j => hN j k)
  choose F hF hr using hh
  obtain ⟨G, hG, s, hs, ht⟩ :=
    compact_family.tendsto_subseq (x := F) (fun k => (hF k).upper)
  have hv : Valid N G :=
    valid_limit ht hG (fun k => hF (s k))
  obtain ⟨Y, hy⟩ := represented hv
  refine ⟨s, Y, hs, ?_⟩
  exact vague_of_tendsto (F := F ∘ s) (X := X ∘ s) ht hv hy
    (fun k => hF (s k)) (fun k => hr (s k))

end FourierGaps
