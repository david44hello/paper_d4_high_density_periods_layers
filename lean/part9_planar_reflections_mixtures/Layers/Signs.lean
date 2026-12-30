-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Shared
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Direct proof of the sign input in the two-equal-longer-length case.
Adapted from the path argument of Z, PartIII_Geometry.

At each vertex, start with the two lines given by a witness of `Shape`.
Under the no-cycle premise of `ZIII`, a graph cycle would give a forbidden `Cycle`.
Each child can match the role and sign of a shared vector at its parent.
The two long vectors have negative inner product, so this suffices even
if both lines are shared. -/

noncomputable section
namespace Layers.LongPair
open scoped InnerProductSpace
open Marks (line)

section Forest
variable {V : Type} {G : SimpleGraph V} {A : V → Type}

/-- Read a walk toward the root, transporting its label back toward the start. -/
private def along (seed : ∀ v, A v) (step : ∀ {u v}, G.Adj u v → A v → A u) :
    ∀ {u v}, G.Walk u v → A u
  | u, _, .nil => seed u
  | _, _, .cons h p => step h (along seed step p)

/-- Each edge starts one of the paths to the common component root.
Only the step in that direction is used. -/
private theorem propagate (forest : G.IsAcyclic) (seed : ∀ v, A v)
    (step : ∀ {u v}, G.Adj u v → A v → A u) :
    ∃ f : ∀ v, A v, ∀ {u v} (h : G.Adj u v), f u = step h (f v) ∨ f v = step h.symm (f u) := by
  classical
  let root (u : V) := (G.connectedComponentMk u).out
  have reach (u : V) : G.Reachable u (root u) :=
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk u)).symm
  let path (u : V) := (reach u).some.toPath
  refine ⟨fun u => along seed step (path u).val, ?_⟩
  intro u v h
  have same : root u = root v :=
    congrArg Quot.out (SimpleGraph.ConnectedComponent.eq.mpr h.reachable)
  suffices ∀ {a b : V}, a = b → ∀ (p : G.Path u a) (q : G.Path v b),
      along seed step p.val = step h (along seed step q.val) ∨
      along seed step q.val = step h.symm (along seed step p.val) from
    this same (path u) (path v)
  rintro a _ rfl p q
  by_cases hv : v ∈ p.val.support
  · left
    have ht := (forest.subsingleton_path u v).elim
      ⟨p.val.takeUntil v hv, p.property.takeUntil hv⟩ (.singleton h)
    have hd := (forest.subsingleton_path v a).elim
      ⟨p.val.dropUntil v hv, p.property.dropUntil hv⟩ q
    have he := p.val.take_spec hv
    rw [show p.val.takeUntil v hv = _ from congrArg Subtype.val ht,
        show p.val.dropUntil v hv = _ from congrArg Subtype.val hd] at he
    rw [← he]
    rfl
  · right
    have he := (forest.subsingleton_path v a).elim q
      ⟨p.val.cons h.symm, p.property.cons hv⟩
    rw [he]
    rfl

end Forest

variable {F : Set (Set E2)} {x y : ℝ}

/-- Convert a graph cycle to the cyclic `Fin` indexing in the release statement. -/
private theorem forest_of_no_cycle (G : SimpleGraph F)
    (edge : ∀ {S T}, G.Adj S T → ∃ a : E2, ‖a‖ ^ 2 = y ∧ a ∈ S.val ∧ a ∈ T.val)
    (h : ¬ ∃ C : Cycle y, Set.range C.vertex ⊆ F) : G.IsAcyclic := by
  intro v p hp
  have hlen := hp.three_le_length
  let k := p.length - 3
  have hk : k + 3 = p.length := by omega
  let vert (j : Fin (k + 3)) := (p.getVert j.val).val
  have inj : Function.Injective vert := by
    intro i j he
    exact Fin.ext (hp.getVert_injOn' (show i.val < p.length by omega)
      (show j.val < p.length by omega) (Subtype.ext he))
  have link (j : Fin (k + 3)) : ∃ a : E2, ‖a‖ ^ 2 = y ∧ a ∈ vert j ∧ a ∈ vert (j + 1) := by
    apply edge (S := p.getVert j.val) (T := p.getVert (j + 1).val)
    have hadj := p.adj_getVert_succ (show j.val < p.length by omega)
    have next : (j + 1).val = (j.val + 1) % (k + 3) := by
      rw [Fin.val_add, Fin.val_one]
    rw [next]
    by_cases hlast : j.val + 1 = k + 3
    · rw [hlast, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
      rwa [hlast.trans hk, SimpleGraph.Walk.getVert_length] at hadj
    · rwa [Nat.mod_eq_of_lt (by omega)]
  apply h
  refine ⟨⟨k, vert, inj, link⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (p.getVert j.val).property

section Geometry
variable {L M : Set E2}

private def diff (R : ReducedBasis2 L) := R.v - R.w

private def lines (R : ReducedBasis2 L) : Set (Set E2) := {line R.w, line (diff R)}

private lemma line_cases {a b : E2} (h : line a = line b) : a = b ∨ a = -b := by
  have hm : a ∈ line b := h ▸ (show a ∈ line a from Or.inl rfl)
  exact hm

private lemma line_neg (a : E2) : line (-a) = line a := by
  simp only [line, neg_neg, Set.pair_comm (-a) a]

private lemma inner_half {R : ReducedBasis2 L} (s : Size R x y) :
    ⟪R.v, R.w⟫_ℝ = ‖R.v‖ ^ 2 / 2 := by
  have h := norm_sub_sq_real R.v R.w
  rw [norm_sub_rev] at h
  linarith [s.second, s.third]

private def reverseBoth (R : ReducedBasis2 L) : ReducedBasis2 L where
  v := -R.v
  w := -R.w
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    apply LinearIndependent.pair_iff.mp R.indep a b
    rwa [smul_neg, smul_neg, ← neg_add, neg_eq_zero] at h
  gen := by
    refine Eq.trans ?_ R.gen
    ext z
    constructor <;> rintro ⟨n, rfl⟩ <;> exact ⟨-n, by simp [shift2]⟩
  v_pos := by simpa using R.v_pos
  le_vw := by simpa using R.le_vw
  inner_nonneg := by simpa using R.inner_nonneg
  inner_le_half := by simpa using R.inner_le_half

/-- Exchanging the two long vectors keeps their sum fixed. -/
private def exchange (R : ReducedBasis2 L) (s : Size R x y) : ReducedBasis2 L where
  v := R.v
  w := diff R
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have hz := LinearIndependent.pair_iff.mp R.indep (a + b) (-b) (by
      rw [add_smul, neg_smul, add_assoc, ← sub_eq_add_neg, ← smul_sub]
      exact h)
    exact ⟨by linarith [hz.1, hz.2], by linarith [hz.2]⟩
  gen := by
    refine Eq.trans ?_ R.gen
    ext z
    constructor <;> rintro ⟨n, rfl⟩ <;>
      refine ⟨![n 0 + n 1, -n 1], ?_⟩ <;>
      simp [shift2, diff, add_smul, smul_sub]
    abel
  v_pos := R.v_pos
  le_vw := by
    rw [diff, norm_sub_rev, s.third, ← s.second]
    exact R.le_vw
  inner_nonneg := by
    rw [diff, inner_sub_right, real_inner_self_eq_norm_sq, inner_half s]
    linarith [sq_nonneg ‖R.v‖]
  inner_le_half := by
    rw [diff, inner_sub_right, real_inner_self_eq_norm_sq, inner_half s]
    linarith

private lemma reversed {R : ReducedBasis2 L} (s : Size R x y) :
    Size (reverseBoth R) x y ∧ lines (reverseBoth R) = lines R := by
  have hd : diff (reverseBoth R) = -diff R := by
    change -R.v - -R.w = -(R.v - R.w)
    abel
  refine ⟨⟨by simpa [reverseBoth] using s.first, by simpa [reverseBoth] using s.second,
    ?_⟩, ?_⟩
  · rw [norm_sub_rev, ← diff, hd, norm_neg, diff, norm_sub_rev, s.third]
  · rw [lines, hd, line_neg, show (reverseBoth R).w = -R.w from rfl, line_neg]
    rfl

private lemma exchanged {R : ReducedBasis2 L} (s : Size R x y) :
    Size (exchange R s) x y ∧ lines (exchange R s) = lines R := by
  have hd : diff (exchange R s) = R.w := sub_sub_cancel R.v R.w
  refine ⟨⟨s.first, ?_, ?_⟩, ?_⟩
  · change ‖R.v - R.w‖ ^ 2 = y
    rw [norm_sub_rev, s.third]
  · rw [norm_sub_rev, ← diff, hd, s.second]
  · rw [lines, hd]
    exact Set.pair_comm _ _

/-- Orientations preserve the original unordered pair of lines. -/
private abbrev Pick (R : ReducedBasis2 L) (x y : ℝ) :=
  {B : ReducedBasis2 L // Size B x y ∧ lines B = lines R}

private lemma putFirst {R : ReducedBasis2 L} (s : Size R x y) {a : E2}
    (ha : line a ∈ lines R) : ∃ B : Pick R x y, B.val.w = a := by
  have orient : ∀ B : Pick R x y, line a = line B.val.w →
      ∃ C : Pick R x y, C.val.w = a := by
    intro B h
    rcases line_cases h with h | h
    · exact ⟨B, h.symm⟩
    · obtain ⟨hs, hl⟩ := reversed B.property.1
      exact ⟨⟨reverseBoth B.val, hs, hl.trans B.property.2⟩, h.symm⟩
  rcases ha with h | h
  · exact orient ⟨R, s, rfl⟩ h
  · exact orient ⟨exchange R s, exchanged s⟩ h

private def agree (R : ReducedBasis2 L) (B : ReducedBasis2 M) : Prop :=
  R.w = B.w ∨ diff R = diff B

private lemma matchLine {R : ReducedBasis2 L} (s : Size R x y)
    (B : ReducedBasis2 M) {l : Set E2} (hr : l ∈ lines R) (hb : l ∈ lines B) :
    ∃ C : Pick R x y, agree C.val B := by
  rcases hb with rfl | rfl
  · obtain ⟨C, hc⟩ := putFirst s hr
    exact ⟨C, Or.inl hc⟩
  · obtain ⟨C, hc⟩ := putFirst s hr
    obtain ⟨hs, hl⟩ := exchanged C.property.1
    exact ⟨⟨exchange C.val C.property.1, hs, hl.trans C.property.2⟩,
      Or.inr ((sub_sub_cancel C.val.v C.val.w).trans hc)⟩

private lemma long_mem {R : ReducedBasis2 L} (s : Size R x y)
    {l : Set E2} (hl : l ∈ lines R) (a : E2) (ha : a ∈ l) :
    ‖a‖ ^ 2 = y ∧ a ∈ L := by
  suffices ‖a‖ ^ 2 = y ∧ a ∈ Lattice2 ![R.v, R.w] by rwa [R.gen] at this
  rcases hl with rfl | rfl <;> rcases ha with rfl | rfl
  · exact ⟨s.second, ⟨![0, 1], by simp [shift2]⟩⟩
  · exact ⟨by rw [norm_neg, s.second], ⟨![0, -1], by simp [shift2]⟩⟩
  · exact ⟨by rw [diff, norm_sub_rev, s.third],
      ⟨![1, -1], by simp [shift2, diff, sub_eq_add_neg]⟩⟩
  · exact ⟨by rw [norm_neg, diff, norm_sub_rev, s.third],
      ⟨![-1, 1], by simp [shift2, diff, sub_eq_neg_add]⟩⟩

/-- Once one long vector matches, a second common line cannot carry opposite signs. -/
private lemma obtuse {R : ReducedBasis2 L} (s : Size R x y) (hxy : x < y) :
    ⟪R.w, diff R⟫_ℝ < 0 := by
  rw [diff, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm, inner_half s]
  linarith [s.first, s.second, sq_nonneg ‖R.v‖]

private lemma distinct {R : ReducedBasis2 L} (s : Size R x y) (hxy : x < y) :
    line R.w ≠ line (diff R) := by
  intro he
  rcases line_cases he with h | h
  · have hn := obtuse s hxy
    rw [← h, real_inner_self_eq_norm_sq] at hn
    exact (sq_nonneg _).not_gt hn
  · have hv : R.v = 0 := by
      have : R.w + diff R = 0 := by rw [h, neg_add_cancel]
      unfold diff at this
      simpa using this
    exact (norm_pos_iff.mp R.v_pos) hv

private lemma coherent {R : ReducedBasis2 L} {B : ReducedBasis2 M}
    (s : Size R x y) (t : Size B x y) (hxy : x < y) (h : agree R B) :
    (line R.w = line B.w → R.w = B.w) ∧
    (line (diff R) = line (diff B) → diff R = diff B) ∧
    line R.w ≠ line (diff B) := by
  have hn := obtuse s hxy
  have hm := obtuse t hxy
  rcases h with hw | hd
  · refine ⟨fun _ => hw, ?_, hw.symm ▸ distinct t hxy⟩
    intro he
    apply (line_cases he).resolve_right
    intro hop
    rw [hw, hop, inner_neg_right] at hn
    linarith
  · refine ⟨?_, fun _ => hd, hd ▸ distinct s hxy⟩
    intro he
    apply (line_cases he).resolve_right
    intro hop
    rw [hd, hop, inner_neg_left] at hn
    linarith

end Geometry

/-- Consistent signs and roles on the two long directions, chosen component by component. -/
public theorem zSigns : ZIII := by
  classical
  intro x y _ hxy _ F _ shape acyclic
  let R (T : F) := (shape T.val T.property).choose
  have size (T : F) : Size (R T) x y := (shape T.val T.property).choose_spec
  let G : SimpleGraph F := {
    Adj := fun S T => S ≠ T ∧ ∃ l, l ∈ lines (R S) ∧ l ∈ lines (R T)
    symm := ⟨fun _ _ ⟨hne, l, hs, ht⟩ => ⟨hne.symm, l, ht, hs⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have forest : G.IsAcyclic := by
    refine forest_of_no_cycle G ?_ acyclic
    rintro S T ⟨_, l, hs, ht⟩
    have ne : l.Nonempty := by
      rcases hs with rfl | rfl
      · exact ⟨(R S).w, Or.inl rfl⟩
      · exact ⟨diff (R S), Or.inl rfl⟩
    obtain ⟨a, ha⟩ := ne
    obtain ⟨ha₂, haS⟩ := long_mem (size S) hs a ha
    exact ⟨a, ha₂, haS, (long_mem (size T) ht a ha).2⟩
  let A (T : F) := Pick (R T) x y
  have move : ∀ {S T}, G.Adj S T → ∀ B : A T, ∃ C : A S, agree C.val B.val := by
    rintro S T ⟨_, l, hs, ht⟩ B
    exact matchLine (size S) B.val hs (by rwa [B.property.2])
  let step : ∀ {S T}, G.Adj S T → A T → A S := fun h B => (move h B).choose
  obtain ⟨f, hf⟩ := propagate (A := A) forest (fun T => ⟨R T, size T, rfl⟩) step
  have aligned (S T : F) (l : Set E2)
      (hs : l ∈ lines (f S).val) (ht : l ∈ lines (f T).val) :
      agree (f S).val (f T).val := by
    by_cases he : S = T
    · subst T
      exact Or.inl rfl
    rw [(f S).property.2] at hs
    rw [(f T).property.2] at ht
    have h : G.Adj S T := ⟨he, l, hs, ht⟩
    rcases hf h with hst | hts
    · rw [hst]
      exact (move h (f T)).choose_spec
    · rw [hts]
      exact Or.imp Eq.symm Eq.symm (move h.symm (f S)).choose_spec
  refine ⟨⟨fun T => (f T).val, fun T => (f T).property.1, ?_, ?_, ?_⟩⟩
  · intro S T he
    have ha := aligned S T (line (f S).val.w) (Or.inl rfl) (Or.inl he)
    exact (coherent (f S).property.1 (f T).property.1 hxy ha).1 he
  · intro S T he
    have ha := aligned S T (line (diff (f S).val)) (Or.inr rfl) (Or.inr he)
    exact (coherent (f S).property.1 (f T).property.1 hxy ha).2.1 he
  · intro S T he
    have ha := aligned S T (line (f S).val.w) (Or.inl rfl) (Or.inr he)
    exact (coherent (f S).property.1 (f T).property.1 hxy ha).2.2 he

end Layers.LongPair
