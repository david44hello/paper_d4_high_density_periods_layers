-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Roles
public import Layers.Shared
public import Layers.CycleVerification

@[expose] public section
noncomputable section

namespace Layers
open FourierGaps Real FourierTransform
open scoped InnerProductSpace SchwartzMap Classical ComplexConjugate

/-!
## Section 8.1. Two longer vectors of equal length

We index types by their reciprocal lattices. The vertices used to record a
cycle below are the types in cyclic order, with consecutive types sharing
a longer line. Multiplicity of layers never creates a new vertex.
-/

namespace LongPair

variable {X : Config} {D : PlanarLayerDecomp X} {i : D.Layer}
variable {u x y : ℝ} {L M N : Set E2} {a : E2}

theorem parameters (hA : Areas D 2) (hs : ¬ Short D) (hi : √3 ≤ area2 (D.basis i))
    (R : ReducedBasis2 (DualLattice2 (D.basis i)))
    (ha : area2 ![R.v, R.w] = (area2 (D.basis i))⁻¹)
    (hxy : ‖R.v‖ ^ 2 < ‖R.w‖ ^ 2) (hyz : ‖R.w‖ ^ 2 = ‖R.v - R.w‖ ^ 2) :
    Parameters (area2 (D.basis i) / 2) (‖R.v‖ ^ 2) (‖R.w‖ ^ 2) := by
  have hx : 1 / 2 < ‖R.v‖ ^ 2 := lt_of_not_ge fun h => hs ⟨i, _, R.hasSq_v, h⟩
  let u := area2 (D.basis i) / 2
  have hu : 0 < u := half_pos (abs_pos.mpr (det2_ne_zero_of_indep (D.indep i)))
  have hd := (reduced_det_identity R u hu (by
    rw [ha, show 2 * u = area2 (D.basis i) by unfold u; ring, one_div])).2.2.2
  rw [← hyz, add_sub_cancel_right] at hd
  refine ⟨hx, hxy, ?_, by linarith, by linarith [hA i], hd⟩
  have hlu : √3 / 2 ≤ u := by unfold u; linarith
  have hsq : 3 / 4 ≤ u ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3,
      pow_le_pow_left₀ (by positivity) hlu 2]
  have hub : u ^ (-2 : ℤ) ≤ 4 / 3 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  rw [hd] at hub
  nlinarith only [hub, mul_nonneg (sub_nonneg.mpr hx.le)
    (show 0 ≤ 4 * ‖R.w‖ ^ 2 - ‖R.v‖ ^ 2 - 1 / 2 by linarith)]

/-- Transport the entire reduced basis, allowing either orientation. -/
theorem shape_of_congruent {b c : Frame2} (h : Congruent b c)
    {R : ReducedBasis2 (DualLattice2 b)} (hr : Size R x y) : Shape (DualLattice2 c) x y := by
  obtain ⟨T, ht⟩ := h
  have he : ![T R.v, T R.w] = T ∘ ![R.v, R.w] := by funext j; fin_cases j <;> rfl
  have hgen : Lattice2 ![T R.v, T R.w] = DualLattice2 c := by
    rw [he, rotated_frame, R.gen]
    ext a
    obtain ⟨a, rfl⟩ := T.surjective a
    rw [transport_label ht]
    exact T.injective.mem_set_image
  let S : ReducedBasis2 (DualLattice2 c) :=
    { v := T R.v
      w := T R.w
      indep := by rw [he]; exact R.indep.map' T.toLinearEquiv.toLinearMap T.toLinearEquiv.ker
      gen := hgen
      v_pos := by rw [T.norm_map]; exact R.v_pos
      le_vw := by simpa using R.le_vw
      inner_nonneg := by rw [T.inner_map_map]; exact R.inner_nonneg
      inner_le_half := by rw [T.inner_map_map, T.norm_map]; exact R.inner_le_half }
  refine ⟨S, ?_, ?_, ?_⟩
  · simpa [S] using hr.first
  · simpa [S] using hr.second
  · simpa [S, ← map_sub] using hr.third

/-! ### Incidences of the two lengths -/

theorem Parameters.short (p : Parameters u x y) : x < 1 := by
  linarith [p.strict, p.upper]

theorem Parameters.long (p : Parameters u x y) : y < 1 := by
  linarith [p.upper]

theorem ne_zero_of_sq {d : ℝ} (ha : ‖a‖ ^ 2 = d) (h : 1 / 2 < d) : a ≠ 0 := by
  intro e
  rw [e, norm_zero] at ha
  linarith

theorem Parameters.label (p : Parameters u x y) (ha : ‖a‖ ^ 2 = x ∨ ‖a‖ ^ 2 = y) :
    a ≠ 0 ∧ ‖a‖ < 1 := by
  rcases ha with h | h
  · exact ⟨ne_zero_of_sq h p.lower, by nlinarith [p.short]⟩
  · exact ⟨ne_zero_of_sq h (p.lower.trans p.strict), by nlinarith [p.long]⟩

theorem Size.short_line {R : ReducedBasis2 L} (r : Size R x y) (p : Parameters u x y)
    (ha : a ∈ L) (he : ‖a‖ ^ 2 = x) : Marks.line a = Marks.line R.v := by
  have hl : 1 / 2 < ‖R.v‖ ^ 2 := r.first.symm ▸ p.lower
  have ha1 : ‖a‖ < 1 := by nlinarith [p.short]
  apply Marks.line_eq_iff.mpr
  rcases short_vectors_in_reduced R hl ha (ne_zero_of_sq he p.lower) ha1 with
    e | e | e | e | e | e
  · exact .inl e
  · exact .inr e
  all_goals
    rw [e] at he
    simp only [norm_neg, r.second, r.third] at he
    exact (p.strict.ne he.symm).elim

theorem Size.long_lines {R : ReducedBasis2 L} (r : Size R x y) (p : Parameters u x y)
    (ha : a ∈ L) (he : ‖a‖ ^ 2 = y) :
    Marks.line a = Marks.line R.w ∨ Marks.line a = Marks.line (R.w - R.v) := by
  have hl : 1 / 2 < ‖R.v‖ ^ 2 := r.first.symm ▸ p.lower
  have ha1 : ‖a‖ < 1 := by nlinarith [p.long]
  rw [Marks.line_eq_iff, Marks.line_eq_iff]
  rcases short_vectors_in_reduced R hl ha (ne_zero_of_sq he (p.lower.trans p.strict)) ha1 with
    e | e | e | e | e | e
  · exact (p.strict.ne (by rwa [e, r.first] at he)).elim
  · exact (p.strict.ne (by rwa [e, norm_neg, r.first] at he)).elim
  · exact .inl (.inl e)
  · exact .inl (.inr e)
  · exact .inr (.inl e)
  · exact .inr (.inr e)

private theorem det_injective {b c : E2} (ha : a ≠ 0)
    (hi : ⟪a, b⟫_ℝ = ⟪a, c⟫_ℝ) (hd : det2 ![a, b] = det2 ![a, c]) : b = c := by
  have hz : det2 ![a, b - c] = 0 := by
    simp [det2] at hd ⊢
    linear_combination hd
  have he := det2_sq_eq a (b - c)
  rw [hz, inner_sub_right, hi, sub_self] at he
  by_contra hne
  have hp := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  linarith

/-- The second generator with a prescribed norm and projection has only
two choices, distinguished by the sign of its determinant. -/
private theorem fixed_projection {b c : E2} (ha : a ≠ 0) (hn : ‖b‖ ^ 2 = ‖c‖ ^ 2)
    (hi : ⟪a, b⟫_ℝ = ⟪a, c⟫_ℝ) :
    b = c ∨ det2 ![a, b] = -det2 ![a, c] := by
  have hd : det2 ![a, b] ^ 2 = det2 ![a, c] ^ 2 := by
    rw [det2_sq_eq, det2_sq_eq, hn, hi]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with h | h
  · exact .inl (det_injective ha hi h)
  · exact .inr h

private theorem neg_basis (a b : E2) : Lattice2 ![-a, -b] = Lattice2 ![a, b] := by
  simpa using lattice2_unimodular ![a, b] (-1) 0 0 (-1) (by norm_num)

private theorem Shape.short_basis (s : Shape L x y) (p : Parameters u x y)
    (ha : a ∈ L) (he : ‖a‖ ^ 2 = x) :
    ∃ b, Lattice2 ![a, b] = L ∧ ‖b‖ ^ 2 = y ∧ 2 * ⟪a, b⟫_ℝ = x := by
  obtain ⟨R, r⟩ := s
  have hi : 2 * ⟪R.v, R.w⟫_ℝ = x := by
    have h := r.third
    rw [norm_sub_rev, norm_sub_sq_real, r.first, r.second] at h
    linarith
  rcases Marks.line_eq_iff.mp (r.short_line p ha he) with rfl | rfl
  · exact ⟨R.w, R.gen, r.second, hi⟩
  · exact ⟨-R.w, (neg_basis _ _).trans R.gen, by rw [norm_neg, r.second], by simpa using hi⟩

/-- The two choices at the shorter label generate the same lattice,
since reflection replaces the companion by its complement. -/
theorem short_type (p : Parameters u x y) (s : Shape L x y) (t : Shape M x y)
    (ha : a ∈ L) (hb : a ∈ M) (he : ‖a‖ ^ 2 = x) : L = M := by
  obtain ⟨b, hL, hn, hi⟩ := s.short_basis p ha he
  obtain ⟨c, hM, hm, hj⟩ := t.short_basis p hb he
  rw [← hL, ← hM]
  have ha0 := ne_zero_of_sq he p.lower
  rcases fixed_projection ha0 (hn.trans hm.symm) (by linarith) with e | hd
  · rw [e]
  have heq : b = a - c := by
    apply det_injective ha0
    · rw [inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    · simp [det2] at hd ⊢
      linear_combination hd
  rw [heq]
  simpa [sub_eq_add_neg] using lattice2_unimodular ![a, c] 1 0 1 (-1) (by norm_num)

private theorem Shape.long_basis (s : Shape L x y) (p : Parameters u x y)
    (ha : a ∈ L) (he : ‖a‖ ^ 2 = y) :
    ∃ b, Lattice2 ![a, b] = L ∧ ‖b‖ ^ 2 = x ∧ 2 * ⟪a, b⟫_ℝ = x := by
  obtain ⟨R, r⟩ := s
  have hi : 2 * ⟪R.w, R.v⟫_ℝ = x := by
    have h := r.third
    rw [norm_sub_sq_real, r.first, r.second] at h
    linarith
  have hw : Lattice2 ![R.w, R.v] = L := by
    refine Eq.trans ?_ R.gen
    simpa using lattice2_unimodular ![R.v, R.w] 0 1 1 0 (by norm_num)
  have hd : Lattice2 ![R.w - R.v, -R.v] = L := by
    refine Eq.trans ?_ R.gen
    simpa [sub_eq_neg_add] using lattice2_unimodular ![R.v, R.w] (-1) 1 (-1) 0 (by norm_num)
  have hj : 2 * ⟪R.w - R.v, -R.v⟫_ℝ = x := by
    rw [inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, r.first]
    linarith
  rcases r.long_lines p ha he with h | h
  · rcases Marks.line_eq_iff.mp h with rfl | rfl
    · exact ⟨R.v, hw, r.first, hi⟩
    · exact ⟨-R.v, (neg_basis _ _).trans hw, by rw [norm_neg, r.first], by simpa using hi⟩
  · rcases Marks.line_eq_iff.mp h with rfl | rfl
    · exact ⟨-R.v, hd, by rw [norm_neg, r.first], hj⟩
    · exact ⟨- -R.v, (neg_basis _ _).trans hd, by simp [r.first],
        by rw [inner_neg_left, inner_neg_right, neg_neg]; exact hj⟩

/-- Each longer direction is incident to at most two types. -/
theorem long_types (p : Parameters u x y) (s : Shape L x y) (t : Shape M x y)
    (w : Shape N x y) (hne : L ≠ M) (ha : a ∈ L) (hb : a ∈ M) (hc : a ∈ N)
    (he : ‖a‖ ^ 2 = y) : N = L ∨ N = M := by
  obtain ⟨b, hL, hn, hi⟩ := s.long_basis p ha he
  obtain ⟨c, hM, hm, hj⟩ := t.long_basis p hb he
  obtain ⟨d, hN, hk, ht⟩ := w.long_basis p hc he
  have ha0 := ne_zero_of_sq he (p.lower.trans p.strict)
  rcases fixed_projection ha0 (hk.trans hn.symm) (by linarith) with e | hdb
  · exact .inl (by rw [← hN, ← hL, e])
  rcases fixed_projection ha0 (hk.trans hm.symm) (by linarith) with e | hdc
  · exact .inr (by rw [← hN, ← hM, e])
  have hbc := det_injective ha0 (b := b) (c := c) (by linarith) (neg_inj.mp (hdb.symm.trans hdc))
  exact (hne (by rw [← hL, ← hM, hbc])).elim

private theorem Shape.mem_of_line (s : Shape L x y) {b : E2} (hb : b ∈ L)
    (he : Marks.line a = Marks.line b) : a ∈ L := by
  rcases Marks.line_eq_iff.mp he with rfl | rfl
  · exact hb
  obtain ⟨R, _⟩ := s
  rw [← R.gen] at hb ⊢
  obtain ⟨n, rfl⟩ := hb
  exact ⟨-n, by simp [shift2, add_comm]⟩

private theorem neighbors {n : ℕ} (j : Fin (n + 3)) :
    j - 1 ≠ j ∧ j ≠ j + 1 ∧ j - 1 ≠ j + 1 := by
  have h1 : (1 : Fin (n + 3)) ≠ 0 := by
    intro h
    have e := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (show 1 < n + 3 by omega)] at e
  have h2 : (1 : Fin (n + 3)) + 1 ≠ 0 := by
    intro h
    have e := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n + 3 by omega),
      Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at e
  refine ⟨fun h => h1 ?_, fun h => h1 ?_, fun h => h2 ?_⟩
  · calc
      1 = j - (j - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  · calc
      1 = j + 1 - j := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  · calc
      1 + 1 = j + 1 - (j - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm

/-- Isolation within the class. At a type on the cycle both possible
longer directions already have two incident types on that cycle. -/
theorem Cycle.closed (C : Cycle y) (p : Parameters u x y)
    (hC : ∀ T ∈ Set.range C.vertex, Shape T x y)
    (hL : L ∈ Set.range C.vertex) (hM : Shape M x y)
    (ha : a ∈ L) (hb : a ∈ M) (he : ‖a‖ ^ 2 = x ∨ ‖a‖ ^ 2 = y) :
    M ∈ Set.range C.vertex := by
  rcases he with he | he
  · rwa [← short_type p (hC L hL) hM ha hb he]
  obtain ⟨j, rfl⟩ := hL
  have types (k) := hC _ (Set.mem_range_self k)
  have ⟨hprev, hnext, hpn⟩ := neighbors j
  have ⟨b, eb, bp, bj⟩ := C.link (j - 1)
  rw [sub_add_cancel] at bj
  have ⟨c, ec, cj, cn⟩ := C.link j
  have hbc : Marks.line b ≠ Marks.line c := by
    intro e
    have bn := (types (j + 1)).mem_of_line cn e
    rcases long_types p (types (j - 1)) (types j) (types (j + 1))
      (C.distinct.ne hprev) bp bj bn eb with h | h
    · exact C.distinct.ne hpn h.symm
    · exact C.distinct.ne hnext h.symm
  have hdir : Marks.line a = Marks.line b ∨ Marks.line a = Marks.line c := by
    obtain ⟨R, r⟩ := types j
    have h₁ := r.long_lines p ha he
    have h₂ := r.long_lines p bj eb
    have h₃ := r.long_lines p cj ec
    grind
  rcases hdir with e | e
  · have ap := (types (j - 1)).mem_of_line bp e
    rcases long_types p (types (j - 1)) (types j) hM (C.distinct.ne hprev) ap ha hb he with h | h
    · exact ⟨j - 1, h.symm⟩
    · exact ⟨j, h.symm⟩
  · have an := (types (j + 1)).mem_of_line cn e
    rcases long_types p (types j) (types (j + 1)) hM (C.distinct.ne hnext) ha an hb he with h | h
    · exact ⟨j, h.symm⟩
    · exact ⟨j + 1, h.symm⟩

/-! ### Propagated signs and the three occurrence sets -/

variable {F : Set (Set E2)}

/-- A directed role occupies the full occurrence set of every label it uses. -/
structure Role (F : Set (Set E2)) (d : ℝ) where
  label : F → E2
  sq : ∀ T, ‖label T‖ ^ 2 = d
  mem : ∀ T, label T ∈ T.val
  full : ∀ S T : F, label S ∈ T.val → label T = label S

namespace Signed

variable (B : Signed F x y) (p : Parameters u x y)

include p in
private theorem alternatives (T : F) (ha : a ∈ T.val) (he : ‖a‖ ^ 2 = y) :
    Marks.line a = Marks.line (B.basis T).w ∨
    Marks.line a = Marks.line ((B.basis T).v - (B.basis T).w) := by
  have h := (B.size T).long_lines p ha he
  exact h.imp_right fun e => e.trans (Marks.line_eq_iff.mpr (.inr (by rw [neg_sub])))

def first (B : Signed F x y) (p : Parameters u x y) : Role F x where
  label T := (B.basis T).v
  sq T := (B.size T).first
  mem T := (B.basis T).gen.subset ⟨![1, 0], by simp [shift2]⟩
  full S T h := by
    have hs : (B.basis S).v ∈ S.val := (B.basis S).gen.subset ⟨![1, 0], by simp [shift2]⟩
    have e : S = T := Subtype.ext (short_type p ⟨_, B.size S⟩ ⟨_, B.size T⟩ hs h (B.size S).first)
    rw [e]

def second (B : Signed F x y) (p : Parameters u x y) : Role F y where
  label T := (B.basis T).w
  sq T := (B.size T).second
  mem T := (B.basis T).gen.subset ⟨![0, 1], by simp [shift2]⟩
  full S T h := by
    rcases B.alternatives p T h (B.size S).second with he | he
    · exact (B.sameW S T he).symm
    · exact (B.separate S T he).elim

def difference (B : Signed F x y) (p : Parameters u x y) : Role F y where
  label T := (B.basis T).v - (B.basis T).w
  sq T := by rw [norm_sub_rev]; exact (B.size T).third
  mem T := (B.basis T).gen.subset ⟨![1, -1], by simp [shift2, sub_eq_add_neg]⟩
  full S T h := by
    have he : ‖(B.basis S).v - (B.basis S).w‖ ^ 2 = y := by
      rw [norm_sub_rev]; exact (B.size S).third
    rcases B.alternatives p T h he with h' | h'
    · exact (B.separate T S h'.symm).elim
    · exact (B.sameD S T h').symm

end Signed

def types (D : PlanarLayerDecomp X) (i : D.Layer) : Set (Set E2) :=
  Set.range (fun j : Chosen D i => DualLattice2 (D.basis j.val))

def typeAt (j : Chosen D i) : types D i := ⟨DualLattice2 (D.basis j.val), j, rfl⟩

/-- Label one site in each layer to inherit countability from the local
finiteness of the original configuration. -/
theorem countable_types (D : PlanarLayerDecomp X) (i : D.Layer) : (types D i).Countable := by
  have hu : (Set.univ : Set X.Site).Countable := by
    refine (Set.countable_iUnion (fun n : ℕ => (X.finite n).countable)).mono ?_
    intro j _
    obtain ⟨n, hn⟩ := exists_nat_gt ‖X.pos j‖
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  let _ : Countable X.Site := Set.countable_univ_iff.mp hu
  have hf : Function.Injective (fun j : Chosen D i => D.label (j.val, 0)) :=
    fun _ _ h => Subtype.ext (congrArg Prod.fst (D.label.injective h))
  let _ : Countable (Chosen D i) := hf.countable
  exact Set.countable_range _

theorem all_shapes {R : ReducedBasis2 (DualLattice2 (D.basis i))} (r : Size R x y) :
    ∀ T ∈ types D i, Shape T x y := by
  rintro _ ⟨j, rfl⟩
  exact shape_of_congruent j.property r

variable {P : Type} {d : ℝ}

def Role.mark (A : Role (types D i) d) (j : Chosen D i) : ℂ :=
  Marks.chi (D.offset j.val) (A.label (typeAt j))

/-- Sum the identities for individual directed labels. In particular the
argument does not treat either longer line as unique at its length. -/
theorem Role.gap (A : Role (types D i) d) (hd : 1 / 2 < d) (hd' : d < 1)
    (hH : Horizontal) (hX : Exact X) (hA : Areas D 2) (hx : Exclusive D i) :
    Gap (samePositions D i) d A.mark := by
  intro φ ht
  let key (j : Chosen D i) := A.label (typeAt j)
  let g (j : Chosen D i) := (𝓕 φ) (samePositions D i j) * A.mark j
  have hf : Summable (fun j : Chosen D i => (𝓕 φ) (samePositions D i j)) :=
    (hH hX D hA φ).1.subtype _
  have hg : Summable g := by
    apply Summable.of_norm_bounded hf.norm
    intro j
    simp [g, Role.mark]
  have hzero (a : E2) : (∑' j : key ⁻¹' {a}, g j) = 0 := by
    by_cases he : ∃ j, key j = a
    · obtain ⟨k, rfl⟩ := he
      have hs : ‖key k‖ ^ 2 = d := A.sq (typeAt k)
      have eq : key ⁻¹' {key k} = {j : Chosen D i | key k ∈ DualLattice2 (D.basis j.val)} := by
        ext j
        change key j = key k ↔ key k ∈ (typeAt j).val
        exact ⟨fun e => e ▸ A.mem (typeAt j), A.full (typeAt k) (typeAt j)⟩
      have hz : HasSum (fun j : key ⁻¹' {key k} =>
          (𝓕 φ) (D.transverse j.val.val) * Marks.chi (D.offset j.val.val) (key k)) 0 := by
        rw [eq]
        exact selected_sum hH hX hA hx (ne_zero_of_sq hs hd) (by nlinarith) (by rwa [hs])
      refine (hz.congr_fun (g := fun j : key ⁻¹' {key k} => g j.val) fun j => ?_).tsum_eq
      have hj : key j.val = key k := j.property
      change (𝓕 φ) (D.transverse j.val.val) * Marks.chi (D.offset j.val.val) (key j.val) = _
      rw [hj]
    · have : IsEmpty (key ⁻¹' {a}) := ⟨fun j => he ⟨j, j.property⟩⟩
      exact tsum_empty
  have hsum := hg.hasSum.tsum_fiberwise key
  simp only [hzero] at hsum
  exact (hsum.unique hasSum_zero) ▸ hg.hasSum

/-! ### Selected sampling and the acyclic branch -/

open MeasureTheory

theorem selected (e : P ↪ D.Layer) (hn : Nonempty P)
    (hc : ∀ j, Congruent (D.basis i) (D.basis (e j))) :
    Selected D e (area2 (D.basis i) / 2) := by
  let u := area2 (D.basis i) / 2
  have hp : 0 < u := half_pos (abs_pos.mpr (det2_ne_zero_of_indep (D.indep i)))
  have harea (j : P) : area2 (D.basis (e j)) / 2 = u := by
    rw [← (hc j).area_eq]
  have hm (s : Finset P) : (∑ j ∈ s, weight D e j) = (s.card : ℝ) / u := by
    simp [weight, harea, div_eq_mul_inv]
  refine ⟨hn, harea, hm, fun s hs => ?_⟩
  have hc' : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  rw [hm]
  change _ = u
  field_simp

def includeChosen (D : PlanarLayerDecomp X) (i : D.Layer) : Chosen D i ↪ D.Layer :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Z II §§1–2 with Y II–III for two arbitrary unimodular marks on an
injected subset of equal-weight layers. Only the full configuration is
assumed to have the ordinary gap. All three scalar gaps are tested on
the subset. -/
structure ZIISampling : Prop where
  /-- Z II §1. Transverse sites are simple, and a nonempty finite sum
  with nonzero coefficients cannot vanish on an open frequency disk. -/
  infinite : ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ {P : Type} (e : P ↪ D.Layer), Nonempty P → ∀ {d : ℝ}, d < 1 →
    ∀ m : P → ℂ, (∀ j, ‖m j‖ = 1) → Gap (D.transverse ∘ e) d m → Infinite P
  sample : ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ {P : Type} (e : P ↪ D.Layer) {u x y : ℝ}, Selected D e u → Infinite P →
    1 / 2 < x → x < y → y < 1 →
    ∀ U V : P → ℂ, (∀ j, ‖U j‖ = 1) → (∀ j, ‖V j‖ = 1) →
    Gap (D.transverse ∘ e) x U → Gap (D.transverse ∘ e) y V →
    Gap (D.transverse ∘ e) y (fun j => U j * conj (V j)) →
    ∃ A B C : Measure E2, Tests u x y y A B C

theorem tests_impossible (hY : YGeometry) (p : Parameters u x y)
    {A B C : Measure E2} (t : Tests u x y y A B C) : False := by
  have hd : u ^ (-2 : ℤ) = 4 * x * y - (x + y - y) ^ 2 := by
    rw [add_sub_cancel_right, p.det]
  have hsum : y ≤ x + y := by linarith [p.lower]
  rcases hY.boxes p.lower.le p.strict.le le_rfl hsum p.minArea p.maxArea hd A B C t with
    ⟨hl, hh⟩ | hb
  · linarith
  have hy : 0 < 1 - y := sub_pos.mpr p.long
  have hk : 0 < radius y := Real.sqrt_pos.mpr (lt_max_of_lt_right hy)
  have hk' : radius y ≤ 1 := by
    rw [radius, max_eq_right hy.le, Real.sqrt_le_iff]
    constructor <;> linarith [p.lower, p.strict]
  have ht := t.joint (radius y / 2) (half_pos hk) (by linarith) (by linarith)
  obtain ⟨hx, hy', _⟩ := hY.triangle p.strict.le le_rfl hb p.minArea p.maxArea hd
    A B t.first t.second ht
  exact p.strict.ne (hx.trans hy'.symm)

theorem acyclic_impossible (hH : Horizontal) (hIII : ZIII) (hII : ZIISampling)
    (hY : YGeometry) (hX : Exact X) (hA : Areas D 2) (hex : Exclusive D i)
    (p : Parameters (area2 (D.basis i) / 2) x y)
    (hF : ∀ T ∈ types D i, Shape T x y)
    (hn : ¬ ∃ C : Cycle y, Set.range C.vertex ⊆ types D i) : False := by
  obtain ⟨B⟩ := hIII p.lower p.strict p.upper _ (countable_types D i) hF hn
  let U := B.first p
  let V := B.second p
  let W := B.difference p
  have hu := U.gap p.lower p.short hH hX hA hex
  have hv := V.gap (p.lower.trans p.strict) p.long hH hX hA hex
  have hw := W.gap (p.lower.trans p.strict) p.long hH hX hA hex
  have hprod : (fun j => U.mark j * conj (V.mark j)) = W.mark := by
    funext j
    exact (Marks.chi_sub (D.offset j.val) (B.basis (typeAt j)).v (B.basis (typeAt j)).w).symm
  have hs := selected (i := i) (includeChosen D i) ⟨⟨i, Congruent.refl _⟩⟩ (fun j => j.property)
  have hinf := hII.infinite hX D hA (includeChosen D i) hs.occurs p.short U.mark
    (fun _ => Marks.norm_chi _ _) hu
  obtain ⟨A, A', C, ht⟩ := hII.sample hX D hA _ hs hinf p.lower p.strict p.long U.mark V.mark
    (fun _ => Marks.norm_chi _ _) (fun _ => Marks.norm_chi _ _) hu hv (by rwa [hprod])
  exact tests_impossible hY p ht

/-! ### The subfamily on a cycle -/

/-- A single used label with a positive gap is enough for infinitude
of the set on which the cycle limits will be taken. -/
theorem infinite_of_label (hII : ZIISampling) (hX : Exact X) (hA : Areas D 2)
    (e : P ↪ D.Layer) (j : P) (hj : a ∈ dual D e j) (ha : ‖a‖ ^ 2 < 1)
    (hg : LabelGap D e a) : Infinite P := by
  let Q := {k : P // a ∈ dual D e k}
  let f : Q ↪ D.Layer := ⟨fun k => e k.val, fun _ _ h => Subtype.ext (e.injective h)⟩
  let _ : Infinite Q := hII.infinite hX D hA f ⟨⟨j, hj⟩⟩ ha
    (fun k => Marks.chi (D.offset (f k)) a) (fun _ => Marks.norm_chi _ _) hg
  exact Infinite.of_injective (fun k : Q => k.val) Subtype.val_injective

/-- Restrict a selected identity again, using fullness only for labels
which actually occur on the smaller set. -/
theorem full_gap (hH : Horizontal) (hX : Exact X) (hA : Areas D 2) (hex : Exclusive D i)
    (e : P ↪ D.Layer) (hc : ∀ j, Congruent (D.basis i) (D.basis (e j)))
    (ha : a ≠ 0) (ha1 : ‖a‖ < 1) (hf : Full D e a) : LabelGap D e a := by
  intro φ ht
  let I := {j : P // a ∈ dual D e j}
  let J := {j : Chosen D i // a ∈ DualLattice2 (D.basis j.val)}
  cases isEmpty_or_nonempty I with
  | inl _ => exact hasSum_empty
  | inr h =>
    obtain ⟨q⟩ := h
    let f : I → J := fun j => ⟨⟨e j.val, hc j.val⟩, j.property⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro j k he
        exact Subtype.ext (e.injective (congrArg (fun z : J => z.val.val) he))
      · intro j
        obtain ⟨k, hk⟩ := hf q.val q.property j.val.val j.property
        have hmem : a ∈ dual D e k := by unfold dual; rw [hk]; exact j.property
        exact ⟨⟨k, hmem⟩, Subtype.ext (Subtype.ext hk)⟩
    exact (Equiv.ofBijective f hbij).hasSum_iff.mpr (selected_sum hH hX hA hex ha ha1 ht)

/-- For an occurring ordered pair with a shorter difference, the joint
support is precisely the support of that difference. This is the product
term for the two modulated operators of Z V §2. -/
theorem pair_gap (p : Parameters u x y) (e : P ↪ D.Layer)
    (hs : ∀ j, Shape (dual D e j) x y) {b : E2} (he : ‖a - b‖ ^ 2 = x)
    (hg : LabelGap D e (a - b)) : PairGap D e a b := by
  intro φ ht
  by_cases h : ∃ j, a ∈ dual D e j ∧ b ∈ dual D e j
  · obtain ⟨q, hq⟩ := h
    have sub (j) (hj : a ∈ dual D e j ∧ b ∈ dual D e j) : a - b ∈ dual D e j := by
      intro n
      obtain ⟨k, hk⟩ := hj.1 n
      obtain ⟨l, hl⟩ := hj.2 n
      exact ⟨k - l, by rw [inner_sub_left, hk, hl, Int.cast_sub]⟩
    have eq : (fun j => a ∈ dual D e j ∧ b ∈ dual D e j) =
        (fun j => a - b ∈ dual D e j) := by
      funext j
      refine propext ⟨sub j, fun hj => ?_⟩
      rwa [short_type p (hs j) (hs q) hj (sub q hq) he]
    rw [eq]
    simpa only [Marks.chi_sub] using hg φ ht
  · have : IsEmpty {j : P // a ∈ dual D e j ∧ b ∈ dual D e j} :=
      ⟨fun j => h ⟨j.val, j.property⟩⟩
    exact hasSum_empty

namespace Cycle

variable (C : Cycle y)

/-- Exactly those chosen layers whose reciprocal type is a vertex of C. -/
abbrev Sites (D : PlanarLayerDecomp X) (i : D.Layer) :=
  {j : Chosen D i // DualLattice2 (D.basis j.val) ∈ Set.range C.vertex}

def inclusion (D : PlanarLayerDecomp X) (i : D.Layer) : C.Sites D i ↪ D.Layer :=
  ⟨fun j => j.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩

theorem image (hC : Set.range C.vertex ⊆ types D i) :
    Set.range (dual D (C.inclusion D i)) = Set.range C.vertex := by
  apply Set.Subset.antisymm
  · rintro _ ⟨j, rfl⟩
    exact j.property
  · intro L hL
    obtain ⟨j, rfl⟩ := hC hL
    exact ⟨⟨j, hL⟩, rfl⟩

theorem full (hex : Exclusive D i) (p : Parameters u x y)
    (hF : ∀ T ∈ types D i, Shape T x y) (hC : Set.range C.vertex ⊆ types D i)
    (he : ‖a‖ ^ 2 = x ∨ ‖a‖ ^ 2 = y) : Full D (C.inclusion D i) a := by
  intro j hj k hk
  obtain ⟨h0, h1⟩ := p.label he
  have hsel := hex _ j.val.property a ⟨hj, h0⟩ h1 _ hk
  let l : Chosen D i := ⟨k, hsel⟩
  have ht : Shape (DualLattice2 (D.basis k)) x y := hF _ ⟨l, rfl⟩
  have hl := C.closed p (fun T h => hF T (hC h)) j.property ht hj hk he
  exact ⟨⟨l, hl⟩, rfl⟩

end Cycle

theorem cycle_impossible (hH : Horizontal) (hV : ZV) (hII : ZIISampling)
    (hX : Exact X) (hA : Areas D 2)
    (hex : Exclusive D i) (p : Parameters (area2 (D.basis i) / 2) x y)
    (hF : ∀ T ∈ types D i, Shape T x y)
    (C : Cycle y) (hC : Set.range C.vertex ⊆ types D i) : False := by
  let e := C.inclusion D i
  have he : Set.range (dual D e) = Set.range C.vertex := C.image hC
  have hn : Nonempty (C.Sites D i) := by
    have h : C.vertex 0 ∈ Set.range (dual D e) := he.symm ▸ Set.mem_range_self 0
    obtain ⟨j, _⟩ := h
    exact ⟨j⟩
  have hc (j : C.Sites D i) : Congruent (D.basis i) (D.basis (e j)) := j.val.property
  have hs (j : C.Sites D i) : Shape (dual D e j) x y := hF _ ⟨j.val, rfl⟩
  have hg (a : E2) (ha : ‖a‖ ^ 2 = x ∨ ‖a‖ ^ 2 = y) : Full D e a ∧ LabelGap D e a := by
    have hf := C.full hex p hF hC ha
    obtain ⟨h0, h1⟩ := p.label ha
    exact ⟨hf, full_gap hH hX hA hex e hc h0 h1 hf⟩
  have hinf : Infinite (C.Sites D i) := by
    obtain ⟨j⟩ := hn
    obtain ⟨R, r⟩ := hs j
    have hj : R.v ∈ dual D e j := R.gen.subset ⟨![1, 0], by simp [shift2]⟩
    exact infinite_of_label hII hX hA e j hj (r.first.trans_lt p.short)
      (hg R.v (.inl r.first)).2
  apply zVerification p
  apply hV.slots hX D hA e (selected e hn hc) hinf p.lower p.strict p.upper C he hs hg
  intro a b _ _ hd
  exact pair_gap p e hs hd (hg (a - b) (.inl hd)).2

end LongPair

/-- Section 8.1, the repeated longer pair. This step uses the horizontal
identities, sign propagation, ordered-slot bounds, selected sampling and
geometric comparison. Only the slot bounds remain hypotheses of the main
results. The numerical exclusion uses `LongPair.zVerification`. -/
theorem long_pair_rigid (hH : Horizontal) (hIII : LongPair.ZIII) (hV : LongPair.ZV)
    (hII : LongPair.ZIISampling) (hY : LongPair.YGeometry)
    {X : Config} (hX : Exact X) {D : PlanarLayerDecomp X} (hA : Areas D 2)
    (hs : ¬ Short D) {i : D.Layer} (hi : √3 ≤ area2 (D.basis i)) (hex : Exclusive D i)
    (R : ReducedBasis2 (DualLattice2 (D.basis i)))
    (ha : area2 ![R.v, R.w] = (area2 (D.basis i))⁻¹)
    (hxy : ‖R.v‖ ^ 2 < ‖R.w‖ ^ 2) (hyz : ‖R.w‖ ^ 2 = ‖R.v - R.w‖ ^ 2) :
    X.Rigid := by
  have p := LongPair.parameters hA hs hi R ha hxy hyz
  have r : LongPair.Size R (‖R.v‖ ^ 2) (‖R.w‖ ^ 2) :=
    ⟨rfl, rfl, by rw [norm_sub_rev]; exact hyz.symm⟩
  have hF := LongPair.all_shapes r
  exfalso
  by_cases h : ∃ C : LongPair.Cycle (‖R.w‖ ^ 2), Set.range C.vertex ⊆ LongPair.types D i
  · obtain ⟨C, hC⟩ := h
    exact LongPair.cycle_impossible hH hV hII hX hA hex p hF C hC
  · exact LongPair.acyclic_impossible hH hIII hII hY hX hA hex p hF h

end Layers
