-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Roles
public import Layers.Sampling
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter FourierTransform MeasureTheory
open scoped InnerProductSpace Topology Classical SchwartzMap Matrix ComplexConjugate
open Sampling

namespace ShortPair

/-! §8.2. Use the four directed shortest vectors at each occurrence. No choice
of compatible orientations across occurrences is required. -/

variable {x z : ℝ}

/-- Two distinct points on a circle centered at the origin with the same
projection onto a line through the origin are reflections across that line. -/
theorem mirror {a b c : E2} (ha : 0 < ‖a‖ ^ 2) (h : ‖b‖ ^ 2 = ‖c‖ ^ 2)
    (hi : ⟪a,b⟫_ℝ = ⟪a,c⟫_ℝ) (hne : b ≠ c) :
    (‖a‖ ^ 2) • (b + c) = (2 * ⟪a,b⟫_ℝ) • a := by
  have hd : det2 ![a,b] ^ 2 = det2 ![a,c] ^ 2 := by
    rw [det2_sq_eq, det2_sq_eq, h, hi]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hd | hd
  · exfalso
    apply hne
    apply smul_right_injective E2 ha.ne'
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs, PiLp.smul_apply, smul_eq_mul] at hi hd ⊢
    · linear_combination a 0 * hi - a 1 * hd
    · linear_combination a 1 * hi + a 0 * hd
  · ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi hd ⊢
    · linear_combination -a 0 * hi - a 1 * hd
    · linear_combination -a 1 * hi + a 0 * hd

structure Frame (x z : ℝ) where
  v : E2
  w : E2
  hv : ‖v‖ ^ 2 = x
  hw : ‖w‖ ^ 2 = x
  hd : ‖v - w‖ ^ 2 = z
  hx : 1 / 2 < x
  hz : x < z
  hlt : z < x + x

namespace Frame

variable (f : Frame x z)

def labels : Finset E2 := {f.v, -f.v, f.w, -f.w}

def pairs : Finset (E2 × E2) := {(f.v,f.w), (f.w,f.v), (-f.v,-f.w), (-f.w,-f.v)}

theorem basic : f.v ≠ -f.v ∧ f.w ≠ -f.w ∧ f.v ≠ f.w ∧ f.v ≠ -f.w := by
  have hd := f.hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he
    have h := congrArg (fun a : E2 => ⟪a,f.v⟫_ℝ) he
    simp only [inner_neg_left, real_inner_self_eq_norm_sq, f.hv] at h
    linarith [f.hx]
  · intro he
    have h := congrArg (fun a : E2 => ⟪a,f.w⟫_ℝ) he
    simp only [inner_neg_left, real_inner_self_eq_norm_sq, f.hw] at h
    linarith [f.hx]
  · intro he
    rw [he,sub_self,norm_zero] at hd
    linarith [f.hx, f.hz]
  · intro he
    rw [he, norm_sub_sq_real, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq, f.hw] at hd
    linarith [f.hx, f.hlt]

theorem mem {a : E2} : a ∈ f.labels ↔ a = f.v ∨ a = -f.v ∨ a = f.w ∨ a = -f.w := by
  simp [labels]

theorem sq {a : E2} (ha : a ∈ f.labels) : ‖a‖ ^ 2 = x := by
  rcases f.mem.mp ha with rfl|rfl|rfl|rfl <;> simp [f.hv, f.hw]

theorem neg_mem {a : E2} : -a ∈ f.labels ↔ a ∈ f.labels := by
  simp only [mem, neg_eq_iff_eq_neg, neg_neg]
  tauto

theorem size : f.labels.card = 4 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := f.basic
  simp [labels, h₁,h₂,h₃,h₄, neg_eq_iff_eq_neg]

theorem pair_size : f.pairs.card = 4 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := f.basic
  have h₅ : f.w ≠ -f.v := fun h => h₄ (by rw [h,neg_neg])
  simp [pairs, h₁,h₂,h₃,h₄,h₅]

end Frame


namespace Frame
variable (f : Frame x z)

theorem acute {a b : E2} : (a,b) ∈ f.pairs ↔
    a ∈ f.labels ∧ b ∈ f.labels ∧ ‖a-b‖ ^ 2 = z := by
  simp only [pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      simp only [mem, neg_sub_neg, norm_sub_rev f.w f.v, f.hd] <;> tauto
  · rintro ⟨ha,hb,hd⟩
    have hi := f.hd
    rw [norm_sub_sq_real, f.hv, f.hw] at hi
    rcases f.mem.mp ha with rfl|rfl|rfl|rfl <;>
      rcases f.mem.mp hb with rfl|rfl|rfl|rfl <;>
      first | solve | simp
            | (simp only [norm_sub_sq_real, inner_neg_left, inner_neg_right, norm_neg,
                 real_inner_comm f.v f.w, real_inner_self_eq_norm_sq, f.hv, f.hw] at hd
               exfalso
               linarith only [hi,hd,f.hx,f.hz,f.hlt])

theorem shared {a b : E2} (ha : a ∈ f.labels) (hb : b ∈ f.labels)
    (hne : a ≠ b) (hneg : a ≠ -b) : f.labels = {a,-a,b,-b} := by
  apply Finset.eq_of_subset_of_card_le _ _ |>.symm
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, neg_mem, ha,hb,and_self]
  · have hn {d : E2} (hd : d ∈ f.labels) : d ≠ -d := by
      intro he
      have h := congrArg (fun a : E2 => ⟪a,d⟫_ℝ) he
      simp only [inner_neg_left, real_inner_self_eq_norm_sq, f.sq hd] at h
      linarith [f.hx]
    simp [size, hn ha, hn hb, hne,hneg, neg_eq_iff_eq_neg]

theorem diff_mem {a b : E2} (ha : ‖a‖ ^ 2 = x) (hb : ‖b‖ ^ 2 = x)
    (he : a - b = f.v - f.w) : (a,b) ∈ f.pairs := by
  have hd : 0 < ‖a-b‖ ^ 2 := by rw [he,f.hd]; linarith [f.hx,f.hz]
  have h₁ : 2 * ⟪a-b,a⟫_ℝ = ‖a-b‖ ^ 2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm b a,ha,hb]
    ring
  have h₂ : 2 * ⟪a-b,f.v⟫_ℝ = ‖a-b‖ ^ 2 := by
    rw [he,inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,
      real_inner_comm f.w f.v,f.hv,f.hw]
    ring
  by_cases hav : a = f.v
  · have hbw : b = f.w := by rw [hav] at he; exact sub_right_inj.mp he
    simp [pairs,hav,hbw]
  have hm := mirror hd (ha.trans f.hv.symm) (by linarith only [h₁,h₂] :
    ⟪a-b,a⟫_ℝ = ⟪a-b,f.v⟫_ℝ) hav
  rw [h₁] at hm
  have hv : a + f.v = a - b := smul_right_injective E2 hd.ne' hm
  have haw : a = -f.w := by rw [he,add_comm,sub_eq_add_neg] at hv; exact add_left_cancel hv
  have hbv : b = -f.v := by rw [sub_eq_add_neg] at hv; rw [add_left_cancel hv,neg_neg]
  simp [pairs,haw,hbv]

end Frame


/-- The two possible acute partners of a cannot both occur at any site. -/
theorem disjoint_partners {a b c : E2} (f : Frame x z)
    (ha : ‖a‖ ^ 2 = x) (hab : ‖a-b‖ ^ 2 = z) (hac : ‖a-c‖ ^ 2 = z)
    (hne : b ≠ c) (hb : b ∈ f.labels) (hc : c ∈ f.labels) : False := by
  have hb' := f.sq hb
  have hc' := f.sq hc
  rw [norm_sub_sq_real,ha,hb'] at hab
  rw [norm_sub_sq_real,ha,hc'] at hac
  have hax : 0 < ‖a‖ ^ 2 := by linarith [f.hx]
  have hm := mirror hax (hb'.trans hc'.symm) (by linarith only [hab,hac] :
    ⟪a,b⟫_ℝ = ⟪a,c⟫_ℝ) hne
  have he := congrArg (fun d : E2 => ⟪d,b⟫_ℝ) hm
  simp only [real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,ha,hb'] at he
  have ht : 0 < 2 * ⟪a,b⟫_ℝ := by linarith [f.hlt]
  have hl : 2 * ⟪a,b⟫_ℝ < x := by linarith [f.hz]
  have hlow : -x < ⟪c,b⟫_ℝ := by
    nlinarith only [he,ht,hl,sq_pos_of_pos ht]
  have hhigh : ⟪c,b⟫_ℝ < -(x/2) := by
    nlinarith only [he,ht,hl,mul_pos ht (sub_pos.mpr hl)]
  have hi := f.hd
  rw [norm_sub_sq_real, f.hv, f.hw] at hi
  rcases f.mem.mp hb with rfl|rfl|rfl|rfl <;> rcases f.mem.mp hc with rfl|rfl|rfl|rfl <;>
    (try simp only [inner_neg_left,inner_neg_right,real_inner_comm f.v f.w,
      real_inner_self_eq_norm_sq,f.hv,f.hw] at hlow hhigh) <;>
    linarith only [hlow,hhigh,f.hz,f.hlt,f.hx,hi]

/-- With a fixed first direction, two distinct partners exhaust the possibilities. -/
theorem two_partners {a b c d : E2} (ha : 0 < ‖a‖ ^ 2)
    (hbc : ‖b‖ ^ 2 = ‖c‖ ^ 2) (hbd : ‖b‖ ^ 2 = ‖d‖ ^ 2)
    (hc : ‖a-b‖ ^ 2 = ‖a-c‖ ^ 2) (hd : ‖a-b‖ ^ 2 = ‖a-d‖ ^ 2)
    (hn : b ≠ c) : d = b ∨ d = c := by
  rw [norm_sub_sq_real,norm_sub_sq_real, ← hbc] at hc
  rw [norm_sub_sq_real,norm_sub_sq_real, ← hbd] at hd
  by_cases he : b = d
  · exact Or.inl he.symm
  have h₁ := mirror ha hbc (by linarith only [hc]) hn
  have h₂ := mirror ha hbd (by linarith only [hd]) he
  exact Or.inr (add_left_cancel (smul_right_injective E2 ha.ne' (h₂.trans h₁.symm)))

variable {P : Type}

def Gap (pos : P → E2) (d : ℝ) (m : P → ℂ) : Prop :=
  ∀ φ : 𝓢(E2, ℂ), Test d φ → HasSum (fun p => (𝓕 φ) (pos p) * m p) 0

def mark (f : P → Frame x z) (r : P → E2) (a : E2) (p : P) : ℂ :=
  if a ∈ (f p).labels then Marks.chi (r p) a else 0

def difference (f : P → Frame x z) (r : P → E2) (ab : E2 × E2) (p : P) : ℂ :=
  if ab ∈ (f p).pairs then Marks.chi (r p) (ab.1 - ab.2) else 0

def Partner (f : P → Frame x z) (a b : E2) := ∃ p, (a,b) ∈ (f p).pairs

theorem partner_product {f : P → Frame x z} {a b : E2} (hab : Partner f a b)
    (r : P → E2) (p : P) :
    difference f r (a,b) p = mark f r a p * conj (mark f r b p) := by
  obtain ⟨q,hq⟩ := hab
  have hd := ((f q).acute.mp hq).2.2
  simp only [difference,mark,Frame.acute,hd,Marks.chi_sub]
  split_ifs <;> simp_all

theorem partner_disjoint {f : P → Frame x z} {a b c : E2} (hab : Partner f a b)
    (hac : Partner f a c) (hne : b ≠ c) (p : P) :
    ¬ (b ∈ (f p).labels ∧ c ∈ (f p).labels) := by
  obtain ⟨q,hq⟩ := hab
  obtain ⟨t,ht⟩ := hac
  obtain ⟨ha,_,h₁⟩ := (f q).acute.mp hq
  exact fun ⟨hb,hc⟩ => disjoint_partners (f p) ((f q).sq ha) h₁
    ((f t).acute.mp ht).2.2 hne hb hc

variable {X : Config} {D : PlanarLayerDecomp X} {i : D.Layer}

/-- Actual class, allowing orientation reversal independently at each occurrence. -/
theorem frames_of_selected (R : ReducedBasis2 (DualLattice2 (D.basis i)))
    (hx : 1 / 2 < ‖R.v‖ ^ 2) (hx1 : ‖R.v‖ ^ 2 < 1)
    (hxy : ‖R.v‖ ^ 2 = ‖R.w‖ ^ 2) (hyz : ‖R.w‖ ^ 2 < ‖R.v - R.w‖ ^ 2)
    (hlt : ‖R.v - R.w‖ ^ 2 < ‖R.v‖ ^ 2 + ‖R.w‖ ^ 2) :
    ∃ f : Chosen D i → Frame (‖R.v‖ ^ 2) (‖R.v - R.w‖ ^ 2),
      (∀ a, ‖a‖ ^ 2 = ‖R.v‖ ^ 2 → ∀ p,
        a ∈ (f p).labels ↔ a ∈ DualLattice2 (D.basis p.val)) ∧
      (‖R.v - R.w‖ ^ 2 < 1 → ∀ a b : E2, Partner f a b → ∀ p,
        (a,b) ∈ (f p).pairs ↔ a-b ∈ DualLattice2 (D.basis p.val)) := by
  choose T hT using fun p : Chosen D i => p.property
  let f : Chosen D i → Frame (‖R.v‖ ^ 2) (‖R.v - R.w‖ ^ 2) := fun p =>
    ⟨T p R.v,T p R.w,by rw [(T p).norm_map],by rw [(T p).norm_map,hxy],
      by rw [← map_sub,(T p).norm_map],hx,by linarith,by linarith⟩
  have hmem (n : Fin 2 → ℤ) : shift2 ![R.v,R.w] n ∈ DualLattice2 (D.basis i) :=
    R.gen.subset ⟨n,rfl⟩
  have hs (a : E2) (ha : ‖a‖ ^ 2 = ‖R.v‖ ^ 2) (p : Chosen D i) :
      a ∈ (f p).labels ↔ a ∈ DualLattice2 (D.basis p.val) := by
    obtain ⟨a,rfl⟩ := (T p).surjective a
    rw [(T p).norm_map] at ha
    rw [transport_label (hT p),Frame.mem]
    simp only [f,← map_neg, (T p).injective.eq_iff]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · simpa [shift2] using hmem ![1,0]
      · simpa [shift2] using hmem ![-1,0]
      · simpa [shift2] using hmem ![0,1]
      · simpa [shift2] using hmem ![0,-1]
    · intro hm
      have h0 : a ≠ 0 := by intro he; rw [he,norm_zero] at ha; linarith
      rcases short_vectors_in_reduced R hx hm h0 (by nlinarith) with h|h|h|h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
      · rw [h,norm_sub_rev] at ha; linarith
      · rw [h,norm_neg,norm_sub_rev] at ha; linarith
  refine ⟨f, hs, ?_⟩
  rintro hz a b ⟨q,hq⟩ p
  obtain ⟨ha,hb,hd⟩ := (f q).acute.mp hq
  have ha' := (f q).sq ha
  have hb' := (f q).sq hb
  constructor
  · intro h n
    obtain ⟨ha₁,hb₁,_⟩ := (f p).acute.mp h
    obtain ⟨k,hk⟩ := (hs a ha' p).mp ha₁ n
    obtain ⟨l,hl⟩ := (hs b hb' p).mp hb₁ n
    exact ⟨k-l, by rw [inner_sub_left,hk,hl,Int.cast_sub]⟩
  · intro h
    obtain ⟨d,he⟩ := (T p).surjective (a-b)
    rw [← he,transport_label (hT p)] at h
    rw [← he,(T p).norm_map] at hd
    have h0 : d ≠ 0 := by intro e; rw [e,norm_zero] at hd; linarith
    rcases short_vectors_in_reduced R hx h h0 (by nlinarith) with h|h|h|h|h|h
    · rw [h] at hd; linarith
    · rw [h,norm_neg] at hd; linarith
    · rw [h] at hd; linarith
    · rw [h,norm_neg] at hd; linarith
    · have hp := (f p).diff_mem hb' ha' (by
        change b-a = T p R.v - T p R.w
        rw [← neg_sub a b,← he,h,map_sub,neg_sub])
      exact (f p).acute.mpr ⟨((f p).acute.mp hp).2.1, ((f p).acute.mp hp).1,
        by rw [norm_sub_rev]; exact ((f p).acute.mp hp).2.2⟩
    · apply (f p).diff_mem ha' hb'
      change a-b = T p R.v - T p R.w
      rw [← he,h,neg_sub,map_sub]


abbrev offsets (D : PlanarLayerDecomp X) (i : D.Layer) (p : Chosen D i) :=
  D.offset p.val

theorem gap_of_carriers (hH : Horizontal) (hX : Exact X) (hA : Areas D 2)
    (hex : Exclusive D i) {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    {a : E2} (ha : ‖a‖ ^ 2 = d) {S : Chosen D i → Prop} [DecidablePred S]
    (hS : ∀ p, S p ↔ a ∈ DualLattice2 (D.basis p.val)) :
    Gap (samePositions D i) d (fun p => if S p then Marks.chi (offsets D i p) a else 0) := by
  intro φ ht
  have ha₀ : a ≠ 0 := by intro he; rw [he,norm_zero] at ha; linarith
  let B : Set (Chosen D i) := {p | a ∈ DualLattice2 (D.basis p.val)}
  let g (p : Chosen D i) := (𝓕 φ) (D.transverse p.val) * Marks.chi (D.offset p.val) a
  have hs : HasSum (fun p : B => g p.val) 0 :=
    selected_sum hH hX hA hex ha₀ (by nlinarith) (by rw [ha]; exact ht)
  have hi : HasSum (B.indicator g) 0 := hasSum_subtype_iff_indicator.mp hs
  refine hi.congr_fun fun p => ?_
  dsimp only
  by_cases hp : S p
  · have hpm : p ∈ B := (hS p).mp hp
    rw [ite_eq_left hp,Set.indicator_of_mem hpm]
  · rw [ite_eq_right hp, Set.indicator_of_notMem (mt (hS p).mpr hp : p ∉ B), mul_zero]

structure Gaps (pos r : P → E2) (f : P → Frame x z) : Prop where
  single : ∀ a, Gap pos x (mark f r a)
  double : z < 1 → ∀ ab, Gap pos z (difference f r ab)

/-- Both families are extended by zero. A nonoccurring label or pair
contributes the zero series, even if it occurs outside the class. -/
theorem selected_gaps (hH : Horizontal) (hX : Exact X) (hA : Areas D 2)
    (hex : Exclusive D i) (hx : 1 / 2 < x) (hx1 : x < 1) (hz : x < z)
    {f : Chosen D i → Frame x z}
    (hs : ∀ a : E2, ‖a‖ ^ 2 = x → ∀ p,
      a ∈ (f p).labels ↔ a ∈ DualLattice2 (D.basis p.val))
    (hp : z < 1 → ∀ a b : E2, Partner f a b → ∀ p,
      (a,b) ∈ (f p).pairs ↔ a-b ∈ DualLattice2 (D.basis p.val)) :
    Gaps (samePositions D i) (offsets D i) f := by
  constructor
  · intro a
    by_cases h : ‖a‖ ^ 2 = x
    · exact gap_of_carriers hH hX hA hex (by linarith) hx1 h (hs a h)
    · intro φ ht
      have hn (p) : a ∉ (f p).labels := fun hm => h ((f p).sq hm)
      simp [mark,hn]
  · rintro h1 ⟨a,b⟩
    by_cases h : Partner f a b
    · have hd : ‖a-b‖ ^ 2 = z := by
        obtain ⟨p,hm⟩ := h
        exact ((f p).acute.mp hm).2.2
      exact gap_of_carriers hH hX hA hex (by linarith) h1 hd (hp h1 a b h)
    · intro φ ht
      have hn (p) : (a,b) ∉ (f p).pairs := fun hm => h ⟨p,hm⟩
      simp [difference,hn]


/-! Entrywise form of the two aggregate autocorrelations. The common
normalization here is one fourth. The multiplier of U is twice the first. -/

namespace Frame
variable (f g : Frame x z)

def first (t : E2) : ℝ :=
  (∑ a ∈ f.labels ∩ g.labels, (Marks.chi t a).re) / 4

def second (t : E2) : ℝ :=
  (∑ ab ∈ f.pairs ∩ g.pairs, (Marks.chi t (ab.1-ab.2)).re) / 4

theorem first_self (t : E2) : f.first f t =
    ((Marks.chi t f.v).re + (Marks.chi t f.w).re) / 2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := f.basic
  simp [first,labels,h₁,h₂,h₃,h₄,neg_eq_iff_eq_neg,Marks.chi_neg]
  ring

theorem second_self (t : E2) : f.second f t = (Marks.chi t (f.v-f.w)).re := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := f.basic
  have h₅ : f.w ≠ -f.v := fun h => h₄ (by rw [h,neg_neg])
  simp only [second,Finset.inter_self]
  simp [pairs,h₁,h₂,h₃,h₄,h₅,Marks.chi_sub,Marks.chi_neg,Complex.mul_re]
  ring

theorem same_pairs (h : f.labels = g.labels) : f.pairs = g.pairs := by
  ext ⟨a,b⟩
  rw [acute,acute,h]

theorem same_of_pair {a b : E2} (hf : (a,b) ∈ f.pairs) (hg : (a,b) ∈ g.pairs) :
    f.labels = g.labels := by
  obtain ⟨ha,hb,hd⟩ := f.acute.mp hf
  have h₁ : a ≠ b := by intro h; rw [h,sub_self,norm_zero] at hd; linarith [f.hx,f.hz]
  have h₂ : a ≠ -b := by
    intro h
    rw [h,norm_sub_sq_real,norm_neg,inner_neg_left,real_inner_self_eq_norm_sq,f.sq hb] at hd
    linarith [f.hx,f.hlt]
  obtain ⟨ha',hb',_⟩ := g.acute.mp hg
  rw [f.shared ha hb h₁ h₂,g.shared ha' hb' h₁ h₂]

theorem card_shared (hne : f.labels ≠ g.labels) : (f.labels ∩ g.labels).card ≤ 2 := by
  by_cases hex : (f.labels ∩ g.labels).Nonempty
  · obtain ⟨a,ha⟩ := hex
    obtain ⟨haf,hag⟩ := Finset.mem_inter.mp ha
    have hsub : f.labels ∩ g.labels ⊆ {a,-a} := by
      intro b hb
      obtain ⟨hbf,hbg⟩ := Finset.mem_inter.mp hb
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra! h
      exact hne ((f.shared hbf haf h.1 h.2).trans (g.shared hbg hag h.1 h.2).symm)
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hex]

theorem moment (t : E2) : (2 * f.first g t) ^ 2 ≤ 2 + 2 * f.second g t := by
  by_cases h : f.labels = g.labels
  · rw [first,second,← h,← f.same_pairs g h]
    change (2 * f.first f t) ^ 2 ≤ 2 + 2 * f.second f t
    rw [first_self,second_self,Marks.chi_sub]
    have hv := Complex.sq_norm (Marks.chi t f.v)
    have hw := Complex.sq_norm (Marks.chi t f.w)
    simp only [Marks.norm_chi,Complex.normSq_apply] at hv hw
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith only [hv,hw,sq_nonneg ((Marks.chi t f.v).im + (Marks.chi t f.w).im)]
  · have he : f.pairs ∩ g.pairs = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      rintro ⟨a,b⟩ hab
      exact h (f.same_of_pair g (Finset.mem_inter.mp hab).1 (Finset.mem_inter.mp hab).2)
    have hs : |∑ a ∈ f.labels ∩ g.labels, (Marks.chi t a).re| ≤ (2:ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ f.labels ∩ g.labels, (1:ℝ) :=
          Finset.sum_le_sum fun a _ => (Complex.abs_re_le_norm _).trans_eq (Marks.norm_chi _ _)
        _ = ((f.labels ∩ g.labels).card:ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast f.card_shared g h
    rw [second,he,Finset.sum_empty,first]
    nlinarith only [sq_le_sq.mpr (hs.trans_eq (abs_of_pos (by norm_num : (0:ℝ) < 2)).symm)]

theorem first_zero : f.first f 0 = 1 := by
  rw [first_self]
  norm_num [Marks.chi]

theorem first_symm (s t : E2) : f.first g (s-t) = g.first f (t-s) := by
  rw [first,first,Finset.inter_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Marks.chi,Marks.chi, ← neg_sub s t, inner_neg_right, mul_neg, Marks.phase_neg,
    Complex.conj_re]

end Frame


/-! Z II. The full sampling input is weighted. Restriction uses the weights
of the actual occurrences and does not assert a gap for the ordinary count. -/

theorem energy_nonneg (pos : P → E2) (s : Finset P) (m : P → ℂ) (E : Set E2) :
    0 ≤ energy pos s m E := integral_nonneg fun _ => sq_nonneg _

structure Scalar (pos : P → E2) (u : ℝ) : Prop where
  counts : LocalCounts pos
  sample : ∀ E, Region E → ∀ (s : Finset P) (m : P → ℂ),
    energy pos s m E ≤ u * ∑ p ∈ s, ‖m p‖ ^ 2
  disk : ∀ {s : ℝ}, 0 < s → s ≤ 1/2 → ∀ d : Disk s, PositiveContraction (kernel pos u d)

theorem restrict_scalar (hZ : ZScalarData) (hX : Exact X) (hA : Areas D 2) (i : D.Layer) :
    Scalar (samePositions D i) (area2 (D.basis i) / 2) := by
  obtain ⟨⟨N,hN⟩,hs,hd⟩ := hZ hX D hA
  let e : Chosen D i ↪ D.Layer := ⟨Subtype.val, Subtype.val_injective⟩
  have he (p : Chosen D i) : area2 (D.basis (e p)) = area2 (D.basis i) :=
    p.property.area_eq.symm
  refine ⟨⟨N,fun c S hS => ?_⟩,?_,?_⟩
  · rw [← Finset.card_map (f := e)]
    apply hN c
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hj
    exact hS p hp
  · intro E hE s m
    let M := Function.extend e m (fun _ => (0:ℂ))
    have hM (p) : M (e p) = m p := e.injective.extend_apply _ _ _
    have ht := hs E hE (s.map e) M
    simp only [energy, Finset.sum_map, hM, he, ← Finset.mul_sum] at ht
    exact ht
  · intro s h₀ h₁ d
    have h := (hd h₀ h₁ d).compress e
    have hn : 0 ≤ area2 (D.basis i) / 2 := half_pos
      (abs_pos.mpr (det2_ne_zero_of_indep (D.indep i))) |>.le
    convert h using 1
    ext p q
    simp only [kernel,Matrix.of_apply, Matrix.submatrix_apply, he, Real.mul_self_sqrt hn]
    rfl

def labelsOn (f : P → Frame x z) (s : Finset P) := s.biUnion fun p => (f p).labels

def partnersOn (f : P → Frame x z) (s : Finset P) (a : E2) :=
  (labelsOn f s).filter (Partner f a)

theorem fourfold (f : P → Frame x z) (r : P → E2) (s : Finset P) :
    ∑ a ∈ labelsOn f s, ∑ p ∈ s, ‖mark f r a p‖ ^ 2 = 4 * (s.card:ℝ) := by
  rw [Finset.sum_comm]
  have h (p : P) (hp : p ∈ s) : ∑ a ∈ labelsOn f s, ‖mark f r a p‖ ^ 2 = 4 := by
    have hsub : (f p).labels ⊆ labelsOn f s := fun a ha =>
      Finset.mem_biUnion.mpr ⟨p,hp,ha⟩
    rw [← Finset.sum_subset hsub (fun a _ ha => by simp [mark,ha])]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun a ha => by simp [mark,ha])]
    simp [Frame.size]
  rw [Finset.sum_congr rfl h]
  simp [mul_comm]

/-- The same multiplicity applies to restoring the second endpoint
of every ordered-pair autocorrelation. -/
theorem fourfold_pairs (f : P → Frame x z) (r : P → E2) (s : Finset P) :
    ∑ ab ∈ s.biUnion (fun p => (f p).pairs), ∑ p ∈ s, ‖difference f r ab p‖ ^ 2 =
      4 * (s.card:ℝ) := by
  rw [Finset.sum_comm]
  have h (p : P) (hp : p ∈ s) :
      ∑ ab ∈ s.biUnion (fun q => (f q).pairs), ‖difference f r ab p‖ ^ 2 = 4 := by
    have hsub : (f p).pairs ⊆ s.biUnion (fun q => (f q).pairs) := fun _ ha =>
      Finset.mem_biUnion.mpr ⟨p,hp,ha⟩
    rw [← Finset.sum_subset hsub (fun a _ ha => by simp [difference,ha])]
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) (fun a ha => by simp [difference,ha])]
    simp [Frame.pair_size]
  rw [Finset.sum_congr rfl h]
  simp [mul_comm]

/-- Z IV.4, the single coefficient version of joint Bessel. The second
maps have mutually disjoint supports. Their orthogonality to the ordinary
map uses the full, zero-extended marked gap on the selected sites. -/
def ZJointBessel : Prop :=
  ∀ {P : Type} {pos : P → E2} {u x : ℝ}, 0 < u → Scalar pos u → 0 < x → x < 1 →
    ∀ E F, Region E → Region F → Cross x E F →
    ∀ (s : Finset P) (m : P → ℂ) (t : Finset E2) (b : E2 → P → ℂ),
    (∀ i ∈ t, ∀ p, ‖b i p‖ ≤ 1) → (∀ i ∈ t, Gap pos x (b i)) →
    (∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ p, b i p = 0 ∨ b j p = 0) →
    energy pos s m E + (∑ i ∈ t, energy pos s (fun p => m p * conj (b i p)) F) ≤
      u * ∑ p ∈ s, ‖m p‖ ^ 2

def Z (u : ℝ) (s : Finset P) : ℝ := s.card / u

def ordinaryMass (pos r : P → E2) (f : P → Frame x z) (u : ℝ) (s : Finset P)
    (E : Set E2) : ℝ :=
  (∑ a ∈ labelsOn f s, energy pos s (mark f r a) E) / (4 * u ^ 2 * Z u s)

def pairMass (pos r : P → E2) (f : P → Frame x z) (u : ℝ) (s : Finset P)
    (F : Set E2) : ℝ :=
  (∑ a ∈ labelsOn f s, ∑ b ∈ partnersOn f s a, energy pos s (difference f r (a,b)) F) /
    (4 * u ^ 2 * Z u s)

variable {pos r : P → E2} {f : P → Frame x z} {u : ℝ}

theorem joint_window (hJ : ZJointBessel) (hu : 0 < u) (hs : Scalar pos u)
    (hx : 0 < x) (hx1 : x < 1) (hg : Gaps pos r f) (s : Finset P)
    {E F : Set E2} (hE : Region E) (hF : Region F) (hc : Cross x E F) :
    ordinaryMass pos r f u s E + pairMass pos r f u s F ≤ 1 := by
  have h (a : E2) :
      energy pos s (mark f r a) E +
        (∑ b ∈ partnersOn f s a, energy pos s (difference f r (a,b)) F) ≤
      u * ∑ p ∈ s, ‖mark f r a p‖ ^ 2 := by
    have hp {b} (hb : b ∈ partnersOn f s a) : Partner f a b := (Finset.mem_filter.mp hb).2
    have he (b) (hb : b ∈ partnersOn f s a) :
        difference f r (a,b) = fun p => mark f r a p * conj (mark f r b p) :=
      funext (partner_product (hp hb) r)
    rw [Finset.sum_congr rfl (g := fun b =>
      energy pos s (fun p => mark f r a p * conj (mark f r b p)) F)
      (fun b hb => by rw [he b hb])]
    apply hJ hu hs hx hx1 E F hE hF hc s _ _ (mark f r)
    · intro i _ p
      unfold mark
      split <;> simp
    · exact fun i _ => hg.single i
    · intro i hi j hj hij p
      by_cases h₁ : i ∈ (f p).labels
      · have h₂ : j ∉ (f p).labels := fun h₂ =>
          partner_disjoint (hp hi) (hp hj) hij p ⟨h₁,h₂⟩
        exact .inr (by simp [mark,h₂])
      · exact .inl (by simp [mark,h₁])
  unfold ordinaryMass pairMass
  rw [← add_div,← Finset.sum_add_distrib]
  have hn : 0 ≤ 4 * u ^ 2 * Z u s := by unfold Z; positivity
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) hn).trans ?_
  rw [← Finset.mul_sum, fourfold]
  have he : u * (4 * (s.card:ℝ)) = 4 * u ^ 2 * Z u s := by unfold Z; field_simp
  rw [he]
  exact div_self_le_one _


def Joint (x : ℝ) (η ζ : Measure E2) : Prop :=
  ∀ E F, Region E → Region F → Cross x E F → η E + ζ F ≤ 1

theorem empty_region : Region ∅ := ⟨isOpen_empty,by simp⟩

theorem ball_region (c : E2) : Region (Metric.ball c (1/2)) := by
  refine ⟨Metric.isOpen_ball, ?_⟩
  intro a ha b hb
  rw [Metric.mem_ball,dist_eq_norm] at ha hb
  have h := norm_sub_le_norm_sub_add_norm_sub a c b
  rw [norm_sub_rev c b] at h
  linarith

theorem norm_mass (pos r : P → E2) (f : P → Frame x z) (hu : 0 < u)
    (s : Finset P) (E F : Set E2) :
    0 ≤ ordinaryMass pos r f u s E ∧ 0 ≤ pairMass pos r f u s F := by
  have hn : 0 ≤ 4 * u ^ 2 * Z u s := by unfold Z; positivity
  exact ⟨div_nonneg (Finset.sum_nonneg fun _ _ => energy_nonneg _ _ _ _) hn,
    div_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => energy_nonneg _ _ _ _) hn⟩

def rim (pos : P → E2) (s : Finset P) (R w : ℝ) : Finset P :=
  s.filter fun p => R - w ≤ ‖pos p‖

/-- The boundary is taken only in the entire selected set. -/
structure Windows (pos : P → E2) where
  R : ℕ → ℝ
  S : ℕ → Finset P
  disks : ∀ n p, p ∈ S n ↔ ‖pos p‖ < R n
  grows : Tendsto R atTop atTop
  ne : ∀ n, (S n).Nonempty
  boundary : ∀ w : ℝ, 0 < w →
    Tendsto (fun n => ((rim pos (S n) (R n) w).card:ℝ) / (S n).card) atTop (𝓝 0)

/-- Z II.1, relative boundary disks for constant weight. -/
def ZDisks : Prop := ∀ {P : Type} (pos : P → E2), Nonempty P → LocalCounts pos →
  Nonempty (Windows pos)

def SmallBoundary (pos : P → E2) (u : ℝ) (W : Windows pos) (cost : Finset P → ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → Tendsto
    (fun n => cost (rim pos (W.S n) (W.R n) w) / (4 * u * Z u (W.S n))) atTop (𝓝 0)

theorem fourfold_boundary (hu : 0 < u) (W : Windows pos)
    {cost : Finset P → ℝ} (hc : ∀ s, cost s = 4 * (s.card:ℝ)) :
    SmallBoundary pos u W cost := by
  intro w hw
  refine (W.boundary w hw).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [hc,Z]
  have hn : 0 < ((W.S n).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (W.ne n)
  field_simp

/-- Limit objects along one subsequence. On open regions of diameter at
most one, the finite-window measures are specified by their unweighted
Fourier energies divided by 4 u² Zₙ. Their total mass may be infinite. -/
structure Limits (pos r : P → E2) (f : P → Frame x z) (u : ℝ) (W : Windows pos) where
  k : ℕ → ℕ
  inc : StrictMono k
  m : ℕ → Measure E2
  n : ℕ → Measure E2
  η : Measure E2
  ζ : Measure E2
  regη : Measure.Regular η
  regζ : Measure.Regular ζ
  locη : IsLocallyFiniteMeasure η
  locζ : IsLocallyFiniteMeasure ζ
  ordinary : ∀ j E, Region E → m j E = ENNReal.ofReal (ordinaryMass pos r f u (W.S (k j)) E)
  pairs : ∀ j F, Region F → n j F = ENNReal.ofReal (pairMass pos r f u (W.S (k j)) F)
  limitη : VagueLimit atTop m η
  limitζ : VagueLimit atTop n ζ
  gapη : η (Metric.ball 0 (√(1-x))) = 0
  gapζ : ζ (Metric.ball 0 (√(max 0 (1-z)))) = 0

/-- Z II.1 and IV.1, compactness and restoration of a second endpoint
on Schwartz tests. Besides the two total boundary cost estimates, each
window must satisfy both mass bounds on every `Region`. There is no
condition on the fractions of single types. -/
def ZBoundary : Prop :=
  ∀ {P : Type} {pos r : P → E2} {u x z : ℝ} {f : P → Frame x z}, 0 < u →
    LocalCounts pos → 0 < x → x < 1 → Gaps pos r f →
    (∀ p, (f p).labels.card = 4) → (∀ p, (f p).pairs.card = 4) →
    ∀ W : Windows pos,
    SmallBoundary pos u W (fun s =>
      ∑ a ∈ labelsOn f s, ∑ p ∈ s, ‖mark f r a p‖ ^ 2) →
    SmallBoundary pos u W (fun s =>
      ∑ ab ∈ s.biUnion (fun p => (f p).pairs), ∑ p ∈ s, ‖difference f r ab p‖ ^ 2) →
    (∀ n E, Region E → ordinaryMass pos r f u (W.S n) E ≤ 1) →
    (∀ n E, Region E → pairMass pos r f u (W.S n) E ≤ 1) →
    Nonempty (Limits pos r f u W)

theorem selected_limits (hJ : ZJointBessel) (hB : ZBoundary)
    (hu : 0 < u) (hs : Scalar pos u) (hx : 0 < x) (hx1 : x < 1)
    (hg : Gaps pos r f) (W : Windows pos) :
    ∃ L : Limits pos r f u W, Joint x L.η L.ζ := by
  have hj := joint_window hJ hu hs hx hx1 hg
  obtain ⟨L⟩ := hB hu hs.counts hx hx1 hg (fun p => (f p).size)
    (fun p => (f p).pair_size) W
    (fourfold_boundary hu W (fourfold f r))
    (fourfold_boundary hu W (fourfold_pairs f r))
    (fun j E hE => (le_add_of_nonneg_right (norm_mass pos r f hu (W.S j) E ∅).2).trans
      (hj _ hE empty_region (by simp [Cross])))
    (fun j F hF => (le_add_of_nonneg_left (norm_mass pos r f hu (W.S j) ∅ F).1).trans
      (hj _ empty_region hF (by simp [Cross])))
  let := L.regη
  let := L.regζ
  refine ⟨L,fun E F hE hF hc => ?_⟩
  refine sector_vague_limit L.limitη L.limitζ hE.1 hF.1 (Eventually.of_forall fun j => ?_)
  obtain ⟨h₁,h₂⟩ := norm_mass pos r f hu (W.S (L.k j)) E F
  rw [L.ordinary j E hE, L.pairs j F hF, ← ENNReal.ofReal_add h₁ h₂]
  exact (ENNReal.ofReal_le_ofReal (hj _ hE hF hc)).trans ENNReal.ofReal_one.le

/-- The radial intersection area. -/
def overlapArea (s t d : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : E2) s ∩ Metric.ball (WithLp.toLp 2 ![d,0] : E2) t)

def lens (s t : ℝ) (η : Measure E2) : ℝ := ∫ ξ, overlapArea s t ‖ξ‖ ∂η

theorem lens_zero {η : Measure E2} {s t h : ℝ}
    (hg : η (Metric.ball 0 h) = 0) (hst : s + t ≤ h) : lens s t η = 0 := by
  apply integral_eq_zero_of_ae
  have hnull : ∀ᵐ ξ ∂η, ξ ∉ Metric.ball (0 : E2) h := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using hg
  filter_upwards [hnull] with ξ hξ
  simp only [Metric.mem_ball,dist_zero_right,not_lt] at hξ
  let c : E2 := WithLp.toLp 2 ![‖ξ‖,0]
  have hnorm : ‖c‖ = ‖ξ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [c,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  have he : Metric.ball (0:E2) s ∩ Metric.ball c t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro a ⟨ha,hb⟩
    rw [Metric.mem_ball,dist_zero_right] at ha
    rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hb
    linarith [norm_sub_norm_le c a]
  change volume.real (Metric.ball (0:E2) s ∩ Metric.ball c t) = 0
  simp [he]


/-! Finite compressions. Scalar case (1) only uses positivity of the
average of four diagonal conjugations of the complementary operator. -/

open scoped ComplexOrder

section Matrix
variable (r : P → E2) (f : P → Frame x z) (S : Finset P)

def avg (K : Matrix S S ℂ) : Matrix S S ℂ :=
  Matrix.of fun p q =>
    (((f p).first (f q) (r p - r q) : ℝ) : ℂ) * K p q

def U (K : Matrix S S ℂ) : Matrix S S ℂ := avg r f S K + avg r f S K

def correction (K : Matrix S S ℂ) (p q : S) : ℝ :=
  ‖K p q‖ ^ 2 * (f p).second (f q) (r p - r q)

theorem first_product (p q : S) :
    (((f p).first (f q) (r p - r q) : ℝ) : ℂ) =
      (∑ a ∈ labelsOn f S, mark f r a p * conj (mark f r a q)) / 4 := by
  let I := (f p).labels ∩ (f q).labels
  let χ := Marks.chi (r p - r q)
  have hsub : I ⊆ labelsOn f S := fun a ha =>
    Finset.mem_biUnion.mpr ⟨p,p.property,(Finset.mem_inter.mp ha).1⟩
  have hzero (a) (_ : a ∈ labelsOn f S) (ha : a ∉ I) :
      mark f r a p * conj (mark f r a q) = 0 := by
    simp only [I,Finset.mem_inter,not_and] at ha
    by_cases h : a ∈ (f p).labels
    · simp [mark,ha h]
    · simp [mark,h]
  have he (a) (ha : a ∈ I) : mark f r a p * conj (mark f r a q) = χ a := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ha
    simp only [mark,h₁,h₂,ite_true,χ,Marks.chi,inner_sub_right,mul_sub,Marks.phase_sub]
  have hi (a : E2) (ha : a ∈ I) : -a ∈ I := by
    simp only [I,Finset.mem_inter,Frame.neg_mem] at ha ⊢
    exact ha
  have hj : (∑ a ∈ I, conj (χ a)) = ∑ a ∈ I, χ a := by
    refine Finset.sum_bij' (fun a _ => -a) (fun a _ => -a) hi hi
      (fun a _ => neg_neg a) (fun a _ => neg_neg a) ?_
    exact fun a _ => (Marks.chi_neg _ _).symm
  rw [← Finset.sum_subset hsub hzero,Finset.sum_congr rfl he]
  change (((∑ a ∈ I, (χ a).re) / 4 : ℝ) : ℂ) = _
  rw [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_ofNat]
  congr 1
  have hsum : (∑ a ∈ I, χ a) + (∑ a ∈ I, conj (χ a)) =
      2 * ∑ a ∈ I, ((χ a).re : ℂ) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [hj] at hsum
  linear_combination -hsum / 2

theorem avg_positive {K : Matrix S S ℂ} (hK : K.PosSemidef) : (avg r f S K).PosSemidef := by
  let A (a : E2) : Matrix S S ℂ := Matrix.diagonal fun p => mark f r a p / 2
  have he : avg r f S K = ∑ a ∈ labelsOn f S, A a * K * (A a)ᴴ := by
    ext p q
    rw [avg,Matrix.of_apply,first_product,Matrix.sum_apply,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    have had : (A a)ᴴ = Matrix.diagonal fun p : S => conj (mark f r a p / 2) := by
      ext i j
      by_cases h : i = j
      · subst j; simp [A,map_ofNat]
      · simp [A,h,Ne.symm h]
    rw [had,Matrix.mul_diagonal]
    simp [A,Matrix.diagonal_mul,map_ofNat]
    ring
  rw [he]
  suffices ∀ t : Finset E2, (∑ a ∈ t, A a * K * (A a)ᴴ).PosSemidef from this _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hK.mul_mul_conjTranspose_same (A a)).add ih

theorem avg_complement {K : Matrix S S ℂ} (hK : PositiveContraction K) :
    (1 - avg r f S K).PosSemidef := by
  have he : 1 - avg r f S K = avg r f S (1 - K) := by
    ext p q
    by_cases h : p = q
    · subst q
      simp [avg, Frame.first_zero]
    · simp [avg,Matrix.one_apply,h]
  rw [he]
  exact avg_positive r f S hK.compl

theorem U_hermitian {K : Matrix S S ℂ} (hK : PositiveContraction K) :
    (U r f S K).IsHermitian := by
  have h := (avg_positive r f S hK.pos).isHermitian
  exact h.add h

theorem U_upper {K : Matrix S S ℂ} (hK : PositiveContraction K)
    {d : ℝ} (hd : 0 ≤ d) :
    tau d (U r f S K * U r f S K) ≤ 2 * tau d (K*K) +
      2 * ((∑ p, ∑ q, correction r f S K p q) / d) := by
  apply aggregate_square_entries hd hK.pos.isHermitian (U_hermitian r f S hK)
  intro p q
  simp only [U,Matrix.add_apply,avg,Matrix.of_apply,Complex.norm_ofNat,
    norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,correction,← two_mul]
  have h := mul_le_mul_of_nonneg_right ((f p).moment (f q) (r p-r q)) (sq_nonneg ‖K p q‖)
  linarith only [h]

theorem tau_avg (d : ℝ) (K : Matrix S S ℂ) : tau d (avg r f S K) = tau d K := by
  simp [tau, Matrix.trace,avg,Frame.first_zero]

theorem tau_U (d : ℝ) (K : Matrix S S ℂ) : tau d (U r f S K) = 2 * tau d K := by
  rw [U,tau_add,tau_avg,two_mul]

theorem tau_mul_U (d : ℝ) (K T : Matrix S S ℂ) :
    tau d (K * U r f S T) = 2 * tau d (K * avg r f S T) := by
  rw [U,mul_add,tau_add,two_mul]

end Matrix


def T {s : ℝ} (pos : P → E2) (u : ℝ) (S : Finset P) (d : Disk s) : Matrix S S ℂ :=
  (kernel pos u d).submatrix Subtype.val Subtype.val

theorem T_pc (h : Scalar pos u) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (S : Finset P) (d : Disk s) : PositiveContraction (T pos u S d) :=
  (h.disk hs hs' d).compress (⟨Subtype.val,Subtype.val_injective⟩ : S ↪ P)

theorem tau_id (hu : 0 < u) {S : Finset P} (h : S.Nonempty) :
    tau (Z u S) (1 : Matrix S S ℂ) = u := by
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  rw [tau_one,Fintype.card_coe,Z]
  field_simp

theorem tau_T (hu : 0 < u) {S : Finset P} (h : S.Nonempty) {s : ℝ} (d : Disk s) :
    tau (Z u S) (T pos u S d) = ((𝓕 d.φ) 0).re := by
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  simp [tau, T, kernel,Matrix.trace, Z, Complex.div_ofReal_re]
  field_simp


/-! The row estimate in Z IV.2, proved by testing the adjoint on a
finitely supported vector. All orthogonality is used before compression. -/
section Row

theorem grouping (g : Frame x z) (y : E2 → ℂ) :
    ‖∑ a ∈ g.labels, y a‖ ^ 2 ≤ 2 * ((∑ a ∈ g.labels, ‖y a‖ ^ 2) +
      ∑ ab ∈ g.pairs, (y ab.1 * conj (y ab.2)).re) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := g.basic
  have h₅ : g.w ≠ -g.v := fun h => h₄ (by rw [h,neg_neg])
  have h₆ : -g.v ≠ g.w := Ne.symm h₅
  have h := sq_nonneg ‖(y g.v + y g.w) - (y (-g.v) + y (-g.w))‖
  simp [Frame.labels,Frame.pairs,h₁,h₂,h₃,h₄,h₅,h₆,Complex.sq_norm,
    Complex.normSq_apply,Complex.mul_re] at h ⊢
  linarith only [h]

theorem sum_restrict {ι : Type} {s t : Finset ι} {G : Type} [AddCommMonoid G]
    (g : ι → G) (h : ∀ a ∈ s, a ∉ t → g a = 0)
    (k : ∀ a ∈ t, a ∉ s → g a = 0) :
    ∑ a ∈ s, g a = ∑ a ∈ t, g a := by
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := s) (s₂ := t))
    (fun a ha hn => h a ha (fun h' => hn (Finset.mem_inter.mpr ⟨ha,h'⟩)))]
  exact Finset.sum_subset Finset.inter_subset_right
    (fun a ha hn => k a ha (fun h' => hn (Finset.mem_inter.mpr ⟨h',ha⟩)))

def edges (f : P → Frame x z) (A : Finset E2) :=
  (A ×ˢ A).filter fun ab => Partner f ab.1 ab.2

theorem group_site (f : P → Frame x z) (r : P → E2) (A : Finset E2)
    (p : P) (v : E2 → ℂ) (hv : ∀ a, a ∉ A → v a = 0) :
    ‖∑ a ∈ A, mark f r a p * v a‖ ^ 2 ≤
      2 * ((∑ a ∈ A, ‖v a‖ ^ 2) +
        ∑ ab ∈ edges f A,
          ((mark f r ab.1 p * v ab.1) * conj (mark f r ab.2 p * v ab.2)).re) := by
  let y := fun a => mark f r a p * v a
  have hy (a) (ha : a ∉ A) : y a = 0 := by simp [y,hv a ha]
  have hn (a) (ha : a ∉ (f p).labels) : y a = 0 := by simp [y,mark,ha]
  have hs (a) (_ : a ∈ A) (ha : a ∉ (f p).labels) := hn a ha
  have ht (a) (_ : a ∈ (f p).labels) (ha : a ∉ A) := hy a ha
  have he : (∑ ab ∈ edges f A, (y ab.1 * conj (y ab.2)).re) =
      ∑ ab ∈ (f p).pairs, (y ab.1 * conj (y ab.2)).re := by
    apply sum_restrict
    · rintro ⟨a,b⟩ hab hnab
      obtain ⟨q,hq⟩ := (Finset.mem_filter.mp hab).2
      have hd := ((f q).acute.mp hq).2.2
      by_cases ha : a ∈ (f p).labels
      · have hb : b ∉ (f p).labels := fun hb => hnab ((f p).acute.mpr ⟨ha,hb,hd⟩)
        simp [hn b hb]
      · simp [hn a ha]
    · rintro ⟨a,b⟩ hab hnab
      by_cases ha : a ∈ A
      · have hb : b ∉ A := fun hb => hnab (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha,hb⟩,⟨p,hab⟩⟩)
        simp [hy b hb]
      · simp [hy a ha]
  have he' : (∑ a ∈ (f p).labels, ‖y a‖ ^ 2) ≤ ∑ a ∈ A, ‖v a‖ ^ 2 := by
    rw [sum_restrict (t := A) (fun a => ‖y a‖ ^ 2)
      (fun a ha h => by simp [ht a ha h]) (fun a ha h => by simp [hs a ha h])]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ (f p).labels
    · simp [y,mark,ha]
    · simp [hn a ha]
  change ‖∑ a ∈ A, y a‖ ^ 2 ≤ 2 * ((∑ a ∈ A, ‖v a‖ ^ 2) +
    ∑ ab ∈ edges f A, (y ab.1 * conj (y ab.2)).re)
  rw [sum_restrict y hs ht,he]
  exact (grouping (f p) y).trans (by gcongr)

def liftDisk {s : ℝ} (pos : P → E2) (u : ℝ) (d : Disk s)
    (S : Finset P) (v : S → ℂ) (p : P) : ℂ :=
  ∑ q : S, kernel pos u d p q * v q


/-- Test the positive kernel on the input window and an arbitrary
finite output window together. These windows can overlap. The second
quadratic form is controlled by the complementary output compression. -/
theorem lift_bound (hsam : Scalar pos u) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (d : Disk s) (S : Finset P) (v : S → ℂ) (J : Finset P) :
    (∑ p ∈ J, ‖liftDisk pos u d S v p‖ ^ 2) ≤ (star v ⬝ᵥ (T pos u S d).mulVec v).re := by
  let K := kernel pos u d
  let w : J → ℂ := fun p => liftDisk pos u d S v p
  let e : S ⊕ J → P := Sum.elim Subtype.val Subtype.val
  let y : S ⊕ J → ℂ := Sum.elim v (-w)
  let A := T pos u S d
  let B := T pos u J d
  let C := K.submatrix (Subtype.val : J → P) (Subtype.val : S → P)
  let D := K.submatrix (Subtype.val : S → P) (Subtype.val : J → P)
  have hK := hsam.disk hs hs' d
  have hD : D = Cᴴ := by
    ext p q
    exact congrArg (fun M : Matrix P P ℂ => M p q) hK.pos.isHermitian.eq.symm
  have hC : C.mulVec v = w := rfl
  have he : star y ⬝ᵥ (K.submatrix e e).mulVec y =
      star v ⬝ᵥ A.mulVec v - star v ⬝ᵥ D.mulVec w -
      star w ⬝ᵥ C.mulVec v + star w ⬝ᵥ B.mulVec w := by
    simp only [dotProduct,Matrix.mulVec,Fintype.sum_sum_type,Matrix.submatrix_apply,
      A,B,C,D,T,e,y,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Pi.star_apply,star_neg,
      mul_neg,Finset.sum_neg_distrib,mul_add,neg_mul,Finset.sum_add_distrib,K]
    ring
  have he' : star v ⬝ᵥ D.mulVec w = conj (star w ⬝ᵥ C.mulVec v) := by
    rw [hD]
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Complex.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hpos := (Complex.nonneg_iff.mp
    ((hK.pos.submatrix e).dotProduct_mulVec_nonneg y)).1
  change 0 ≤ (star y ⬝ᵥ (K.submatrix e e).mulVec y).re at hpos
  rw [he,he',hC,Complex.add_re,Complex.sub_re,Complex.sub_re,Complex.conj_re] at hpos
  have hcompl := (Complex.nonneg_iff.mp
    ((T_pc hsam hs hs' J d).compl.dotProduct_mulVec_nonneg w)).1
  change 0 ≤ (star w ⬝ᵥ (1 - B).mulVec w).re at hcompl
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Complex.sub_re] at hcompl
  have hw : (star w ⬝ᵥ w).re = ∑ p ∈ J, ‖liftDisk pos u d S v p‖ ^ 2 := by
    rw [← Finset.sum_attach J (fun p => ‖liftDisk pos u d S v p‖ ^ 2)]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
      mul_comm (conj _),Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re,w]
    rfl
  rw [← hw]
  change _ ≤ (star v ⬝ᵥ A.mulVec v).re
  linarith only [hpos,hcompl]

theorem lift_sum (hsam : Scalar pos u) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (d : Disk s) (S : Finset P) (v : S → ℂ) :
    ∃ Q : ℝ, HasSum (fun p => ‖liftDisk pos u d S v p‖ ^ 2) Q ∧
    Q ≤ (star v ⬝ᵥ (T pos u S d).mulVec v).re := by
  have h := summable_of_sum_le (fun p => sq_nonneg ‖liftDisk pos u d S v p‖)
    (lift_bound hsam hs hs' d S v)
  exact ⟨_, h.hasSum,le_of_tendsto h.hasSum (Eventually.of_forall (lift_bound hsam hs hs' d S v))⟩

/-- Z II.2, the gap pairing on two smooth disk samples with compact
interior support. This is a sum over all output coordinates. -/
def ZScalarPairing : Prop :=
  ∀ {P : Type} {pos : P → E2} {u : ℝ}, 0 < u → Scalar pos u →
    ∀ {s : ℝ}, 0 < s → s ≤ 1/2 → ∀ (d : Disk s) (S : Finset P),
    ∀ {z : ℝ}, 2*s ≤ √(max 0 (1-z)) → ∀ m : P → ℂ, (∀ p, ‖m p‖ ≤ 1) → Gap pos z m →
      ∀ v w : S → ℂ, HasSum (fun p =>
        (m p * liftDisk pos u d S v p * conj (liftDisk pos u d S w p)).re) 0


theorem row_bound (f : P → Frame x z) (r : P → E2) (A : Finset E2)
    (v : E2 → P → ℂ) (hv : ∀ a, a ∉ A → ∀ p, v a p = 0)
    (Q : E2 → ℝ) (hq : ∀ a, HasSum (fun p => ‖v a p‖ ^ 2) (Q a))
    (hc : ∀ a b, Partner f a b → HasSum (fun p =>
      (mark f r a p * conj (mark f r b p) * v a p * conj (v b p)).re) 0)
    (S : Finset P) :
    (∑ p : S, ‖∑ a ∈ A, mark f r a p * v a p‖ ^ 2) ≤ 2 * ∑ a ∈ A, Q a := by
  let R (p : P) := ‖∑ a ∈ A, mark f r a p * v a p‖ ^ 2
  let C (ab : E2 × E2) (p : P) :=
    ((mark f r ab.1 p * v ab.1 p) * conj (mark f r ab.2 p * v ab.2 p)).re
  have hz (ab) (hab : ab ∈ edges f A) : HasSum (C ab) 0 := by
    refine (hc ab.1 ab.2 (Finset.mem_filter.mp hab).2).congr_fun fun p => ?_
    simp only [C,map_mul]
    congr 1
    ring
  let B (p : P) := 2 * ((∑ a ∈ A, ‖v a p‖ ^ 2) + ∑ ab ∈ edges f A, C ab p)
  have hb : HasSum B (2 * ∑ a ∈ A, Q a) := by
    have h₁ : HasSum (fun p => ∑ a ∈ A, ‖v a p‖ ^ 2) (∑ a ∈ A, Q a) :=
      hasSum_sum fun a _ => hq a
    have h₂ : HasSum (fun p => ∑ ab ∈ edges f A, C ab p) (∑ _ab ∈ edges f A, (0:ℝ)) :=
      hasSum_sum hz
    rw [Finset.sum_const_zero] at h₂
    simpa only [add_zero] using (h₁.add h₂).mul_left 2
  have hle (p) : R p ≤ B p := group_site f r A p (fun a => v a p) (fun a ha => hv a ha p)
  change (∑ p : S, R p.val) ≤ _
  rw [show (∑ p : S, R p.val) = ∑ p ∈ S, R p from Finset.sum_attach S R]
  exact (Finset.sum_le_sum (fun p _ => hle p)).trans
    ((hb.summable.sum_le_tsum S (fun p _ => (sq_nonneg _).trans (hle p))).trans_eq hb.tsum_eq)

theorem dot_estimate {ι : Type} [Fintype ι] (c b : ι → ℂ)
    (h : (∑ i, ‖b i‖ ^ 2) ≤ 2 * (star c ⬝ᵥ b).re) :
    (star c ⬝ᵥ b).re ≤ 2 * (star c ⬝ᵥ c).re := by
  have hp : 4 * (star c ⬝ᵥ b).re ≤ 4 * (star c ⬝ᵥ c).re + (∑ i, ‖b i‖ ^ 2) := by
    simp only [dotProduct,Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hn := sq_nonneg ‖2 * c i - b i‖
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at hn ⊢
    linarith only [hn]
  linarith

theorem row_entries (r : P → E2) (f : P → Frame x z) (S : Finset P)
    {s : ℝ} (d : Disk s) (pos : P → E2) (u : ℝ) (c : S → ℂ) (p : S) :
    (∑ a ∈ labelsOn f S, mark f r a p *
      liftDisk pos u d S (fun q => conj (mark f r a q) * c q) p) =
      2 * ((U r f S (T pos u S d)).mulVec c) p := by
  simp only [liftDisk, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,U,Matrix.add_apply,avg,Matrix.of_apply,first_product,
    Finset.mul_sum,T,Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show ∑ a ∈ labelsOn f S, mark f r a p *
      (kernel pos u d p q * (conj (mark f r a q) * c q)) =
      (∑ a ∈ labelsOn f S, mark f r a p * conj (mark f r a q)) * kernel pos u d p q * c q by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring]
  ring

end Row

/-- Z IV.2, contraction of the row of smaller disks. This is the
general grouping argument for a scalar contraction. The cross terms
vanish on the entire domain of the maps before finite compression. -/
def ZGrouped : Prop :=
  ∀ {P : Type} {pos r : P → E2} {u x z : ℝ} {f : P → Frame x z}, 0 < u →
    Scalar pos u → ∀ s : ℝ, 0 < s → s ≤ 1/2 → 2*s ≤ √(max 0 (1-z)) →
    (∀ a b, Partner f a b → Gap pos z (fun p => mark f r a p * conj (mark f r b p))) →
    ∀ (S : Finset P) (d : Disk s), PositiveContraction (U r f S (T pos u S d))


theorem grouped_of_scalar (h : ZScalarPairing) : ZGrouped := by
  intro P pos r u x z f hu hs s hs₀ hs₁ hsep hg S d
  have hdiag := lift_sum hs hs₀ hs₁ d S
  have hcross := h hu hs hs₀ hs₁ d S hsep
  have ht := T_pc hs hs₀ hs₁ S d
  let K := T pos u S d
  let M := U r f S K
  have hav := avg_positive r f S ht.pos
  have hM : M.PosSemidef := hav.add hav
  refine ⟨hM, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub hM.isHermitian) fun c => ?_⟩
  let A := labelsOn f S
  let v (a : E2) (p : S) := conj (mark f r a p) * c p
  let y (a : E2) := liftDisk pos u d S (v a)
  let b (p : S) := ∑ a ∈ A, mark f r a p * y a p
  have hy (a) (ha : a ∉ A) (p : P) : y a p = 0 := by
    have hn (q : S) : a ∉ (f q).labels := fun hq => ha (Finset.mem_biUnion.mpr ⟨q,q.2,hq⟩)
    unfold y liftDisk
    apply Finset.sum_eq_zero
    intro q _
    simp [v,mark,hn q]
  choose Q hQ hle using fun a => hdiag (v a)
  have hm_bound (a b : E2) (hab : Partner f a b) (p : P) :
      ‖mark f r a p * conj (mark f r b p)‖ ≤ 1 := by
    rw [← partner_product hab r p]
    unfold difference
    split <;> simp
  have hb := row_bound f r A y hy Q hQ
    (fun a b hab => hcross _ (hm_bound a b hab) (hg a b hab) (v a) (v b)) S
  have he : (∑ a ∈ A, (star (v a) ⬝ᵥ K.mulVec (v a)).re) = (star c ⬝ᵥ b).re := by
    rw [← Complex.re_sum]
    congr 1
    unfold dotProduct
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    unfold b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    change star (conj (mark f r a p) * c p) * (K.mulVec (v a)) p =
      star (c p) * (mark f r a p * (K.mulVec (v a)) p)
    simp only [Complex.star_def,map_mul,starRingEnd_self_apply]
    ring
  have hq : (∑ a ∈ A, Q a) ≤ (star c ⬝ᵥ b).re :=
    (Finset.sum_le_sum fun a _ => hle a).trans_eq he
  have hdot := dot_estimate c b (hb.trans (mul_le_mul_of_nonneg_left hq (by norm_num)))
  have hrow : b = (2:ℂ) • M.mulVec c := funext (row_entries r f S d pos u c)
  rw [hrow,dotProduct_smul,smul_eq_mul] at hdot
  rw [two_mul,Complex.add_re] at hdot
  change 0 ≤ star c ⬝ᵥ (1 - M).mulVec c
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Complex.nonneg_iff,
    Complex.sub_re,Complex.sub_im]
  have hm := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg c)).2
  have hc := (Complex.nonneg_iff.mp
    ((Matrix.PosSemidef.one : (1 : Matrix S S ℂ).PosSemidef).dotProduct_mulVec_nonneg c)).2
  rw [Matrix.one_mulVec] at hc
  exact ⟨by linarith only [hdot],by rw [← hc,← hm,sub_zero]⟩

/-- Identification of diagonal and pair terms for smooth multipliers.
In each growing window, approximate both sharp traces using a common
index for the smooth cutoffs. Neither squared ordinary trace occurs
in these data. -/
structure TraceData {W : Windows pos} (L : Limits pos r f u W) (s : ℝ) where
  j : ℕ → ℕ
  inc : StrictMono j
  big : ℕ → Disk (1/2)
  small : ℕ → Disk s
  big_diag : Tendsto (fun n => ((𝓕 (big n).φ) 0).re) atTop (𝓝 (π / 4))
  small_diag : Tendsto (fun n => ((𝓕 (small n).φ) 0).re) atTop (𝓝 (π * s ^ 2))
  pair : Tendsto (fun n =>
    let S := W.S (L.k (j n))
    tau (Z u S) (T pos u S (big n) * avg r f S (T pos u S (small n))))
      atTop (𝓝 (lens (1/2) s L.η))
  diff : Tendsto (fun n =>
    let S := W.S (L.k (j n))
    (∑ p, ∑ q, correction r f S (T pos u S (small n)) p q) / Z u S)
      atTop (𝓝 (lens s s L.ζ))

/-- Z II.2 and IV.1–2, the diagonal formula and pair expansions against
the two normalized aggregate autocorrelations. -/
def ZPairData : Prop :=
  ∀ {P : Type} {pos r : P → E2} {u x z : ℝ} {f : P → Frame x z}, 0 < u →
    Scalar pos u → ∀ {W : Windows pos} (L : Limits pos r f u W),
    ∀ s, 0 < s → s ≤ 1/2 → Nonempty (TraceData L s)

/-- Inequalities (1) (lower bound), (2), (3) with the ordinary and
difference diffractions in their respective places. -/
structure Tests (u x z : ℝ) (η ζ : Measure E2) : Prop where
  one : π/2 - u ≤ lens (1/2) (1/2) η
  two : ∀ s : ℝ, 0 < s → s ≤ 1/2 → 2*s ≤ √(max 0 (1-z)) →
    π/4 + 2 * (π * s^2) - 2 * lens (1/2) s η ≤ u
  three : ∀ s : ℝ, 0 < s → s ≤ √(1-x) - 1/2 →
    2 * (π*s^2)^2 / (u - π/4) - π*s^2 ≤ lens s s ζ

variable {W : Windows pos} {L : Limits pos r f u W}

theorem selected_tests (hP : ZPairData) (hG : ZGrouped)
    (hu : 0 < u) (hπ : π/4 < u) (hx : 0 < x) (hsam : Scalar pos u)
    (hg : Gaps pos r f) (L : Limits pos r f u W) : Tests u x z L.η L.ζ := by
  have hmain (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1/2) :
      (s = 1/2 → π/2 - u ≤ lens (1/2) s L.η) ∧
      (2*s ≤ √(max 0 (1-z)) → π/4 + 2 * (π * s^2) - 2 * lens (1/2) s L.η ≤ u) ∧
      (s ≤ √(1-x) - 1/2 → 2 * (π*s^2)^2 / (u - π/4) - π*s^2 ≤ lens s s L.ζ) := by
    obtain ⟨A⟩ := hP hu hsam L s hs hs'
    let S (n : ℕ) := W.S (L.k (A.j n))
    let d (n : ℕ) := Z u (S n)
    let B (n : ℕ) := T pos u (S n) (A.big n)
    let C (n : ℕ) := T pos u (S n) (A.small n)
    let V (n : ℕ) := avg r f (S n) (C n)
    let M (n : ℕ) := U r f (S n) (C n)
    let H (n : ℕ) := (∑ p, ∑ q, correction r f (S n) (C n) p q) / d n
    have hne (n) : (S n).Nonempty := W.ne _
    have hd (n) : 0 ≤ d n := div_nonneg (Nat.cast_nonneg _) hu.le
    have hB (n) : PositiveContraction (B n) := T_pc hsam (by norm_num) le_rfl _ _
    have hC (n) : PositiveContraction (C n) := T_pc hsam hs hs' _ _
    have hi : Tendsto (fun n => tau (d n) (1 : Matrix (S n) (S n) ℂ)) atTop (𝓝 u) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (tau_id hu (hne n)).symm)
    have hb : Tendsto (fun n => tau (d n) (B n)) atTop (𝓝 (π/4)) :=
      A.big_diag.congr' (Eventually.of_forall fun n =>
        (tau_T (pos := pos) hu (hne n) (A.big n)).symm)
    have ht : Tendsto (fun n => tau (d n) (C n)) atTop (𝓝 (π*s^2)) :=
      A.small_diag.congr' (Eventually.of_forall fun n =>
        (tau_T (pos := pos) hu (hne n) (A.small n)).symm)
    have hv : Tendsto (fun n => tau (d n) (V n)) atTop (𝓝 (π*s^2)) :=
      ht.congr' (Eventually.of_forall fun n => (tau_avg r f (S n) (d n) (C n)).symm)
    have hm : Tendsto (fun n => tau (d n) (M n)) atTop (𝓝 (2 * (π*s^2))) :=
      (ht.const_mul 2).congr' (Eventually.of_forall fun n => (tau_U r f (S n) (d n) (C n)).symm)
    have hp : Tendsto (fun n => tau (d n) (B n * V n)) atTop (𝓝 (lens (1/2) s L.η)) := A.pair
    have hmix : Tendsto (fun n => tau (d n) (B n * M n)) atTop (𝓝 (2 * lens (1/2) s L.η)) :=
      (hp.const_mul 2).congr' (Eventually.of_forall fun n =>
        (tau_mul_U r f (S n) (d n) (B n) (C n)).symm)
    refine ⟨?_,?_,?_⟩
    · intro he
      have h := le_of_tendsto_of_tendsto' ((hb.add hv).sub hp) hi fun n =>
        complementary_trace (hd n) (hB n).compl (avg_complement r f (S n) (hC n))
      rw [he] at h ⊢
      linarith only [h]
    · intro hsep
      have hz : z < 1 := by
        by_contra! h
        rw [max_eq_left (by linarith : 1-z ≤ 0),sqrt_zero] at hsep
        linarith
      have hg' (a b : E2) (hab : Partner f a b) :
          Gap pos z (fun p => mark f r a p * conj (mark f r b p)) := by
        simp_rw [← partner_product hab r]
        exact hg.double hz (a,b)
      exact le_of_tendsto_of_tendsto' ((hb.add hm).sub hmix) hi fun n =>
        complementary_trace (hd n) (hB n).compl
          (hG hu hsam s hs hs' hsep hg' (S n) (A.small n)).compl
    · intro hsep
      rw [lens_zero L.gapη (by linarith : 1/2 + s ≤ √(1-x)),mul_zero] at hmix
      exact repeated_pair_limit B C M d H hd hB hC
        (fun n => U_hermitian r f (S n) (hC n))
        (fun n => U_upper r f (S n) (hC n) (hd n)) hπ hi hb ht hm hmix A.diff
  refine ⟨(hmain (1/2) (by norm_num) le_rfl).1 rfl,
    fun s h h' => (hmain s h h').2.1,fun s h h' => (hmain s h ?_).2.2 h'⟩
  have h₁ : √(1-x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  linarith


/-! The remaining named inputs concern only real numbers and limit
measures. In particular their statements do not mention layers, a
selected class, or rigidity. -/

def HalfDisks (η : Measure E2) := ∀ c : E2, η (Metric.ball c (1/2)) ≤ 1

theorem Joint.half {η ζ : Measure E2} (h : Joint x η ζ) : HalfDisks η ∧ HalfDisks ζ := by
  constructor
  · intro c
    simpa using h _ _ (ball_region c) empty_region (by simp [Cross])
  · intro c
    simpa using h _ _ empty_region (ball_region c) (by simp [Cross])

structure Parameters (u x z : ℝ) : Prop where
  lo : √3/2 ≤ u
  hi : u ≤ 1
  hx : 1/2 < x
  hxz : x ≤ z
  hz : z ≤ 2*x
  det : u ^ (-2 : ℤ) = 4 * x^2 - (2*x-z)^2

theorem Parameters.pi_lt (h : Parameters u x z) : π/4 < u := by
  have h3 : 1.7 < √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  linarith only [h.lo,h3,Real.pi_lt_d4]

theorem Parameters.lt_one (h : Parameters u x z) : x < 1 := by
  have hp : 0 < u := lt_trans (by positivity) h.pi_lt
  have hu : 3/4 ≤ u^2 := by
    nlinarith [h.lo,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have hi : u ^ (-2 : ℤ) ≤ 4/3 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl,zpow_neg,zpow_natCast,
      ← one_div,div_le_iff₀ (by positivity : 0 < u^2)]
    linarith
  rw [h.det] at hi
  have hb : (2*x-z)^2 ≤ x^2 := pow_le_pow_left₀ (by linarith [h.hz]) (by linarith [h.hxz]) 2
  nlinarith

/-- The scalar calculations used from Z IV.2–4. The large range uses
the Y boxes, the intermediate range a single numerical disk comparison,
and the small range the angular estimate and three circular segments. -/
structure ZCalculation : Prop where
  boxes : ∀ {u x z : ℝ} {η : Measure E2} [IsLocallyFiniteMeasure η],
    Parameters u x z → HalfDisks η → η (Metric.ball 0 (√(1-x))) = 0 →
    π/2 - u ≤ lens (1/2) (1/2) η →
    (∀ s : ℝ, 0 < s → s ≤ 1/2 → 2*s ≤ √(max 0 (1-z)) →
      π/4 + 2 * (π*s^2) - 2 * lens (1/2) s η ≤ u) →
    2 * (√(1-x) - 1/2) ≤ √(max 0 (1-z)) →
    (x = 2/3 ∧ z = 2/3) ∨ √(max 0 (1-z)) ≤ 1/4
  intermediate : ∀ {u x z : ℝ}, Parameters u x z → x < z →
    0.30 ≤ √(max 0 (1-z)) → √(max 0 (1-z)) < 2 * (√(1-x) - 1/2) →
    let s := min 0.20 (√(1-x) - 1/2)
    overlapArea s s (√(max 0 (1-z))) < 2 * (π*s^2)^2 / (u - π/4) - π*s^2
  small : ∀ {u x z : ℝ} {η ζ : Measure E2}
      [IsLocallyFiniteMeasure η] [IsLocallyFiniteMeasure ζ],
    Parameters u x z → x < z → HalfDisks η → HalfDisks ζ →
    η (Metric.ball 0 (√(1-x))) = 0 → ζ (Metric.ball 0 (√(max 0 (1-z)))) = 0 →
    π/2 - u ≤ lens (1/2) (1/2) η → Joint x η ζ →
    √(max 0 (1-z)) ≤ 0.30 →
    let e := √(max 0 (1-z))
    0 < e ∧ 0.70 < √(1-x) ∧ ζ.real (Metric.ball 0 0.40) ≤ 20*e^3
  segments : ∀ e : ℝ, 0 < e → e ≤ 0.30 →
    (e ≤ 0.20 → overlapArea 0.20 0.20 e ≤ 0.126) ∧
    (0.20 ≤ e → e ≤ 0.25 → overlapArea 0.20 0.20 e ≤ 0.050) ∧
    (0.25 ≤ e → overlapArea 0.20 0.20 e ≤ 0.034)
  radial : ∀ {ζ : Measure E2} [IsLocallyFiniteMeasure ζ] {e s : ℝ},
    ζ (Metric.ball 0 e) = 0 → 0 ≤ e → 0 < s →
    lens s s ζ ≤ ζ.real (Metric.ball 0 (2*s)) * overlapArea s s e

theorem small_final (hC : ZCalculation) (hπ : π/4 < u) (hu : u ≤ 1)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 0.30) :
    20*e^3*overlapArea 0.20 0.20 e <
      2 * (π*0.20^2)^2 / (u - π/4) - π*0.20^2 := by
  apply lt_trans (b := (0.021:ℝ))
  · obtain ⟨h₁,h₂,h₃⟩ := hC.segments e he he'
    have haux {b c : ℝ} (hb : e ≤ b) (hc : overlapArea 0.20 0.20 e ≤ c)
        (hbc : 20*b^3*c < 0.021) : 20*e^3*overlapArea 0.20 0.20 e < 0.021 :=
      lt_of_le_of_lt (mul_le_mul (by gcongr) hc (measureReal_nonneg) (by
        have := he.trans_le hb
        positivity)) hbc
    rcases le_total e 0.20 with h|h
    · exact haux h (h₁ h) (by norm_num)
    rcases le_total e 0.25 with h'|h'
    · exact haux h' (h₂ h h') (by norm_num)
    · exact haux he' (h₃ h') (by norm_num)
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ (sub_pos.mpr hπ)]
    have hb := mul_le_mul_of_nonneg_left hu (show 0 ≤ 0.021 + π * 0.20^2 by positivity)
    nlinarith only [hb,Real.pi_gt_d4,sq_nonneg (π - 3.1415)]

theorem exclude (hC : ZCalculation) {η ζ : Measure E2}
    [IsLocallyFiniteMeasure η] [IsLocallyFiniteMeasure ζ]
    (hp : Parameters u x z) (hxz : x < z) (hg : η (Metric.ball 0 (√(1-x))) = 0)
    (hd : ζ (Metric.ball 0 (√(max 0 (1-z)))) = 0) (hj : Joint x η ζ)
    (ht : Tests u x z η ζ) : False := by
  obtain ⟨hη,hζ⟩ := hj.half
  let e := √(max 0 (1-z))
  by_cases he : e ≤ 0.30
  · obtain ⟨he₀,hh,hm⟩ := hC.small hp hxz hη hζ hg hd ht.one hj he
    have hlow := ht.three 0.20 (by norm_num) (by linarith)
    have hup := hC.radial hd he₀.le (by norm_num : (0:ℝ) < 0.20)
    rw [show (2:ℝ)*0.20 = 0.40 by norm_num] at hup
    exact (small_final hC hp.pi_lt hp.hi he₀ he).not_ge
      ((hlow.trans hup).trans (mul_le_mul_of_nonneg_right hm measureReal_nonneg))
  by_cases hbig : 2 * (√(1-x) - 1/2) ≤ e
  · rcases hC.boxes hp hη hg ht.one ht.two hbig with ⟨ha,hb⟩|h
    · exact hxz.ne (ha.trans hb.symm)
    · exact he (h.trans (by norm_num))
  have hi := hC.intermediate hp hxz (le_of_not_ge he) (lt_of_not_ge hbig)
  let s : ℝ := min 0.20 (√(1-x) - 1/2)
  have hs : 0 < s := lt_min (by norm_num) (by linarith)
  have hs' : s ≤ 0.20 := min_le_left _ _
  have hm : ζ.real (Metric.ball 0 (2*s)) ≤ 1 := by
    have hm' := (measure_mono (Metric.ball_subset_ball (by linarith :
      2*s ≤ (1:ℝ)/2))).trans (hζ 0)
    simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top hm'
  have hup := hC.radial hd (Real.sqrt_nonneg _) hs
  exact hi.not_ge (((ht.three s hs (min_le_right _ _)).trans hup).trans
    (mul_le_of_le_one_left measureReal_nonneg hm))

end ShortPair

open ShortPair

/-- Section 8.2 of *Reflections*. Assume an exact configuration with all
layer areas at most two and exclude `Short D`. In the chosen exclusive
class of area at least `√3`, the reduced reciprocal squared lengths cannot
satisfy `x = y < z < 2x`. The named analytic inputs are general sampling,
boundary, trace and scalar statements from Z II and IV. -/
theorem short_pair_false (hH : Horizontal) (hS : ZScalarData) (hW : ZDisks)
    (hB : ZBoundary) (hJ : ZJointBessel) (hK : ZScalarPairing) (hP : ZPairData)
    (hC : ZCalculation) {X : Config} (hX : Exact X)
    {D : PlanarLayerDecomp X} (hA : Areas D 2) (hn : ¬ Short D) {i : D.Layer}
    (hlo : √3 ≤ area2 (D.basis i)) (hex : Exclusive D i)
    (R : ReducedBasis2 (DualLattice2 (D.basis i)))
    (harea : area2 ![R.v,R.w] = (area2 (D.basis i))⁻¹)
    (hxy : ‖R.v‖ ^ 2 = ‖R.w‖ ^ 2) (hyz : ‖R.w‖ ^ 2 < ‖R.v - R.w‖ ^ 2)
    (hlt : ‖R.v - R.w‖ ^ 2 < ‖R.v‖ ^ 2 + ‖R.w‖ ^ 2) : False := by
  have hx : 1 / 2 < ‖R.v‖ ^ 2 :=
    lt_of_not_ge fun h => hn ⟨i,_,R.hasSq_v,h⟩
  let u := area2 (D.basis i) / 2
  have hu : 0 < u := half_pos (abs_pos.mpr (det2_ne_zero_of_indep (D.indep i)))
  have hdet := (reduced_det_identity R u hu (by
    rw [harea,one_div,show 2*u = area2 (D.basis i) by unfold u; ring])).2.2.2
  have hp : Parameters u (‖R.v‖ ^ 2) (‖R.v - R.w‖ ^ 2) := by
    refine ⟨by unfold u; linarith,by unfold u; linarith [hA i],hx,by linarith,by linarith,?_⟩
    rw [← hxy] at hdet
    rw [hdet]
    ring
  obtain ⟨f,hs,hd⟩ := frames_of_selected R hx hp.lt_one hxy hyz hlt
  have hxz := hxy.trans_lt hyz
  have hg := selected_gaps hH hX hA hex hx hp.lt_one hxz hs hd
  have hsam := restrict_scalar hS hX hA i
  obtain ⟨W⟩ := hW (samePositions D i) ⟨⟨i,Congruent.refl _⟩⟩ hsam.counts
  have hx₀ : 0 < ‖R.v‖ ^ 2 := by linarith
  obtain ⟨L,hj⟩ := selected_limits hJ hB hu hsam hx₀ hp.lt_one hg W
  let := L.locη
  let := L.locζ
  exact exclude hC hp hxz L.gapη L.gapζ hj (selected_tests hP (grouped_of_scalar hK) hu hp.pi_lt hx₀ hsam hg L)

end Layers
