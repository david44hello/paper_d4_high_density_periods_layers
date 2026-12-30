-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import Mathlib.Topology.UrysohnsLemma
public import MarkedGaps.Ambient
public import MarkedGaps.Contact

/-!
# Lifting transverse translation limits
Version 1.00. A continuous partition of unity along the two periods recovers
the counting measure of the transverse list, with all multiplicities.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.Lifting

open FourierGaps D4GaussianOptimality Filter
open scoped InnerProductSpace Topology

variable {X Z : Config} {a b : E4} {ih iv : Plane →ₗᵢ[ℝ] E4} {p q v w : Plane}

private def tent (x : ℝ) : ℝ := max (1 - |x|) 0

private theorem tent_continuous : Continuous tent := by
  unfold tent
  fun_prop

private theorem tent_nonzero {x : ℝ} (hx : tent x ≠ 0) : |x| ≤ 1 := by
  by_contra! h
  exact hx (max_eq_right (by linarith : 1 - |x| ≤ 0))

/-- Only the two integer shifts on either side of the origin can contribute. -/
private theorem tent_sum (x : ℝ) : ∑' m : ℤ, tent (x + m) = 1 := by
  let k := -⌊x⌋
  have h0 : 0 ≤ x + (k : ℝ) := by
    rw [show (k : ℝ) = -(⌊x⌋ : ℝ) by simp [k]]
    linarith [Int.floor_le x]
  have h1 : x + (k : ℝ) < 1 := by
    rw [show (k : ℝ) = -(⌊x⌋ : ℝ) by simp [k]]
    linarith [Int.lt_floor_add_one x]
  rw [tsum_eq_sum (s := {k, k - 1})]
  · rw [Finset.sum_pair (by omega : k ≠ k - 1), Int.cast_sub, Int.cast_one,
      tent, tent, abs_of_nonneg h0, abs_of_nonpos (by linarith : x + ((k : ℝ) - 1) ≤ 0),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    apply max_eq_right
    rcases (show m ≤ k - 2 ∨ k + 1 ≤ m by omega) with h | h
    · have h' : (m : ℝ) ≤ k - 2 := by exact_mod_cast h
      linarith [neg_le_abs (x + (m : ℝ))]
    · have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
      linarith [le_abs_self (x + (m : ℝ))]

private def weight (v w x : Plane) := tent ⟪v, x⟫_ℝ * tent ⟪w, x⟫_ℝ

private theorem weight_continuous : Continuous (weight v w) :=
  (tent_continuous.comp (continuous_const.inner continuous_id)).mul
    (tent_continuous.comp (continuous_const.inner continuous_id))

private theorem weight_compact (h : PeriodPlane.Coordinates X a b ih iv p q v w) :
    HasCompactSupport (weight v w) := by
  let A : ℝ × ℝ → Plane := fun z => z.1 • p + z.2 • q
  have hA : Continuous A := by unfold A; fun_prop
  have hk := isCompact_Icc (a := (-1 : ℝ)) (b := 1)
  apply HasCompactSupport.intro ((hk.prod hk).image hA)
  intro x hx
  by_contra hn
  unfold weight at hn
  refine hx ⟨(⟪v, x⟫_ℝ, ⟪w, x⟫_ℝ), ⟨abs_le.mp (tent_nonzero (left_ne_zero_of_mul hn)),
    abs_le.mp (tent_nonzero (right_ne_zero_of_mul hn))⟩, ?_⟩
  exact h.toReducedPair.direct_expansion (by rw [h.toReducedPair.direct_span_top]; trivial)

private def probe (h : PeriodPlane.OrthogonalPlanes a b ih iv) (v w : Plane)
    (f : Plane → ℝ) (z : E4) : ℝ :=
  weight v w ((Horizontal.assemble h).symm z).1 * f ((Horizontal.assemble h).symm z).2

private theorem probe_continuous (h : PeriodPlane.OrthogonalPlanes a b ih iv)
    {f : Plane → ℝ} (hf : Continuous f) : Continuous (probe h v w f) :=
  (weight_continuous.comp (Horizontal.assemble h).symm.continuous.fst).mul
    (hf.comp (Horizontal.assemble h).symm.continuous.snd)

private theorem probe_compact (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    {f : Plane → ℝ} (hk : HasCompactSupport f) :
    HasCompactSupport (probe h.toOrthogonalPlanes v w f) := by
  let A := Horizontal.assemble h.toOrthogonalPlanes
  apply HasCompactSupport.intro (((weight_compact h).isCompact.prod hk.isCompact).image A.continuous)
  intro z hz
  by_contra hn
  unfold probe at hn
  exact hz ⟨A.symm z, ⟨subset_tsupport _ (left_ne_zero_of_mul hn),
    subset_tsupport _ (right_ne_zero_of_mul hn)⟩, A.apply_symm_apply _⟩

private theorem probe_apply (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (f : Plane → ℝ) (x y : Plane) (m n : ℤ) :
    probe h.toOrthogonalPlanes v w f (ih (x + (m : ℝ) • p + (n : ℝ) • q) + iv y) =
      tent (⟪v, x⟫_ℝ + m) * tent (⟪w, x⟫_ℝ + n) * f y := by
  change probe _ _ _ _ (Horizontal.assemble h.toOrthogonalPlanes
    (x + (m : ℝ) • p + (n : ℝ) • q, y)) = _
  rw [probe, ContinuousLinearEquiv.symm_apply_apply]
  simp only [weight, inner_add_right, inner_smul_right, h.vp, h.vq, h.wp, h.wq,
    mul_one, mul_zero, add_zero]

private theorem compact_summable (X : Config) {g : E4 → ℝ} (hk : HasCompactSupport g) :
    Summable (fun i => g (X.pos i)) := by
  obtain ⟨R, hR⟩ := hk.isCompact.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine summable_of_ne_finset_zero (s := X.window (R + 1)) fun i hi => ?_
  by_contra hn
  have hle : ‖X.pos i‖ ≤ R := hR _ (subset_tsupport g hn)
  exact hi (Config.mem_window.mpr (by linarith))

/-- Testing the full translate with the horizontal weight gives exactly
one copy of the transverse test per orbit. -/
private theorem probe_sum (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (D : Orbits.Decomposition X ih iv p q) (t : Plane)
    {f : Plane → ℝ} (hk : HasCompactSupport f) :
    (∑' i : X.Site, probe h.toOrthogonalPlanes v w f (X.pos i + iv t)) =
      ∑' i : D.Y.Site, f (D.Y.pos i + t) := by
  let g : X.Site → ℝ := fun i => probe h.toOrthogonalPlanes v w f (X.pos i + iv t)
  have hs : Summable g := compact_summable (X.translate (iv t)) (probe_compact h hk)
  have hs' := D.label.summable_iff.mpr hs
  change (∑' i, g i) = _
  refine (D.label.tsum_eq g).symm.trans (hs'.tsum_prod.trans ?_)
  refine tsum_congr fun i => ?_
  refine (hs'.prod_factor i).tsum_prod.trans ?_
  have he (m n : ℤ) : (g ∘ D.label) (i,m,n) =
      tent (⟪v, D.off i⟫_ℝ + m) * tent (⟪w, D.off i⟫_ℝ + n) * f (D.Y.pos i + t) := by
    change probe _ _ _ _ (X.pos (D.label (i,m,n)) + iv t) = _
    rw [D.positions, add_assoc, ← map_add, probe_apply h]
  simp only [he, tsum_mul_right, tsum_mul_left, tent_sum, mul_one, one_mul]

/-- A cutoff in the mark variable lets us forget the marks in a vague limit. -/
private theorem unmarked_limit {A Y : Marked} {t : ℕ → Plane}
    (hy : ∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => Marked.test f (A.translate (t n))) atTop (𝓝 (Marked.test f Y)))
    {f : Plane → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun n => ∑' i : A.Site, f (A.pos i + t n)) atTop (𝓝 (∑' i : Y.Site, f (Y.pos i))) := by
  let F : Plane × ℂ → ℝ := fun z => f z.1 * tent (‖z.2‖ - 1)
  have hc : Continuous F :=
    (hf.comp continuous_fst).mul
      (tent_continuous.comp (continuous_snd.norm.sub continuous_const))
  have hF : HasCompactSupport F := by
    apply HasCompactSupport.intro (hk.isCompact.prod (isCompact_closedBall (0 : ℂ) 2))
    intro z hz
    by_contra hn
    refine hz ⟨subset_tsupport _ (left_ne_zero_of_mul hn), ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle := (abs_le.mp (tent_nonzero (right_ne_zero_of_mul hn))).2
    linarith
  have he (B : Marked) : Marked.test F B = ∑' i : B.Site, f (B.pos i) := by
    refine tsum_congr fun i => ?_
    simp [F, tent, B.unit]
  have ht := hy F hc hF
  simp_rw [he] at ht
  exact ht

/-- Regard an unmarked list in the transverse plane as an ambient configuration. -/
private def embedded (iv : Plane →ₗᵢ[ℝ] E4) (Y : Marked) : Config where
  Site := Y.Site
  pos i := iv (Y.pos i)
  finite r := by simpa only [iv.norm_map] using Y.finite r

private theorem transverse_equiv (iv : Plane →ₗᵢ[ℝ] E4) {Y W : Marked}
    (ht : ∀ f : Plane → ℝ, Continuous f → HasCompactSupport f →
      (∑' i : Y.Site, f (Y.pos i)) = ∑' i : W.Site, f (W.pos i)) :
    ∃ e : Y.Site ≃ W.Site, ∀ i, W.pos (e i) = Y.pos i := by
  have he : ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      (∑' i : Y.Site, f (iv (Y.pos i))) = ∑' i : W.Site, f (iv (W.pos i)) := by
    intro f hf hk
    exact ht (f ∘ iv) (hf.comp iv.continuous)
      (hk.comp_isClosedEmbedding iv.isometry.isClosedEmbedding)
  obtain ⟨e, h⟩ := sameTestSums (X := embedded iv Y) (Y := embedded iv W) he
  exact ⟨e, fun i => iv.injective (h i)⟩

private theorem limit_coordinates (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    {s : ℕ → E4} (hz : Config.Vague (fun n => X.translate (s n)) Z) :
    PeriodPlane.Coordinates Z a b ih iv p q v w := by
  have hper (u : E4) (hu : IsPeriod X u) : IsPeriod Z u :=
    period_of_limits _ _ _ hz (hz.limit_shift (p := fun _ => u)
      tendsto_const_nhds (fun n => hu.translate (s n)))
  exact ⟨h.toOrthogonalPlanes, h.toReducedPair, h.ambient.toReducedPair,
    hper _ h.ambient.period_p, hper _ h.ambient.period_q, h.ambient.lattice⟩

/-- The transverse list of any full limit along the given translates agrees
as a counting measure with the prescribed marked limit after forgetting marks. -/
theorem transverse_of_vague {Y : Marked} {t : ℕ → Plane}
    (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (D : Orbits.Decomposition X ih iv p q) (B : Orbits.Decomposition Z ih iv p q)
    (hy : ∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => Marked.test f ((Reduced.transverse D v).translate (t n)))
        atTop (𝓝 (Marked.test f Y)))
    (hz : Config.Vague (fun n => X.translate (iv (t n))) Z) :
    ∃ e : Y.Site ≃ B.Y.Site, ∀ i, B.Y.pos (e i) = Y.pos i := by
  apply transverse_equiv iv
  intro f hf hk
  have hlim : Tendsto (fun n => ∑' i : D.Y.Site, f (D.Y.pos i + t n))
      atTop (𝓝 (∑' i : Y.Site, f (Y.pos i))) :=
    unmarked_limit (A := Reduced.transverse D v) (t := t) hy hf hk
  let g := probe h.toOrthogonalPlanes v w f
  have hfull := hz g (probe_continuous _ hf) (probe_compact h hk)
  have he : (∑' i : Z.Site, g (Z.pos i)) = ∑' i : B.Y.Site, f (B.Y.pos i) := by
    simpa only [map_zero, add_zero] using probe_sum (limit_coordinates h hz) B 0 hk
  rw [← he]
  exact tendsto_nhds_unique hlim (hfull.congr fun n => probe_sum h D (t n) hk)

/-- Lift the occurrence indexing of a prescribed transverse limit to any
ambient limit taken along the same sequence of vertical translations. -/
theorem lift_of_vague {Y : Marked} {t : ℕ → Plane}
    (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (D : Orbits.Decomposition X ih iv p q)
    (hy : ∀ f : Plane × ℂ → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => Marked.test f ((Reduced.transverse D v).translate (t n)))
        atTop (𝓝 (Marked.test f Y)))
    (hz : Config.Vague (fun n => X.translate (iv (t n))) Z) (hb : Z.TranslationBounded) :
    ∃ (off : Y.Site → Plane) (label : Y.Site × (ℤ × ℤ) ≃ Z.Site),
      ∀ (i : Y.Site) (m n : ℤ), Z.pos (label (i,m,n)) =
        ih (off i + (m : ℝ) • p + (n : ℝ) • q) + iv (Y.pos i) := by
  obtain ⟨B⟩ := Orbits.exists_decomposition hb (limit_coordinates h hz)
  obtain ⟨e, he⟩ := transverse_of_vague h D B hy hz
  refine ⟨B.off ∘ e, (e.prodCongr (Equiv.refl _)).trans B.label, fun i m n => ?_⟩
  rw [← he i]
  exact B.positions (e i) m n

/-- A transverse translation limit lifts to a full translation limit with the
unit gap. All occurrences of the limit are indexed by the given transverse
list and the two integer period coordinates. -/
theorem lift {Y : Marked}
    (hb : X.TranslationBounded) (hg : X.UnitGap)
    (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (D : Orbits.Decomposition X ih iv p q)
    (hy : (Reduced.transverse D v).TranslatedLimit Y) :
    ∃ (Z : Config) (s : ℕ → E4), Config.Vague (fun n => X.translate (s n)) Z ∧
      Z.TranslationBounded ∧ Z.UnitGap ∧
      ∃ (off : Y.Site → Plane) (label : Y.Site × (ℤ × ℤ) ≃ Z.Site),
        ∀ (i : Y.Site) (m n : ℤ), Z.pos (label (i,m,n)) =
          ih (off i + (m : ℝ) • p + (n : ℝ) • q) + iv (Y.pos i) := by
  obtain ⟨t, ht⟩ := hy
  obtain ⟨φ, Z, hφ, hz, hzb, hzg⟩ := Ambient.translate_subseq hb hg (fun n => iv (t n))
  refine ⟨Z, fun n => iv (t (φ n)), hz, hzb, hzg, ?_⟩
  exact lift_of_vague (t := t ∘ φ) h D
    (fun f hf hk => (ht f hf hk).comp hφ.tendsto_atTop) hz hzb

/-- A simple transverse filling makes the ambient positions simple as well.
Restricting the global occurrence labels to one plane gives an equivalence
with the integer pairs acting by the two prescribed horizontal periods. -/
theorem fibers_of_filling {Y : Marked} {t e f : Plane}
    (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (hfill : ∃ E : ℤ × ℤ ≃ Y.Site, ∀ i j : ℤ,
      ⟪e, Y.pos (E (i,j)) - t⟫_ℝ = i ∧ ⟪f, Y.pos (E (i,j)) - t⟫_ℝ = j)
    (off : Y.Site → Plane) (label : Y.Site × (ℤ × ℤ) ≃ Z.Site)
    (hpos : ∀ (i : Y.Site) (m n : ℤ), Z.pos (label (i,m,n)) =
      ih (off i + (m : ℝ) • p + (n : ℝ) • q) + iv (Y.pos i)) :
    Function.Injective Z.pos ∧
    ∀ i : Y.Site, ∃ L : ℤ × ℤ ≃ {j : Z.Site // ∃ x : Plane, Z.pos j = ih x + iv (Y.pos i)},
      ∀ m n : ℤ, Z.pos (L (m,n)).val =
        ih (off i + (m : ℝ) • p + (n : ℝ) • q) + iv (Y.pos i) := by
  obtain ⟨E, hE⟩ := hfill
  have hy : Function.Injective Y.pos := by
    intro x y heq
    obtain ⟨⟨i,j⟩, rfl⟩ := E.surjective x
    obtain ⟨⟨k,l⟩, rfl⟩ := E.surjective y
    have hm := (hE i j).1
    have hn := (hE i j).2
    rw [heq, (hE k l).1] at hm
    rw [heq, (hE k l).2] at hn
    have hi : k = i := by exact_mod_cast hm
    have hj : l = j := by exact_mod_cast hn
    rw [hi, hj]
  constructor
  · intro x y heq
    obtain ⟨⟨i,m,n⟩, rfl⟩ := label.surjective x
    obtain ⟨⟨j,r,s⟩, rfl⟩ := label.surjective y
    rw [hpos, hpos, h.toOrthogonalPlanes.add_eq_add_iff] at heq
    obtain ⟨ha, hb⟩ := heq
    obtain rfl := hy hb
    have hm := congrArg (fun x => ⟪v, x⟫_ℝ) ha
    have hn := congrArg (fun x => ⟪w, x⟫_ℝ) ha
    simp only [inner_add_right, inner_smul_right, h.vp, h.vq, h.wp, h.wq,
      mul_one, mul_zero, add_zero, add_right_inj, Int.cast_inj] at hm hn
    rw [hm, hn]
  · intro i
    let g : ℤ × ℤ → {j : Z.Site // ∃ x : Plane, Z.pos j = ih x + iv (Y.pos i)} :=
      fun z => ⟨label (i,z), _, hpos i z.1 z.2⟩
    have hinj : Function.Injective g := by
      intro z z' hz
      exact congrArg Prod.snd (label.injective (congrArg Subtype.val hz))
    have hsurj : Function.Surjective g := by
      rintro ⟨j,x,hx⟩
      obtain ⟨⟨k,m,n⟩, rfl⟩ := label.surjective j
      rw [hpos, h.toOrthogonalPlanes.add_eq_add_iff] at hx
      obtain rfl := hy hx.2
      exact ⟨(m,n), rfl⟩
    exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, hpos i⟩

/-- In the simple lattice case there are no other occupied planes and
each fiber is a single translate of the horizontal lattice. -/
theorem lift_filled {Y : Marked} {t e f : Plane}
    (hb : X.TranslationBounded) (hg : X.UnitGap)
    (h : PeriodPlane.Coordinates X a b ih iv p q v w)
    (D : Orbits.Decomposition X ih iv p q)
    (hy : (Reduced.transverse D v).TranslatedLimit Y)
    (hfill : ∃ E : ℤ × ℤ ≃ Y.Site, ∀ i j : ℤ,
      ⟪e, Y.pos (E (i,j)) - t⟫_ℝ = i ∧ ⟪f, Y.pos (E (i,j)) - t⟫_ℝ = j) :
    ∃ (Z : Config) (s : ℕ → E4), Config.Vague (fun n => X.translate (s n)) Z ∧
      Z.TranslationBounded ∧ Z.UnitGap ∧ Function.Injective Z.pos ∧
      (∀ j : Z.Site, ∃ (i : Y.Site) (x : Plane), Z.pos j = ih x + iv (Y.pos i)) ∧
      ∀ i : Y.Site, ∃ (c : Plane)
        (L : ℤ × ℤ ≃ {j : Z.Site // ∃ x : Plane, Z.pos j = ih x + iv (Y.pos i)}),
        ∀ m n : ℤ, Z.pos (L (m,n)).val =
          ih (c + (m : ℝ) • p + (n : ℝ) • q) + iv (Y.pos i) := by
  obtain ⟨Z, s, hz, hzb, hzg, off, label, hpos⟩ := lift hb hg h D hy
  obtain ⟨hinj, hfib⟩ := fibers_of_filling h hfill off label hpos
  refine ⟨Z, s, hz, hzb, hzg, hinj, ?_, fun i => ⟨off i, hfib i⟩⟩
  intro j
  obtain ⟨⟨i,m,n⟩, rfl⟩ := label.surjective j
  exact ⟨i, _, hpos i m n⟩

end MarkedGaps.Lifting
