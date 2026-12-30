-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic
public import MarkedGaps.ArcFTCRotation
public import MarkedGaps.Cardinal
public import MarkedGaps.Cutoff
public import MarkedGaps.FieldSupport
public import MarkedGaps.Rotations
public import MarkedGaps.Stationary

/-!
# Recovering lattice sites and square marks
Version 1.00. Parts II.3 and VI. Rotations about the sites produce periods
of a filtered field. A common frequency then determines two reciprocal
vectors. The unweighted gap detects every lattice point with multiplicity one.
On the square lattice the periods determine the two parity classes, and the
marked gap forces their marks to be opposite.
-/

@[expose] public section
noncomputable section
namespace MarkedGaps.Recovered

open Real FourierTransform
open scoped InnerProductSpace

section Periods

/-- Invariance of the field under rotation about every occurrence. -/
def SiteInvariant (X : Marked) (A : Plane → ℂ) (R : Plane ≃ₗᵢ[ℝ] Plane) : Prop :=
  ∀ (i : X.Site) (a : Plane), A (X.pos i + a) = A (X.pos i + R a)

/-- The character at `ξ` is trivial on every translation period of `A`. -/
def TrivialOnPeriods (A : Plane → ℂ) (ξ : Plane) : Prop :=
  ∀ τ : Plane, Function.Periodic A τ → Window.wave τ ξ = 1

/-- A difference of two occurrence positions. -/
def IsSiteDifference (X : Marked) (d : Plane) : Prop :=
  ∃ i j : X.Site, X.pos i - X.pos j = d

variable {X : Marked} {A : Plane → ℂ} {R : Plane ≃ₗᵢ[ℝ] Plane}
  {ξ τ d : Plane} {h : ℝ}

/-- Invariance under a rotation implies invariance under its inverse. -/
theorem invariant_symm (hA : SiteInvariant X A R) :
    SiteInvariant X A R.symm := by
  intro i a
  simpa only [R.apply_symm_apply] using (hA i (R.symm a)).symm

private theorem exists_centered (R : Plane ≃ₗᵢ[ℝ] Plane) (p x : Plane) :
    ∃ a : Plane, p + R a = x := by
  refine ⟨R.symm (x - p), ?_⟩
  rw [R.apply_symm_apply, add_comm p, sub_add_cancel]

/-- Comparing rotations about two sites gives a translation period. -/
theorem site_period (hA : SiteInvariant X A R) (i j : X.Site) :
    Function.Periodic A (X.pos i - X.pos j - R (X.pos i - X.pos j)) := by
  intro x
  obtain ⟨a, rfl⟩ := exists_centered R (X.pos j) x
  calc
    _ = A (X.pos i + R (a - (X.pos i - X.pos j))) := by
      congr 1
      simp only [map_sub]
      abel
    _ = A (X.pos i + (a - (X.pos i - X.pos j))) := (hA i _).symm
    _ = A (X.pos j + a) := by
      congr 1
      abel
    _ = A (X.pos j + R a) := hA j a

theorem difference_period (hA : SiteInvariant X A R) (hd : IsSiteDifference X d) :
    Function.Periodic A (d - R d) := by
  obtain ⟨i, j, rfl⟩ := hd
  exact site_period hA i j

/-- Rotation about a given site carries every period to another period. -/
theorem map_period (hA : SiteInvariant X A R) (i : X.Site)
    (hτ : Function.Periodic A τ) :
    Function.Periodic A (R τ) := by
  intro x
  obtain ⟨a, rfl⟩ := exists_centered R (X.pos i) x
  rw [add_assoc, ← map_add R, ← hA i (a + τ), ← add_assoc,
    hτ (X.pos i + a), hA i a]

theorem symm_period (hA : SiteInvariant X A R) (i : X.Site)
    (hτ : Function.Periodic A τ) :
    Function.Periodic A (R.symm τ) :=
  map_period (invariant_symm hA) i hτ

/-- The inverse rotation of each period supplied by a pair of sites. -/
theorem symm_site_period (hA : SiteInvariant X A R) (i j : X.Site) :
    Function.Periodic A (R.symm (X.pos i - X.pos j - R (X.pos i - X.pos j))) :=
  symm_period hA i (site_period hA i j)

/-! ## Translation characters and the common support phase -/

theorem wave_symm (R : Plane ≃ₗᵢ[ℝ] Plane) (τ ξ : Plane) :
    Window.wave τ (R.symm ξ) = Window.wave (R τ) ξ := by
  unfold Window.wave
  rw [R.symm.inner_map_eq_flip, R.symm_symm]

/-- The negative Fourier sign of `Window.wave` converts the period
character into the ratio of the two positive translation phases. -/
theorem phase_eq_of_wave (R : Plane ≃ₗᵢ[ℝ] Plane)
    (hw : Window.wave (d - R d) ξ = 1) :
    Rotations.phase d ξ = Rotations.phase d (R.symm ξ) := by
  have hinner : -⟪ξ, d - R d⟫_ℝ =
      ⟪d, R.symm ξ⟫_ℝ - ⟪d, ξ⟫_ℝ := by
    rw [inner_sub_right, neg_sub, real_inner_comm (R.symm ξ) d,
      R.symm.inner_map_eq_flip, R.symm_symm, real_inner_comm ξ d]
  calc
    _ = Rotations.phase d ξ * Window.wave (d - R d) ξ := by
      rw [hw, mul_one]
    _ = Rotations.phase d (R.symm ξ) := by
      unfold Rotations.phase Window.wave
      rw [Real.fourierChar_apply, hinner, ← Complex.exp_add]
      congr 1
      push_cast
      ring

/-- The second frequency uses the forward rotation of the spatial period.
The site furnishing that rotation is already one of the two occurrences. -/
theorem common_support_phase (hA : SiteInvariant X A R)
    (hξ : TrivialOnPeriods A ξ) :
    Rotations.CommonSupportPhase X.pos R.symm ξ := by
  intro i j η hη
  have hp := site_period hA i j
  apply phase_eq_of_wave R
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hη
  rcases hη with rfl | rfl
  · exact hξ _ hp
  · rw [wave_symm]
    exact hξ _ (map_period hA i hp)

theorem exists_common_support_phase (hA : SiteInvariant X A R)
    (hf : ∃ ξ : Plane, ‖ξ‖ = h ∧ TrivialOnPeriods A ξ) :
    ∃ ξ : Plane, ‖ξ‖ = h ∧ Rotations.CommonSupportPhase X.pos R.symm ξ := by
  obtain ⟨ξ, hn, hξ⟩ := hf
  exact ⟨ξ, hn, common_support_phase hA hξ⟩

/-- Integral pairings require no restriction on the rotation order. -/
theorem integral_pairings (hA : SiteInvariant X A R)
    (hξ : TrivialOnPeriods A ξ) :
    Rotations.IntegralPairings X.pos (ξ - R.symm ξ) (R.symm (ξ - R.symm ξ)) := by
  rw [map_sub R.symm]
  exact Rotations.site_integral_pairings R.symm (common_support_phase hA hξ)

/-! ## Square and triangular reciprocal vectors -/

private theorem square_symm (hR : ∀ x : Plane, R (R x) = -x) (x : Plane) :
    R.symm (R.symm x) = -x := by
  apply R.injective
  apply R.injective
  rw [R.apply_symm_apply, R.apply_symm_apply, hR, neg_neg]

private theorem triangle_symm
    (hR : ∀ x : Plane, x + R x + R (R x) = 0) (x : Plane) :
    x + R.symm x + R.symm (R.symm x) = 0 := by
  have ht := hR (R.symm (R.symm x))
  simp only [R.apply_symm_apply] at ht
  rw [← ht]
  abel

/-- Part II.3. The reciprocal vectors form an orthonormal pair, and
every occurrence difference pairs integrally with both vectors. -/
theorem square_integral_pairings (hA : SiteInvariant X A R)
    (hR : ∀ x : Plane, R (R x) = -x)
    (hf : ∃ ξ : Plane, ‖ξ‖ = 1 / √2 ∧ TrivialOnPeriods A ξ) :
    ∃ ξ : Plane, ‖ξ‖ = 1 / √2 ∧
      let v := ξ - R.symm ξ
      let w := R.symm v
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℝ = 0 ∧
        Rotations.reciprocalArea v w = 1 ∧
        Rotations.IntegralPairings X.pos v w := by
  obtain ⟨ξ, hn, hp⟩ := exists_common_support_phase hA hf
  have hs := Rotations.square_common_support R.symm (square_symm hR ξ) hn hp
  rw [← map_sub R.symm ξ (R.symm ξ)] at hs
  exact ⟨ξ, hn, hs⟩

/-- Part VI. The reciprocal vectors have unit length and inner product
`-1 / 2`, and all occurrence differences pair integrally with them. -/
theorem triangle_integral_pairings (hA : SiteInvariant X A R)
    (hR : ∀ x : Plane, x + R x + R (R x) = 0)
    (hf : ∃ ξ : Plane, ‖ξ‖ = 1 / √3 ∧ TrivialOnPeriods A ξ) :
    ∃ ξ : Plane, ‖ξ‖ = 1 / √3 ∧
      let v := ξ - R.symm ξ
      let w := R.symm v
      ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v, w⟫_ℝ = -1 / 2 ∧
        Rotations.reciprocalArea v w = √3 / 2 ∧
        Rotations.IntegralPairings X.pos v w := by
  obtain ⟨ξ, hn, hp⟩ := exists_common_support_phase hA hf
  have ht := Rotations.triangle_common_support R.symm (triangle_symm hR ξ) hn hp
  rw [← map_sub R.symm ξ (R.symm ξ)] at ht
  exact ⟨ξ, hn, ht⟩

/-! ## The even-parity sublattice in the square case -/

/-- Applying the inverse rotation to the two site differences gives
the two diagonal periods. -/
theorem square_diagonal_periods (hA : SiteInvariant X A R)
    (hR : ∀ x : Plane, R (R x) = -x) {v : Plane}
    (hv : IsSiteDifference X v) (hw : IsSiteDifference X (R.symm v)) :
    Function.Periodic A (v + R.symm v) ∧
    Function.Periodic A (v - R.symm v) := by
  have hs := invariant_symm hA
  have hp := difference_period hs hw
  rw [square_symm hR v, sub_neg_eq_add, add_comm (R.symm v) v] at hp
  exact ⟨hp, difference_period hs hv⟩

/-- If `i + j = 2k`, the translation is the sum of `k` multiples
of the first diagonal and `i - k` multiples of the second. -/
theorem even_period_of_diagonals {v w : Plane}
    (hp : Function.Periodic A (v + w)) (hm : Function.Periodic A (v - w))
    (i j : ℤ) (hij : Even (i + j)) :
    Function.Periodic A (i • v + j • w) := by
  obtain ⟨k, hk⟩ := hij
  have hj : j = k - (i - k) := by omega
  have he : i • v + j • w = k • (v + w) + (i - k) • (v - w) := by
    rw [hj]
    simp only [smul_add, smul_sub, sub_smul]
    abel
  rw [he]
  exact (hp.zsmul k).add_period (hm.zsmul (i - k))

/-- The field is periodic along the whole even sublattice once both
square axes occur as site differences. -/
theorem square_periods (hA : SiteInvariant X A R)
    (hR : ∀ x : Plane, R (R x) = -x) {v w : Plane} (hvw : w = R.symm v)
    (hv : IsSiteDifference X v) (hw : IsSiteDifference X w) :
    Function.Periodic A (v + w) ∧ Function.Periodic A (v - w) ∧
      ∀ i j : ℤ, Even (i + j) → Function.Periodic A (i • v + j • w) := by
  subst w
  obtain ⟨hp, hm⟩ := square_diagonal_periods hA hR hv hw
  exact ⟨hp, hm, even_period_of_diagonals hp hm⟩

end Periods

section Parity

/-- The index of the occurrence that reaches a given site after translation
by the first lattice vector. -/
private def predecessor : ℤ × ℤ ≃ ℤ × ℤ where
  toFun z := (z.1 - 1, z.2)
  invFun z := (z.1 + 1, z.2)
  left_inv := by
    rintro ⟨i, j⟩
    simp
  right_inv := by
    rintro ⟨i, j⟩
    simp

variable {X : Marked} {h : ℝ} {t v w : Plane} {c d : ℂ}

/-- Adjacent sites have the two parity marks in opposite orders. -/
private theorem adjacent_marks (e : ℤ × ℤ ≃ X.Site)
    (heven : ∀ i j : ℤ, Even (i + j) → X.mark (e (i, j)) = c)
    (hodd : ∀ i j : ℤ, Odd (i + j) → X.mark (e (i, j)) = d)
    (i j : ℤ) :
    X.mark (e (i - 1, j)) + X.mark (e (i, j)) = d + c := by
  rcases Int.even_or_odd (i + j) with he | ho
  · have ho' : Odd (i - 1 + j) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 1, by omega⟩
    rw [hodd _ _ ho', heven _ _ he]
  · have he' : Even (i - 1 + j) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k, by omega⟩
    rw [heven _ _ he', hodd _ _ ho, add_comm c d]

/-- Adding the marked gap to its translate gives the constant weight
`d + c`. The unweighted gap determines its mass at the origin. -/
theorem eq_neg_of_parity (hh : 0 < h)
    (hu : X.Gap (fun _ => 1) 1 1)
    (hm : X.Gap X.mark h 0)
    (e : ℤ × ℤ ≃ X.Site)
    (hpos : ∀ i j : ℤ,
      X.pos (e (i, j)) = t + (i : ℝ) • v + (j : ℝ) • w)
    (heven : ∀ i j : ℤ, Even (i + j) → X.mark (e (i, j)) = c)
    (hodd : ∀ i j : ℤ, Odd (i + j) → X.mark (e (i, j)) = d) :
    d = -c := by
  have hr := lt_min hh zero_lt_one
  have hp := half_pos hr
  have hlt := half_lt_self hr
  let f := Cutoff.chi hp hlt
  have hc := Cutoff.hasCompactSupport_chi hp hlt
  have hs := Cutoff.tsupport_chi hp hlt
  have hf : f 0 = 1 := Cutoff.chi_zero hp hlt
  have hsm : tsupport f ⊆ Metric.ball (0 : Plane) h :=
    hs.trans (Metric.ball_subset_ball (min_le_left h 1))
  have hsu : tsupport f ⊆ Metric.ball (0 : Plane) 1 :=
    hs.trans (Metric.ball_subset_ball (min_le_right h 1))
  have hstep (i j : ℤ) :
      X.pos (e (i - 1, j)) + v = X.pos (e (i, j)) := by
    rw [hpos, hpos, Int.cast_sub, Int.cast_one, sub_smul, one_smul]
    abel
  have hunweighted :
      HasSum (fun p : X.Site => (𝓕 f) (X.pos p)) 1 := by
    simpa only [one_mul, hf] using hu f hc hsu
  have hmarked :
      HasSum (fun p : X.Site => X.mark p * (𝓕 f) (X.pos p)) 0 := by
    simpa only [zero_mul] using hm f hc hsm
  have htranslated :
      HasSum (fun p : X.Site => X.mark p * (𝓕 f) (X.pos p + v)) 0 := by
    have ht := Stationary.gap_translate hm v f hc hsm
    rw [zero_mul] at ht
    exact ht
  -- Reindex the translated sum by the predecessor and the original sum by e.
  have hboth :
      HasSum (fun z : ℤ × ℤ =>
        X.mark (e (z.1 - 1, z.2)) *
          (𝓕 f) (X.pos (e (z.1 - 1, z.2)) + v) +
        X.mark (e z) * (𝓕 f) (X.pos (e z))) (0 + 0) :=
    ((predecessor.trans e).hasSum_iff.mpr htranslated).add
      (e.hasSum_iff.mpr hmarked)
  rw [add_zero] at hboth
  have hzero :
      HasSum (fun z : ℤ × ℤ => (d + c) * (𝓕 f) (X.pos (e z))) 0 := by
    refine hboth.congr_fun ?_
    rintro ⟨i, j⟩
    simp only [hstep, ← add_mul, adjacent_marks e heven hodd]
  have hconstant := (e.hasSum_iff.mpr hunweighted).mul_left (d + c)
  rw [mul_one] at hconstant
  have hdc : d + c = 0 := hconstant.unique hzero
  exact eq_neg_of_add_eq_zero_left hdc

/-- Opposite parity marks give the alternating character on the whole
integer lattice. -/
theorem mark_eq_parity (e : ℤ × ℤ ≃ X.Site)
    (heven : ∀ i j : ℤ, Even (i + j) → X.mark (e (i, j)) = c)
    (hodd : ∀ i j : ℤ, Odd (i + j) → X.mark (e (i, j)) = d)
    (hd : d = -c) (i j : ℤ) :
    X.mark (e (i, j)) = c * (-1 : ℂ) ^ (i + j) := by
  rcases Int.even_or_odd (i + j) with he | ho
  · rw [heven i j he, he.neg_one_zpow, mul_one]
  · rw [hodd i j ho, ho.neg_one_zpow, mul_neg_one, hd]

/-- A unit square lattice with marks constant on each parity class and
a positive marked gap has alternating marks. Both orientations of the
orthonormal pair are allowed. -/
theorem square_of_parity (hh : 0 < h)
    (hu : X.Gap (fun _ => 1) 1 1)
    (hm : X.Gap X.mark h 0)
    (e : ℤ × ℤ ≃ X.Site)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0)
    (hpos : ∀ i j : ℤ,
      X.pos (e (i, j)) = t + (i : ℝ) • v + (j : ℝ) • w)
    (heven : ∀ i j : ℤ, Even (i + j) → X.mark (e (i, j)) = c)
    (hodd : ∀ i j : ℤ, Odd (i + j) → X.mark (e (i, j)) = d) :
    X.Square := by
  have hd : d = -c := eq_neg_of_parity hh hu hm e hpos heven hodd
  have hc : ‖c‖ = 1 := by
    have h0 : X.mark (e (0, 0)) = c :=
      heven 0 0 ⟨0, by norm_num⟩
    rw [← h0]
    exact X.unit _
  refine ⟨t, v, w, c, e, hv, hw, hvw, hc, ?_⟩
  intro i j
  exact ⟨hpos i j, mark_eq_parity e heven hodd hd i j⟩

end Parity

section Filling

variable {X : Marked} {h u : ℝ} {v w : Plane}

/-- An anchor site converts the integral pairings of differences to the
integer coordinates needed by the cardinal tests. -/
private theorem fill (hX : X.Admissible u h) (hu : 0 < u)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hangle : ⟪v,w⟫_ℝ = 0 ∨ ⟪v,w⟫_ℝ = -1 / 2)
    (harea : Rotations.reciprocalArea v w = u)
    (hp : Rotations.IntegralPairings X.pos v w) :
    ∃ (t : Plane) (e : ℤ × ℤ ≃ X.Site), ∀ i j : ℤ,
      ⟪v, X.pos (e (i,j)) - t⟫_ℝ = i ∧ ⟪w, X.pos (e (i,j)) - t⟫_ℝ = j := by
  obtain ⟨p⟩ := Cutoff.nonempty_site_of_gap X u hu hX.2.1
  have ha : u ^ 2 = 1 - ⟪v,w⟫_ℝ ^ 2 := by
    rw [← harea, Rotations.reciprocalArea, hv, hw, one_pow, one_mul]
    exact Real.sq_sqrt (by rcases hangle with h | h <;> rw [h] <;> norm_num)
  refine ⟨X.pos p, Cardinal.filling hX.1 hX.2.1 hu hv hw hangle ha ?_⟩
  intro q
  rw [real_inner_comm _ v, real_inner_comm _ w]
  exact hp q p

/-- In a square the reciprocal coordinates are the position coordinates. -/
private theorem square_position (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ⟪v,w⟫_ℝ = 0) (x t : Plane) (i j : ℤ)
    (hij : ⟪v, x - t⟫_ℝ = i ∧ ⟪w, x - t⟫_ℝ = j) :
    x = t + (i : ℝ) • v + (j : ℝ) • w := by
  have hon : Orthonormal ℝ ![v, w] := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hv, hw, hvw, (real_inner_comm v w).trans hvw]
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Plane])
  have hsum := (OrthonormalBasis.mk hon hsp.ge).sum_repr' (x - t)
  simp only [OrthonormalBasis.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hij.1, hij.2] at hsum
  rw [add_assoc, hsum]
  abel

/-- The ordinary gap supplies a site. Its unit mark and the nonzero coefficient
ensure the field is nonzero, so the common frequency theorem applies. -/
private theorem frequency {χ ψ : Fields.Test} {c : ℂ}
    (hX : X.Admissible u h) (hu : 0 < u) (hh : 0 ≤ h)
    (hχ : HasCompactSupport χ)
    (hψ : ∀ ξ : Plane, ψ ξ = ((‖ξ‖^2 - h^2 : ℝ) : ℂ) * χ ξ)
    (hzero : ∀ x : Plane, Fields.value X ψ x = 0)
    (hc : c ≠ 0)
    (hmark : ∀ i : X.Site, Fields.value X χ (X.pos i) = c * X.mark i) :
    ∃ ξ : Plane, ‖ξ‖ = h ∧ TrivialOnPeriods (Fields.value X χ) ξ := by
  obtain ⟨p⟩ := Cutoff.nonempty_site_of_gap X u hu hX.2.1
  refine FieldSupport.common_frequency hX.1 hh hχ hψ hzero ⟨X.pos p, ?_⟩
  rw [hmark]
  exact mul_ne_zero hc (norm_ne_zero_iff.mp (by rw [X.unit]; exact one_ne_zero))

/-- Retain the rotation relating the two axes for the diagonal period argument. -/
private theorem oriented_square_filling {A : Plane → ℂ} {R : Plane ≃ₗᵢ[ℝ] Plane}
    (hX : X.Admissible 1 h) (hA : SiteInvariant X A R)
    (hR : ∀ x : Plane, R (R x) = -x)
    (hf : ∃ ξ : Plane, ‖ξ‖ = 1 / √2 ∧ TrivialOnPeriods A ξ) :
    ∃ t v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v,w⟫_ℝ = 0 ∧ w = R.symm v ∧
      ∃ e : ℤ × ℤ ≃ X.Site, ∀ i j : ℤ,
        ⟪v, X.pos (e (i,j)) - t⟫_ℝ = i ∧ ⟪w, X.pos (e (i,j)) - t⟫_ℝ = j := by
  obtain ⟨ξ, _, hv, hw, hvw, ha, hp⟩ := square_integral_pairings hA hR hf
  obtain ⟨t, e, he⟩ := fill hX zero_lt_one hv hw (.inl hvw) ha hp
  exact ⟨t, _, _, hv, hw, hvw, rfl, e, he⟩

/-- After filling, both axes occur as differences. The diagonal periods then
identify each sampled mark with the mark of its parity representative. -/
private theorem parity_of_rotations {A : Plane → ℂ} {R : Plane ≃ₗᵢ[ℝ] Plane}
    {t : Plane} {c : ℂ} (hc : c ≠ 0)
    (hmark : ∀ i : X.Site, A (X.pos i) = c * X.mark i)
    (hA : SiteInvariant X A R) (hR : ∀ x : Plane, R (R x) = -x)
    (hw : w = R.symm v) (e : ℤ × ℤ ≃ X.Site)
    (hpos : ∀ i j : ℤ, X.pos (e (i,j)) = t + (i : ℝ) • v + (j : ℝ) • w) :
    (∀ i j : ℤ, Even (i + j) → X.mark (e (i,j)) = X.mark (e (0,0))) ∧
    (∀ i j : ℤ, Odd (i + j) → X.mark (e (i,j)) = X.mark (e (1,0))) := by
  have hvd : IsSiteDifference X v := ⟨e (1,0), e (0,0), by simp [hpos]⟩
  have hwd : IsSiteDifference X w := ⟨e (0,1), e (0,0), by simp [hpos]⟩
  obtain ⟨_, _, hperiod⟩ := square_periods hA hR hw hvd hwd
  have same (i j k : ℤ) (hk : Even (i - k + j)) :
      X.mark (e (i,j)) = X.mark (e (k,0)) := by
    apply mul_left_cancel₀ hc
    rw [← hmark, ← hmark]
    have hstep : X.pos (e (i,j)) = X.pos (e (k,0)) + ((i - k) • v + j • w) := by
      simp only [hpos, Int.cast_smul_eq_zsmul, zero_smul, sub_smul]
      abel
    rw [hstep]
    exact hperiod (i - k) j hk _
  constructor
  · exact fun i j hij => same i j 0 (by simpa using hij)
  · rintro i j ⟨k, hk⟩
    exact same i j 1 ⟨k, by omega⟩

end Filling

/-! ## Exact recovery at the two endpoints -/

section Square

variable {X : Marked} {χ ψ : Fields.Test} {c : ℂ}
    (hX : X.Admissible 1 (1 / √2 : ℝ))
    (hχ : HasCompactSupport χ)
    (hψ : ∀ ξ : Plane, ψ ξ = ((‖ξ‖^2 - (1 / √2 : ℝ)^2 : ℝ) : ℂ) * χ ξ)
    (hzero : ∀ x : Plane, Fields.value X ψ x = 0)
    (hc : c ≠ 0)
    (hmark : ∀ i : X.Site, Fields.value X χ (X.pos i) = c * X.mark i)
    (hrot : ∀ (i : X.Site) (a : Plane), Fields.value X χ (X.pos i + a) =
      Fields.value X χ (X.pos i + ArcFTC.rot (2 * (π / 4)) a))

include hX hχ hψ hzero hc hmark hrot

/-- Under the admissibility and field identities above, every pair of integer
reciprocal coordinates corresponds to exactly one occurrence. Once the axes and
integral pairings are obtained, the filling step uses the unweighted gap. -/
theorem square_filling :
    ∃ t v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v,w⟫_ℝ = 0 ∧
      ∃ e : ℤ × ℤ ≃ X.Site, ∀ i j : ℤ,
        ⟪v, X.pos (e (i,j)) - t⟫_ℝ = i ∧ ⟪w, X.pos (e (i,j)) - t⟫_ℝ = j := by
  have hf := frequency hX zero_lt_one (by positivity) hχ hψ hzero hc hmark
  have hA : SiteInvariant X (Fields.value X χ) (ArcFTC.rot (2 * (π / 4))) := hrot
  obtain ⟨t, v, w, hv, hw, hvw, _, he⟩ :=
    oriented_square_filling hX hA ArcFTC.rot_quarter_twice hf
  exact ⟨t, v, w, hv, hw, hvw, he⟩

/-- Part II.3. The two gaps and the sitewise quarter turns recover the unit
square lattice, including its alternating marks up to one common unit factor. -/
theorem square : X.Square := by
  have hh : (0 : ℝ) < 1 / √2 := by positivity
  have hf := frequency hX zero_lt_one hh.le hχ hψ hzero hc hmark
  have hA : SiteInvariant X (Fields.value X χ) (ArcFTC.rot (2 * (π / 4))) := hrot
  obtain ⟨t, v, w, hv, hw, hvw, hrel, e, he⟩ :=
    oriented_square_filling hX hA ArcFTC.rot_quarter_twice hf
  have hpos := fun i j => square_position hv hw hvw (X.pos (e (i,j))) t i j (he i j)
  obtain ⟨heven, hodd⟩ := parity_of_rotations hc hmark hA ArcFTC.rot_quarter_twice hrel e hpos
  exact square_of_parity hh (by simpa only [Complex.ofReal_one] using hX.2.1)
    hX.2.2 e hv hw hvw hpos heven hodd

end Square

/-- Part VI. Sitewise third turns recover the dual triangular lattice,
with one occurrence for every pair of integer reciprocal coordinates. -/
theorem triangle_filling {X : Marked} {χ ψ : Fields.Test} {c : ℂ}
    (hX : X.Admissible (√3 / 2) (1 / √3 : ℝ))
    (hχ : HasCompactSupport χ)
    (hψ : ∀ ξ : Plane, ψ ξ = ((‖ξ‖^2 - (1 / √3 : ℝ)^2 : ℝ) : ℂ) * χ ξ)
    (hzero : ∀ x : Plane, Fields.value X ψ x = 0)
    (hc : c ≠ 0)
    (hmark : ∀ i : X.Site, Fields.value X χ (X.pos i) = c * X.mark i)
    (hrot : ∀ (i : X.Site) (a : Plane), Fields.value X χ (X.pos i + a) =
      Fields.value X χ (X.pos i + ArcFTC.rot (2 * (π / 3)) a)) :
    ∃ t v w : Plane, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪v,w⟫_ℝ = -1 / 2 ∧
      ∃ e : ℤ × ℤ ≃ X.Site, ∀ i j : ℤ,
        ⟪v, X.pos (e (i,j)) - t⟫_ℝ = i ∧ ⟪w, X.pos (e (i,j)) - t⟫_ℝ = j := by
  have hu : (0 : ℝ) < √3 / 2 := by positivity
  have hf := frequency hX hu (by positivity) hχ hψ hzero hc hmark
  have hA : SiteInvariant X (Fields.value X χ) (ArcFTC.rot (2 * (π / 3))) := hrot
  obtain ⟨ξ, _, hv, hw, hvw, ha, hp⟩ :=
    triangle_integral_pairings hA ArcFTC.rot_third_sum hf
  obtain ⟨t, e, he⟩ := fill hX hu hv hw (.inr hvw) ha hp
  exact ⟨t, _, _, hv, hw, hvw, e, he⟩

end MarkedGaps.Recovered
