-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CoreAvailability
public import FourierGaps.CoreError
public import FourierGaps.SampleSymmetry
public import FourierGaps.EdgeChange
import all FourierGaps.EdgeChange
import all FourierGaps.SampleParallelogram

/-!
# Reflection at a fixed radius
Version 1.00. For sufficiently small tolerance relative to the chosen
radius the entire error can be charged to bad mass alone.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical InnerProductSpace

theorem Atlas.edge_change_bounded {X : Config} {θ R : ℝ} {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (hd : X.HalfDensity) (hr : 1 ≤ R)
    (hsmall : 10 ^ 12 * (8 * θ) * R ^ 2 ≤ 1)
    (u v : L) (hu : ‖u.val‖ ≤ R) (hv : ‖v.val‖ ≤ R) (huv : ‖(u-v).val‖ ≤ R) :
    |A.edgeChange P u v - A.changeSq P (u-v)| ≤
      10 ^ 11 * R ^ 6 * P.badMass θ := by
  obtain ⟨e, he⟩ := Atlas.sample_perm ha v
  let f (p : Sample P) : ℝ :=
    ‖(u.val + A.obs P p u) - (v.val + A.obs P p v)‖ ^ 2 - ‖(u-v).val‖ ^ 2
  let g (p : Sample P) : ℝ :=
    ‖(u-v).val + A.obs P p (u-v)‖ ^ 2 - ‖(u-v).val‖ ^ 2
  let bad (p : Sample P) : ℝ :=
    if X.Reliable θ R (P.label (p.1,0)) then 0 else 1
  have hbound (p : Sample P) (w : L) (hw : ‖w.val‖ ≤ R) :
      ‖w.val + A.obs P p w‖ ≤ 2 * R := by
    have ho : ‖A.obs P p w‖ ≤ 1 / 10 :=
      A.delta_bound (P.label (p.1,0)) p.2 w
    linarith only [norm_add_le w.val (A.obs P p w), hw, ho, hr]
  have hpoint (p : Sample P) :
      |f p - g (e p)| ≤ 100 * R ^ 2 * bad p := by
    by_cases hi : X.Reliable θ R (P.label (p.1,0))
    · obtain ⟨q, hq⟩ := A.transport_on_motif (P := P) p hr hi v hv
      have hn := edge_norm_on_motif ha hr p q hi u v hu hv huv hq
      unfold f g bad
      rw [he p q hq, hn, sub_self, abs_zero]
      simp only [ite_eq_left hi, mul_zero, le_refl]
    · unfold f g bad
      rw [ite_eq_right hi, mul_one]
      exact edge_sq_crude (‖(u-v).val‖ ^ 2)
        (hbound p u hu) (hbound p v hv) (hbound (e p) (u-v) huv)
  have hf : expectation P bad ≤ 10 ^ 9 * R ^ 4 * P.badMass θ := by
    unfold bad
    rw [expectation_site P (fun i => if X.Reliable θ R i then 0 else 1)]
    exact P.core_failure_bound hd A.pos hr hsmall
  change |expectation P f - expectation P g| ≤ _
  rw [← expectation_perm P g e]
  refine (expectation_diff (P := P) (f := f) (g := fun p => g (e p))
    (z := fun p => 100 * R ^ 2 * bad p) hpoint).trans ?_
  rw [expectation_mul P (100 * R ^ 2) bad]
  exact (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 100 * R ^ 2)).trans_eq (by ring)

variable {X : Config} {θ : ℝ}

/-- A pointwise definition at the radius prescribed for a pair of steps. -/
def Atlas.coreMixed (A : Atlas X θ) (P : Presentation X) (w u : E4) : ℝ :=
  let D := 10 * (1 + ‖w‖ + ‖u‖)
  let x := latticePoint w
  let y := latticePoint u
  expectation P fun p =>
    ‖A.coreObs P D p (x+y) - A.coreObs P D p x - A.coreObs P D p y‖ ^ 2

private theorem small_radius {D M : ℝ} (hθ : 0 < θ) (hd : 0 ≤ D) (h : D ≤ M)
    (hm : 10 ^ 12 * (8 * θ) * M ^ 2 ≤ 1) :
    10 ^ 12 * (8 * θ) * D ^ 2 ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h 2) (by positivity)).trans hm

private theorem cost_core (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity)
    {D K : ℝ} (hD : 1 ≤ D) (hk : 0 ≤ K)
    (hsmall : 10 ^ 12 * (8 * θ) * D ^ 2 ≤ 1)
    (f g : Sample P → ℝ)
    (h : ∀ p, P.CoreReady θ D (P.label (p.1,0)) → f p = g p)
    (hf : ∀ p, |f p - g p| ≤ K) :
    |expectation P f - expectation P g| ≤ K * (10 ^ 9 * D ^ 4 * P.badMass θ) := by
  let bad (p : Sample P) : ℝ :=
    if P.CoreBall θ (40 * D + 7) (P.label (p.1,0)) then 0 else 1
  have hcost : expectation P bad ≤ 10 ^ 9 * D ^ 4 * P.badMass θ := by
    unfold bad
    rw [expectation_site P (fun i => if P.CoreBall θ (40 * D + 7) i then 0 else 1)]
    exact P.coreBall_missing hd A.pos hD hsmall
  refine (expectation_diff (z := fun p => K * bad p) ?_).trans ?_
  · intro p
    unfold bad
    split
    · rename_i hp
      rw [h p ⟨hp,hp.reliable hsmall⟩, sub_self, abs_zero, mul_zero]
    · rw [mul_one]
      exact hf p
  · rw [expectation_mul]
    exact mul_le_mul_of_nonneg_left hcost hk

private theorem core_mixed_cost (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity)
    (x y : L)
    (hsmall : 10 ^ 12 * (8 * θ) * (10 * (1 + ‖x.val‖ + ‖y.val‖)) ^ 2 ≤ 1) :
    |A.coreMixed P x.val y.val -
      expectation P (fun p => ‖A.obs P p (x+y) - A.obs P p x - A.obs P p y‖ ^ 2)| ≤
      1 * (10 ^ 9 * (10 * (1 + ‖x.val‖ + ‖y.val‖)) ^ 4 * P.badMass θ) := by
  simp only [Atlas.coreMixed, latticePoint_coe]
  let D := 10 * (1 + ‖x.val‖ + ‖y.val‖)
  have hD : 1 ≤ D := by unfold D; linarith only [norm_nonneg x.val, norm_nonneg y.val]
  refine cost_core A P hd hD zero_le_one hsmall _ _ ?_ ?_
  · intro p hp
    unfold D at hp
    simp only [Atlas.coreObs, ite_eq_left hp]
  · intro p
    by_cases hp : P.CoreReady θ D (P.label (p.1,0))
    · change |‖A.coreObs P D p (x+y) - A.coreObs P D p x - A.coreObs P D p y‖ ^ 2 - _| ≤ _
      simp [Atlas.coreObs, hp]
    · change |‖A.coreObs P D p (x+y) - A.coreObs P D p x - A.coreObs P D p y‖ ^ 2 - _| ≤ _
      simp only [Atlas.coreObs, ite_eq_right hp, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
        zero_sub, abs_neg]
      rw [abs_of_nonneg (sq_nonneg _)]
      have hb (v : L) : ‖A.obs P p v‖ ≤ 1/10 := A.delta_bound _ _ _
      have hs : ‖A.obs P p (x+y) - A.obs P p x - A.obs P p y‖ ≤ 1 := by
        linarith only [hb (x+y), hb x, hb y, norm_sub_le (A.obs P p (x+y)) (A.obs P p x),
          norm_sub_le (A.obs P p (x+y) - A.obs P p x) (A.obs P p y)]
      exact pow_le_one₀ (norm_nonneg _) hs

theorem Atlas.core_parallelogram {X : Config} {θ : ℝ} {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (hd : X.HalfDensity) (R : ℝ) (hR : 0 ≤ R)
    (hsmall : 10 ^ 12 * (8 * θ) * (20 * (1 + R)) ^ 2 ≤ 1)
    (w u : E4) (hw : w ∈ D4) (hu : u ∈ D4) (hwR : ‖w‖ ≤ R) (huR : ‖u‖ ≤ R) :
    |(A.data P).z (w + u) + (A.data P).z (w - u) - 2 * (A.data P).z w - 2 * (A.data P).z u +
        A.coreMixed P w u| ≤
      10 ^ 14 * (20 * (1 + R)) ^ 6 * P.badMass θ := by
  let x : L := ⟨w, hw⟩
  let y : L := ⟨u, hu⟩
  have hx : latticePoint w = x := latticePoint_coe x
  have hy : latticePoint u = y := latticePoint_coe y
  have hadd : latticePoint (w + u) = x + y := latticePoint_coe (x + y)
  have hsub : latticePoint (w - u) = x - y := latticePoint_coe (x - y)
  have hz (v : E4) : (A.data P).z v = A.changeSq P (latticePoint v) := rfl
  simp only [hz, hx, hy, hadd, hsub]
  let S : ℝ := 2 * (1 + R)
  have hS : 1 ≤ S := by
    unfold S
    linarith only [hR]
  have hRS : R ≤ S := by
    unfold S
    linarith only [hR]
  have hxS : ‖x.val‖ ≤ S := hwR.trans hRS
  have hyS : ‖y.val‖ ≤ S := huR.trans hRS
  have haddS : ‖(x + y).val‖ ≤ S := by
    change ‖w + u‖ ≤ 2 * (1 + R)
    linarith only [norm_add_le w u, hwR, huR]
  have hsubS : ‖(x - y).val‖ ≤ S := by
    change ‖w - u‖ ≤ 2 * (1 + R)
    linarith only [norm_sub_le w u, hwR, huR]
  let M := 20 * (1 + R)
  have hM : 1 ≤ M := by unfold M; linarith only [hR]
  have hSM : S ≤ M := by unfold S M; linarith only [hR]
  have hS' := small_radius A.pos (zero_le_one.trans hS) hSM hsmall
  have he := Atlas.edge_change_bounded ha hd hS hS' (x + y) y haddS hyS
    (by
      rw [add_sub_cancel_right]
      exact hxS)
  have hf := Atlas.edge_change_bounded ha hd hS hS' (x + y) x haddS hxS
    (by
      rw [add_sub_cancel_left]
      exact hyS)
  rw [add_sub_cancel_right] at he
  rw [add_sub_cancel_left] at hf
  have hg := Atlas.edge_change_bounded ha hd hS hS' x y hxS hyS hsubS
  let d := 10 * (1 + ‖x.val‖ + ‖y.val‖)
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hdM : d ≤ M := by
    unfold d M
    change 10 * (1 + ‖w‖ + ‖u‖) ≤ _
    linarith only [hwR, huR]
  have ht := core_mixed_cost A P hd x y (small_radius A.pos hd0 hdM hsmall)
  have hb := P.badMass_nonneg θ
  let B := 10 ^ 11 * M ^ 6 * P.badMass θ
  have h1 : 10 ^ 11 * S ^ 6 * P.badMass θ ≤ B := by
    unfold B
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hS) hSM 6) (by positivity)) hb
  have h2 : 1 * (10 ^ 9 * d ^ 4 * P.badMass θ) ≤ B := by
    rw [one_mul]
    have hp := (pow_le_pow_left₀ hd0 hdM 4).trans (pow_le_pow_right₀ hM (by decide : 4 ≤ 6))
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hp (by positivity) (by positivity)) hb
  have ha' := sample_parallelogram_bound (sample_parallelogram_identity A P x y)
    (he.trans h1) (hf.trans h1) (hg.trans h1) (ht.trans h2)
  refine ha'.trans ?_
  change 4 * (10 ^ 11 * M ^ 6 * P.badMass θ) ≤ 10 ^ 14 * M ^ 6 * P.badMass θ
  have hn : 0 ≤ M ^ 6 * P.badMass θ := mul_nonneg (by positivity) hb
  linarith only [hn]

/-- At any radius within the accumulated-error threshold, the reflection
expansion has an error polynomial in the shell radius times bad mass alone.
The mixed difference uses the whole truncated patch for each pair. -/
theorem Atlas.core_reflection {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (hd : X.HalfDensity) (v : L)
    (hsmall : 10 ^ 12 * (8 * θ) * (20 * (1 + ‖v.val‖)) ^ 2 ≤ 1) :
    |(A.data P).z v.val - (‖v.val‖ ^ 2 / 2) * (A.data P).root +
      reflectionSum (expansion v) (A.coreMixed P)| ≤
        (‖v.val‖ ^ 2 / 4) * (10 ^ 14 * (20 * (1 + ‖v.val‖)) ^ 6 * P.badMass θ) := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even v.val v.property
  have hb := P.badMass_nonneg θ
  rw [show ‖v.val‖ ^ 2 / 2 = (m:ℝ) by linarith only [hm],
      show ‖v.val‖ ^ 2 / 4 = (m:ℝ) / 2 by linarith only [hm]]
  exact (expansion_spec v hm).approx (A.data P).z (A.coreMixed P) (A.data P).root _
    (A.data_zero P) (A.data_roots P) (A.data_symmetry P) (by positivity)
    (Atlas.core_parallelogram ha hd ‖v.val‖ (norm_nonneg _) hsmall)


/-- The mixed moment is nonnegative and controlled by strain alone,
without a radius restriction on the tolerance. -/
theorem Atlas.coreMixed_bound (A : Atlas X θ) (P : Presentation X) (hd : X.HalfDensity)
    (R : ℝ) (_hR : 0 ≤ R) (w u : E4) (hw : w ∈ D4) (hu : u ∈ D4)
    (hwR : ‖w‖ ≤ R) (huR : ‖u‖ ≤ R) :
    0 ≤ A.coreMixed P w u ∧
      A.coreMixed P w u ≤ 9 * (10 ^ 30 * (20 * (1 + R)) ^ 8 * P.strain θ) := by
  let x : L := ⟨w,hw⟩
  let y : L := ⟨u,hu⟩
  let D := 10 * (1 + ‖w‖ + ‖u‖)
  have hD : 1 ≤ D := by unfold D; linarith only [norm_nonneg w, norm_nonneg u]
  have hc : D ≤ 20 * (1 + R) := by unfold D; linarith only [hwR, huR]
  have hx : ‖x.val‖ ≤ D := by
    change ‖w‖ ≤ _
    unfold D
    linarith only [norm_nonneg w, norm_nonneg u]
  have hy : ‖y.val‖ ≤ D := by
    change ‖u‖ ≤ _
    unfold D
    linarith only [norm_nonneg w, norm_nonneg u]
  have hxy : ‖(x+y).val‖ ≤ D := by
    change ‖w + u‖ ≤ _
    unfold D
    linarith only [norm_add_le w u, norm_nonneg w, norm_nonneg u]
  let V (p : Sample P) := A.coreObs P D p
  have hb (p : Sample P) : ‖V p (x+y) - V p x - V p y‖ ^ 2 ≤ 9 * coreError P θ D p ^ 2 := by
    have he (v : L) (hv : ‖v.val‖ ≤ D) : ‖V p v‖ ≤ coreError P θ D p :=
      A.coreObs_bound P p hD hv
    have h : ‖V p (x+y) - V p x - V p y‖ ≤ 3 * coreError P θ D p := by
      linarith only [he x hx, he y hy, he (x+y) hxy, norm_sub_le (V p (x+y)) (V p x),
        norm_sub_le (V p (x+y) - V p x) (V p y)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by ring)
  simp only [Atlas.coreMixed, show latticePoint w = x from latticePoint_coe x,
    show latticePoint u = y from latticePoint_coe y]
  refine ⟨expectation_nonneg (fun _ => sq_nonneg _), (expectation_mono hb).trans ?_⟩
  rw [expectation_mul P 9]
  have h := coreError_square P hd A.pos (A.small.trans (by norm_num)) hD
  have hS := P.strain_nonneg θ
  have hD0 := zero_le_one.trans hD
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hc 8) (by positivity)) hS)) (by norm_num)

/-- The positive weighted correction in the reflection expansion is
bounded by a polynomial in the shell radius times the strain. -/
theorem Atlas.core_correction (A : Atlas X θ) (P : Presentation X)
    (hd : X.HalfDensity) (v : L) :
    |reflectionSum (expansion v) (A.coreMixed P)| ≤
      (‖v.val‖ ^ 2 / 4) * (9 * (10 ^ 30 * (20 * (1 + ‖v.val‖)) ^ 8 * P.strain θ)) := by
  obtain ⟨m,hm⟩ := d4_norm_sq_even v.val v.property
  have hs := P.strain_nonneg θ
  rw [show ‖v.val‖ ^ 2 / 4 = (m:ℝ) / 2 by linarith only [hm]]
  refine (expansion_spec v hm).sum_bound (A.coreMixed P) _ (by positivity) ?_
  intro w u hw hu hwr hur
  have h := A.coreMixed_bound P hd _ (norm_nonneg v.val) w u hw hu hwr hur
  exact (abs_of_nonneg h.1).trans_le h.2


/-- The mean change of squared length, discarded on failure of the
entire patch of radius ten times one plus the vector length. -/
def Atlas.coreChange (A : Atlas X θ) (P : Presentation X) (v : L) : ℝ :=
  expectation P fun p =>
    ‖v.val + A.coreObs P (10 * (1 + ‖v.val‖)) p v‖ ^ 2 - ‖v.val‖ ^ 2

private theorem core_change_cost (A : Atlas X θ) (P : Presentation X)
    (hd : X.HalfDensity) (v : L) (M : ℝ) (hm : 10 * (1 + ‖v.val‖) ≤ M)
    (hsmall : 10 ^ 12 * (8 * θ) * M ^ 2 ≤ 1) :
    |A.coreChange P v - A.changeSq P v| ≤ 10 ^ 9 * M ^ 6 * P.badMass θ := by
  let D := 10 * (1 + ‖v.val‖)
  have hD : 1 ≤ D := by unfold D; linarith only [norm_nonneg v.val]
  have h0 := zero_le_one.trans hD
  have ht := small_radius A.pos h0 hm hsmall
  unfold Atlas.coreChange Atlas.changeSq
  refine (cost_core A P hd hD (sq_nonneg D) ht _ _ ?_ ?_).trans ?_
  · intro p hp
    unfold D at hp
    simp only [Atlas.coreObs, ite_eq_left hp]
  · intro p
    change |(‖v.val + A.coreObs P D p v‖ ^ 2 - ‖v.val‖ ^ 2) - _| ≤ _
    by_cases hp : P.CoreReady θ D (P.label (p.1,0))
    · simp [Atlas.coreObs, hp, sq_nonneg]
    simp only [Atlas.coreObs, ite_eq_right hp, add_zero, sub_self, zero_sub, abs_neg]
    have ho : ‖A.obs P p v‖ ≤ 1/10 := A.delta_bound _ _ _
    have hv : ‖v.val‖ ≤ D := by unfold D; linarith only [norm_nonneg v.val]
    have hw : ‖v.val + A.obs P p v‖ ≤ D := by
      unfold D
      linarith only [ho, norm_add_le v.val (A.obs P p v), norm_nonneg v.val]
    apply abs_le.mpr
    constructor <;> linarith only [sq_nonneg ‖v.val‖, sq_nonneg ‖v.val + A.obs P p v‖,
      pow_le_pow_left₀ (norm_nonneg _) hv 2, pow_le_pow_left₀ (norm_nonneg _) hw 2]
  · rw [show D ^ 2 * (10 ^ 9 * D ^ 4 * P.badMass θ) =
        10 ^ 9 * D ^ 6 * P.badMass θ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hm 6)
      (by norm_num)) (P.badMass_nonneg θ)

/-- Equation (8) with separate truncations for each length and each
mixed difference. For any fixed shell the smallness condition holds
eventually as the matching tolerance tends to zero. -/
theorem Atlas.truncated_reflection {A : Atlas X θ} {P : Presentation X}
    (ha : A.Periodic P) (hd : X.HalfDensity) (v : L)
    (hsmall : 10 ^ 12 * (8 * θ) * (30 * (1 + ‖v.val‖)) ^ 2 ≤ 1) :
    |A.coreChange P v - (‖v.val‖ ^ 2 / 2) * A.coreChange P (plusEnd 1) +
      reflectionSum (expansion v) (A.coreMixed P)| ≤
        (1 + ‖v.val‖ ^ 2) * (10 ^ 14 * (30 * (1 + ‖v.val‖)) ^ 6 * P.badMass θ) := by
  let M := 30 * (1 + ‖v.val‖)
  let B := 10 ^ 14 * M ^ 6 * P.badMass θ
  have hn := norm_nonneg v.val
  have hb := P.badMass_nonneg θ
  have hb0 : 0 ≤ M ^ 6 * P.badMass θ := mul_nonneg (by positivity) hb
  have hb' : 10 ^ 9 * M ^ 6 * P.badMass θ ≤ B := by unfold B; linarith only [hb0]
  have hcost (u : L) (hu : 10 * (1 + ‖u.val‖) ≤ M) :
      |A.coreChange P u - A.changeSq P u| ≤ B :=
    (core_change_cost A P hd u M hu hsmall).trans hb'
  have hv := hcost v (by unfold M; linarith only [hn])
  have hr : ‖(plusEnd 1).val‖ ≤ 2 := endpoint_small 1 true
  have hx := hcost (plusEnd 1) (by unfold M; linarith only [hn,hr])
  have he : 20 * (1 + ‖v.val‖) ≤ M := by unfold M; linarith only [hn]
  have h := Atlas.core_reflection ha hd v (small_radius A.pos (by positivity) he hsmall)
  change |A.changeSq P (latticePoint v.val) - _ * A.changeSq P (plusEnd 1) + _| ≤ _ at h
  rw [latticePoint_coe] at h
  have hl : 10 ^ 14 * (20 * (1 + ‖v.val‖)) ^ 6 * P.badMass θ ≤ B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) he 6) (by norm_num)) hb
  have h' := h.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hw : 0 ≤ ‖v.val‖ ^ 2 * B := mul_nonneg (sq_nonneg _) (by unfold B; positivity)
  change _ ≤ (1 + ‖v.val‖ ^ 2) * B
  rw [abs_le] at h' hv hx ⊢
  constructor <;> linarith only [hv.1, hv.2, h'.1, h'.2, hw,
    mul_le_mul_of_nonneg_left hx.1 (sq_nonneg ‖v.val‖),
    mul_le_mul_of_nonneg_left hx.2 (sq_nonneg ‖v.val‖)]

end FourierGaps
