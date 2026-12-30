-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CoreSites

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

variable {X : Config} {P : Presentation X} {θ D : ℝ}

/-- A smaller ball contained in a core ball is itself a core ball. -/
theorem Presentation.CoreBall.shrink {R r : ℝ} {i j : X.Site}
    (h : P.CoreBall θ R i)
    (hd : dist (X.pos i) (X.pos j) + r ≤ R) :
    P.CoreBall θ r j :=
  fun k hk => h k ((dist_triangle _ _ _).trans ((add_le_add_right hk _).trans hd))

theorem Presentation.coreBall_shift (P : Presentation X) (hd : X.HalfDensity)
    (θ R : ℝ) (i : Fin P.size) (m : Fin 4 → ℤ) :
    P.CoreBall θ R (P.label (i,m)) ↔ P.CoreBall θ R (P.label (i,0)) := by
  obtain ⟨e, hpos, hlabel⟩ := P.perm_shift m
  have hcenter : e (P.label (i,0)) = P.label (i,m) := by
    rw [hlabel i 0, zero_add]
  have hcore (j : X.Site) : P.Core θ (e j) ↔ P.Core θ j := by
    obtain ⟨⟨k, n⟩, rfl⟩ := P.label.surjective j
    rw [hlabel k n]
    exact (P.core_shift hd θ k (n + m)).trans (P.core_shift hd θ k n).symm
  have hdist (j : X.Site) :
      dist (X.pos (P.label (i,m))) (X.pos (e j)) =
        dist (X.pos (P.label (i,0))) (X.pos j) := by
    rw [← hcenter, hpos (P.label (i,0)), hpos j, dist_add_right]
  constructor
  · intro h j hj
    apply (hcore j).mp
    apply h (e j)
    rwa [hdist j]
  · intro h j
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [hdist k, hcore k]
    exact h k

/-- Transport a local square estimate when every receiving site satisfies
the restriction on the weight. -/
private theorem coreBall_square_transfer (P : Presentation X)
    {θ R B : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (hr : 0 ≤ R) (hRB : R ≤ B)
    (Q : X.Site → Prop) (w f : X.Site → ℝ)
    (hQ : ∀ (i : Fin P.size) (m : Fin 4 → ℤ),
      Q (P.label (i,m)) ↔ Q (P.label (i,0)))
    (hw : ∀ (i : Fin P.size) (m : Fin 4 → ℤ),
      w (P.label (i,m)) = w (P.label (i,0)))
    (hw0 : ∀ j : X.Site, 0 ≤ w j)
    (hf0 : ∀ i : X.Site, 0 ≤ f i)
    (hf : ∀ i : X.Site, f i ≤ Real.sqrt (∑ j ∈ X.nearSites θ R i, w j))
    (hnear : ∀ i : X.Site, P.CoreBall θ B i →
      ∀ j : X.Site, dist (X.pos i) (X.pos j) ≤ R → Q j) :
    P.siteMean (fun i => if P.CoreBall θ B i then (f i)^2 else 0) ≤
      (2 * R + 1)^4 * P.siteMean (fun j => if Q j then w j else 0) := by
  let u (j : X.Site) : ℝ := if Q j then w j else 0
  have hn (j : X.Site) : 0 ≤ u j := by
    unfold u
    split
    · exact hw0 j
    · exact le_rfl
  have hper (i : Fin P.size) (m : Fin 4 → ℤ) :
      u (P.label (i,m)) = u (P.label (i,0)) := by
    simp only [u, hQ i m, hw i m]
  have hpoint (i : X.Site) :
      (if P.CoreBall θ B i then (f i)^2 else 0) ≤
        ∑' j, X.send θ R u i j := by
    by_cases hi : P.CoreBall θ B i
    · have hvis : X.Visible θ i := hi.clear.visible (hr.trans hRB)
      have hsend (j : X.Site) :
          X.send θ R u i j =
            if j ∈ X.nearSites θ R i then w j else 0 := by
        by_cases hj : dist (X.pos i) (X.pos j) ≤ R
        · have hvj : X.Visible θ j := hi.clear j (hj.trans hRB)
          have hq : Q j := hnear i hi j hj
          simp [Config.send, Config.mem_nearSites, u, hvis, hvj, hj, hq]
        · simp [Config.send, Config.mem_nearSites, hj]
      have hout : (∑' j, X.send θ R u i j) =
          ∑ j ∈ X.nearSites θ R i, w j := by
        rw [tsum_congr hsend,
          tsum_eq_sum (s := X.nearSites θ R i) (fun _ hj => ite_eq_right hj)]
        exact Finset.sum_congr rfl (fun _ hj => ite_eq_left hj)
      rw [ite_eq_left hi, hout]
      calc
        _ ≤ (Real.sqrt (∑ j ∈ X.nearSites θ R i, w j))^2 :=
          pow_le_pow_left₀ (hf0 i) (hf i) 2
        _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun j _ => hw0 j)
    · rw [ite_eq_right hi]
      refine tsum_nonneg fun j => ?_
      unfold Config.send
      split
      · exact hn j
      · exact le_rfl
  calc
    _ ≤ P.siteMean (fun i => ∑' j, X.send θ R u i j) := by
      unfold Presentation.siteMean
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hpoint (P.label (i,0))) (by positivity)
    _ ≤ (2 * R + 1)^4 * P.siteMean u :=
      P.siteMean_send hθ hs hr u hn hper

/-- On a core ball of radius five all the local strain is charged to core sites. -/
theorem Presentation.core_tolerance_square (P : Presentation X)
    (hd : X.HalfDensity) {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) :
    P.siteMean (fun i => if P.CoreBall θ 5 i then (X.tolerance θ i)^2 else 0) ≤
      11 ^ 4 * 2 * P.strain θ := by
  have ht (i : X.Site) :
      X.tolerance θ i ≤ Real.sqrt (∑ j ∈ X.nearSites θ 5 i, X.strainAt j) := by
    unfold Config.tolerance
    exact min_le_right _ _
  have h := coreBall_square_transfer P hθ hs (by norm_num : (0 : ℝ) ≤ 5)
    (le_refl (5 : ℝ)) (P.Core θ) X.strainAt (X.tolerance θ)
    (P.core_shift hd θ) (P.strainAt_shift hd) X.strainAt_nonneg
    (fun i => (X.tolerance_bounds hθ i).1) ht
    (fun _ hi j hj => hi j hj)
  rw [show (2 : ℝ) * 5 + 1 = 11 by norm_num] at h
  calc
    _ ≤ 11 ^ 4 * (2 * P.strain θ) :=
      h.trans (mul_le_mul_of_nonneg_left (P.core_strain hd θ) (by positivity))
    _ = _ := (mul_assoc _ _ _).symm

/-- The accumulated edge error on a core ball has a square estimate
involving only the strain. -/
theorem Presentation.core_radiusError_square (P : Presentation X)
    (hd : X.HalfDensity) {θ D : ℝ} (hθ : 0 < θ)
    (hs : θ ≤ 1 / 10000000) (hD : 1 ≤ D) :
    P.siteMean (fun i => if P.CoreBall θ (40 * D + 7) i then
      (X.radiusError θ (40 * D) i)^2 else 0) ≤
      (80 * D + 1)^4 * 11 ^ 4 * 2 * P.strain θ := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hRB : 40 * D ≤ 40 * D + 7 := le_add_of_nonneg_right (by norm_num)
  have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
      (X.tolerance θ (P.label (i,m)))^2 =
        (X.tolerance θ (P.label (i,0)))^2 := by
    rw [P.tolerance_shift hd θ i m]
  have he (i : X.Site) :
      X.radiusError θ (40 * D) i ≤
        Real.sqrt (∑ j ∈ X.nearSites θ (40 * D) i, (X.tolerance θ j)^2) := by
    unfold Config.radiusError
    exact min_le_right _ _
  have hnear (i : X.Site) (hi : P.CoreBall θ (40 * D + 7) i)
      (j : X.Site) (hj : dist (X.pos i) (X.pos j) ≤ 40 * D) :
      P.CoreBall θ 5 j :=
    hi.shrink (by linarith only [hj])
  have h := coreBall_square_transfer P hθ hs (by positivity : 0 ≤ 40 * D)
    hRB (P.CoreBall θ 5) (fun j => (X.tolerance θ j)^2)
    (X.radiusError θ (40 * D)) (P.coreBall_shift hd θ 5) hw
    (fun j => sq_nonneg (X.tolerance θ j))
    (fun i => (X.radiusError_bounds hθ (40 * D) i).1) he hnear
  rw [show 2 * (40 * D) + 1 = 80 * D + 1 by ring] at h
  calc
    _ ≤ (80 * D + 1)^4 * (11 ^ 4 * 2 * P.strain θ) :=
      h.trans (mul_le_mul_of_nonneg_left
        (P.core_tolerance_square hd hθ hs) (by positivity))
    _ = _ := by simp only [mul_assoc]

/-- The common availability test for the entire patch. -/
def Presentation.CoreReady (P : Presentation X) (θ D : ℝ) (i : X.Site) : Prop :=
  P.CoreBall θ (40 * D + 7) i ∧ X.Reliable θ D i

/-- The displacement in the central frame, set to zero on chart failure. -/
def Atlas.coreObs (A : Atlas X θ) (P : Presentation X) (D : ℝ)
    (p : Sample P) (v : L) : E4 :=
  if P.CoreReady θ D (P.label (p.1,0)) then A.obs P p v else 0

/-- A single error bound for all observations in the patch. -/
def coreError (P : Presentation X) (θ D : ℝ) (p : Sample P) : ℝ :=
  if P.CoreReady θ D (P.label (p.1,0)) then
    4 * 10 ^ 8 * X.radiusError θ (40 * D) (P.label (p.1,0)) * D ^ 2
  else 0

theorem coreError_nonneg (hθ : 0 < θ) (p : Sample P) :
    0 ≤ coreError P θ D p := by
  unfold coreError
  split
  · exact mul_nonneg
      (mul_nonneg (by norm_num)
        (X.radiusError_bounds hθ (40 * D) (P.label (p.1,0))).1)
      (sq_nonneg D)
  · exact le_rfl

theorem coreError_le (hθ : 0 < θ) (p : Sample P) :
    coreError P θ D p ≤ 10 ^ 10 * θ * D ^ 2 := by
  unfold coreError
  split
  · exact mul_le_mul_of_nonneg_right
      (by linarith only [hθ, (X.radiusError_bounds hθ (40 * D) (P.label (p.1,0))).2])
      (sq_nonneg D)
  · positivity

theorem coreError_le_one (p : Sample P) :
    coreError P θ D p ≤ 1 := by
  unfold coreError
  split
  · rename_i hi
    have he : 10 ^ 12 * X.radiusError θ (40 * D) (P.label (p.1,0)) * D ^ 2 ≤ 1 :=
      hi.2.2
    linarith only [he]
  · exact zero_le_one

theorem Atlas.coreObs_zero (A : Atlas X θ) (P : Presentation X)
    (D : ℝ) (p : Sample P) :
    A.coreObs P D p 0 = 0 := by
  simp [Atlas.coreObs, Atlas.obs, Atlas.delta_zero]

theorem Atlas.coreObs_of_not_ready (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) (hi : ¬ P.CoreReady θ D (P.label (p.1,0))) (v : L) :
    A.coreObs P D p v = 0 := by
  rw [Atlas.coreObs, ite_eq_right hi]

theorem Atlas.coreObs_actual (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) (hD : 1 ≤ D)
    (hi : P.CoreReady θ D (P.label (p.1,0))) {v : L} (hv : ‖v.val‖ ≤ D) :
    ∃ (j : X.Site) (g : latticeAut), A.Link v (P.label (p.1,0)) p.2 j g ∧
      v.val + A.coreObs P D p v =
        (A.rotation (P.label (p.1,0)) p.2).symm
          (X.pos j - X.pos (P.label (p.1,0))) := by
  obtain ⟨j, g, e, _, _⟩ := A.reliable_link hD hi.2 p.2 v hv
  refine ⟨j, g, e, ?_⟩
  rw [Atlas.coreObs, ite_eq_left hi, Atlas.obs]
  exact e.actual

theorem Atlas.coreObs_bound (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) (hD : 1 ≤ D) {v : L} (hv : ‖v.val‖ ≤ D) :
    ‖A.coreObs P D p v‖ ≤ coreError P θ D p := by
  by_cases hi : P.CoreReady θ D (P.label (p.1,0))
  · simp only [Atlas.coreObs, coreError, ite_eq_left hi, Atlas.obs]
    exact A.reliable_delta hD hi.2 p.2 hv
  · simp [Atlas.coreObs, coreError, hi]

/-- The common error has second moment of order D^8 times the strain. -/
theorem coreError_square (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hD : 1 ≤ D) :
    expectation P (fun p => coreError P θ D p ^ 2) ≤
      10 ^ 30 * D ^ 8 * P.strain θ := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hS := P.strain_nonneg θ
  let w (i : X.Site) : ℝ :=
    if P.CoreBall θ (40 * D + 7) i then X.radiusError θ (40 * D) i ^ 2 else 0
  have hm (p : Sample P) :
      coreError P θ D p ^ 2 ≤
        (4 * 10 ^ 8 * D ^ 2)^2 * w (P.label (p.1,0)) := by
    unfold coreError w
    by_cases hi : P.CoreReady θ D (P.label (p.1,0))
    · rw [ite_eq_left hi, ite_eq_left hi.1]
      exact le_of_eq (by ring)
    · rw [ite_eq_right hi, show (0 : ℝ)^2 = 0 by norm_num]
      split <;> positivity
  have hw : P.siteMean w ≤ (80 * D + 1)^4 * (11 ^ 4 * 2 * P.strain θ) := by
    simpa only [w, mul_assoc] using P.core_radiusError_square hd hθ hs hD
  have h81 : (80 * D + 1)^4 ≤ 81 ^ 4 * D ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hD]) 4
  refine (expectation_mono hm).trans ?_
  rw [expectation_mul, expectation_site P w]
  calc
    _ ≤ (4 * 10 ^ 8 * D ^ 2)^2 *
          (81 ^ 4 * D ^ 4 * (11 ^ 4 * 2 * P.strain θ)) :=
      mul_le_mul_of_nonneg_left
        (hw.trans (mul_le_mul_of_nonneg_right h81 (by positivity))) (sq_nonneg _)
    _ = ((4 * 10 ^ 8)^2 * 81 ^ 4 * 11 ^ 4 * 2) * D ^ 8 * P.strain θ := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hS

/-- The third moment gains a factor of θ, including when the strain vanishes. -/
theorem coreError_cube (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hD : 1 ≤ D) :
    expectation P (fun p => coreError P θ D p ^ 3) ≤
      10 ^ 40 * D ^ 10 * (θ * P.strain θ) := by
  have hm (p : Sample P) :
      coreError P θ D p ^ 3 ≤
        (10 ^ 10 * θ * D ^ 2) * coreError P θ D p ^ 2 := by
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right (coreError_le hθ p) (sq_nonneg _)
  refine (expectation_mono hm).trans ?_
  rw [expectation_mul]
  calc
    _ ≤ (10 ^ 10 * θ * D ^ 2) * (10 ^ 30 * D ^ 8 * P.strain θ) :=
      mul_le_mul_of_nonneg_left (coreError_square P hd hθ hs hD) (by positivity)
    _ = _ := by ring

/-- The supremum of the truncated displacement norms on the lattice ball. -/
def Atlas.coreMax (A : Atlas X θ) (P : Presentation X) (D : ℝ)
    (p : Sample P) : ℝ :=
  sSup (Set.image (fun v : L => ‖A.coreObs P D p v‖) {v : L | ‖v.val‖ ≤ D})

theorem Atlas.coreMax_bounds (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) (hD : 1 ≤ D) :
    (∀ v : L, ‖v.val‖ ≤ D → ‖A.coreObs P D p v‖ ≤ A.coreMax P D p) ∧
    0 ≤ A.coreMax P D p ∧ A.coreMax P D p ≤ coreError P θ D p := by
  let s : Set ℝ :=
    Set.image (fun v : L => ‖A.coreObs P D p v‖) {v : L | ‖v.val‖ ≤ D}
  have h0 : ‖(0 : L).val‖ ≤ D := by
    change ‖(0 : E4)‖ ≤ D
    rw [norm_zero]
    exact zero_le_one.trans hD
  have hmem (v : L) (hv : ‖v.val‖ ≤ D) :
      ‖A.coreObs P D p v‖ ∈ s :=
    ⟨v, hv, rfl⟩
  have hub : ∀ r ∈ s, r ≤ coreError P θ D p := by
    rintro r ⟨v, hv, rfl⟩
    exact A.coreObs_bound P p hD (v := v) hv
  have hb : BddAbove s := by
    refine ⟨coreError P θ D p, ?_⟩
    intro r hr
    exact hub r hr
  have hne : s.Nonempty := ⟨_, hmem 0 h0⟩
  have hle (v : L) (hv : ‖v.val‖ ≤ D) :
      ‖A.coreObs P D p v‖ ≤ sSup s :=
    le_csSup hb (hmem v hv)
  exact ⟨hle, (norm_nonneg (A.coreObs P D p 0)).trans (hle 0 h0),
    csSup_le hne hub⟩

theorem Atlas.coreObs_le_coreMax (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) (hD : 1 ≤ D) {v : L} (hv : ‖v.val‖ ≤ D) :
    ‖A.coreObs P D p v‖ ≤ A.coreMax P D p :=
  (A.coreMax_bounds P p hD).1 v hv

theorem Atlas.coreMax_le (A : Atlas X θ) (P : Presentation X)
    (p : Sample P) (hD : 1 ≤ D) :
    A.coreMax P D p ≤ 10 ^ 10 * θ * D ^ 2 :=
  (A.coreMax_bounds P p hD).2.2.trans (coreError_le A.pos p)

/-- Equation (5) of Section 3.2 for the truncated core chart. -/
theorem Atlas.coreMax_square (A : Atlas X θ) (P : Presentation X)
    (hd : X.HalfDensity) (hD : 1 ≤ D) :
    expectation P (fun p => A.coreMax P D p ^ 2) ≤
      10 ^ 30 * D ^ 8 * P.strain θ := by
  refine le_trans ?_ (coreError_square P hd A.pos (A.small.trans (by norm_num)) hD)
  refine expectation_mono fun p => ?_
  have h := (A.coreMax_bounds P p hD).2
  exact pow_le_pow_left₀ h.1 h.2 2

/-- The third moment of the maximum displacement on the same chart. -/
theorem Atlas.coreMax_cube (A : Atlas X θ) (P : Presentation X)
    (hd : X.HalfDensity) (hD : 1 ≤ D) :
    expectation P (fun p => A.coreMax P D p ^ 3) ≤
      10 ^ 40 * D ^ 10 * (θ * P.strain θ) := by
  refine le_trans ?_ (coreError_cube P hd A.pos (A.small.trans (by norm_num)) hD)
  refine expectation_mono fun p => ?_
  have h := (A.coreMax_bounds P p hD).2
  exact pow_le_pow_left₀ h.1 h.2 3

end FourierGaps
