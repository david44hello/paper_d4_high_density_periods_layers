-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.DefectSites
public import FourierGaps.SiteTransport

/-!
# Charts away from invisible sites
Version 1.00. Each failure can be charged to an invisible site. Separation of the
visible senders controls the multiplicity uniformly in the period.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

def Config.Clear (X : Config) (θ R : ℝ) (i : X.Site) : Prop :=
  ∀ j, dist (X.pos i) (X.pos j) ≤ R → X.Visible θ j

variable {X : Config} {θ R : ℝ}

theorem Config.Clear.visible {i : X.Site} (h : X.Clear θ R i) (hr : 0 ≤ R) : X.Visible θ i :=
  h i (by simpa using hr)

theorem Config.Clear.shrink {i j : X.Site} (h : X.Clear θ R i) {r : ℝ}
    (hd : dist (X.pos i) (X.pos j) + r ≤ R) : X.Clear θ r j :=
  fun k hk => h k ((dist_triangle _ _ _).trans ((add_le_add_right hk _).trans hd))

theorem Presentation.siteMean_send (P : Presentation X)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hr : 0 ≤ R) (w : X.Site → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hw : ∀ i m, w (P.label (i,m)) = w (P.label (i,0))) :
    P.siteMean (fun i => ∑' j, X.send θ R w i j) ≤
      (2 * R + 1) ^ 4 * P.siteMean w := by
  unfold siteMean
  rw [mul_left_comm ((2 * R + 1) ^ 4)]
  exact mul_le_mul_of_nonneg_left (P.send_le hθ hs hr w hn hw) (by positivity)

theorem Presentation.unclear_bound (P : Presentation X) (hd : X.HalfDensity)
    (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000) (hr : 0 ≤ R) :
    P.siteMean (fun i => if X.Clear θ R i then 0 else 1) ≤
      2 * (1 + (2 * R + 1) ^ 4) * P.badMass θ := by
  let w (i : X.Site) : ℝ := if X.Visible θ i then 0 else 1
  let f (i : X.Site) := ∑' j, X.send θ R w i j
  have hw (i : Fin P.size) (m : Fin 4 → ℤ) :
      w (P.label (i,m)) = w (P.label (i,0)) := by
    simp only [w, P.visible_shift θ i m]
  have hw0 (i) : 0 ≤ w i := by unfold w; split <;> simp
  have hf (i j) : 0 ≤ X.send θ R w i j := by unfold Config.send; split <;> [exact hw0 _; exact le_rfl]
  have hb (i) : (if X.Clear θ R i then (0 : ℝ) else 1) ≤ w i + f i := by
    have hp : 0 ≤ f i := tsum_nonneg (hf i)
    split
    · exact add_nonneg (hw0 _) hp
    · rename_i hi
      by_cases hv : X.Visible θ i
      · unfold Config.Clear at hi
        push Not at hi
        obtain ⟨j, hj, hj'⟩ := hi
        have h1 : X.send θ R w i j = 1 := by simp [Config.send, hv, hj, w, hj']
        refine le_trans (b := f i) ?_ (le_add_of_nonneg_left (hw0 i))
        exact h1.symm.trans_le ((Config.send_summable θ R w i).le_tsum j (fun k _ => hf i k))
      · simp only [w, ite_eq_right hv]
        exact le_add_of_nonneg_right hp
  have hh : P.siteMean (fun i => if X.Clear θ R i then 0 else 1) ≤ P.siteMean w + P.siteMean f := by
    unfold siteMean
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hb _) (by positivity)
  have hu : P.siteMean w ≤ 2 * P.badMass θ := P.invisible_bound hd θ
  have hv : P.siteMean f ≤ (2 * R + 1) ^ 4 * P.siteMean w :=
    P.siteMean_send hθ hs hr w hw0 hw
  linarith only [hu, hv, hh, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2 * R + 1) ^ 4)]

end FourierGaps
