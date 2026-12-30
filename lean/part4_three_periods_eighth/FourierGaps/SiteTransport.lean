-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PairTransport
public import FourierGaps.VisibleCount

/-!
# Transport from visible sites to nearby sites
Version 1.00. Each receiving site has only polynomially many possible visible senders.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

namespace Config

def nearSites (X : Config) (θ R : ℝ) (i : X.Site) :=
  (X.window (‖X.pos i‖ + R + 1)).filter fun j =>
    X.Visible θ j ∧ dist (X.pos i) (X.pos j) ≤ R

variable {X : Config}

theorem window_of_near {R : ℝ} {i j : X.Site} (h : dist (X.pos i) (X.pos j) ≤ R) :
    j ∈ X.window (‖X.pos i‖ + R + 1) := by
  rw [mem_window]
  have hh := dist_triangle (0 : E4) (X.pos i) (X.pos j)
  rw [dist_zero_left, dist_zero_left] at hh
  linarith

theorem mem_nearSites {θ R : ℝ} {i j : X.Site} :
    j ∈ X.nearSites θ R i ↔ X.Visible θ j ∧ dist (X.pos i) (X.pos j) ≤ R := by
  rw [nearSites, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨window_of_near h.2, h⟩⟩

def send (X : Config) (θ R : ℝ) (w : X.Site → ℝ) (i j : X.Site) :=
  if X.Visible θ i ∧ dist (X.pos i) (X.pos j) ≤ R then w j else 0

theorem send_summable (θ R : ℝ) (w : X.Site → ℝ) (i : X.Site) :
    Summable (X.send θ R w i) := by
  apply summable_of_ne_finset_zero (s := X.window (‖X.pos i‖ + R + 1))
  intro j hj
  exact ite_eq_right (fun h => hj (window_of_near h.2))

theorem received (θ R : ℝ) (w : X.Site → ℝ) (j : X.Site) :
    (∑' i, X.send θ R w i j) = ((X.nearSites θ R j).card : ℝ) * w j := by
  have he (i : X.Site) :
      X.send θ R w i j = if i ∈ X.nearSites θ R j then w j else 0 := by
    simp only [send, mem_nearSites, dist_comm (X.pos j)]
  rw [tsum_congr he, tsum_eq_sum (s := X.nearSites θ R j) (fun _ hi => ite_eq_right hi)]
  exact (Finset.sum_congr rfl (fun _ hi => ite_eq_left hi)).trans (by simp)

end Config

namespace Presentation
variable {X : Config}

theorem send_shift (P : Presentation X) (θ R : ℝ) (w : X.Site → ℝ)
    (hw : ∀ i m, w (P.label (i,m)) = w (P.label (i,0))) (i j : Fin P.size) (m n : Fin 4 → ℤ) :
    X.send θ R w (P.label (i,m)) (P.label (j,n)) =
      X.send θ R w (P.label (i,0)) (P.label (j,n-m)) := by
  obtain ⟨e, he, he'⟩ := P.perm_shift m
  have hdist : dist (X.pos (P.label (i,m))) (X.pos (P.label (j,n))) =
      dist (X.pos (P.label (i,0))) (X.pos (P.label (j,n-m))) := by
    have h : dist (X.pos (e (P.label (i,0)))) (X.pos (e (P.label (j,n-m)))) = _ :=
      (congrArg₂ dist (he _) (he _)).trans (dist_add_right _ _ _)
    rw [he', he', zero_add, sub_add_cancel] at h
    exact h
  simp only [Config.send, hdist, P.visible_shift θ i m, hw j n, hw j (n-m)]

theorem send_le (P : Presentation X) {θ R : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (hr : 0 ≤ R) (w : X.Site → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hw : ∀ i m, w (P.label (i,m)) = w (P.label (i,0))) :
    (∑ i : Fin P.size, ∑' j, X.send θ R w (P.label (i,0)) j) ≤
      (2 * R + 1) ^ 4 * ∑ j : Fin P.size, w (P.label (j,0)) := by
  have ht := P.transport (X.send θ R w) (P.send_shift θ R w hw)
    (fun i => Config.send_summable _ _ _ _)
  rw [ht.2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Config.received]
  exact mul_le_mul_of_nonneg_right (visible_count hθ hs _ R hr _
    (fun _ hi => Config.mem_nearSites.mp hi)) (hn _)

end Presentation
end FourierGaps
