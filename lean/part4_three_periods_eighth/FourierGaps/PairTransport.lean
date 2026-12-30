-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PeriodicCounting

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality

variable {X : Config}

/-- Total outgoing and incoming mass agree over one period. -/
theorem Presentation.transport (P : Presentation X) (F : X.Site → X.Site → ℝ)
    (h : ∀ i j m n,
      F (P.label (i,m)) (P.label (j,n)) = F (P.label (i,0)) (P.label (j,n-m)))
    (hs : ∀ i, Summable (F (P.label (i,0)))) :
    (∀ j, Summable (fun x => F x (P.label (j,0)))) ∧
    (∑ i, ∑' y, F (P.label (i,0)) y) = ∑ j, ∑' x, F x (P.label (j,0)) := by
  let e : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) :=
    ⟨fun n => -n, fun n => -n, fun n => neg_neg n, fun n => neg_neg n⟩
  have hrev (i j : Fin P.size) (n : Fin 4 → ℤ) :
      F (P.label (i, e n)) (P.label (j, 0)) =
        F (P.label (i, 0)) (P.label (j, n)) := by
    change F (P.label (i, -n)) (P.label (j, 0)) = _
    rw [h i j (-n) 0, zero_sub, neg_neg]
  have hperiod (i j : Fin P.size) :
      Summable (fun n : Fin 4 → ℤ =>
        ‖F (P.label (i, 0)) (P.label (j, n))‖) := by
    have hr := (hs i).norm
    rw [← P.label.summable_iff] at hr
    change Summable (fun p : Fin P.size × (Fin 4 → ℤ) =>
      ‖F (P.label (i, 0)) (P.label p)‖) at hr
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)] at hr
    exact hr.1 j
  have hc (j : Fin P.size) :
      Summable (fun x => F x (P.label (j, 0))) := by
    apply Summable.of_norm
    rw [← P.label.summable_iff]
    change Summable (fun p : Fin P.size × (Fin 4 → ℤ) =>
      ‖F (P.label p) (P.label (j, 0))‖)
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun i => ?_, (hasSum_fintype _).summable⟩
    rw [← e.summable_iff]
    refine (hperiod i j).congr fun n => ?_
    exact congrArg (fun a : ℝ => ‖a‖) (hrev i j n).symm
  have hsplit (f : X.Site → ℝ) (hf : Summable f) :
      (∑' x, f x) =
        ∑ i : Fin P.size, ∑' n : Fin 4 → ℤ, f (P.label (i, n)) := by
    have hp : Summable (fun p : Fin P.size × (Fin 4 → ℤ) => f (P.label p)) :=
      P.label.summable_iff.mpr hf
    exact (P.label.tsum_eq f).symm.trans (hp.tsum_prod.trans (tsum_fintype _))
  refine ⟨hc, ?_⟩
  calc
    (∑ i, ∑' y, F (P.label (i, 0)) y) =
        ∑ i : Fin P.size, ∑ j : Fin P.size, ∑' n : Fin 4 → ℤ,
          F (P.label (i, 0)) (P.label (j, n)) :=
      Finset.sum_congr rfl fun i _ => hsplit (F (P.label (i, 0))) (hs i)
    _ = ∑ j : Fin P.size, ∑ i : Fin P.size, ∑' n : Fin 4 → ℤ,
          F (P.label (i, 0)) (P.label (j, n)) := Finset.sum_comm
    _ = ∑ j, ∑' x, F x (P.label (j, 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Eq.trans ?_ (hsplit (fun x => F x (P.label (j, 0))) (hc j)).symm
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Eq.trans ?_ (e.tsum_eq (fun m => F (P.label (i, m)) (P.label (j, 0))))
      exact tsum_congr fun n => (hrev i j n).symm

end FourierGaps
