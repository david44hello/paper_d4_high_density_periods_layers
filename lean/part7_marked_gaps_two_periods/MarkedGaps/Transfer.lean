-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.LimitTools
public import MarkedGaps.Compact

/-!
# From exact classification to Gaussian comparison
Version 1.00. Pass periods to a nonempty vague limit after reducing the rank-two basis.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps
open FourierGaps D4GaussianOptimality Filter
open scoped Topology

def periodGroup (X : Config) : AddSubgroup E4 where
  carrier := {t | IsPeriod X t}
  zero_mem' := ⟨Equiv.refl _, fun _ => (add_zero _).symm⟩
  add_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p.trans q, fun i => ?_⟩
    rw [Equiv.trans_apply, hq, hp, add_assoc]
  neg_mem' := by
    rintro a ⟨p,hp⟩
    refine ⟨p.symm, fun i => ?_⟩
    have h := hp (p.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact (eq_sub_iff_add_eq.mpr h.symm).trans (sub_eq_add_neg _ _)

/-- The limit may have more periods than those obtained by compactness. -/
theorem periods_pass {X : ℕ → Config} {Z : Config} {A : ℕ → ℝ} {L : ℝ}
    (hv : Config.Vague X Z) (hz : Nonempty Z.Site) (hA : Tendsto A atTop (𝓝 L))
    (hx : ∀ n, TwoPeriods (X n) (A n)) : TwoPeriods Z L := by
  obtain ⟨_, _, hpop⟩ := hv.eventually_site hz
  obtain ⟨c,hc,hmin⟩ := uniform_period_separation hv hpop
  choose u v hu hv' hpos hle using hx
  obtain ⟨φ,x,y,a,b,hφ,hxy,ha,hb,hi,_,harea⟩ :=
    Compact.period_compactness_of_tendsto (fun n => periodGroup (X n)) u v hA
      (fun j => ⟨hu j,hv' j,Compact.area_pos_iff.mp (hpos j),hle j⟩) hc hmin
  have hsub := hv.comp hφ.tendsto_atTop
  exact ⟨a,b,period_of_limits _ _ _ hsub (hsub.limit_shift ha (fun k => (hxy k).1)),
    period_of_limits _ _ _ hsub (hsub.limit_shift hb (fun k => (hxy k).2.1)),
    Compact.area_pos_iff.mpr hi, harea⟩

def classes (j : ℕ) : Set Config := {X | X.HalfDensity ∧ TwoPeriods X (2 + step j)}

theorem classified_limits (rigidity : TwoPeriodRigidity) : GapLimits classes := by
  intro n X t Z hn hx hv hb hg
  have hl : Tendsto (fun j => 2 + step (n j)) atTop (𝓝 2) := by
    simpa only [add_zero, Function.comp_def] using (tendsto_const_nhds (x := (2 : ℝ))).add (step_zero.comp hn)
  apply rigidity Z hb hg
  apply periods_pass hv (gap_site hg) hl
  intro j
  obtain ⟨a,b,ha,hb',hp,hle⟩ := (hx j).2
  exact ⟨a,b,ha.translate _,hb'.translate _,hp,hle⟩

/-- Theorem 2 from Theorem 1 and the uniform reduction of G, Theorem 2. -/
theorem gaussian_of_rigidity (transfer : GapReduction) (rigidity : TwoPeriodRigidity) :
    GaussianStability := by
  obtain ⟨j,a,ha,hs⟩ := stable_tail transfer (C := classes)
    (fun _ _ h => h.1) (classified_limits rigidity)
  exact ⟨step j,step_pos j,a,step j,ha,step_pos j,hs j le_rfl⟩

end MarkedGaps
