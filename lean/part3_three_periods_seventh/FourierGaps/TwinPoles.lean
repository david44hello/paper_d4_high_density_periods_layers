-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LocalExtension
public import FourierGaps.LocalWeight
public import FourierGaps.Multiplicity

/-!
# Cancellation at repeated and simple levels
Version 1.00. A repeated level supplies a second order zero. At a simple level
the two opposite weights multiply to one. Either condition removes the pole.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {u h : ℝ} {w : I → ℂ}
  {f G A B E : ℂ → ℂ} {a b : ℝ}

theorem fiber_exists (ht : LineTB p) (z : ℂ) : ∃ S, fiber p z S := by
  have h : {i | z = (p i:ℂ)}.Finite := by
    refine (ht.bounded_finite ‖z‖).subset ?_
    intro i hi
    change z = (p i : ℂ) at hi
    simp [hi]
  exact ⟨h.toFinset, fun i => Set.Finite.mem_toFinset h⟩

theorem weighted_clear (W : Window) (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    {z : ℂ} (hz : clear p z) : AnalyticAt ℂ (weighted W p w) z := by
  have hs : fiber p z ∅ := fun i => by simp [hz i]
  obtain ⟨g,hg,he⟩ := weighted_local W ht hw z hs
  apply hg.congr
  filter_upwards [he] with t hh
  simpa only [Finset.sum_empty,zero_div,add_zero] using hh.symm

theorem weighted_one (W : Window) (p : I → ℝ) :
    weighted W p (fun _ => 1) = field W p := by
  funext z
  simp [weighted,field]

theorem field_local (W : Window) (ht : LineTB p) (z : ℂ) {S : Finset I} (hs : fiber p z S) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ t in 𝓝[≠] z, field W p t = g t + (S.card:ℂ)/(t-z) := by
  obtain ⟨g,hg,he⟩ := weighted_local W ht (w := fun _ => 1) (fun _ => norm_one) z hs
  refine ⟨g,hg,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t hh
  simpa [weighted_one] using hh

theorem Solution.fiber_order {D : ℂ → ℂ} (hf : Solution p D f)
    (hw : ∀ i, ‖w i‖ = 1) {z : ℂ} {S : Finset I} (hs : fiber p z S) :
    (∑ i ∈ S, w i) * (∑ i ∈ S, conj (w i)) = (S.card : ℂ)^2 ∨ deriv f z = 0 := by
  by_cases hn : ∃ i ∈ S, ∃ j ∈ S, i ≠ j
  · obtain ⟨i,hi,j,hj,hne⟩ := hn
    have hh : p i = p j := Complex.ofReal_injective (((hs i).mp hi).symm.trans ((hs j).mp hj))
    exact Or.inr (by rw [(hs i).mp hi]; exact hf.double i j hne hh)
  left
  rcases S.eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]
  have he : S = {i} := by
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj => Classical.byContradiction fun hne => hn ⟨j,hj,i,hi,hne⟩,fun hj => hj.symm ▸ hi⟩
  simp [he,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]

theorem quad_extend (W V : Window) (ht : LineTB p) (hw : ∀ i, ‖w i‖ = 1)
    {D : ℂ → ℂ} (hf : Solution p D f) :
    ∃ G, Differentiable ℂ G ∧ ∀ z, clear p z → G z = f z * (weighted V p w z *
      weighted V p (fun i => conj (w i)) z - field W p z ^ 2) := by
  let H := fun z => f z * (weighted V p w z *
      weighted V p (fun i => conj (w i)) z - field W p z ^ 2)
  have hw' : ∀ i, ‖conj (w i)‖ = 1 := fun i => by rw [Complex.norm_conj,hw]
  have hreg {z : ℂ} (hz : clear p z) : AnalyticAt ℂ H z := by
    have he := weighted_clear W ht (w := fun _ => 1) (fun _ => norm_one) hz
    rw [weighted_one] at he
    exact (hf.hol.analyticAt z).mul
      (((weighted_clear V ht hw hz).mul (weighted_clear V ht hw' hz)).sub (he.pow 2))
  have hlocal (z : ℂ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ H =ᶠ[𝓝[≠] z] g := by
    obtain ⟨S,hs⟩ := fiber_exists ht z
    by_cases hz : clear p z
    · exact ⟨H,hreg hz,EventuallyEq.rfl⟩
    have hfz : f z = 0 := (hf.zeros z).mpr (by simpa only [clear,not_forall,not_not] using hz)
    obtain ⟨g,ha,he⟩ := weighted_local V ht hw z hs
    obtain ⟨g',ha',he'⟩ := weighted_local V ht hw' z hs
    exact remove_quadratic _ _ _ _ _ _ _ _ hf.hol
      ⟨g,ha,he.filter_mono nhdsWithin_le_nhds⟩ ⟨g',ha',he'.filter_mono nhdsWithin_le_nhds⟩
      (field_local W ht z hs) hfz (hf.fiber_order hw hs)
  obtain ⟨G,hg,he⟩ := local_extension H hlocal
  exact ⟨G,hg,fun z hz => he z (hreg hz).continuousAt⟩

theorem Solution.count (W : Window) (ht : LineTB p)
    (hf : Solution p (fun z => field W p z - spin u) f) {x : ℝ} (hx : f x = 0)
    {S : Finset I} (hs : fiber p (x:ℂ) S) :
    (deriv f x ≠ 0 → S.card = 1) ∧
      (deriv f x = 0 → deriv (deriv f) x ≠ 0 → S.card = 2) := by
  obtain ⟨g,ha,he⟩ := field_local W ht x hs
  refine multiplicity hf.hol (g := fun z => g z - spin u) (ha.sub analyticAt_const) hx ?_
  filter_upwards [he] with z hz
  intro hi
  rw [(hf.ode z hi).deriv,hz,add_sub_right_comm]

end FourierGaps.Line
