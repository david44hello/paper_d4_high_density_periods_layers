-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LayerBounds

/-!
# Recording a countable family of varying layers
Version 1.00. A pair of natural indices records distance from the origin and multiplicity.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Real Filter
open scoped Topology InnerProductSpace Classical

namespace Layers
abbrev Index := ℕ × ℕ
abbrev Entry := Bool × E4 × Frame
abbrev Family := Index → Entry
abbrev Z3 := Fin 3 → ℤ
abbrev Live (F : Family) := {i : Index // (F i).1 = true}

def site (F : Family) (i : Index) (z : Z3) : E4 :=
  (F i).2.1 + shift (F i).2.2 z

def Represents (F : Family) (X : Config) : Prop :=
  ∃ e : Live F × Z3 ≃ X.Site, ∀ i z, X.pos (e (i,z)) = site F i.val z

def InBounds (N : ℕ → ℕ) (U : ℝ) (F : Family) : Prop :=
  ∀ i, ‖(F i).2.1‖ ≤ i.1 ∧ ‖(F i).2.2‖ ≤ LayerFrame.bound N U i.1

structure Valid (N : ℕ → ℕ) (u : ℝ) (v : E4) (F : Family) : Prop where
  rank : ∀ i, (F i).1 = true → i.2 < N i.1
  far : ∀ i, (F i).1 = true → ∀ z, (i.1 : ℝ) ≤ ‖site F i z‖ + 1
  volume : ∀ i, (F i).1 = true → covol (F i).2.2 = 2 * u
  lower : ∀ i, (F i).1 = true → LayerFrame.sep N i.1 ^ 6 / 32 ≤ (2 * u) ^ 2
  normal : ∀ i, (F i).1 = true → ∀ j, ⟪v, (F i).2.2 j⟫_ℝ = 0

theorem compact_family (N : ℕ → ℕ) (U : ℝ) : IsCompact {F : Family | InBounds N U F} := by
  let K (i : Index) : Set Entry :=
    Set.univ ×ˢ (Metric.closedBall (0 : E4) i.1 ×ˢ
      Metric.closedBall (0 : Frame) (LayerFrame.bound N U i.1))
  have he : {F : Family | InBounds N U F} = Set.univ.pi K := by
    ext F
    simp [InBounds, K, Set.mem_pi, Metric.mem_closedBall]
  rw [he]
  exact isCompact_univ_pi fun i => isCompact_univ.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem live_eventually {F : ℕ → Family} {G : Family} (hf : Tendsto F atTop (𝓝 G)) (i : Index) :
    ∀ᶠ n in atTop, (F n i).1 = (G i).1 := by
  have ht : Tendsto (fun n => (F n i).1) atTop (𝓝 (G i).1) :=
    (continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp hf i)
  exact ht.eventually ((isOpen_discrete {(G i).1}).eventually_mem (Set.mem_singleton _))

theorem valid_limit {N : ℕ → ℕ} {u : ℕ → ℝ} {u' : ℝ} {v : ℕ → E4} {w : E4}
    {F : ℕ → Family} {G : Family} (hv : Tendsto v atTop (𝓝 w)) (hu : Tendsto u atTop (𝓝 u'))
    (hf : Tendsto F atTop (𝓝 G)) (h : ∀ n, Valid N (u n) (v n) (F n)) :
    Valid N u' w G := by
  have ha (i : Index) (hi : (G i).1 = true) : ∀ᶠ n in atTop, (F n i).1 = true := by
    simpa only [hi] using live_eventually hf i
  have he (i : Index) : Tendsto (fun n => (F n i).2) atTop (𝓝 (G i).2) :=
    (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp hf i)
  constructor
  · intro i hi
    obtain ⟨n, hn⟩ := (ha i hi).exists
    exact (h n).rank i hn
  · intro i hi z
    have ht : Tendsto (fun n => site (F n) i z) atTop (𝓝 (site G i z)) :=
      ((continuous_fst.tendsto _).comp (he i)).add (((shift_continuous z).tendsto _).comp ((continuous_snd.tendsto _).comp (he i)))
    exact ge_of_tendsto (ht.norm.add_const 1) ((ha i hi).mono fun n hn => (h n).far i hn z)
  · intro i hi
    exact tendsto_nhds_unique_of_eventuallyEq
      ((covol_continuous.tendsto _).comp ((continuous_snd.tendsto _).comp (he i))) (hu.const_mul 2)
      ((ha i hi).mono fun n hn => (h n).volume i hn)
  · intro i hi
    exact ge_of_tendsto ((hu.const_mul 2).pow 2)
      ((ha i hi).mono fun n hn => (h n).lower i hn)
  · intro i hi j
    have hb := tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp (he i)) j
    exact tendsto_nhds_unique_of_eventuallyEq (hv.inner hb) tendsto_const_nhds
      ((ha i hi).mono fun n hn => (h n).normal i hn j)

def front (N : ℕ → ℕ) (M : ℕ) : Finset Index :=
  (Finset.range M).biUnion fun j => (Finset.range (N j)).image fun k => (j,k)

theorem Valid.in_front {N : ℕ → ℕ} {u : ℝ} {v : E4} {F : Family}
    (h : Valid N u v F) {i : Index} (hi : (F i).1 = true) {z : Z3}
    {M : ℕ} (hx : ‖site F i z‖ + 1 < M) : i ∈ front N M :=
  Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr (by exact_mod_cast (h.far i hi z).trans_lt hx),
    Finset.mem_image.mpr ⟨i.2, Finset.mem_range.mpr (h.rank i hi), rfl⟩⟩

end Layers
end FourierGaps
