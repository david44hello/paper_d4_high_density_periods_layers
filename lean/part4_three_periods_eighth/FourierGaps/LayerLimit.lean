-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LayerTests
public import FourierGaps.Uniqueness
public import FourierGaps.GapWitness

/-!
# Stability of the class of varying layers
Version 1.00. Reconstruct the orbit decomposition from the limiting compact tests.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter Real
open scoped Topology InnerProductSpace Classical

namespace Layers

def LocalFiniteness : Prop :=
  ∀ (p : E4) (b : Frame), LinearIndependent ℝ b → ∀ R : ℝ, {z : Z3 | ‖p + shift b z‖ < R}.Finite

def SeriesLimit : Prop :=
  ∀ {b : ℕ → Frame} {p : ℕ → E4} {B : Frame} {y : E4},
    Tendsto b atTop (𝓝 B) → Tendsto p atTop (𝓝 y) → LinearIndependent ℝ B →
    ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun k => ∑' z : Z3, f (p k + shift (b k) z)) atTop
      (𝓝 (∑' z : Z3, f (y + shift B z)))

theorem represented (hf : LocalFiniteness) {N : ℕ → ℕ} {u : ℝ} {v : E4} {F : Family}
    (h : Valid N u v F) : ∃ X, Represents F X := by
  have fin (r : ℝ) : {p : Live F × Z3 | ‖site F p.1.val p.2‖ < r}.Finite := by
    obtain ⟨M, hM⟩ := exists_nat_gt (r + 1)
    let A := (Subtype.val : Live F → Index) ⁻¹' ↑(front N M)
    have hA : A.Finite := (front N M).finite_toSet.preimage Subtype.val_injective.injOn
    have hB (i : Live F) : {z : Z3 | ‖site F i.val z‖ < r}.Finite :=
      hf _ _ (h.indep i.property) r
    apply (hA.biUnion fun i _ => (hB i).image (Prod.mk i)).subset
    rintro ⟨i,z⟩ hz
    change ‖site F i.val z‖ < r at hz
    exact Set.mem_iUnion₂.mpr ⟨i, h.in_front i.property (z := z) (by linarith), z, hz, rfl⟩
  let X : Config := ⟨Live F × Z3, fun p => site F p.1.val p.2, fin⟩
  exact ⟨X, Equiv.refl _, fun _ _ => rfl⟩

theorem sum_limit (hL : SeriesLimit) {N : ℕ → ℕ} {u : ℝ} {v : E4}
    {F : ℕ → Family} {G : Family} (h : Valid N u v G) (hf : Tendsto F atTop (𝓝 G))
    (f : E4 → ℝ) (hc : Continuous f) (hk : HasCompactSupport f) (i : Index) :
    Tendsto (fun n => onLayer (F n) f i) atTop (𝓝 (onLayer G f i)) := by
  have hl := live_eventually hf i
  by_cases hi : (G i).1 = true
  · have he : Tendsto (fun n => (F n i).2) atTop (𝓝 (G i).2) :=
      (continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp hf i)
    have hp := (continuous_fst.tendsto _).comp he
    have hb := (continuous_snd.tendsto _).comp he
    rw [onLayer, ite_eq_left hi]
    refine (hL hb hp (h.indep hi) f hc hk).congr' ?_
    filter_upwards [hl] with n hn
    rw [onLayer, ite_eq_left (hn.trans hi)]
    rfl
  · rw [onLayer, ite_eq_right hi]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with n hn
    simp [onLayer, hn, hi]

theorem identify (hf : LocalFiniteness) (hL : SeriesLimit)
    {N : ℕ → ℕ} {u : ℕ → ℝ} {v : ℕ → E4} {F : ℕ → Family} {G : Family}
    {Z : Config} {X : ℕ → Config} {a : ℝ} {w : E4}
    (hv : Config.Vague X Z) (ht : Tendsto F atTop (𝓝 G))
    (hval : Valid N a w G) (h : ∀ n, Valid N (u n) (v n) (F n))
    (hr : ∀ n, Represents (F n) (X n)) : Represents G Z := by
  obtain ⟨Y, hy⟩ := represented hf hval
  have hv' : Config.Vague X Y := by
    intro f hc hk
    obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E4)
    obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
    have hm (x : E4) (hx : f x ≠ 0) : ‖x‖ + 1 < M := by
      have he := hR (subset_tsupport _ hx)
      rw [Metric.mem_ball, dist_zero_right] at he
      linarith
    rw [window_sum hval hy hm]
    have hlim := tendsto_finsetSum (front N M) (fun i _ => sum_limit hL hval ht f hc hk i)
    exact hlim.congr (fun n => (window_sum (h n) (hr n) hm).symm)
  obtain ⟨e, he⟩ := sameTestSums (X := Y) (Y := Z) (fun f hc hk =>
    tendsto_nhds_unique (hv' f hc hk) (hv f hc hk))
  obtain ⟨g, hg⟩ := hy
  exact ⟨g.trans e, fun i z => (he _).trans (hg i z)⟩

theorem closure_from_series (hf : LocalFiniteness) (hL : SeriesLimit) : LayerClosure := by
  intro U _ _ X t Z hx hv _ hg
  let Y := fun k => (X k).translate (t k)
  obtain ⟨N, hN⟩ := uniform_counts hv
  have hh (k : ℕ) : ∃ (u : ℝ) (v : E4) (F : Family),
      u ∈ Set.Icc (0 : ℝ) U ∧ ‖v‖ = 1 ∧ InBounds N U F ∧ Valid N u v F ∧ Represents F (Y k) := by
    obtain ⟨hd, u, hu, hu', hl⟩ := hx k
    obtain ⟨v, F, he⟩ := encode_translated (t k) hd hl hu' (hN k)
    exact ⟨u, v, F, ⟨hu.le, hu'⟩, he⟩
  choose u v F hu hn hi ha hr using hh
  have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := U)).prod
    ((isCompact_sphere (0 : E4) 1).prod (compact_family N U))
  obtain ⟨⟨a,w,G⟩, hG, s, hs, hlim⟩ := hcompact.tendsto_subseq (x := fun k => (u k,v k,F k))
    (fun k => ⟨hu k, by simpa [Metric.mem_sphere] using hn k, hi k⟩)
  have hu' : Tendsto (u ∘ s) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hw : Tendsto (v ∘ s) atTop (𝓝 w) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have ht : Tendsto (F ∘ s) atTop (𝓝 G) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hval := valid_limit hw hu' ht (fun k => ha (s k))
  have hrep := identify hf hL (hv.comp hs.tendsto_atTop) ht hval
    (u := u ∘ s) (v := v ∘ s) (fun k => ha (s k)) (fun k => hr (s k))
  obtain ⟨z⟩ := gap_site hg
  obtain ⟨e, he⟩ := hrep
  have hvw : ‖w‖ = 1 := by
    have h : w ∈ Metric.sphere (0 : E4) 1 := hG.2.1
    simpa [Metric.mem_sphere] using h
  exact ⟨a, hval.pos (e.symm z).1.property, hG.1.2, unpack hval hvw ⟨e, he⟩⟩

end Layers
end FourierGaps
