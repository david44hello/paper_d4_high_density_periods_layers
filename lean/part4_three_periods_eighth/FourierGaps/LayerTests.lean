-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Encode
public import FourierGaps.LayerNormal
public import FourierGaps.Neighbors

/-!
# Passing to the limit one window at a time
Version 1.00. In every fixed window, uniformly finitely many layer indices suffice.
-/

@[expose] public section
noncomputable section
namespace FourierGaps.Layers
open D4GaussianOptimality Filter Real
open scoped InnerProductSpace Topology Classical

theorem encode_translated {X : Config} {u U : ℝ} {N : ℕ → ℕ} (t : E4)
    (hd : X.HalfDensity) (hl : Layers X u) (hu : u ≤ U)
    (hN : ∀ j : ℕ, ((X.translate t).window j).card ≤ N j) :
    ∃ (v : E4) (F : Family), ‖v‖ = 1 ∧ InBounds N U F ∧ Valid N u v F ∧
      Represents F (X.translate t) := by
  obtain ⟨I, p, b, e, hi, hpar, hb⟩ := hl
  obtain ⟨r, hr⟩ := hd.eventually_window_card_ge_25.exists
  obtain ⟨x, _⟩ := Finset.card_pos.mp (show 0 < (X.window r).card by omega)
  let i₀ := (e.symm x).1
  obtain ⟨v, hv, he⟩ := frame_normal (hi i₀).1
  have hn (i : I) (y : E4) (hy : y ∈ Submodule.span ℝ (Set.range (b i))) :
      ⟪v, y⟫_ℝ = 0 := by
    rw [hpar i i₀] at hy
    exact (Set.ext_iff.mp he y).mp hy
  have hpos (i : I) (n : Z3) : (X.translate t).pos (e (i,n)) =
      p i + t + shift (b i) n := by
    change X.pos (e (i,n)) + t = _
    rw [hb, add_right_comm]
  obtain ⟨F, hF, hval, hrep⟩ := encode (X := X.translate t) (fun i => p i + t) b e hpos hi hn hu hN
  exact ⟨v, F, hv, hF, hval, hrep⟩

theorem Valid.pos {N : ℕ → ℕ} {u : ℝ} {v : E4} {F : Family} (h : Valid N u v F)
    {i : Index} (hi : (F i).1 = true) : 0 < u := by
  have hl := h.lower i hi
  have hp : 0 < LayerFrame.sep N i.1 ^ 6 / 32 := by
    have := LayerFrame.sep_pos N i.1
    positivity
  have hn : 0 ≤ covol (F i).2.2 := Real.sqrt_nonneg _
  rw [h.volume i hi] at hn
  nlinarith

theorem Valid.indep {N : ℕ → ℕ} {u : ℝ} {v : E4} {F : Family} (h : Valid N u v F)
    {i : Index} (hi : (F i).1 = true) : LinearIndependent ℝ (F i).2.2 :=
  LayerFrame.independent ((mul_pos (by norm_num) (h.pos hi)).trans_eq (h.volume i hi).symm)

theorem unpack {N : ℕ → ℕ} {u : ℝ} {v : E4} {F : Family} {X : Config}
    (h : Valid N u v F) (hv : ‖v‖ = 1) (hrep : Represents F X) : Layers X u := by
  obtain ⟨e, he⟩ := hrep
  refine ⟨Live F, fun i => (F i.val).2.1, fun i => (F i.val).2.2, e,
    fun i => ⟨h.indep i.property, h.volume _ i.property⟩, ?_, he⟩
  intro i j
  exact SetLike.coe_injective ((frame_span_eq_of_normal (h.indep i.2) hv
    (h.normal _ i.2)).trans (frame_span_eq_of_normal (h.indep j.2) hv (h.normal _ j.2)).symm)

def onLayer (F : Family) (f : E4 → ℝ) (i : Index) : ℝ :=
  if (F i).1 then ∑' z : Z3, f (site F i z) else 0

theorem window_sum {N : ℕ → ℕ} {u : ℝ} {v : E4} {F : Family} {X : Config}
    (h : Valid N u v F) (hr : Represents F X)
    {f : E4 → ℝ} {M : ℕ} (hf : ∀ x, f x ≠ 0 → ‖x‖ + 1 < M) :
    (∑' i, f (X.pos i)) = ∑ i ∈ front N M, onLayer F f i := by
  obtain ⟨e, he⟩ := hr
  have hsum : Summable (fun i : X.Site => f (X.pos i)) := by
    apply summable_of_ne_finset_zero (s := X.window M)
    intro i hi
    by_contra hn
    exact hi (Config.mem_window.mpr (by linarith [hf _ hn]))
  have ht : Summable (fun a : Live F × Z3 => f (X.pos (e a))) :=
    hsum.comp_injective e.injective
  rw [← e.tsum_eq (fun i => f (X.pos i)), ht.tsum_prod]
  simp_rw [he]
  let A := {i : Index | (F i).1 = true}
  have heq : (∑' i : Live F, ∑' z : Z3, f (site F i.val z)) =
      ∑' i, onLayer F f i := by
    refine (tsum_subtype A (fun i => ∑' z : Z3, f (site F i z))).trans ?_
    refine tsum_congr fun i => ?_
    simp only [Set.indicator, onLayer, A, Set.mem_ofPred_eq]
  rw [heq]
  refine tsum_eq_sum fun i hi => ?_
  unfold onLayer
  split
  · rename_i hact
    have hz (z : Z3) : f (site F i z) = 0 := by
      by_contra hn
      exact hi (h.in_front hact (hf _ hn))
    simp [hz]
  · rfl

end FourierGaps.Layers
