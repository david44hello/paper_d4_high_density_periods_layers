-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Extraction
public import Layers.TaggedGap

@[expose] public section
noncomputable section

namespace Layers

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter Extraction.VagueCompact
open scoped Topology Classical

namespace TaggedGap

private lemma translate_bound {X : Config} {N : ℕ}
    (hN : ∀ s, ((X.translate s).window 1).card ≤ N) (t s : E4) :
    (((X.translate t).translate s).window 1).card ≤ N := by
  refine le_trans (Finset.card_le_card ?_) (hN (t + s))
  intro i hi
  apply Config.mem_window.mpr
  have hpos := Config.mem_window.mp hi
  change ‖X.pos i + t + s‖ < 1 at hpos
  rw [add_assoc] at hpos
  exact hpos

/-- Exactness is closed under vague limits of arbitrary translates of a single configuration. -/
theorem exact_vague_translate {X Y : Config} (h : Exact X) (t : ℕ → E4)
    (hv : Config.Vague (fun n => X.translate (t n)) Y) : Exact Y := by
  obtain ⟨N, hN⟩ := h.1
  have hu := fun k => translate_bound hN (t k)
  exact ⟨vague_translationBounded hu hv, vague_unitGap hu (fun k => translate_unitGap h.2 (t k)) hv⟩

/-- Cover a fixed closed ball by finitely many unit balls, uniformly in the translate. -/
private lemma window_bound {X : Config} (h : X.TranslationBounded) (R : ℕ) :
    ∃ C : ℕ, ∀ t : E4, ((X.translate t).window R).card ≤ C := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : E4) (R : ℝ)).elim_finite_subcover
    (fun x : E4 => Metric.ball x 1) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩)
  refine ⟨S.card * N, fun t => ?_⟩
  let W := X.translate t
  have hcov : W.window R ⊆ S.biUnion (fun x => (W.translate (-x)).window 1) := by
    intro i hi
    have hmem : W.pos i ∈ Metric.closedBall (0 : E4) (R : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Config.mem_window.mp hi).le
    obtain ⟨x, hx, hdist⟩ := Set.mem_iUnion₂.mp (hS hmem)
    refine Finset.mem_biUnion.mpr ⟨x, hx, Config.mem_window.mpr ?_⟩
    change ‖W.pos i + -x‖ < 1
    rw [← sub_eq_add_neg, ← dist_eq_norm]
    exact Metric.mem_ball.mp hdist
  refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _x ∈ S, N := Finset.sum_le_sum fun x _ => translate_bound hN t (-x)
    _ = S.card * N := by rw [Finset.sum_const, smul_eq_mul]

variable {X : Config}

private def shift (D : PlanarLayerDecomp X) (i : D.Layer) : E4 :=
  -X.pos (D.label (i, 0))

/-- Send the tagged zero-index site to the origin and express all layers in their own frame. -/
private def center (D : PlanarLayerDecomp X) (i : D.Layer) :
    PlanarLayerDecomp (mapIsom (X.translate (shift D i)) D.orient.symm) where
  orient := LinearIsometryEquiv.refl ℝ E4
  Layer := D.Layer
  transverse j := D.transverse j - D.transverse i
  offset j := D.offset j - D.offset i
  basis := D.basis
  indep := D.indep
  label := D.label
  sites j n := by
    change D.orient.symm (X.pos (D.label (j, n)) + -X.pos (D.label (i, 0))) = _
    rw [map_add, map_neg, D.sites, D.sites, D.orient.symm_apply_apply, D.orient.symm_apply_apply]
    ext k
    fin_cases k <;> simp [embed4, shift2] <;> ring

private def rotate (B : PlanarLayerDecomp X) (O : E4 ≃ₗᵢ[ℝ] E4) :
    PlanarLayerDecomp (mapIsom X O) where
  orient := B.orient.trans O
  Layer := B.Layer
  transverse := B.transverse
  offset := B.offset
  basis := B.basis
  indep := B.indep
  label := B.label
  sites i n := congrArg O (B.sites i n)

private lemma undo {W : ℕ → Config} {Y : Config} (O : E4 ≃ₗᵢ[ℝ] E4)
    (h : Config.Vague (fun n => mapIsom (W n) O.symm) Y) :
    Config.Vague W (mapIsom Y O) := by
  intro f hc hs
  have ht := h (f ∘ O) (hc.comp O.continuous) (hs.comp_homeomorph O.toHomeomorph)
  simpa only [Function.comp_apply, mapIsom, O.apply_symm_apply] using ht

end TaggedGap

open TaggedGap

/-- Tagged compactness using a shell-zero slot of the translated sequence. -/
theorem taggedBasis : TaggedBasisCompactness := by
  intro X hX D hD s
  let t := fun k => shift D (s k)
  let Z := fun k => mapIsom (X.translate (t k)) D.orient.symm
  let A : ∀ k, PlanarLayerDecomp (Z k) := fun k => center D (s k)
  choose C hC using window_bound hX.1
  have hw : ∀ R k : ℕ, ((Z k).window R).card ≤ C R := by
    intro R k
    refine le_trans (Finset.card_le_card ?_) (hC R (t k))
    intro i hi
    apply Config.mem_window.mpr
    have hpos := Config.mem_window.mp hi
    change ‖D.orient.symm ((X.translate (t k)).pos i)‖ < (R : ℝ) at hpos
    rw [D.orient.symm.norm_map] at hpos
    exact hpos
  have ha : ∀ k, Areas (A k) 8 := fun _ l => (hD l).trans (by norm_num)
  obtain ⟨φ, Y, B, hφ, _, hv, htag, hlim⟩ :=
    Extraction.LayerCompact.exists_layer_subseq_limit_with_tag Z A (fun _ => rfl) ha C hw
  have hB : Areas B 2 := by
    intro l
    obtain ⟨m, j, b, _, _, harea, _, _, _, hb⟩ := hlim l
    have hc : Continuous area2 := by unfold area2 det2; fun_prop
    refine le_of_tendsto (hc.continuousAt.tendsto.comp hb) (Eventually.of_forall fun k => ?_)
    dsimp only [Function.comp_apply]
    rw [harea k]
    exact hD (j k)
  have hs : ∀ k, ∃ n, ‖(Z k).pos ((A k).label (s k, n))‖ < 1 := by
    intro k
    refine ⟨0, ?_⟩
    change ‖D.orient.symm (X.pos (D.label (s k, 0)) + -X.pos (D.label (s k, 0)))‖ < 1
    simp
  obtain ⟨q, i, b, hq, hb, hl, ht⟩ := htag s hs
  let k := φ ∘ q
  have hv' : Config.Vague (fun n => X.translate (t (k n))) (mapIsom Y D.orient) := by
    apply undo D.orient
    exact fun f hc hf => (hv f hc hf).comp hq.tendsto_atTop
  exact ⟨k, t ∘ k, mapIsom Y D.orient, rotate B D.orient, hφ.comp hq, hv',
    exact_vague_translate hX (t ∘ k) hv', hB, i, b, hb, hl, ht⟩

end Layers
