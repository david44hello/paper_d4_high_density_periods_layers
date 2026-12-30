-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.ExtractionLayerCompact
public import Layers.ExtractionVagueCompact

@[expose] public section
noncomputable section

namespace Layers.Extraction

set_option autoImplicit false

open D4GaussianOptimality FourierGaps Filter VagueCompact
open scoped Topology Classical

/-- Move into the frame of a translated configuration. The labels and bases stay fixed. -/
private def align {X : Config} (D : PlanarLayerDecomp X) (t : E4) :
    PlanarLayerDecomp (mapIsom (X.translate t) D.orient.symm) where
  orient := LinearIsometryEquiv.refl ℝ E4
  Layer := D.Layer
  transverse l := D.transverse l + WithLp.toLp 2 ![D.orient.symm t 2, D.orient.symm t 3]
  offset l := D.offset l + WithLp.toLp 2 ![D.orient.symm t 0, D.orient.symm t 1]
  basis := D.basis
  indep := D.indep
  label := D.label
  sites l n := by
    change D.orient.symm (X.pos (D.label (l, n)) + t) = _
    rw [map_add, D.sites, LinearIsometryEquiv.symm_apply_apply]
    ext i
    fin_cases i <;> simp [embed4] <;> ring

/-- Use the multiplicity-preserving identification of vague limits and undo the rotation. -/
private def restore {Y Z : Config} (D : PlanarLayerDecomp Y) (O : E4 ≃ₗᵢ[ℝ] E4)
    (e : Y.Site ≃ Z.Site) (he : ∀ i, Y.pos i = O.symm (Z.pos (e i))) :
    PlanarLayerDecomp Z where
  orient := D.orient.trans O
  Layer := D.Layer
  transverse := D.transverse
  offset := D.offset
  basis := D.basis
  indep := D.indep
  label := D.label.trans e
  sites l n := by
    change Z.pos (e (D.label (l, n))) =
      O (D.orient (embed4 (D.offset l + shift2 (D.basis l) n) (D.transverse l)))
    rw [← D.sites, he, O.apply_symm_apply]

private lemma window_bound {W : ℕ → Config} {Y : Config} (h : Config.Vague W Y) (R : ℕ) :
    ∃ C : ℕ, ∀ n, ((W n).window (R : ℝ)).card ≤ C := by
  obtain ⟨c, _, hc⟩ := vague_window_bound h R
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  let size := fun n => ((W n).window (R : ℝ)).card
  refine ⟨max ((Finset.range N).sup size) ⌈c⌉₊, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (Finset.le_sup (f := size) (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    exact_mod_cast (hN n hn).le.trans (Nat.le_ceil c)

private lemma layer_nonempty {X : Config} (D : PlanarLayerDecomp X) (hd : X.HalfDensity) :
    Nonempty D.Layer := by
  unfold Config.HalfDensity at hd
  obtain ⟨r, hr⟩ := (hd.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hne : (X.window r).Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hr
  obtain ⟨i, _⟩ := hne
  exact ⟨(D.label.symm i).1⟩

/-- A surviving layer is tracked only after its own starting index.
Use an arbitrary original basis at earlier indices, retaining the common subsequence. -/
private lemma fill_prefix {X : ℕ → Config} (D : ∀ n, PlanarLayerDecomp (X n))
    (hd : ∀ n, (X n).HalfDensity) {N : ℕ} (j : ∀ k, (D (k + N)).Layer)
    {b : ℕ → Frame2} {v : Frame2}
    (hl : ∀ k, Lattice2 (b k) = Lattice2 ((D (k + N)).basis (j k)))
    (ha : ∀ k, area2 (b k) = area2 ((D (k + N)).basis (j k)))
    (hb : Tendsto b atTop (𝓝 v)) :
    ∃ (i : ∀ n, (D n).Layer) (f : ℕ → Frame2),
      (∀ n, LinearIndependent ℝ (f n)) ∧
      (∀ n, Lattice2 (f n) = Lattice2 ((D n).basis (i n))) ∧
      Tendsto f atTop (𝓝 v) := by
  have hw : ∀ n, ∃ (i : (D n).Layer) (u : Frame2), LinearIndependent ℝ u ∧
      Lattice2 u = Lattice2 ((D n).basis i) ∧ ∀ k, n = k + N → u = b k := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, (Nat.sub_add_cancel hn).symm⟩
      refine ⟨j k, b k, ?_, hl k, fun m hm => congrArg b (Nat.add_right_cancel hm)⟩
      apply indep_of_det2_ne_zero
      apply abs_pos.mp
      change 0 < area2 (b k)
      rw [ha k]
      exact abs_pos.mpr (det2_ne_zero_of_indep ((D (k + N)).indep (j k)))
    · obtain ⟨i⟩ := layer_nonempty (D n) (hd n)
      exact ⟨i, _, (D n).indep i, rfl, fun k hk => by omega⟩
  choose i f hi hlattice hf using hw
  refine ⟨i, f, hi, hlattice, ?_⟩
  rw [← tendsto_add_atTop_iff_nat N]
  exact hb.congr fun k => (hf _ k rfl).symm

/-- The release extraction input follows from vague convergence and eventual area control.
Half-density supplies an initial layer when needed. Exactness of the limit is unused. -/
theorem zExtraction : Layers.ZExtraction := by
  intro X D hd ha t Z hv _
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  obtain ⟨p, O, hp, hO⟩ := orthogonal_subseq_compact (fun n => (D (n + N)).orient)
  let q := fun n => p n + N
  have hq : StrictMono q := fun _ _ h => Nat.add_lt_add_right (hp h) N
  let W := fun n => mapIsom ((X (q n)).translate (t (q n))) (D (q n)).orient.symm
  let A : ∀ n, PlanarLayerDecomp (W n) := fun n => align (D (q n)) (t (q n))
  have hw : Config.Vague W (mapIsom Z O.symm) := by
    have hvq : Config.Vague (fun n => (X (q n)).translate (t (q n))) Z :=
      fun f hc hs => (hv f hc hs).comp hq.tendsto_atTop
    exact vague_mapIsom_tendsto (O := fun n => (D (q n)).orient) hvq hO
  choose C hC using window_bound hw
  have hA : ∀ n, Areas (A n) 8 := fun n => hN (q n) (Nat.le_add_left N (p n))
  obtain ⟨s, Y, B, hs, _, hY, hB⟩ :=
    LayerCompact.exists_layer_subseq_limit W A (fun _ => rfl) hA C hC
  have hw' : Config.Vague (fun n => W (s n)) (mapIsom Z O.symm) :=
    fun f hc hsc => (hw f hc hsc).comp hs.tendsto_atTop
  obtain ⟨e, he⟩ := vague_unique_equiv hY hw'
  refine ⟨restore (Z := Z) B O e he, q ∘ s, hq.comp hs, fun i => ?_⟩
  obtain ⟨M, j, b, _, hl, harea, _, _, _, hb⟩ := hB i
  exact fill_prefix (fun n => D (q (s n))) (fun n => hd (q (s n)))
    (N := M) j (b := b) hl harea hb

end Layers.Extraction
