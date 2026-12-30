-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ReducedFrame
public import FourierGaps.GramBound

/-!
# Compactness of frames of fixed rank three
Version 1.00. Apply sequential compactness to bounded representatives and use the volume lower bound.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter Matrix Real
open scoped InnerProductSpace Topology Classical

namespace LayerFrame

def GoodVolume : Prop :=
  ∀ b : Frame, Minimal b → LinearIndependent ℝ b →
    ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 * ‖b 2‖ ^ 2 / 32 ≤ covol b ^ 2

theorem norm_lower {b b' : Frame} (h : Same b b') (hi : LinearIndependent ℝ b)
    {δ : ℝ} (hs : ∀ m : Fin 3 → ℤ, m ≠ 0 → δ ≤ ‖shift b m‖) (j : Fin 3) :
    δ ≤ ‖b' j‖ := by
  have hj := mem b' j
  rw [h.2] at hj
  obtain ⟨m, hm⟩ := hj
  have hi' : LinearIndependent ℝ b' := independent (h.1.symm ▸ covol_pos hi)
  have hne : m ≠ 0 := by
    rintro rfl
    exact hi'.ne_zero j (by rw [← hm]; simp [shift])
  exact hm ▸ hs m hne

private theorem coordinate_bounds {a b c δ C v : ℝ} (hδ : 0 < δ)
    (ha : δ ≤ a) (hb : δ ≤ b) (hc : δ ≤ c)
    (hv : a ^ 2 * b ^ 2 * c ^ 2 / 32 ≤ v ^ 2) (hv0 : 0 ≤ v) (hC : v ≤ C) :
    a ≤ 32 * C ^ 2 / δ ^ 4 + 1 := by
  have h1 : a ^ 2 * δ ^ 4 ≤ 32 * C ^ 2 := by
    calc
      a ^ 2 * δ ^ 4 = a ^ 2 * δ ^ 2 * δ ^ 2 := by ring
      _ ≤ a ^ 2 * b ^ 2 * c ^ 2 := by gcongr
      _ ≤ 32 * C ^ 2 := by nlinarith [pow_le_pow_left₀ hv0 hC 2]
  have h2 := (le_div_iff₀ (by positivity : 0 < δ ^ 4)).mpr h1
  nlinarith [sq_nonneg (a - 1)]

theorem compact_representative (hvol : GoodVolume) {b : Frame} {δ C : ℝ}
    (hd : 0 < δ) (hs : ∀ m : Fin 3 → ℤ, m ≠ 0 → δ ≤ ‖shift b m‖)
    (hi : LinearIndependent ℝ b) (hC : covol b ≤ C) :
    ∃ d : Frame, Same b d ∧ ‖d‖ ≤ 32 * C ^ 2 / δ ^ 4 + 1 ∧
      δ ^ 6 / 32 ≤ covol b ^ 2 := by
  obtain ⟨d, he, hmin⟩ := min_frame hd hs
  have hpos := covol_pos hi
  have hpos' : 0 < covol d := he.1.symm ▸ hpos
  have h := hvol d hmin (independent hpos')
  rw [he.1] at h
  have hl := norm_lower he hi hs
  refine ⟨d, he, pi_norm_le_iff_of_nonneg (by positivity) |>.mpr ?_, ?_⟩
  · intro i
    fin_cases i
    · exact coordinate_bounds hd (hl 0) (hl 1) (hl 2) h hpos.le hC
    · change ‖d 1‖ ≤ _
      exact coordinate_bounds hd (hl 1) (hl 0) (hl 2) (by linarith) hpos.le hC
    · change ‖d 2‖ ≤ _
      exact coordinate_bounds hd (hl 2) (hl 0) (hl 1) (by linarith) hpos.le hC
  · refine le_trans ?_ h
    rw [show δ ^ 6 = δ ^ 2 * δ ^ 2 * δ ^ 2 by ring]
    gcongr <;> apply hl

theorem compact_of_volume (hvol : GoodVolume) : CompactFrames := by
  intro b δ C hd hi hc hs
  let R := 32 * C ^ 2 / δ ^ 4 + 1
  have hrep (k : ℕ) : ∃ d : Frame, Same (b k) d ∧
      ((∀ m : Fin 3 → ℤ, m ≠ 0 → δ ≤ ‖shift (b k) m‖) →
        ‖d‖ ≤ R ∧ δ ^ 6 / 32 ≤ covol (b k) ^ 2) := by
    by_cases h : ∀ m : Fin 3 → ℤ, m ≠ 0 → δ ≤ ‖shift (b k) m‖
    · obtain ⟨d, he, hh⟩ := compact_representative hvol hd h (hi k) (hc k)
      exact ⟨d, he, fun _ => hh⟩
    · exact ⟨b k, ⟨rfl, rfl⟩, fun h' => (h h').elim⟩
  choose d he hr using hrep
  have hevent : ∀ᶠ k in atTop, d k ∈ Metric.closedBall (0 : Frame) R := by
    filter_upwards [hs] with k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hr k hk).1
  obtain ⟨B, _, s, hmono, hlim⟩ := (isCompact_closedBall (0 : Frame) R).tendsto_subseq'
    hevent.frequently
  have hl := (covol_continuous.tendsto B).comp hlim
  have hle : δ ^ 6 / 32 ≤ covol B ^ 2 := by
    apply ge_of_tendsto (hl.pow 2)
    filter_upwards [hmono.tendsto_atTop.eventually hs] with n hn
    change δ ^ 6 / 32 ≤ covol (d (s n)) ^ 2
    rw [(he (s n)).1]
    exact (hr (s n) hn).2
  have hp : 0 < covol B := by
    have hn : 0 ≤ covol B := Real.sqrt_nonneg _
    have : 0 < δ ^ 6 / 32 := by positivity
    nlinarith
  exact ⟨s, d ∘ s, B, hmono, hlim, independent hp, hp,
    fun k => (he (s k)).1, fun k => (he (s k)).2⟩

theorem goodVolume : GoodVolume := by
  intro b hmin hi
  have hpos (i : Fin 3) : 0 < ‖b i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hi.ne_zero i))
  have h := gram_lower _ _ _ _ _ _ (hpos 0) (hpos 1) (hpos 2)
    (pair_bounds hmin 0 1 (by decide)) (pair_bounds hmin 0 2 (by decide))
    (pair_bounds hmin 1 2 (by decide)) (triple_bound hmin)
  change _ ≤ Real.sqrt (gram ℝ b).det ^ 2
  rw [Real.sq_sqrt (det_pos hi).le, Matrix.det_fin_three]
  simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq,
    real_inner_comm (b 0) (b 1), real_inner_comm (b 0) (b 2),
    real_inner_comm (b 1) (b 2)]
  linarith only [h]

end LayerFrame

/-- Mahler compactness in the embedded rank-three case used by both classes. -/
theorem compactFrames : CompactFrames :=
  LayerFrame.compact_of_volume LayerFrame.goodVolume

end FourierGaps
