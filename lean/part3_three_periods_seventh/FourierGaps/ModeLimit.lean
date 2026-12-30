-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.SliceMode
public import FourierGaps.LineWeights
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Shrinking frequency tests
Version 1.00. The limit holds at each layer separately. Absolute summability
in the height coordinate supplies a common majorant.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter FourierTransform
open scoped InnerProductSpace Classical SchwartzMap Topology

variable {I : Type} {v : E4} {b : I → Frame} {M : ℝ}

theorem mode_limit (h : ∀ i, NormalFrame v (b i)) (hm : 0 < M) (hb : ∀ i, ‖b i‖ ≤ M)
    (p : I → E4) (y : E4) (χ : ℕ → E4 → ℂ) (h0 : ∀ n, χ n y = 1)
    (h1 : ∀ n x, ‖χ n x‖ ≤ 1)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, χ n x ≠ 0 → dist x y < ε)
    (w : I → ℂ) (hw : Summable fun i => ‖w i‖) (c : ℂ)
    (he : ∀ n, (∑' i, modePick v (b i) (p i) (χ n) * w i) = c) :
    HasSum (fun i => modeAt v (b i) (p i) y * w i) c := by
  let f (n : ℕ) (i : I) := modePick v (b i) (p i) (χ n) * w i
  let g (i : I) := modeAt v (b i) (p i) y * w i
  have hfg (i) : ∀ᶠ n in atTop, f n i = g i := by
    filter_upwards [modePick_limit (h i) hm (hb i) (p i) y χ h0 hs] with n hn
    unfold f g
    rw [hn]
  have hnorm (n i) : ‖f n i‖ ≤ ‖w i‖ := by
    unfold f
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (modePick_bound _ (h1 n))
  have hg : Summable g := Summable.of_norm_bounded hw (fun i => by
    obtain ⟨n,hn⟩ := (hfg i).exists
    rw [← hn]
    exact hnorm n i)
  have hl : Tendsto (fun n => ∑' i, f n i) atTop (𝓝 (∑' i, g i)) :=
    tendsto_tsum_of_dominated_convergence hw
      (fun i => tendsto_const_nhds.congr' ((hfg i).mono fun _ he' => he'.symm))
      (Eventually.of_forall hnorm)
  have hl' : Tendsto (fun n => ∑' i, f n i) atTop (𝓝 c) :=
    tendsto_const_nhds.congr fun n => (he n).symm
  exact (tendsto_nhds_unique hl hl') ▸ hg.hasSum

theorem narrow_tests {δ : ℝ} (hd : 0 < δ) (hm : 0 < M) (y : E4) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n ≤ δ ∧ 2 * ε n * M < 1 ∧
      (y ≠ 0 → ε n ≤ ‖y‖)) ∧ Tendsto ε atTop (𝓝 0) := by
  let a := min δ (min (1/(3*M)) (if y = 0 then 1 else ‖y‖))
  have hp : 0 < a := by
    unfold a
    split
    · positivity
    · rename_i hy
      have h := norm_pos_iff.mpr hy
      positivity
  refine ⟨fun n => a / ((n:ℝ)+1), ?_, ?_⟩
  · intro n
    have ha : a / ((n:ℝ)+1) ≤ a := div_le_self hp.le (le_add_of_nonneg_left (by positivity))
    refine ⟨by positivity, ha.trans (min_le_left _ _), ?_, ?_⟩
    · have h' := ha.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hq := (le_div_iff₀ (by positivity : 0 < 3*M)).mp h'
      linarith only [hq]
    · intro hy
      have h' := ha.trans ((min_le_right _ _).trans (min_le_right _ _))
      rwa [ite_eq_right hy] at h'
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n : ℕ => (show (n : ℝ) ≤ n + 1 from le_add_of_nonneg_right zero_le_one))
      tendsto_natCast_atTop_atTop)

end FourierGaps
