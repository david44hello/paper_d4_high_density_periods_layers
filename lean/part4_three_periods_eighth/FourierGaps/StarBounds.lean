-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ApproxStar
/-!
# The first shell at a matched site
Version 1.00. The geometric labeling identifies the nearest occurrences and bounds their strain.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped Classical

theorem star_distances {X : Config} {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (i : X.Site) (t : E4) (ht : X.pos i + t ∈ originCube) (hg : (X.translate t).Good θ) :
    ∃ F : Finset X.Site, X.nearest i F ∧
      (∀ j ∈ F, |dist (X.pos i) (X.pos j) - Real.sqrt 2| < 2 * θ) ∧
      (∀ j : X.Site, j ≠ i → j ∉ F → 2 - 2 * θ ≤ dist (X.pos i) (X.pos j)) := by
  obtain ⟨O, φ, hi, hn, he, hfar⟩ := approx_star hθ hs i t ht hg
  let F := Finset.univ.image φ
  have hmem (j : X.Site) : j ∈ F ↔ j ∈ Set.range φ := by simp [F, Set.mem_range]
  have hf (j : X.Site) (hne : j ≠ i) (hj : j ∉ F) := hfar j hne (mt (hmem j).mpr hj)
  have hd (j : X.Site) (hj : j ∈ F) : |dist (X.pos i) (X.pos j) - Real.sqrt 2| < 2 * θ := by
    obtain ⟨r,rfl⟩ := (hmem j).mp hj
    have hr : ‖r.val‖ = Real.sqrt 2 := by
      have h : ‖r.val‖ ^ 2 = 2 := by simpa using (mem_d4Shell_iff.mp r.property).2
      rw [← h, Real.sqrt_sq (norm_nonneg _)]
    have hh := (abs_norm_sub_norm_le _ _).trans_lt (he r)
    rw [O.norm_map, hr] at hh
    rw [dist_comm, dist_eq_norm]
    exact hh
  refine ⟨F, ⟨?_, ?_, ?_⟩, hd, hf⟩
  · simp [F, Finset.card_image_of_injective _ hi, card_d4Shell_one]
  · intro h
    obtain ⟨r, hr⟩ := (hmem i).mp h
    exact hn r hr
  · intro j hj k hk hki
    have hx : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith only [(abs_lt.mp (hd j hj)).2, hf k hki hk, hx, hs]

theorem star_strain_bound {X : Config} {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (i : X.Site) (t : E4) (ht : X.pos i + t ∈ originCube) (hg : (X.translate t).Good θ) :
    X.strainAt i ≤ 1536 * θ ^ 2 := by
  obtain ⟨F, hn, hd, _⟩ := star_distances hθ hs i t ht hg
  rw [X.strainAt_eq_sum i F hn]
  calc
    _ ≤ ∑ _j ∈ F, (2 * θ * 4) ^ 2 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hx : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have he : dist (X.pos i) (X.pos j) ^ 2 - 2 =
          (dist (X.pos i) (X.pos j) - Real.sqrt 2) *
          (dist (X.pos i) (X.pos j) + Real.sqrt 2) := by
        rw [mul_comm (_ - _), ← sq_sub_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [he, ← sq_abs, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg (Real.sqrt_nonneg _))]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hd j hj).le (by linarith [(abs_lt.mp (hd j hj)).2]) (by positivity)
          (by positivity)) _
    _ = _ := by rw [Finset.sum_const, hn.1, nsmul_eq_mul]; norm_num; ring

end FourierGaps
