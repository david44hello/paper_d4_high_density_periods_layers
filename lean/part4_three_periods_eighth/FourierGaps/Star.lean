-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import FourierGaps.Statistics
public import FourierGaps.Neighbors
public import D4GaussianOptimality.Proofs.MatchedCharts
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

private theorem star_nearest {X : Config} (hd : X.HalfDensity)
    (i : X.Site) (hz : X.strainAt i = 0) :
    ∃ F : Finset X.Site, X.nearest i F ∧
      (∀ j ∈ F, dist (X.pos i) (X.pos j) = Real.sqrt 2) ∧
      ∀ j : X.Site, j ≠ i → Real.sqrt 2 ≤ dist (X.pos i) (X.pos j) := by
  obtain ⟨F, hF, hsum⟩ := hd.strainAt_attained i
  have hnn (j : X.Site) (_hj : j ∈ F) :
      0 ≤ (dist (X.pos i) (X.pos j) ^ 2 - 2) ^ 2 :=
    sq_nonneg _
  have hzero :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hsum.symm.trans hz)
  have hdist (j : X.Site) (hj : j ∈ F) :
      dist (X.pos i) (X.pos j) = Real.sqrt 2 := by
    have hsq : dist (X.pos i) (X.pos j) ^ 2 = 2 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero j hj))
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  refine ⟨F, hF, hdist, ?_⟩
  intro j hji
  by_cases hj : j ∈ F
  · exact (hdist j hj).symm.le
  have hne : F.Nonempty := Finset.card_pos.mp (by
    rw [hF.1]
    norm_num)
  obtain ⟨k, hk⟩ := hne
  exact (hdist k hk).symm.le.trans (hF.2.2 k hk j hj hji)

private theorem star_short_vector {u : E4} (hu : u ∈ D4)
    (hne : u ≠ 0) (hlt : ‖u‖ < 2) :
    u ∈ d4Shell 1 ∧ 1 ≤ ‖u‖ := by
  obtain ⟨m, hm⟩ := d4_norm_sq_even u hu
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hne
  have hmp : (0 : ℝ) < (m : ℝ) := by
    linarith only [hm, pow_pos hp 2]
  have hml : (m : ℝ) < 2 := by
    nlinarith only [hm, hp, hlt]
  have hm0 : 0 < m := by exact_mod_cast hmp
  have hm2 : m < 2 := by exact_mod_cast hml
  have hm1 : m = 1 := by omega
  rw [hm1] at hm
  refine ⟨mem_d4Shell_iff.mpr ⟨hu, hm⟩, ?_⟩
  norm_num at hm
  nlinarith only [hp, hm]

private theorem star_matched_pair {θ : ℝ}
    (htiny : 2 * θ < 1 / 1000000)
    (g : E4 ≃ᵢ E4) (t x y u v : E4)
    (hu : u ∈ D4) (hv : v ∈ D4) (huv : u ≠ v)
    (hx : dist (x + t) (g u) < θ)
    (hy : dist (y + t) (g v) < θ)
    (hnear : dist x y ≤ 3 / 2) :
    u - v ∈ d4Shell 1 ∧ x ≠ y ∧
      ‖(x - y) - g.toRealLinearIsometryEquiv (u - v)‖ < 2 * θ := by
  let O : E4 ≃ₗᵢ[ℝ] E4 := g.toRealLinearIsometryEquiv
  have hO (z : E4) : O z = g z - g 0 :=
    IsometryEquiv.toRealLinearIsometryEquiv_apply g z
  have herr : ‖(x - y) - O (u - v)‖ < 2 * θ := by
    have hid : (x - y) - O (u - v) =
        (x + t - g u) - (y + t - g v) := by
      rw [map_sub, hO u, hO v]
      abel
    rw [hid, two_mul]
    rw [dist_eq_norm] at hx hy
    exact (norm_sub_le _ _).trans_lt (add_lt_add hx hy)
  have hbound : ‖u - v‖ < dist x y + 2 * θ := by
    have htri := norm_add_le (O (u - v) - (x - y)) (x - y)
    rw [sub_add_cancel, norm_sub_rev (O (u - v)) (x - y),
      O.norm_map] at htri
    rw [dist_eq_norm]
    linarith only [htri, herr]
  have hlt : ‖u - v‖ < 2 := by
    linarith only [hbound, hnear, htiny]
  obtain ⟨hroot, hmin⟩ :=
    star_short_vector (d4_sub_mem hu hv) (sub_ne_zero.mpr huv) hlt
  refine ⟨hroot, ?_, herr⟩
  intro heq
  rw [heq, dist_self] at hbound
  linarith only [hbound, hmin, htiny]

theorem star_at_site {X : Config} (hd : X.HalfDensity)
    {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 10000000)
    (i : X.Site)
    (h : ∃ t : E4, X.pos i + t ∈ originCube ∧
      (X.translate t).Good θ ∧ X.strainAt i = 0) :
    (∀ j : X.Site, j ≠ i → Real.sqrt 2 ≤ dist (X.pos i) (X.pos j)) ∧
      MatchedStar (1 / 1000000) 0 (Set.range X.pos) (X.pos i) := by
  obtain ⟨t, ht, hg, hz⟩ := h
  obtain ⟨F, hF, hdist, hsep⟩ := star_nearest hd i hz
  have htiny : 2 * θ < 1 / 1000000 := by
    calc
      2 * θ < 10 * θ := by linarith only [hθ]
      _ ≤ 1 / 1000000 := by linarith only [hs]
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  dsimp only [Config.Good, Config.translate] at hg
  obtain ⟨g, A, B, e, hA, _, he⟩ := hg
  -- The center and all 24 nearest occurrences belong to the matching.
  have hinside (j : X.Site)
      (hj : dist (X.pos i) (X.pos j) ≤ 3 / 2) : j ∈ A := by
    apply hA j
    have hc : originCube.Nonempty := ⟨X.pos i + t, ht⟩
    apply le_of_lt
    rw [Metric.infDist_lt_iff hc]
    refine ⟨X.pos i + t, ht, ?_⟩
    rw [dist_add_right, dist_comm]
    linarith only [hj]
  have hnear (j : ↥F) : dist (X.pos i) (X.pos j.val) ≤ 3 / 2 := by
    rw [hdist j.val j.property]
    exact hsqrt.le
  let a : A := ⟨i, hinside i (by
    rw [dist_self]
    norm_num)⟩
  let b : ↥F → A := fun j => ⟨j.val, hinside j.val (hnear j)⟩
  have hb : Function.Injective b := by
    intro j k hjk
    exact Subtype.ext (congrArg (fun z : A => z.val) hjk)
  have hba (j : ↥F) : b j ≠ a := by
    intro hji
    have heq : j.val = i := congrArg (fun z : A => z.val) hji
    apply hF.2.1
    rw [← heq]
    exact j.property
  let v : A → E4 := fun j => (e j).val.val
  have hv : Function.Injective v := by
    intro j k hjk
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    exact hjk
  have hpair (j k : A) (hne : j ≠ k) :=
    star_matched_pair htiny g t (X.pos j.val) (X.pos k.val) (v j) (v k)
      (e j).val.property (e k).val.property
      (fun hvjk => hne (hv hvjk)) (he j) (he k)
  -- Distinct matched occurrences cannot have coincident positions.
  have hinj : Function.Injective (fun j : A => X.pos j.val) := by
    intro j k heq
    change X.pos j.val = X.pos k.val at heq
    by_contra hne
    have hclose : dist (X.pos j.val) (X.pos k.val) ≤ 3 / 2 := by
      rw [heq, dist_self]
      norm_num
    exact (hpair j k hne hclose).2.1 heq
  have hdata (j : ↥F) :=
    hpair (b j) a (hba j) (by
      change dist (X.pos j.val) (X.pos i) ≤ 3 / 2
      rw [dist_comm]
      exact hnear j)
  -- The lattice differences give an injection into the first shell.
  let f : ↥F → ↥(d4Shell 1) :=
    fun j => ⟨v (b j) - v a, (hdata j).1⟩
  have hf : Function.Injective f := by
    intro j k hjk
    have hdiff : v (b j) - v a = v (b k) - v a :=
      congrArg (fun r : d4Shell 1 => (r : E4)) hjk
    exact hb (hv (sub_left_inj.mp hdiff))
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, ?_⟩
    rw [Fintype.card_coe, Fintype.card_coe, hF.1, card_d4Shell_one]
  -- Invert the bijection to label the actual nearest occurrences by roots.
  let L : ↥F ≃ ↥(d4Shell 1) := Equiv.ofBijective f hbij
  let φ : d4Shell 1 → E4 := fun r => X.pos (L.symm r).val
  refine ⟨hsep, ?_⟩
  unfold MatchedStar
  refine ⟨⟨g.toRealLinearIsometryEquiv, φ, ?_, ?_, ?_⟩, ?_⟩
  · intro r
    refine ⟨⟨(L.symm r).val, rfl⟩, (hdata (L.symm r)).2.1, ?_⟩
    change dist (X.pos i) (X.pos (L.symm r).val) ≤ Real.sqrt 2 + 0
    rw [hdist (L.symm r).val (L.symm r).property, add_zero]
  · exact (hinj.comp hb).comp L.symm.injective
  · intro r
    have hr : v (b (L.symm r)) - v a = (r : E4) :=
      congrArg (fun z : d4Shell 1 => (z : E4)) (L.apply_symm_apply r)
    have hclose := (hdata (L.symm r)).2.2
    rw [hr] at hclose
    exact hclose.trans htiny
  · rintro q ⟨j, rfl⟩ hji
    rw [sub_zero]
    exact hsep j (fun heq => hji (congrArg X.pos heq))

end FourierGaps
