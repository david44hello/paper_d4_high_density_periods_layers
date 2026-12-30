-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Sign
public import FourierGaps.HalfArithmetic

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

private theorem next_section_minimum {b : Basis4} (hb : LinearIndependent ℝ b)
    (hm : MinLength (orbit4 b) 1) (hv : vol4 b = 1/2)
    {y : E4} (hy : y ≠ 0) (hs : ‖y‖ < 2) (hyb : y ∈ dual4 b) :
    ‖y‖ ^ 2 = 2 ∧ MinLength (dual4 b) ‖y‖ := by
  obtain ⟨_, U, hU⟩ := hermite_equality hb hm hv.le
  have hshort (z : E4) (hz : z ∈ dual4 b) (hn : z ≠ 0) (hl : ‖z‖ < 2) :
      ‖z‖ ^ 2 = 2 := by
    rw [hU] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hx0 : x ≠ 0 := by
      intro h
      apply hn
      rw [h, map_zero]
    rw [U.norm_map] at hl ⊢
    exact checker_short hx hx0 hl
  have hy2 := hshort y hyb hy hs
  refine ⟨hy2, norm_pos_iff.mpr hy, ?_⟩
  intro z hz hn
  rcases lt_or_ge ‖z‖ 2 with hl | hl
  · apply (sq_le_sq₀ (norm_nonneg y) (norm_nonneg z)).mp
    exact (hy2.trans (hshort z hz hn hl).symm).le
  · exact hs.le.trans hl

private theorem next_section_tail {b d : Basis4} {u : Frame} {y : E4}
    (hb : LinearIndependent ℝ b) (hd : Same4 b d)
    (hu : LayerFrame.Same (fullTail d) u)
    (hy : y ∈ dual4 b) (h0 : |⟪y,d 0⟫_ℝ| = 1)
    (ho : ∀ i, ⟪y,u i⟫_ℝ = 0) :
    covol (fullTail d) = vol4 b * ‖y‖ ∧
      ∀ x : E4, x ∈ Set.range (shift (fullTail d)) ↔
        ⟪y,x⟫_ℝ = 0 ∧ x ∈ orbit4 b := by
  have hperp (x : E4) (hx : x ∈ Set.range (shift (fullTail d))) :
      ⟪y,x⟫_ℝ = 0 := by
    rw [← hu.2] at hx
    obtain ⟨n, rfl⟩ := hx
    simp [shift, inner_sum, real_inner_smul_right, ho]
  have hne : ⟪y,d 0⟫_ℝ ≠ 0 := by
    apply abs_pos.mp
    rw [h0]
    exact one_pos
  have hsec : Section4 d y := by
    rw [← hd.dual] at hy
    obtain ⟨m, hm⟩ := hy 0
    refine ⟨fun i => hperp (fullTail d i) (LayerFrame.mem (fullTail d) i),
      m, ?_, hm⟩
    intro h
    apply hne
    rw [hm, h, Int.cast_zero]
  have hdet := (section_det (hd.indep hb) hsec).2
  rw [h0, mul_one, hd.1] at hdet
  refine ⟨hdet, fun x => ?_⟩
  rw [← hd.2]
  constructor
  · intro hx
    exact ⟨hperp x hx, fullTail_orbit d hx⟩
  · rintro ⟨hx, n, rfl⟩
    have hshift (m : Fin 3 → ℤ) : ⟪y,shift (fullTail d) m⟫_ℝ = 0 :=
      hperp (shift (fullTail d) m) ⟨m, rfl⟩
    rw [latticeShift_split_fullTail d n, inner_add_right,
      real_inner_smul_right, hshift, add_zero] at hx
    have hn : (n 0 : ℝ) = 0 := (mul_eq_zero.mp hx).resolve_right hne
    refine ⟨fun i => n i.succ, ?_⟩
    rw [latticeShift_split_fullTail d n, hn, zero_smul, zero_add]

theorem next_section {b c : Basis4} (hb : LinearIndependent ℝ b) (hc : LinearIndependent ℝ c)
    (hmb : MinLength (orbit4 b) 1) (hmc : MinLength (orbit4 c) 1)
    (hvb : vol4 b = 1/2) (hvc : vol4 c = 1/2)
    {y : E4} (hy : y ≠ 0) (hs : ‖y‖ < 2)
    (hyb : y ∈ dual4 b) (hyc : y ∈ dual4 c)
    (he : ∀ x : E4, ⟪y,x⟫_ℝ = 0 → (x ∈ orbit4 b ↔ x ∈ orbit4 c)) :
    orbit4 b = orbit4 c := by
  obtain ⟨hy2, hminb⟩ := next_section_minimum hb hmb hvb hy hs hyb
  obtain ⟨_, hminc⟩ := next_section_minimum hc hmc hvc hy hs hyc
  obtain ⟨d, u, hd, hdu, ht, hd0, horth⟩ :=
    section_triangle hb hmb hvb hyb hy2
  obtain ⟨f, v, hf, hfv, _, hf0, horth'⟩ :=
    section_triangle hc hmc hvc hyc hy2
  obtain ⟨hvd, hrd⟩ := next_section_tail hb hd hdu hyb hd0 horth
  obtain ⟨hvf, hrf⟩ := next_section_tail hc hf hfv hyc hf0 horth'
  have hsame : LayerFrame.Same (fullTail f) (fullTail d) := by
    constructor
    · rw [hvd, hvf, hvb, hvc]
    · apply Set.ext
      intro x
      rw [hrd x, hrf x]
      constructor
      · rintro ⟨hx, hxb⟩
        exact ⟨hx, (he x hx).mp hxb⟩
      · rintro ⟨hx, hxc⟩
        exact ⟨hx, (he x hx).mpr hxc⟩
  -- Use the same triangular frame and the same three lifts in both duals.
  have hfu : LayerFrame.Same (fullTail f) u := hsame.trans hdu
  rw [← hd.dual] at hminb
  rw [← hf.dual] at hminc
  have hqd := halfLift_mem hdu ht horth hy2 hd0 hminb
  have hqf := halfLift_mem hfu ht horth hy2 hf0 hminc
  have hpair := (halfLift_gram ht horth hy2).2.2
  have hdual : dual4 b = dual4 c := by
    rw [← hd.dual, ← hf.dual]
    exact (dual_generation (hd.indep hb) (q := halfLift u y)
      hdu hd0 horth hqd hpair).trans
      (dual_generation (hf.indep hc) (q := halfLift u y)
        hfu hf0 horth hqf hpair).symm
  obtain ⟨_, hvb', hob, hdb⟩ := dual_basis4 b hb
  obtain ⟨_, hvc', hoc, hdc⟩ := dual_basis4 c hc
  have hsameDual : Same4 (dualBasis4 c hc) (dualBasis4 b hb) := by
    constructor
    · rw [hvb', hvc', hvb, hvc]
    · rw [hob, hoc, hdual]
  exact hdb.symm.trans (hsameDual.dual.trans hdc)

end FourierGaps
