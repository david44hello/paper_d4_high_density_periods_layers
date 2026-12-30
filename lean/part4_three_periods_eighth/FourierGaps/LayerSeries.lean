-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.CompactFrame

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality Filter
open scoped Topology Classical

private theorem layer_normalized_mem {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin 3 → ℝ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private theorem positive_combination {b : Frame} (hi : LinearIndependent ℝ b)
    {x : Fin 3 → ℝ} (hx : x ∈ Metric.sphere (0 : Fin 3 → ℝ) 1) :
    0 < ‖∑ i, x i • b i‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hx0 : x = 0 := funext fun i => Fintype.linearIndependent_iff.mp hi x he i
  rw [Metric.mem_sphere, dist_zero_right, hx0, norm_zero] at hx
  exact zero_ne_one hx

private theorem scale_sphere (b : Frame) (c : ℝ)
    (h : ∀ y ∈ Metric.sphere (0 : Fin 3 → ℝ) 1, c ≤ ‖∑ i, y i • b i‖)
    (x : Fin 3 → ℝ) : c * ‖x‖ ≤ ‖∑ i, x i • b i‖ := by
  by_cases hx : x = 0
  · subst x; simp
  have h1 := h _ (layer_normalized_mem hx)
  have hscale : (∑ i : Fin 3, (‖x‖⁻¹ • x) i • b i) =
      ‖x‖⁻¹ • (∑ i : Fin 3, x i • b i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul ‖x‖⁻¹ (x i) (b i)
  rw [hscale, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_eq_div] at h1
  exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp h1

/-- Compactness of the unit sphere gives a uniform lower bound on
the norm of the linear combination in a neighborhood of an independent frame. -/
private theorem layer_lower_bound {B : Frame} (hi : LinearIndependent ℝ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝 B,
      ∀ x : Fin 3 → ℝ, c * ‖x‖ ≤ ‖∑ i, x i • b i‖ := by
  let S := Metric.sphere (0 : Fin 3 → ℝ) 1
  let W := {w : (Frame × ℝ) × (Fin 3 → ℝ) | w.1.2 < ‖∑ i, w.2 i • w.1.1 i‖}
  have h₁ : Continuous (fun w : (Frame × ℝ) × (Fin 3 → ℝ) => w.1.2) := by fun_prop
  have h₂ : Continuous (fun w : (Frame × ℝ) × (Fin 3 → ℝ) =>
      ‖∑ i : Fin 3, w.2 i • w.1.1 i‖) := by fun_prop
  have ho : IsOpen W := isOpen_lt h₁ h₂
  have hh : ({(B, (0 : ℝ))} : Set (Frame × ℝ)) ×ˢ S ⊆ W := by
    rintro ⟨b,x⟩ ⟨he,hx⟩
    change b = (B,0) at he
    subst b
    exact positive_combination hi hx
  obtain ⟨U, V, hu, _, hb, hx, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hh
  have ht : Tendsto (fun c : ℝ => (B,c)) (𝓝[>] 0) (𝓝 (B,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨c, hc, hc'⟩ := ((ht.eventually (hu.eventually_mem (hb rfl))).and
    self_mem_nhdsWithin).exists
  refine ⟨c, hc', ?_⟩
  have hlim : Tendsto (fun b : Frame => (b,c)) (𝓝 B) (𝓝 (B,c)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hlim.eventually (hu.eventually_mem hc)] with b h
  apply scale_sphere
  intro y hy
  exact (show c < ‖∑ i, y i • b i‖ from huv (show ((b,c),y) ∈ U ×ˢ V from ⟨h, hx hy⟩)).le

/-- One finite box of integer indices suffices throughout a neighborhood
of the given origin and independent frame. -/
private theorem layer_window (y : E4) {B : Frame} (hi : LinearIndependent ℝ B)
    (R : ℝ) :
    ∃ s : Finset (Fin 3 → ℤ), ∀ᶠ q in 𝓝 (y, B),
      ∀ z : Fin 3 → ℤ, ‖q.1 + shift q.2 z‖ < R → z ∈ s := by
  obtain ⟨c, hc, hbound⟩ := layer_lower_bound hi
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + (‖y‖ + 1)) / c)
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let g : (Fin 3 → ↥I) → (Fin 3 → ℤ) := fun a i => (a i).val
  refine ⟨Finset.univ.image g, ?_⟩
  have hp : ∀ᶠ q in 𝓝 (y, B), ‖q.1‖ < ‖y‖ + 1 :=
    (continuous_fst.tendsto (y, B)).norm.eventually_lt tendsto_const_nhds
      (lt_add_of_pos_right ‖y‖ zero_lt_one)
  filter_upwards [hp, (continuous_snd.tendsto (y, B)).eventually hbound] with q hq hb
  intro z hz
  let x : Fin 3 → ℝ := fun i => (z i : ℝ)
  have hshift : c * ‖x‖ ≤ ‖shift q.2 z‖ := hb x
  have hx : ‖x‖ < (N : ℝ) := by
    refine lt_trans ((lt_div_iff₀ hc).mpr ?_) hN
    calc
      ‖x‖ * c = c * ‖x‖ := mul_comm _ _
      _ ≤ ‖shift q.2 z‖ := hshift
      _ = ‖q.1 + shift q.2 z - q.1‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖q.1 + shift q.2 z‖ + ‖q.1‖ := norm_sub_le _ _
      _ < R + (‖y‖ + 1) := add_lt_add hz hq
  have hzI (i : Fin 3) : z i ∈ I := by
    have hzi : |(z i : ℝ)| ≤ (N : ℝ) := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans hx.le
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast (abs_le.mp hzi).1
    · exact_mod_cast (abs_le.mp hzi).2
  exact Finset.mem_image.mpr
    ⟨fun i => ⟨z i, hzI i⟩, Finset.mem_univ _, rfl⟩

/-- Every bounded ball meets a physical layer in finitely many indices. -/
theorem layer_finite (p : E4) {b : Frame} (hb : LinearIndependent ℝ b)
    (R : ℝ) :
    {z : Fin 3 → ℤ | ‖p + shift b z‖ < R}.Finite := by
  obtain ⟨s, hs⟩ := layer_window p hb R
  have hs₀ : ∀ z : Fin 3 → ℤ, ‖p + shift b z‖ < R → z ∈ s :=
    hs.self_of_nhds
  exact s.finite_toSet.subset (fun z hz => hs₀ z hz)

/-- Compactly supported continuous tests converge on physical layers
whose origins and frames converge to an independent limiting layer. -/
theorem layer_series_limit {b : ℕ → Frame} {p : ℕ → E4} {B : Frame} {y : E4}
    (hb : Tendsto b atTop (𝓝 B)) (hp : Tendsto p atTop (𝓝 y))
    (hi : LinearIndependent ℝ B) (f : E4 → ℝ) (hf : Continuous f)
    (hk : HasCompactSupport f) :
    Tendsto (fun k => ∑' z : Fin 3 → ℤ, f (p k + shift (b k) z)) atTop
      (𝓝 (∑' z : Fin 3 → ℤ, f (y + shift B z))) := by
  obtain ⟨R, hR⟩ := hk.isCompact.isBounded.subset_ball (0 : E4)
  obtain ⟨s, hs⟩ := layer_window y hi R
  have heq : ∀ᶠ q in 𝓝 (y, B),
      (∑ z ∈ s, f (q.1 + shift q.2 z)) =
        ∑' z : Fin 3 → ℤ, f (q.1 + shift q.2 z) := by
    filter_upwards [hs] with q hq
    symm
    refine tsum_eq_sum ?_
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    apply hz
    apply hq z
    have hlt := Metric.mem_ball.mp (hR hmem)
    rwa [dist_zero_right] at hlt
  have heq₀ : (∑ z ∈ s, f (y + shift B z)) =
      ∑' z : Fin 3 → ℤ, f (y + shift B z) :=
    heq.self_of_nhds
  have hpair : Tendsto (fun k => (p k, b k)) atTop (𝓝 (y, B)) :=
    hp.prodMk_nhds hb
  have hterm (z : Fin 3 → ℤ) :
      Tendsto (fun k => f (p k + shift (b k) z)) atTop
        (𝓝 (f (y + shift B z))) :=
    (hf.tendsto (y + shift B z)).comp
      (hp.add (((shift_continuous z).tendsto B).comp hb))
  have hsum (t : Finset (Fin 3 → ℤ)) :
      Tendsto (fun k => ∑ z ∈ t, f (p k + shift (b k) z)) atTop
        (𝓝 (∑ z ∈ t, f (y + shift B z))) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert z t hz ih =>
      simp only [Finset.sum_insert hz]
      exact (hterm z).add ih
  rw [← heq₀]
  exact (hsum s).congr' (hpair.eventually heq)

end FourierGaps
