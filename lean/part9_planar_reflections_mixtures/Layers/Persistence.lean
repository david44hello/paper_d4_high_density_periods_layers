-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Rectangles

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


/-- The two pairings of a reciprocal vector are its integer coordinates. -/
theorem dual_coords {b : Frame2} (hb : LinearIndependent ℝ b) (n : Fin 2 → ℤ)
    (i : Fin 2) : ⟪shift2 (dualBasis2 b) n,b i⟫_ℝ = (n i : ℝ) := by
  have h := (dualBasis2_spec b hb).2.2.2
  fin_cases i <;> simp [shift2, inner_add_left, inner_smul_left, h]

/-- In a converging sequence of bases, a convergent sequence of nonzero
reciprocal vectors cannot disappear into the origin. -/
theorem label_limit {f : ℕ → Frame2} {b : Frame2} {v : ℕ → E2} {a : E2}
    (hf : Tendsto f atTop (𝓝 b)) (hv : Tendsto v atTop (𝓝 a))
    (hi : ∀ n, LinearIndependent ℝ (f n))
    (hl : ∀ᶠ n in atTop, Label (f n) (v n)) : Label b a := by
  constructor
  · intro m
    have ht : Tendsto (fun n => shift2 (f n) m) atTop (𝓝 (shift2 b m)) :=
      ((tendsto_pi_nhds.mp hf 0).const_smul (m 0 : ℝ)).add
        ((tendsto_pi_nhds.mp hf 1).const_smul (m 1 : ℝ))
    have h := Real.isClosed_range_intCast.mem_of_tendsto (hv.inner (𝕜 := ℝ) ht) (by
      filter_upwards [hl] with n hn
      obtain ⟨k,hk⟩ := hn.1 m
      exact ⟨k,hk.symm⟩)
    obtain ⟨k,hk⟩ := h
    exact ⟨k,hk.symm⟩
  · rintro rfl
    have hev (i : Fin 2) : ∀ᶠ n in atTop, |⟪v n,f n i⟫_ℝ| < 1 := by
      exact (hv.inner (𝕜 := ℝ) (tendsto_pi_nhds.mp hf i)).abs.eventually_lt_const
        (by simp)
    obtain ⟨n,hn,h₀,h₁⟩ := (hl.and ((hev 0).and (hev 1))).exists
    have hw := hn.1
    rw [← (dualBasis2_spec _ (hi n)).2.1] at hw
    obtain ⟨m,hm⟩ := hw
    rw [← hm,dual_coords (hi n)] at h₀ h₁
    have hz {k : ℤ} (hk : |(k : ℝ)| < 1) : k = 0 := by
      by_contra h
      exact hk.not_ge (by exact_mod_cast Int.one_le_abs h)
    apply hn.2
    rw [← hm]
    simp [shift2,hz h₀,hz h₁]

theorem area_tendsto {f : ℕ → Frame2} {b : Frame2} (h : Tendsto f atTop (𝓝 b)) :
    Tendsto (fun n => area2 (f n)) atTop (𝓝 (area2 b)) := by
  exact (show Continuous area2 by unfold area2 det2; fun_prop).continuousAt.tendsto.comp h

/-- The area cutoff is strict. If the limiting area equals `√3`, no
witness needs to pass to the limit. -/
theorem criterion_limit {f : ℕ → Frame2} {b : Frame2}
    (hf : Tendsto f atTop (𝓝 b)) (hi : ∀ n, LinearIndependent ℝ (f n))
    (hc : ∀ n, Criterion (f n)) : Criterion b := by
  intro hlarge
  have harea := area_tendsto hf
  have hev := harea.eventually_const_lt hlarge
  have hs (n : ℕ) : ∃ a : E2, √3 < area2 (f n) →
      Label (f n) a ∧ ‖a‖ ^ 2 ≤ 1 / 2 + (1 - area2 (f n) / 2) / 1.5 ∧
        ‖a‖ ^ 2 ≤ 1 / √3 := by
    by_cases h : √3 < area2 (f n)
    · obtain ⟨x,⟨a,ha,rfl⟩,hx⟩ := hc n h
      exact ⟨a,fun _ => ⟨ha,hx⟩⟩
    · exact ⟨0,fun hn => (h hn).elim⟩
  choose v hv using hs
  have hball : ∀ᶠ n in atTop, v n ∈ Metric.closedBall (0 : E2) 1 := by
    filter_upwards [hev] with n hn
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith [(hv n hn).2.2,Mixed.inv_sqrt_three_lt_cutoff]
  obtain ⟨a,_,s,hmono,ha⟩ := (isCompact_closedBall (0 : E2) 1).tendsto_subseq' hball.frequently
  have ht := hmono.tendsto_atTop
  have hh := ht.eventually hev
  have hx := ha.norm.pow 2
  refine ⟨_,⟨a,label_limit (hf.comp ht) ha (fun n => hi (s n))
    (hh.mono fun n hn => (hv (s n) hn).1),rfl⟩,?_,?_⟩
  · have hb : Tendsto (fun n => 1 / 2 + (1 - area2 (f n) / 2) / 1.5) atTop
        (𝓝 (1 / 2 + (1 - area2 b / 2) / 1.5)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.sub (harea.div_const 2)).div_const _)
    exact le_of_tendsto_of_tendsto hx (hb.comp ht) (hh.mono fun n hn => (hv (s n) hn).2.1)
  · exact le_of_tendsto hx (hh.mono fun n hn => (hv (s n) hn).2.2)

end Layers
