-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Wave

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

namespace Line

open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ContDiff Classical

private theorem wave_local_cut (t ε : ℝ) (hε : 0 < ε)
    (φ : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport φ) :
    ∃ ψ : 𝓢(ℝ,ℂ), HasCompactSupport ψ ∧
      tsupport ψ ⊆ Set.Ioo (t-ε) (t+ε) ∧
      HasCompactSupport (φ - ψ : 𝓢(ℝ,ℂ)) ∧
      tsupport (φ - ψ : 𝓢(ℝ,ℂ)) ⊆
        tsupport φ ∩ (Metric.ball t (ε / 2 / 2))ᶜ := by
  let b : ContDiffBump t :=
    { rIn := ε / 2 / 2
      rOut := ε / 2
      rIn_pos := half_pos (half_pos hε)
      rIn_lt_rOut := half_lt_self (half_pos hε) }
  let m : ℝ → ℂ := fun x => ((b x : ℝ) : ℂ)
  have hm : ContDiff ℝ ∞ m :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hk : HasCompactSupport (m * (φ : ℝ → ℂ)) := hc.mul_left
  let ψ : 𝓢(ℝ,ℂ) :=
    HasCompactSupport.toSchwartzMap hk (hm.mul (φ.smooth ⊤))
  have he (x : ℝ) : ψ x = ((b x : ℝ) : ℂ) * φ x := rfl
  -- The outer closed ball lies strictly inside the vanishing interval.
  have hball : tsupport ψ ⊆ Metric.closedBall t (ε / 2) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    change ψ x ≠ 0 at hx
    rw [Metric.mem_closedBall]
    apply le_of_not_gt
    intro hlt
    have hb : b x = 0 := b.zero_of_le_dist hlt.le
    apply hx
    rw [he, hb, Complex.ofReal_zero, zero_mul]
  have hs : tsupport ψ ⊆ Set.Ioo (t-ε) (t+ε) := by
    intro x hx
    have hd : dist x t < ε :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp (hball hx)) (half_lt_self hε)
    rw [Real.dist_eq] at hd
    obtain ⟨hl, hu⟩ := abs_lt.mp hd
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  -- The remainder vanishes throughout the inner open ball.
  let η : 𝓢(ℝ,ℂ) := φ - ψ
  have hη : tsupport η ⊆
      tsupport φ ∩ (Metric.ball t (ε / 2 / 2))ᶜ := by
    refine closure_minimal ?_
      ((isClosed_tsupport φ).inter Metric.isOpen_ball.isClosed_compl)
    intro x hx
    change φ x - ((b x : ℝ) : ℂ) * φ x ≠ 0 at hx
    constructor
    · apply subset_tsupport φ
      change φ x ≠ 0
      intro hz
      apply hx
      rw [hz, mul_zero, sub_self]
    · intro hxin
      have hb : b x = 1 :=
        b.one_of_mem_closedBall
          (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hxin).le)
      apply hx
      rw [hb, Complex.ofReal_one, one_mul, sub_self]
  have hηc : HasCompactSupport η :=
    IsCompact.of_isClosed_subset hc.isCompact (isClosed_tsupport η)
      (fun x hx => (hη hx).1)
  exact ⟨ψ, hk, hs, hηc, hη⟩

theorem wave_local {a : SeqC} {l r : ℝ} (h : ∀ t ∈ Set.Ioo l r, ¬ Wave a t) :
    ∀ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ → tsupport φ ⊆ Set.Ioo l r →
      HasSum (fun n : ℤ => a n * (𝓕 φ) (n:ℝ)) 0 := by
  have hloc (i : Set.Ioo l r) :
      ∃ ε : ℝ, 0 < ε ∧
        ∀ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo (i.val-ε) (i.val+ε) →
          HasSum (fun n : ℤ => a n * (𝓕 φ) (n:ℝ)) 0 := by
    have hn := h i.val i.property
    unfold Wave at hn
    push Not at hn
    exact hn
  choose ε hε hv using hloc
  let U : Set.Ioo l r → Set ℝ :=
    fun i => Metric.ball i.val (ε i / 2 / 2)
  have hopen (i : Set.Ioo l r) : IsOpen (U i) :=
    Metric.isOpen_ball
  -- Remove one bump at each step of the finite cover.
  have hfinite (s : Finset (Set.Ioo l r)) :
      ∀ φ : 𝓢(ℝ,ℂ), HasCompactSupport φ →
        tsupport φ ⊆ (⋃ i ∈ s, U i) →
        HasSum (fun n : ℤ => a n * (𝓕 φ) (n:ℝ)) 0 := by
    induction s using Finset.induction_on with
    | empty =>
        intro φ _ hcover
        have hz (x : ℝ) : φ x = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hx
          obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hcover hx)
          simp at hi
        have hzero : HasSum (fun _ : ℤ => (0 : ℂ)) 0 :=
          hasSum_zero
        refine hzero.congr_fun ?_
        intro n
        rw [SchwartzMap.fourier_coe, Real.fourier_eq']
        simp only [hz, smul_zero, integral_zero, mul_zero]
    | insert i s _ ih =>
        intro φ hc hcover
        obtain ⟨ψ, hψc, hψs, hηc, hηs⟩ :=
          wave_local_cut i.val (ε i) (hε i) φ hc
        have hrem : tsupport (φ - ψ : 𝓢(ℝ,ℂ)) ⊆
            (⋃ j ∈ s, U j) := by
          intro x hx
          have hxφ : x ∈ tsupport φ := (hηs hx).1
          have hxout : x ∉ U i := (hηs hx).2
          obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hcover hxφ)
          rcases Finset.mem_insert.mp hj with he | hjs
          · subst j
            exact (hxout hxj).elim
          · exact Set.mem_iUnion₂.mpr ⟨j, hjs, hxj⟩
        have hsum := (ih (φ - ψ) hηc hrem).add (hv i ψ hψc hψs)
        rw [zero_add] at hsum
        have hF : 𝓕 φ = 𝓕 (φ - ψ) + 𝓕 ψ := by
          rw [← FourierTransform.fourier_add, sub_add_cancel]
        refine hsum.congr_fun ?_
        intro n
        change a n * (𝓕 φ) (n:ℝ) =
          a n * (𝓕 (φ - ψ)) (n:ℝ) + a n * (𝓕 ψ) (n:ℝ)
        rw [hF]
        exact mul_add (a n) ((𝓕 (φ - ψ)) (n:ℝ)) ((𝓕 ψ) (n:ℝ))
  intro φ hc hs
  have hcover : tsupport φ ⊆ ⋃ i, U i := by
    intro x hx
    let i : Set.Ioo l r := ⟨x, hs hx⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change x ∈ Metric.ball x (ε i / 2 / 2)
    exact Metric.mem_ball_self (half_pos (half_pos (hε i)))
  obtain ⟨s, hsub⟩ :=
    hc.isCompact.elim_finite_subcover U hopen hcover
  exact hfinite s φ hc hsub

end Line
end FourierGaps
