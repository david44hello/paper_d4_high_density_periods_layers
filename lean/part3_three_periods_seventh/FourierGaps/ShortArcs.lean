-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.BandGrowth
public import FourierGaps.CardinalWindow
public import FourierGaps.WideArc
public import FourierGaps.SamplingUnique
public import FourierGaps.UnitPhase

/-!
# Intersection, persistence and pure phases
Version 1.00. Interpolate with a little extra room in frequency. The same
sampling uniqueness principle applies to both products and the cubic test.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open Filter FourierTransform
open scoped Topology SchwartzMap Classical

variable {a b : SeqC} {d e r : ℝ}

theorem Arc.interpolate (h : Arc d a) (hd : 0 ≤ d) (hr : d < r) (hs : r < 1/2) :
    ∃ F, Growth r F ∧ ∀ n : ℤ, F n = a n := by
  obtain ⟨φ,ψ,hφ,hc,hψ,hw⟩ := arc_window hd hr hs
  exact ⟨Line.interpolate φ a, interpolate_growth (hd.trans_lt hr) hφ h.1,
    arc_samples h hc hψ (window_cardinal hs hφ hw)⟩

theorem Arc.intersection (ha : Arc d a) (hb : Arc e b) (hs : d+e < 1/2)
    (ha' : ∃ m, a m ≠ 0) (hb' : ∃ n, b n ≠ 0) : ∃ k, a k ≠ 0 ∧ b k ≠ 0 := by
  have hd := arc_nonnegative ha ha'
  have he := arc_nonnegative hb hb'
  let ε := (1/2 - (d+e))/3
  have hp : 0 < ε := by unfold ε; linarith only [hs]
  have ht : (d+ε)+(e+ε) < 1/2 := by unfold ε; linarith only [hs]
  obtain ⟨F,hF,hf⟩ := ha.interpolate hd (lt_add_of_pos_right _ hp)
    (by linarith only [ht,he,hp])
  obtain ⟨G,hG,hg⟩ := hb.interpolate he (lt_add_of_pos_right _ hp)
    (by linarith only [ht,hd,hp])
  obtain ⟨m,hm⟩ := ha'
  obtain ⟨n,hn⟩ := hb'
  obtain ⟨k,hk,hk'⟩ := product_persistence ht hF hG (x := (m:ℂ)) (y := (n:ℂ))
    (by rwa [hf]) (by rwa [hg])
  exact ⟨k, by rwa [← hf], by rwa [← hg]⟩

theorem Arc.character (h : Arc d a) (hd : d < 1/4) (ha : ∀ n, ‖a n‖ = 1) :
    pure a := by
  have hd' := arc_nonnegative h ⟨0, norm_ne_zero_iff.mp (by rw [ha]; norm_num)⟩
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  obtain ⟨F,hf,he⟩ := h.interpolate hd' hr (by linarith only [hr'])
  have hh := unit_samples (hd'.trans hr.le) hr' hf (fun n => by rw [he,ha])
  obtain ⟨t,ht⟩ := phase_log (hd'.trans hr.le) hf hh
  have h0 := he 0
  rw [Int.cast_zero] at h0
  exact ⟨t, fun n => by rw [← he n,ht,h0]⟩

theorem Arc.no_holes (h : Arc d a) (hd : d < 1/6)
    (ha : ∀ n, ‖a n‖ = 0 ∨ ‖a n‖ = 1) (hne : ∃ n, a n ≠ 0) :
    ∀ n, ‖a n‖ = 1 := by
  have hd' := arc_nonnegative h hne
  obtain ⟨r,hr,hr'⟩ := exists_between hd
  obtain ⟨F,hf,he⟩ := h.interpolate hd' hr (by linarith only [hr'])
  obtain ⟨m,hm⟩ := hne
  have hh := cubic_samples (hd'.trans hr.le) hr' hf (fun n => by rw [he]; exact ha n)
    (x := (m:ℂ)) (by rwa [he])
  intro n
  refine (ha n).resolve_left ?_
  intro hz
  have hw := hh n
  rw [mirror_sample,he,hz] at hw
  norm_num at hw

end FourierGaps.Line
