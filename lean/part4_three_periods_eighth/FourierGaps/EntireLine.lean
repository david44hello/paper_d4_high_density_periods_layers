-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LineDisk
public import FourierGaps.LocalFormula
public import FourierGaps.LocalGlue
public import FourierGaps.FieldMirror
public import FourierGaps.RealPrimitive

/-!
# The entire function of the heights
Version 1.00. Construct the solution one disk at a time and retain
the zero multiplicity test. This construction works for arbitrary positive density.
-/
@[expose] public section
noncomputable section
namespace FourierGaps.Line
open MeasureTheory Filter FourierTransform
open scoped Topology SchwartzMap ComplexConjugate Classical

variable {I : Type} {p : I → ℝ} {ρ b : ℝ}

def field (W : Window) (p : I → ℝ) (z : ℂ) := ∑' i, W.K (z - p i)

theorem field_sum (W : Window) (ht : LineTB p) (z : ℂ) :
    Summable (fun i => W.K (z - p i)) := by
  obtain ⟨S,_,hs,_⟩ := disk_sum W ht 0 0 (‖z‖ + 1) (by positivity)
  have hz : z ∈ Metric.ball ((0:ℝ):ℂ) (‖z‖ + 1) := by simp [Metric.mem_ball]
  exact (finite_sum W p S z (hs z hz)).1

theorem entire_line (W : Window) (hw : W.c < b) (ht : LineTB p)
    (hg : heightGap p (fun _ => 1) ρ b) :
    ∃ f, Solution p (fun z => field W p z - Complex.I * Real.pi * ρ) f := by
  obtain ⟨x,hx⟩ := ht.nonatom
  apply glue_solution (x := x)
  intro R hr
  obtain ⟨S,hs,hreg,hd⟩ := disk_sum W ht ρ x R hr
  have hm (z) (hz : z ∈ Metric.ball (x:ℂ) R) :
      conj (logField W p ρ S (conj z)) = logField W p ρ S z := by
    apply logField_mirror W hw hg S z (hreg _ hz)
    apply hreg
    rw [Metric.mem_ball, Complex.dist_conj_comm, Complex.conj_ofReal]
    exact Metric.mem_ball.mp hz
  obtain ⟨G,hG,hder,hmir⟩ := mirror_primitive hr hd hm
  refine ⟨localF p S x G, local_formula S hx hs hG ?_ hmir⟩
  intro z hz
  have he := (finite_sum W p S z (hreg z hz)).2
  rw [field, he, add_sub_right_comm, add_sub_cancel_right]
  exact hder z hz

theorem Solution.nonzero {D f : ℂ → ℂ} (hf : Solution p D f)
    {z : ℂ} (hz : z ∈ upper) : f z ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := (hf.zeros z).mp h
  have : 0 < z.im := hz
  simp [hi] at this

theorem field_hol (W : Window) {f : ℂ → ℂ}
    (hf : Solution p (fun z => field W p z - Complex.I * Real.pi * ρ) f) :
    DifferentiableOn ℂ (field W p) upper := by
  refine ((hf.hol.deriv.differentiableOn.div hf.hol.differentiableOn
    (s := upper) (fun _ h => hf.nonzero h)).add_const (Complex.I * Real.pi * ρ)).congr ?_
  intro z hz
  change field W p z = deriv f z / f z + _
  rw [(hf.ode z hz).deriv, mul_div_cancel_right₀ _ (hf.nonzero hz), sub_add_cancel]

end FourierGaps.Line
