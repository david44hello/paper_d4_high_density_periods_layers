-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LayerGap

/-!
# The spectral data for both classification problems
Version 1.00. The zero horizontal frequency gives the counting measure of
heights. Other frequencies give the weighted measures, including absent labels.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

structure Stack (X : Config) (u : ℝ) where
  I : Type
  p : I → E4
  b : I → Frame
  e : I × (Fin 3 → ℤ) ≃ X.Site
  v : E4
  unit : ‖v‖ = 1
  normal : ∀ i, NormalFrame v (b i)
  vol : ∀ i, covol (b i) = 2 * u
  bound : ∃ M : ℝ, 0 < M ∧ ∀ i, ‖b i‖ ≤ M
  pos : ∀ i n, X.pos (e (i,n)) = p i + shift (b i) n

namespace Stack
variable {X : Config} {u : ℝ}

theorem varying (hu : 0 < u) (hl : Layers X u) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    Nonempty (Stack X u) := by
  obtain ⟨I,p,b,e,v,M,hv,hM,hn,hc,hb,he⟩ := bounded_layers hu hl ht (gap_site hg)
  exact ⟨I,p,b,e,v,hv,hn,hc,⟨M,hM,hb⟩,he⟩

theorem fixed (hl : ThreePeriods X u) :
    ∃ D : Stack X u, ∃ b : Frame, ∀ i, D.b i = b := by
  obtain ⟨I,p,b,e,hi,hc,he⟩ := hl
  obtain ⟨v,hv,hs⟩ := frame_normal hi
  have hn : NormalFrame v b := by
    refine ⟨hv,hi,fun i => ?_⟩
    exact (Set.ext_iff.mp hs (b i)).mp (Submodule.subset_span (Set.mem_range_self i))
  exact ⟨⟨I,p,fun _ => b,e,v,hv,fun _ => hn,fun _ => hc,⟨‖b‖+1,by positivity,
    fun _ => le_add_of_nonneg_right zero_le_one⟩,he⟩,b,fun _ => rfl⟩

variable (D : Stack X u)

def height (i : D.I) := ⟪D.v,D.p i⟫_ℝ

def mode (y : E4) (i : D.I) := modeAt D.v (D.b i) (D.p i) y

theorem bounded (ht : X.TranslationBounded) : LineTB D.height := by
  obtain ⟨_,_,h⟩ := D.bound
  exact heights_tb D.e D.pos ht D.normal h

theorem gap (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    {y : E4} (hy : ⟪D.v,y⟫_ℝ = 0) {r : ℝ} (hr : 0 < r) (hry : ‖y‖ ^ 2 + r ^ 2 = 1) :
    heightGap D.height (D.mode y) (if y = 0 then u else 0) r := by
  obtain ⟨_,hm,h⟩ := D.bound
  exact layer_gap hu D.unit hm D.normal D.vol h D.e D.pos ht hg hy hr hry

theorem unweighted (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap) :
    heightGap D.height (fun _ => 1) u 1 := by
  have h := D.gap hu ht hg (y := 0) (by simp) one_pos (by simp)
  have hm : D.mode 0 = fun _ => 1 := by
    funext i
    have hz : (0:E4) ∈ spectrum3 D.v (D.b i) :=
      ⟨by simp, fun _ => ⟨0,by simp⟩⟩
    simp [mode,modeAt,hz,phase4]
  rwa [hm, ite_eq_left rfl] at h

theorem weighted (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    {y : E4} (hy : ⟪D.v,y⟫_ℝ = 0) (hy0 : y ≠ 0) (h : ‖y‖ < 1) :
    heightGap D.height (D.mode y) 0 (Real.sqrt (1 - ‖y‖^2)) := by
  have hp : 0 < 1 - ‖y‖ ^ 2 := by nlinarith only [h,norm_nonneg y]
  have he := D.gap hu ht hg hy (Real.sqrt_pos.mpr hp)
    (by rw [Real.sq_sqrt hp.le]; ring)
  rwa [ite_eq_right hy0] at he

end Stack
end FourierGaps
