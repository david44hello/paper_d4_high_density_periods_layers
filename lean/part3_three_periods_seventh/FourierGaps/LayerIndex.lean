-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Adapted
public import FourierGaps.FirstColumn
public import FourierGaps.Orientation
public import FourierGaps.ShadowMetric

/-!
# Index in an adapted reciprocal frame
Version 1.00. All areas of pairs of labels in one layer are integral multiples of its area.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

variable {X : Config} {u : ℝ} {D : Stack X u} {P : Progression D} {x y z w : E4}

open Progression

theorem InitialLabel.basis (h : InitialLabel P x) (n : ℤ) :
    ∃ y z, P.based n x y z := by
  obtain ⟨hc,_,he,_⟩ := reciprocal_frame (D.normal (P.e n))
  change Set.range _ = P.labels n at he
  exact first_column hc.2.1 (he.symm ▸ h.coherent.1 n) (he.symm ▸ h.shortest n)

variable {n : ℤ}

theorem Progression.based.area (hb : P.based n x y z) :
    |orient D.v x y z| = 1/(2*u) :=
  (orient_abs hb.normal).trans hb.volume

theorem Progression.based.gram (hb : P.based n x y z) :
    (1/(2*u))^2 = ‖x‖ ^ 2 *
      (‖shadow x y‖ ^ 2 * ‖shadow x z‖ ^ 2 - ⟪shadow x y,shadow x z⟫_ℝ ^ 2) := by
  rw [← hb.area,sq_abs]
  exact orient_sq D.unit (hb.normal.2.1.ne_zero 0) hb.left.1 hb.mid.1 hb.right.1

theorem orient_lin (v x y z w : E4) (a b c : ℤ) :
    orient v x w ((a:ℝ) • x + (b:ℝ) • y + (c:ℝ) • z) =
      (b:ℝ)*orient v x w y + (c:ℝ)*orient v x w z := by
  rw [orient_add,orient_add,orient_smul,orient_smul,orient_smul,orient_x,mul_zero,zero_add]

theorem InitialLabel.integral (h : InitialLabel P x)
    (hy : y ∈ P.labels n) (hz : z ∈ P.labels n) :
    ∃ k : ℤ, orient D.v x y z = (k:ℝ) * (1/(2*u)) := by
  obtain ⟨p,q,hb⟩ := h.basis n
  obtain ⟨a,b,c,rfl⟩ := hb.coords hy
  obtain ⟨d,e,f,rfl⟩ := hb.coords hz
  have he : orient D.v x ((a:ℝ) • x + (b:ℝ) • p + (c:ℝ) • q)
      ((d:ℝ) • x + (e:ℝ) • p + (f:ℝ) • q) = ((b*f-c*e : ℤ):ℝ) * orient D.v x p q := by
    rw [orient_lin,orient_swap D.v x _ p,orient_swap D.v x _ q,orient_lin,orient_lin,
      orient_self,orient_self,orient_swap D.v x q p]
    push_cast
    ring
  rw [he,← hb.area]
  rcases le_total 0 (orient D.v x p q) with hp|hp
  · exact ⟨b*f-c*e, by rw [abs_of_nonneg hp]⟩
  · exact ⟨-(b*f-c*e), by rw [Int.cast_neg,abs_of_nonpos hp,neg_mul_neg]⟩

theorem Progression.based.replace (hb : P.based n x y z) (hw : w ∈ P.labels n)
    (he : orient D.v x y w = orient D.v x y z) :
    P.based n x y w := by
  obtain ⟨a,b,c,rfl⟩ := hb.coords hw
  rw [orient_lin,orient_self,mul_zero,zero_add] at he
  have hp := LayerFrame.covol_pos hb.normal.2.1
  rw [← orient_abs hb.normal] at hp
  have hc : (c:ℝ) = 1 := mul_right_cancel₀ (abs_pos.mp hp) (he.trans (one_mul _).symm)
  rw [hc,one_smul,add_comm,add_comm ((a:ℝ) • x),← add_assoc]
  exact hb.shear b a

end FourierGaps
