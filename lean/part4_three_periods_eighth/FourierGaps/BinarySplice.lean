-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalFrame

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Classical Matrix

private theorem splice_cycle (v x y z : E4) :
    orient v x y z = orient v z x y := by
  have he : (![v,x,y,z] : Basis4) =
      ![v,z,y,x] ∘ Equiv.swap (1 : Fin 4) 3 := by
    funext i
    fin_cases i <;> rfl
  have hs : ((Equiv.Perm.sign (Equiv.swap (1 : Fin 4) 3) : ℤ) : ℝ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
    norm_num
  rw [orient_swap v z x y]
  unfold orient
  rw [he]
  change ((latticeMatrix ![v,z,y,x]).submatrix id (Equiv.swap 1 3)).det = _
  rw [Matrix.det_permute' (Equiv.swap (1 : Fin 4) 3) (latticeMatrix ![v,z,y,x]),
    hs, neg_one_mul]

private theorem splice_change (v x y w : E4) (a b c d : ℝ) :
    orient v (a • x + b • y) (c • x + d • y) w =
      (a*d-b*c) * orient v x y w := by
  rw [splice_cycle v (a • x + b • y) (c • x + d • y) w,
    splice_cycle v x y w, orient_add, orient_smul, orient_smul,
    orient_swap v w (a • x + b • y) x,
    orient_swap v w (a • x + b • y) y]
  simp only [orient_add, orient_smul, orient_self, orient_swap v w y x]
  ring

private theorem splice_generators {p q x y : E4}
    (h : binaryPlane p q = binaryPlane x y) :
    p ∈ binaryPlane x y ∧ q ∈ binaryPlane x y := by
  rw [← h]
  exact ⟨⟨1,0,by simp⟩, ⟨0,1,by simp⟩⟩

private theorem splice_multiple (v w : E4) {p q x y : E4}
    (h : binaryPlane p q = binaryPlane x y) :
    ∃ k : ℤ, orient v p q w = (k:ℝ) * orient v x y w := by
  obtain ⟨hp,hq⟩ := splice_generators h
  obtain ⟨a,b,ha⟩ := hp
  obtain ⟨c,d,hb⟩ := hq
  refine ⟨a*d-b*c,?_⟩
  rw [ha, hb, splice_change, Int.cast_sub, Int.cast_mul, Int.cast_mul]

private theorem splice_abs_orient (v w : E4) {p q x y : E4}
    (h : binaryPlane p q = binaryPlane x y) :
    |orient v p q w| = |orient v x y w| := by
  obtain ⟨i,hi⟩ := splice_multiple v w h
  obtain ⟨j,hj⟩ := splice_multiple v w h.symm
  by_cases hz : orient v x y w = 0
  · rw [hi, hz, mul_zero]
  have hij : j*i = 1 := by
    have he : (j:ℝ) * (i:ℝ) = 1 := by
      apply mul_right_cancel₀ hz
      rw [mul_assoc, ← hi, ← hj, one_mul]
    exact_mod_cast he
  let u : ℤˣ := ⟨i,j,(mul_comm i j).trans hij,hij⟩
  have hu : |((u : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or u with hu | hu <;> simp [hu]
  change |(i:ℝ)| = 1 at hu
  rw [hi, abs_mul, hu, one_mul]

private theorem splice_independent (v p q w : E4)
    (hd : orient v p q w ≠ 0) :
    LinearIndependent ℝ ![p,q,w] := by
  let b : Basis4 := ![v,p,q,w]
  change (latticeMatrix b).det ≠ 0 at hd
  have hb : LinearIndependent ℝ b := by
    let T : E4 ≃L[ℝ] E4 := latticeMatrixEquiv (latticeMatrix b) hd.isUnit
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have hz : WithLp.toLp 2 a = (0 : E4) := by
      apply T.injective
      rw [map_zero]
      change (latticeMatrix b).toEuclideanLin (WithLp.toLp 2 a) = 0
      rw [latticeMatrix_apply b (WithLp.toLp 2 a)]
      exact ha
    exact congrArg (fun r : E4 => r i) hz
  have ht : fullTail b = ![p,q,w] := by
    funext i
    fin_cases i <;> rfl
  rw [← ht]
  exact hb.comp (fun i : Fin 3 => i.succ) (by
    intro i j hij
    simpa using hij)

private theorem splice_exclusion {x y z : E4}
    (hi : LinearIndependent ℝ ![x,y,z]) :
    x ∉ binaryPlane (x+y) (x-y) := by
  rintro ⟨a,b,hab⟩
  have he : ((a:ℝ)+(b:ℝ)-1) • x + ((a:ℝ)-(b:ℝ)) • y = 0 := by
    calc
      _ = (a:ℝ) • (x+y) + (b:ℝ) • (x-y) - x := by
        simp only [sub_smul, add_smul, one_smul, smul_add, smul_sub]
        abel
      _ = 0 := sub_eq_zero.mpr hab.symm
  let t : Fin 3 → ℝ := ![(a:ℝ)+(b:ℝ)-1,(a:ℝ)-(b:ℝ),0]
  have ht : ∑ i : Fin 3, t i • ![x,y,z] i = 0 := by
    simpa [t, Fin.sum_univ_three] using he
  have h₀ : (a:ℝ)+(b:ℝ)-1 = 0 :=
    Fintype.linearIndependent_iff.mp hi t ht 0
  have h₁ : (a:ℝ)-(b:ℝ) = 0 :=
    Fintype.linearIndependent_iff.mp hi t ht 1
  have hs : a+b = 1 := by exact_mod_cast (sub_eq_zero.mp h₀)
  have hd : a = b := by exact_mod_cast (sub_eq_zero.mp h₁)
  omega

theorem splice_frame {v x y p q z : E4} (hn : NormalFrame v ![x,y,z])
    (h : binaryPlane p q = binaryPlane (x+y) (x-y)) :
    (NormalFrame v ![p,q,z] ∧ covol ![p,q,z] = 2*covol ![x,y,z]) ∧
    (NormalFrame v ![p,q,z+x] ∧ covol ![p,q,z+x] = 2*covol ![x,y,z]) ∧
    x ∉ binaryPlane p q := by
  have hx : ⟪v,x⟫_ℝ = 0 := hn.2.2 0
  have hy : ⟪v,y⟫_ℝ = 0 := hn.2.2 1
  have hz : ⟪v,z⟫_ℝ = 0 := hn.2.2 2
  obtain ⟨hp,hq⟩ := splice_generators h
  have horth (r : E4) (hr : r ∈ binaryPlane (x+y) (x-y)) :
      ⟪v,r⟫_ℝ = 0 := by
    obtain ⟨a,b,rfl⟩ := hr
    simp [inner_add_right, inner_sub_right, real_inner_smul_right, hx, hy]
  have hdouble (w : E4) :
      orient v (x+y) (x-y) w = -2 * orient v x y w := by
    have he := splice_change v x y w 1 1 1 (-1)
    rw [one_smul, one_smul, neg_one_smul, ← sub_eq_add_neg,
      show (1:ℝ)*(-1)-1*1 = -2 by norm_num] at he
    exact he
  have hframe (w : E4) (hw : ⟪v,w⟫_ℝ = 0)
      (he : orient v x y w = orient v x y z) :
      NormalFrame v ![p,q,w] ∧ covol ![p,q,w] = 2*covol ![x,y,z] := by
    have hd : |orient v p q w| = 2*covol ![x,y,z] := by
      rw [splice_abs_orient v w h, hdouble w, he, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0:ℝ) < 2), orient_abs hn]
    have hd0 : orient v p q w ≠ 0 := by
      apply abs_pos.mp
      rw [hd]
      exact mul_pos (by norm_num) (LayerFrame.covol_pos hn.2.1)
    have hf : NormalFrame v ![p,q,w] := by
      refine ⟨hn.1, splice_independent v p q w hd0, fun i => ?_⟩
      fin_cases i
      · exact horth p hp
      · exact horth q hq
      · exact hw
    exact ⟨hf,(orient_abs hf).symm.trans hd⟩
  refine ⟨hframe z hz rfl, hframe (z+x) ?_ ?_, ?_⟩
  · rw [inner_add_right, hz, hx, add_zero]
  · rw [orient_add, orient_x, add_zero]
  · rw [h]
    exact splice_exclusion hn.2.1

end FourierGaps
