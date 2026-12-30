-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalDirection
public import FourierGaps.Density
public import FourierGaps.Frame
public import FourierGaps.Grid
public import FourierGaps.Rectangular

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped InnerProductSpace Matrix

/- Section 1. Arbitrary real shears and independent horizontal translations
of the unit cubic lattice at heights twice the integers. -/

/-- Shear the first coordinate by a real multiple of the second. -/
def shearFrame (a : ℝ) : Frame :=
  ![WithLp.toLp 2 ![1, 0, 0, 0],
    WithLp.toLp 2 ![a, 1, 0, 0],
    WithLp.toLp 2 ![0, 0, 1, 0]]

theorem shearFrame_covol (a : ℝ) : covol (shearFrame a) = 1 := by
  have hd : (Matrix.of fun i j : Fin 3 =>
      ⟪shearFrame a i, shearFrame a j⟫_ℝ).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [shearFrame, PiLp.inner_apply, Fin.sum_univ_four]
  rw [covol, hd, Real.sqrt_one]

theorem shearFrame_independent (a : ℝ) :
    LinearIndependent ℝ (shearFrame a) := by
  apply LayerFrame.independent
  rw [shearFrame_covol]
  exact zero_lt_one

private theorem shearFrame_span_le (a b : ℝ) :
    Submodule.span ℝ (Set.range (shearFrame a)) ≤
      Submodule.span ℝ (Set.range (shearFrame b)) := by
  let S := Submodule.span ℝ (Set.range (shearFrame b))
  have h (i : Fin 3) : shearFrame b i ∈ S :=
    Submodule.subset_span ⟨i, rfl⟩
  have he : shearFrame a 1 = shearFrame b 1 + (a - b) • shearFrame b 0 := by
    ext k
    fin_cases k <;> simp [shearFrame]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h 0
  · change shearFrame a 1 ∈ S
    rw [he]
    exact S.add_mem (h 1) (S.smul_mem (a - b) (h 0))
  · exact h 2

theorem shearFrame_span (a b : ℝ) :
    Submodule.span ℝ (Set.range (shearFrame a)) =
      Submodule.span ℝ (Set.range (shearFrame b)) :=
  le_antisymm (shearFrame_span_le a b) (shearFrame_span_le b a)

/-- The occurrence indexed by the layer number and three integer coordinates. -/
def shearPoint (f : ℤ → ℝ) (s : ℤ → Fin 3 → ℝ)
    (p : ℤ × (Fin 3 → ℤ)) : E4 :=
  WithLp.toLp 2 ![
    (p.2 0 : ℝ) + (s p.1 0 + f p.1 * (p.2 1 : ℝ)),
    (p.2 1 : ℝ) + s p.1 1,
    (p.2 2 : ℝ) + s p.1 2,
    2 * (p.1 : ℝ)]

/-- Integer translations of the rows and of the two transverse coordinates
give a bijection of the occurrence labels. -/
private def shearRowEquiv (a : ℤ → ℤ → ℤ) (b c : ℤ → ℤ) :
    (ℤ × (Fin 3 → ℤ)) ≃ (Fin 4 → ℤ) where
  toFun p := ![p.2 0 + a p.1 (p.2 1), p.2 1 + b p.1,
    p.2 2 + c p.1, p.1]
  invFun z := (z 3, ![z 0 - a (z 3) (z 1 - b (z 3)),
    z 1 - b (z 3), z 2 - c (z 3)])
  left_inv := by
    rintro ⟨n, m⟩
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro z
    funext i
    fin_cases i <;> simp

/-- Rounding the horizontal translation on each row matches the stack
to the rectangular lattice of cell volume two. The displacement bound
is independent of all the shear parameters and translations. -/
private theorem shearPoint_matching (f : ℤ → ℝ) (s : ℤ → Fin 3 → ℝ) :
    ∃ Y : Config, Y.HalfDensity ∧
      ∃ e : (ℤ × (Fin 3 → ℤ)) ≃ Y.Site,
        ∀ p, dist (Y.pos (e p)) (shearPoint f s p) ≤ 2 := by
  let L : Fin 4 → ℝ := ![1, 1, 1, 2]
  have hL (i : Fin 4) : 0 < L i := by
    fin_cases i <;> norm_num [L]
  have hprod : (∏ i, L i) = 2 * ((1 : ℕ) : ℝ) := by
    norm_num [Fin.prod_univ_four, L]
  obtain ⟨Y, P, e, hb, hp, hd⟩ :=
    rect_half_density L hL (fun _ : Fin 1 => (0 : E4))
      (by norm_num) hprod
  let k : (Fin 4 → ℤ) ≃ (Fin P.size × (Fin 4 → ℤ)) :=
    { toFun := fun z => (e 0, z)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i, z⟩
        obtain ⟨j, rfl⟩ := e.surjective i
        exact Prod.ext (congrArg e (Subsingleton.elim (0 : Fin 1) j)) rfl }
  let R := shearRowEquiv
    (fun n j => ⌊s n 0 + f n * (j : ℝ)⌋)
    (fun n => ⌊s n 1⌋)
    (fun n => ⌊s n 2⌋)
  refine ⟨Y, hd, R.trans (k.trans P.label), ?_⟩
  intro p
  change dist (Y.pos (P.label (e 0, R p))) (shearPoint f s p) ≤ 2
  rw [P.sites, hp, zero_add, hb, dist_comm, dist_eq_norm]
  let u : E4 := WithLp.toLp 2 ![
    s p.1 0 + f p.1 * (p.2 1 : ℝ), s p.1 1, s p.1 2, 0]
  have hcoord (m : ℤ) (x : ℝ) :
      (m : ℝ) + x - 1 * ((m + ⌊x⌋ : ℤ) : ℝ) = x - (⌊x⌋ : ℝ) := by
    rw [one_mul, Int.cast_add, add_sub_add_left_eq_sub]
  have he : shearPoint f s p - latticeShift (rectBasis L) (R p) =
      u - intVec (indexOf u) := by
    ext i
    simp only [PiLp.sub_apply, rect_shift]
    fin_cases i
    · exact hcoord (p.2 0) (s p.1 0 + f p.1 * (p.2 1 : ℝ))
    · exact hcoord (p.2 1) (s p.1 1)
    · exact hcoord (p.2 2) (s p.1 2)
    · change 2 * (p.1 : ℝ) - 2 * (p.1 : ℝ) =
        (0 : ℝ) - (⌊(0 : ℝ)⌋ : ℝ)
      simp
  rw [he]
  exact originCube_norm (grid_remainder u)

theorem shearPoint_finite (f : ℤ → ℝ) (s : ℤ → Fin 3 → ℝ) (r : ℝ) :
    {p | ‖shearPoint f s p‖ < r}.Finite := by
  obtain ⟨Y, _, e, he⟩ := shearPoint_matching f s
  refine ((Y.finite (r + 2)).image e.symm).subset ?_
  intro p hp
  refine ⟨e p, ?_, e.symm_apply_apply p⟩
  change ‖shearPoint f s p‖ < r at hp
  change ‖Y.pos (e p)‖ < r + 2
  have h := norm_sub_norm_le (Y.pos (e p)) (shearPoint f s p)
  rw [← dist_eq_norm] at h
  linarith only [hp, h, he p]

/-- A stack of independently sheared and translated unimodular layers
at heights `2 * n`. -/
def shearedGrid (f : ℤ → ℝ) (s : ℤ → Fin 3 → ℝ) : Config where
  Site := ℤ × (Fin 3 → ℤ)
  pos := shearPoint f s
  finite := shearPoint_finite f s

theorem shearedGrid_halfDensity (f : ℤ → ℝ) (s : ℤ → Fin 3 → ℝ) :
    (shearedGrid f s).HalfDensity := by
  obtain ⟨Y, hd, e, he⟩ := shearPoint_matching f s
  have h : Y.Displaced (shearedGrid f s) 2 := by
    refine ⟨e.symm, fun i => ?_⟩
    change dist (Y.pos i) (shearPoint f s (e.symm i)) ≤ 2
    simpa only [Equiv.apply_symm_apply] using he (e.symm i)
  exact h.halfDensity hd

theorem shearedGrid_layers (f : ℤ → ℝ) (s : ℤ → Fin 3 → ℝ) :
    Layers (shearedGrid f s) (1 / 2) := by
  let p (n : ℤ) : E4 :=
    WithLp.toLp 2 ![s n 0, s n 1, s n 2, 2 * (n : ℝ)]
  refine ⟨ℤ, p, fun n => shearFrame (f n),
    Equiv.refl (ℤ × (Fin 3 → ℤ)), ?_, ?_, ?_⟩
  · intro n
    refine ⟨shearFrame_independent (f n), ?_⟩
    rw [shearFrame_covol]
    norm_num
  · intro i j
    exact shearFrame_span (f i) (f j)
  · intro n m
    change shearPoint f s (n, m) = p n + shift (shearFrame (f n)) m
    ext i
    fin_cases i <;>
      simp [shearPoint, p, shift, shearFrame, Fin.sum_univ_three] <;> ring

/-- The shear example of Section 1, including the endpoint `U = 1 / 2`.
Neither the shears nor the horizontal translations require any bound. -/
theorem shearedGrid_mem_layerClass (f : ℤ → ℝ) (s : ℤ → Fin 3 → ℝ)
    (U : ℝ) (hU : 1 / 2 ≤ U) :
    shearedGrid f s ∈ layerClass U :=
  ⟨shearedGrid_halfDensity f s, 1 / 2, by norm_num, hU,
    shearedGrid_layers f s⟩

end FourierGaps
