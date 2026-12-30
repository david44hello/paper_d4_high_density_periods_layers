-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Families
public import Layers.MarkTests
public import Layers.LossTests
public import Layers.Sector

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open MeasureTheory MarkTests
open scoped ENNReal Matrix

/-- Scalar sampling on a constant-weight selection in Z II. One common
subsequence is taken for the finite family of bounded scalar marks.
The coefficient functions here carry no matrix hypotheses. -/
abbrev ScalarSpace := Lp ℂ 2 (volume : Measure E2)

def ZScalarLimits : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ {P : Type} (e : P ↪ D.Layer) (u : ℝ), Nonempty P →
    (∀ j, area2 (D.basis (e j)) / 2 = u) →
    ∀ m : Kind → Marks.Signs → Fin 2 → Fin 2 → P → ℂ,
      (∀ a b i j q, ‖m a b i j q‖ ≤ 2) →
      ∃ (S : ScalarSampling (D.transverse ∘ e) u ScalarSpace) (w : Sections S),
        ∀ a b i j, Nonempty (ScalarLimit w (m a b i j))

/-- Equal disk areas as in Y, II (5) and its rescaling to radius 1/5. -/
def EqualDisks : Prop :=
  (∀ ξ : E2, lens (1/2) (1/2) ξ = labelLens ‖ξ‖) ∧
  (∀ ξ : E2, lens 0.20 0.20 ξ = Endpoint.squareOverlap ‖ξ‖)

namespace MarkTests
variable {P : Type} {pos : P → E2} {x y z p u : ℝ} {M : MarkSystem pos x y z p}

theorem entry_le_two (M : MarkSystem pos x y z p) (a : Kind) (b : Marks.Signs)
    (i j : Fin 2) (q : P) : ‖coeff M a b q i j‖ ≤ 2 := by
  have hu {A : Marks.Mat} (h : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
      ‖A i j‖ ≤ 2 := (entry_norm_bound_of_unitary h i j).trans (by norm_num)
  cases a with
  | ordinary => exact hu (unitary Marks.Mat).one_mem
  | ideal a => exact hu (ideal_unit M a b q)
  | product a => exact hu (product_unit M a b q)
  | error a =>
    change ‖product M a b q i j - ideal M a b q i j‖ ≤ 2
    exact (norm_sub_le _ _).trans ((add_le_add
      (entry_norm_bound_of_unitary (product_unit M a b q) i j)
      (entry_norm_bound_of_unitary (ideal_unit M a b q) i j)).trans (by norm_num))

theorem observations
    (T : MarkTests u (√(1-x)) (√(1-y)) (√(max 0 (1-z))) p)
    (hY : LossTests.YMovingCenter) (heq : EqualDisks) (S : Shape u x y z) :
    Observations u x y z p := by
  constructor
  · exact LossTests.gainTests hY T.loss_nonneg (T.half .U) (T.gap .U)
      (T.productHalf .V) (T.innerBound .V) (T.productHalf .W) (T.innerBound .W)
      T.ordinary T.single T.second T.third
  intro hys hzs
  have htrace : π / 2 - u ≤ ∫ ξ, labelLens ‖ξ‖ ∂T.η (.ideal .U) := by
    have h := T.single (s := 1/2) (by norm_num) le_rfl
    simp only [integralLens,heq.1] at h
    linarith only [h]
  have hu : 0 < u := lt_of_lt_of_le (by positivity) S.large
  obtain ⟨he₀,he₁,_,hsum,_⟩ := Endpoint.square_of_gain S.half S.xy hys hzs S.acute.le
    hu S.cap S.det rfl (S.single (by linarith [S.xy]))
  obtain ⟨hk,hkh,_⟩ := Endpoint.sector_heights S.half.le S.xy he₀.le he₁ hsum
  have hthree := T.square_trace S.cap (hk.le.trans hkh) hk.le
  simp only [integralLens,heq.2] at hthree
  let e := √(max 0 (1-z))
  have he : e ≤ 1/2 := sqrt_le_iff.mpr ⟨by norm_num,max_le (by norm_num) (by linarith)⟩
  have hinner : T.η (.product .W) (disk e) ≤ ENNReal.ofReal p := by
    have hh := T.central .W
    change T.η (.product .W) (disk (min e (1/2))) ≤ _ at hh
    rwa [min_eq_left he] at hh
  have eqDisk (r : ℝ) : {a : E2 | ‖a‖ < r} = disk r := by ext; simp [disk]
  refine ⟨T.η (.product .W),?_,?_,sector_annulus S hys hzs rfl
    (T.gap .U) (T.half .U) htrace T.sector,hthree⟩
  · let := T.locallyFinite (.product .W)
    rw [eqDisk]
    exact measure_ball_lt_top.ne
  · rw [eqDisk,measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hinner).trans_eq
      (ENNReal.toReal_ofReal T.loss_nonneg)

end MarkTests

theorem sampling_step (hZ : ZScalarLimits) (hY : LossTests.YMovingCenter)
    (heq : EqualDisks) : SamplingStep := by
  intro X hX D ha i _ _ x y z p S _ _ M
  let e : Chosen D i ↪ D.Layer := ⟨Subtype.val,Subtype.val_injective⟩
  let q : Chosen D i := ⟨i,Congruent.refl _⟩
  obtain ⟨A,w,hw⟩ := hZ hX D ha e (area2 (D.basis i)/2) ⟨q⟩
    (fun j => congrArg (· / 2) j.property.area_eq.symm)
    (fun a b r s j => coeff M a b j r s) (entry_le_two M)
  let data : Data M (area2 (D.basis i)/2) ScalarSpace :=
    ⟨A,w,fun a b r s => Classical.choice (hw a b r s)⟩
  exact data.tests.observations hY heq S

end Layers
