-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Scalene
public import Layers.Symmetry
public import Layers.Compactness
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open Integer InnerProductGeometry

/-- The intermediate conclusion of the two matrix sampling comparisons and
the square sector test for marks on a single exclusive class. -/
def SamplingStep : Prop :=
  ∀ {X : Config}, Exact X → ∀ (D : PlanarLayerDecomp X), Areas D 2 →
    ∀ i, √3 ≤ area2 (D.basis i) → Exclusive D i →
    ∀ x y z p : ℝ, Shape (area2 (D.basis i)/2) x y z → x < y → y < z →
    MarkSystem (samePositions D i) x y z p → Observations (area2 (D.basis i)/2) x y z p

theorem scalene_false (hH : Horizontal) (hM : SamplingStep)
    (hA : YAngleBound) (hD : YDiskBound) (hP : YPairBound)
    (hY : YDerivatives) (ok : Integer.check = true)
    {X : Config} (hX : Exact X) {D : PlanarLayerDecomp X} (ha : Areas D 2)
    {i : D.Layer} (hi : √3 ≤ area2 (D.basis i)) (he : Exclusive D i)
    (R : ReducedBasis2 (DualLattice2 (D.basis i)))
    (S : Shape (area2 (D.basis i)/2) (‖R.v‖^2) (‖R.w‖^2) (‖R.v-R.w‖^2))
    (hxy : ‖R.v‖ ^ 2 < ‖R.w‖ ^ 2) (hyz : ‖R.w‖ ^ 2 < ‖R.v - R.w‖ ^ 2) :
    False := by
  have hu : 0 < area2 (D.basis i)/2 := lt_of_lt_of_le (by positivity) S.large
  have T := triangle_data R.v R.w hu S.half hxy hyz S.acute S.dx S.product
  obtain ⟨d₀,c₀⟩ := exists_cornerData T.range₀.1 T.range₀.2
  obtain ⟨d₁,c₁⟩ := exists_cornerData T.range₁.1 T.range₁.2
  obtain ⟨d₂,c₂⟩ := exists_cornerData T.range₂.1 T.range₂.2
  apply scalene_contradiction hA hD hP hY ok S (hxy.trans hyz) T c₀ c₁ c₂
  have hv := norm_pos_iff.mp R.v_pos
  have hw : R.w ≠ 0 := by intro h; simp [h] at hxy; nlinarith
  have hvw : R.v ≠ R.w := by intro h; rw [h] at hxy; exact lt_irrefl _ hxy
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < π/2 by positivity)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))] with ε hε hε'
  obtain ⟨F,hF⟩ := Marks.exists_frames hv hw hvw (c₀.approx ε hε)
    (c₁.approx ε hε) (c₂.approx ε hε)
    (by linarith [c₀.eighth,pi_pos]) (by linarith [c₁.eighth,pi_pos])
    (by linarith [c₂.eighth,pi_pos])
  obtain ⟨M⟩ := marks_selected hH hX ha he R S.half hxy hyz
    (by linarith [S.yCap]) F _ hF
  exact hM hX D ha i hi he _ _ _ _ S hxy hyz M

/-- Branches where exactly two reduced squared lengths agree. -/
def RepeatedStep (shorter : Bool) : Prop :=
  ∀ {X : Config}, Exact X → ∀ (D : PlanarLayerDecomp X), Areas D 2 → ¬Short D →
    ∀ i, √3 ≤ area2 (D.basis i) → Exclusive D i →
    ∀ R : ReducedBasis2 (DualLattice2 (D.basis i)),
    area2 ![R.v,R.w] = (area2 (D.basis i))⁻¹ →
    let x := ‖R.v‖^2
    let y := ‖R.w‖^2
    let z := ‖R.v - R.w‖^2
    Shape (area2 (D.basis i)/2) x y z →
    (if shorter then x = y ∧ y < z else x < y ∧ y = z) → X.Rigid

theorem selected_of_steps (hs : ShortRigidity) (hi : TypeRigidity)
    (hl : LabelEstimate) (hh : Horizontal) (hm : SamplingStep)
    (hr : RepeatedStep true) (ht : RepeatedStep false)
    (hA : YAngleBound) (hD : YDiskBound) (hP : YPairBound)
    (hY : YDerivatives) (ok : Integer.check = true) : SelectedRigidity := by
  intro X hX D ha i hu he
  by_cases h : Short D
  · exact hs hX D ha h
  obtain ⟨R,hR⟩ := exists_reduced_dual _ (D.indep i)
  have S := selected_shape hl hX ha h hu he R hR
  rcases S.xy.eq_or_lt with hxy|hxy <;> rcases S.yz.eq_or_lt with hyz|hyz
  · exact hi hX D ha i hu (he.isolatedType_of_equilateral R S.half hxy hyz)
  · exact hr hX D ha h i hu he R hR S (by simp only [↓reduceIte]; exact ⟨hxy,hyz⟩)
  · exact ht hX D ha h i hu he R hR S (by simp only [Bool.false_eq_true,↓reduceIte]; exact ⟨hxy,hyz⟩)
  · exact (scalene_false hh hm hA hD hP hY ok hX ha hu he R S hxy hyz).elim

end Layers
