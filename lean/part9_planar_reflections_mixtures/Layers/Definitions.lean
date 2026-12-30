-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Foundation
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


@[refl] theorem Congruent.refl (b : Frame2) : Congruent b b :=
  ⟨LinearIsometryEquiv.refl ℝ E2, by simp⟩

@[symm] theorem Congruent.symm {b c : Frame2} (h : Congruent b c) : Congruent c b := by
  obtain ⟨R, h⟩ := h
  refine ⟨R.symm, ?_⟩
  rw [h, Set.image_image]
  simp

theorem Congruent.trans {a b c : Frame2} (h : Congruent a b) (k : Congruent b c) :
    Congruent a c := by
  obtain ⟨R,h⟩ := h
  obtain ⟨S,k⟩ := k
  exact ⟨R.trans S, by rw [k,h,Set.image_image]; rfl⟩

variable {X : Config}

def Separate (D : PlanarLayerDecomp X) : Prop :=
  ∀ i j x, HasSq (D.basis i) x → HasSq (D.basis j) x →
    1 / 2 < x → x < 1 → Congruent (D.basis i) (D.basis j)

def SelectedRigidity : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ∀ i, √3 ≤ area2 (D.basis i) → Exclusive D i → X.Rigid

def MixedRigidity : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    (∀ i, Criterion (D.basis i)) → X.Rigid

end Layers
