-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Atlas

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality
open scoped Classical

theorem periodic_atlas {X : Config} (P : Presentation X) (hd : X.HalfDensity)
    {θ : ℝ} (hθ : 0 < θ) (hs : θ ≤ 1 / 1000000000) :
    ∃ A : Atlas X θ, A.Periodic P := by
  have hs' : θ ≤ 1 / 10000000 := hs.trans (by norm_num)
  let base (i : Fin P.size) : E4 ≃ₗᵢ[ℝ] E4 :=
    if hi : X.Clear θ 5 (P.label (i, 0)) then
      (Classical.choice (hi.star hθ hs')).frame
    else
      LinearIsometryEquiv.refl ℝ E4
  have base_fits (i : Fin P.size) (hi : X.Clear θ 5 (P.label (i, 0))) :
      ∃ a : FittedStar X θ (P.label (i, 0)), a.frame = base i := by
    refine ⟨Classical.choice (hi.star hθ hs'), ?_⟩
    unfold base
    rw [dite_eq_left hi]
  let frame (j : X.Site) : E4 ≃ₗᵢ[ℝ] E4 := base (P.label.symm j).1
  have frame_label (i : Fin P.size) (m : Fin 4 → ℤ) :
      frame (P.label (i, m)) = base i := by
    unfold frame
    rw [P.label.symm_apply_apply]
  have fits (j : X.Site) (hj : X.Clear θ 5 j) :
      ∃ a : FittedStar X θ j, a.frame = frame j := by
    obtain ⟨⟨i, m⟩, rfl⟩ := P.label.surjective j
    rw [frame_label i m]
    obtain ⟨e, hpos, hlabel⟩ := P.perm_shift m
    have hzero : e (P.label (i, 0)) = P.label (i, m) := by
      rw [hlabel i 0, zero_add]
    have hsub (u v : X.Site) :
        X.pos (e u) - X.pos (e v) = X.pos u - X.pos v := by
      rw [hpos u, hpos v]
      abel
    have hdist (u v : X.Site) :
        dist (X.pos (e u)) (X.pos (e v)) = dist (X.pos u) (X.pos v) :=
      (congrArg₂ dist (hpos u) (hpos v)).trans (dist_add_right _ _ _)
    have hvis (u : X.Site) : X.Visible θ (e u) ↔ X.Visible θ u := by
      obtain ⟨⟨k, n⟩, rfl⟩ := P.label.surjective u
      rw [hlabel k n]
      exact (P.visible_shift θ k (n + m)).trans (P.visible_shift θ k n).symm
    have hstrain (u : X.Site) : X.strainAt (e u) = X.strainAt u := by
      obtain ⟨⟨k, n⟩, rfl⟩ := P.label.surjective u
      rw [hlabel k n]
      exact (P.strainAt_shift hd k (n + m)).trans (P.strainAt_shift hd k n).symm
    have hclear (u : X.Site) : X.Clear θ 5 (e u) ↔ X.Clear θ 5 u := by
      constructor
      · intro hu v hv
        apply (hvis v).mp
        apply hu (e v)
        rwa [hdist u v]
      · intro hu v
        obtain ⟨w, rfl⟩ := e.surjective v
        rw [hdist u w, hvis w]
        exact hu w
    have htol (u : X.Site) : X.tolerance θ (e u) = X.tolerance θ u := by
      have hsum :
          (∑ v ∈ X.nearSites θ 5 u, X.strainAt v) =
            ∑ v ∈ X.nearSites θ 5 (e u), X.strainAt v := by
        refine Finset.sum_equiv e ?_ ?_
        · intro v
          simp only [Config.mem_nearSites, hvis v, hdist u v]
        · intro v _
          exact (hstrain v).symm
      unfold Config.tolerance
      rw [hsum]
    rw [← hzero] at hj ⊢
    obtain ⟨a, ha⟩ := base_fits i ((hclear (P.label (i, 0))).mp hj)
    refine ⟨{
      f := fun v => e (a.f v)
      coarse := a.coarse
      frame := a.frame
      zero := congrArg e a.zero
      inj := ?_
      near := ?_
      labels := ?_
      fit := ?_
    }, ha⟩
    · intro v hv w hw hvw
      exact a.inj hv hw (e.injective hvw)
    · intro v hv
      rw [hsub (a.f v) (P.label (i, 0))]
      exact a.near v hv
    · constructor
      · intro r s hrs
        exact a.labels.1 (e.injective hrs)
      · intro v
        obtain ⟨w, rfl⟩ := e.surjective v
        rw [hdist (P.label (i, 0)) w]
        constructor
        · rintro ⟨r, hr⟩
          obtain ⟨hne, hw⟩ := (a.labels.2 w).mp ⟨r, e.injective hr⟩
          exact ⟨fun h => hne (e.injective h), hw⟩
        · rintro ⟨hne, hw⟩
          obtain ⟨r, hr⟩ := (a.labels.2 w).mpr
            ⟨fun h => hne (congrArg e h), hw⟩
          exact ⟨r, congrArg e hr⟩
    · intro r
      rw [hsub (a.f (rootVec r)) (P.label (i, 0)), htol (P.label (i, 0))]
      exact a.fit r
  let A : Atlas X θ := ⟨hθ, hs, frame, fits⟩
  refine ⟨A, ?_⟩
  intro i m
  exact (frame_label i m).trans (frame_label i 0).symm

end FourierGaps
