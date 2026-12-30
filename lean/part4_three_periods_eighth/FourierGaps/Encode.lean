-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.LayerData
public import FourierGaps.LayerLabels

/-!
# Placing all layers into one compact parameter space
Version 1.00. Reindex each layer after choosing an origin and a bounded basis.
-/

@[expose] public section
noncomputable section
namespace FourierGaps.Layers
open D4GaussianOptimality Filter Real LayerFrame
open scoped InnerProductSpace Topology Classical

theorem encode {X : Config} {u U : ℝ} {v : E4} {N : ℕ → ℕ} {I : Type}
    (p : I → E4) (b : I → Frame) (e : I × Z3 ≃ X.Site)
    (he : ∀ i n, X.pos (e (i,n)) = p i + shift (b i) n)
    (hi : ∀ i, LinearIndependent ℝ (b i) ∧ covol (b i) = 2 * u)
    (hn : ∀ i, ∀ x ∈ Submodule.span ℝ (Set.range (b i)), ⟪v, x⟫_ℝ = 0)
    (hU : u ≤ U) (hN : ∀ j : ℕ, (X.window j).card ≤ N j) :
    ∃ F : Family, InBounds N U F ∧ Valid N u v F ∧ Represents F X := by
  obtain ⟨l, y, E, hy, hp, hr, hf⟩ := layer_labels p b e he
  have hbase (i : I) : ∃ d : Frame, Same (b i) d ∧ ‖d‖ ≤ bound N U (l i).1 ∧
      sep N (l i).1 ^ 6 / 32 ≤ covol (b i) ^ 2 := by
    let emb : Z3 ↪ X.Site := ⟨fun n => E (i,n), fun _ _ h => (Prod.mk.inj (E.injective h)).2⟩
    have hs := layer_separation hN (hi i).1 (hp i) emb (hy i)
    exact compact_representative goodVolume (sep_pos _ _) hs (hi i).1
      ((hi i).2.trans_le (by linarith))
  choose d hd hdb hlow using hbase
  choose σ hσ using fun i => same_equiv (hi i).1 (hd i)
  let F : Family := fun a =>
    if h : ∃ i, l i = a then (true, y h.choose, d h.choose) else (false, 0, 0)
  have hon (i : I) : F (l i) = (true, y i, d i) := by
    have h : ∃ j, l j = l i := ⟨i, rfl⟩
    unfold F
    rw [dite_eq_left h, l.injective h.choose_spec]
  have ho (a : Index) (ha : (F a).1 = true) : ∃ i, l i = a := by
    by_contra h
    simp [F, h] at ha
  refine ⟨F, ?_, ?_, ?_⟩
  · intro a
    by_cases h : ∃ i, l i = a
    · obtain ⟨i, rfl⟩ := h
      rw [hon]
      exact ⟨(hp i).le, hdb i⟩
    · simp [F, h, (bound_pos N U a.1).le]
  · constructor
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      exact (hr i).trans_le (hN _)
    · intro a ha n
      obtain ⟨i, rfl⟩ := ho a ha
      simp only [site, hon]
      rw [← hσ i n]
      exact hf i _
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      rw [hon]
      exact (hd i).1.trans (hi i).2
    · intro a ha
      obtain ⟨i, rfl⟩ := ho a ha
      rw [← (hi i).2]
      exact hlow i
    · intro a ha j
      obtain ⟨i, rfl⟩ := ho a ha
      rw [hon]
      apply hn i
      have hm := LayerFrame.mem (d i) j
      rw [(hd i).2] at hm
      obtain ⟨z, hz⟩ := hm
      change d i j ∈ _
      rw [← hz]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self k))
  · let g : I → Live F := fun i => ⟨l i, by rw [hon]⟩
    have hg : Function.Bijective g := by
      constructor
      · intro i j h
        exact l.injective (congrArg Subtype.val h)
      · intro a
        obtain ⟨i, hi'⟩ := ho a.val a.property
        exact ⟨i, Subtype.ext hi'⟩
    let G := Equiv.ofBijective g hg
    let D : I × Z3 ≃ I × Z3 :=
      { toFun := fun z => (z.1, σ z.1 z.2)
        invFun := fun z => (z.1, (σ z.1).symm z.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp }
    refine ⟨(G.symm.prodCongr (Equiv.refl Z3)).trans (D.trans E), ?_⟩
    intro a z
    obtain ⟨i, rfl⟩ := G.surjective a
    change X.pos (E (D (G.symm (G i), z))) = site F (l i) z
    rw [G.symm_apply_apply]
    change X.pos (E (i, σ i z)) = site F (l i) z
    rw [hy, hσ, site, hon]

end FourierGaps.Layers
