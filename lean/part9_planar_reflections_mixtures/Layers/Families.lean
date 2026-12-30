-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Branches
public import Layers.Witnesses

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


/-- Sequential compactness in the space of lattice classes: after
subselection there are representatives with convergent bases, and the
nonsingular limit represents a class from K. -/
def CompactClasses (K : Set Frame2) : Prop :=
  ∀ f : ℕ → Frame2, (∀ n, f n ∈ K) →
    ∃ (s : ℕ → ℕ) (g : ℕ → Frame2) (a : Frame2),
      StrictMono s ∧ (∀ n, Congruent (f (s n)) (g n)) ∧
      LinearIndependent ℝ a ∧ Tendsto g atTop (𝓝 a) ∧ InFamily K a

def SeparateClasses (K : Set Frame2) : Prop :=
  ∀ b ∈ K, ∀ c ∈ K, ∀ x, HasSq b x → HasSq c x →
    1 / 2 < x → x < 1 → Congruent b c

theorem compact_of_representatives {K : Set Frame2}
    (hk : IsCompact K) (hi : ∀ b ∈ K, LinearIndependent ℝ b) : CompactClasses K := by
  intro f hf
  obtain ⟨a,ha,s,hs,ht⟩ := hk.tendsto_subseq hf
  exact ⟨s,f ∘ s,a,hs,fun _ => Congruent.refl _,hi a ha,ht,⟨a,ha,Congruent.refl _⟩⟩

theorem separate_of_representatives {K : Set Frame2}
    (h : SeparateClasses K) : FamilySeparate K := by
  rintro b c ⟨b',hb,hb'⟩ ⟨c',hc,hc'⟩ x h₁ h₂ hx hy
  exact hb'.symm.trans ((h b' hb c' hc x (hb'.symm.hasSq h₁) (hc'.symm.hasSq h₂)
    hx hy).trans hc')

theorem class_limit {K : Set Frame2} (hk : CompactClasses K)
    {f : ℕ → Frame2} {b : Frame2} (hb : LinearIndependent ℝ b)
    (hf : Tendsto f atTop (𝓝 b)) (hc : ∀ n, InFamily K (f n)) : InFamily K b := by
  choose c hmem hcong using hc
  obtain ⟨s,g,a,hs,hg,ha,ht,d,hd,hda⟩ := hk c hmem
  have hab := congruent_limit (tracks_of_tendsto ht ha)
    ((tracks_of_tendsto hf hb).subseq hs) (fun n => (hg n).symm.trans (hcong _))
  exact ⟨d,hd,hda.trans hab⟩

/-- Section 8.4. Collision of short lengths is tested only in the open
squared interval (1/2,1). All allowed areas are capped before changes. -/
theorem classes_energy (hG : GapReduction) (hc : ZExtraction)
    (hJ : SmallAreas) (hZ : ShortRigidity) (hP : SelectedRigidity)
    (K : Set Frame2) (hk : CompactClasses K) (hsep : SeparateClasses K) :
    Uniform (Mixture (InFamily K)) := by
  apply transfer hG (layer_compactness hc) (IsMixed (InFamily K))
    (fun _ h => .inr (fun i => (h i).1))
  apply mixture_limit (fun _ _ => family_rebase)
    (fun _ _ hb hf _ => class_limit hk hb hf)
  intro Z hZ' D hD hm
  exact separated_exact hJ hZ hP hZ' D hD
    (fun i j => separate_of_representatives hsep _ _ (hm i) (hm j))

theorem rotated_scaled (hJ : SmallAreas) (hZ : ShortRigidity) (hP : SelectedRigidity)
    {X : Config} (hX : Exact X) (D : PlanarLayerDecomp X) (ha : Areas D 2)
    {b : Frame2} (hb : LinearIndependent ℝ b) (R : ReducedBasis2 (DualLattice2 b))
    (hcopy : ∀ i, ScaledCopy b (D.basis i)) (havoid : AvoidsAreaRatios D R.squares) :
    X.Rigid := by
  rcases separate_or_short_of_scaled D hb R hcopy havoid with h|h
  · exact separated_exact hJ hZ hP hX D ha h
  · exact hZ hX D ha h

theorem arbitrary_triangles (hJ : SmallAreas) (hZ : ShortRigidity) (hP : SelectedRigidity)
    {X : Config} (hX : Exact X) (D : PlanarLayerDecomp X) (ha : Areas D 2)
    (ht : ∀ i, Triangular (D.basis i)) : X.Rigid :=
  separated_exact hJ hZ hP hX D ha (separate_of_triangular D ha ht)

/-- Pairwise congruence is equivalent to the existence of a common
reference, without imposing any choice of orientation or of basis. -/
theorem common_reference {I : Type} (b : I → Frame2)
    (hi : ∀ i, LinearIndependent ℝ (b i)) :
    (∀ i j, Congruent (b i) (b j)) ↔
    ∃ c, LinearIndependent ℝ c ∧ ∀ i, Congruent c (b i) := by
  constructor
  · intro h
    cases isEmpty_or_nonempty I with
    | inl _ => exact ⟨Witnesses.basisD2,Witnesses.basisD2_indep,isEmptyElim⟩
    | inr hn =>
      obtain ⟨i⟩ := hn
      exact ⟨b i,hi i,h i⟩
  · rintro ⟨c,_,hc⟩ i j
    exact (hc i).symm.trans (hc j)

end Layers
