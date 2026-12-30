-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Transfer
public import Layers.Limits

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


theorem common_limit (hJ : SmallAreas) (hP : SelectedRigidity) : LimitRule IsCommon := by
  intro X ε P he hseq Z D S hz
  apply theorem1 hJ hP hz D
  · intro i
    have hε := (tendsto_const_nhds (x := (2 : ℝ))).add (he.comp S.mono.tendsto_atTop)
    rw [add_zero] at hε
    exact le_of_tendsto_of_tendsto (S.realized i) hε
      (Eventually.of_forall fun n => (hseq (S.s n)).1 (S.layer i n))
  · intro i j
    apply congruent_limit (tracks_of_tendsto (S.conv i) (D.indep i))
      (tracks_of_tendsto (S.conv j) (D.indep j))
    intro n
    unfold Congruent
    rw [S.rebase i n, S.rebase j n]
    exact (hseq _).2 _ _

/-- Theorem 2, with equal positive tolerances for area and distortion. -/
theorem common_energy (hG : GapReduction) (hC : LayerCompactness) (hJ : SmallAreas)
    (hP : SelectedRigidity) : Uniform (fun ε => Common ε ε) :=
  transfer hG hC IsCommon (fun _ h => .inl h.1) (common_limit hJ hP)

theorem theorem2 (hG : GapReduction) (hC : LayerCompactness) (hJ : SmallAreas)
    (hP : SelectedRigidity) :
    ∃ ε σ a₀ : ℝ, 0 < ε ∧ 0 < σ ∧ 0 < a₀ ∧
      ∀ X Y : Config, X.HalfDensity → Common σ ε X → X.Displaced Y ε →
      ∀ a : ℝ, 0 < a → a ≤ a₀ → Comparison Y a := by
  obtain ⟨ε,a₀,hε,ha,h⟩ := common_energy hG hC hJ hP
  exact ⟨ε,ε,a₀,hε,hε,ha,h⟩

/-- Membership up to orthogonal congruence in a family of representatives. -/
def InFamily (K : Set Frame2) (b : Frame2) : Prop :=
  ∃ c ∈ K, Congruent c b

def FamilySeparate (K : Set Frame2) : Prop :=
  ∀ b c, InFamily K b → InFamily K c →
    ∀ x, HasSq b x → HasSq c x → 1 / 2 < x → x < 1 → Congruent b c

theorem family_rebase {K : Set Frame2} {b c : Frame2}
    (he : Lattice2 b = Lattice2 c) (hc : InFamily K c) : InFamily K b := by
  obtain ⟨d,hd,R,hR⟩ := hc
  exact ⟨d,hd,R,he.trans hR⟩

theorem family_limit {K : Set Frame2} (hk : IsCompact K)
    (hi : ∀ b ∈ K, LinearIndependent ℝ b) {f : ℕ → Frame2} {b : Frame2}
    (hb : LinearIndependent ℝ b) (hf : Tendsto f atTop (𝓝 b))
    (hc : ∀ n, InFamily K (f n)) : InFamily K b := by
  choose c hmem hcong using hc
  obtain ⟨a,ha,s,hs,ht⟩ := hk.tendsto_subseq hmem
  exact ⟨a,ha,congruent_limit (tracks_of_tendsto ht (hi a ha))
    ((tracks_of_tendsto hf hb).subseq hs) (fun n => hcong (s n))⟩

/-- Section 8.4 for compact families represented by a compact set of
nonsingular frames. The area cap applies before linear changes. -/
theorem compact_energy (hG : GapReduction) (hC : LayerCompactness)
    (hJ : SmallAreas) (hZ : ShortRigidity) (hP : SelectedRigidity)
    (K : Set Frame2) (hk : IsCompact K) (hi : ∀ b ∈ K, LinearIndependent ℝ b)
    (hsep : FamilySeparate K) : Uniform (Mixture (InFamily K)) := by
  apply transfer hG hC (IsMixed (InFamily K)) (fun _ h => .inr (fun i => (h i).1))
  apply mixture_limit (fun _ _ => family_rebase)
    (fun _ _ hb hf _ => family_limit hk hi hb hf)
  intro Z hZ' D hD hm
  exact separated_exact hJ hZ hP hZ' D hD (fun i j => hsep _ _ (hm i) (hm j))

end Layers
