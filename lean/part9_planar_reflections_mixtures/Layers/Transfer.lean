-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Density
public import Layers.Persistence

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


/-- Both tolerances can be taken from one sequence decreasing to zero. -/
def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity

theorem tol_zero : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

abbrev Rule := ∀ {X : Config} {ε : ℝ}, Original X ε → Prop

def IsCommon : Rule := fun {_} {ε} P =>
  Areas P.layers (2 + ε) ∧ ∀ i j, Congruent (P.base i) (P.base j)

def IsMixed (Q : Frame2 → Prop) : Rule := fun P =>
  ∀ i, area2 (P.base i) ≤ 2 ∧ Q (P.base i)

def Source (R : Rule) (ε : ℝ) (X : Config) : Prop := ∃ P : Original X ε, R P

def After (R : Rule) (n : ℕ) : Set Config :=
  {Y | ∃ X, X.HalfDensity ∧ Source R (tol n) X ∧ X.Displaced Y (tol n)}

/-- A survivor is represented by a convergent choice of bases before
the small linear maps. The areas after those maps have the same limit. -/
structure Survivors {X : ℕ → Config} {ε : ℕ → ℝ}
    (P : ∀ n, Original (X n) (ε n)) {Y : Config} (D : PlanarLayerDecomp Y) where
  s : ℕ → ℕ
  mono : StrictMono s
  layer : D.Layer → ∀ n, (P (s n)).layers.Layer
  b : D.Layer → ℕ → Frame2
  indep : ∀ i n, LinearIndependent ℝ (b i n)
  rebase : ∀ i n, Lattice2 (b i n) = Lattice2 ((P (s n)).base (layer i n))
  conv : ∀ i, Tendsto (b i) atTop (𝓝 (D.basis i))
  realized : ∀ i, Tendsto (fun n => area2 ((P (s n)).layers.basis (layer i n)))
    atTop (𝓝 (area2 (D.basis i)))

def Controlled {X : Config} {ε : ℝ} (P : Original X ε) : Prop :=
  Areas P.layers (2 + ε) ∨ ∀ i, area2 (P.base i) ≤ 2

/-- Geometric compactness used in Z, Part VI. Only bases, changes of
integer coordinates and areas are tracked here. No rigidity or energy
conclusion is included. -/
def LayerCompactness : Prop :=
  ∀ {X Y : ℕ → Config} {ε : ℕ → ℝ} (P : ∀ n, Original (X n) (ε n)),
    (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    (∀ n, (X n).HalfDensity) → (∀ n, Controlled (P n)) →
    (∀ n, (X n).Displaced (Y n) (ε n)) →
    ∀ (t : ℕ → E4) (Z : Config),
      Config.Vague (fun n => (Y n).translate (t n)) Z → Exact Z →
      ∃ D : PlanarLayerDecomp Z, Nonempty (Survivors P D)

def LimitRule (R : Rule) : Prop :=
  ∀ {X : ℕ → Config} {ε : ℕ → ℝ} (P : ∀ n, Original (X n) (ε n)),
    Tendsto ε atTop (𝓝 0) → (∀ n, R (P n)) →
    ∀ {Z : Config} (D : PlanarLayerDecomp Z), Survivors P D → Exact Z → Z.Rigid

theorem transfer (hG : GapReduction) (hC : LayerCompactness) (R : Rule)
    (hb : ∀ {X ε} (P : Original X ε), R P → Controlled P)
    (hr : LimitRule R) : Uniform (Source R) := by
  have hd : ∀ n, ∀ Y ∈ After R n, Y.HalfDensity := by
    rintro n Y ⟨X,hX,_,hd⟩
    exact hd.halfDensity hX
  have hl : GapLimits (After R) := by
    intro n Y t Z hn hy hv ht hg
    choose X hX hsrc hdis using hy
    choose P hp using hsrc
    have he := tol_zero.comp hn
    obtain ⟨D,⟨surv⟩⟩ := hC (X := X) (Y := Y) (ε := tol ∘ n) P (fun j => tol_pos (n j))
      he hX (fun j => hb _ (hp j)) hdis t Z hv ⟨ht,hg⟩
    exact hr P he hp D surv ⟨ht,hg⟩
  obtain ⟨n,a₀,ha₀,h⟩ := hG _ hd hl
  exact ⟨tol n,a₀,tol_pos n,ha₀,fun X Y hX hx hxy =>
    h n le_rfl Y ⟨X,hX,hx,hxy⟩⟩

theorem area_eq_of_same {b c : Frame2} (hb : LinearIndependent ℝ b)
    (hc : LinearIndependent ℝ c) (h : Lattice2 b = Lattice2 c) : area2 b = area2 c :=
  le_antisymm (area_le_of_lattice_subset hc h.symm.subset) (area_le_of_lattice_subset hb h.subset)

theorem criterion_rebase {b c : Frame2} (hb : LinearIndependent ℝ b)
    (hc : LinearIndependent ℝ c) (h : Lattice2 b = Lattice2 c)
    (hcrit : Criterion c) : Criterion b := by
  unfold Criterion
  rw [area_eq_of_same hb hc h]
  intro hlarge
  obtain ⟨x,⟨a,ha,rfl⟩,hx⟩ := hcrit hlarge
  exact ⟨_,⟨a,⟨label_of_same h.symm ha.1,ha.2⟩,rfl⟩,hx⟩

theorem mixture_limit {Q : Frame2 → Prop} (hg : ∀ {b c}, LinearIndependent ℝ b →
    LinearIndependent ℝ c → Lattice2 b = Lattice2 c → Q c → Q b)
    (hp : ∀ (f : ℕ → Frame2) (b : Frame2), LinearIndependent ℝ b →
      Tendsto f atTop (𝓝 b) → (∀ n, LinearIndependent ℝ (f n)) → (∀ n, Q (f n)) → Q b)
    (hr : ∀ {Z : Config}, Exact Z → ∀ D : PlanarLayerDecomp Z,
      Areas D 2 → (∀ i, Q (D.basis i)) → Z.Rigid) :
    LimitRule (IsMixed Q) := by
  intro X ε P _ hP Z D S hz
  apply hr hz D
  · intro i
    apply le_of_tendsto (area_tendsto (S.conv i))
    filter_upwards with n
    rw [area_eq_of_same (S.indep i n) ((P (S.s n)).indep _) (S.rebase i n)]
    exact (hP _ _).1
  · intro i
    apply hp (S.b i) _ (D.indep i) (S.conv i) (S.indep i)
    intro n
    exact hg (S.indep i n) ((P (S.s n)).indep _) (S.rebase i n) (hP _ _).2

theorem general_energy (hG : GapReduction) (hC : LayerCompactness) (hJ : SmallAreas)
    (hZ : ShortRigidity) (hH : TranslationRigidity) (hL : LabelEstimate)
    (hT : TaggedCompactness) : Uniform (Mixture Criterion) := by
  apply transfer hG hC (IsMixed Criterion) (fun P hp => .inr (fun i => (hp i).1))
  exact mixture_limit criterion_rebase (fun _ _ _ => criterion_limit)
    (mixed_exact hJ hZ hH hL hT)

/-- Theorem 3 with the area restriction before linear changes. -/
theorem theorem3 (hG : GapReduction) (hC : LayerCompactness) (hJ : SmallAreas)
    (hZ : ShortRigidity) (hH : TranslationRigidity) (hL : LabelEstimate)
    (hT : TaggedCompactness) : Uniform (Mixture LargeRect) :=
  uniform_rectangles (general_energy hG hC hJ hZ hH hL hT)

end Layers
