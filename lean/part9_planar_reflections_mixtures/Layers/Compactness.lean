-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Rebase
public import Layers.Lens
public import Layers.Tagged
public import Layers.Examples
public import Layers.Vague
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


/-- The elementary two-dimensional area bound, used only to bound the
areas along an approximating sequence, before choosing new bases. -/
theorem area_image (T : E2 →L[ℝ] E2) (hT : ‖T - ContinuousLinearMap.id ℝ E2‖ ≤ 1)
    (b : Frame2) : area2 (T ∘ b) ≤ 4 * area2 b := by
  let e : E2 := WithLp.toLp 2 ![(1:ℝ),0]
  let f : E2 := WithLp.toLp 2 ![(0:ℝ),1]
  have split (x : E2) : x = x 0 • e + x 1 • f := by
    ext i
    fin_cases i <;> simp [e,f]
  have expansion (x : E2) : T x = x 0 • T e + x 1 • T f := by
    conv => lhs; rw [split x]
    simp
  have hd : det2 (T ∘ b) = det2 ![T e,T f] * det2 b := by
    unfold det2
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [expansion (b 0),expansion (b 1)]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have normT (x : E2) : ‖T x‖ ≤ 2 * ‖x‖ := by
    have h : ‖T x - x‖ ≤ 1 * ‖x‖ :=
      ((T - ContinuousLinearMap.id ℝ E2).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg x))
    linarith [norm_sub_norm_le (T x) x]
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq,Fin.sum_univ_two]
  have hf : ‖f‖ = 1 := by simp [f, EuclideanSpace.norm_eq,Fin.sum_univ_two]
  have hnorm : |det2 ![T e,T f]| ≤ ‖T e‖ * ‖T f‖ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_abs,det2_sq_eq,mul_pow]
    exact sub_le_self _ (sq_nonneg _)
  have hdet : |det2 ![T e,T f]| ≤ 4 := by
    refine hnorm.trans ((mul_le_mul (normT e) (normT f) (by positivity) (by positivity)).trans ?_)
    norm_num [he,hf]
  rw [area2,hd,abs_mul]
  exact mul_le_mul_of_nonneg_right hdet (abs_nonneg _)

theorem controlled_cap {X : Config} {ε : ℝ} {P : Original X ε} (hc : Controlled P)
    (hε : ε ≤ 1) : Areas P.layers 8 := by
  intro i
  rcases hc with ha|ha
  · linarith [ha i]
  obtain ⟨T,hT,he⟩ := P.change i
  have hi : Lattice2 (P.layers.basis i) = Lattice2 (T ∘ P.base i) := by
    rw [he]
    unfold Lattice2
    rw [← Set.range_comp]
    congr 1
    funext n
    simp [shift2]
  rw [area2_eq_of_lattice_eq hi]
  linarith [area_image T (hT.trans hε) (P.base i),ha i]

theorem layer_compactness (hc : ZExtraction) : LayerCompactness := by
  intro X Y ε P _ he hd hb hy t Z hv hz
  have hcap : ∀ᶠ n in atTop, Areas (P n).layers 8 :=
    (he.eventually_lt_const zero_lt_one).mono (fun n hn => controlled_cap (hb n) hn.le)
  have hlim : Config.Vague (fun n => (X n).translate (t n)) Z := by
    apply hv.displaced he
    intro n
    obtain ⟨e,he'⟩ := hy n
    refine ⟨e,fun i => ?_⟩
    change dist ((X n).pos i + t n) ((Y n).pos (e i) + t n) ≤ ε n
    rw [dist_add_right]
    exact he' i
  obtain ⟨E,s,hs,hi⟩ := hc (fun n => (P n).layers) hd hcap t Z hlim hz
  choose j f hf hl ht using hi
  have hr (i : E.Layer) := rebase_tendsto (X := X ∘ s) (ε := ε ∘ s)
    (fun n => P (s n)) (j i) (f i) (E.basis i) (he.comp hs.tendsto_atTop)
    (ht i) (hf i) (hl i)
  choose g hgi hgl hg using hr
  refine ⟨E,⟨⟨s,hs,j,g,hgi,hgl,hg,?_⟩⟩⟩
  intro i
  exact (area_tendsto (ht i)).congr fun n => area2_eq_of_lattice_eq (hl i n)

/-- Mixed-shape comparison from the prior gap and sampling results. -/
theorem mixed_comparison (hG : GapReduction) (hc : ZExtraction) (hJ : SmallAreas)
    (hZ : ShortRigidity) (hH : TranslationRigidity) (hs : ZLabelSampling)
    (hy : YLensUpper) (ht : TaggedBasisCompactness) : Uniform (Mixture Criterion) :=
  general_energy hG (layer_compactness hc) hJ hZ hH (label_estimate hs hy)
    (tagged_compactness ht)

end Layers
