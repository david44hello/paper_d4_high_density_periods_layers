-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Roles
public import Layers.Sampling

@[expose] public section
noncomputable section

namespace Layers

open Real Filter MeasureTheory FourierTransform ContinuousLinearMap
open scoped Topology Classical InnerProductSpace InnerProduct Matrix ComplexConjugate
  SchwartzMap ENNReal

namespace MarkTests
open Sampling

/-! ## The three ideal marks, their products and their errors -/

inductive Edge where
  | U | V | W

inductive Kind where
  | ordinary
  | ideal (a : Edge)
  | product (a : Edge)
  | error (a : Edge)

def Edge.radius (h k e : ℝ) : Edge → ℝ
  | .U => h
  | .V => k
  | .W => e

/-- Diameter at most one, in the pairwise form that also covers the empty set. -/
def Region (G : Set E2) : Prop :=
  IsOpen G ∧ ∀ ξ ∈ G, ∀ ζ ∈ G, ‖ξ - ζ‖ ≤ 1

def Cross (G J : Set E2) (r : ℝ) : Prop :=
  ∀ ξ ∈ G, ∀ ζ ∈ J, ‖ξ - ζ‖ < r

abbrev disk (r : ℝ) := Metric.ball (0 : E2) r

/-- The radial test is definitionally the intersection area in Integer.diskOverlap. -/
def lens (s t : ℝ) (ξ : E2) : ℝ :=
  volume.real (disk s ∩ Metric.ball (WithLp.toLp 2 ![‖ξ‖, 0] : E2) t)

def integralLens (μ : Measure E2) (s t : ℝ) := ∫ ξ, lens s t ξ ∂μ

theorem ball_region (c : E2) {r : ℝ} (hr : r ≤ 1 / 2) : Region (Metric.ball c r) := by
  refine ⟨Metric.isOpen_ball, fun ξ hξ ζ hζ => ?_⟩
  rw [← dist_eq_norm]
  have h₁ := Metric.mem_ball.mp hξ
  have h₂ := Metric.mem_ball.mp hζ
  linarith [dist_triangle_right ξ ζ c]

theorem disk_cross {s t r : ℝ} (h : s + t ≤ r) : Cross (disk s) (disk t) r := by
  intro ξ hξ ζ hζ
  rw [← dist_eq_norm]
  linarith [Metric.mem_ball.mp hξ, Metric.mem_ball.mp hζ, dist_triangle_right ξ ζ 0]

def radius (d : ℝ) := √(max 0 (1 - d))

variable {P : Type} {pos : P → E2} {x y z p u : ℝ}

def ideal (M : MarkSystem pos x y z p) : Edge → Marks.Signs → P → Mark
  | .U => M.U
  | .V => M.V
  | .W => M.W

/-- The W-product is the relative mark. The V-product is the corrected mark V'. -/
def product (M : MarkSystem pos x y z p) : Edge → Marks.Signs → P → Mark
  | .U => fun b j => M.W b j * M.V b j
  | .V => fun b j => (M.W b j)ᴴ * M.U b j
  | .W => fun b j => M.U b j * (M.V b j)ᴴ

def coeff (M : MarkSystem pos x y z p) : Kind → Marks.Signs → P → Mark
  | .ordinary => fun _ _ => 1
  | .ideal a => ideal M a
  | .product a => product M a
  | .error a => fun b j => product M a b j - ideal M a b j

theorem ideal_unit (M : MarkSystem pos x y z p) (a : Edge) (b : Marks.Signs) (j : P) :
    ideal M a b j ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  cases a
  · exact M.uUnit b j
  · exact M.vUnit b j
  · exact M.wUnit b j

theorem product_unit (M : MarkSystem pos x y z p) (a : Edge) (b : Marks.Signs) (j : P) :
    product M a b j ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  cases a
  · exact (unitary Marks.Mat).mul_mem (M.wUnit b j) (M.vUnit b j)
  · exact Marks.corrected_unitary (M.uUnit b j) (M.wUnit b j)
  · exact (unitary Marks.Mat).mul_mem (M.uUnit b j) (Marks.adj_unitary (M.vUnit b j))

theorem corrected (M : MarkSystem pos x y z p) (b : Marks.Signs) (j : P) :
    M.U b j * (product M .V b j)ᴴ = M.W b j :=
  Marks.corrected_product (M.uUnit b j) _

theorem error_budget (M : MarkSystem pos x y z p) (a : Edge) (j : P) :
    (∑ b, weight (coeff M (.error a) b j)) / Fintype.card Marks.Signs ≤ p := by
  refine le_trans (le_of_eq ?_) (M.loss j)
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  cases a
  · exact Marks.hsSq_error_U _ (M.vUnit b j) _
  · exact Marks.hsSq_error_V _ (M.vUnit b j) (M.wUnit b j)
  · rfl

/-- Scalar form of the actual Schwartz test identity in SiteMarkGap. -/
def ScalarGap (pos : P → E2) (d : ℝ) (m : P → ℂ) : Prop :=
  ∀ φ : 𝓢(E2, ℂ), Test d φ → HasSum (fun j => (𝓕 φ) (pos j) * m j) 0

section SamplingData
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A scalar sampling operator uses the normalization 1 / √u. One can use the
same frequency Hilbert space for all regions by restricting the input first. -/
structure ScalarSampling (pos : P → E2) (u : ℝ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  positive : 0 < u
  /-- Ordinary scalar sampling on the entire selected set. -/
  A : Set E2 → H →L[ℂ] ScalarSamples P
  /-- Z II contraction on a region of diameter at most one. -/
  contract : ∀ G, Region G → ∀ f, ‖A G f‖ ≤ ‖f‖
  /-- The gap pairing for two scalar samples, prior to any finite compression. -/
  pairing : ∀ {G J}, Region G → Region J → ∀ {d}, Cross G J (radius d) →
    ∀ {m : P → ℂ}, (∀ j, ‖m j‖ ≤ 1) → ScalarGap pos d m → ∀ f g,
      HasSum (fun j => m j * A J g j * conj (A G f j)) 0
  /-- The diagonal value of the ordinary disk kernel. -/
  diagonal : ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → ∀ j : P,
    ‖((A (disk r))†) (lp.single 2 j (1 : ℂ))‖ ^ 2 = π * r ^ 2 / u

variable (S : ScalarSampling pos u H)

/-- Compress the scalar disk kernel to a window, keeping occurrences distinct. -/
def kernel (w : Finset P) (r : ℝ) : Matrix w w ℂ :=
  compression (S.A (disk r)) (fun j : w => lp.single 2 j.val (1 : ℂ))

def Z (u : ℝ) (w : Finset P) := (w.card : ℝ) / u

/-- Scalar pair test for one coefficient function, divided by Z_n. -/
def scalarPair (w : Finset P) (s t : ℝ) (m : P → ℂ) : ℝ :=
  (∑ i : w, ∑ j : w, kernel S w s i j * kernel S w t j i *
    (m j.val * conj (m i.val))).re / Z u w

/-- Unnormalized finite sum with the §8.1 power normalization 1 / (u² Z_n). -/
def sectionMeasure (pos : P → E2) (u : ℝ) (w : Finset P) (m : P → ℂ) : Measure E2 :=
  volume.withDensity fun ξ => ENNReal.ofReal
    (‖∑ j ∈ w, m j * Complex.exp ((-2 * π * ⟪pos j, ξ⟫_ℝ : ℝ) * Complex.I)‖ ^ 2 /
      (u * w.card))

/-- The finite scalar identifications needed from ordinary Fourier sampling.
The linear map in testNorm represents multiplication of the normalized
amplitude by the square root of the nonnegative test. -/
structure Sections (S : ScalarSampling pos u H) where
  w : ℕ → Finset P
  nonempty : ∀ n, (w n).Nonempty
  localFinite : ∀ n m, IsLocallyFiniteMeasure (sectionMeasure pos u (w n) m)
  /-- Scalar adjoint formula on an open frequency region. -/
  adjoint : ∀ G, Region G → ∀ n m, sectionMeasure pos u (w n) m G =
    ENNReal.ofReal (‖((S.A G)†) (scalarWindow (w n) m)‖ ^ 2 / (w n).card)
  /-- A single linear map for all scalar coefficients on the same window. -/
  testNorm : ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
    (∀ t, f t ∈ Set.Icc (0 : ℝ) 1) → ∀ n, ∃ L : (P → ℂ) →ₗ[ℂ] H,
      ∀ m, (∫ ξ, f ξ ∂sectionMeasure pos u (w n) m) = ‖L m‖ ^ 2

/-- Scalar subsequence data. Each use is for just one entry of a specified
mark. The windows are common, with the Z II boundary argument confined to
the scalar gap and pair formulas. No contraction of a marked sum is assumed. -/
structure ScalarLimit {S : ScalarSampling pos u H} (D : Sections S) (m : P → ℂ) where
  η : Measure E2
  localFinite : IsLocallyFiniteMeasure η
  vague : VagueLimit atTop (fun n => sectionMeasure pos u (D.w n) m) η
  /-- Persistence of the scalar spectral gap under the relative boundary limit. -/
  gap : ∀ {d}, ScalarGap pos d m → η (disk (radius d)) = 0
  /-- Integrability of the compactly supported disk test. -/
  integrable : ∀ s t, 0 < s → s ≤ 1 / 2 → 0 < t → t ≤ 1 / 2 →
    Integrable (lens s t) η
  /-- The scalar disk product formula in the selected limit. -/
  pair : ∀ s t, 0 < s → s ≤ 1 / 2 → 0 < t → t ≤ 1 / 2 →
    Tendsto (fun n => scalarPair S (D.w n) s t m) atTop (𝓝 (integralLens η s t))

/-- Only finitely many scalar limits are needed, on the same subsequence. -/
structure Data (M : MarkSystem pos x y z p) (u : ℝ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  sample : ScalarSampling pos u H
  sections : Sections sample
  entry : ∀ (a : Kind) (b : Marks.Signs) (i j : Fin 2),
    ScalarLimit sections (fun q => coeff M a b q i j)

end SamplingData


/-! ## Entrywise diffraction and the average over signs -/

abbrev Index := Marks.Signs × Fin 2 × Fin 2

/-- Sum four scalar measures, divide by two, then average over eight choices. -/
def averageMeasure (m : Index → Measure E2) : Measure E2 :=
  (16 : ℝ≥0∞)⁻¹ • ∑ a, m a

theorem average_apply (m : Index → Measure E2) (G : Set E2) :
    averageMeasure m G = (16 : ℝ≥0∞)⁻¹ * ∑ a, m a G := by
  rw [averageMeasure, smul_apply, sum_apply, smul_eq_mul]

theorem average_local {m : Index → Measure E2}
    (hm : ∀ a, IsLocallyFiniteMeasure (m a)) :
    IsLocallyFiniteMeasure (averageMeasure m) := by
  have : IsFiniteMeasureOnCompacts (averageMeasure m) := by
    constructor
    intro K hK
    rw [average_apply]
    apply ENNReal.mul_lt_top (by norm_num)
    exact ENNReal.sum_lt_top.mpr fun a _ => hK.measure_lt_top
  exact isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

theorem average_integral {m : Index → Measure E2} {f : E2 → ℝ}
    (hf : ∀ a, Integrable f (m a)) :
    (∫ ξ, f ξ ∂averageMeasure m) = (∑ a, ∫ ξ, f ξ ∂m a) / 16 := by
  rw [averageMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun a _ => hf a)]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : MarkSystem pos x y z p}

namespace Data

variable (D : Data M u H)

/-- The averaged diffraction for one mark at the chosen angular approximation. -/
def η (a : Kind) := averageMeasure fun l => (D.entry a l.1 l.2.1 l.2.2).η

instance local_η (a : Kind) : IsLocallyFiniteMeasure (D.η a) :=
  average_local fun l => (D.entry a l.1 l.2.1 l.2.2).localFinite

def finite (a : Kind) (n : ℕ) := averageMeasure fun l =>
  sectionMeasure pos u (D.sections.w n) (fun q => coeff M a l.1 q l.2.1 l.2.2)

theorem vague (a : Kind) : VagueLimit atTop (D.finite a) (D.η a) := by
  intro f hc hs
  have h₁ (n : ℕ) (l : Index) : Integrable f
      (sectionMeasure pos u (D.sections.w n) (fun q => coeff M a l.1 q l.2.1 l.2.2)) := by
    have := D.sections.localFinite n (fun q => coeff M a l.1 q l.2.1 l.2.2)
    exact hc.integrable_of_hasCompactSupport hs
  have h₂ (l : Index) : Integrable f (D.entry a l.1 l.2.1 l.2.2).η := by
    have := (D.entry a l.1 l.2.1 l.2.2).localFinite
    exact hc.integrable_of_hasCompactSupport hs
  simp only [finite, η, average_integral (h₁ _), average_integral h₂]
  exact (tendsto_finsetSum _ (fun l _ =>
    (D.entry a l.1 l.2.1 l.2.2).vague f hc hs)).div_const _

theorem finite_mass (a : Kind) {G : Set E2} (hG : Region G) (n : ℕ) :
    D.finite a n G = ENNReal.ofReal
      (meanMass (D.sample.A G) (D.sections.w n) (coeff M a)) := by
  have hn : 0 < ((D.sections.w n).card : ℝ) := by
    exact_mod_cast (D.sections.nonempty n).card_pos
  rw [finite, average_apply]
  simp only [D.sections.adjoint G hG n]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rw [show (16 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((16 : ℝ)⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [Fintype.sum_prod_type, meanMass, entryMass, Marks.card_signs, ← Finset.sum_div]
  push_cast
  field_simp
  ring

theorem bound (a : Kind) {G : Set E2} (hG : Region G) {q : ℝ}
    (h : ∀ j, (∑ b, weight (coeff M a b j)) / Fintype.card Marks.Signs ≤ q) :
    D.η a G ≤ ENNReal.ofReal q :=
  selected_error (D.sample.A G) (D.sample.contract _ hG) (coeff M a) h hG.1
    (D.vague a) D.sections.w (Eventually.of_forall D.sections.nonempty) (D.finite_mass a hG)

theorem unit_bound (a : Kind)
    (ha : ∀ b j, coeff M a b j ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {G : Set E2} (hG : Region G) : D.η a G ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine D.bound a hG (fun j => ?_)
  simp only [weight_unitary (ha _ j), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  exact div_self_le_one _

theorem sector {G J : Set E2} (hG : Region G) (hJ : Region J)
    (hcross : Cross G J (radius y)) :
    D.η (.ideal .U) G + D.η (.product .W) J ≤ 1 := by
  refine selected_sector (D.sample.A G) (D.sample.A J)
    (D.sample.contract _ hG) (D.sample.contract _ hJ) M.U M.V M.uUnit M.vUnit ?_
    hG.1 hJ.1 (D.vague (.ideal .U)) (D.vague (.product .W)) D.sections.w
    (D.finite_mass (.ideal .U) hG) (D.finite_mass (.product .W) hJ)
  intro b f g i j
  exact D.sample.pairing hG hJ hcross (m := fun q => M.V b q j i)
    (fun q => entry_norm_bound_of_unitary (M.vUnit b q) j i)
    (fun φ ht => M.vGap b φ ht j i) f g

theorem ideal_gap (a : Edge) {d : ℝ} (ha : ∀ b, SiteMarkGap pos d (ideal M a b)) :
    D.η (.ideal a) (disk (radius d)) = 0 := by
  rw [η, average_apply]
  have hz (l : Index) :
      (D.entry (.ideal a) l.1 l.2.1 l.2.2).η (disk (radius d)) = 0 :=
    (D.entry _ _ _ _).gap (d := d) fun φ ht => ha l.1 φ ht l.2.1 l.2.2
  simp only [hz, Finset.sum_const_zero, mul_zero]

theorem gap (a : Edge) :
    D.η (.ideal a) (disk (a.radius (radius x) (radius y) (radius z))) = 0 := by
  cases a
  · exact D.ideal_gap .U M.uGap
  · exact D.ideal_gap .V M.vGap
  · by_cases hz : z < 1
    · exact D.ideal_gap .W (M.wGap hz)
    · simp [Edge.radius, disk, radius, max_eq_left (sub_nonpos.mpr (le_of_not_gt hz))]

end Data


theorem ScalarLimit.agree {S : ScalarSampling pos u H} {D : Sections S} {m n w : P → ℂ}
    (A : ScalarLimit D m) (B : ScalarLimit D n) (C : ScalarLimit D w)
    (hw : m - n = w) {G : Set E2} (hG : IsOpen G) (hz : C.η G = 0) : A.η G = B.η G := by
  have := A.localFinite
  have := B.localFinite
  refine product_error_eq_on_gap (H := H) A.vague B.vague C.vague hG hz ?_
  intro f hc hs _ hf
  choose L hL using D.testNorm f hc hs hf
  refine ⟨fun k => L k m, fun k => L k n, fun k => ⟨hL k _, hL k _, ?_⟩⟩
  rw [hL, ← hw, map_sub]

namespace Data
variable (D : Data M u H)

theorem agree_open (a : Edge) {G : Set E2} (hG : IsOpen G)
    (hs : G ⊆ disk (a.radius (radius x) (radius y) (radius z))) :
    D.η (.product a) G = D.η (.error a) G := by
  have hz := measure_mono_null hs (D.gap a)
  rw [η, average_apply, mul_eq_zero] at hz
  have hs0 := hz.resolve_left (by norm_num)
  rw [η, η, average_apply, average_apply]
  congr 1
  refine Finset.sum_congr rfl fun l hl =>
    (D.entry (.product a) l.1 l.2.1 l.2.2).agree
      (D.entry (.error a) l.1 l.2.1 l.2.2) (D.entry (.ideal a) l.1 l.2.1 l.2.2) ?_ hG ?_
  · funext q
    simp only [Pi.sub_apply, coeff, Matrix.sub_apply, sub_sub_cancel]
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => bot_le)).mp hs0 l hl

/-- Equality of restricted measures, so the error estimate can be integrated
over moving disks, or used on any measurable subset of the open gap. -/
theorem agree (a : Edge) :
    (D.η (.product a)).restrict (disk (a.radius (radius x) (radius y) (radius z))) =
    (D.η (.error a)).restrict (disk (a.radius (radius x) (radius y) (radius z))) := by
  apply Measure.ext_of_generateFrom_of_iUnion {G | IsOpen G} (fun _ => Set.univ)
    (show (inferInstance : MeasurableSpace E2) = borel E2 from BorelSpace.measurable_eq) isPiSystem_isOpen
    (Set.iUnion_const _) (fun _ => (isOpen_univ : IsOpen (Set.univ : Set E2)))
  · intro n
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top.ne
  · intro G hG
    change IsOpen G at hG
    rw [Measure.restrict_apply hG.measurableSet, Measure.restrict_apply hG.measurableSet]
    exact D.agree_open a (hG.inter Metric.isOpen_ball) Set.inter_subset_right

end Data


/-! ## From scalar sampling to the two-coordinate kernel -/

section Compression

variable (A B : H →L[ℂ] ScalarSamples P)
  (hA : ∀ f, ‖A f‖ ≤ ‖f‖) (hB : ∀ f, ‖B f‖ ≤ ‖f‖)
  (U V : P → Mark) (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (hV : ∀ j, V j ∈ Matrix.unitaryGroup (Fin 2) ℂ)

def markedSample : Two H →L[ℂ] Samples P :=
  (modulate (fun j => (U j)ᴴ) (fun j => Marks.adj_unitary (hU j))).toContinuousLinearMap.comp
    (vectorSample A hA)

omit [CompleteSpace H] in
theorem marked_le (f : Two H) : ‖markedSample A hA U hU f‖ ≤ ‖f‖ := by
  unfold markedSample
  rw [comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  exact vectorSample_le _ hA f

omit [CompleteSpace H] in
theorem marked_orthogonal
    (h : ∀ f g i j, HasSum (fun q => (U q * (V q)ᴴ) i j * B g q * conj (A f q)) 0)
    (f g : Two H) : ⟪markedSample A hA U hU f, markedSample B hB V hV g⟫_ℂ = 0 := by
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique ?_
  have e (q : P) : ⟪markedSample A hA U hU f q, markedSample B hB V hV g q⟫_ℂ =
      ∑ i, ∑ j, (U q * (V q)ᴴ) i j * B (g j) q * conj (A (f i) q) := by
    change ⟪act (U q)ᴴ (vectorSample A hA f q), act (V q)ᴴ (vectorSample B hB g q)⟫_ℂ = _
    rw [mark_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply]
    change ((U q * (V q)ᴴ) *ᵥ (vectorSample B hB g q).ofLp) i * conj (A (f i) q) = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rfl
  simp_rw [e]
  have hh : HasSum (fun q => ∑ i, ∑ j, (U q * (V q)ᴴ) i j *
      B (g j) q * conj (A (f i) q)) (∑ _i : Fin 2, ∑ _j : Fin 2, (0 : ℂ)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ => h (f i) (g j) i j
  simpa only [Finset.sum_const_zero] using hh

def site (w : Finset P) (p : w) : ScalarSamples P := lp.single 2 p.val 1

def basis (w : Finset P) (t : Fin 2 × w) : Samples P :=
  lp.single 2 t.2.val (WithLp.toLp 2 (Pi.single t.1 1) : Fiber)

theorem site_ortho (w : Finset P) : Orthonormal ℂ (site w) := by
  rw [orthonormal_iff_ite]
  intro p q
  by_cases h : p = q
  · subst p
    simp [site]
  · have hn : p.val ≠ q.val := fun e => h (Subtype.ext e)
    simp [site, lp.inner_single_left, hn, h]

theorem basis_ortho (w : Finset P) : Orthonormal ℂ (basis w) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,p⟩ ⟨j,q⟩
  by_cases h : p = q
  · subst p
    simp [basis, lp.inner_single_left, PiLp.inner_apply, RCLike.inner_apply, apply_ite]
    split <;> grind
  · have hn : p.val ≠ q.val := fun e => h (Subtype.ext e)
    simp [basis, lp.inner_single_left, hn, h]

/-- Column i of the mark gives the two scalar adjoint coefficients at p. -/
theorem adjoint_basis (w : Finset P) (i : Fin 2) (p : w) :
    ((markedSample A hA U hU)†) (basis w (i,p)) =
      WithLp.toLp 2 (fun j => U p.val j i • ((A†) (site w p))) := by
  refine ext_inner_left ℂ fun f => ?_
  rw [adjoint_inner_right, basis, lp.inner_single_right]
  change ⟪act (U p.val)ᴴ (vectorSample A hA f p.val),
    (WithLp.toLp 2 (Pi.single i 1) : Fiber)⟫_ℂ = _
  rw [← adjoint_inner_right, act_adjoint, Matrix.conjTranspose_conjTranspose,
    PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪A (f j) p.val, (U p.val *ᵥ Pi.single i 1) j⟫_ℂ =
    ⟪f j, U p.val j i • ((A†) (site w p))⟫_ℂ
  rw [Matrix.mulVec_single_one, inner_smul_right, adjoint_inner_right,
    site, lp.inner_single_right]
  simp [RCLike.inner_apply]

theorem compression_marked (w : Finset P) :
    compression (markedSample A hA U hU) (basis w) = marked (compression A (site w))
      (fun p => U p.val) := by
  ext ⟨i,p⟩ ⟨j,q⟩
  rw [marked_apply, compression, Matrix.gram_apply, Function.comp_apply,
    Function.comp_apply, adjoint_basis, adjoint_basis, PiLp.inner_apply,
    Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change ⟪U p.val k i • ((A†) (site w p)), U q.val k j • ((A†) (site w q))⟫_ℂ =
    ⟪(A†) (site w p), (A†) (site w q)⟫_ℂ * ((U p.val)ᴴ i k * U q.val k j)
  rw [inner_smul_left, inner_smul_right, Matrix.conjTranspose_apply, Complex.star_def]
  ring

end Compression


namespace ScalarSampling

variable (S : ScalarSampling pos u H) (w : Finset P)

theorem positive_kernel {r : ℝ} (hr : r ≤ 1 / 2) :
    PositiveContraction (kernel S w r) :=
  compression_contraction _ (S.contract _ (ball_region 0 hr)) (site_ortho w)

/-- Orthogonality uses the whole selected set. Only the final Gram matrices
are compressed to w. The relative mark has order U Vᴴ. -/
theorem combined {s t d : ℝ} (hs : s ≤ 1 / 2) (ht : t ≤ 1 / 2)
    (hst : s + t ≤ radius d) {U V : P → Mark}
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hV : ∀ j, V j ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hg : SiteMarkGap pos d (fun j => U j * (V j)ᴴ)) :
    PositiveContraction
      (marked (kernel S w s) (fun j => U j.val) + marked (kernel S w t) (fun j => V j.val)) := by
  have hA := S.contract _ (ball_region 0 hs)
  have hB := S.contract _ (ball_region 0 ht)
  have hp := compression_pair _ _ (marked_le _ hA U hU) (marked_le _ hB V hV)
    (marked_orthogonal _ _ hA hB U V hU hV (fun f g i j =>
      S.pairing (ball_region 0 hs) (ball_region 0 ht) (disk_cross hst)
        (m := fun q => (U q * (V q)ᴴ) i j)
        (fun q => entry_norm_bound_of_unitary
          ((unitary Marks.Mat).mul_mem (hU q) (Marks.adj_unitary (hV q))) i j)
        (fun φ ht' => hg φ ht' i j) f g))
    (basis_ortho w)
  rw [compression_marked, compression_marked] at hp
  exact hp

theorem trace_disk (hw : w.Nonempty) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    tau (Z u w) (kernel S w s) = π * s ^ 2 := by
  have hu := S.positive
  have hn : 0 < (w.card : ℝ) := by exact_mod_cast hw.card_pos
  have diag (j : w) : (kernel S w s j j).re = π * s ^ 2 / u := by
    rw [kernel, compression, Matrix.gram_apply, Function.comp_apply]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).trans (S.diagonal _ hs hs' j.val)
  simp only [tau, Matrix.trace, Matrix.diag_apply, Complex.re_sum, diag, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Z]
  field_simp

end ScalarSampling

theorem trace_id (hu : 0 < u) {w : Finset P} (hw : w.Nonempty) :
    tau (Z u w) (1 : Matrix w w ℂ) = u := by
  have hn : 0 < (w.card : ℝ) := by exact_mod_cast hw.card_pos
  rw [tau_one, Fintype.card_coe, Z]
  field_simp

theorem Z_nonneg (hu : 0 < u) (w : Finset P) : 0 ≤ Z u w := div_nonneg (by positivity) hu.le

/-- Conversion of a relative-mark trace to four scalar pair tests. -/
theorem overlap_entries (S : ScalarSampling pos u H) (w : Finset P) (s t : ℝ) (R : P → Mark) :
    overlap (Z u w) (kernel S w s) (kernel S w t) (fun j => R j.val) =
      (∑ i, ∑ j, scalarPair S w s t (fun q => R q i j)) / 2 := by
  have he (a b : w) :
      kernel S w s a b * kernel S w t b a * pairWeight (R b.val) (R a.val) =
      (∑ i, ∑ j, kernel S w s a b * kernel S w t b a *
        (R b.val i j * conj (R a.val i j))) / 2 := by
    rw [pairWeight_entries, ← mul_div_assoc, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  simp only [overlap, he, scalarPair, Complex.re_sum, Complex.div_ofNat_re,
    ← Finset.sum_div]
  simp_rw [Finset.sum_comm (γ := ↥w) (α := Fin 2)]
  ring


/-- Interchanging the disk radii reflects the intersection through the
midpoint of the two centers. -/
theorem lens_comm (s t : ℝ) (ξ : E2) : lens s t ξ = lens t s ξ := by
  let c := (WithLp.toLp 2 ![‖ξ‖, 0] : E2)
  have hp : MeasurePreserving (fun q : E2 => c + -q) volume volume :=
    (measurePreserving_add_left volume c).comp
      (LinearIsometryEquiv.neg ℝ (E := E2)).measurePreserving
  have he : (fun q : E2 => c + -q) ⁻¹' (disk t ∩ Metric.ball c s) =
      disk s ∩ Metric.ball c t := by
    ext q
    simp only [Set.mem_preimage, Set.mem_inter_iff, disk, Metric.mem_ball, dist_eq_norm, sub_zero]
    rw [show c + -q - c = -q by abel, norm_neg, ← sub_eq_add_neg, norm_sub_rev, and_comm]
  have h := hp.measure_preimage
    ((Metric.isOpen_ball.inter Metric.isOpen_ball : IsOpen (disk t ∩ Metric.ball c s)).measurableSet.nullMeasurableSet)
  rw [he] at h
  exact congrArg ENNReal.toReal h

theorem lens_zero {s t : ℝ} {ξ : E2} (h : s + t ≤ ‖ξ‖) : lens s t ξ = 0 := by
  let c := (WithLp.toLp 2 ![‖ξ‖, 0] : E2)
  have hc : ‖c‖ = ‖ξ‖ := by simp [c, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have he : disk s ∩ Metric.ball c t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro q ⟨hq,hq'⟩
    have hd := dist_triangle_right (0 : E2) c q
    rw [dist_zero_left, hc, dist_comm 0 q, dist_comm c q] at hd
    linarith [Metric.mem_ball.mp hq, Metric.mem_ball.mp hq']
  change volume.real (disk s ∩ Metric.ball c t) = 0
  rw [he, measureReal_empty]

theorem integralLens_zero {μ : Measure E2} {s t r : ℝ} (hμ : μ (disk r) = 0)
    (h : s + t ≤ r) : integralLens μ s t = 0 := by
  apply integral_eq_zero_of_ae
  apply ae_iff.mpr
  refine measure_mono_null (fun ξ hξ => ?_) hμ
  rw [disk, Metric.mem_ball, dist_zero_right]
  exact lt_of_not_ge fun hr => hξ (lens_zero (h.trans hr))

theorem integralLens_comm (μ : Measure E2) (s t : ℝ) :
    integralLens μ s t = integralLens μ t s :=
  congrArg (fun f : E2 → ℝ => ∫ ξ, f ξ ∂μ) (funext (lens_comm s t))

namespace Data
variable (D : Data M u H)

/-- The mixed trace for a single sign choice, after taking the limit. -/
def signLens (a : Kind) (b : Marks.Signs) (s t : ℝ) : ℝ :=
  (∑ i, ∑ j, integralLens (D.entry a b i j).η s t) / 2

theorem overlap_limit (a : Kind) (b : Marks.Signs) {s t : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    Tendsto (fun n => overlap (Z u (D.sections.w n))
      (kernel D.sample (D.sections.w n) s) (kernel D.sample (D.sections.w n) t)
      (fun j => coeff M a b j.val)) atTop (𝓝 (D.signLens a b s t)) := by
  simp_rw [overlap_entries]
  exact (tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
    (D.entry a b i j).pair s t hs hs' ht ht'))).div_const _

theorem lens_mean (a : Kind) {s t : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    integralLens (D.η a) s t = (∑ b, D.signLens a b s t) / 8 := by
  have hi (l : Index) := (D.entry a l.1 l.2.1 l.2.2).integrable s t hs hs' ht ht'
  rw [integralLens, η, average_integral hi]
  simp only [signLens, integralLens, Fintype.sum_prod_type, ← Finset.sum_div]
  ring

include D in
theorem ordinary : π / 4 ≤ u := by
  let w := D.sections.w 0
  have hw : w.Nonempty := D.sections.nonempty 0
  have h := tau_nonneg (Z_nonneg D.sample.positive w)
    (D.sample.positive_kernel w (le_refl (1 / 2))).compl
  rw [tau_sub, trace_id D.sample.positive hw,
    D.sample.trace_disk w hw (by norm_num) le_rfl] at h
  linarith

end Data



/-! ## Disk tests before averaging -/

private theorem overlap_reverse {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ℝ) (K L : Matrix ι ι ℂ) (V : ι → Mark) :
    overlap d K L (fun j => 1 * (V j)ᴴ) = overlap d L K V := by
  have h := tau_marked_mul d K L (fun _ => 1) V
  rw [← h, tau, Matrix.trace_mul_comm, ← tau, tau_marked_mul]
  simp

namespace Data
variable (D : Data M u H)

private theorem single_sign (b : Marks.Signs) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    π / 4 + π * s ^ 2 - D.signLens (.ideal .U) b s (1 / 2) ≤ u := by
  have hl := D.overlap_limit (.ideal .U) b hs hs' (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  apply le_of_tendsto' (tendsto_const_nhds.sub hl)
  intro n
  let w := D.sections.w n
  have hw : w.Nonempty := D.sections.nonempty n
  have hu := D.sample.positive
  have hd := Z_nonneg hu w
  have hU (j : w) := M.uUnit b j.val
  have hI (_j : w) : (1 : Mark) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    (unitary Marks.Mat).one_mem
  have h := complementary_trace (show 0 ≤ 2 * Z u w by positivity)
    (marked_contraction (D.sample.positive_kernel w hs') hU).compl
    (marked_contraction (D.sample.positive_kernel w (le_refl (1 / 2))) hI).compl
  rw [tau_marked _ _ hU, tau_marked _ _ hI, tau_marked_mul,
    D.sample.trace_disk _ hw hs hs', D.sample.trace_disk _ hw (by norm_num) le_rfl,
    tau_one, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
    ← tau_one, trace_id hu hw] at h
  simp only [Matrix.conjTranspose_one, mul_one] at h
  rw [show π / 4 + π * s ^ 2 = π * s ^ 2 + π * (1 / 2) ^ 2 by ring]
  exact h

/-- The ordinary disk may overlap both smaller disks. Their relative mark
is exactly W, so a sum of their radii at most e suffices. -/
private theorem corrected_sign (b : Marks.Signs) {s t : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hst : s + t ≤ radius z) :
    π / 4 + π * s ^ 2 + π * t ^ 2 - D.signLens (.ideal .U) b s (1 / 2)
      - D.signLens (.product .V) b t (1 / 2) ≤ u := by
  have hz : z < 1 := by
    by_contra! hz
    simp [radius, max_eq_left (sub_nonpos.mpr hz)] at hst
    linarith
  have hgap : SiteMarkGap pos z (fun j => M.U b j * (product M .V b j)ᴴ) := by
    simp_rw [corrected]
    exact M.wGap hz b
  have hl := D.overlap_limit (.ideal .U) b hs hs' (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  have hr := D.overlap_limit (.product .V) b ht ht' (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  apply le_of_tendsto' ((tendsto_const_nhds.sub hl).sub hr)
  intro n
  let w := D.sections.w n
  have hw : w.Nonempty := D.sections.nonempty n
  have hu := D.sample.positive
  have hp := D.sample.combined w hs' ht' hst (M.uUnit b) (product_unit M .V b) hgap
  have hI (_j : w) : (1 : Mark) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    (unitary Marks.Mat).one_mem
  have h := marked_three_disk (Z_nonneg hu w) (fun j : w => M.uUnit b j.val)
    (fun j : w => product_unit M .V b j.val) hI hp
    (D.sample.positive_kernel w (le_refl (1 / 2)))
  rw [D.sample.trace_disk _ hw hs hs', D.sample.trace_disk _ hw ht ht',
    D.sample.trace_disk _ hw (by norm_num) le_rfl, trace_id hu hw] at h
  simp only [Matrix.conjTranspose_one, mul_one] at h
  rw [show π / 4 + π * s ^ 2 + π * t ^ 2 =
    π * s ^ 2 + π * t ^ 2 + π * (1 / 2) ^ 2 by ring]
  exact h

/-- Use the U gap before compression. Keep the ordinary-V overlap in the
limiting inequality. In `Data.third`, the additional condition
`t + 1/2 ≤ radius y` makes its average vanish by the V gap. -/
private theorem exact_sign (b : Marks.Signs) {s t : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hU : s + 1 / 2 ≤ radius x) :
    π / 4 + π * s ^ 2 + π * t ^ 2 - D.signLens (.product .W) b s t
      - D.signLens (.ideal .V) b t (1 / 2) ≤ u := by
  have hl := D.overlap_limit (.product .W) b hs hs' ht ht'
  have hr := D.overlap_limit (.ideal .V) b ht ht' (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  apply le_of_tendsto' ((tendsto_const_nhds.sub hl).sub hr)
  intro n
  let w := D.sections.w n
  have hw : w.Nonempty := D.sections.nonempty n
  have hu := D.sample.positive
  have hI (_j : P) : (1 : Mark) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    (unitary Marks.Mat).one_mem
  have hp := D.sample.combined w hs' (le_refl (1 / 2)) hU (M.uUnit b) hI
    (by simpa only [Matrix.conjTranspose_one, mul_one] using M.uGap b)
  have h := marked_three_disk (Z_nonneg hu w) (fun j : w => M.uUnit b j.val)
    (fun j : w => hI j.val) (fun j : w => M.vUnit b j.val) hp
    (D.sample.positive_kernel w ht')
  rw [D.sample.trace_disk _ hw hs hs', D.sample.trace_disk _ hw (by norm_num) le_rfl,
    D.sample.trace_disk _ hw ht ht', trace_id hu hw,
    overlap_reverse _ _ _ (fun j : w => M.V b j.val)] at h
  rw [show π / 4 + π * s ^ 2 + π * t ^ 2 =
    π * s ^ 2 + π * (1 / 2) ^ 2 + π * t ^ 2 by ring]
  exact h

end Data


/-! ## Averaged disk comparisons and the second sector test -/

namespace Data
variable (D : Data M u H)

theorem single {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    π / 4 + π * s ^ 2 - integralLens (D.η (.ideal .U)) (1 / 2) s ≤ u := by
  rw [integralLens_comm, D.lens_mean _ hs hs' (by norm_num) le_rfl]
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ => D.single_sign b hs hs'
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Marks.card_signs,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith only [h]

theorem second {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (hst : s + t ≤ radius z) :
    π / 4 + π * s ^ 2 + π * t ^ 2 - integralLens (D.η (.ideal .U)) (1 / 2) s
      - integralLens (D.η (.product .V)) (1 / 2) t ≤ u := by
  rw [integralLens_comm, integralLens_comm (D.η (.product .V)),
    D.lens_mean _ hs hs' (by norm_num) le_rfl, D.lens_mean _ ht ht' (by norm_num) le_rfl]
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ => D.corrected_sign b hs hs' ht ht' hst
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Marks.card_signs,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith only [h]

theorem third {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (ht : 0 < t) (ht' : t ≤ 1 / 2) (hU : s + 1 / 2 ≤ radius x) (hV : t + 1 / 2 ≤ radius y) :
    π / 4 + π * s ^ 2 + π * t ^ 2 - integralLens (D.η (.product .W)) s t ≤ u := by
  have hv : integralLens (D.η (.ideal .V)) t (1 / 2) = 0 :=
    integralLens_zero (D.gap .V) hV
  rw [D.lens_mean _ ht ht' (by norm_num) le_rfl] at hv
  rw [D.lens_mean _ hs hs' ht ht']
  have h := Finset.sum_le_sum (s := Finset.univ) fun b _ => D.exact_sign b hs hs' ht ht' hU
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Marks.card_signs,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith only [h, hv]

private theorem transpose_mean (A : H →L[ℂ] ScalarSamples P) (w : Finset P)
    (U : Marks.Signs → P → Mark) :
    meanMass A w (fun b j => (U b j)ᵀ) = meanMass A w U := by
  unfold meanMass
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold entryMass
  rw [Finset.sum_comm]
  rfl

/-- Use transposed U and W in the row argument. The second diffraction
is that of Wᴴ U. This needs the W gap, with no gap required of Wᴴ U. -/
theorem sector_corrected {G J : Set E2} (hG : Region G) (hJ : Region J)
    (hcross : Cross G J (radius z)) :
    D.η (.ideal .U) G + D.η (.product .V) J ≤ 1 := by
  by_cases hz : z < 1
  · refine selected_sector (D.sample.A G) (D.sample.A J)
      (D.sample.contract _ hG) (D.sample.contract _ hJ)
      (fun b q => (M.U b q)ᵀ) (fun b q => (M.W b q)ᵀ)
      (fun b q => Matrix.transpose_mem_unitaryGroup_iff.mpr (M.uUnit b q))
      (fun b q => Matrix.transpose_mem_unitaryGroup_iff.mpr (M.wUnit b q)) ?_ hG.1 hJ.1
      (D.vague (.ideal .U)) (D.vague (.product .V)) D.sections.w ?_ ?_
    · intro b f g i j
      exact D.sample.pairing hG hJ hcross (m := fun q => M.W b q i j)
        (fun q => entry_norm_bound_of_unitary (M.wUnit b q) i j)
        (fun φ ht => M.wGap hz b φ ht i j) f g
    · intro n
      rw [transpose_mean]
      exact D.finite_mass _ hG n
    · intro n
      have he : (fun b q => (M.U b q)ᵀ * ((M.W b q)ᵀ)ᴴ) =
          (fun b q => (product M .V b q)ᵀ) := by
        funext b q
        rw [product, Matrix.transpose_mul]
        rfl
      rw [he, transpose_mean]
      exact D.finite_mass _ hJ n
  · have hr : radius z = 0 := by simp [radius, max_eq_left (sub_nonpos.mpr (le_of_not_gt hz))]
    rcases G.eq_empty_or_nonempty with h|⟨ξ,hξ⟩
    · rw [h, measure_empty, zero_add]
      exact D.unit_bound (.product .V) (product_unit M .V) hJ
    · have he : J = ∅ := Set.eq_empty_of_forall_notMem fun ζ hζ =>
        (norm_nonneg _).not_gt ((hcross ξ hξ ζ hζ).trans_eq hr)
      rw [he, measure_empty, add_zero]
      exact D.unit_bound (.ideal .U) M.uUnit hG

end Data

theorem region_of_ediam {G : Set E2} (hG : IsOpen G) (hd : Metric.ediam G ≤ 1) :
    Region G := by
  refine ⟨hG, fun ξ hξ ζ hζ => ?_⟩
  have h : edist ξ ζ ≤ 1 := (Metric.edist_le_ediam_of_mem hξ hζ).trans hd
  rw [← dist_eq_norm, dist_edist]
  simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top h


/-- Sector Bessel in extended-diameter form. -/
def SectorPair (μ ν : Measure E2) (r : ℝ) : Prop :=
  ∀ G J : Set E2, IsOpen G → IsOpen J → Metric.ediam G ≤ 1 → Metric.ediam J ≤ 1 →
    (∀ ξ ∈ G, ∀ ζ ∈ J, ‖ξ - ζ‖ < r) → μ G + ν J ≤ 1

theorem radius_eq (d : ℝ) : radius d = √(1 - d) := by
  unfold radius
  rcases le_total 0 (1 - d) with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]

namespace Data
variable (D : Data M u H)

include D in
theorem loss_nonneg : 0 ≤ p := by
  obtain ⟨j, _⟩ := D.sections.nonempty 0
  exact le_trans (div_nonneg (Finset.sum_nonneg fun _ _ => Marks.hsSq_nonneg _)
    (Nat.cast_nonneg _)) (M.loss j)

theorem half (a : Edge) (c : E2) : D.η (.ideal a) (Metric.ball c (1 / 2)) ≤ 1 :=
  D.unit_bound (.ideal a) (ideal_unit M a) (ball_region c le_rfl)

theorem productHalf (a : Edge) (c : E2) : D.η (.product a) (Metric.ball c (1 / 2)) ≤ 1 :=
  D.unit_bound (.product a) (product_unit M a) (ball_region c le_rfl)

theorem errorHalf (a : Edge) (c : E2) :
    D.η (.error a) (Metric.ball c (1 / 2)) ≤ ENNReal.ofReal p :=
  D.bound (.error a) (ball_region c le_rfl) (error_budget M a)

theorem innerBound (a : Edge) (c : E2) :
    (D.η (.product a)).restrict (disk (a.radius (radius x) (radius y) (radius z)))
      (Metric.ball c (1 / 2)) ≤ ENNReal.ofReal p := by
  rw [D.agree, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  exact (measure_mono Set.inter_subset_left).trans (D.errorHalf a c)

theorem sectorPair : SectorPair (D.η (.ideal .U)) (D.η (.product .W)) (radius y) :=
  fun _ _ hG hJ hdG hdJ => D.sector (region_of_ediam hG hdG) (region_of_ediam hJ hdJ)

theorem correctedPair : SectorPair (D.η (.ideal .U)) (D.η (.product .V)) (radius z) :=
  fun _ _ hG hJ hdG hdJ =>
    D.sector_corrected (region_of_ediam hG hdG) (region_of_ediam hJ hdJ)

end Data

end MarkTests

open MarkTests

/-- The common averaged diffraction and raw trace comparisons of §§3, 8.3.
The ideal gaps are h, k and e. Product V is Wᴴ U and product W is U Vᴴ.
The comparisons apply before the moving-center and relative-overlap bounds,
at a single value of the error budget. Both smaller radii may vary. -/
structure MarkTests (u h k e p : ℝ) where
  η : Kind → Measure E2
  locallyFinite : ∀ a, IsLocallyFiniteMeasure (η a)
  loss_nonneg : 0 ≤ p
  ordinaryHalf : ∀ c, η .ordinary (Metric.ball c (1 / 2)) ≤ 1
  half : ∀ a c, η (.ideal a) (Metric.ball c (1 / 2)) ≤ 1
  productHalf : ∀ a c, η (.product a) (Metric.ball c (1 / 2)) ≤ 1
  errorHalf : ∀ a c, η (.error a) (Metric.ball c (1 / 2)) ≤ ENNReal.ofReal p
  gap : ∀ a : Edge, η (.ideal a) (disk (a.radius h k e)) = 0
  agree : ∀ a : Edge, (η (.product a)).restrict (disk (a.radius h k e)) =
    (η (.error a)).restrict (disk (a.radius h k e))
  innerBound : ∀ (a : Edge) c, (η (.product a)).restrict (disk (a.radius h k e))
    (Metric.ball c (1 / 2)) ≤ ENNReal.ofReal p
  sector : SectorPair (η (.ideal .U)) (η (.product .W)) k
  sector_corrected : SectorPair (η (.ideal .U)) (η (.product .V)) e
  ordinary : π / 4 ≤ u
  single : ∀ {s : ℝ}, 0 < s → s ≤ 1 / 2 →
    π / 4 + π * s ^ 2 - integralLens (η (.ideal .U)) (1 / 2) s ≤ u
  second : ∀ {s t : ℝ}, 0 < s → s ≤ 1 / 2 → 0 < t → t ≤ 1 / 2 → s + t ≤ e →
    π / 4 + π * s ^ 2 + π * t ^ 2 - integralLens (η (.ideal .U)) (1 / 2) s
      - integralLens (η (.product .V)) (1 / 2) t ≤ u
  third : ∀ {s t : ℝ}, 0 < s → s ≤ 1 / 2 → 0 < t → t ≤ 1 / 2 →
    s + 1 / 2 ≤ h → t + 1 / 2 ≤ k →
    π / 4 + π * s ^ 2 + π * t ^ 2 - integralLens (η (.product .W)) s t ≤ u

namespace MarkTests
variable {P : Type} {pos : P → E2} {x y z p u : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : MarkSystem pos x y z p}

/-- The exact radii of §2, including the vacuous third gap when z ≥ 1. -/
def Data.tests (D : Data M u H) : MarkTests u (√(1 - x)) (√(1 - y)) (√(max 0 (1 - z))) p where
  η := D.η
  locallyFinite := D.local_η
  loss_nonneg := D.loss_nonneg
  ordinaryHalf := fun c => D.unit_bound .ordinary (fun _ _ => (unitary Marks.Mat).one_mem)
    (ball_region c le_rfl)
  half := D.half
  productHalf := D.productHalf
  errorHalf := D.errorHalf
  gap := by rw [← radius_eq x, ← radius_eq y]; exact D.gap
  agree := by rw [← radius_eq x, ← radius_eq y]; exact D.agree
  innerBound := by rw [← radius_eq x, ← radius_eq y]; exact D.innerBound
  sector := by rw [← radius_eq y]; exact D.sectorPair
  sector_corrected := D.correctedPair
  ordinary := D.ordinary
  single := D.single
  second := D.second
  third := by rw [← radius_eq x, ← radius_eq y]; exact D.third

/-- At the central disk the restricted half-disk estimate gives the exact
mass needed in the third test, including e = 0. -/
theorem central {u h k e p : ℝ} (T : MarkTests u h k e p) (a : Edge) :
    T.η (.product a) (disk (min (a.radius h k e) (1 / 2))) ≤ ENNReal.ofReal p := by
  have hi := T.innerBound a 0
  rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet] at hi
  exact (measure_mono (Set.subset_inter (Metric.ball_subset_ball (min_le_right _ _))
    (Metric.ball_subset_ball (min_le_left _ _)))).trans hi

/-- The raw square-box trace, still using the geometric intersection area. -/
theorem square_trace {u h k e p : ℝ} (T : MarkTests u h k e p)
    (hu : u ≤ 1) (hh : 0.70 ≤ h) (hk : 0.70 ≤ k) :
    0.33 * π - 1 ≤ integralLens (T.η (.product .W)) 0.20 0.20 := by
  have h₀ := T.third (s := 0.20) (t := 0.20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  linarith only [h₀, hu]

end MarkTests
end Layers
