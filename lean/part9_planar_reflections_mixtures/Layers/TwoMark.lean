-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Assembly
public import Layers.LongPair
public import Layers.Shared

@[expose] public section
noncomputable section

namespace Layers

open FourierGaps MeasureTheory Real Filter
open scoped Classical ComplexConjugate ENNReal Matrix

namespace LongPair

/-!
## Section 8.1. Two scalar marks on one selection

Use the same scalar multiple of the identity for every sign choice. The
relative mark is exact, so the two products used by the trace comparisons
are the original second mark and the relative mark. All three measures
come from a single sequence of sections of the selected sampling map.
-/

namespace TwoMark

open MarkTests

variable {P : Type} {pos : P → E2} {u x y z d : ℝ} {U V : P → ℂ}

def diagonal (c : ℂ) : Marks.Mat := c • (1 : Marks.Mat)

theorem diagonal_adj (c : ℂ) : (diagonal c)ᴴ = diagonal (conj c) := by
  simp only [diagonal, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def]

theorem diagonal_mul (c t : ℂ) : diagonal c * diagonal t = diagonal (c * t) := by
  rw [diagonal, diagonal, smul_mul_assoc, one_mul, smul_smul, diagonal]

theorem diagonal_unitary {c : ℂ} (hc : ‖c‖ = 1) :
    diagonal c ∈ unitary Marks.Mat := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, diagonal_adj, diagonal_mul,
    diagonal_mul, Complex.conj_mul', Complex.mul_conj', hc]
  simp [diagonal]

theorem diagonal_gap (h : Gap pos d U) :
    SiteMarkGap pos d (fun q => diagonal (U q)) := by
  intro φ ht i j
  by_cases hij : i = j
  · simpa [diagonal, Matrix.one_apply, hij] using h φ ht
  · simp [diagonal, hij]

/-- The exact relative phase gives zero loss for every site and every sign. -/
def system (hU : ∀ q, ‖U q‖ = 1) (hV : ∀ q, ‖V q‖ = 1)
    (gU : Gap pos x U) (gV : Gap pos y V)
    (gW : Gap pos z (fun q => U q * conj (V q))) : MarkSystem pos x y z 0 where
  U := fun _ q => diagonal (U q)
  V := fun _ q => diagonal (V q)
  W := fun _ q => diagonal (U q * conj (V q))
  uUnit := fun _ q => diagonal_unitary (hU q)
  vUnit := fun _ q => diagonal_unitary (hV q)
  wUnit := fun _ q => diagonal_unitary (by simp [hU q, hV q])
  uGap := fun _ => diagonal_gap gU
  vGap := fun _ => diagonal_gap gV
  wGap := fun _ _ => diagonal_gap gW
  loss := by
    intro q
    simp [diagonal_adj, diagonal_mul, Marks.hsSq]

variable {M : MarkSystem pos x y z 0}

/-- At zero loss every half-disk has zero error mass. Agreement on the
open gap then gives the product gap, even for radii larger than one half. -/
theorem product_gap (D : Data M u ScalarSpace) (a : Edge) :
    D.η (.product a) (disk (a.radius (MarkTests.radius x) (MarkTests.radius y)
      (MarkTests.radius z))) = 0 := by
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq E2
  have he : D.η (.error a) (⋃ n, Metric.ball (c n) (1 / 2)) = 0 := by
    apply measure_iUnion_null
    intro n
    exact le_antisymm ((D.errorHalf a (c n)).trans_eq ENNReal.ofReal_zero) bot_le
  rw [← Measure.restrict_apply_univ, D.agree a, Measure.restrict_apply_univ]
  refine measure_mono_null (fun ξ _ => ?_) he
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hc ξ (1 / 2) (by norm_num)
  exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball.mpr hn⟩

/-- Both joint trace comparisons use products. Use these same products
for the two spectra so the four tests have common witnesses. -/
theorem tests (D : Data M u ScalarSpace) :
    Tests u x y z (D.η (.ideal .U)) (D.η (.product .V)) (D.η (.product .W)) := by
  refine ⟨⟨D.gap .U, D.half .U⟩, ⟨product_gap D .V, D.productHalf .V⟩,
    ⟨product_gap D .W, D.productHalf .W⟩, ?_, fun _ hs hs' => D.single hs hs', ?_, ?_⟩
  · change π / 2 - u ≤ integralLens (D.η (.ideal .U)) (1 / 2) (1 / 2)
    linarith only [D.single (s := 1 / 2) (by norm_num) le_rfl]
  · intro s hs hs' h
    rw [show π / 4 + 2 * π * s ^ 2 = π / 4 + π * s ^ 2 + π * s ^ 2 by ring]
    exact D.second hs hs' hs hs' (by rwa [← two_mul])
  · intro s t ht hts hs hx hy
    rw [mul_add, ← add_assoc]
    exact D.third (ht.trans_le hts) hs ht (hts.trans hs)
      ((add_comm s _).le.trans hx) ((add_comm t _).le.trans hy)

/-- For a repeated diagonal coefficient, the normalized matrix measure
is the scalar measure already on each individual window. -/
theorem diagonal_finite (D : Data M u ScalarSpace) (a : Kind) {m : P → ℂ}
    (hm : ∀ b q, coeff M a b q = diagonal (m q)) (n : ℕ) :
    D.finite a n = sectionMeasure pos u (D.sections.w n) m := by
  have hz : sectionMeasure pos u (D.sections.w n) (fun _ => 0) = 0 := by
    simp [sectionMeasure]
  apply Measure.ext
  intro G _
  rw [Data.finite, average_apply]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, hm, diagonal, Matrix.one_apply, hz,
    nsmul_eq_mul]
  rw [← add_mul, show (8 : ℝ≥0∞) + 8 = 16 by norm_num,
    ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num)]

/-- Recover the scalar limit of the specified mark on the same sections.
The two diagonal entries need not have been assigned the same witness. -/
theorem diagonal_limit (D : Data M u ScalarSpace) (a : Kind) {m : P → ℂ}
    (hm : ∀ b q, coeff M a b q = diagonal (m q)) :
    ∃ L : ScalarLimit D.sections m, L.η = D.η a := by
  have hentry : (fun q => coeff M a default q 0 0) = m := by
    funext q
    simp [hm, diagonal]
  have hex : Nonempty (ScalarLimit D.sections m) := by
    rw [← hentry]
    exact ⟨D.entry a default 0 0⟩
  obtain ⟨L⟩ := hex
  refine ⟨L, ?_⟩
  have := L.localFinite
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hv := D.vague a f f.continuous f.hasCompactSupport
  simp only [diagonal_finite D a hm] at hv
  exact tendsto_nhds_unique (L.vague f f.continuous f.hasCompactSupport) hv

end TwoMark

open MarkTests

/-- Selected sampling for two scalar marks and their relative phase.
The scalar limit input already applies to every nonempty selection. -/
theorem sample_of_scalarLimits (hZ : ZScalarLimits)
    {X : Config} (hX : Exact X) (D : PlanarLayerDecomp X) (hA : Areas D 2)
    {P : Type} (e : P ↪ D.Layer) {u x y z : ℝ} (hs : Selected D e u)
    (U V : P → ℂ) (hU : ∀ q, ‖U q‖ = 1) (hV : ∀ q, ‖V q‖ = 1)
    (gU : Gap (D.transverse ∘ e) x U) (gV : Gap (D.transverse ∘ e) y V)
    (gW : Gap (D.transverse ∘ e) z (fun q => U q * conj (V q))) :
    ∃ (S : ScalarSampling (D.transverse ∘ e) u ScalarSpace) (w : Sections S)
      (A : ScalarLimit w U) (B : ScalarLimit w V)
      (C : ScalarLimit w (fun q => U q * conj (V q))),
      Tests u x y z A.η B.η C.η ∧
      SectorPair A.η C.η (LongPair.radius y) ∧ SectorPair A.η B.η (LongPair.radius z) := by
  let M := TwoMark.system hU hV gU gV gW
  obtain ⟨S, w, hw⟩ := hZ hX D hA e u hs.occurs hs.constant
    (fun a b i j q => coeff M a b q i j) (entry_le_two M)
  let data : Data M u ScalarSpace := ⟨S, w, fun a b i j => Classical.choice (hw a b i j)⟩
  have hW (b q) : M.U b q * (M.V b q)ᴴ = M.W b q := by
    change TwoMark.diagonal (U q) * (TwoMark.diagonal (V q))ᴴ =
      TwoMark.diagonal (U q * conj (V q))
    rw [TwoMark.diagonal_adj, TwoMark.diagonal_mul]
  have hV' (b q) : coeff M (.product .V) b q = TwoMark.diagonal (V q) := by
    change (M.W b q)ᴴ * M.U b q = M.V b q
    rw [← hW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc,
      Marks.adj_mul (M.uUnit b q), mul_one]
  obtain ⟨A, hA'⟩ := TwoMark.diagonal_limit data (.ideal .U) (m := U) (fun _ _ => rfl)
  obtain ⟨B, hB'⟩ := TwoMark.diagonal_limit data (.product .V) hV'
  obtain ⟨C, hC'⟩ := TwoMark.diagonal_limit data (.product .W)
    (m := fun q => U q * conj (V q)) hW
  refine ⟨data.sample, data.sections, A, B, C, ?_⟩
  rw [hA', hB', hC']
  exact ⟨TwoMark.tests data, data.sectorPair, data.correctedPair⟩

/-- Recover the entire Z II sampling interface for the repeated longer pair. -/
theorem ZIISampling.of_scalarLimits (hZ : ZScalarLimits) (hI : ZIIInfinite) : ZIISampling := by
  refine ⟨hI, ?_⟩
  intro X hX D hA P e u x y hs _ _ _ _ U V hU hV gU gV gW
  obtain ⟨_, _, A, B, C, ht, _⟩ :=
    sample_of_scalarLimits hZ hX D hA e hs U V hU hV gU gV gW
  exact ⟨A.η, B.η, C.η, ht⟩

end LongPair
end Layers
