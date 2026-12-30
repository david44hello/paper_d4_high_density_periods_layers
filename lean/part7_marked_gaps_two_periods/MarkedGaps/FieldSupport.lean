-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic
public import MarkedGaps.Fields
public import MarkedGaps.Tail
public import MarkedGaps.Rotations
public import MarkedGaps.Modulation

/-!
# A common frequency for the periods of a marked field
Version 1.00. Fourier inversion and the uniform bound for translated site sums
allow smooth localization of the field, including its period identities.
-/

@[expose] public section
noncomputable section

namespace MarkedGaps.FieldSupport

open MeasureTheory FourierTransform Filter
open scoped SchwartzMap ContDiff ComplexConjugate Topology

variable {X : Marked}

/-- Write the inverse Fourier transform of a product as a convolution,
in the sign convention used in `Fields.value`. -/
private theorem kernel_mul {k f g : Fields.Test} (hg : ∀ ξ, g ξ = k ξ * f ξ)
    (p x : Plane) :
    (𝓕 g) (p - x) = ∫ y, (𝓕⁻ k) y * (𝓕 f) (p - (x - y)) := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have heq : 𝓕⁻ g = SchwartzMap.convolution B (𝓕⁻ k) (𝓕⁻ f) := by
    have h : 𝓕 (SchwartzMap.convolution B (𝓕⁻ k) (𝓕⁻ f)) = g := by
      rw [SchwartzMap.fourier_convolution, fourier_fourierInv_eq, fourier_fourierInv_eq]
      exact SchwartzMap.ext fun ξ => (hg ξ).symm
    rw [← h, fourierInv_fourier_eq]
  have inv (u : Fields.Test) (z : Plane) : (𝓕⁻ u) z = (𝓕 u) (-z) := rfl
  rw [← neg_sub x p, ← inv, heq, SchwartzMap.convolution_apply]
  change (∫ y, (𝓕⁻ k) y * (𝓕⁻ f) (x - p - y)) = _
  simp_rw [inv f, show ∀ y : Plane, -(x - p - y) = p - (x - y) from fun y => by abel]

/-- Multiplying a test by a Schwartz multiplier convolves its field with
the inverse transform of that multiplier. The sum of the absolute values
of the integrands is bounded by a constant times the absolute kernel. -/
theorem value_mul (hX : X.TranslationBounded) {k f g : Fields.Test}
    (hg : ∀ ξ, g ξ = k ξ * f ξ) (x : Plane) :
    Fields.value X g x = ∫ y, (𝓕⁻ k) y * Fields.value X f (x - y) := by
  let _ : Countable X.Site := by
    apply Set.countable_univ_iff.mp
    refine (Set.countable_iUnion (fun n : ℕ => (X.finite n).countable)).mono ?_
    intro i _
    obtain ⟨n, hn⟩ := exists_nat_gt ‖X.pos i‖
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  let F (i : X.Site) (y : Plane) :=
    X.mark i * ((𝓕⁻ k) y * (𝓕 f) (X.pos i - (x - y)))
  have hcont (i) : Continuous (F i) :=
    continuous_const.mul ((𝓕⁻ k).continuous.mul ((𝓕 f).continuous.comp (by fun_prop)))
  have hs (y) : HasSum (fun i => F i y) ((𝓕⁻ k) y * Fields.value X f (x - y)) := by
    have h := Tail.summable_mul hX (fun i => (X.unit i).le) (𝓕 f) (x - y)
    exact (h.hasSum.mul_left _).congr_fun fun i => mul_left_comm _ _ _
  have hn (y) : (∑' i, ‖F i y‖) =
      ‖(𝓕⁻ k) y‖ * ∑' i, ‖(𝓕 f) (X.pos i - (x - y))‖ := by
    simp only [F, norm_mul, X.unit, one_mul, tsum_mul_left]
  have hi : Integrable (fun y => ∑' i, ‖F i y‖) := by
    obtain ⟨N, hN⟩ := hX
    obtain ⟨C, _, hC⟩ := Tail.uniform_norm N (𝓕 f)
    refine ((𝓕⁻ k).integrable.norm.mul_const C).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact (Measurable.tsum fun i => (hcont i).norm.measurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _), hn]
      exact mul_le_mul_of_nonneg_left (hC X hN (x - y)) (norm_nonneg _)
  have he := hasSum_integral_of_dominated_convergence (F := F) (fun i y => ‖F i y‖)
    (fun i => (hcont i).aestronglyMeasurable) (fun i => ae_of_all _ fun _ => le_rfl)
    (ae_of_all _ fun y => (hs y).summable.norm) hi (ae_of_all _ hs)
  refine (tsum_congr fun i => ?_).trans he.tsum_eq
  simp only [F, integral_const_mul, kernel_mul hg]

/-- A smooth compactly supported reciprocal on a compact set. The cutoff
has support strictly inside the nonzero set, so the quotient is locally
zero at every possible singularity. -/
private theorem compact_reciprocal {K : Set Plane} (hK : IsCompact K)
    {D : Plane → ℂ} (hD : ContDiff ℝ ∞ D) (hne : ∀ ξ ∈ K, D ξ ≠ 0) :
    ∃ k : Fields.Test, HasCompactSupport k ∧ ∀ ξ ∈ K, k ξ * D ξ = 1 := by
  have ho : IsOpen {ξ | D ξ ≠ 0} :=
    (isClosed_eq hD.continuous continuous_const).isOpen_compl
  obtain ⟨V, hV, hKV, hVD, hVc⟩ :=
    exists_open_between_and_isCompact_closure hK ho (fun ξ hξ => hne ξ hξ)
  obtain ⟨ρ, hρ, _, hs, h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have ht : tsupport ρ = closure V := congrArg closure hs
  have hc : HasCompactSupport ρ := by
    change IsCompact (tsupport ρ)
    rwa [ht]
  let k (ξ : Plane) := (ρ ξ : ℂ) * (D ξ)⁻¹
  have hk : HasCompactSupport k :=
    (show HasCompactSupport (Complex.ofRealCLM ∘ ρ) from hc.comp_left rfl).mul_right
  have hd : ContDiff ℝ ∞ k := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hz : D ξ = 0
    · have hout : ξ ∉ tsupport ρ := fun h => (hVD (ht ▸ h)) hz
      have he : k =ᶠ[𝓝 ξ] (fun _ => (0 : ℂ)) := by
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hout] with y hy
        simp [k, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact (Complex.ofRealCLM.contDiff.comp hρ).contDiffAt.mul (hD.contDiffAt.inv hz)
  refine ⟨hk.toSchwartzMap hd, hk, fun ξ hξ => ?_⟩
  change (ρ ξ : ℂ) * (D ξ)⁻¹ * D ξ = 1
  rw [(h1 ξ).mp hξ, Complex.ofReal_one, one_mul, inv_mul_cancel₀ (hne ξ hξ)]

private theorem value_sum (hX : X.TranslationBounded) {ι : Type*}
    (s : Finset ι) (f : ι → Fields.Test) (x : Plane) :
    Fields.value X (∑ i ∈ s, f i) x = ∑ i ∈ s, Fields.value X (f i) x := by
  let ev : Fields.Test →+ ℂ := {
    toFun := fun u => Fields.value X u x
    map_zero' := by simp [Fields.value]
    map_add' := by
      intro u v
      have h := Modulation.value_sub hX (u + v) v x
      rw [add_sub_cancel_right] at h
      exact (eq_sub_iff_add_eq.mp h).symm }
  exact map_sum ev f s

/-- Every family of smooth multipliers that kill the field has a common
zero on the support of the test. If finitely many nonzero loci cover
the support, the sum of their squared moduli has a compact reciprocal
there, reconstructing the original field from zero fields. -/
theorem exists_common_zero (hX : X.TranslationBounded) {χ : Fields.Test}
    (hχ : HasCompactSupport χ) (hne : ∃ x : Plane, Fields.value X χ x ≠ 0)
    {ι : Type*} (m : ι → Plane → ℂ) (hm : ∀ i, ContDiff ℝ ∞ (m i))
    (g : ι → Fields.Test) (hg : ∀ i ξ, g i ξ = m i ξ * χ ξ)
    (hz : ∀ i x, Fields.value X (g i) x = 0) :
    ∃ ξ ∈ tsupport χ, ∀ i, m i ξ = 0 := by
  classical
  by_contra hn
  let U (i : ι) := {ξ | m i ξ ≠ 0}
  have hopen (i) : IsOpen (U i) :=
    (isClosed_eq (hm i).continuous continuous_const).isOpen_compl
  have hcover : tsupport χ ⊆ ⋃ i, U i := by
    intro ξ hξ
    by_contra hout
    apply hn
    refine ⟨ξ, hξ, fun i => ?_⟩
    by_contra hi
    exact hout (Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨s, hs⟩ := hχ.isCompact.elim_finite_subcover U hopen hcover
  let D (ξ : Plane) := ∑ i ∈ s, m i ξ * conj (m i ξ)
  have hc (i) : ContDiff ℝ ∞ (fun ξ => conj (m i ξ)) :=
    Complex.conjCLE.contDiff.comp (hm i)
  have hD : ContDiff ℝ ∞ D := ContDiff.sum fun i _ => (hm i).mul (hc i)
  have hDne (ξ) (hξ : ξ ∈ tsupport χ) : D ξ ≠ 0 := by
    obtain ⟨i, hi, hiξ⟩ := Set.mem_iUnion₂.mp (hs hξ)
    change m i ξ ≠ 0 at hiξ
    have hpos : 0 < ∑ j ∈ s, ‖m j ξ‖ ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hiξ))
        (Finset.single_le_sum (f := fun j => ‖m j ξ‖ ^ 2)
          (fun _ _ => sq_nonneg _) hi)
    simpa only [D, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sum] using (Complex.ofReal_ne_zero.mpr hpos.ne')
  obtain ⟨k, hk, hkd⟩ := compact_reciprocal hχ.isCompact hD hDne
  -- The tests g i have zero fields. Their products with a i still have zero fields.
  let a (i : ι) := Modulation.mulTest k hk _ (hc i)
  let v (i : ι) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (a i) (g i)
  have hv (i ξ) : v i ξ = a i ξ * g i ξ := rfl
  have hsum : χ = ∑ i ∈ s, v i := by
    refine SchwartzMap.ext fun ξ => ?_
    rw [sum_apply]
    calc
      χ ξ = k ξ * D ξ * χ ξ := by
        by_cases hξ : ξ ∈ tsupport χ
        · rw [hkd ξ hξ, one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hξ, mul_zero]
      _ = ∑ i ∈ s, v i ξ := by
        unfold D
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hv, hg]
        change _ = (conj (m i ξ) * k ξ) * (m i ξ * χ ξ)
        ring
  obtain ⟨x, hx⟩ := hne
  apply hx
  rw [hsum, value_sum hX]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [value_mul hX (hv i)]
  simp [hz]

/-- A common point of the frequency circle and every period equation
can be taken in the topological support of the original test. -/
theorem common_frequency_mem_tsupport {X : Marked} (hX : X.TranslationBounded)
    {h : ℝ} (hh : 0 ≤ h) {χ ψ : Fields.Test} (hχ : HasCompactSupport χ)
    (hψ : ∀ ξ : Plane, ψ ξ = ((‖ξ‖^2 - h^2 : ℝ) : ℂ) * χ ξ)
    (hzero : ∀ x : Plane, Fields.value X ψ x = 0)
    (hne : ∃ x : Plane, Fields.value X χ x ≠ 0) :
    ∃ ξ ∈ tsupport χ, ‖ξ‖ = h ∧ ∀ τ : Plane,
      Function.Periodic (Fields.value X χ) τ → Window.wave τ ξ = 1 := by
  let T := {τ : Plane // Function.Periodic (Fields.value X χ) τ}
  -- Positive translation by τ corresponds to the conjugate of the negative wave.
  let m : Option T → Plane → ℂ
    | none => fun ξ => ((‖ξ‖^2 - h^2 : ℝ) : ℂ)
    | some τ => fun ξ => 1 - star (Window.wave τ.val ξ)
  let g : Option T → Fields.Test
    | none => ψ
    | some τ => χ - Modulation.modulate χ hχ τ.val
  have hm : ∀ i, ContDiff ℝ ∞ (m i) := by
    rintro (_ | τ)
    · exact Modulation.contDiff_radial_multiplier h
    · exact contDiff_const.sub (Complex.conjCLE.contDiff.comp (FiniteJoint.contDiff_wave τ.val))
  have hg : ∀ i ξ, g i ξ = m i ξ * χ ξ := by
    rintro (_ | τ) ξ
    · exact hψ ξ
    · change χ ξ - Modulation.modulate χ hχ τ.val ξ = (1 - star (Window.wave τ.val ξ)) * χ ξ
      rw [Modulation.modulate_apply, sub_mul, one_mul, mul_comm (χ ξ)]
  have hz : ∀ i x, Fields.value X (g i) x = 0 := by
    rintro (_ | τ) x
    · exact hzero x
    · change Fields.value X (χ - Modulation.modulate χ hχ τ.val) x = 0
      rw [Modulation.value_sub hX, Modulation.value_modulate, τ.property x, sub_self]
  obtain ⟨ξ, hξ, hroot⟩ := exists_common_zero hX hχ hne m hm g hg hz
  have hd : ((‖ξ‖^2 - h^2 : ℝ) : ℂ) = 0 := hroot none
  refine ⟨ξ, hξ, (sq_eq_sq₀ (norm_nonneg ξ) hh).mp
    (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hd)), ?_⟩
  intro τ hτ
  have hw : 1 - star (Window.wave τ ξ) = 0 := hroot (some ⟨τ, hτ⟩)
  simpa using congrArg star (sub_eq_zero.mp hw).symm

/-- One frequency of norm `h` has phase one at every period of the field. -/
theorem common_frequency {X : Marked} (hX : X.TranslationBounded)
    {h : ℝ} (hh : 0 ≤ h) {χ ψ : Fields.Test} (hχ : HasCompactSupport χ)
    (hψ : ∀ ξ : Plane, ψ ξ = ((‖ξ‖^2 - h^2 : ℝ) : ℂ) * χ ξ)
    (hzero : ∀ x : Plane, Fields.value X ψ x = 0)
    (hne : ∃ x : Plane, Fields.value X χ x ≠ 0) :
    ∃ ξ : Plane, ‖ξ‖ = h ∧ ∀ τ : Plane,
      Function.Periodic (Fields.value X χ) τ → Window.wave τ ξ = 1 := by
  obtain ⟨ξ, _, hξ, hτ⟩ := common_frequency_mem_tsupport hX hh hχ hψ hzero hne
  exact ⟨ξ, hξ, hτ⟩

end MarkedGaps.FieldSupport
