-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Geometry
public import Layers.Definitions
public import Layers.Selection
public import Layers.ShortPair
public import Layers.Lens
public import Layers.DiskScaling
public import Layers.LossTests
public import Layers.Windows
public import Layers.Boundary

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter FourierTransform MeasureTheory Metric
open scoped InnerProductSpace Topology Classical SchwartzMap Matrix ComplexConjugate ENNReal
open scoped ComplexOrder ContDiff
open Sampling

namespace WeightLabel

variable {P : Type} {X : Config} {D : PlanarLayerDecomp X}

/-- The negative-exponent character, in cycles. -/
def wave (x ξ : E2) : ℂ := conj (Marks.chi x ξ)

@[simp] theorem norm_wave (x ξ : E2) : ‖wave x ξ‖ = 1 := by simp [wave]

theorem wave_cont (x : E2) : Continuous (wave x) := by
  unfold wave Marks.chi Marks.phase
  fun_prop

def amplitude (pos : P → E2) (c : P → ℂ) (s : Finset P) (ξ : E2) : ℂ :=
  ∑ i ∈ s, c i * wave (pos i) ξ

def power (pos : P → E2) (c : P → ℂ) (s : Finset P) (Z : ℝ) (ξ : E2) : ℝ :=
  ‖amplitude pos c s ξ‖ ^ 2 / Z

theorem power_cont (pos : P → E2) (c : P → ℂ) (s : Finset P) (Z : ℝ) :
    Continuous (power pos c s Z) := by
  have h := wave_cont
  unfold power amplitude
  fun_prop

/-- Fourier expansion on a finite section. Both endpoints stay in the section. -/
theorem expand_integral (pos : P → E2) (c : P → ℂ) (s : Finset P)
    {μ : Measure E2} {f : E2 → ℝ} (hf : Integrable f μ) :
    ((∫ ξ, f ξ * ‖amplitude pos c s ξ‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) *
        ∫ ξ, (f ξ : ℂ) * (wave (pos i) ξ * conj (wave (pos j) ξ)) ∂μ := by
  let g := fun (i j : P) (ξ : E2) => (f ξ : ℂ) * (wave (pos i) ξ * conj (wave (pos j) ξ))
  have hi (i j : P) : Integrable (fun ξ => c i * conj (c j) * g i j ξ) μ := by
    apply Integrable.const_mul
    have hm := wave_cont
    refine hf.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · unfold g
      exact hf.ofReal.aestronglyMeasurable.mul
        (((hm _).mul (hm _).star).aestronglyMeasurable)
    · simp [g]
  have he := integral_ofReal (μ := μ) (𝕜 := ℂ) (f := fun ξ => f ξ * ‖amplitude pos c s ξ‖ ^ 2)
  simp only [RCLike.ofReal_eq_complex_ofReal] at he
  rw [← he]
  have hξ (ξ : E2) :
      ((f ξ * ‖amplitude pos c s ξ‖ ^ 2 : ℝ) : ℂ) =
        ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * g i j ξ := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [amplitude, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold g
    ring
  simp_rw [hξ]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul, g]

abbrev B := ball (0 : E2) (1/2)

def K (x y : E2) : ℂ := ∫ ξ in B, wave y ξ * conj (wave x ξ)

theorem K_conj (x y : E2) : conj (K y x) = K x y := by
  rw [K, K, ← integral_conj]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

theorem K_diag (x : E2) : K x x = ((π / 4 : ℝ) : ℂ) := by
  simp only [K, Complex.mul_conj', norm_wave, Complex.ofReal_one, one_pow]
  rw [setIntegral_const, LossTests.disk_area 0 (by norm_num)]
  simp [Complex.real_smul]
  ring

def gram (pos : P → E2) (b : P → ℂ) : Matrix P P ℂ :=
  Matrix.of fun i j => conj (b i) * b j * K (pos i) (pos j)

theorem gram_hermitian (pos : P → E2) (b : P → ℂ) : (gram pos b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [gram, Matrix.of_apply, Complex.star_def, map_mul, starRingEnd_self_apply, K_conj]
  ring

section Finite
variable [Fintype P]

theorem gram_energy (pos : P → E2) (b v : P → ℂ) :
    star v ⬝ᵥ (gram pos b) *ᵥ v =
      ((ShortPair.energy pos Finset.univ (fun i => b i * v i) B : ℝ) : ℂ) := by
  have hi : Integrable (fun _ : E2 => (1 : ℝ)) (volume.restrict B) :=
    integrableOn_const measure_ball_lt_top.ne
  have h := expand_integral pos (fun i => b i * v i) Finset.univ hi
  simp only [one_mul, Complex.ofReal_one] at h
  refine Eq.trans ?_ h.symm
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
    gram, Matrix.of_apply, Finset.mul_sum, map_mul, K]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The full-map bound applies to a finite vector extended by zero. -/
def Bound (pos : P → E2) (w : P → ℝ) : Prop :=
  ∀ c : P → ℂ, ShortPair.energy pos Finset.univ c B ≤ ∑ i, (w i)⁻¹ * ‖c i‖ ^ 2

theorem gram_compl {pos : P → E2} {w : P → ℝ} (hw : ∀ i, 0 < w i)
    (h : Bound pos w) (b : P → ℂ) (hb : ∀ i, ‖b i‖ ^ 2 = w i) :
    (1 - gram pos b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (gram_hermitian pos b)) fun v => ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, gram_energy]
  have hsum : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.ofReal_sum,Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (Complex.mul_conj' _)
  rw [hsum, ← Complex.ofReal_sub, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im,
    sub_nonneg]
  refine ⟨?_, rfl⟩
  refine (h (fun i => b i * v i)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [norm_mul, mul_pow, hb, inv_mul_cancel_left₀ (hw i).ne']

end Finite

theorem lens_cont : Continuous (fun ξ : E2 => labelLens ‖ξ‖) := by
  unfold labelLens
  apply Continuous.if_le
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · intro x h
    simp [h]

theorem lens_compact : HasCompactSupport (fun ξ : E2 => labelLens ‖ξ‖) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun ξ hξ => ?_
  simp only [mem_closedBall,dist_zero_right] at hξ
  simp [labelLens, hξ]

theorem wave_sub (x u v : E2) : wave x (u - v) = wave x u * conj (wave x v) := by
  simp [wave, Marks.chi_sub]

theorem wave_diff (x y ξ : E2) : wave (x-y) ξ = wave x ξ * conj (wave y ξ) := by
  simp [wave, Marks.chi, inner_sub_right, mul_sub, Marks.phase_sub]

theorem wave_cross (x y u ξ : E2) :
    wave (x-y) u * conj (wave (x-y) (u-ξ)) = wave x ξ * conj (wave y ξ) := by
  rw [wave_sub, map_mul, starRingEnd_self_apply, ← mul_assoc, Complex.mul_conj', norm_wave]
  simp [wave_diff]


/-- The Fourier transform of the half-disk overlap is the product of
the two opposite disk kernels. This uses the sharp open disks directly. -/
theorem overlap_transform (hy : YHalfLens) (x y : E2) :
    (∫ ξ, (labelLens ‖ξ‖ : ℂ) * (wave x ξ * conj (wave y ξ))) =
      K x y * K y x := by
  let g := fun (z : E2) => B.indicator (wave z)
  have hg (z : E2) : Integrable (g z) := by
    apply (integrable_indicator_iff measurableSet_ball).mpr
    exact ((wave_cont z).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1/2))).mono_set ball_subset_closedBall
  have hk (v w : E2) : (∫ t, g (v-w) t) = K w v := by
    unfold g K
    rw [integral_indicator measurableSet_ball]
    simp only [wave_diff]
  let F := fun (u ξ : E2) => g (x-y) u * g (y-x) (u-ξ)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h := (measurePreserving_prod_sub (volume : Measure E2) volume).integrable_comp_of_integrable
      ((hg (x-y)).mul_prod (hg (y-x)).comp_neg)
    simp only [Function.comp_def, neg_sub] at h
    exact h
  have point (u ξ : E2) : F u ξ = (B ∩ ball ξ (1/2)).indicator
      (fun _ => wave x ξ * conj (wave y ξ)) u := by
    have hm : u-ξ ∈ B ↔ u ∈ ball ξ (1/2) := by
      simp only [B, mem_ball, dist_eq_norm, sub_zero]
    by_cases hu : u ∈ B
    · by_cases ht : u ∈ ball ξ (1/2)
      · simp only [F,g, Set.indicator_of_mem hu,Set.indicator_of_mem (hm.mpr ht),
          Set.indicator_of_mem (Set.mem_inter hu ht)]
        rw [show wave (y-x) (u-ξ) = conj (wave (x-y) (u-ξ)) by
          simp [wave_diff, mul_comm], wave_cross]
      · have hh : u ∉ B ∩ ball ξ (1/2) := fun h => ht h.2
        simp only [F, g, Set.indicator_of_notMem (mt hm.mp ht), Set.indicator_of_notMem hh,
          mul_zero]
    · simp [F,g,hu]
  have harea (ξ : E2) : (∫ u, F u ξ) =
      (labelLens ‖ξ‖ : ℂ) * (wave x ξ * conj (wave y ξ)) := by
    simp_rw [point]
    rw [integral_indicator (measurableSet_ball.inter measurableSet_ball),
      setIntegral_const, ← (equal_disks_of_half hy).1, LossTests.overlap_center]
    exact Complex.real_smul
  simp_rw [← harea]
  rw [← integral_integral_swap hi]
  have hin (u : E2) : (∫ ξ, F u ξ) = g (x-y) u * K x y := by
    unfold F
    rw [integral_const_mul, integral_sub_left_eq_self (g (y-x)) volume, hk]
  simp_rw [hin]
  rw [integral_mul_const, hk, mul_comm]

section FiniteTrace
variable [Fintype P]

theorem gram_trace (pos : P → E2) (w : P → ℝ) (hz : 0 < ∑ i, w i)
    (b : P → ℂ) (hb : ∀ i, ‖b i‖ ^ 2 = w i) :
    tau (∑ i, w i) (gram pos b) = π / 4 := by
  simp only [tau,Matrix.trace,Matrix.diag_apply,gram,Matrix.of_apply,K_diag,Complex.conj_mul',
    ← Complex.ofReal_pow,hb, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  field_simp

theorem gram_pair (hy : YHalfLens) (pos : P → E2) (w : P → ℝ) (hw : ∀ i, 0 < w i)
    (m : P → ℂ) (Z : ℝ) :
    tau Z (gram pos (fun i => (√(w i) : ℂ)) * gram pos (fun i => (√(w i) : ℂ) * m i)) =
    ∫ ξ, labelLens ‖ξ‖ * power pos (fun i => (w i : ℂ) * m i) Finset.univ Z ξ := by
  have h := expand_integral pos (fun i => (w i : ℂ) * m i) Finset.univ
    (lens_cont.integrable_of_hasCompactSupport (μ := volume) lens_compact)
  simp only [overlap_transform hy] at h
  simp only [power, ← mul_div_assoc, integral_div, tau]
  congr 1
  rw [← Complex.ofReal_re (∫ ξ, labelLens ‖ξ‖ *
    ‖amplitude pos (fun i => (w i : ℂ) * m i) Finset.univ ξ‖ ^ 2), h]
  apply congrArg Complex.re
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,gram,Matrix.of_apply,
    map_mul,Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs (i : P) : (√(w i) : ℂ) ^ 2 = w i := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (hw i).le]
  linear_combination (norm := ring)
    (↑(√(w j)) ^ 2 * m i * conj (m j) * K (pos i) (pos j) * K (pos j) (pos i)) * hs i +
    ((w i : ℂ) * m i * conj (m j) * K (pos i) (pos j) * K (pos j) (pos i)) * hs j

/-- No orthogonality is required between the ordinary and the marked map.
Each complement is positive separately, even on a finite section. -/
theorem finite_trace (hy : YHalfLens) {pos : P → E2} {w : P → ℝ}
    (hw : ∀ i, 0 < w i) (hz : 0 < ∑ i, w i) (h : Bound pos w)
    (m : P → ℂ) (hm : ∀ i, ‖m i‖ = 1) :
    π / 2 - Fintype.card P / (∑ i, w i) ≤
      ∫ ξ, labelLens ‖ξ‖ * power pos (fun i => (w i : ℂ) * m i) Finset.univ (∑ i, w i) ξ := by
  have ha (i : P) : ‖(√(w i) : ℂ)‖ ^ 2 = w i := by
    simp [Real.sq_sqrt (hw i).le]
  have hb (i : P) : ‖(√(w i) : ℂ) * m i‖ ^ 2 = w i := by
    rw [norm_mul, hm, mul_one, ha]
  have t := complementary_trace hz.le
    (gram_compl hw h _ ha) (gram_compl hw h _ hb)
  rw [gram_trace pos w hz _ ha, gram_trace pos w hz _ hb, tau_one,
    gram_pair hy pos w hw m] at t
  linarith only [t]

end FiniteTrace

/-- Exactly the adjoint estimate on half-disks, with the full set of
layers. No gap or estimate on any selected unweighted set is included. -/
def Full (D : PlanarLayerDecomp X) : Prop :=
  ∀ (z : E2) (s : Finset D.Layer) (c : D.Layer → ℂ),
    ShortPair.energy D.transverse s c (ball z (1/2)) ≤
      ∑ i ∈ s, (labelWeight D i)⁻¹ * ‖c i‖ ^ 2

theorem of_scalar (hs : ShortPair.ZScalarData) (hX : Exact X) (ha : Areas D 2) :
    ShortPair.LocalCounts D.transverse ∧ Full D := by
  obtain ⟨hc,hm,_⟩ := hs hX D ha
  refine ⟨hc,fun z s c => ?_⟩
  simpa only [labelWeight, inv_inv] using hm _ (ShortPair.ball_region z) s c

theorem weight_ge (ha : Areas D 2) (j : D.Layer) : 1 ≤ labelWeight D j := by
  have h : 0 < area2 (D.basis j) := abs_pos.mpr (det2_ne_zero_of_indep (D.indep j))
  exact (one_le_inv₀ (half_pos h)).mpr (by linarith only [ha j])

theorem weight_le (hs : Full D) (j : D.Layer) : labelWeight D j ≤ 2 := by
  have h := hs 0 {j} (fun _ => 1)
  simp only [ShortPair.energy, Finset.sum_singleton,one_mul,
    Complex.norm_conj, Marks.norm_chi, one_pow, norm_one, mul_one,
    setIntegral_const, smul_eq_mul] at h
  rw [LossTests.disk_area 0 (by norm_num),labelWeight,inv_inv] at h
  have h0 : 0 < area2 (D.basis j) := abs_pos.mpr (det2_ne_zero_of_indep (D.indep j))
  exact (inv_le_comm₀ (half_pos h0) (by norm_num)).mpr (by linarith only [h, pi_gt_three])

/-- Restriction works for any injection of occurrences. -/
theorem restrict_bound (hs : Full D) [Fintype P] (e : P ↪ D.Layer) :
    Bound (D.transverse ∘ e) (labelWeight D ∘ e) := by
  intro c
  let m := Function.extend e c (fun _ => (0:ℂ))
  have hm (i) : m (e i) = c i := e.injective.extend_apply _ _ _
  have h := hs 0 (Finset.univ.map e) m
  simpa only [ShortPair.energy, Finset.sum_map, hm, Function.comp_apply] using h

variable {pos : P → E2} {w : P → ℝ} {m : P → ℂ}

/-- Sampling on every finite vector in the selection with its actual weights. -/
def Adjoint (pos : P → E2) (w : P → ℝ) : Prop :=
  ∀ (z : E2) (s : Finset P) (c : P → ℂ),
    ShortPair.energy pos s c (ball z (1/2)) ≤ ∑ i ∈ s, (w i)⁻¹ * ‖c i‖ ^ 2

theorem restrict_adjoint (hs : Full D) (e : P ↪ D.Layer) :
    Adjoint (D.transverse ∘ e) (labelWeight D ∘ e) := by
  intro z s c
  let m := Function.extend e c (fun _ => (0:ℂ))
  have hm (i) : m (e i) = c i := e.injective.extend_apply _ _ _
  have h := hs z (s.map e) m
  simpa only [ShortPair.energy, Finset.sum_map, hm, Function.comp_apply] using h

def mass (w : P → ℝ) (s : Finset P) : ℝ := ∑ i ∈ s, w i

def coeff (w : P → ℝ) (m : P → ℂ) (i : P) : ℂ := w i * m i

theorem norm_coeff (hw : ∀ i, 1 ≤ w i) (hm : ∀ i, ‖m i‖ = 1) (i : P) :
    ‖coeff w m i‖ = w i := by
  simp [coeff,hm,abs_of_pos (lt_of_lt_of_le zero_lt_one (hw i))]

theorem card_le (hw : ∀ i, 1 ≤ w i) (s : Finset P) : (s.card : ℝ) ≤ mass w s := by
  simpa [mass] using (Finset.sum_le_sum (s := s) fun i _ => hw i)

theorem mass_pos (hw : ∀ i, 1 ≤ w i) {s : Finset P} (hne : s.Nonempty) :
    0 < mass w s :=
  lt_of_lt_of_le (by exact_mod_cast Finset.card_pos.mpr hne) (card_le hw s)

def density (pos : P → E2) (w : P → ℝ) (m : P → ℂ) (s : Finset P) :=
  power pos (coeff w m) s (mass w s)

theorem density_bound (hs : Adjoint pos w) (hw : ∀ i, 1 ≤ w i) (hm : ∀ i, ‖m i‖ = 1)
    {s : Finset P} (hne : s.Nonempty) (z : E2) :
    (∫ ξ in ball z (1/2), density pos w m s ξ) ≤ 1 := by
  unfold density power
  rw [integral_div, div_le_iff₀ (mass_pos hw hne),one_mul]
  refine (hs z s (coeff w m)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [norm_coeff hw hm, sq, inv_mul_cancel_left₀ (lt_of_lt_of_le zero_lt_one (hw i)).ne']

theorem section_trace (hy : YHalfLens) (hs : Full D) (ha : Areas D 2)
    (e : P ↪ D.Layer) (hm : ∀ i, ‖m i‖ = 1) {s : Finset P} (hne : s.Nonempty) :
    π / 2 - s.card / mass (labelWeight D ∘ e) s ≤
      ∫ ξ, labelLens ‖ξ‖ * density (D.transverse ∘ e) (labelWeight D ∘ e) m s ξ := by
  let t : s ↪ D.Layer := (⟨Subtype.val,Subtype.val_injective⟩ : s ↪ P).trans e
  have hz : 0 < ∑ i : s, labelWeight D (t i) := by
    rw [show (∑ i : s, labelWeight D (t i)) = mass (labelWeight D ∘ e) s from
      Finset.sum_coe_sort s (labelWeight D ∘ e)]
    exact mass_pos (fun _ => weight_ge ha _) hne
  have h := finite_trace hy (fun _ => lt_of_lt_of_le zero_lt_one (weight_ge ha _))
    hz (restrict_bound hs t) (fun i => m i.val) (fun i => hm _)
  have hZ := Finset.sum_coe_sort s (fun i => labelWeight D (e i))
  have hF (ξ : E2) := Finset.sum_coe_sort s
    (fun i => (labelWeight D (e i) : ℂ) * m i * wave (D.transverse (e i)) ξ)
  simpa only [t,Function.comp_apply,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,
    Fintype.card_coe, hZ, hF, power, amplitude, mass, density, coeff] using h

/-- A fixed integrable majorant also controls all translates by less than one. -/
theorem envelope (ψ : 𝓢(E2, ℂ)) :
    ∃ g : E2 → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      ∀ t x : E2, ‖x - t‖ < 1 → ‖ψ t‖ ≤ g x := by
  let A := (2 : ℝ) ^ 3 *
    ((Finset.Iic ((3,0) : ℕ × ℕ)).sup fun i => SchwartzMap.seminorm ℝ i.1 i.2) ψ
  have h (t : E2) : (1 + ‖t‖) ^ 3 * ‖ψ t‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (3,0))
        (k := 3) (n := 0) le_rfl le_rfl ψ t)
  have ha : 0 ≤ A := le_trans (by positivity) (h 0)
  refine ⟨fun x => (8 * A) * (1 + ‖x‖) ^ (-(3:ℝ)),
    Integrable.const_mul (integrable_one_add_norm ?_) _, fun x => by positivity, ?_⟩
  · norm_num [E2,finrank_euclideanSpace]
  intro t x hx
  have hb : 1 + ‖x‖ ≤ 2 * (1 + ‖t‖) := by
    linarith only [norm_sub_norm_le x t, hx, norm_nonneg t]
  dsimp only
  rw [Real.rpow_neg (by positivity),show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖ψ t‖ * (2 * (1 + ‖t‖)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 3) (norm_nonneg _)
    _ = 8 * ((1 + ‖t‖) ^ 3 * ‖ψ t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h t) (by norm_num)

/-- Uniform tail estimate on arbitrary finite sets. The shift is free and
the bound is independent of the number of sites in the section. -/
theorem tails (hc : ShortPair.LocalCounts pos) (ψ : 𝓢(E2, ℂ)) :
    ∃ A : ℝ → ℝ, Tendsto A atTop (𝓝 0) ∧ (∀ R, 0 ≤ A R) ∧
      ∀ (R : ℝ) (y : E2) (s : Finset P), (∀ i ∈ s, R ≤ ‖pos i - y‖) →
        ∑ i ∈ s, ‖ψ (pos i - y)‖ ≤ A R := by
  obtain ⟨N,hN⟩ := hc
  obtain ⟨g,hg,hg0,henv⟩ := envelope ψ
  let f := fun R : ℝ => (ball (0:E2) (R-1))ᶜ.indicator g
  have hf (R) : Integrable (f R) := hg.indicator measurableSet_ball.compl
  have hf0 (R x) : 0 ≤ f R x := Set.indicator_nonneg (fun y _ => hg0 y) _
  refine ⟨fun R => (N:ℝ) * ∫ x, f R x, ?_,
    fun R => mul_nonneg (by positivity) (integral_nonneg (hf0 R)), ?_⟩
  · have ht : Tendsto (fun R => ∫ x, f R x) atTop (𝓝 (∫ _ : E2, (0:ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence g
        (Eventually.of_forall fun R => (hf R).aestronglyMeasurable)
        (Eventually.of_forall fun R => Eventually.of_forall fun x => ?_) hg
        (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hf0 R x)]
        exact Set.indicator_le_self' (fun y _ => hg0 y) _
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (‖x‖ + 1)] with R hR
        have hm : x ∈ ball (0:E2) (R-1) := by
          rw [mem_ball,dist_zero_right]
          linarith
        exact (Set.indicator_of_notMem (not_not.mpr hm) _).symm
    simpa using ht.const_mul (N:ℝ)
  intro R y s hs
  let G := fun i : P => (ball (pos i - y) 1).indicator (f R)
  have hG (i) : Integrable (G i) := (hf R).indicator measurableSet_ball
  have hsite (i) (hi : i ∈ s) : ‖ψ (pos i - y)‖ ≤ ∫ x, G i x := by
    unfold G
    rw [integral_indicator measurableSet_ball]
    calc
      _ ≤ ∫ _ in ball (pos i - y) 1, ‖ψ (pos i - y)‖ := by
        rw [setIntegral_const, LossTests.disk_area _ (by norm_num), one_pow, mul_one,
          smul_eq_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) (by linarith only [pi_gt_three])
      _ ≤ _ := by
        refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne)
          (hf R).integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        rw [mem_ball, dist_eq_norm] at hx
        have hnot : x ∈ (ball (0:E2) (R-1))ᶜ := by
          rw [Set.mem_compl_iff,mem_ball,dist_zero_right,not_lt]
          linarith only [hs i hi, hx, norm_sub_norm_le (pos i - y) x, norm_sub_rev x (pos i - y)]
        rw [show f R x = g x from Set.indicator_of_mem hnot g]
        exact henv _ _ hx
  dsimp only
  refine (Finset.sum_le_sum hsite).trans ?_
  rw [← integral_finsetSum _ (fun i _ => hG i), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ fun i _ => hG i) ((hf R).const_mul _)
  intro x
  let t := s.filter fun i => x ∈ ball (pos i - y) 1
  have hcount : t.card ≤ N := by
    apply hN (x+y)
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    rw [mem_ball,dist_eq_norm,norm_sub_rev,sub_sub,add_comm y] at h
    exact h
  calc
    ∑ i ∈ s, G i x = ∑ _i ∈ t, f R x := by
      simp only [G,Set.indicator_apply,t,Finset.sum_filter]
    _ = (t.card : ℝ) * f R x := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (hf0 R x)

/-- A compactly supported smooth frequency test can be modulated at
any second endpoint without changing its support. -/
theorem modulated (f : ContDiffBump (0:E2)) (y : E2) :
    ∃ φ : 𝓢(E2, ℂ), HasCompactSupport φ ∧ tsupport φ ⊆ closedBall (0:E2) f.rOut ∧
      ∀ x, (𝓕 φ) x = ∫ ξ, (f ξ : ℂ) * wave (x-y) ξ := by
  let F := fun ξ : E2 => (f ξ : ℂ) * Marks.chi y ξ
  have hs : Function.support F ⊆ closedBall (0:E2) f.rOut := by
    intro ξ h
    by_contra hξ
    rw [mem_closedBall, not_le] at hξ
    apply h
    simp [F, f.zero_of_le_dist hξ.le]
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have hd : ContDiff ℝ ∞ F := by
    have hf : ContDiff ℝ ∞ (fun ξ : E2 => (f ξ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp f.contDiff
    apply hf.mul
    have h : ContDiff ℝ ∞ (fun ξ : E2 => 2 * π * ⟪ξ, y⟫_ℝ) :=
      contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
    exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp
  refine ⟨hc.toSchwartzMap hd, hc, closure_minimal hs isClosed_closedBall,fun x => ?_⟩
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  change Complex.exp _ * F ξ = (f ξ : ℂ) * wave (x-y) ξ
  rw [wave_diff]
  have hn : Complex.exp ((-2 * π * ⟪ξ,x⟫_ℝ : ℝ) * Complex.I) = wave x ξ := by
    rw [wave,Marks.chi,← Marks.phase_neg,neg_mul,neg_mul]
    rfl
  rw [hn]
  simp only [F,wave,starRingEnd_self_apply]
  ring

/-- The gap hypothesis refers to the weighted complex measure itself. -/
def Gap (pos : P → E2) (c : P → ℂ) (d : ℝ) : Prop :=
  ∀ φ : 𝓢(E2, ℂ), Test d φ → HasSum (fun i => c i * (𝓕 φ) (pos i)) 0

theorem test_kernel {c : P → ℂ} {d : ℝ} (hg : Gap pos c d)
    (f : ContDiffBump (0:E2)) (hf : f.rOut < √(1-d)) :
    ∃ ψ : 𝓢(E2, ℂ),
      (∀ y, HasSum (fun i => c i * ψ (pos i - y)) 0) ∧
      ∀ x y, (∫ ξ, (f ξ : ℂ) * (wave x ξ * conj (wave y ξ))) = ψ (x-y) := by
  obtain ⟨φ,_,_,hφ⟩ := modulated f 0
  simp only [sub_zero] at hφ
  refine ⟨𝓕 φ,fun y => ?_,fun x y => by simp_rw [hφ,wave_diff]⟩
  obtain ⟨u,hu,hs,he⟩ := modulated f y
  have ht : Test d u :=
    ⟨hu,hs.trans (closedBall_subset_ball
      (hf.trans_le (Real.sqrt_le_sqrt (le_max_right _ _))))⟩
  exact (hg u ht).congr_fun fun i => by rw [he,hφ]

theorem row_le {c : P → ℂ} (hc : ∀ i, ‖c i‖ ≤ 2)
    (ψ : 𝓢(E2, ℂ)) {A : ℝ → ℝ}
    (hA : ∀ R y (s : Finset P), (∀ i ∈ s, R ≤ ‖pos i - y‖) →
      ∑ i ∈ s, ‖ψ (pos i - y)‖ ≤ A R)
    {R : ℝ} {y : E2} {s : Finset P} (hs : ∀ i ∈ s, R ≤ ‖pos i - y‖) :
    ‖∑ i ∈ s, c i * ψ (pos i - y)‖ ≤ 2 * A R := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA R y s hs) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [norm_mul]; gcongr; exact hc _

/-- For an interior point the row equals minus the discarded tail. -/
theorem restored_row {c : P → ℂ} (hc : ∀ i, ‖c i‖ ≤ 2)
    (ψ : 𝓢(E2, ℂ)) {A : ℝ → ℝ}
    (hA : ∀ R y (s : Finset P), (∀ i ∈ s, R ≤ ‖pos i - y‖) →
      ∑ i ∈ s, ‖ψ (pos i - y)‖ ≤ A R)
    {R : ℝ} {y : E2} {s : Finset P} (hs : ∀ i ∉ s, R ≤ ‖pos i - y‖)
    (hg : HasSum (fun i => c i * ψ (pos i - y)) 0) :
    ‖∑ i ∈ s, c i * ψ (pos i - y)‖ ≤ 2 * A R := by
  let F := fun i => c i * ψ (pos i - y)
  have ht : Tendsto (fun t : Finset P => ∑ i ∈ t, F i) atTop (𝓝 0) := hg
  have h := (ht.sub_const (∑ i ∈ s, F i)).norm
  rw [zero_sub,norm_neg] at h
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [← Finset.sum_sdiff_eq_sub ht]
  exact row_le hc ψ hA fun i hi => hs i (Finset.mem_sdiff.mp hi).2

/-- Quantitative boundary comparison. An interior row costs the tail
at distance R. Only the inner rim pays the unrestricted bound. -/
theorem boundary_bound {c : P → ℂ} (hc : ∀ i, ‖c i‖ ≤ 2)
    (hw : ∀ i, 1 ≤ w i) (W : ShortPair.Windows pos)
    (ψ : 𝓢(E2, ℂ)) (hg : ∀ y, HasSum (fun i => c i * ψ (pos i - y)) 0)
    {A : ℝ → ℝ} (ha : ∀ R, 0 ≤ A R)
    (hA : ∀ R y (s : Finset P), (∀ i ∈ s, R ≤ ‖pos i - y‖) →
      ∑ i ∈ s, ‖ψ (pos i - y)‖ ≤ A R)
    (n : ℕ) (R : ℝ) :
    ‖∑ i ∈ W.S n, ∑ j ∈ W.S n,
      c i * conj (c j) * ψ (pos i - pos j)‖ / mass w (W.S n) ≤
      4 * A R + 4 * A 0 *
        ((ShortPair.rim pos (W.S n) (W.R n) R).card / ((W.S n).card : ℝ)) := by
  let s := W.S n
  let b := ShortPair.rim pos s (W.R n) R
  let row := fun j => ∑ i ∈ s, c i * ψ (pos i - pos j)
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (W.ne n)
  have hrow (j : P) :
      ‖row j‖ ≤ 2 * A R + (if W.R n - R ≤ ‖pos j‖ then 2 * A 0 else 0) := by
    split
    · have h := row_le (pos := pos) hc ψ hA (R := 0) (y := pos j) (s := s)
        (fun _ _ => norm_nonneg _)
      exact h.trans (le_add_of_nonneg_left (by have := ha R; positivity))
    · rename_i hj
      rw [add_zero]
      refine restored_row hc ψ hA ?_ (hg _)
      intro i hi
      have hni : W.R n ≤ ‖pos i‖ := le_of_not_gt fun hi' => hi ((W.disks n i).mpr hi')
      linarith only [hni,hj,norm_sub_norm_le (pos i) (pos j)]
  have hsum : (∑ j ∈ s, ‖conj (c j) * row j‖) ≤
      s.card * (4 * A R) + (b.card:ℝ) * (4 * A 0) := by
    calc
      _ ≤ ∑ j ∈ s, (4 * A R + (if W.R n - R ≤ ‖pos j‖ then 4 * A 0 else 0)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul,Complex.norm_conj]
        refine (mul_le_mul (hc j) (hrow j) (norm_nonneg _) (by norm_num)).trans ?_
        split <;> linarith
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, b, ShortPair.rim]
  have he :
      (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * ψ (pos i - pos j)) =
        ∑ j ∈ s, conj (c j) * row j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [row,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  calc
    _ ≤ ‖∑ j ∈ s, conj (c j) * row j‖ / s.card :=
      div_le_div_of_nonneg_left (norm_nonneg _) hn (card_le hw s)
    _ ≤ (s.card * (4 * A R) + (b.card:ℝ) * (4 * A 0)) / s.card :=
      div_le_div_of_nonneg_right ((norm_sum_le _ _).trans hsum) hn.le
    _ = 4 * A R + 4 * A 0 * ((b.card:ℝ) / s.card) := by field_simp

/-- In every smooth bump strictly inside the gap the limit is zero.
Take the window limit first and the tail radius to infinity second. -/
theorem zero_limit {d : ℝ} (hc : ShortPair.LocalCounts pos)
    (hw : ∀ i, 1 ≤ w i) (hupper : ∀ i, w i ≤ 2) (hm : ∀ i, ‖m i‖ = 1)
    (hg : Gap pos (coeff w m) d) (W : ShortPair.Windows pos)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (f : ContDiffBump (0:E2))
    (hf : f.rOut < √(1-d)) {l : ℝ}
    (hl : Tendsto (fun n => ∫ ξ, f ξ * density pos w m (W.S (k n)) ξ) atTop (𝓝 l)) :
    l = 0 := by
  obtain ⟨ψ,hg',hψ⟩ := test_kernel hg f hf
  obtain ⟨A,ht,ha,hA⟩ := tails hc ψ
  have hb (i) : ‖coeff w m i‖ ≤ 2 := (norm_coeff hw hm i).trans_le (hupper i)
  have hlim : Tendsto (fun R => 4 * A R) atTop (𝓝 0) := by simpa using ht.const_mul 4
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hsmall := ((W.boundary R hR).comp hk).const_mul (4 * A 0)
  have hu := hsmall.const_add (4 * A R)
  rw [mul_zero,add_zero] at hu
  refine le_of_tendsto_of_tendsto hl.norm hu (Eventually.of_forall fun n => ?_)
  let s := W.S (k n)
  have hi := expand_integral pos (coeff w m) s
    (f.continuous.integrable_of_hasCompactSupport (μ := volume) f.hasCompactSupport)
  simp only [hψ] at hi
  have he := congrArg (fun z : ℂ => ‖z‖) hi
  simp only [Complex.norm_real] at he
  change ‖∫ ξ, f ξ * power pos (coeff w m) s (mass w s) ξ‖ ≤ _
  simp only [power, ← mul_div_assoc,integral_div,norm_div, he,
    Real.norm_of_nonneg (show 0 ≤ mass w s from (mass_pos hw (W.ne (k n))).le)]
  exact boundary_bound hb hw W ψ hg' ha hA (k n) R

/-- Compactness of continuous nonnegative densities with a uniform local
mass bound. No Fourier structure, cutoff, ratio or gap enters this premise. -/
def VagueCompactness : Prop :=
  ∀ p : ℕ → E2 → ℝ, (∀ n, Continuous (p n)) → (∀ n ξ, 0 ≤ p n ξ) →
    (∀ n z, (∫ ξ in ball z (1/2), p n ξ) ≤ 1) →
    ∃ (k : ℕ → ℕ) (η : Measure E2), StrictMono k ∧ IsLocallyFiniteMeasure η ∧
      ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => ∫ ξ, f ξ * p (k n) ξ) atTop (𝓝 (∫ ξ, f ξ ∂η))

/-- Apply the plane compactness theorem to the measures with the prescribed
densities. This is independent of the label and of the choice of windows. -/
theorem vague_compactness : VagueCompactness := by
  intro p hp hn hb
  let μ := fun n => (volume : Measure E2).withDensity (fun ξ => ENNReal.ofReal (p n ξ))
  have he (n) {E : Set E2} (hE : MeasurableSet E) (hB : Bornology.IsBounded E) :
      μ n E = ENNReal.ofReal (∫ ξ in E, p n ξ) := by
    have hi : IntegrableOn (p n) E :=
      ((hp n).continuousOn.integrableOn_compact hB.isCompact_closure).mono_set subset_closure
    rw [show μ n = _ from rfl, withDensity_apply _ hE,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (hn n))]
  have hloc (n) : IsLocallyFiniteMeasure (μ n) := by
    have : IsFiniteMeasureOnCompacts (μ n) := by
      constructor
      intro K hK
      rw [he n hK.measurableSet hK.isBounded]
      exact ENNReal.ofReal_lt_top
    exact isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
  have hball (n z) : μ n (ball z (1/2)) ≤ 4 := by
    rw [he n measurableSet_ball isBounded_ball]
    exact (ENNReal.ofReal_le_ofReal (hb n z)).trans (by norm_num)
  obtain ⟨k,η,hk,hη,hlim⟩ := Boundary.vagueCompactness μ hloc hball
  refine ⟨k,η,hk,hη,fun f hf hfc => ?_⟩
  refine (hlim f hf hfc).congr' (Eventually.of_forall fun n => ?_)
  change (∫ ξ, f ξ ∂μ (k n)) = _
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul
    ((hp (k n)).measurable.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _ _), smul_eq_mul, mul_comm]

/-- On a ball it is enough to test smooth bumps supported strictly inside. -/
theorem ball_bound {η : Measure E2} [IsLocallyFiniteMeasure η]
    (z : E2) {r : ℝ} {b : ℝ≥0∞}
    (h : ∀ f : ContDiffBump z, f.rOut < r → ENNReal.ofReal (∫ ξ, f ξ ∂η) ≤ b) :
    η (ball z r) ≤ b := by
  rw [isOpen_ball.measure_eq_iSup_isCompact η]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hkc => ?_
  rcases K.eq_empty_or_nonempty with he|hne
  · simp [he]
  obtain ⟨x,hx,hmax⟩ := hkc.exists_isMaxOn hne (continuous_id.dist continuous_const :
    Continuous (fun a : E2 => dist a z)).continuousOn
  obtain ⟨a,ha,ha'⟩ := exists_between (mem_ball.mp (hk hx))
  obtain ⟨u,hu,hu'⟩ := exists_between ha'
  let f : ContDiffBump z := ⟨a,u,lt_of_le_of_lt dist_nonneg ha,hu⟩
  refine le_trans ?_ (h f hu')
  apply (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).measure_le_integral
    (Eventually.of_forall fun _ => f.nonneg)
  intro y hy
  exact (f.one_of_mem_closedBall (mem_closedBall.mpr ((hmax hy).trans ha.le))).ge

theorem half_limit {p : ℕ → E2 → ℝ} (hp : ∀ n, Continuous (p n))
    (hn : ∀ n ξ, 0 ≤ p n ξ) (hb : ∀ n z, (∫ ξ in ball z (1/2), p n ξ) ≤ 1)
    {η : Measure E2} [IsLocallyFiniteMeasure η]
    (ht : ∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun n => ∫ ξ, f ξ * p n ξ) atTop (𝓝 (∫ ξ, f ξ ∂η))) (z : E2) :
    η (ball z (1/2)) ≤ 1 := by
  refine ball_bound z fun f hf => ?_
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  refine le_of_tendsto (ht f f.continuous f.hasCompactSupport)
    (Eventually.of_forall fun n => ?_)
  refine le_trans ?_ (hb n z)
  have hi : IntegrableOn (p n) (ball z (1/2)) :=
    ((hp n).continuousOn.integrableOn_compact
      (isCompact_closedBall z (1/2))).mono_set ball_subset_closedBall
  rw [← integral_indicator measurableSet_ball]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg f.nonneg (hn n x))
    ((integrable_indicator_iff measurableSet_ball).mpr hi) (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases h : x ∈ ball z (1/2)
  · rw [Set.indicator_of_mem h]
    exact mul_le_of_le_one_left (hn n x) f.le_one
  · rw [Set.indicator_of_notMem h,f.zero_of_le_dist
      (hf.le.trans (not_lt.mp (mt mem_ball.mpr h))),zero_mul]

/-- Pass to one subsequence for the power and the identity trace.
The measures tested by the half-disk, gap and product limits agree. -/
theorem extract
    (hc : ShortPair.LocalCounts pos) (hs : Adjoint pos w)
    (hw : ∀ i, 1 ≤ w i) (hupper : ∀ i, w i ≤ 2) (hm : ∀ i, ‖m i‖ = 1)
    {d : ℝ} (hg : Gap pos (coeff w m) d) (W : ShortPair.Windows pos)
    (htrace : ∀ s : Finset P, s.Nonempty → π/2 - s.card / mass w s ≤
      ∫ ξ, labelLens ‖ξ‖ * density pos w m s ξ) :
    ∃ (k : ℕ → ℕ) (U : ℝ) (η : Measure E2), StrictMono k ∧ U ∈ Set.Icc (0:ℝ) 1 ∧
      Tendsto (fun n => (W.S (k n)).card / mass w (W.S (k n))) atTop (𝓝 U) ∧
      (∀ f : E2 → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => ∫ ξ, f ξ * density pos w m (W.S (k n)) ξ)
          atTop (𝓝 (∫ ξ, f ξ ∂η))) ∧
      η (ball 0 (√(1-d))) = 0 ∧ (∀ z, η (ball z (1/2)) ≤ 1) ∧
      π/2 - U ≤ ∫ ξ, labelLens ‖ξ‖ ∂η := by
  let p := fun n => density pos w m (W.S n)
  have hp (n) : Continuous (p n) := power_cont _ _ _ _
  have hn (n ξ) : 0 ≤ p n ξ :=
    div_nonneg (sq_nonneg _) (mass_pos hw (W.ne n)).le
  have hb (n z) : (∫ ξ in ball z (1/2), p n ξ) ≤ 1 := density_bound hs hw hm (W.ne n) z
  obtain ⟨j,η,hj,hη,ht⟩ := vague_compactness p hp hn hb
  let : IsLocallyFiniteMeasure η := hη
  let q := fun n => ((W.S (j n)).card : ℝ) / mass w (W.S (j n))
  have hq (n) : q n ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by positivity) (mass_pos hw (W.ne _)).le,
      (div_le_one (mass_pos hw (W.ne _))).mpr (card_le hw _)⟩
  obtain ⟨U,hU,l,hl,hu⟩ := isCompact_Icc.tendsto_subseq hq
  refine ⟨j ∘ l,U,η,hj.comp hl,hU,hu,
    fun f h h' => (ht f h h').comp hl.tendsto_atTop,?_,?_,?_⟩
  · refine le_bot_iff.mp (ball_bound 0 fun f hf => ?_)
    rw [zero_limit hc hw hupper hm hg W hj.tendsto_atTop f hf
      (ht f f.continuous f.hasCompactSupport), ENNReal.ofReal_zero]
    exact le_rfl
  · exact half_limit (fun n => hp (j n)) (fun n => hn (j n)) (fun n => hb (j n)) ht
  · exact le_of_tendsto_of_tendsto (hu.const_sub (π/2))
      ((ht _ lens_cont lens_compact).comp hl.tendsto_atTop)
      (Eventually.of_forall fun n => htrace _ (W.ne (j (l n))))

def inclusion (D : PlanarLayerDecomp X) (a : E2) : Carries D a ↪ D.Layer :=
  ⟨Subtype.val, Subtype.val_injective⟩

def marks (D : PlanarLayerDecomp X) (a : E2) (i : Carries D a) :=
  Marks.chi (D.offset i.val) a

theorem carrier_gap (hH : Horizontal) (hx : Exact X) (ha : Areas D 2)
    {a : E2} (h0 : a ≠ 0) (h1 : ‖a‖ < 1) :
    Gap (D.transverse ∘ inclusion D a)
      (coeff (labelWeight D ∘ inclusion D a) (marks D a)) (‖a‖ ^ 2) := by
  intro φ hφ
  refine ((hH hx D ha φ).2 a h0 h1 hφ).congr_fun fun i => ?_
  simp only [marks,coeff,labelWeight,inclusion,Function.comp_apply,
    Function.Embedding.coeFn_mk, Complex.ofReal_inv]
  ring

theorem carrier_power (D : PlanarLayerDecomp X) (a : E2) (s : Finset (Carries D a)) :
    labelPower D a (s.map (inclusion D a)) =
      density (D.transverse ∘ inclusion D a) (labelWeight D ∘ inclusion D a) (marks D a) s := by
  funext ξ
  simp only [labelPower,Finset.sum_map,density,power,mass,amplitude,coeff,marks,wave,
    inclusion, Function.comp_apply, Function.Embedding.coeFn_mk]
  congr 2
  apply congrArg (fun z : ℂ => ‖z‖)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub]
  change _ * Marks.phase (_ - _) = _
  rw [Marks.phase_sub,← mul_assoc]
  rfl

theorem carrier_counts (hc : ShortPair.LocalCounts D.transverse) (a : E2) :
    ShortPair.LocalCounts (D.transverse ∘ inclusion D a) := by
  obtain ⟨N,hN⟩ := hc
  refine ⟨N,fun z s hs => ?_⟩
  rw [← Finset.card_map (f := inclusion D a)]
  apply hN z
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact hs j hj

/-- Z II:52,76, restricted to the full-map hypotheses actually used here. -/
def FullInput : Prop :=
  ∀ {X : Config}, Exact X → ∀ D : PlanarLayerDecomp X, Areas D 2 →
    ShortPair.LocalCounts D.transverse ∧ Full D

end WeightLabel

open WeightLabel in
/-- Z II:52–84 for every nonzero occurring reciprocal vector of length less
than one. The only use of the length bound is in horizontal extraction.
In particular neither the disk estimates nor the trace comparison uses
the subsequent equality case at squared length one half. -/
theorem weighted_label_sampling (hH : Horizontal) (hF : FullInput)
    (hY : YHalfLens) :
    ZLabelSampling := by
  intro X hx D ha i a hlabel h1
  let e := inclusion D a
  let pos := D.transverse ∘ e
  let w := labelWeight D ∘ e
  let m := marks D a
  have hw (j) : 1 ≤ w j := weight_ge ha _
  have hm (j) : ‖m j‖ = 1 := Marks.norm_chi _ _
  obtain ⟨hc,hs⟩ := hF hx D ha
  have hp : ShortPair.LocalCounts pos := carrier_counts hc a
  obtain ⟨W⟩ := ShortPair.z_disks pos ⟨⟨i,hlabel.1⟩⟩ hp
  have hg := carrier_gap hH hx ha hlabel.2 h1
  obtain ⟨k,U,η,hk,_,hU,ht,hg',hh,hl⟩ :=
    extract hp (restrict_adjoint hs e) hw (fun _ => weight_le hs _) hm hg W
      (fun _ h => section_trace hY hs ha e hm h)
  let S := fun n => (W.S (k n)).map e
  have hZ (n) : (∑ i ∈ S n, labelWeight D i) = WeightLabel.mass w (W.S (k n)) :=
    Finset.sum_map _ _ _
  refine ⟨⟨W.R ∘ k,S,U,η,W.grows.comp hk.tendsto_atTop,?_,?_,?_,?_,hg',hh,hl⟩⟩
  · intro n j
    constructor
    · intro hj
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hj
      exact ⟨p.property,(W.disks _ _).mp hp⟩
    · rintro ⟨hj,hj'⟩
      exact Finset.mem_map.mpr ⟨⟨j,hj⟩,(W.disks _ _).mpr hj',rfl⟩
  · intro n
    rw [hZ]
    exact mass_pos hw (W.ne _)
  · simp only [hZ,S,Finset.card_map]
    exact hU
  · intro f h h'
    simp only [S,e,carrier_power]
    exact ht f h h'

/-- Adapter for the scalar input already used in the repeated-short branch.
Only its local counts and the adjoint bound on half-disks are used. -/
theorem zLabelSampling (hH : Horizontal) (hs : ShortPair.ZScalarData)
    (hY : YHalfLens) :
    ZLabelSampling :=
  weighted_label_sampling hH (fun hx _ ha => WeightLabel.of_scalar hs hx ha) hY

end Layers
