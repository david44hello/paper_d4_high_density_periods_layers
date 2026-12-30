-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Rotations.Defs
public import Rotations.PartII_Subfamily
public import Rotations.PartIII_Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# Part II.3: Recovering unselected positions and proof of Theorem 2
Version 1.00. Roots the configuration at a random selected site in `S ∩ B_n`, passes to a
weak/vague limit, applies the sampling isometry `L²` identity on `B_M` (covering unselected
sites as well) and angular harmonics to force all transverse sites into one simple square
or triangular lattice translate of density `≤ 1`, and finishes via companion paper K (Part II) and
companion paper H (Theorem 2).
-/

@[expose] public section
noncomputable section

namespace RotationsPlanar.PartIIRecovery

open Real MeasureTheory Filter FourierTransform RotationsPlanar.PartIISubfamily
open RotationsPlanar.PartIIHorizontal
open scoped InnerProductSpace Matrix SchwartzMap Topology ENNReal Classical

private def turn (k : ℕ) : E2 ≃ₗᵢ[ℝ] E2 :=
  rot2 (if k = 4 then Real.pi / 2 else Real.pi - Real.pi / 3)

private def frequencies (k : ℕ) (z : E2) : Fin 3 → E2 :=
  ![turn k z, z, turn k (turn k z)]

private def wave (q z : E2) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪q, z⟫_ℝ : ℂ))

private lemma norm_wave (q z : E2) : ‖wave q z‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma continuous_wave (z : E2) : Continuous (fun q => wave q z) := by
  unfold wave
  fun_prop

private lemma integer_of_wave_eq {q z w : E2} (h : wave q z = wave q w) :
    ∃ m : ℤ, ⟪q, z - w⟫_ℝ = (m : ℝ) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : Complex.exp (c * (⟪q, z⟫_ℝ : ℂ) - c * (⟪q, w⟫_ℝ : ℂ)) = 1 := by
    rw [Complex.exp_sub]
    change wave q z / wave q w = 1
    rw [h]
    exact div_self (Complex.exp_ne_zero _)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨m, ?_⟩
  rw [inner_sub_right]
  apply Complex.ofReal_injective
  push_cast
  apply mul_left_cancel₀ hc
  rw [mul_sub, hm]
  dsimp [c]
  ring

private lemma independent_of_det_ne {b : Frame2} (hd : det2 b ≠ 0) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have h₀ : g 0 * b 0 0 + g 1 * b 1 0 = 0 := by
    simpa using congrArg (fun x : E2 => x 0) hg
  have h₁ : g 0 * b 0 1 + g 1 * b 1 1 = 0 := by
    simpa using congrArg (fun x : E2 => x 1) hg
  have hi : g i * det2 b = 0 := by
    unfold det2
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · linear_combination b 1 1 * h₀ - b 1 0 * h₁
    · linear_combination b 0 0 * h₁ - b 0 1 * h₀
  exact (mul_eq_zero.mp hi).resolve_right hd

private lemma coord_norm_sq (x : E2) :
    x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma turn_det {k : ℕ} {h t : ℝ}
    (hkht : (k = 4 ∧ h = 1 / Real.sqrt 2 ∧ t = 1 / 2) ∨
            (k = 3 ∧ h = 1 / Real.sqrt 3 ∧ t = 1 / Real.sqrt 12))
    {z : E2} (hz : ‖z‖ = h) :
    let b : Frame2 := ![z - turn k z, turn k z - turn k (turn k z)]
    0 < det2 b ∧ det2 b ≤ 1 := by
  let θ := if k = 4 then Real.pi / 2 else Real.pi - Real.pi / 3
  let u := z - turn k z
  have hu :
      u 0 ^ 2 + u 1 ^ 2 =
        2 * (1 - Real.cos θ) * (z 0 ^ 2 + z 1 ^ 2) := by
    change
      (z 0 - (Real.cos θ * z 0 - Real.sin θ * z 1)) ^ 2 +
        (z 1 - (Real.sin θ * z 0 + Real.cos θ * z 1)) ^ 2 =
        2 * (1 - Real.cos θ) * (z 0 ^ 2 + z 1 ^ 2)
    linear_combination
      (z 0 ^ 2 + z 1 ^ 2) * (Real.cos_sq_add_sin_sq θ)
  have hu1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [hu, coord_norm_sq, hz]
    rcases hkht with ⟨hk, hh, _⟩ | ⟨hk, hh, _⟩
    · simp only [θ, hk, if_true, Real.cos_pi_div_two, hh]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · simp only [θ, hk, show (3 : ℕ) ≠ 4 by decide, if_false,
        Real.cos_pi_sub, Real.cos_pi_div_three, hh]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
  have hs : 0 < Real.sin θ := by
    rcases hkht with ⟨hk, _, _⟩ | ⟨hk, _, _⟩
    · simp [θ, hk, Real.sin_pi_div_two]
    · simp only [θ, hk, show (3 : ℕ) ≠ 4 by decide, if_false,
        Real.sin_pi_sub, Real.sin_pi_div_three]
      positivity
  have hd : det2 ![u, turn k u] =
      Real.sin θ * (u 0 ^ 2 + u 1 ^ 2) := by
    change
      u 0 * (Real.sin θ * u 0 + Real.cos θ * u 1) -
        u 1 * (Real.cos θ * u 0 - Real.sin θ * u 1) =
          Real.sin θ * (u 0 ^ 2 + u 1 ^ 2)
    ring
  have hv : turn k z - turn k (turn k z) = turn k u :=
    (map_sub (turn k) z (turn k z)).symm
  change 0 < det2 ![u, turn k z - turn k (turn k z)] ∧
    det2 ![u, turn k z - turn k (turn k z)] ≤ 1
  rw [hv, hd, hu1, mul_one]
  exact ⟨hs, Real.sin_le_one θ⟩

private lemma dual_frame_of_phases {k : ℕ} {h t : ℝ}
    (hkht : (k = 4 ∧ h = 1 / Real.sqrt 2 ∧ t = 1 / 2) ∨
            (k = 3 ∧ h = 1 / Real.sqrt 3 ∧ t = 1 / Real.sqrt 12))
    {z : E2} (hz : ‖z‖ = h) :
    ∃ bT : Frame2, LinearIndependent ℝ bT ∧ 1 ≤ area2 bT ∧
      ∀ q : E2, (∀ i : Fin 3,
        wave q (frequencies k z i) = wave q (frequencies k z 0)) →
        q ∈ Lattice2 bT := by
  let b : Frame2 := ![z - turn k z, turn k z - turn k (turn k z)]
  have hd : 0 < det2 b ∧ det2 b ≤ 1 := turn_det hkht hz
  have hi := independent_of_det_ne hd.1.ne'
  obtain ⟨hi', hlat, harea, _⟩ := dualBasis2_spec b hi
  refine ⟨dualBasis2 b, hi', ?_, ?_⟩
  · rw [harea, area2, abs_of_pos hd.1, ← one_div]
    exact (le_div_iff₀ hd.1).mpr (by simpa using hd.2)
  · intro q hq
    have h₀ : wave q z = wave q (turn k z) := hq 1
    have h₁ : wave q (turn k z) = wave q (turn k (turn k z)) :=
      (hq 2).symm
    obtain ⟨m₀, hm₀⟩ := integer_of_wave_eq h₀
    obtain ⟨m₁, hm₁⟩ := integer_of_wave_eq h₁
    have hm₀' : ⟪q, b 0⟫_ℝ = (m₀ : ℝ) := hm₀
    have hm₁' : ⟪q, b 1⟫_ℝ = (m₁ : ℝ) := hm₁
    rw [hlat]
    intro n
    refine ⟨n 0 * m₀ + n 1 * m₁, ?_⟩
    rw [shift2, inner_add_right, inner_smul_right, inner_smul_right, hm₀', hm₁']
    push_cast
    ring

private def EnergyLe {ι : Type} (f : ι → ℝ) (a : ℝ) : Prop :=
  ∀ s : Finset ι, (∑ i ∈ s, f i ^ 2) ≤ a

private lemma energy_mono {ι : Type} {f : ι → ℝ} {a b : ℝ}
    (hf : EnergyLe f a) (hab : a ≤ b) : EnergyLe f b :=
  fun s => (hf s).trans hab

private lemma energy_add {ι : Type} {f g : ι → ℝ} {a b : ℝ}
    (hf : EnergyLe f a) (hg : EnergyLe g b) :
    EnergyLe (fun i => f i + g i) (2 * (a + b)) := by
  intro s
  calc
    (∑ i ∈ s, (f i + g i) ^ 2) ≤
        ∑ i ∈ s, 2 * (f i ^ 2 + g i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (f i - g i)]
    _ = 2 * ((∑ i ∈ s, f i ^ 2) + ∑ i ∈ s, g i ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (a + b) := by
      linarith only [hf s, hg s]

private lemma energy_three {ι : Type} {f : Fin 3 → ι → ℝ} {a : ℝ}
    (hf : ∀ i, EnergyLe (f i) a) :
    EnergyLe (fun l => f 0 l + f 1 l + f 2 l) (10 * a) := by
  apply energy_mono (energy_add (energy_add (hf 0) (hf 1)) (hf 2))
  linarith

private lemma phase_penalty {a b c d u v : ℂ} {x y ε : ℝ}
    (hε : 0 < ε) (hu : ‖u‖ = 1) (hsep : ε ≤ ‖u - v‖)
    (hab : ‖b - a‖ ≤ x) (hcd : ‖d - c‖ ≤ y)
    (hac : ‖c - v * a‖ ≤ x) (hbd : ‖d - u * b‖ ≤ x) :
    ε ^ 2 * ‖a‖ ^ 2 ≤ 18 * (x ^ 2 + y ^ 2) := by
  have h₁ : ‖u * (a - b)‖ ≤ x := by
    rw [norm_mul, hu, one_mul, norm_sub_rev]
    exact hab
  have h₂ : ‖u * b - d‖ ≤ x := by
    rw [norm_sub_rev]
    exact hbd
  have he : ε * ‖a‖ ≤ 3 * x + y := by
    calc
      ε * ‖a‖ ≤ ‖u - v‖ * ‖a‖ :=
        mul_le_mul_of_nonneg_right hsep (norm_nonneg _)
      _ = ‖(u - v) * a‖ := (norm_mul _ _).symm
      _ = ‖u * (a - b) + (u * b - d) + (d - c) + (c - v * a)‖ := by
        congr 1
        ring
      _ ≤ 3 * x + y := by
        linarith only [h₁, h₂, hcd, hac,
          norm_add_le (u * (a - b)) (u * b - d),
          norm_add_le (u * (a - b) + (u * b - d)) (d - c),
          norm_add_le (u * (a - b) + (u * b - d) + (d - c)) (c - v * a)]
  have hs := pow_le_pow_left₀ (mul_nonneg hε.le (norm_nonneg _)) he 2
  rw [mul_pow] at hs
  nlinarith only [hs, sq_nonneg (3 * x - y), sq_nonneg y]

section LocalCounts

variable {X : Config} {D : PlanarLayerDecomp X}

private lemma count_in_ball (td : TransverseData D) (M : ℝ) :
    ∃ B : ℕ, ∀ (l : D.Layer) (s : Finset D.Layer),
      (∀ r ∈ s, ‖D.transverse l - D.transverse r‖ ≤ M) →
      s.card ≤ B := by
  obtain ⟨N, hN⟩ := td.local_count
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : E2) M).elim_finite_subcover
    (fun x : E2 => Metric.ball x 1) (fun _ => Metric.isOpen_ball)
    (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self one_pos⟩)
  refine ⟨t.card * N, ?_⟩
  intro l s hs
  let F : E2 → Finset D.Layer := fun x =>
    (td.local_finite (1 + ‖-(x + D.transverse l)‖)).toFinset.filter
      (fun r => ‖D.transverse r + -(x + D.transverse l)‖ < 1)
  have hF : ∀ x, (F x).card ≤ N := fun x => hN (-(x + D.transverse l))
  have hsub : s ⊆ t.biUnion F := by
    intro r hr
    have hmem : D.transverse r - D.transverse l ∈
        Metric.closedBall (0 : E2) M := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev]
      exact hs r hr
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht hmem)
    obtain ⟨hxt, hball⟩ := Set.mem_iUnion.mp hx
    have hclose : ‖D.transverse r + -(x + D.transverse l)‖ < 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hball
      rw [show D.transverse r + -(x + D.transverse l) =
        D.transverse r - D.transverse l - x by abel]
      exact hball
    refine Finset.mem_biUnion.mpr ⟨x, hxt, Finset.mem_filter.mpr ⟨?_, hclose⟩⟩
    rw [Set.Finite.mem_toFinset]
    change ‖D.transverse r‖ < 1 + ‖-(x + D.transverse l)‖
    calc
      ‖D.transverse r‖ =
          ‖D.transverse r + -(x + D.transverse l) - -(x + D.transverse l)‖ := by
        rw [add_sub_cancel_right]
      _ ≤ ‖D.transverse r + -(x + D.transverse l)‖ +
          ‖-(x + D.transverse l)‖ := norm_sub_le _ _
      _ < _ := by linarith
  calc
    s.card ≤ (t.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ t, (F x).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ t, N := Finset.sum_le_sum (fun x _ => hF x)
    _ = t.card * N := by simp

private lemma energy_pullback (M : ℝ) (B : ℕ)
    (hB : ∀ (l : D.Layer) (s : Finset D.Layer),
      (∀ r ∈ s, ‖D.transverse l - D.transverse r‖ ≤ M) → s.card ≤ B)
    (f : D.Layer → D.Layer)
    (hf : ∀ r, ‖D.transverse (f r) - D.transverse r‖ ≤ M)
    {e : D.Layer → ℝ} {a : ℝ} (he : EnergyLe e a) :
    EnergyLe (fun r => e (f r)) ((B : ℝ) * a) := by
  intro s
  calc
    (∑ r ∈ s, e (f r) ^ 2) =
        ∑ j ∈ s.image f, ∑ r ∈ s.filter (fun r => f r = j), e j ^ 2 := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r hr
      simp [Finset.mem_image_of_mem f hr]
    _ ≤ ∑ j ∈ s.image f, (B : ℝ) * e j ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hj : (s.filter (fun r => f r = j)).card ≤ B := by
        apply hB j
        intro r hr
        rw [← (Finset.mem_filter.mp hr).2]
        exact hf r
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sq_nonneg _)
    _ = (B : ℝ) * ∑ j ∈ s.image f, e j ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (B : ℝ) * a :=
      mul_le_mul_of_nonneg_left (he (s.image f)) (Nat.cast_nonneg _)

private lemma select_root (td : TransverseData D) (M ε : ℝ) (hε : 0 < ε)
    (ζ : Fin 3 → E2)
    (hpacket : ∀ δ : ℝ, 0 < δ →
      ∃ (A : Fin 3 → D.Layer → ℂ) (e : D.Layer → ℝ) (s : Finset D.Layer),
        0 < (∑ r ∈ s, ‖A 0 r‖ ^ 2) ∧
        EnergyLe e (δ * ∑ r ∈ s, ‖A 0 r‖ ^ 2) ∧
        (∀ i r, ‖A i r - A 0 r‖ ≤ e r) ∧
        (∀ i r l, ‖D.transverse l - D.transverse r‖ ≤ M →
          ‖A i l - wave (D.transverse l - D.transverse r) (ζ i) * A i r‖ ≤ e r)) :
    ∃ r : D.Layer, ∀ l, ‖D.transverse l - D.transverse r‖ ≤ M →
      ∀ i, ‖wave (D.transverse l - D.transverse r) (ζ i) -
        wave (D.transverse l - D.transverse r) (ζ 0)‖ < ε := by
  obtain ⟨B, hB⟩ := count_in_ball td M
  let δ := ε ^ 2 / (36 * (1 + (B : ℝ)))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A, e, s, hs, he, hsame, hmove⟩ := hpacket δ hδ
  by_contra! hbad
  choose f hf hdiff using hbad
  have hp : ∀ r, ε ^ 2 * ‖A 0 r‖ ^ 2 ≤
      18 * (e r ^ 2 + e (f r) ^ 2) := by
    intro r
    obtain ⟨i, hi⟩ := hdiff r
    exact phase_penalty hε (norm_wave _ _) hi
      (hsame i r) (hsame i (f r)) (hmove 0 r (f r) (hf r))
      (hmove i r (f r) (hf r))
  have hef := energy_pullback M B hB f hf he
  let m := ∑ r ∈ s, ‖A 0 r‖ ^ 2
  have hm : 0 < m := hs
  have hsum : ε ^ 2 * m ≤ 18 * (δ * m + (B : ℝ) * (δ * m)) := by
    calc
      ε ^ 2 * m = ∑ r ∈ s, ε ^ 2 * ‖A 0 r‖ ^ 2 := by
        unfold m
        rw [Finset.mul_sum]
      _ ≤ ∑ r ∈ s, 18 * (e r ^ 2 + e (f r) ^ 2) :=
        Finset.sum_le_sum (fun r _ => hp r)
      _ = 18 * ((∑ r ∈ s, e r ^ 2) + ∑ r ∈ s, e (f r) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 18 * (δ * m + (B : ℝ) * (δ * m)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (he s) (hef s)) (by norm_num)
  have hδeq : δ * (36 * (1 + (B : ℝ))) = ε ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  have hhalf : 18 * (δ * m + (B : ℝ) * (δ * m)) = ε ^ 2 * m / 2 := by
    rw [← hδeq]
    ring
  rw [hhalf] at hsum
  have hpos : 0 < ε ^ 2 * m := by positivity
  linarith

end LocalCounts

private def powerTest (f : 𝓢(E2, ℂ)) (ξ : E2) : ℝ := ‖f ξ‖ ^ 2

private def gainTest (f : 𝓢(E2, ℂ)) (ξ : E2) : ℝ :=
  2 * (f ξ).re - ‖f ξ‖ ^ 2

private def HalfDisk (f : 𝓢(E2, ℂ)) : Prop :=
  ∃ c : E2, tsupport f ⊆ Metric.ball c (1 / 2)

private def residual (f u v : Fin 3 → 𝓢(E2, ℂ)) (i : Fin 3) :
    𝓢(E2, ℂ) :=
  f i - f 0 - (u i - v i)

private lemma compact_comp_of_ball {f : 𝓢(E2, ℂ)} {c : E2} {r : ℝ}
    (hf : tsupport f ⊆ Metric.ball c r) (g : ℂ → ℝ) (hg : g 0 = 0) :
    HasCompactSupport (fun ξ => g (f ξ)) := by
  change IsCompact (tsupport (fun ξ => g (f ξ)))
  apply (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  apply Metric.ball_subset_closedBall
  apply hf
  apply subset_closure
  change f ξ ≠ 0
  intro hzero
  apply hξ
  change g (f ξ) = 0
  rw [hzero, hg]

open scoped ContDiff

private def windowValue (U : Set E2) (x : E2) : ℂ :=
  U.indicator (fun _ => 1) x

private def FullDisk (η : Measure E2) (W U : Set E2) : Prop :=
  (∃ c : E2, U = Metric.ball c (1 / 2)) ∧ U ⊆ W ∧ η U = 1

private def radialPoint (r θ : ℝ) : E2 :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

private def angularDisk (t θ : ℝ) : Set E2 :=
  Metric.ball (radialPoint t θ) (1 / 2)

private lemma radialPoint_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖radialPoint r θ‖ = r := by
  have hs : ‖radialPoint r θ‖ ^ 2 = r ^ 2 := by
    rw [← coord_norm_sq]
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (radialPoint r θ)]

private lemma radialPoint_continuous (r : ℝ) :
    Continuous (radialPoint r) := by
  let e₀ : E2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e₁ : E2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have he : radialPoint r = fun θ =>
      (r * Real.cos θ) • e₀ + (r * Real.sin θ) • e₁ := by
    funext θ
    ext i
    fin_cases i <;> simp [radialPoint, e₀, e₁]
  rw [he]
  fun_prop

private lemma radialPoint_dist_sq (h t β s d : ℝ) :
    dist (radialPoint h (β + s)) (radialPoint t (β + d)) ^ 2 =
      h ^ 2 + t ^ 2 - 2 * h * t * Real.cos (s - d) := by
  rw [dist_eq_norm, ← coord_norm_sq]
  change
    (h * Real.cos (β + s) - t * Real.cos (β + d)) ^ 2 +
      (h * Real.sin (β + s) - t * Real.sin (β + d)) ^ 2 = _
  rw [show s - d = (β + s) - (β + d) by ring, Real.cos_sub]
  linear_combination h ^ 2 * Real.cos_sq_add_sin_sq (β + s) +
    t ^ 2 * Real.cos_sq_add_sin_sq (β + d)

private lemma radialPoint_chart {h : ℝ} (hh : 0 < h) (β : ℝ)
    (x : E2) (hx : ‖x‖ = h) :
    ∃ s : ℝ, |s| ≤ Real.pi ∧ x = radialPoint h (β + s) := by
  let u := x 0 * Real.cos β + x 1 * Real.sin β
  let v := x 1 * Real.cos β - x 0 * Real.sin β
  have huv : u ^ 2 + v ^ 2 = h ^ 2 := by
    unfold u v
    have hx' := coord_norm_sq x
    rw [hx] at hx'
    linear_combination hx' +
      (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq β
  have hu : -h ≤ u ∧ u ≤ h := by
    constructor <;> nlinarith [sq_nonneg v]
  let a := Real.arccos (u / h)
  have ha₀ : 0 ≤ a := Real.arccos_nonneg _
  have ha₁ : a ≤ Real.pi := Real.arccos_le_pi _
  have hcos : h * Real.cos a = u := by
    unfold a
    rw [Real.cos_arccos]
    · field_simp
    · exact (le_div_iff₀ hh).mpr (by linarith [hu.1])
    · exact (div_le_iff₀ hh).mpr (by linarith [hu.2])
  have hsin : (h * Real.sin a) ^ 2 = v ^ 2 := by
    have hc := congrArg (fun z : ℝ => z ^ 2) hcos
    linear_combination h ^ 2 * Real.cos_sq_add_sin_sq a - hc - huv
  have hex : ∃ s : ℝ, |s| ≤ Real.pi ∧
      h * Real.cos s = u ∧ h * Real.sin s = v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin with hs | hs
    · exact ⟨a, by rwa [abs_of_nonneg ha₀], hcos, hs⟩
    · refine ⟨-a, by rwa [abs_neg, abs_of_nonneg ha₀], ?_, ?_⟩
      · rwa [Real.cos_neg]
      · rw [Real.sin_neg, mul_neg, hs, neg_neg]
  obtain ⟨s, hs, hc, hv⟩ := hex
  refine ⟨s, hs, ?_⟩
  unfold u at hc
  unfold v at hv
  ext i
  fin_cases i
  · change x 0 = h * Real.cos (β + s)
    rw [Real.cos_add]
    linear_combination -Real.cos β * hc + Real.sin β * hv -
      x 0 * Real.cos_sq_add_sin_sq β
  · change x 1 = h * Real.sin (β + s)
    rw [Real.sin_add]
    linear_combination -Real.sin β * hc - Real.cos β * hv -
      x 1 * Real.cos_sq_add_sin_sq β

private lemma angular_cos_iff {s d a : ℝ}
    (hs : |s| ≤ Real.pi) (ha : 0 < a) (hd : |d| + a < Real.pi) :
    Real.cos a < Real.cos (s - d) ↔ |s - d| < a := by
  have haπ : a < Real.pi := by linarith [abs_nonneg d]
  have hb : |s - d| < 2 * Real.pi - a := by
    linarith [abs_sub s d]
  have hc : Real.cos (s - d) = Real.cos |s - d| := by
    rw [Real.cos_abs]
  rw [hc]
  constructor
  · intro h
    by_contra! hle
    by_cases hπ : |s - d| ≤ Real.pi
    · have hanti := Real.strictAntiOn_cos.antitoneOn
        (show a ∈ Set.Icc (0 : ℝ) Real.pi from ⟨ha.le, haπ.le⟩)
        (show |s - d| ∈ Set.Icc (0 : ℝ) Real.pi from
          ⟨abs_nonneg _, hπ⟩) hle
      exact h.not_ge hanti
    · have hanti := Real.strictAntiOn_cos
        (show a ∈ Set.Icc (0 : ℝ) Real.pi from ⟨ha.le, haπ.le⟩)
        (show 2 * Real.pi - |s - d| ∈ Set.Icc (0 : ℝ) Real.pi from
          ⟨by linarith, by linarith⟩) (by linarith)
      rw [Real.cos_two_pi_sub] at hanti
      exact h.not_ge hanti.le
  · intro h
    exact Real.strictAntiOn_cos
      ⟨abs_nonneg _, h.le.trans haπ.le⟩ ⟨ha.le, haπ.le⟩ h

private lemma angular_dist_iff {h t s d a : ℝ}
    (hh : 0 < h) (ht : 0 < t)
    (hs : |s| ≤ Real.pi) (ha : 0 < a) (hd : |d| + a < Real.pi)
    (β : ℝ) :
    dist (radialPoint h (β + s)) (radialPoint t (β + d)) ^ 2 <
        h ^ 2 + t ^ 2 - 2 * h * t * Real.cos a ↔
      d - a < s ∧ s < d + a := by
  rw [radialPoint_dist_sq]
  have hp : 0 < 2 * h * t := by positivity
  rw [sub_lt_sub_iff_left, mul_lt_mul_iff_right₀ hp,
    angular_cos_iff hs ha hd, abs_lt]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

private lemma angularDisk_iff {h t s d a : ℝ}
    (hh : 0 < h) (ht : 0 < t)
    (hs : |s| ≤ Real.pi) (ha : 0 < a) (hd : |d| + a < Real.pi)
    (he : h ^ 2 + t ^ 2 - 2 * h * t * Real.cos a = 1 / 4)
    (β : ℝ) :
    radialPoint h (β + s) ∈ angularDisk t (β + d) ↔
      d - a < s ∧ s < d + a := by
  rw [← angular_dist_iff hh ht hs ha hd β, he, angularDisk, Metric.mem_ball]
  constructor
  · intro hlt
    nlinarith [dist_nonneg (x := radialPoint h (β + s))
      (y := radialPoint t (β + d))]
  · intro hlt
    nlinarith [dist_nonneg (x := radialPoint h (β + s))
      (y := radialPoint t (β + d))]

private lemma angular_parameters {k : ℕ} {h t : ℝ}
    (hkht : (k = 4 ∧ h = 1 / Real.sqrt 2 ∧ t = 1 / 2) ∨
            (k = 3 ∧ h = 1 / Real.sqrt 3 ∧ t = 1 / Real.sqrt 12)) :
    ∃ a : ℝ, 0 < a ∧ 2 * a < Real.pi ∧
      0 < h ∧ 0 < t ∧ h < 1 / 2 + t ∧
      h ^ 2 + t ^ 2 - 2 * h * t * Real.cos a = 1 / 4 ∧
      ∀ θ : ℝ, turn k (radialPoint h θ) = radialPoint h (θ + 2 * a) := by
  let a := if k = 4 then Real.pi / 4 else Real.pi / 3
  have ha : 0 < a := by
    unfold a
    split <;> positivity
  have haπ : 2 * a < Real.pi := by
    unfold a
    split <;> linarith [Real.pi_pos]
  have hh : 0 < h := by
    rcases hkht with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> positivity
  have ht : 0 < t := by
    rcases hkht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> positivity
  have he : h ^ 2 + t ^ 2 - 2 * h * t * Real.cos a = 1 / 4 := by
    rcases hkht with ⟨hk, hh', ht'⟩ | ⟨hk, hh', ht'⟩
    · have hs : h ^ 2 = 1 / 2 := by
        rw [hh', div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hu : h * Real.sqrt 2 = 1 := by
        rw [hh']
        exact div_mul_cancel₀ _ (by positivity)
      simp only [a, hk, if_true, Real.cos_pi_div_four, ht']
      linarith
    · have hs : h ^ 2 = 1 / 3 := by
        rw [hh', div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hs12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sqrt_nonneg 12, Real.sqrt_nonneg 3]
      have htt : t = h / 2 := by
        rw [ht', hh', hs12]
        ring
      simp only [a, hk, show (3 : ℕ) ≠ 4 by decide, if_false,
        Real.cos_pi_div_three, htt]
      linarith
  have hinside : h < 1 / 2 + t := by
    have hc : Real.cos a < 1 := by
      have hc' := Real.strictAntiOn_cos
        (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi from
          ⟨le_rfl, Real.pi_pos.le⟩)
        (show a ∈ Set.Icc (0 : ℝ) Real.pi from
          ⟨ha.le, by linarith⟩) ha
      simpa using hc'
    have hlt := mul_lt_mul_of_pos_left hc (show 0 < 2 * h * t by positivity)
    nlinarith [sq_nonneg (h - t - 1 / 2)]
  refine ⟨a, ha, haπ, hh, ht, hinside, he, ?_⟩
  intro θ
  have hθ : (if k = 4 then Real.pi / 2 else Real.pi - Real.pi / 3) =
      2 * a := by
    unfold a
    split <;> ring
  unfold turn
  rw [hθ]
  ext i
  fin_cases i
  · change Real.cos (2 * a) * (h * Real.cos θ) -
      Real.sin (2 * a) * (h * Real.sin θ) = h * Real.cos (θ + 2 * a)
    rw [Real.cos_add]
    ring
  · change Real.sin (2 * a) * (h * Real.cos θ) +
      Real.cos (2 * a) * (h * Real.sin θ) = h * Real.sin (θ + 2 * a)
    rw [Real.sin_add]
    ring

private lemma angular_support_point (η : Measure E2) (h : ℝ)
    (hpos : 0 < η {x : E2 | ‖x‖ = h}) :
    ∃ x : E2, ‖x‖ = h ∧ ∀ U : Set E2, IsOpen U → x ∈ U → 0 < η U := by
  let K := {x : E2 | ‖x‖ = h}
  have hK : IsCompact K := by
    have he : K = Metric.sphere (0 : E2) h := by
      ext x
      simp [K, Metric.mem_sphere]
    rw [he]
    exact isCompact_sphere _ _
  by_contra! hbad
  have hex : ∀ x : K, ∃ U : Set E2, IsOpen U ∧ (x : E2) ∈ U ∧ η U = 0 := by
    intro x
    obtain ⟨U, ho, hx, hu⟩ := hbad x x.property
    exact ⟨U, ho, hx, le_antisymm hu bot_le⟩
  choose U ho hx hu using hex
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho
    (by
      intro x h
      exact Set.mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  have hzero : η (⋃ x ∈ s, U x) = 0 := by
    apply measure_biUnion_null_iff s.countable_toSet |>.mpr
    exact fun x _ => hu x
  exact hpos.not_ge ((measure_mono hs).trans hzero.le)

private lemma angular_full_ae {η : Measure E2} {k : ℕ} {h t : ℝ}
    (heq : DiffractionEquality η k h t) (c : ℝ) :
    ∀ᵐ x : ℝ ∂volume, η (angularDisk t (x + c)) = 1 := by
  have hbase : ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      η (angularDisk t x) = 1 :=
    (ae_restrict_iff' measurableSet_Ico).mp heq.2.2
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ m : ℤ,
      x + c - (m : ℝ) * (2 * Real.pi) ∈ Set.Ico (0 : ℝ) (2 * Real.pi) →
      η (angularDisk t (x + c - (m : ℝ) * (2 * Real.pi))) = 1 := by
    rw [ae_all_iff]
    intro m
    have hp := (measurePreserving_add_left (μ := (volume : Measure ℝ))
      (c - (m : ℝ) * (2 * Real.pi))).quasiMeasurePreserving.ae hbase
    filter_upwards [hp] with x hx
    rw [show x + c - (m : ℝ) * (2 * Real.pi) =
      c - (m : ℝ) * (2 * Real.pi) + x by ring]
    exact hx
  filter_upwards [hall] with x hx
  let m : ℤ := ⌊(x + c) / (2 * Real.pi)⌋
  have hπ : 0 < 2 * Real.pi := by positivity
  have hl : (m : ℝ) * (2 * Real.pi) ≤ x + c :=
    (le_div_iff₀ hπ).mp (Int.floor_le _)
  have hu : x + c < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hπ).mp (Int.lt_floor_add_one _)
  have hm := hx m ⟨by linarith, by linarith⟩
  have he : radialPoint t (x + c - (m : ℝ) * (2 * Real.pi)) =
      radialPoint t (x + c) := by
    simp [radialPoint, Real.cos_sub_int_mul_two_pi,
      Real.sin_sub_int_mul_two_pi]
  unfold angularDisk at hm ⊢
  rwa [he] at hm

private lemma exists_in_interval_ae {p : ℝ → Prop}
    (hp : ∀ᵐ x : ℝ ∂volume, p x) {a b : ℝ} (hab : a < b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ p x := by
  by_contra! h
  have hzero : volume (Set.Ioo a b) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hp)
    intro x hx
    exact h x hx.1 hx.2
  exact (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr hab)).ne' hzero

private lemma angular_endpoint_null {η : Measure E2} {k : ℕ} {h t : ℝ}
    (heq : DiffractionEquality η k h t)
    {a β d s : ℝ} (hh : 0 < h) (ht : 0 < t)
    (ha : 0 < a) (hd : |d| + a < Real.pi)
    (he : h ^ 2 + t ^ 2 - 2 * h * t * Real.cos a = 1 / 4)
    (hfull : η (angularDisk t (β + d)) = 1)
    (hs : s = d - a ∨ s = d + a) :
    η {radialPoint h (β + s)} = 0 := by
  let x := radialPoint h (β + s)
  let y := radialPoint t (β + d)
  have hsπ : |s| ≤ Real.pi := by
    have hb := abs_le.mp (show |d| ≤ Real.pi - a by linarith)
    rcases hs with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  have hout : x ∉ Metric.ball y (1 / 2) := by
    change radialPoint h (β + s) ∉ angularDisk t (β + d)
    rw [angularDisk_iff hh ht hsπ ha hd he β]
    rcases hs with rfl | rfl <;> simp
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → Set E2 := fun n => Metric.ball y (1 / 2 - ε n) ∪ {x}
  have hε : ∀ n, 0 < ε n := by intro n; unfold ε; positivity
  have hmono : Monotone F := by
    intro i j hij
    apply Set.union_subset_union_left
    apply Metric.ball_subset_ball
    apply sub_le_sub_left
    unfold ε
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast hij) _)
  have hF : ∀ n, η (F n) ≤ 1 := by
    intro n
    have hc : Continuous (fun p : ℝ => radialPoint t (β + p)) :=
      (radialPoint_continuous t).comp (continuous_const.add continuous_id)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt (fun p : ℝ => radialPoint t (β + p)) d from
        hc.continuousAt) (ε n) (hε n)
    let e := min δ (min a (Real.pi - (|d| + a)))
    have he₀ : 0 < e :=
      lt_min hδ (lt_min ha (sub_pos.mpr hd))
    have heδ : e ≤ δ := min_le_left _ _
    have hea : e ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    have heπ : e ≤ Real.pi - (|d| + a) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hgood : ∀ᵐ p : ℝ ∂volume, η (angularDisk t (β + p)) = 1 := by
      filter_upwards [angular_full_ae heq β] with p hp
      rwa [add_comm]
    have hex : ∃ p : ℝ, |p - d| < e ∧ p - a < s ∧ s < p + a ∧
        η (angularDisk t (β + p)) = 1 := by
      rcases hs with hs | hs
      · obtain ⟨p, hp₁, hp₂, hp⟩ :=
          exists_in_interval_ae hgood (show d - e < d by linarith)
        exact ⟨p, abs_lt.mpr ⟨by linarith, by linarith⟩,
          by linarith, by linarith, hp⟩
      · obtain ⟨p, hp₁, hp₂, hp⟩ :=
          exists_in_interval_ae hgood (show d < d + e by linarith)
        exact ⟨p, abs_lt.mpr ⟨by linarith, by linarith⟩,
          by linarith, by linarith, hp⟩
    obtain ⟨p, hpd, hp₁, hp₂, hp⟩ := hex
    have hpπ : |p| + a < Real.pi := by
      have htri := abs_add_le (p - d) d
      rw [sub_add_cancel] at htri
      linarith
    have hxp : x ∈ angularDisk t (β + p) :=
      (angularDisk_iff hh ht hsπ ha hpπ he β).mpr ⟨hp₁, hp₂⟩
    have hdist : dist (radialPoint t (β + p)) y < ε n := by
      apply hclose
      rw [Real.dist_eq]
      exact hpd.trans_le heδ
    rw [← hp]
    apply measure_mono
    intro z hz
    rcases hz with hz | hz
    · rw [Metric.mem_ball] at hz
      rw [angularDisk, Metric.mem_ball]
      linarith [dist_triangle z y (radialPoint t (β + p)),
        dist_comm y (radialPoint t (β + p))]
    · rw [Set.mem_singleton_iff] at hz
      rwa [hz]
  have hlim : η (⋃ n, F n) ≤ 1 :=
    le_of_tendsto (tendsto_measure_iUnion_atTop hmono)
      (Eventually.of_forall hF)
  have hsub : Metric.ball y (1 / 2) ∪ {x} ⊆ ⋃ n, F n := by
    intro z hz
    rcases hz with hz | hz
    · rw [Metric.mem_ball] at hz
      have htend : Tendsto ε atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n, hn⟩ := (htend.eventually
        (Iio_mem_nhds (show 0 < 1 / 2 - dist z y by linarith))).exists
      change ε n < 1 / 2 - dist z y at hn
      exact Set.mem_iUnion.mpr ⟨n, Or.inl (Metric.mem_ball.mpr (by linarith))⟩
    · exact Set.mem_iUnion.mpr ⟨0, Or.inr hz⟩
  have hdj : Disjoint (Metric.ball y (1 / 2)) {x} := by
    rw [Set.disjoint_singleton_right]
    exact hout
  have hle := (measure_mono hsub).trans hlim
  have hmass : η (Metric.ball y (1 / 2)) = 1 := hfull
  rw [measure_union hdj (measurableSet_singleton x), hmass] at hle
  change η {x} = 0
  have hf : η {x} ≠ ⊤ :=
    ((le_add_self : η {x} ≤ 1 + η {x}).trans_lt
      (hle.trans_lt ENNReal.one_lt_top)).ne
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_add ENNReal.one_ne_top hf] at hr
  by_contra hn
  linarith [ENNReal.toReal_pos hn hf]

private lemma angular_strip_identity (s b c d a : ℝ)
    (hbc : b < c) (hwidth : c - b < 2 * a)
    (h₁ : s ≠ c + (d - a)) (h₂ : s ≠ b + (d + a)) :
    (if b + (d - a) < s ∧ s < c + (d - a) then (1 : ℂ) else 0) -
      (if b + (d + a) < s ∧ s < c + (d + a) then (1 : ℂ) else 0) =
    (if b + d - a < s ∧ s < b + d + a then (1 : ℂ) else 0) -
      (if c + d - a < s ∧ s < c + d + a then (1 : ℂ) else 0) := by
  split_ifs <;> first | ring1 | grind

private lemma angular_window_mass {η : Measure E2} {W P Q U V : Set E2}
    (hfin : η W < ⊤)
    (hp : IsOpen P) (hpW : P ⊆ W)
    (hq : IsOpen Q) (hqW : Q ⊆ W)
    (hu : FullDisk η W U) (hv : FullDisk η W V)
    (he : ∀ᵐ x ∂η, windowValue P x - windowValue Q x =
      windowValue U x - windowValue V x) :
    η P = η Q := by
  have hi : ∀ A : Set E2, IsOpen A → A ⊆ W →
      Integrable (windowValue A) η ∧
      (∫ x, windowValue A x ∂η) = (η.real A : ℂ) := by
    intro A ho hs
    have hf : η A < ⊤ := (measure_mono hs).trans_lt hfin
    unfold windowValue
    constructor
    · exact (integrable_indicator_iff ho.measurableSet).mpr
        (integrableOn_const hf.ne)
    · rw [integral_indicator ho.measurableSet, setIntegral_const]
      simp [Complex.real_smul]
  have huo : IsOpen U := by
    obtain ⟨z, hz⟩ := hu.1
    rw [hz]
    exact Metric.isOpen_ball
  have hvo : IsOpen V := by
    obtain ⟨z, hz⟩ := hv.1
    rw [hz]
    exact Metric.isOpen_ball
  obtain ⟨hip, hep⟩ := hi P hp hpW
  obtain ⟨hiq, heq⟩ := hi Q hq hqW
  obtain ⟨hiu, heu⟩ := hi U huo hu.2.1
  obtain ⟨hiv, hev⟩ := hi V hvo hv.2.1
  have h := integral_congr_ae he
  rw [integral_sub hip hiq, integral_sub hiu hiv, hep, heq, heu, hev] at h
  have hreal : η.real U = η.real V := by
    simp [Measure.real, hu.2.2, hv.2.2]
  rw [hreal, sub_self] at h
  have he' : (η P).toReal = (η Q).toReal :=
    Complex.ofReal_injective (sub_eq_zero.mp h)
  have h' := congrArg ENNReal.ofReal he'
  rwa [ENNReal.ofReal_toReal ((measure_mono hpW).trans_lt hfin).ne,
    ENNReal.ofReal_toReal ((measure_mono hqW).trans_lt hfin).ne] at h'

private lemma angular_windows (η : Measure E2) (k : ℕ) (h t : ℝ)
    (heq : DiffractionEquality η k h t)
    (hkht : (k = 4 ∧ h = 1 / Real.sqrt 2 ∧ t = 1 / 2) ∨
            (k = 3 ∧ h = 1 / Real.sqrt 3 ∧ t = 1 / Real.sqrt 12)) :
    let W := Metric.ball (0 : E2) (1 / 2 + t)
    ∃ z : E2, ‖z‖ = h ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 2 →
      ∃ P U V : Fin 3 → Set E2,
        0 < η (P 0) ∧
        (∀ i, IsOpen (P i) ∧ P i ⊆ W ∧
          P i ⊆ Metric.ball (frequencies k z i) ρ ∧ η (P i) = η (P 0)) ∧
        (∀ i, FullDisk η W (U i)) ∧
        (∀ i, FullDisk η W (V i)) ∧
        ∀ i, ∀ᵐ x ∂η,
          windowValue (P i) x - windowValue (P 0) x =
            windowValue (U i) x - windowValue (V i) x := by
  let W := Metric.ball (0 : E2) (1 / 2 + t)
  obtain ⟨a, ha, haπ, hh, ht, hinside, he, hturn⟩ :=
    angular_parameters hkht
  have hpos : 0 < η {x : E2 | ‖x‖ = h} := by
    rw [heq.1]
    rcases hkht with ⟨hk, _, _⟩ | ⟨hk, _, _⟩ <;> rw [hk] <;> norm_num
  obtain ⟨x₀, hx₀, hsupp⟩ := angular_support_point η h hpos
  obtain ⟨β, _, hxβ⟩ := radialPoint_chart hh 0 x₀ hx₀
  rw [zero_add] at hxβ
  let z := radialPoint h (β - 2 * a)
  have hfreq₀ : frequencies k z 0 = radialPoint h β := by
    change turn k (radialPoint h (β - 2 * a)) = _
    rw [hturn, sub_add_cancel]
  have hfreq₁ : frequencies k z 1 = radialPoint h (β + (-2 * a)) := by
    change radialPoint h (β - 2 * a) = _
    congr 1
    ring
  have hfreq₂ : frequencies k z 2 = radialPoint h (β + 2 * a) := by
    change turn k (turn k (radialPoint h (β - 2 * a))) = _
    rw [hturn, sub_add_cancel, hturn]
  have hae : ∀ᵐ x ∂η, x ∈ W → ‖x‖ = h := by
    apply ae_iff.mpr
    apply measure_mono_null _ heq.2.1
    intro x hx
    change ¬ (x ∈ W → ‖x‖ = h) at hx
    push Not at hx
    have hm := hx.1
    rw [show W = Metric.ball (0 : E2) (1 / 2 + t) from rfl,
      Metric.mem_ball, dist_zero_right] at hm
    exact ⟨hm, hx.2⟩
  have hfin : η W < ⊤ := by
    have hle : η W ≤ η {x : E2 | ‖x‖ = h} := measure_mono_ae hae
    rw [heq.1] at hle
    exact hle.trans_lt (ENNReal.natCast_lt_top _)
  have hdiskW : ∀ θ, angularDisk t θ ⊆ W := by
    intro θ x hx
    rw [angularDisk, Metric.mem_ball] at hx
    rw [show W = Metric.ball (0 : E2) (1 / 2 + t) from rfl, Metric.mem_ball]
    have htri := dist_triangle x (radialPoint t θ) 0
    rw [dist_zero_right (radialPoint t θ), radialPoint_norm ht.le] at htri
    linarith
  refine ⟨z, radialPoint_norm hh.le _, ?_⟩
  intro ρ hρ hρhalf
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (radialPoint h) 0 from
      (radialPoint_continuous h).continuousAt) ρ hρ
  let e := min δ (min a (Real.pi - 2 * a))
  have he₀ : 0 < e :=
    lt_min hδ (lt_min ha (sub_pos.mpr haπ))
  have heδ : e ≤ δ := min_le_left _ _
  have hea : e ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have heπ : e ≤ Real.pi - 2 * a :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hgood : ∀ᵐ p : ℝ ∂volume,
      η (angularDisk t (β + (p + -a))) = 1 ∧
      η (angularDisk t (β + (p + a))) = 1 := by
    filter_upwards [angular_full_ae heq (β + -a),
      angular_full_ae heq (β + a)] with p hp hq
    rw [show β + (p + -a) = p + (β + -a) by ring,
      show β + (p + a) = p + (β + a) by ring]
    exact ⟨hp, hq⟩
  obtain ⟨b, hb, hb₀, hbfull⟩ :=
    exists_in_interval_ae hgood (show -e < 0 by linarith)
  obtain ⟨c, hc₀, hc, hcfull⟩ :=
    exists_in_interval_ae hgood he₀
  have hbc : b < c := hb₀.trans hc₀
  have hwidth : c - b < 2 * a := by linarith
  let m := (b + c) / 2
  let q := (c - b) / 2
  have hq : 0 < q := by unfold q; linarith
  let P : ℝ → Set E2 := fun d =>
    W ∩ Metric.ball (radialPoint h (β + d)) ρ ∩
      {x : E2 | dist x (radialPoint h (β + (d + m))) ^ 2 <
        h ^ 2 + h ^ 2 - 2 * h * h * Real.cos q}
  have hPo : ∀ d, IsOpen (P d) := by
    intro d
    exact (Metric.isOpen_ball.inter Metric.isOpen_ball).inter
      (isOpen_lt ((continuous_id.dist continuous_const).pow 2) continuous_const)
  have hPW : ∀ d, P d ⊆ W := fun _ _ hx => hx.1.1
  have hPm : ∀ d, P d ⊆ Metric.ball (radialPoint h (β + d)) ρ :=
    fun _ _ hx => hx.1.2
  have hPchart : ∀ d : ℝ, |d| ≤ 2 * a → ∀ s : ℝ, |s| ≤ Real.pi →
      (radialPoint h (β + s) ∈ P d ↔ b + d < s ∧ s < c + d) := by
    intro d hd s hs
    have hdm : |d + m| + q < Real.pi := by
      have hd' := abs_le.mp hd
      have hdm' : |d + m| < Real.pi - q := by
        rw [abs_lt]
        unfold m q
        constructor <;> linarith
      linarith
    have hdist := angular_dist_iff hh hh hs hq hdm β
    constructor
    · intro hx
      have h := hdist.mp hx.2
      unfold m q at h
      constructor <;> linarith
    · rintro ⟨hl, hu⟩
      have hsd : |s - d| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsmall : dist (radialPoint h (s - d)) (radialPoint h 0) < ρ := by
        apply hclose
        rwa [Real.dist_eq, sub_zero]
      have hsame :
          dist (radialPoint h (β + s)) (radialPoint h (β + d)) ^ 2 =
          dist (radialPoint h (s - d)) (radialPoint h 0) ^ 2 := by
        have hr := radialPoint_dist_sq h h 0 (s - d) 0
        rw [zero_add, zero_add, sub_zero] at hr
        rw [radialPoint_dist_sq, hr]
      refine ⟨⟨?_, ?_⟩, hdist.mpr ?_⟩
      · rw [show W = Metric.ball (0 : E2) (1 / 2 + t) from rfl,
          Metric.mem_ball, dist_zero_right, radialPoint_norm hh.le]
        exact hinside
      · rw [Metric.mem_ball]
        nlinarith [dist_nonneg (x := radialPoint h (s - d))
          (y := radialPoint h 0),
          dist_nonneg (x := radialPoint h (β + s))
            (y := radialPoint h (β + d))]
      · unfold m q
        constructor <;> linarith
  have hPpos : 0 < η (P 0) := by
    apply hsupp (P 0) (hPo 0)
    rw [hxβ]
    have hmem := (hPchart 0 (by rw [abs_zero]; positivity)
      0 (by rw [abs_zero]; exact Real.pi_pos.le)).mpr
        ⟨by linarith, by linarith⟩
    rwa [add_zero] at hmem
  let B : ℝ → Set E2 := fun d => angularDisk t (β + (b + d))
  let C : ℝ → Set E2 := fun d => angularDisk t (β + (c + d))
  have hB : ∀ d, d = -a ∨ d = a → FullDisk η W (B d) := by
    intro d hd
    refine ⟨⟨radialPoint t (β + (b + d)), rfl⟩, hdiskW _, ?_⟩
    rcases hd with rfl | rfl
    · exact hbfull.1
    · exact hbfull.2
  have hC : ∀ d, d = -a ∨ d = a → FullDisk η W (C d) := by
    intro d hd
    refine ⟨⟨radialPoint t (β + (c + d)), rfl⟩, hdiskW _, ?_⟩
    rcases hd with rfl | rfl
    · exact hcfull.1
    · exact hcfull.2
  have hstep : ∀ d, d = -a ∨ d = a → ∀ᵐ x ∂η,
      windowValue (P (d - a)) x - windowValue (P (d + a)) x =
        windowValue (B d) x - windowValue (C d) x := by
    intro d hd
    have hd' : -a ≤ d ∧ d ≤ a := by
      rcases hd with rfl | rfl <;> constructor <;> linarith
    have hbd : |b + d| + a < Real.pi := by
      have h : |b + d| < Real.pi - a :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hcd : |c + d| + a < Real.pi := by
      have h : |c + d| < Real.pi - a :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    have hnull₁ : η {radialPoint h (β + (c + (d - a)))} = 0 :=
      angular_endpoint_null heq (β := β) (d := c + d) hh ht ha hcd he
        (hC d hd).2.2 (Or.inl (by ring))
    have hnull₂ : η {radialPoint h (β + (b + (d + a)))} = 0 :=
      angular_endpoint_null heq (β := β) (d := b + d) hh ht ha hbd he
        (hB d hd).2.2 (Or.inr (by ring))
    have hne₁ : ∀ᵐ x ∂η, x ≠ radialPoint h (β + (c + (d - a))) := by
      rw [ae_iff]
      simpa using hnull₁
    have hne₂ : ∀ᵐ x ∂η, x ≠ radialPoint h (β + (b + (d + a))) := by
      rw [ae_iff]
      simpa using hnull₂
    filter_upwards [hae, hne₁, hne₂] with x hx hx₁ hx₂
    by_cases hxW : x ∈ W
    · obtain ⟨s, hs, hxs⟩ := radialPoint_chart hh β x (hx hxW)
      have hs₁ : s ≠ c + (d - a) := by
        intro he'
        apply hx₁
        rw [hxs, he']
      have hs₂ : s ≠ b + (d + a) := by
        intro he'
        apply hx₂
        rw [hxs, he']
      have hp₁ := hPchart (d - a)
        (abs_le.mpr ⟨by linarith, by linarith⟩) s hs
      have hp₂ := hPchart (d + a)
        (abs_le.mpr ⟨by linarith, by linarith⟩) s hs
      have hu : radialPoint h (β + s) ∈ B d ↔
          b + d - a < s ∧ s < b + d + a :=
        angularDisk_iff hh ht hs ha hbd he β
      have hv : radialPoint h (β + s) ∈ C d ↔
          c + d - a < s ∧ s < c + d + a :=
        angularDisk_iff hh ht hs ha hcd he β
      have hw : ∀ A : Set E2, windowValue A x =
          if x ∈ A then (1 : ℂ) else 0 := by
        intro A
        by_cases h : x ∈ A <;> simp [windowValue, h]
      have hw' (A : Set E2) (p : Prop) [Decidable p]
          (he' : radialPoint h (β + s) ∈ A ↔ p) :
          windowValue A x = if p then (1 : ℂ) else 0 := by
        rw [hw, hxs]
        by_cases h' : p
        · rw [if_pos (he'.mpr h'), if_pos h']
        · rw [if_neg (fun hm => h' (he'.mp hm)), if_neg h']
      rw [hw' _ _ hp₁, hw' _ _ hp₂, hw' _ _ hu, hw' _ _ hv]
      exact angular_strip_identity s b c d a hbc hwidth hs₁ hs₂
    · have hp₁ : x ∉ P (d - a) := fun h => hxW (hPW _ h)
      have hp₂ : x ∉ P (d + a) := fun h => hxW (hPW _ h)
      have hu : x ∉ B d := fun h => hxW ((hB d hd).2.1 h)
      have hv : x ∉ C d := fun h => hxW ((hC d hd).2.1 h)
      simp [windowValue, hp₁, hp₂, hu, hv]
  have hleft : ∀ᵐ x ∂η, windowValue (P (-2 * a)) x - windowValue (P 0) x =
      windowValue (B (-a)) x - windowValue (C (-a)) x := by
    have h := hstep (-a) (Or.inl rfl)
    rw [show -a - a = -2 * a by ring, neg_add_cancel] at h
    exact h
  have hright : ∀ᵐ x ∂η, windowValue (P (2 * a)) x - windowValue (P 0) x =
      windowValue (C a) x - windowValue (B a) x := by
    have h := hstep a (Or.inr rfl)
    rw [sub_self, ← two_mul] at h
    filter_upwards [h] with x hx
    exact by linear_combination -hx
  let P' : Fin 3 → Set E2 := ![P 0, P (-2 * a), P (2 * a)]
  let U : Fin 3 → Set E2 := ![B (-a), B (-a), C a]
  let V : Fin 3 → Set E2 := ![B (-a), C (-a), B a]
  have hU : ∀ i, FullDisk η W (U i) := by
    intro i
    fin_cases i
    · exact hB (-a) (Or.inl rfl)
    · exact hB (-a) (Or.inl rfl)
    · exact hC a (Or.inr rfl)
  have hV : ∀ i, FullDisk η W (V i) := by
    intro i
    fin_cases i
    · exact hB (-a) (Or.inl rfl)
    · exact hC (-a) (Or.inl rfl)
    · exact hB a (Or.inr rfl)
  have hid : ∀ i, ∀ᵐ x ∂η, windowValue (P' i) x - windowValue (P' 0) x =
      windowValue (U i) x - windowValue (V i) x := by
    intro i
    fin_cases i
    · exact Eventually.of_forall fun x => by simp [P', U, V]
    · exact hleft
    · exact hright
  have hPo' : ∀ i, IsOpen (P' i) := by
    intro i
    fin_cases i
    · exact hPo 0
    · exact hPo (-2 * a)
    · exact hPo (2 * a)
  have hPW' : ∀ i, P' i ⊆ W := by
    intro i
    fin_cases i
    · exact hPW 0
    · exact hPW (-2 * a)
    · exact hPW (2 * a)
  refine ⟨P', U, V, hPpos, ?_, hU, hV, hid⟩
  intro i
  refine ⟨hPo' i, hPW' i, ?_,
    angular_window_mass hfin (hPo' i) (hPW' i) (hPo' 0) (hPW' 0)
      (hU i) (hV i) (hid i)⟩
  fin_cases i
  · change P 0 ⊆ Metric.ball (frequencies k z 0) ρ
    rw [hfreq₀]
    simpa only [add_zero] using hPm 0
  · change P (-2 * a) ⊆ Metric.ball (frequencies k z 1) ρ
    rw [hfreq₁]
    exact hPm (-2 * a)
  · change P (2 * a) ⊆ Metric.ball (frequencies k z 2) ρ
    rw [hfreq₂]
    exact hPm (2 * a)

private lemma support_union_of_zero {α : Type} [Zero α]
    {f g w : E2 → α}
    (hz : ∀ x, f x = 0 → g x = 0 → w x = 0) :
    tsupport w ⊆ tsupport f ∪ tsupport g := by
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_cases hf : f x = 0
  · right
    apply subset_closure
    change g x ≠ 0
    exact fun hg => hx (hz x hf hg)
  · exact Or.inl (subset_closure hf)

private lemma smooth_finite_cover (U : Set E2) (r : ℝ) (hr : 0 < r)
    (s : Finset E2) (hs : ∀ y ∈ s, Metric.ball y r ⊆ U) :
    ∃ f : E2 → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ U ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ y ∈ s, ∀ x ∈ Metric.ball y (r / 2), f x = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, contDiff_const, ?_, ?_, ?_⟩
    · simp [tsupport, Function.support]
    · intro x
      exact ⟨le_rfl, zero_le_one⟩
    · simp
  | @insert y s hy ih =>
    obtain ⟨g, hg, hgs, hgb, hgone⟩ :=
      ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    let u : ContDiffBump y := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
    let f : E2 → ℝ := fun x => u x + (1 - u x) * g x
    have hu : ContDiff ℝ ∞ (fun x => u x) := u.contDiff
    have hus : tsupport (fun x => u x) ⊆ U := by
      apply Set.Subset.trans _ (hs y (Finset.mem_insert_self _ _))
      apply Set.Subset.trans _ (Metric.closedBall_subset_ball
        (show 3 * r / 4 < r by linarith))
      apply closure_minimal _ Metric.isClosed_closedBall
      rw [u.support_eq]
      exact Metric.ball_subset_closedBall
    refine ⟨f, hu.add ((contDiff_const.sub hu).mul hg), ?_, ?_, ?_⟩
    · apply Set.Subset.trans _ (Set.union_subset hus hgs)
      apply support_union_of_zero
      intro x hx hx'
      simp [f, hx, hx']
    · intro x
      have hu₀ : 0 ≤ u x := u.nonneg
      have hu₁ : u x ≤ 1 := u.le_one
      constructor
      · exact add_nonneg hu₀ (mul_nonneg (sub_nonneg.mpr hu₁) (hgb x).1)
      · unfold f
        nlinarith only [mul_nonneg (sub_nonneg.mpr hu₁)
          (sub_nonneg.mpr (hgb x).2)]
    · intro z hz x hx
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · have hone : u x = 1 :=
          u.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        simp [f, hone]
      · rw [show f x = u x + (1 - u x) * g x from rfl, hgone z hz' x hx]
        ring

private lemma smooth_open_sequence (U : Set E2) (ho : IsOpen U)
    (hb : U ⊆ Metric.ball (0 : E2) 2) :
    ∃ f : ℕ → 𝓢(E2, ℂ),
      (∀ n, tsupport (f n) ⊆ U) ∧
      (∀ n x, ‖f n x‖ ≤ 1) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (windowValue U x)) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : ∀ n, 0 < r n := by
    intro n
    unfold r
    positivity
  let K : ℕ → Set E2 := fun n =>
    Metric.closedBall (0 : E2) 2 ∩
      ⋂ y ∈ Uᶜ, {x : E2 | r n ≤ dist x y}
  have hK : ∀ n, IsCompact (K n) := by
    intro n
    apply (isCompact_closedBall (0 : E2) 2).inter_right
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hex : ∀ n, ∃ g : E2 → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ ∀ x ∈ K n, g x = 1 := by
    intro n
    obtain ⟨s, hs⟩ := (hK n).elim_finite_subcover
      (fun y : K n => Metric.ball (y : E2) (r n / 2))
      (fun _ => Metric.isOpen_ball)
      (by
        intro x hx
        exact Set.mem_iUnion.mpr
          ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr n))⟩)
    have hsub : ∀ y ∈ s.image (fun z : K n => (z : E2)),
        Metric.ball y (r n) ⊆ U := by
      intro y hy x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
      by_contra hout
      have hdist : r n ≤ dist (z : E2) x :=
        Set.mem_iInter₂.mp z.property.2 x hout
      rw [Metric.mem_ball, dist_comm] at hx
      exact hx.not_ge hdist
    obtain ⟨g, hg, hgs, hgb, hgone⟩ :=
      smooth_finite_cover U (r n) (hr n) _ hsub
    refine ⟨g, hg, hgs, hgb, ?_⟩
    intro x hx
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
    exact hgone y (Finset.mem_image_of_mem _ hys) x hxy
  choose g hg hgs hgb hgone using hex
  have hgc : ∀ n, ContDiff ℝ ∞ (fun x => (g n x : ℂ)) := by
    intro n
    exact Complex.ofRealCLM.contDiff.comp (hg n)
  have hsub : ∀ n, tsupport (fun x => (g n x : ℂ)) ⊆ U := by
    intro n
    apply Set.Subset.trans _ (hgs n)
    apply closure_mono
    intro x hx
    change g n x ≠ 0
    intro hz
    apply hx
    simp [hz]
  have hcomp : ∀ n, HasCompactSupport (fun x => (g n x : ℂ)) := by
    intro n
    change IsCompact (tsupport (fun x => (g n x : ℂ)))
    exact (isCompact_closedBall (0 : E2) 2).of_isClosed_subset
      (isClosed_tsupport _) ((hsub n).trans (hb.trans Metric.ball_subset_closedBall))
  refine ⟨fun n => (hcomp n).toSchwartzMap (hgc n), hsub, ?_, ?_⟩
  · intro n x
    change ‖(g n x : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgb n x).1]
    exact (hgb n x).2
  · intro x
    change Tendsto (fun n => (g n x : ℂ)) atTop (𝓝 (windowValue U x))
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ U
    · obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp ho x hx
      have ht : Tendsto r atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [ht.eventually (Iio_mem_nhds hd)] with n hn
      have hmem : x ∈ K n := by
        refine ⟨Metric.ball_subset_closedBall (hb hx), Set.mem_iInter₂.mpr ?_⟩
        intro y hy
        change r n ≤ dist x y
        by_contra! hlt
        apply hy
        apply hball
        rw [Metric.mem_ball, dist_comm]
        exact lt_trans hlt hn
      simp [windowValue, hx, hgone n x hmem]
    · filter_upwards with n
      have hz : g n x = 0 := by
        by_contra hne
        exact hx (hgs n (subset_closure hne))
      simp [windowValue, hx, hz]

private lemma bounded_window_limit {η : Measure E2} {W : Set E2}
    (hW : MeasurableSet W) (hfin : η W < ⊤)
    {F : ℕ → E2 → ℝ} {G : E2 → ℝ} (C : ℝ)
    (hcont : ∀ n, Continuous (F n))
    (hbound : ∀ n x, ‖F n x‖ ≤ C)
    (hout : ∀ n x, x ∉ W → F n x = 0)
    (hlim : ∀ᵐ x ∂η, Tendsto (fun n => F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n => ∫ x, F n x ∂η) atTop (𝓝 (∫ x, G x ∂η)) := by
  apply tendsto_integral_of_dominated_convergence (W.indicator (fun _ => C))
  · exact fun n => (hcont n).aestronglyMeasurable
  · exact (integrable_indicator_iff hW).mpr (integrableOn_const hfin.ne)
  · intro n
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ W
      · simpa [hx] using hbound n x
      · simp [hx, hout n x hx]
  · exact hlim

private def WindowApprox (η : Measure E2) (U : Set E2)
    (f : ℕ → 𝓢(E2, ℂ)) : Prop :=
  (∀ n, tsupport (f n) ⊆ U) ∧
  (∀ n x, ‖f n x‖ ≤ 1) ∧
  (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (windowValue U x))) ∧
  Tendsto (fun n => ∫ x, powerTest (f n) x ∂η) atTop (𝓝 (η.real U)) ∧
  Tendsto (fun n => ∫ x, gainTest (f n) x ∂η) atTop (𝓝 (η.real U))

private lemma window_approximation {η : Measure E2} {W U : Set E2}
    (hW : MeasurableSet W) (hfin : η W < ⊤)
    (hb : W ⊆ Metric.ball (0 : E2) 2)
    (ho : IsOpen U) (hs : U ⊆ W) :
    ∃ f : ℕ → 𝓢(E2, ℂ), WindowApprox η U f := by
  obtain ⟨f, hf, hbound, hlim⟩ := smooth_open_sequence U ho (hs.trans hb)
  have htest : ∀ p : ℂ → ℝ, Continuous p → p 0 = 0 → p 1 = 1 →
      (∀ z, ‖z‖ ≤ 1 → ‖p z‖ ≤ 3) →
      Tendsto (fun n => ∫ x, p (f n x) ∂η) atTop (𝓝 (η.real U)) := by
    intro p hp hp₀ hp₁ hpbound
    have hi : (∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂η) = η.real U := by
      rw [integral_indicator ho.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    rw [← hi]
    apply bounded_window_limit hW hfin 3
    · exact fun n => hp.comp (f n).continuous
    · exact fun n x => hpbound _ (hbound n x)
    · intro n x hx
      have hz : f n x = 0 := by
        by_contra hne
        exact hx (hs (hf n (subset_closure hne)))
      rw [hz, hp₀]
    · exact Eventually.of_forall fun x => by
        have ht := (hp.tendsto _).comp (hlim x)
        have he : p (windowValue U x) = U.indicator (fun _ => (1 : ℝ)) x := by
          by_cases hx : x ∈ U <;> simp [windowValue, hx, hp₀, hp₁]
        rw [he] at ht
        exact ht
  refine ⟨f, hf, hbound, hlim, ?_, ?_⟩
  · apply htest (fun z => ‖z‖ ^ 2) (by fun_prop) (by simp) (by simp)
    intro z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z]
  · apply htest (fun z => 2 * z.re - ‖z‖ ^ 2) (by fun_prop)
      (by simp) (by norm_num)
    intro z hz
    rw [Real.norm_eq_abs, abs_le]
    have hr := abs_le.mp (Complex.abs_re_le_norm z)
    constructor <;> nlinarith [norm_nonneg z, sq_nonneg ‖z‖]

private lemma sub_support_window {f g : 𝓢(E2, ℂ)} {W : Set E2}
    (hf : tsupport f ⊆ W) (hg : tsupport g ⊆ W) :
    tsupport (⇑(f - g)) ⊆ W := by
  apply Set.Subset.trans _ (Set.union_subset hf hg)
  apply support_union_of_zero
  intro x hx hy
  change f x - g x = 0
  rw [hx, hy, sub_zero]

private lemma residual_window_limit {η : Measure E2} {W : Set E2}
    (hW : MeasurableSet W) (hfin : η W < ⊤)
    {P U V : Fin 3 → Set E2}
    (hP : ∀ i, P i ⊆ W) (hU : ∀ i, U i ⊆ W) (hV : ∀ i, V i ⊆ W)
    {f u v : Fin 3 → ℕ → 𝓢(E2, ℂ)}
    (hf : ∀ i, WindowApprox η (P i) (f i))
    (hu : ∀ i, WindowApprox η (U i) (u i))
    (hv : ∀ i, WindowApprox η (V i) (v i))
    (i : Fin 3)
    (he : ∀ᵐ x ∂η, windowValue (P i) x - windowValue (P 0) x =
        windowValue (U i) x - windowValue (V i) x) :
    let R := fun n => residual (fun j => f j n) (fun j => u j n) (fun j => v j n) i
    (∀ n, tsupport (R n) ⊆ W) ∧
    Tendsto (fun n => ∫ x, powerTest (R n) x ∂η) atTop (𝓝 0) := by
  let R := fun n => residual (fun j => f j n) (fun j => u j n) (fun j => v j n) i
  have hs : ∀ n, tsupport (R n) ⊆ W := by
    intro n
    exact sub_support_window
      (sub_support_window (((hf i).1 n).trans (hP i))
        (((hf 0).1 n).trans (hP 0)))
      (sub_support_window (((hu i).1 n).trans (hU i))
        (((hv i).1 n).trans (hV i)))
  refine ⟨hs, ?_⟩
  have ht : Tendsto (fun n => ∫ x, powerTest (R n) x ∂η)
      atTop (𝓝 (∫ _x : E2, (0 : ℝ) ∂η)) := by
    apply bounded_window_limit hW hfin 16
    · exact fun n => (R n).continuous.norm.pow 2
    · intro n x
      have hb : ‖R n x‖ ≤ 4 := by
        change ‖(f i n x - f 0 n x) - (u i n x - v i n x)‖ ≤ 4
        linarith only [norm_sub_le (f i n x - f 0 n x) (u i n x - v i n x),
          norm_sub_le (f i n x) (f 0 n x), norm_sub_le (u i n x) (v i n x),
          (hf i).2.1 n x, (hf 0).2.1 n x, (hu i).2.1 n x, (hv i).2.1 n x]
      unfold powerTest
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (R n x)]
    · intro n x hx
      have hz : R n x = 0 := by
        by_contra hne
        exact hx (hs n (subset_closure hne))
      simp [powerTest, hz]
    · filter_upwards [he] with x hx
      have hh := (((hf i).2.2.1 x).sub ((hf 0).2.2.1 x)).sub
        (((hu i).2.2.1 x).sub ((hv i).2.2.1 x))
      rw [hx, sub_self] at hh
      have hp := hh.norm.pow 2
      rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hp
      exact hp
  rw [integral_zero] at ht
  exact ht

private lemma angular_tests (η : Measure E2) (k : ℕ) (h t : ℝ)
    (heq : DiffractionEquality η k h t)
    (hkht : (k = 4 ∧ h = 1 / Real.sqrt 2 ∧ t = 1 / 2) ∨
            (k = 3 ∧ h = 1 / Real.sqrt 3 ∧ t = 1 / Real.sqrt 12)) :
    ∃ z : E2, ‖z‖ = h ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 2 →
      ∃ b : ℝ, 0 < b ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ f u v : Fin 3 → 𝓢(E2, ℂ), ∀ i,
        tsupport (f i) ⊆ Metric.ball (frequencies k z i) ρ ∧
        b < (∫ ξ, powerTest (f i) ξ ∂η) ∧
        (∫ ξ, powerTest (f i) ξ ∂η) < 2 * b ∧
        HalfDisk (u i) ∧ HalfDisk (v i) ∧
        1 - ε < (∫ ξ, gainTest (u i) ξ ∂η) ∧
        1 - ε < (∫ ξ, gainTest (v i) ξ ∂η) ∧
        tsupport (residual f u v i) ⊆ Metric.ball (0 : E2) 2 ∧
        (∫ ξ, powerTest (residual f u v i) ξ ∂η) < ε := by
  let W := Metric.ball (0 : E2) (1 / 2 + t)
  have hW : MeasurableSet W := Metric.isOpen_ball.measurableSet
  have hfin : η W < ⊤ := by
    let A := {ξ : E2 | ‖ξ‖ = h}
    let B := {ξ : E2 | ‖ξ‖ < 1 / 2 + t ∧ ‖ξ‖ ≠ h}
    have hsub : W ⊆ A ∪ B := by
      intro x hx
      rw [show W = Metric.ball (0 : E2) (1 / 2 + t) from rfl,
        Metric.mem_ball, dist_zero_right] at hx
      by_cases he : ‖x‖ = h
      · exact Or.inl he
      · exact Or.inr ⟨hx, he⟩
    calc
      η W ≤ η A + η B := (measure_mono hsub).trans (measure_union_le _ _)
      _ < ⊤ := by
        have hA : η A = (k : ℝ≥0∞) := heq.1
        have hB : η B = 0 := heq.2.1
        rw [hA, hB, add_zero]
        exact ENNReal.natCast_lt_top _
  have hbW : W ⊆ Metric.ball (0 : E2) 2 := by
    apply Metric.ball_subset_ball
    rcases hkht with ⟨_, _, ht⟩ | ⟨_, _, ht⟩
    · rw [ht]
      norm_num
    · rw [ht]
      have hs : 1 ≤ Real.sqrt 12 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12),
          Real.sqrt_nonneg 12]
      have hd : 1 / Real.sqrt 12 ≤ 1 :=
        (div_le_iff₀ (by positivity : 0 < Real.sqrt 12)).mpr (by linarith)
      linarith
  obtain ⟨z, hz, hwindows⟩ := angular_windows η k h t heq hkht
  refine ⟨z, hz, ?_⟩
  intro ρ hρ hρhalf
  obtain ⟨P, U, V, hpos, hP, hU, hV, he⟩ := hwindows ρ hρ hρhalf
  have hPm : ∀ i, P i ⊆ W := fun i => (hP i).2.1
  have hUm : ∀ i, U i ⊆ W := fun i => (hU i).2.1
  have hVm : ∀ i, V i ⊆ W := fun i => (hV i).2.1
  have hUo : ∀ i, IsOpen (U i) := by
    intro i
    obtain ⟨c, hc⟩ := (hU i).1
    rw [hc]
    exact Metric.isOpen_ball
  have hVo : ∀ i, IsOpen (V i) := by
    intro i
    obtain ⟨c, hc⟩ := (hV i).1
    rw [hc]
    exact Metric.isOpen_ball
  choose f hf using fun i =>
    window_approximation hW hfin hbW (hP i).1 (hPm i)
  choose u hu using fun i =>
    window_approximation hW hfin hbW (hUo i) (hUm i)
  choose v hv using fun i =>
    window_approximation hW hfin hbW (hVo i) (hVm i)
  let m := η.real (P 0)
  have hm : 0 < m := ENNReal.toReal_pos hpos.ne'
    ((measure_mono (hPm 0)).trans_lt hfin).ne
  let b := 3 * m / 4
  have hb : 0 < b := by unfold b; linarith
  have hlo : b < m := by unfold b; linarith
  have hhi : m < 2 * b := by unfold b; linarith
  refine ⟨b, hb, ?_⟩
  intro ε hε
  let R := fun (i : Fin 3) (n : ℕ) =>
    residual (fun j => f j n) (fun j => u j n) (fun j => v j n) i
  have hR := fun i => residual_window_limit hW hfin hPm hUm hVm hf hu hv i (he i)
  have hev : ∀ᶠ n in atTop, ∀ i : Fin 3,
      b < (∫ x, powerTest (f i n) x ∂η) ∧
      (∫ x, powerTest (f i n) x ∂η) < 2 * b ∧
      1 - ε < (∫ x, gainTest (u i n) x ∂η) ∧
      1 - ε < (∫ x, gainTest (v i n) x ∂η) ∧
      (∫ x, powerTest (R i n) x ∂η) < ε := by
    rw [Filter.eventually_all]
    intro i
    have hp := (hf i).2.2.2.1
    have hu' := (hu i).2.2.2.2
    have hv' := (hv i).2.2.2.2
    have hpm : η.real (P i) = m := by
      unfold m Measure.real
      rw [(hP i).2.2.2]
    have hum : η.real (U i) = 1 := by
      simp [Measure.real, (hU i).2.2]
    have hvm : η.real (V i) = 1 := by
      simp [Measure.real, (hV i).2.2]
    rw [hpm] at hp
    rw [hum] at hu'
    rw [hvm] at hv'
    have hε' : 1 - ε < 1 := by linarith
    filter_upwards [hp.eventually (Ioi_mem_nhds hlo),
      hp.eventually (Iio_mem_nhds hhi),
      hu'.eventually (Ioi_mem_nhds hε'), hv'.eventually (Ioi_mem_nhds hε'),
      (hR i).2.eventually (Iio_mem_nhds hε)] with n hn₁ hn₂ hn₃ hn₄ hn₅
    exact ⟨hn₁, hn₂, hn₃, hn₄, hn₅⟩
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨fun i => f i n, fun i => u i n, fun i => v i n, ?_⟩
  intro i
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hn i
  refine ⟨((hf i).1 n).trans (hP i).2.2.1, h₁, h₂, ?_, ?_,
    h₃, h₄, ((hR i).1 n).trans hbW, h₅⟩
  · obtain ⟨c, hc⟩ := (hU i).1
    exact ⟨c, ((hu i).1 n).trans (le_of_eq hc)⟩
  · obtain ⟨c, hc⟩ := (hV i).1
    exact ⟨c, ((hv i).1 n).trans (le_of_eq hc)⟩

section Sampling

variable {X : Config} {D : PlanarLayerDecomp X}
variable {S : Set D.Layer} {a : E2} {k : ℕ} {h t : ℝ}

private def observe (L : SubfamilyLimitData D S a k h t)
    (n : ℕ) (φ : E2 → ℝ) : ℝ :=
  (L.Z n)⁻¹ * ∫ ξ : E2, φ ξ *
    ‖∑ l ∈ (L.td.local_finite (L.R n)).toFinset.filter (· ∈ S),
      (layerWeight D l : ℂ) * layerMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I *
          (⟪D.transverse l, ξ⟫_ℝ : ℂ))‖ ^ 2

private lemma observe_power (L : SubfamilyLimitData D S a k h t)
    {f : 𝓢(E2, ℂ)} {c : E2} {r : ℝ}
    (hf : tsupport f ⊆ Metric.ball c r) :
    Tendsto (fun n => observe L n (powerTest f)) atTop
      (𝓝 (∫ ξ, powerTest f ξ ∂L.η)) := by
  apply L.hη_vague
  · exact f.continuous.norm.pow 2
  · exact compact_comp_of_ball hf (fun z => ‖z‖ ^ 2) (by simp)

private lemma observe_gain (L : SubfamilyLimitData D S a k h t)
    {f : 𝓢(E2, ℂ)} (hf : HalfDisk f) :
    Tendsto (fun n => observe L n (gainTest f)) atTop
      (𝓝 (∫ ξ, gainTest f ξ ∂L.η)) := by
  obtain ⟨c, hc⟩ := hf
  apply L.hη_vague
  · unfold gainTest
    fun_prop
  · exact compact_comp_of_ball hc (fun z => 2 * z.re - ‖z‖ ^ 2) (by simp)

private lemma observe_power_nonneg (L : SubfamilyLimitData D S a k h t)
    (n : ℕ) (f : 𝓢(E2, ℂ)) :
    0 ≤ observe L n (powerTest f) := by
  unfold observe powerTest
  apply mul_nonneg (inv_nonneg.mpr (L.hZ_pos n).le)
  exact integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma finite_energy_of_weighted_sum
    (td : TransverseData D) {F : D.Layer → ℂ} {a₀ : ℝ}
    (hs : HasSum (fun l => layerWeight D l * ‖F l‖ ^ 2) a₀) :
    EnergyLe (fun l => ‖F l‖) a₀ := by
  obtain ⟨W, hW⟩ := td.weight_bounds
  intro s
  calc
    (∑ l ∈ s, ‖F l‖ ^ 2) ≤ ∑ l ∈ s, layerWeight D l * ‖F l‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro l _
      exact le_mul_of_one_le_left (sq_nonneg _) (hW l).1
    _ ≤ a₀ := by
      by_contra! hlt
      have hev : ∀ᶠ u : Finset D.Layer in atTop,
          (∑ l ∈ u, layerWeight D l * ‖F l‖ ^ 2) <
            ∑ l ∈ s, layerWeight D l * ‖F l‖ ^ 2 :=
        hs.eventually (Iio_mem_nhds hlt)
      obtain ⟨u, hu, hsu⟩ := (hev.and (eventually_ge_atTop s)).exists
      exact hu.not_ge (Finset.sum_le_sum_of_subset_of_nonneg hsu
        (fun l _ _ => mul_nonneg (le_trans zero_le_one (hW l).1) (sq_nonneg _)))

private lemma finite_capture_of_weighted_sum
    {W : ℝ} (hW : ∀ l, layerWeight D l ≤ W)
    {F : D.Layer → ℂ} {a₀ : ℝ}
    (hs : HasSum (fun l => layerWeight D l * ‖F l‖ ^ 2) a₀) :
    ∃ s : Finset D.Layer, a₀ ≤ 2 * W * ∑ l ∈ s, ‖F l‖ ^ 2 := by
  by_cases ha : 0 < a₀
  · have hhalf : a₀ / 2 < a₀ := by linarith
    obtain ⟨s, hs'⟩ := (hs.eventually (Ioi_mem_nhds hhalf)).exists
    change a₀ / 2 < ∑ l ∈ s, layerWeight D l * ‖F l‖ ^ 2 at hs'
    have hle : (∑ l ∈ s, layerWeight D l * ‖F l‖ ^ 2) ≤
        W * ∑ l ∈ s, ‖F l‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (hW l) (sq_nonneg _)
    refine ⟨s, ?_⟩
    linarith
  · refine ⟨∅, ?_⟩
    simpa using le_of_not_gt ha

private lemma translate_ball_integral (F : E2 → ℝ) (p : E2) (R : ℝ) :
    (∫ x in Metric.ball p R, F x) =
      ∫ y in Metric.ball (0 : E2) R, F (p + y) := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  rw [← integral_add_left_eq_self (μ := volume)
    ((Metric.ball p R).indicator F) p]
  apply integral_congr_ae
  filter_upwards with y
  simp [Set.indicator, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]

private lemma continuous_integrable_ball {F : E2 → ℝ} (hF : Continuous F)
    (p : E2) (R : ℝ) :
    IntegrableOn F (Metric.ball p R) volume :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall p R)).mono_set
    Metric.ball_subset_closedBall

private lemma wave_add (x y z : E2) :
    wave (x + y) z = wave x z * wave y z := by
  unfold wave
  rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma demodulated_difference (F : E2 → ℂ) (z x y : E2) :
    ‖wave (-x) z * F x - wave (-y) z * F y‖ =
      ‖F x - wave (x - y) z * F y‖ := by
  have hw : wave (-x) z * wave (x - y) z = wave (-y) z := by
    rw [← wave_add]
    congr 1
    abel
  calc
    ‖wave (-x) z * F x - wave (-y) z * F y‖ =
        ‖wave (-x) z * (F x - wave (x - y) z * F y)‖ := by
      rw [mul_sub, ← mul_assoc, hw]
    _ = _ := by rw [norm_mul, norm_wave, one_mul]

private lemma local_maximizer (td : TransverseData D)
    (M : ℝ) (hM : 0 ≤ M) (P : E2 → ℂ) :
    ∃ f : D.Layer → D.Layer,
      (∀ r, ‖D.transverse (f r) - D.transverse r‖ ≤ M) ∧
      ∀ r l, ‖D.transverse l - D.transverse r‖ ≤ M →
        ‖P (D.transverse l) - P (D.transverse r)‖ ≤
          ‖P (D.transverse (f r)) - P (D.transverse r)‖ := by
  have hex : ∀ r : D.Layer, ∃ j : D.Layer,
      ‖D.transverse j - D.transverse r‖ ≤ M ∧
      ∀ l, ‖D.transverse l - D.transverse r‖ ≤ M →
        ‖P (D.transverse l) - P (D.transverse r)‖ ≤
          ‖P (D.transverse j) - P (D.transverse r)‖ := by
    intro r
    let s := (td.local_finite (M + ‖D.transverse r‖ + 1)).toFinset.filter
      (fun l => ‖D.transverse l - D.transverse r‖ ≤ M)
    have hmem : ∀ l, ‖D.transverse l - D.transverse r‖ ≤ M → l ∈ s := by
      intro l hl
      refine Finset.mem_filter.mpr ⟨?_, hl⟩
      rw [Set.Finite.mem_toFinset]
      change ‖D.transverse l‖ < M + ‖D.transverse r‖ + 1
      have htri := norm_add_le (D.transverse l - D.transverse r) (D.transverse r)
      rw [sub_add_cancel] at htri
      linarith
    have hr : r ∈ s := hmem r (by simpa using hM)
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image
      (fun l => ‖P (D.transverse l) - P (D.transverse r)‖) ⟨r, hr⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2, fun l hl => hmax l (hmem l hl)⟩
  choose f hf hmax using hex
  exact ⟨f, hf, hmax⟩

private lemma integrated_shift_energy
    (P : E2 → ℂ) (hP : Continuous P) (R A : ℝ)
    (hshift : ∀ y : E2, ‖y‖ < R →
      EnergyLe (fun r => ‖P (D.transverse r + y) - P (D.transverse r)‖) A) :
    EnergyLe (fun r => Real.sqrt (∫ x in Metric.ball (D.transverse r) R,
      ‖P x - P (D.transverse r)‖ ^ 2))
      (volume.real (Metric.ball (0 : E2) R) * A) := by
  intro s
  let F : D.Layer → E2 → ℝ := fun r y =>
    ‖P (D.transverse r + y) - P (D.transverse r)‖ ^ 2
  have hF : ∀ r, Continuous (F r) := by
    intro r
    unfold F
    fun_prop
  have hi : ∀ r, IntegrableOn (F r) (Metric.ball (0 : E2) R) volume :=
    fun r => continuous_integrable_ball (hF r) _ _
  calc
    (∑ r ∈ s, Real.sqrt (∫ x in Metric.ball (D.transverse r) R,
        ‖P x - P (D.transverse r)‖ ^ 2) ^ 2) =
        ∑ r ∈ s, ∫ y in Metric.ball (0 : E2) R, F r y := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
      exact translate_ball_integral (fun x => ‖P x - P (D.transverse r)‖ ^ 2)
        (D.transverse r) R
    _ = ∫ y in Metric.ball (0 : E2) R, ∑ r ∈ s, F r y := by
      rw [integral_finsetSum s (fun r _ => hi r)]
    _ ≤ ∫ _y in Metric.ball (0 : E2) R, A := by
      apply setIntegral_mono_on
        (integrable_finsetSum s (fun r _ => hi r))
        (continuous_integrable_ball continuous_const _ _)
        Metric.isOpen_ball.measurableSet
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact hshift y hy s
    _ = volume.real (Metric.ball (0 : E2) R) * A := by
      rw [setIntegral_const, smul_eq_mul]

private lemma averaged_pair_bound
    (P : E2 → ℂ) (hP : Continuous P) (M : ℝ) (hM : 0 ≤ M)
    (p q : E2) (hpq : ‖q - p‖ ≤ M) :
    volume.real (Metric.ball (0 : E2) 1) * ‖P q - P p‖ ^ 2 ≤
      2 * ((∫ x in Metric.ball p (M + 1), ‖P x - P p‖ ^ 2) +
        ∫ x in Metric.ball q (M + 1), ‖P x - P q‖ ^ 2) := by
  let F : E2 → E2 → ℝ := fun z x => ‖P x - P z‖ ^ 2
  have hF : ∀ z, Continuous (F z) := by
    intro z
    unfold F
    fun_prop
  have hsub : Metric.ball p 1 ⊆ Metric.ball q (M + 1) := by
    intro x hx
    rw [Metric.mem_ball] at hx ⊢
    have hdist : dist p q ≤ M := by
      rw [dist_comm, dist_eq_norm]
      exact hpq
    linarith [dist_triangle x p q]
  have hmono : ∀ z : E2, Metric.ball p 1 ⊆ Metric.ball z (M + 1) →
      (∫ x in Metric.ball p 1, F z x) ≤ ∫ x in Metric.ball z (M + 1), F z x := by
    intro z hz
    apply setIntegral_mono_set (continuous_integrable_ball (hF z) _ _)
    · exact Eventually.of_forall (fun x => sq_nonneg _)
    · exact Eventually.of_forall (fun _ hx => hz hx)
  have hp := hmono p (Metric.ball_subset_ball (by linarith))
  have hq := hmono q hsub
  have hi : ∀ z, IntegrableOn (F z) (Metric.ball p 1) volume :=
    fun z => continuous_integrable_ball (hF z) _ _
  calc
    volume.real (Metric.ball (0 : E2) 1) * ‖P q - P p‖ ^ 2 =
        ∫ _x in Metric.ball p 1, ‖P q - P p‖ ^ 2 := by
      rw [translate_ball_integral, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Metric.ball p 1, 2 * (F p x + F q x) := by
      apply setIntegral_mono_on
        (continuous_integrable_ball continuous_const _ _)
        (((hi p).add (hi q)).const_mul 2) Metric.isOpen_ball.measurableSet
      intro x _
      have htri : ‖P q - P p‖ ≤ ‖P x - P p‖ + ‖P x - P q‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
        linarith [dist_triangle (P q) (P x) (P p), dist_comm (P q) (P x)]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      change ‖P q - P p‖ ^ 2 ≤
        2 * (‖P x - P p‖ ^ 2 + ‖P x - P q‖ ^ 2)
      nlinarith only [hsq, sq_nonneg (‖P x - P p‖ - ‖P x - P q‖)]
    _ = 2 * ((∫ x in Metric.ball p 1, F p x) +
        ∫ x in Metric.ball p 1, F q x) := by
      rw [integral_const_mul, integral_add (hi p) (hi q)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hp hq) (by norm_num)

private lemma local_shift_energy (td : TransverseData D)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : E2 → ℂ), Continuous P →
      ∀ A : ℝ, (∀ y : E2, ‖y‖ < M + 1 →
        EnergyLe (fun r => ‖P (D.transverse r + y) - P (D.transverse r)‖) A) →
      ∃ e : D.Layer → ℝ,
        (∀ r, 0 ≤ e r) ∧
        (∀ r l, ‖D.transverse l - D.transverse r‖ ≤ M →
          ‖P (D.transverse l) - P (D.transverse r)‖ ≤ e r) ∧
        EnergyLe e (C * A) := by
  obtain ⟨B, hB⟩ := count_in_ball td M
  let V := volume.real (Metric.ball (0 : E2) 1)
  let W := volume.real (Metric.ball (0 : E2) (M + 1))
  have hV : 0 < V := by
    unfold V Measure.real
    apply ENNReal.toReal_pos
    · exact (Metric.isOpen_ball.measure_pos volume
        ⟨0, Metric.mem_ball_self one_pos⟩).ne'
    · exact measure_ball_lt_top.ne
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  let C := 2 * (1 + (B : ℝ)) * W / V
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro P hP A hshift
  obtain ⟨f, hf, hmax⟩ := local_maximizer td M hM P
  let e : D.Layer → ℝ := fun r =>
    ‖P (D.transverse (f r)) - P (D.transverse r)‖
  let g : D.Layer → ℝ := fun r =>
    Real.sqrt (∫ x in Metric.ball (D.transverse r) (M + 1),
      ‖P x - P (D.transverse r)‖ ^ 2)
  have hg : EnergyLe g (W * A) :=
    integrated_shift_energy P hP (M + 1) A hshift
  have hgf := energy_pullback M B hB f hf hg
  have hpair : ∀ r, V * e r ^ 2 ≤ 2 * (g r ^ 2 + g (f r) ^ 2) := by
    intro r
    unfold g
    rw [Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    exact averaged_pair_bound P hP M hM _ _ (hf r)
  refine ⟨e, fun _ => norm_nonneg _, hmax, ?_⟩
  intro s
  apply le_of_mul_le_mul_left _ hV
  calc
    V * (∑ r ∈ s, e r ^ 2) = ∑ r ∈ s, V * e r ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ r ∈ s, 2 * (g r ^ 2 + g (f r) ^ 2) :=
      Finset.sum_le_sum (fun r _ => hpair r)
    _ = 2 * ((∑ r ∈ s, g r ^ 2) + ∑ r ∈ s, g (f r) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (W * A + (B : ℝ) * (W * A)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hg s) (hgf s)) (by norm_num)
    _ = V * (C * A) := by
      unfold C
      field_simp
      <;> ring

open scoped ContDiff ComplexConjugate

private def synthesize (g : E2 → ℂ) (x : E2) : ℂ :=
  ∫ ξ : E2, wave x ξ * g ξ

private def sampleMass (g : E2 → ℂ) : ℝ :=
  ∫ ξ : E2, ‖g ξ‖ ^ 2

private lemma tsupport_of_zero_imp {α β : Type} [Zero α] [Zero β]
    {f : E2 → α} {g : E2 → β}
    (h : ∀ x, f x = 0 → g x = 0) :
    tsupport g ⊆ tsupport f := by
  apply closure_mono
  intro x hx
  exact fun hzero => hx (h x hzero)

private lemma compact_of_zero_imp {α β : Type} [Zero α] [Zero β]
    {f : E2 → α} {g : E2 → β} (hf : HasCompactSupport f)
    (h : ∀ x, f x = 0 → g x = 0) :
    HasCompactSupport g := by
  change IsCompact (tsupport g)
  have hc : IsCompact (tsupport f) := hf
  exact hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_of_zero_imp h)

private lemma compact_of_ball {g : E2 → ℂ} {z : E2} {ρ : ℝ}
    (hg : tsupport g ⊆ Metric.ball z ρ) : HasCompactSupport g := by
  change IsCompact (tsupport g)
  exact (isCompact_closedBall z ρ).of_isClosed_subset (isClosed_tsupport _)
    (hg.trans Metric.ball_subset_closedBall)

private lemma wave_smooth (x : E2) :
    ContDiff ℝ ∞ (fun ξ => wave x ξ) := by
  have hi : ContDiff ℝ ∞ (fun ξ : E2 => ⟪x, ξ⟫_ℝ) :=
    (innerSL ℝ x).contDiff
  have hc : ContDiff ℝ ∞ (fun ξ : E2 => (⟪x, ξ⟫_ℝ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hi
  unfold wave
  fun_prop

private lemma wave_conj_neg (x ξ : E2) :
    conj (wave (-x) ξ) = wave x ξ := by
  apply mul_left_cancel₀
    (show wave (-x) ξ ≠ 0 from Complex.exp_ne_zero _)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_wave, ← wave_add]
  simp [wave]

private lemma synthesize_integrable {g : E2 → ℂ}
    (hg : Continuous g) (hi : Integrable g) (x : E2) :
    Integrable (fun ξ => wave x ξ * g ξ) := by
  apply hi.norm.mono' (((wave_smooth x).continuous.mul hg).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => by
    change ‖wave x ξ * g ξ‖ ≤ ‖g ξ‖
    rw [norm_mul, norm_wave, one_mul]

private lemma synthesize_continuous {g : E2 → ℂ}
    (hg : Continuous g) (hi : Integrable g) :
    Continuous (synthesize g) := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  simp only [Function.comp_def, synthesize]
  apply tendsto_integral_of_dominated_convergence (fun ξ => ‖g ξ‖)
  · exact fun n => (synthesize_integrable hg hi _).aestronglyMeasurable
  · exact hi.norm
  · intro n
    exact Eventually.of_forall fun ξ => by
      rw [norm_mul, norm_wave, one_mul]
  · exact Eventually.of_forall fun ξ =>
      (((continuous_wave ξ).tendsto _).comp hu).mul tendsto_const_nhds

private lemma mass_integrable {g : E2 → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun ξ => ‖g ξ‖ ^ 2) := by
  apply (hg.norm.pow 2).integrable_of_hasCompactSupport
  exact compact_of_zero_imp hc (fun ξ hξ => by simp [hξ])

private lemma mass_mono {f g : E2 → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hle : ∀ ξ, ‖f ξ‖ ≤ ‖g ξ‖) :
    sampleMass f ≤ sampleMass g := by
  apply integral_mono (mass_integrable hf hfc) (mass_integrable hg hgc)
  intro ξ
  exact pow_le_pow_left₀ (norm_nonneg _) (hle ξ) 2

private lemma fourier_reflected (g : E2 → ℂ) (x : E2) :
    𝓕 (fun y : E2 => g (-y)) x = synthesize g x := by
  rw [← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq']
  unfold synthesize
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul]
  have he :
      Complex.exp (((2 * Real.pi * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        wave x y := by
    unfold wave
    rw [real_inner_comm y x]
    push_cast
    congr 1
    ring
  rw [he]

private lemma fourier_conjugated (g : E2 → ℂ) (x : E2) :
    𝓕 (fun y : E2 => conj (g y)) x = conj (synthesize g x) := by
  rw [Real.fourier_eq']
  unfold synthesize
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [smul_eq_mul, map_mul]
  have hw : conj (wave x y) = wave (-x) y := by
    simpa only [neg_neg] using wave_conj_neg (-x) y
  rw [hw]
  have he :
      Complex.exp (((-2 * Real.pi * ⟪y, x⟫_ℝ : ℝ) : ℂ) * Complex.I) =
        wave (-x) y := by
    unfold wave
    rw [inner_neg_left, real_inner_comm y x]
    push_cast
    congr 1
    ring
  rw [he]

private lemma smooth_conjugated {g : E2 → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun y => conj (g y)) := by
  have hr : ContDiff ℝ ∞ (fun y => ((g y).re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hg)
  have he : (fun y => conj (g y)) = (fun y => (2 : ℂ) * (g y).re - g y) := by
    funext y
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [he]
  exact (contDiff_const.mul hr).sub hg

private lemma synthesize_disk (td : TransverseData D)
    {g : E2 → ℂ} (hg : ContDiff ℝ ∞ g)
    {z : E2} (hs : tsupport g ⊆ Metric.ball z (1 / 2)) :
    HasSum (fun l => layerWeight D l * ‖synthesize g (D.transverse l)‖ ^ 2)
      (sampleMass g) := by
  have hc := compact_of_ball hs
  have hneg : tsupport (fun y : E2 => g (-y)) ⊆
      Metric.ball (-z) (1 / 2) := by
    have hpre : tsupport (fun y : E2 => g (-y)) ⊆
        (fun y : E2 => -y) ⁻¹' tsupport g := by
      apply closure_minimal _ ((isClosed_tsupport g).preimage continuous_neg)
      intro y hy
      exact subset_closure hy
    intro y hy
    have hm : -y ∈ Metric.ball z (1 / 2) := hs (hpre hy)
    rw [Metric.mem_ball, dist_eq_norm] at hm ⊢
    rw [show -y - z = -(y - -z) by abel, norm_neg] at hm
    exact hm
  have hcn : HasCompactSupport (fun y : E2 => g (-y)) := compact_of_ball hneg
  have hcc : HasCompactSupport (fun y : E2 => conj (g y)) :=
    compact_of_zero_imp hc (fun y hy => by simp [hy])
  let f : 𝓢(E2, ℂ) := hcn.toSchwartzMap (hg.comp contDiff_id.neg)
  let v : 𝓢(E2, ℂ) := hcc.toSchwartzMap (smooth_conjugated hg)
  let F : 𝓢(E2, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) v f
  have hF : ∀ x, F x = ∫ y : E2, conj (g y) * g (-(x - y)) := by
    intro x
    unfold F
    rw [SchwartzMap.convolution_apply]
    rfl
  let K := tsupport g
  have hK : IsCompact K := hc
  let diff : E2 × E2 → E2 := fun p => p.1 - p.2
  have hd : Continuous diff := continuous_fst.sub continuous_snd
  have hdiff : tsupport F ⊆ diff '' (K ×ˢ K) := by
    apply closure_minimal _ ((hK.prod hK).image hd).isClosed
    intro x hx
    by_contra hout
    apply hx
    rw [hF]
    have hz : (fun y : E2 => conj (g y) * g (-(x - y))) = 0 := by
      funext y
      by_cases hy : g y = 0
      · simp [hy]
      by_cases hy' : g (-(x - y)) = 0
      · rw [hy', mul_zero]
        rfl
      exfalso
      apply hout
      refine ⟨(y, -(x - y)), ⟨subset_closure hy, subset_closure hy'⟩, ?_⟩
      change y - -(x - y) = x
      abel
    rw [hz]
    simp
  have hFs : tsupport F ⊆ Metric.ball (0 : E2) 1 := by
    intro x hx
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := hdiff hx
    have hp := hs hpq.1
    have hq := hs hpq.2
    rw [Metric.mem_ball] at hp hq
    rw [Metric.mem_ball, dist_zero_right]
    change ‖p - q‖ < 1
    rw [← dist_eq_norm]
    linarith [dist_triangle p z q, dist_comm z q]
  have hFzero : F 0 = (sampleMass g : ℂ) := by
    rw [hF]
    calc
      (∫ y : E2, conj (g y) * g (-(0 - y))) =
          ∫ y : E2, ((‖g y‖ ^ 2 : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [zero_sub, neg_neg, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      _ = (sampleMass g : ℂ) := by
        exact Complex.ofRealCLM.integral_comp_comm (mass_integrable hg.continuous hc)
  have hFT : ∀ x, (𝓕 F) x = ((‖synthesize g x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have hv : 𝓕 (v : E2 → ℂ) x = conj (synthesize g x) :=
      fourier_conjugated g x
    have hf : 𝓕 (f : E2 → ℂ) x = synthesize g x :=
      fourier_reflected g x
    unfold F
    rw [SchwartzMap.fourier_convolution_apply,
      Real.fourier_mul_convolution_eq v.integrable f.integrable,
      hv, hf, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht : Tendsto (fun s : Finset D.Layer =>
      ∑ l ∈ s, (layerWeight D l : ℂ) * (𝓕 F) (D.transverse l))
      atTop (𝓝 (F 0)) :=
    td.unweighted_gap F (compact_of_ball hFs) hFs
  have ht' : Tendsto (fun s : Finset D.Layer =>
      (∑ l ∈ s, (layerWeight D l : ℂ) * (𝓕 F) (D.transverse l)).re)
      atTop (𝓝 (F 0).re) :=
    (Complex.continuous_re.tendsto _).comp ht
  simp only [hFT, hFzero, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at ht'
  exact ht'

private lemma synthesize_cover (td : TransverseData D) (s : Finset E2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ g : E2 → ℂ,
      ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ ⋃ c ∈ s, Metric.ball c (1 / 4) →
      EnergyLe (fun l => ‖synthesize g (D.transverse l)‖)
        (B * sampleMass g) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, le_rfl, ?_⟩
    intro g _ _ hs
    have hz : g = 0 := by
      funext ξ
      change g ξ = 0
      by_contra hne
      have hm : ξ ∈ tsupport g := subset_closure hne
      simpa using hs hm
    subst g
    intro u
    simp [synthesize, sampleMass]
  | @insert c s hcs ih =>
    obtain ⟨B, hB, hcover⟩ := ih
    refine ⟨2 * (1 + B), by linarith, ?_⟩
    intro g hg hc hs
    let u : ContDiffBump c := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
    let f : E2 → ℂ := fun ξ => (u ξ : ℂ) * g ξ
    let v : E2 → ℂ := fun ξ => g ξ - f ξ
    have hu : ContDiff ℝ ∞ (fun ξ => (u ξ : ℂ)) := by
      have hu' : ContDiff ℝ ∞ (fun ξ => u ξ) := u.contDiff
      exact Complex.ofRealCLM.contDiff.comp hu'
    have hf : ContDiff ℝ ∞ f := hu.mul hg
    have hv : ContDiff ℝ ∞ v := hg.sub hf
    have hfzero : ∀ ξ, g ξ = 0 → f ξ = 0 := by
      intro ξ hξ
      simp [f, hξ]
    have hvzero : ∀ ξ, g ξ = 0 → v ξ = 0 := by
      intro ξ hξ
      simp [v, hξ, hfzero ξ hξ]
    have hfc := compact_of_zero_imp hc hfzero
    have hvc := compact_of_zero_imp hc hvzero
    have hfs : tsupport f ⊆ Metric.ball c (1 / 2) := by
      apply Set.Subset.trans _ (Metric.closedBall_subset_ball
        (show (3 : ℝ) / 8 < 1 / 2 by norm_num))
      apply closure_minimal _ Metric.isClosed_closedBall
      intro ξ hξ
      have hne : u ξ ≠ 0 := by
        intro hz
        apply hξ
        simp [f, hz]
      have hm : ξ ∈ Function.support (fun x => u x) := hne
      rw [u.support_eq] at hm
      exact Metric.ball_subset_closedBall hm
    have hvout : tsupport v ⊆ (Metric.ball c (1 / 4))ᶜ := by
      apply closure_minimal _ Metric.isOpen_ball.isClosed_compl
      intro ξ hξ hin
      have hone : u ξ = 1 :=
        u.one_of_mem_closedBall (Metric.ball_subset_closedBall hin)
      apply hξ
      simp [v, f, hone]
    have hvs : tsupport v ⊆ ⋃ d ∈ s, Metric.ball d (1 / 4) := by
      intro ξ hξ
      obtain ⟨d, hd⟩ := Set.mem_iUnion.mp
        (hs (tsupport_of_zero_imp hvzero hξ))
      obtain ⟨hd', hball⟩ := Set.mem_iUnion.mp hd
      rcases Finset.mem_insert.mp hd' with he | he
      · subst d
        exact False.elim (hvout hξ hball)
      · exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨he, hball⟩⟩
    have hfm : sampleMass f ≤ sampleMass g := by
      apply mass_mono hf.continuous hfc hg.continuous hc
      intro ξ
      dsimp [f]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg u.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) u.le_one
    have hvm : sampleMass v ≤ sampleMass g := by
      apply mass_mono hv.continuous hvc hg.continuous hc
      intro ξ
      have he : v ξ = ((1 - u ξ : ℝ) : ℂ) * g ξ := by
        simp only [v, f, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr u.le_one)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ u.nonneg)
    have hei := finite_energy_of_weighted_sum td (synthesize_disk td hf hfs)
    have hej := hcover v hv hvc hvs
    have hadd := energy_add hei hej
    have heq : ∀ x, synthesize g x = synthesize f x + synthesize v x := by
      intro x
      have hfi : Integrable f volume :=
        hf.continuous.integrable_of_hasCompactSupport hfc
      have hvi : Integrable v volume :=
        hv.continuous.integrable_of_hasCompactSupport hvc
      unfold synthesize
      rw [← integral_add (synthesize_integrable hf.continuous hfi x)
        (synthesize_integrable hv.continuous hvi x)]
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp [v]
      ring
    intro t
    calc
      (∑ l ∈ t, ‖synthesize g (D.transverse l)‖ ^ 2) ≤
          ∑ l ∈ t, (‖synthesize f (D.transverse l)‖ +
            ‖synthesize v (D.transverse l)‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro l _
        rw [heq]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (sampleMass f + B * sampleMass v) := hadd t
      _ ≤ 2 * (1 + B) * sampleMass g := by
        have hb := mul_le_mul_of_nonneg_left hvm (by linarith : 0 ≤ B)
        linarith

private lemma synthesize_global (td : TransverseData D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ g : E2 → ℂ,
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : E2) 2 →
      EnergyLe (fun l => ‖synthesize g (D.transverse l)‖)
        (B * sampleMass g) := by
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : E2) 2).elim_finite_subcover
    (fun c => Metric.ball c (1 / 4)) (fun _ => Metric.isOpen_ball)
    (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  obtain ⟨B, hB, hcover⟩ := synthesize_cover td s
  refine ⟨B, hB, ?_⟩
  intro g hg hgs
  exact hcover g hg (compact_of_ball hgs)
    (hgs.trans (Metric.ball_subset_closedBall.trans hs))

private lemma norm_unit_sub_one_le {w : ℂ} {t : ℝ}
    (hw : ‖w‖ = 1) (hre : w.re = Real.cos t) :
    ‖w - 1‖ ≤ ‖t‖ := by
  have hsq : ‖w - 1‖ ^ 2 = 2 - 2 * Real.cos t := by
    have h := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply, hw] at h
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    rw [← hre]
    nlinarith
  have hcos : Real.cos t =
      Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
    calc
      Real.cos t = Real.cos (t / 2 + t / 2) := by rw [add_halves]
      _ = _ := by rw [Real.cos_add]; ring
  have hsin := pow_le_pow_left₀ (abs_nonneg (Real.sin (t / 2)))
    (show |Real.sin (t / 2)| ≤ |t / 2| from Real.abs_sin_le_abs) 2
  rw [sq_abs, sq_abs] at hsin
  have hle : ‖w - 1‖ ^ 2 ≤ ‖t‖ ^ 2 := by
    rw [hsq, hcos, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsin, Real.cos_sq_add_sin_sq (t / 2)]
  nlinarith [norm_nonneg (w - 1), norm_nonneg t]

private lemma wave_difference_bound (y ξ z : E2) :
    ‖wave y ξ - wave y z‖ ≤ 2 * Real.pi * ‖y‖ * ‖ξ - z‖ := by
  have he : wave y ξ = wave y (ξ - z) * wave y z := by
    unfold wave
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      ← inner_add_right, sub_add_cancel]
  have he' : wave y (ξ - z) =
      Complex.exp (Complex.I * ((2 * Real.pi * ⟪y, ξ - z⟫_ℝ : ℝ) : ℂ)) := by
    unfold wave
    push_cast
    congr 1
    ring
  calc
    ‖wave y ξ - wave y z‖ =
        ‖(wave y (ξ - z) - 1) * wave y z‖ := by
      rw [sub_mul, one_mul, ← he]
    _ = ‖wave y (ξ - z) - 1‖ := by rw [norm_mul, norm_wave, mul_one]
    _ ≤ ‖2 * Real.pi * ⟪y, ξ - z⟫_ℝ‖ := by
      apply norm_unit_sub_one_le (norm_wave _ _)
      rw [he', Complex.exp_re]
      simp [Complex.mul_re, Complex.mul_im]
    _ ≤ 2 * Real.pi * ‖y‖ * ‖ξ - z‖ := by
      rw [norm_mul, Real.norm_eq_abs (2 * Real.pi), abs_of_pos (by positivity),
        mul_assoc (2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)

private lemma synthesize_shift (td : TransverseData D)
    {g : E2 → ℂ} (hg : ContDiff ℝ ∞ g) {z : E2} {ρ : ℝ}
    (hρ : 0 < ρ) (hρhalf : ρ < 1 / 2)
    (hs : tsupport g ⊆ Metric.ball z ρ) (y : E2) :
    EnergyLe (fun r =>
      ‖synthesize g (D.transverse r + y) -
        wave y z * synthesize g (D.transverse r)‖)
      ((2 * Real.pi * ‖y‖) ^ 2 * ρ ^ 2 * sampleMass g) := by
  let v : E2 → ℂ := fun ξ => (wave y ξ - wave y z) * g ξ
  have hv : ContDiff ℝ ∞ v :=
    ((wave_smooth y).sub contDiff_const).mul hg
  have hvs : tsupport v ⊆ tsupport g :=
    tsupport_of_zero_imp (fun ξ hξ => by simp [v, hξ])
  have hc := compact_of_ball hs
  have hvc := compact_of_ball (hvs.trans hs)
  have hi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hc
  have heq : ∀ x : E2, synthesize g (x + y) - wave y z * synthesize g x =
      synthesize v x := by
    intro x
    unfold synthesize
    rw [← integral_const_mul,
      ← integral_sub (synthesize_integrable hg.continuous hi (x + y))
        ((synthesize_integrable hg.continuous hi x).const_mul _)]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [wave_add]
    dsimp [v]
    ring
  have hval : ∀ ξ, ‖v ξ‖ ≤ (2 * Real.pi * ‖y‖ * ρ) * ‖g ξ‖ := by
    intro ξ
    by_cases hz : g ξ = 0
    · simp [v, hz]
    · have hm : ξ ∈ tsupport g := subset_closure hz
      have hdist := hs hm
      rw [Metric.mem_ball, dist_eq_norm] at hdist
      dsimp [v]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((wave_difference_bound y ξ z).trans
          (mul_le_mul_of_nonneg_left hdist.le (by positivity))) (norm_nonneg _)
  have hm : sampleMass v ≤
      (2 * Real.pi * ‖y‖) ^ 2 * ρ ^ 2 * sampleMass g := by
    unfold sampleMass
    rw [← integral_const_mul]
    apply integral_mono (mass_integrable hv.continuous hvc)
      ((mass_integrable hg.continuous hc).const_mul _)
    intro ξ
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hval ξ) 2
    rw [mul_pow, mul_pow] at hh
    exact hh
  have hen := finite_energy_of_weighted_sum td
    (synthesize_disk td hv (hvs.trans (hs.trans (Metric.ball_subset_ball hρhalf.le))))
  intro s
  simp only [heq]
  exact (hen s).trans hm

private def sampleDensity (D : PlanarLayerDecomp X) (s : Finset D.Layer)
    (c : D.Layer → ℂ) (ξ : E2) : ℂ :=
  ∑ l ∈ s, (layerWeight D l : ℂ) * c l * wave (-D.transverse l) ξ

private lemma sampleDensity_smooth (s : Finset D.Layer) (c : D.Layer → ℂ) :
    ContDiff ℝ ∞ (sampleDensity D s c) := by
  unfold sampleDensity
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiff_const
  | @insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    exact (contDiff_const.mul (wave_smooth _)).add ih

private lemma sampleDensity_integrable (s : Finset D.Layer) (c : D.Layer → ℂ)
    (f : 𝓢(E2, ℂ)) :
    Integrable (fun ξ => f ξ * sampleDensity D s c ξ) := by
  let C := ∑ l ∈ s, ‖(layerWeight D l : ℂ) * c l‖
  have hbound : ∀ ξ, ‖sampleDensity D s c ξ‖ ≤ C := by
    intro ξ
    unfold sampleDensity C
    apply le_trans (norm_sum_le _ _)
    apply Finset.sum_le_sum
    intro l _
    rw [norm_mul, norm_wave, mul_one]
  have hi : Integrable (fun ξ : E2 => ‖f ξ‖ * C) :=
    f.integrable.norm.mul_const C
  apply hi.mono'
    ((f.continuous.mul (sampleDensity_smooth s c).continuous).aestronglyMeasurable)
  exact Eventually.of_forall fun ξ => by
    change ‖f ξ * sampleDensity D s c ξ‖ ≤ ‖f ξ‖ * C
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound ξ) (norm_nonneg _)

private lemma sampleDensity_operator (s : Finset D.Layer) (c : D.Layer → ℂ) :
    ∃ T : 𝓢(E2, ℂ) →ₗ[ℂ] (E2 → ℂ),
      (∀ f, T f = synthesize (fun ξ => f ξ * sampleDensity D s c ξ)) ∧
      (∀ f, Continuous (T f)) := by
  let A := sampleDensity D s c
  have hA : Continuous A := (sampleDensity_smooth s c).continuous
  have hi : ∀ (f : 𝓢(E2, ℂ)) (x : E2),
      Integrable (fun ξ => wave x ξ * (f ξ * A ξ)) :=
    fun f x => synthesize_integrable (f.continuous.mul hA)
      (sampleDensity_integrable s c f) x
  let T : 𝓢(E2, ℂ) →ₗ[ℂ] (E2 → ℂ) :=
    { toFun := fun f => synthesize (fun ξ => f ξ * A ξ)
      map_add' := by
        intro f g
        funext x
        change (∫ ξ, wave x ξ * ((f ξ + g ξ) * A ξ)) =
          (∫ ξ, wave x ξ * (f ξ * A ξ)) + ∫ ξ, wave x ξ * (g ξ * A ξ)
        rw [← integral_add (hi f x) (hi g x)]
        apply integral_congr_ae
        filter_upwards with ξ
        ring
      map_smul' := by
        intro b f
        funext x
        change (∫ ξ, wave x ξ * ((b * f ξ) * A ξ)) =
          b * ∫ ξ, wave x ξ * (f ξ * A ξ)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with ξ
        ring }
  refine ⟨T, fun _ => rfl, ?_⟩
  intro f
  exact synthesize_continuous (f.continuous.mul hA)
    (sampleDensity_integrable s c f)

private lemma sampleDensity_cross (s : Finset D.Layer) (c : D.Layer → ℂ)
    (f : 𝓢(E2, ℂ)) (hf : HasCompactSupport f) :
    (∫ ξ, (f ξ).re * ‖sampleDensity D s c ξ‖ ^ 2) =
      ∑ l ∈ s, layerWeight D l *
        (synthesize (fun ξ => f ξ * sampleDensity D s c ξ)
          (D.transverse l) * conj (c l)).re := by
  let A := sampleDensity D s c
  let G : E2 → ℂ := fun ξ => f ξ * A ξ
  let H : E2 → ℂ := fun ξ => f ξ * ((‖A ξ‖ ^ 2 : ℝ) : ℂ)
  let U : D.Layer → E2 → ℂ := fun l ξ =>
    (layerWeight D l : ℂ) * (wave (D.transverse l) ξ * G ξ * conj (c l))
  have hA : Continuous A := (sampleDensity_smooth s c).continuous
  have hG : Continuous G := f.continuous.mul hA
  have hi : Integrable G := sampleDensity_integrable s c f
  have hH : Integrable H := by
    have hh : Continuous H := by
      unfold H
      fun_prop
    apply hh.integrable_of_hasCompactSupport
    exact compact_of_zero_imp hf (fun ξ hξ => by simp [H, hξ])
  have hU : ∀ l, Integrable (U l) := by
    intro l
    exact ((synthesize_integrable hG hi (D.transverse l)).mul_const
      (conj (c l))).const_mul _
  have he : ∀ ξ, H ξ = ∑ l ∈ s, U l ξ := by
    intro ξ
    unfold H
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← mul_assoc]
    change G ξ * conj (sampleDensity D s c ξ) = _
    simp only [sampleDensity, map_sum, map_mul, Complex.conj_ofReal,
      wave_conj_neg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold U
    ring
  have hint : (∫ ξ, H ξ) =
      ∑ l ∈ s, (layerWeight D l : ℂ) *
        (synthesize G (D.transverse l) * conj (c l)) := by
    calc
      (∫ ξ, H ξ) = ∫ ξ, ∑ l ∈ s, U l ξ := by
        exact integral_congr_ae (Eventually.of_forall he)
      _ = _ := by
        rw [integral_finsetSum s (fun l _ => hU l)]
        apply Finset.sum_congr rfl
        intro l _
        unfold U synthesize
        rw [integral_const_mul, integral_mul_const]
  have hr := congrArg Complex.re hint
  have hreal : (∫ ξ, (H ξ).re) = (∫ ξ, H ξ).re := integral_re hH
  rw [← hreal, Complex.re_sum] at hr
  simpa only [H, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero] using hr

private lemma complex_sub_sq (x y : ℂ) :
    ‖x - y‖ ^ 2 - ‖x‖ ^ 2 = ‖y‖ ^ 2 - 2 * (x * conj y).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

private lemma sampleDensity_gain (td : TransverseData D)
    (s : Finset D.Layer) (c : D.Layer → ℂ)
    (hn : (∑ l ∈ s, layerWeight D l * ‖c l‖ ^ 2) = 1)
    (f : 𝓢(E2, ℂ)) (hf : HasCompactSupport f)
    (hp : HasSum (fun l => layerWeight D l *
      ‖synthesize (fun ξ => f ξ * sampleDensity D s c ξ) (D.transverse l)‖ ^ 2)
      (sampleMass (fun ξ => f ξ * sampleDensity D s c ξ))) :
    EnergyLe (fun l =>
      ‖synthesize (fun ξ => f ξ * sampleDensity D s c ξ) (D.transverse l) -
        (if l ∈ s then c l else 0)‖)
      (1 - ∫ ξ, gainTest f ξ * ‖sampleDensity D s c ξ‖ ^ 2) := by
  let A := sampleDensity D s c
  let G : E2 → ℂ := fun ξ => f ξ * A ξ
  let F : D.Layer → ℂ := fun l => synthesize G (D.transverse l)
  let w : D.Layer → ℂ := fun l => if l ∈ s then c l else 0
  let R : D.Layer → ℝ := fun l =>
    layerWeight D l * (‖F l - w l‖ ^ 2 - ‖F l‖ ^ 2)
  have hR : HasSum R (∑ l ∈ s, R l) := by
    apply hasSum_sum_of_ne_finset_zero
    intro l hl
    simp [R, w, hl]
  have hcross : (∫ ξ, (f ξ).re * ‖A ξ‖ ^ 2) =
      ∑ l ∈ s, layerWeight D l * (F l * conj (c l)).re :=
    sampleDensity_cross s c f hf
  have hsum : (∑ l ∈ s, R l) =
      1 - 2 * (∫ ξ, (f ξ).re * ‖A ξ‖ ^ 2) := by
    rw [hcross, ← hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [R, w, if_pos hl, complex_sub_sq]
    ring
  have hA : Continuous A := (sampleDensity_smooth s c).continuous
  have hG : Continuous G := f.continuous.mul hA
  have hGc : HasCompactSupport G :=
    compact_of_zero_imp hf (fun ξ hξ => by simp [G, hξ])
  have hi : Integrable (fun ξ => (f ξ).re * ‖A ξ‖ ^ 2) := by
    have hh : Continuous (fun ξ => (f ξ).re * ‖A ξ‖ ^ 2) := by fun_prop
    apply hh.integrable_of_hasCompactSupport
    exact compact_of_zero_imp hf (fun ξ hξ => by simp [hξ])
  have hgain : (∫ ξ, gainTest f ξ * ‖A ξ‖ ^ 2) =
      2 * (∫ ξ, (f ξ).re * ‖A ξ‖ ^ 2) - sampleMass G := by
    unfold sampleMass
    rw [← integral_const_mul, ← integral_sub (hi.const_mul 2) (mass_integrable hG hGc)]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [gainTest, G, norm_mul, mul_pow]
    ring
  apply finite_energy_of_weighted_sum td
  change HasSum (fun l => layerWeight D l * ‖F l - w l‖ ^ 2)
    (1 - ∫ ξ, gainTest f ξ * ‖A ξ‖ ^ 2)
  have hfun : (fun l => layerWeight D l * ‖F l - w l‖ ^ 2) =
      (fun l => layerWeight D l * ‖F l‖ ^ 2 + R l) := by
    funext l
    unfold R
    ring
  have heq : 1 - (∫ ξ, gainTest f ξ * ‖A ξ‖ ^ 2) =
      sampleMass G + ∑ l ∈ s, R l := by
    rw [hgain, hsum]
    ring
  rw [hfun, heq]
  exact hp.add hR

private lemma sampling_operator (L : SubfamilyLimitData D S a k h t) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ,
      ∃ (T : 𝓢(E2, ℂ) →ₗ[ℂ] (E2 → ℂ)) (w : D.Layer → ℂ),
        (∀ f, Continuous (T f)) ∧
        (∀ f : 𝓢(E2, ℂ), tsupport f ⊆ Metric.ball (0 : E2) 2 →
          EnergyLe (fun l => ‖T f (D.transverse l)‖)
            (B * observe L n (powerTest f))) ∧
        (∀ f : 𝓢(E2, ℂ), HalfDisk f →
          HasSum (fun l => layerWeight D l * ‖T f (D.transverse l)‖ ^ 2)
            (observe L n (powerTest f)) ∧
          EnergyLe (fun l => ‖T f (D.transverse l) - w l‖)
            (1 - observe L n (gainTest f))) ∧
        (∀ (f : 𝓢(E2, ℂ)) (z : E2) (ρ : ℝ),
          0 < ρ → ρ < 1 / 2 → tsupport f ⊆ Metric.ball z ρ →
          ∀ y : E2, EnergyLe (fun r =>
            ‖T f (D.transverse r + y) - wave y z * T f (D.transverse r)‖)
              ((2 * Real.pi * ‖y‖) ^ 2 * ρ ^ 2 *
                observe L n (powerTest f))) := by
  obtain ⟨B, hB, hglobal⟩ := synthesize_global L.td
  refine ⟨B, hB, ?_⟩
  intro n
  let s := (L.td.local_finite (L.R n)).toFinset.filter (· ∈ S)
  let d := Real.sqrt (L.Z n)
  have hd : 0 < d := Real.sqrt_pos.mpr (L.hZ_pos n)
  have hd2 : d ^ 2 = L.Z n := Real.sq_sqrt (L.hZ_pos n).le
  let c : D.Layer → ℂ := fun l => layerMark D a l / (d : ℂ)
  let A := sampleDensity D s c
  have hc : ∀ l, ‖c l‖ ^ 2 = 1 / L.Z n := by
    intro l
    have hm : ‖layerMark D a l‖ = 1 := norm_wave a (D.offset l)
    unfold c
    rw [norm_div, hm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd,
      div_pow, one_pow, hd2]
  have hn : (∑ l ∈ s, layerWeight D l * ‖c l‖ ^ 2) = 1 := by
    simp only [hc, ← Finset.sum_mul]
    have hz : (∑ l ∈ s, layerWeight D l) = L.Z n := (L.hZ_def n).symm
    rw [hz, one_div, mul_inv_cancel₀ (L.hZ_pos n).ne']
  have hAeq : ∀ ξ : E2, A ξ =
      (∑ l ∈ s, (layerWeight D l : ℂ) * layerMark D a l *
        Complex.exp (-2 * Real.pi * Complex.I *
          (⟪D.transverse l, ξ⟫_ℝ : ℂ))) / (d : ℂ) := by
    intro ξ
    unfold A sampleDensity
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    have he : wave (-D.transverse l) ξ =
        Complex.exp (-2 * Real.pi * Complex.I *
          (⟪D.transverse l, ξ⟫_ℝ : ℂ)) := by
      unfold wave
      rw [inner_neg_left, Complex.ofReal_neg]
      congr 1
      ring
    rw [he]
    unfold c
    ring
  have hobs : ∀ ψ : E2 → ℝ, observe L n ψ = ∫ ξ, ψ ξ * ‖A ξ‖ ^ 2 := by
    intro ψ
    unfold observe
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [hAeq, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, div_pow, hd2]
    unfold s
    ring
  let G : 𝓢(E2, ℂ) → E2 → ℂ := fun f ξ => f ξ * A ξ
  have hpow : ∀ f : 𝓢(E2, ℂ), observe L n (powerTest f) = sampleMass (G f) := by
    intro f
    rw [hobs]
    simp only [sampleMass, G, powerTest, norm_mul, mul_pow]
  have hG : ∀ f : 𝓢(E2, ℂ), ContDiff ℝ ∞ (G f) := by
    intro f
    exact (f.smooth ⊤).mul (sampleDensity_smooth s c)
  have hGs : ∀ f : 𝓢(E2, ℂ), tsupport (G f) ⊆ tsupport f := by
    intro f
    exact tsupport_of_zero_imp (fun ξ hξ => by simp [G, hξ])
  obtain ⟨T, hT, hcont⟩ := sampleDensity_operator s c
  have hT' : ∀ f, T f = synthesize (G f) := hT
  refine ⟨T, fun l => if l ∈ s then c l else 0, hcont, ?_, ?_, ?_⟩
  · intro f hf
    rw [hT', hpow]
    exact hglobal (G f) (hG f) ((hGs f).trans hf)
  · intro f hf
    obtain ⟨z, hz⟩ := hf
    have hp := synthesize_disk L.td (hG f) ((hGs f).trans hz)
    rw [hT', hpow, hobs]
    exact ⟨hp, sampleDensity_gain L.td s c hn f (compact_of_ball hz) hp⟩
  · intro f z ρ hρ hρhalf hf y
    rw [hT', hpow]
    exact synthesize_shift L.td (hG f) hρ hρhalf ((hGs f).trans hf) y

private lemma sampling_estimates (L : SubfamilyLimitData D S a k h t)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
      ∃ (T : 𝓢(E2, ℂ) →ₗ[ℂ] (D.Layer → ℂ)) (w : D.Layer → ℂ),
        (∀ f : 𝓢(E2, ℂ), tsupport f ⊆ Metric.ball (0 : E2) 2 →
          EnergyLe (fun l => ‖T f l‖) (C * observe L n (powerTest f))) ∧
        (∀ f : 𝓢(E2, ℂ), HalfDisk f →
          EnergyLe (fun l => ‖T f l - w l‖) (1 - observe L n (gainTest f))) ∧
        (∀ (f : 𝓢(E2, ℂ)) (z : E2) (ρ : ℝ),
          0 < ρ → ρ < 1 / 2 → tsupport f ⊆ Metric.ball z ρ →
          ∃ e : D.Layer → ℝ,
            (∀ l, 0 ≤ e l) ∧
            (∀ r l, ‖D.transverse l - D.transverse r‖ ≤ M →
              ‖T f l - wave (D.transverse l - D.transverse r) z * T f r‖ ≤ e r) ∧
            EnergyLe e (C * ρ ^ 2 * observe L n (powerTest f)) ∧
            (∃ s : Finset D.Layer,
              observe L n (powerTest f) ≤ C * ∑ r ∈ s, ‖T f r‖ ^ 2)) := by
  obtain ⟨B, hB, hop⟩ := sampling_operator L
  obtain ⟨W, hW⟩ := L.td.weight_bounds
  obtain ⟨K, hK, hlocal⟩ := local_shift_energy L.td M hM
  let H := (2 * Real.pi * (M + 1)) ^ 2
  let C := max B (max (2 * W) (K * H))
  have hBC : B ≤ C := le_max_left _ _
  have hWC : 2 * W ≤ C :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC : K * H ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hB.trans hBC, ?_⟩
  intro n
  obtain ⟨T, w, hcont, hglobal, hhalf, hshift⟩ := hop n
  let T' : 𝓢(E2, ℂ) →ₗ[ℂ] (D.Layer → ℂ) :=
    { toFun := fun f l => T f (D.transverse l)
      map_add' := by
        intro f g
        ext l
        simp only [map_add, Pi.add_apply]
      map_smul' := by
        intro c f
        ext l
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  refine ⟨T', w, ?_, ?_, ?_⟩
  · intro f hf
    exact energy_mono (hglobal f hf)
      (mul_le_mul_of_nonneg_right hBC (observe_power_nonneg L n f))
  · intro f hf
    exact (hhalf f hf).2
  · intro f z ρ hρ hρhalf hf
    let P : E2 → ℂ := fun x => wave (-x) z * T f x
    have hP : Continuous P :=
      ((continuous_wave z).comp continuous_neg).mul (hcont f)
    let a₀ := observe L n (powerTest f)
    have ha₀ : 0 ≤ a₀ := observe_power_nonneg L n f
    have hinc : ∀ y : E2, ‖y‖ < M + 1 →
        EnergyLe (fun r => ‖P (D.transverse r + y) - P (D.transverse r)‖)
          (H * ρ ^ 2 * a₀) := by
      intro y hy
      have hle : (2 * Real.pi * ‖y‖) ^ 2 ≤ H := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_left hy.le (by positivity)
      have henergy := energy_mono (hshift f z ρ hρ hρhalf hf y)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (sq_nonneg ρ)) ha₀)
      intro s
      simp only [P, demodulated_difference, add_sub_cancel_left]
      exact henergy s
    obtain ⟨e, he, hmove, henergy⟩ := hlocal P hP (H * ρ ^ 2 * a₀) hinc
    refine ⟨e, he, ?_, ?_, ?_⟩
    · intro r l hrl
      have hm := hmove r l hrl
      unfold P at hm
      rw [demodulated_difference] at hm
      exact hm
    · apply energy_mono henergy
      calc
        K * (H * ρ ^ 2 * a₀) = K * H * ρ ^ 2 * a₀ := by ring
        _ ≤ C * ρ ^ 2 * a₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKC (sq_nonneg _)) ha₀
    · have hfd : HalfDisk f :=
        ⟨z, hf.trans (Metric.ball_subset_ball hρhalf.le)⟩
      obtain ⟨s, hs⟩ := finite_capture_of_weighted_sum
        (fun l => (hW l).2) (hhalf f hfd).1
      refine ⟨s, hs.trans ?_⟩
      exact mul_le_mul_of_nonneg_right hWC
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private lemma choose_radius {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 200 * C ^ 2 * ρ ^ 2 ≤ δ := by
  let d := 200 * C ^ 2
  have hd : 0 < d := by unfold d; positivity
  let ρ := min (1 / 4 : ℝ) (Real.sqrt (δ / d))
  have hρ : 0 < ρ := by
    unfold ρ
    exact lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hδ hd))
  refine ⟨ρ, hρ, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  have hs : ρ ^ 2 ≤ (Real.sqrt (δ / d)) ^ 2 := by
    exact pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
  rw [Real.sq_sqrt (div_pos hδ hd).le] at hs
  change d * ρ ^ 2 ≤ δ
  rw [mul_comm]
  exact (le_div_iff₀ hd).mp hs

private lemma packet_existence (L : SubfamilyLimitData D S a k h t) :
    ∃ z : E2, ‖z‖ = h ∧ ∀ M : ℝ, 0 ≤ M →
      ∀ δ : ℝ, 0 < δ →
      ∃ (A : Fin 3 → D.Layer → ℂ) (e : D.Layer → ℝ) (s : Finset D.Layer),
        0 < (∑ r ∈ s, ‖A 0 r‖ ^ 2) ∧
        EnergyLe e (δ * ∑ r ∈ s, ‖A 0 r‖ ^ 2) ∧
        (∀ i r, ‖A i r - A 0 r‖ ≤ e r) ∧
        (∀ i r l, ‖D.transverse l - D.transverse r‖ ≤ M →
          ‖A i l - wave (D.transverse l - D.transverse r)
            (frequencies k z i) * A i r‖ ≤ e r) := by
  obtain ⟨z, hz, htests⟩ := angular_tests L.η k h t L.heq L.hkht
  refine ⟨z, hz, ?_⟩
  intro M hM δ hδ
  obtain ⟨C, hC, hsample⟩ := sampling_estimates L M hM
  have hCpos : 0 < C := by linarith
  obtain ⟨ρ, hρ, hρhalf, hsmall⟩ := choose_radius hCpos hδ
  obtain ⟨b, hb, happrox⟩ := htests ρ hρ hρhalf
  let ε := ρ ^ 2 * b
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨f, u, v, htest⟩ := happrox ε hε
  have hev : ∀ᶠ n in atTop, ∀ i : Fin 3,
      b < observe L n (powerTest (f i)) ∧
      observe L n (powerTest (f i)) < 2 * b ∧
      1 - ε < observe L n (gainTest (u i)) ∧
      1 - ε < observe L n (gainTest (v i)) ∧
      observe L n (powerTest (residual f u v i)) < ε := by
    rw [Filter.eventually_all]
    intro i
    obtain ⟨hf, hlow, hhigh, hu, hv, hgu, hgv, hr, her⟩ := htest i
    have hp := observe_power L hf
    filter_upwards [hp.eventually (Ioi_mem_nhds hlow),
      hp.eventually (Iio_mem_nhds hhigh),
      (observe_gain L hu).eventually (Ioi_mem_nhds hgu),
      (observe_gain L hv).eventually (Ioi_mem_nhds hgv),
      (observe_power L hr).eventually (Iio_mem_nhds her)]
      with n hn₁ hn₂ hn₃ hn₄ hn₅
    exact ⟨hn₁, hn₂, hn₃, hn₄, hn₅⟩
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨T, w, hglobal, hhalf, hlocal⟩ := hsample n
  have hloc := fun i : Fin 3 =>
    hlocal (f i) (frequencies k z i) ρ hρ hρhalf (htest i).1
  choose E hE using hloc
  let d := C * ε
  have hd : 0 < d := mul_pos hCpos hε
  have hεd : ε ≤ d := by
    exact le_mul_of_one_le_left hε.le hC
  let R : Fin 3 → D.Layer → ℝ := fun i l => ‖T (residual f u v i) l‖
  let U : Fin 3 → D.Layer → ℝ := fun i l => ‖T (u i) l - w l‖
  let V : Fin 3 → D.Layer → ℝ := fun i l => ‖T (v i) l - w l‖
  let Q : Fin 3 → D.Layer → ℝ :=
    fun i l => (E i l + R i l) + (U i l + V i l)
  have hEbound : ∀ i, EnergyLe (E i) (2 * d) := by
    intro i
    apply energy_mono (hE i).2.2.1
    calc
      C * ρ ^ 2 * observe L n (powerTest (f i)) ≤ C * ρ ^ 2 * (2 * b) :=
        mul_le_mul_of_nonneg_left (hn i).2.1.le (by positivity)
      _ = 2 * d := by unfold d ε; ring
  have hR : ∀ i, EnergyLe (R i) d := by
    intro i
    obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := htest i
    apply energy_mono (hglobal (residual f u v i) hr)
    exact mul_le_mul_of_nonneg_left (hn i).2.2.2.2.le hCpos.le
  have hU : ∀ i, EnergyLe (U i) d := by
    intro i
    obtain ⟨_, _, _, hu, _, _, _, _, _⟩ := htest i
    apply energy_mono (hhalf (u i) hu)
    linarith only [hεd, (hn i).2.2.1]
  have hV : ∀ i, EnergyLe (V i) d := by
    intro i
    obtain ⟨_, _, _, _, hv, _, _, _, _⟩ := htest i
    apply energy_mono (hhalf (v i) hv)
    linarith only [hεd, (hn i).2.2.2.1]
  have hQ : ∀ i, EnergyLe (Q i) (20 * d) := by
    intro i
    apply energy_mono
      (energy_add (energy_add (hEbound i) (hR i)) (energy_add (hU i) (hV i)))
    linarith
  have hQpos : ∀ i l, 0 ≤ Q i l := by
    intro i l
    exact add_nonneg (add_nonneg ((hE i).1 l) (norm_nonneg _))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  let e : D.Layer → ℝ := fun l => Q 0 l + Q 1 l + Q 2 l
  have hQle : ∀ i l, Q i l ≤ e l := by
    intro i l
    unfold e
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;>
      linarith only [hQpos 0 l, hQpos 1 l, hQpos 2 l]
  have he : EnergyLe e (200 * d) := by
    apply energy_mono (energy_three hQ)
    linarith
  obtain ⟨s, hs⟩ := (hE 0).2.2.2
  let m := ∑ r ∈ s, ‖T (f 0) r‖ ^ 2
  have hbm : b < C * m := lt_of_lt_of_le (hn 0).1 hs
  have hm : 0 < m := by
    by_contra! hm'
    exact (lt_trans hb hbm).not_ge (mul_nonpos_of_nonneg_of_nonpos hCpos.le hm')
  have hdm : 200 * d ≤ δ * m := by
    apply le_of_mul_le_mul_left _ hCpos
    calc
      C * (200 * d) = (200 * C ^ 2 * ρ ^ 2) * b := by
        unfold d ε
        ring
      _ ≤ δ * (C * m) := mul_le_mul hsmall hbm.le hb.le hδ.le
      _ = C * (δ * m) := by ring
  refine ⟨fun i => T (f i), e, s, hm, energy_mono he hdm, ?_, ?_⟩
  · intro i l
    apply le_trans _ (hQle i l)
    have hdec : T (f i) l - T (f 0) l =
        T (residual f u v i) l + ((T (u i) l - w l) - (T (v i) l - w l)) := by
      simp only [residual, map_sub, Pi.sub_apply]
      ring
    rw [hdec]
    calc
      ‖T (residual f u v i) l + ((T (u i) l - w l) - (T (v i) l - w l))‖ ≤
          ‖T (residual f u v i) l‖ + ‖(T (u i) l - w l) - (T (v i) l - w l)‖ :=
        norm_add_le _ _
      _ ≤ R i l + (U i l + V i l) :=
        add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ Q i l := by
        unfold Q
        linarith only [(hE i).1 l]
  · intro i r l hrl
    apply le_trans ((hE i).2.1 r l hrl)
    apply le_trans _ (hQle i r)
    unfold Q
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (norm_nonneg _)))

private lemma good_roots (L : SubfamilyLimitData D S a k h t) :
    ∃ (z : E2) (r : ℕ → D.Layer), ‖z‖ = h ∧
      ∀ n : ℕ, ∀ l, ‖D.transverse l - D.transverse (r n)‖ ≤ (n : ℝ) →
        ∀ i : Fin 3,
          ‖wave (D.transverse l - D.transverse (r n)) (frequencies k z i) -
            wave (D.transverse l - D.transverse (r n)) (frequencies k z 0)‖ <
              1 / ((n : ℝ) + 1) := by
  obtain ⟨z, hz, hp⟩ := packet_existence L
  have hr := fun n : ℕ =>
    select_root L.td (n : ℝ) (1 / ((n : ℝ) + 1)) (by positivity)
      (frequencies k z) (hp n (Nat.cast_nonneg _))
  choose r hr' using hr
  exact ⟨z, r, hz, hr'⟩

end Sampling

section LayerCompactness

private abbrev PairIndex := Fin 2 → ℤ
private abbrev SiteIndex := PairIndex × PairIndex
private abbrev LayerRecord := ℝ × E2 × E2 × Frame2

private lemma embed_norm_sq (x y : E2) :
    ‖embed4 x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← coord_norm_sq, ← coord_norm_sq]
  simp [embed4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
    Real.norm_eq_abs, sq_abs]
  <;> ring

private lemma embed_bounds (x y : E2) :
    ‖x‖ ≤ ‖embed4 x y‖ ∧ ‖y‖ ≤ ‖embed4 x y‖ := by
  have he := embed_norm_sq x y
  constructor <;> nlinarith [norm_nonneg (embed4 x y), sq_nonneg ‖x‖,
    sq_nonneg ‖y‖]

private lemma embed_sub (x y u v : E2) :
    embed4 x y - embed4 u v = embed4 (x - u) (y - v) := by
  ext i
  fin_cases i <;> simp [embed4]

private lemma embed_continuous :
    Continuous (fun p : E2 × E2 => embed4 p.1 p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro u x hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.mp
    (show Tendsto (fun n => (u n).1) atTop (𝓝 x.1) from
      (continuous_fst.tendsto x).comp hu)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
    (show Tendsto (fun n => (u n).2) atTop (𝓝 x.2) from
      (continuous_snd.tendsto x).comp hu)
  have ht := (h₁.pow 2).add (h₂.pow 2)
  have hs := ht.sqrt
  simpa only [Function.comp_apply, embed_sub, ← embed_norm_sq,
    Real.sqrt_sq (norm_nonneg _), zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero, Real.sqrt_zero] using hs

private lemma shift_injective {b : Frame2} (hb : LinearIndependent ℝ b) :
    Function.Injective (shift2 b) := by
  obtain ⟨_, _, _, hd⟩ := dualBasis2_spec b hb
  have he : ∀ (n : PairIndex) (i : Fin 2),
      ⟪dualBasis2 b i, shift2 b n⟫_ℝ = (n i : ℝ) := by
    intro n i
    rw [shift2, inner_add_right, inner_smul_right, inner_smul_right, hd, hd]
    fin_cases i <;> simp
  intro n m hnm
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [← he n i, ← he m i, hnm]

private lemma shift_add (b : Frame2) (n m : PairIndex) :
    shift2 b (n + m) = shift2 b n + shift2 b m := by
  simp only [shift2, Pi.add_apply, Int.cast_add, add_smul]
  abel

private lemma shift_sub (b : Frame2) (n m : PairIndex) :
    shift2 b (n - m) = shift2 b n - shift2 b m := by
  simp only [shift2, Pi.sub_apply, Int.cast_sub, sub_smul]
  abel

private lemma shift_continuous (n : PairIndex) :
    Continuous (fun b : Frame2 => shift2 b n) := by
  unfold shift2
  fun_prop

private lemma area_continuous : Continuous area2 := by
  have hc : ∀ i : Fin 2, Continuous (fun x : E2 => x i) := by
    intro i
    exact (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous
  have he : ∀ i j : Fin 2, Continuous (fun b : Frame2 => b i j) :=
    fun i j => (hc j).comp (continuous_apply i)
  exact ((he 0 0).mul (he 1 1) |>.sub ((he 0 1).mul (he 1 0))).abs

private lemma mem_config_window (X : Config) (i : X.Site) (r : ℝ) :
    i ∈ X.window r ↔ ‖X.pos i‖ < r := by
  simp only [Config.window, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

private lemma uniform_period {X : Config} (hb : X.TranslationBounded)
    (D : PlanarLayerDecomp X) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ l, ∀ v ∈ Lattice2 (D.basis l), v ≠ 0 →
      1 ≤ M * ‖v‖ := by
  obtain ⟨N, hN⟩ := hb
  refine ⟨(N : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) N], ?_⟩
  intro l v hv hne
  obtain ⟨m, hm⟩ := hv
  let t := -D.orient (embed4 (D.offset l) (D.transverse l))
  let F : ℕ → X.Site := fun i => D.label (l, fun j => (i : ℤ) * m j)
  have hp : ∀ i : ℕ, X.pos (F i) + t =
      D.orient (embed4 ((i : ℝ) • v) 0) := by
    intro i
    have he : shift2 (D.basis l) (fun j => (i : ℤ) * m j) =
        (i : ℝ) • v := by
      rw [← hm]
      simp [shift2, smul_add, mul_smul]
    unfold F t
    rw [D.sites, he, ← sub_eq_add_neg, ← map_sub, embed_sub,
      add_sub_cancel_left, sub_self]
  have hn : ∀ i : ℕ, ‖X.pos (F i) + t‖ = (i : ℝ) * ‖v‖ := by
    intro i
    rw [hp, LinearIsometryEquiv.norm_map]
    have hs := embed_norm_sq ((i : ℝ) • v) 0
    rw [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hs
    have he : ‖embed4 ((i : ℝ) • v) 0‖ = ‖(i : ℝ) • v‖ := by
      nlinarith [norm_nonneg (embed4 ((i : ℝ) • v) 0),
        norm_nonneg ((i : ℝ) • v)]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have hi : Function.Injective F := by
    intro i j hij
    have he := hn i
    rw [hij, hn] at he
    exact_mod_cast (mul_right_cancel₀ (norm_ne_zero_iff.mpr hne) he.symm)
  by_contra! hsmall
  have hsub : (Finset.range (N + 1)).image F ⊆
      (X.translate t).window 1 := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
    refine (mem_config_window (X.translate t) (F i) 1).mpr ?_
    change ‖X.pos (F i) + t‖ < 1
    rw [hn]
    have hle : (i : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (Finset.mem_range.mp hi').le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hsmall
  have hcard := (Finset.card_le_card hsub).trans (hN t)
  rw [Finset.card_image_of_injective _ hi, Finset.card_range] at hcard
  omega

private lemma gram_area (v w : E2) :
    area2 ![v, w] ^ 2 + ⟪v, w⟫_ℝ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have hip : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
    have hs := norm_sub_sq_real v w
    rw [← coord_norm_sq, ← coord_norm_sq, ← coord_norm_sq] at hs
    change (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 - 2 * ⟪v, w⟫_ℝ + (w 0 ^ 2 + w 1 ^ 2) at hs
    linear_combination (1 / 2) * hs
  rw [area2, sq_abs, hip, ← coord_norm_sq, ← coord_norm_sq]
  change (v 0 * w 1 - v 1 * w 0) ^ 2 +
    (v 0 * w 0 + v 1 * w 1) ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2)
  ring

private lemma bounded_reduced_basis {L : Set E2}
    (R : PartIIIGeometry.ReducedBasis2 L)
    (ha : area2 ![R.v, R.w] ≤ 2) {M : ℝ} (hM : 1 ≤ M)
    (hm : 1 ≤ M * ‖R.v‖) :
    ∀ i : Fin 2, ‖(![R.v, R.w] : Frame2) i‖ ≤ 3 * M := by
  have hvw : ‖R.v‖ ≤ ‖R.w‖ := by
    nlinarith [R.le_vw, norm_nonneg R.v, norm_nonneg R.w]
  have hinner : 2 * ⟪R.v, R.w⟫_ℝ ≤ ‖R.v‖ * ‖R.w‖ := by
    nlinarith [R.inner_le_half, mul_le_mul_of_nonneg_left hvw
      (norm_nonneg R.v)]
  have hs := pow_le_pow_left₀
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) R.inner_nonneg) hinner 2
  have ha₀ : 0 ≤ area2 ![R.v, R.w] := abs_nonneg _
  have ha₂ := pow_le_pow_left₀ ha₀ ha 2
  have hprod : ‖R.v‖ * ‖R.w‖ ≤ 3 := by
    have hg := gram_area R.v R.w
    rw [mul_pow] at hs
    nlinarith [sq_nonneg (‖R.v‖ * ‖R.w‖ - 3)]
  have hw : ‖R.w‖ ≤ 3 * M := by
    have h₁ := mul_le_mul_of_nonneg_right hm (norm_nonneg R.w)
    have h₂ := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ M)
    nlinarith
  intro i
  fin_cases i
  · exact hvw.trans hw
  · exact hw

private lemma reduced_offset (b : Frame2) (hd : det2 b ≠ 0)
    (x : E2) :
    ∃ y : E2, ‖y‖ ≤ ‖b 0‖ + ‖b 1‖ ∧
      Set.range (fun n => y + shift2 b n) =
        Set.range (fun n => x + shift2 b n) := by
  let α := (x 0 * b 1 1 - x 1 * b 1 0) / det2 b
  let β := (b 0 0 * x 1 - b 0 1 * x 0) / det2 b
  have he : x = α • b 0 + β • b 1 := by
    ext i
    fin_cases i
    · change x 0 = α * b 0 0 + β * b 1 0
      unfold α β
      field_simp
      <;> unfold det2
      <;> ring
    · change x 1 = α * b 0 1 + β * b 1 1
      unfold α β
      field_simp
      <;> unfold det2
      <;> ring
  let n : PairIndex := ![⌊α⌋, ⌊β⌋]
  let y := x - shift2 b n
  have hy : y = (α - (⌊α⌋ : ℝ)) • b 0 +
      (β - (⌊β⌋ : ℝ)) • b 1 := by
    change x - ((⌊α⌋ : ℝ) • b 0 + (⌊β⌋ : ℝ) • b 1) = _
    rw [he, sub_smul, sub_smul]
    abel
  have hfrac : ∀ a : ℝ, ‖a - (⌊a⌋ : ℝ)‖ ≤ 1 := by
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le a))]
    linarith [Int.lt_floor_add_one a]
  refine ⟨y, ?_, ?_⟩
  · rw [hy]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hfrac α))
      (mul_le_of_le_one_left (norm_nonneg _) (hfrac β))
  · ext z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨m - n, ?_⟩
      change x + shift2 b (m - n) = y + shift2 b m
      rw [shift_sub]
      unfold y
      abel
    · rintro ⟨m, rfl⟩
      refine ⟨m + n, ?_⟩
      change y + shift2 b (m + n) = x + shift2 b m
      rw [shift_add]
      unfold y
      abel

private lemma equiv_of_ranges {α β γ : Type} (f : α → γ) (g : β → γ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hr : Set.range f = Set.range g) :
    ∃ e : α ≃ β, ∀ i, g (e i) = f i := by
  have hex : ∀ i, ∃ j, g j = f i := by
    intro i
    have hm : f i ∈ Set.range g := by rw [← hr]; exact ⟨i, rfl⟩
    exact hm
  choose e he using hex
  have hi : Function.Injective e := by
    intro i j hij
    apply hf
    rw [← he, ← he, hij]
  have hs : Function.Surjective e := by
    intro j
    have hm : g j ∈ Set.range f := by rw [hr]; exact ⟨j, rfl⟩
    obtain ⟨i, hi'⟩ := hm
    exact ⟨i, hg ((he i).trans hi')⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, he⟩

private lemma bounded_presentations {X : Config} (hb : X.TranslationBounded)
    (D : PlanarLayerDecomp X) (td : TransverseData D)
    (ha : ∀ l, area2 (D.basis l) ≤ 2) :
    ∃ (R : ℝ) (b : D.Layer → Frame2) (x : D.Layer → E2)
      (e : D.Layer × PairIndex ≃ X.Site),
      1 ≤ R ∧
      (∀ l, ‖x l‖ ≤ R ∧ (∀ i, ‖b l i‖ ≤ R) ∧
        1 ≤ R * area2 (b l) ∧ area2 (b l) ≤ 2) ∧
      ∀ l n, X.pos (e (l, n)) =
        D.orient (embed4 (x l + shift2 (b l) n) (D.transverse l)) := by
  obtain ⟨M, hM, hmin⟩ := uniform_period hb D
  obtain ⟨W, hW⟩ := td.weight_bounds
  let R := 6 * M + |W| + 1
  have hR : 1 ≤ R := by unfold R; linarith [abs_nonneg W]
  have hRM : 6 * M ≤ R := by unfold R; linarith [abs_nonneg W]
  have hRW : W ≤ R := by unfold R; linarith [le_abs_self W]
  have hex : ∀ l : D.Layer, ∃ (b : Frame2) (x : E2)
      (e : PairIndex ≃ PairIndex),
      (‖x‖ ≤ R ∧ (∀ i, ‖b i‖ ≤ R) ∧
        1 ≤ R * area2 b ∧ area2 b ≤ 2) ∧
      ∀ n, D.offset l + shift2 (D.basis l) (e n) = x + shift2 b n := by
    intro l
    obtain ⟨B, hB⟩ := PartIIIGeometry.exists_reduced_basis
      (D.basis l) (D.indep l)
    let b : Frame2 := ![B.v, B.w]
    have hbarea : area2 b = area2 (D.basis l) := hB
    have hpos : 0 < area2 (D.basis l) := by
      have hnonneg : 0 ≤ area2 (D.basis l) := abs_nonneg _
      by_contra! hn
      have hz := le_antisymm hn hnonneg
      have h := (hW l).1
      norm_num [layerWeight, hz] at h
    have hd : det2 b ≠ 0 := by
      intro hz
      have hp : 0 < area2 b := hbarea.symm ▸ hpos
      simp [area2, hz] at hp
    have hv : B.v ∈ Lattice2 (D.basis l) := by
      have hv' : B.v ∈ Lattice2 ![B.v, B.w] := by
        refine ⟨![1, 0], ?_⟩
        simp [shift2]
      exact (congrArg (fun L : Set E2 => B.v ∈ L) B.gen).mp hv'
    have hbound := bounded_reduced_basis B (hB.trans_le (ha l)) hM
      (hmin l B.v hv (norm_pos_iff.mp B.v_pos))
    obtain ⟨x, hx, hr⟩ := reduced_offset b hd (D.offset l)
    have hlat : Lattice2 b = Lattice2 (D.basis l) := B.gen
    have hr' : Set.range (fun n => x + shift2 b n) =
        Set.range (fun n => D.offset l + shift2 (D.basis l) n) := by
      rw [hr]
      change Set.range ((fun z => D.offset l + z) ∘ shift2 b) =
        Set.range ((fun z => D.offset l + z) ∘ shift2 (D.basis l))
      rw [Set.range_comp, Set.range_comp]
      exact congrArg (Set.image (fun z => D.offset l + z)) hlat
    obtain ⟨e, he⟩ := equiv_of_ranges _ _
      (fun _ _ h => shift_injective B.indep (add_left_cancel h))
      (fun _ _ h => shift_injective (D.indep l) (add_left_cancel h)) hr'
    refine ⟨b, x, e, ⟨?_, ?_, ?_, hbarea.trans_le (ha l)⟩, he⟩
    · have h₀ : ‖b 0‖ ≤ 3 * M := hbound 0
      have h₁ : ‖b 1‖ ≤ 3 * M := hbound 1
      linarith
    · intro i
      exact (hbound i).trans (by linarith)
    · rw [hbarea]
      have hw : 2 / area2 (D.basis l) ≤ W := (hW l).2
      have hw' := (div_le_iff₀ hpos).mp hw
      linarith [mul_le_mul_of_nonneg_right hRW hpos.le]
  choose b x e hbe he using hex
  let E : D.Layer × PairIndex ≃ D.Layer × PairIndex :=
    { toFun := fun p => (p.1, e p.1 p.2)
      invFun := fun p => (p.1, (e p.1).symm p.2)
      left_inv := by rintro ⟨l, n⟩; simp
      right_inv := by rintro ⟨l, n⟩; simp }
  refine ⟨R, b, x, E.trans D.label, hR, hbe, ?_⟩
  intro l n
  change X.pos (D.label (l, e l n)) = _
  rw [D.sites, he]

private def cell (d : ℝ) (q : E2) : PairIndex :=
  fun i => ⌊q i / d⌋

private def anchor (d : ℝ) (i : PairIndex) : E2 :=
  WithLp.toLp 2 (fun j => d * (i j : ℝ))

private lemma cell_error {d : ℝ} (hd : 0 < d) (q : E2) :
    ‖q - anchor d (cell d q)‖ ≤ 2 * d := by
  have hc : ∀ i : Fin 2, 0 ≤ (q - anchor d (cell d q)) i ∧
      (q - anchor d (cell d q)) i ≤ d := by
    intro i
    change 0 ≤ q i - d * (⌊q i / d⌋ : ℝ) ∧
      q i - d * (⌊q i / d⌋ : ℝ) ≤ d
    have hl := (le_div_iff₀ hd).mp (Int.floor_le (q i / d))
    have hu := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (q i / d))
    constructor <;> linarith
  have h₀ := pow_le_pow_left₀ (hc 0).1 (hc 0).2 2
  have h₁ := pow_le_pow_left₀ (hc 1).1 (hc 1).2 2
  have hs := coord_norm_sq (q - anchor d (cell d q))
  nlinarith [norm_nonneg (q - anchor d (cell d q))]

private def active (P : PairIndex → LayerRecord) : Set SiteIndex :=
  {j | (P j.1).1 = 1}

private def slotPoint (o : E4 ≃ₗᵢ[ℝ] E4) (d : ℝ)
    (j : SiteIndex) (p : LayerRecord) : E4 :=
  o (embed4 (p.2.2.1 + shift2 p.2.2.2 j.2)
    (anchor d j.1 + p.2.1))

private def slotPos (o : E4 ≃ₗᵢ[ℝ] E4) (d : ℝ)
    (P : PairIndex → LayerRecord) (j : SiteIndex) : E4 :=
  slotPoint o d j (P j.1)

private lemma slotPoint_continuous (o : E4 ≃ₗᵢ[ℝ] E4) (d : ℝ)
    (j : SiteIndex) : Continuous (slotPoint o d j) := by
  have hb : Continuous (fun p : LayerRecord => p.2.2.2) :=
    continuous_snd.snd.snd
  have hx : Continuous (fun p : LayerRecord => p.2.2.1) :=
    continuous_snd.snd.fst
  have hy : Continuous (fun p : LayerRecord => p.2.1) :=
    continuous_snd.fst
  exact o.continuous.comp (embed_continuous.comp
    ((hx.add ((shift_continuous j.2).comp hb)).prodMk
      (continuous_const.add hy)))

private def SlotBounds (R : ℝ) (p : LayerRecord) : Prop :=
  ‖p.2.1‖ ≤ R ∧ ‖p.2.2.1‖ ≤ R ∧
  (∀ i, ‖p.2.2.2 i‖ ≤ R) ∧
  1 ≤ R * area2 p.2.2.2 ∧ area2 p.2.2.2 ≤ 2

private lemma slotBounds_limit {R : ℝ} {p : ℕ → LayerRecord} {q : LayerRecord}
    (hp : Tendsto p atTop (𝓝 q))
    (hb : ∀ᶠ n in atTop, SlotBounds R (p n)) :
    SlotBounds R q := by
  have hy : Tendsto (fun n => (p n).2.1) atTop (𝓝 q.2.1) :=
    (continuous_snd.fst.tendsto q).comp hp
  have hx : Tendsto (fun n => (p n).2.2.1) atTop (𝓝 q.2.2.1) :=
    (continuous_snd.snd.fst.tendsto q).comp hp
  have ht : Tendsto (fun n => (p n).2.2.2) atTop (𝓝 q.2.2.2) :=
    (continuous_snd.snd.snd.tendsto q).comp hp
  have ha : Tendsto (fun n => area2 (p n).2.2.2) atTop
      (𝓝 (area2 q.2.2.2)) :=
    (area_continuous.tendsto _).comp ht
  have hm : Tendsto (fun n => R * area2 (p n).2.2.2) atTop
      (𝓝 (R * area2 q.2.2.2)) :=
    tendsto_const_nhds.mul ha
  refine ⟨le_of_tendsto hy.norm ?_,
    le_of_tendsto hx.norm ?_, ?_,
    ge_of_tendsto hm ?_, le_of_tendsto ha ?_⟩
  · filter_upwards [hb] with n hn
    exact hn.1
  · filter_upwards [hb] with n hn
    exact hn.2.1
  · intro i
    apply le_of_tendsto ((tendsto_pi_nhds.mp ht i).norm)
    filter_upwards [hb] with n hn
    exact hn.2.2.1 i
  · filter_upwards [hb] with n hn
    exact hn.2.2.2.1
  · filter_upwards [hb] with n hn
    exact hn.2.2.2.2

private lemma slot_presentations {X : Config} (hb : X.TranslationBounded)
    (D : PlanarLayerDecomp X) (td : TransverseData D)
    (ha : ∀ l, area2 (D.basis l) ≤ 2) (r : ℕ → D.Layer) :
    ∃ (R d : ℝ) (P : ℕ → PairIndex → LayerRecord) (τ : ℕ → E4),
      1 ≤ R ∧ 0 < d ∧
      (∀ n i, ‖P n i‖ ≤ R) ∧
      (∀ n i, (P n i).1 = 0 ∨ (P n i).1 = 1) ∧
      (∀ n i, (P n i).1 = 1 → SlotBounds R (P n i)) ∧
      (∀ n i, (P n i).1 = 1 →
        ∃ l, D.transverse l - D.transverse (r n) =
          anchor d i + (P n i).2.1) ∧
      (∀ n, ∃ e : active (P n) ≃ X.Site,
        ∀ j, X.pos (e j) + τ n = slotPos D.orient d (P n) j.val) := by
  obtain ⟨R, b, x, e, hR, hbnd, he⟩ := bounded_presentations hb D td ha
  obtain ⟨δ, hδ, hsep⟩ := td.sep
  let d := min (δ / 5) (1 / 2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdδ : 4 * d < δ := by
    have h : d ≤ δ / 5 := min_le_left _ _
    linarith
  have hdR : 2 * d ≤ R := by
    have h : d ≤ 1 / 2 := min_le_right _ _
    linarith
  let q : ℕ → D.Layer → E2 := fun n l =>
    D.transverse l - D.transverse (r n)
  let I : ℕ → D.Layer → PairIndex := fun n l => cell d (q n l)
  have hi : ∀ n, Function.Injective (I n) := by
    intro n l m hlm
    by_contra hne
    have hl : ‖q n l - anchor d (I n l)‖ ≤ 2 * d := cell_error hd _
    have hm : ‖q n m - anchor d (I n l)‖ ≤ 2 * d := by
      rw [hlm]
      exact cell_error hd _
    have ht := norm_sub_le (q n l - anchor d (I n l))
      (q n m - anchor d (I n l))
    rw [sub_sub_sub_cancel_right] at ht
    have he' : q n l - q n m = D.transverse l - D.transverse m := by
      unfold q
      abel
    rw [he'] at ht
    linarith [hsep l m hne]
  let A : ℕ → D.Layer → LayerRecord := fun n l =>
    (1, q n l - anchor d (I n l), x l, b l)
  let P : ℕ → PairIndex → LayerRecord := fun n i =>
    if h : ∃ l, I n l = i then A n h.choose else 0
  have hP : ∀ n l, P n (I n l) = A n l := by
    intro n l
    have hex : ∃ m, I n m = I n l := ⟨l, rfl⟩
    unfold P
    rw [dif_pos hex, hi n hex.choose_spec]
  have hrep : ∀ n i, (P n i).1 = 1 → ∃ l, I n l = i := by
    intro n i h
    by_contra hn
    simp [P, hn] at h
  have hA : ∀ n l, SlotBounds R (A n l) := by
    intro n l
    exact ⟨(cell_error hd _).trans hdR, hbnd l⟩
  let τ : ℕ → E4 := fun n => -D.orient (embed4 0 (D.transverse (r n)))
  refine ⟨R, d, P, τ, hR, hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i
    by_cases h : ∃ l, I n l = i
    · obtain ⟨l, rfl⟩ := h
      rw [hP]
      have h₀ : ‖b l‖ ≤ R :=
        (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R)).mpr (hbnd l).2.1
      have h₁ : ‖q n l - anchor d (I n l)‖ ≤ R := (hA n l).1
      simp only [A, Prod.norm_def, norm_one, max_le_iff]
      exact ⟨hR, h₁, (hbnd l).1, h₀⟩
    · rw [show P n i = 0 by simp [P, h], norm_zero]
      linarith
  · intro n i
    by_cases h : ∃ l, I n l = i
    · obtain ⟨l, rfl⟩ := h
      rw [hP]
      exact Or.inr rfl
    · simp [P, h]
  · intro n i h
    obtain ⟨l, rfl⟩ := hrep n i h
    rw [hP]
    exact hA n l
  · intro n i h
    obtain ⟨l, rfl⟩ := hrep n i h
    refine ⟨l, ?_⟩
    rw [hP]
    change q n l = anchor d (I n l) + (q n l - anchor d (I n l))
    abel
  · intro n
    let F : D.Layer × PairIndex → active (P n) := fun p =>
      ⟨(I n p.1, p.2), by
        change (P n (I n p.1)).1 = 1
        rw [hP]⟩
    have hFi : Function.Injective F := by
      rintro ⟨l, u⟩ ⟨m, v⟩ h
      have h' : (I n l, u) = (I n m, v) := congrArg Subtype.val h
      have h₁ : I n l = I n m := congrArg (fun p : SiteIndex => p.1) h'
      have h₂ : u = v := congrArg (fun p : SiteIndex => p.2) h'
      exact Prod.ext (hi n h₁) h₂
    have hFs : Function.Surjective F := by
      rintro ⟨⟨i, u⟩, h⟩
      obtain ⟨l, rfl⟩ := hrep n i h
      exact ⟨(l, u), rfl⟩
    let E := Equiv.ofBijective F ⟨hFi, hFs⟩
    refine ⟨E.symm.trans e, ?_⟩
    intro j
    obtain ⟨⟨l, u⟩, rfl⟩ := E.surjective j
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, he]
    change D.orient (embed4 (x l + shift2 (b l) u) (D.transverse l)) +
      -D.orient (embed4 0 (D.transverse (r n))) =
        slotPoint D.orient d (I n l, u) (P n (I n l))
    rw [hP, ← sub_eq_add_neg, ← map_sub, embed_sub, sub_zero]
    change D.orient (embed4 (x l + shift2 (b l) u) (q n l)) =
      D.orient (embed4 (x l + shift2 (b l) u)
        (anchor d (I n l) + (q n l - anchor d (I n l))))
    rw [add_sub_cancel]

private lemma extract_slots {R : ℝ} (P : ℕ → PairIndex → LayerRecord)
    (hb : ∀ n i, ‖P n i‖ ≤ R)
    (hf : ∀ n i, (P n i).1 = 0 ∨ (P n i).1 = 1) :
    ∃ (φ : ℕ → ℕ) (Q : PairIndex → LayerRecord),
      Tendsto φ atTop atTop ∧
      (∀ i, Tendsto (fun n => P (φ n) i) atTop (𝓝 (Q i))) ∧
      ∀ i, ∀ᶠ n in atTop, (P (φ n) i).1 = (Q i).1 := by
  let K := Metric.closedBall (0 : LayerRecord) R
  have hK : IsCompact K := isCompact_closedBall _ _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let U : ℕ → PairIndex → K := fun n i =>
    ⟨P n i, by rw [show K = Metric.closedBall (0 : LayerRecord) R from rfl,
      Metric.mem_closedBall, dist_zero_right]; exact hb n i⟩
  obtain ⟨q, φ, hφ, hq⟩ := CompactSpace.tendsto_subseq U
  let Q : PairIndex → LayerRecord := fun i => q i
  have ht : ∀ i, Tendsto (fun n => P (φ n) i) atTop (𝓝 (Q i)) := by
    intro i
    exact (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp hq i)
  refine ⟨φ, Q, hφ.tendsto_atTop, ht, ?_⟩
  intro i
  have ht' : Tendsto (fun n => (P (φ n) i).1) atTop (𝓝 (Q i).1) :=
    (continuous_fst.tendsto (Q i)).comp (ht i)
  have hmem : (Q i).1 ∈ ({0} ∪ {1} : Set ℝ) := by
    apply (isClosed_singleton.union isClosed_singleton).mem_of_tendsto ht'
    exact Eventually.of_forall fun n => hf (φ n) i
  rcases hmem with h | h
  · change (Q i).1 = 0 at h
    rw [h] at ht' ⊢
    filter_upwards [ht'.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn
    exact (hf (φ n) i).resolve_right (ne_of_lt hn)
  · change (Q i).1 = 1 at h
    rw [h] at ht' ⊢
    filter_upwards [ht'.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with n hn
    exact (hf (φ n) i).resolve_left (ne_of_gt hn)

private def indexHeight (i : PairIndex) : ℝ :=
  max 1 (max |(i 0 : ℝ)| |(i 1 : ℝ)|)

private lemma height_one (i : PairIndex) : 1 ≤ indexHeight i :=
  le_max_left _ _

private lemma height_coord (i : PairIndex) (j : Fin 2) :
    |(i j : ℝ)| ≤ indexHeight i := by
  fin_cases j
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma coord_le (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

private lemma shift_coefficient {R : ℝ} {b : Frame2}
    (hR : 1 ≤ R) (hb : ∀ i, ‖b i‖ ≤ R)
    (ha : 1 ≤ R * area2 b) (n : PairIndex) (i : Fin 2) :
    |(n i : ℝ)| ≤ 2 * ‖shift2 b n‖ * R * R := by
  let v := shift2 b n
  have hdet : ∀ w : E2, ‖w‖ ≤ R →
      |v 0 * w 1 - v 1 * w 0| ≤ 2 * ‖v‖ * R := by
    intro w hw
    apply le_trans (abs_sub _ _)
    rw [abs_mul, abs_mul]
    have h₀ := mul_le_mul (coord_le v 0) ((coord_le w 1).trans hw)
      (abs_nonneg _) (norm_nonneg _)
    have h₁ := mul_le_mul (coord_le v 1) ((coord_le w 0).trans hw)
      (abs_nonneg _) (norm_nonneg _)
    linarith
  have hmul : |(n i : ℝ)| * area2 b ≤ 2 * ‖v‖ * R := by
    rw [area2, ← abs_mul]
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · have he : (n 0 : ℝ) * det2 b = v 0 * b 1 1 - v 1 * b 1 0 := by
        simp [v, shift2, det2]
        <;> ring
      rw [he]
      exact hdet _ (hb 1)
    · have he : (n 1 : ℝ) * det2 b = -(v 0 * b 0 1 - v 1 * b 0 0) := by
        simp [v, shift2, det2]
        <;> ring
      rw [he, abs_neg]
      exact hdet _ (hb 0)
  calc
    |(n i : ℝ)| ≤ |(n i : ℝ)| * (R * area2 b) :=
      le_mul_of_one_le_right (abs_nonneg _) ha
    _ = |(n i : ℝ)| * area2 b * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmul (by linarith)

private lemma slot_control (o : E4 ≃ₗᵢ[ℝ] E4) {R d : ℝ}
    (hR : 1 ≤ R) (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : PairIndex → LayerRecord),
      (∀ i, (P i).1 = 1 → SlotBounds R (P i)) →
      ∀ j ∈ active P,
        indexHeight j.1 ≤ C * max 1 ‖slotPos o d P j‖ ∧
        indexHeight j.2 ≤ C * max 1 ‖slotPos o d P j‖ := by
  let C := max 1 (max ((1 + R) / d) (2 * (1 + R) * R * R))
  have hC : 1 ≤ C := le_max_left _ _
  have hc₁ : (1 + R) / d ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hc₂ : 2 * (1 + R) * R * R ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro P hp j hj
  let p := P j.1
  let v := shift2 p.2.2.2 j.2
  let T := max 1 ‖slotPos o d P j‖
  have hT : 1 ≤ T := le_max_left _ _
  have hT₀ : 0 ≤ T := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have hCT : 1 ≤ C * T := one_le_mul_of_one_le_of_one_le hC hT
  have hpn : ‖embed4 (p.2.2.1 + v) (anchor d j.1 + p.2.1)‖ ≤ T := by
    have h : ‖slotPos o d P j‖ ≤ T := le_max_right _ _
    unfold slotPos slotPoint at h
    rw [LinearIsometryEquiv.norm_map] at h
    exact h
  obtain ⟨hh, hv⟩ := embed_bounds (p.2.2.1 + v) (anchor d j.1 + p.2.1)
  obtain ⟨he, hx, hb, ha, _⟩ := hp j.1 hj
  have hRT := mul_le_mul_of_nonneg_left hT hR₀
  have hanchor : ‖anchor d j.1‖ ≤ (1 + R) * T := by
    have ht := norm_sub_le (anchor d j.1 + p.2.1) p.2.1
    rw [add_sub_cancel_right] at ht
    change ‖p.2.1‖ ≤ R at he
    nlinarith
  have hshift : ‖v‖ ≤ (1 + R) * T := by
    have ht := norm_sub_le (p.2.2.1 + v) p.2.2.1
    rw [add_sub_cancel_left] at ht
    change ‖p.2.2.1‖ ≤ R at hx
    nlinarith
  have hi : ∀ i, |(j.1 i : ℝ)| ≤ C * T := by
    intro i
    have hl := (coord_le (anchor d j.1) i).trans hanchor
    change |d * (j.1 i : ℝ)| ≤ _ at hl
    rw [abs_mul, abs_of_pos hd] at hl
    apply le_trans _ (mul_le_mul_of_nonneg_right hc₁ hT₀)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hd).mpr (by linarith)
  have hj' : ∀ i, |(j.2 i : ℝ)| ≤ C * T := by
    intro i
    apply le_trans (shift_coefficient hR hb ha j.2 i)
    apply le_trans _ (mul_le_mul_of_nonneg_right hc₂ hT₀)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hshift hR₀) hR₀
    change 2 * ‖v‖ * R * R ≤ _
    linarith
  exact ⟨max_le hCT (max_le (hi 0) (hi 1)),
    max_le hCT (max_le (hj' 0) (hj' 1))⟩

private lemma finite_height (A : ℝ) :
    {i : PairIndex | indexHeight i ≤ A}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt A
  let B : Finset PairIndex :=
    Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  apply B.finite_toSet.subset
  intro i hi
  change i ∈ B
  refine Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_
  have hj : |(i j : ℝ)| ≤ (N : ℝ) :=
    (height_coord i j).trans (le_trans hi hN.le)
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_neg, Int.cast_natCast]
    exact (abs_le.mp hj).1
  · apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_natCast]
    exact (abs_le.mp hj).2

private lemma finite_slots (o : E4 ≃ₗᵢ[ℝ] E4) {d C : ℝ} (hC : 1 ≤ C)
    (P : PairIndex → LayerRecord)
    (hc : ∀ j ∈ active P,
      indexHeight j.1 ≤ C * max 1 ‖slotPos o d P j‖ ∧
      indexHeight j.2 ≤ C * max 1 ‖slotPos o d P j‖) (r : ℝ) :
    {j : active P | ‖slotPos o d P j.val‖ < r}.Finite := by
  let A := C * max 1 r
  have hf := (finite_height A).prod (finite_height A)
  apply (hf.preimage (f := (Subtype.val : active P → SiteIndex))
    Subtype.val_injective.injOn).subset
  intro j hj
  have hle : C * max 1 ‖slotPos o d P j.val‖ ≤ A :=
    mul_le_mul_of_nonneg_left (max_le_max le_rfl (le_of_lt hj))
      (by linarith)
  exact ⟨(hc j.val j.property).1.trans hle, (hc j.val j.property).2.trans hle⟩

private def slotWeight (j : SiteIndex) : ℝ :=
  1 / (indexHeight j.1 ^ 4 * indexHeight j.2 ^ 4)

private lemma summable_product_weights {ι : Type} {f : ι → ℝ}
    (hf : Summable f) (hn : ∀ i, 0 ≤ f i) :
    Summable (fun p : ι × ι => f p.1 * f p.2) := by
  rw [summable_prod_of_nonneg (fun p => mul_nonneg (hn p.1) (hn p.2))]
  constructor
  · exact fun i => hf.mul_left (f i)
  · simp only [tsum_mul_left]
    exact hf.mul_right _

private lemma summable_slotWeight : Summable slotWeight := by
  let f : ℤ → ℝ := fun i => 1 / (max 1 |(i : ℝ)|) ^ 2
  have hf₀ : ∀ i, 0 ≤ f i := by
    intro i
    unfold f
    positivity
  have hf : Summable f := by
    have h₁ : Summable (fun i : ℤ => 1 / (i : ℝ) ^ 2) :=
      Real.summable_one_div_int_pow.mpr (by norm_num)
    have h₂ : Summable (fun i : ℤ => if i = 0 then (1 : ℝ) else 0) := by
      apply summable_of_ne_finset_zero (s := {0})
      intro i hi
      simp at hi
      simp [hi]
    apply Summable.of_nonneg_of_le hf₀ _ (h₁.add h₂)
    intro i
    by_cases hi : i = 0
    · simp [f, hi]
    · have hpos : 0 < (i : ℝ) ^ 2 := by
        have hne : (i : ℝ) ≠ 0 := by exact_mod_cast hi
        positivity
      have hsq := pow_le_pow_left₀ (abs_nonneg (i : ℝ))
        (le_max_right (1 : ℝ) |(i : ℝ)|) 2
      rw [sq_abs] at hsq
      simpa [f, hi] using one_div_le_one_div_of_le hpos hsq
  let g : PairIndex → ℝ := fun i => 1 / indexHeight i ^ 4
  have hg₀ : ∀ i, 0 ≤ g i := by
    intro i
    unfold g
    positivity
  have hg : Summable g := by
    have hi : Function.Injective (fun i : PairIndex => (i 0, i 1)) := by
      intro i j h
      funext k
      fin_cases k
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have hp := (summable_product_weights hf hf₀).comp_injective hi
    apply Summable.of_nonneg_of_le hg₀ _ hp
    intro i
    change 1 / indexHeight i ^ 4 ≤
      1 / (max 1 |(i 0 : ℝ)|) ^ 2 * (1 / (max 1 |(i 1 : ℝ)|) ^ 2)
    rw [one_div_mul_one_div]
    have hl : ∀ j, max 1 |(i j : ℝ)| ≤ indexHeight i :=
      fun j => max_le (height_one i) (height_coord i j)
    have h₀ := pow_le_pow_left₀ (by positivity : 0 ≤ max 1 |(i 0 : ℝ)|)
      (hl 0) 2
    have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ max 1 |(i 1 : ℝ)|)
      (hl 1) 2
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ indexHeight i ^ 2 * indexHeight i ^ 2 :=
        mul_le_mul h₀ h₁ (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  unfold slotWeight
  simpa only [g, one_div_mul_one_div] using
    summable_product_weights hg hg₀

private def DecayEight {V : Type} [NormedAddCommGroup V] (f : E4 → V) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ x, (max 1 ‖x‖) ^ 8 * ‖f x‖ ≤ A

private lemma compact_decay {f : E4 → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : DecayEight f := by
  let g : E4 → ℝ := fun x => (max 1 ‖x‖) ^ 8 * ‖f x‖
  have hg : Continuous g := by unfold g; fun_prop
  have hk : IsCompact (tsupport f) := hc
  obtain ⟨A, hA⟩ := (hk.image hg).bddAbove
  refine ⟨max 0 A, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : f x = 0
  · simp [hx]
  · exact (hA ⟨x, subset_closure hx, rfl⟩).trans (le_max_right _ _)

private lemma schwartz_decay (f : 𝓢(E4, ℂ)) : DecayEight f := by
  obtain ⟨A, _, hA⟩ := f.decay 8 0
  obtain ⟨B, _, hB⟩ := f.decay 0 0
  have ha : ∀ x, ‖x‖ ^ 8 * ‖f x‖ ≤ A := by
    intro x
    simpa only [norm_iteratedFDeriv_zero] using hA x
  have hb : ∀ x, ‖f x‖ ≤ B := by
    intro x
    simpa only [norm_iteratedFDeriv_zero, pow_zero, one_mul] using hB x
  refine ⟨max A B, (norm_nonneg (f 0)).trans ((hb 0).trans (le_max_right _ _)), ?_⟩
  intro x
  rcases le_total 1 ‖x‖ with hx | hx
  · rw [max_eq_right hx]
    exact (ha x).trans (le_max_left _ _)
  · rw [max_eq_left hx, one_pow, one_mul]
    exact (hb x).trans (le_max_right _ _)

private def slotTerm {V : Type} [NormedAddCommGroup V]
    (o : E4 ≃ₗᵢ[ℝ] E4) (d : ℝ) (P : PairIndex → LayerRecord)
    (f : E4 → V) (j : SiteIndex) : V :=
  if (P j.1).1 = 1 then f (slotPos o d P j) else 0

private lemma slotTerm_bound {V : Type} [NormedAddCommGroup V]
    {o : E4 ≃ₗᵢ[ℝ] E4} {d C A : ℝ} (hC : 1 ≤ C)
    {P : PairIndex → LayerRecord} {f : E4 → V}
    (hA : 0 ≤ A) (hf : ∀ x, (max 1 ‖x‖) ^ 8 * ‖f x‖ ≤ A)
    (hc : ∀ j ∈ active P,
      indexHeight j.1 ≤ C * max 1 ‖slotPos o d P j‖ ∧
      indexHeight j.2 ≤ C * max 1 ‖slotPos o d P j‖) (j : SiteIndex) :
    ‖slotTerm o d P f j‖ ≤ A * C ^ 8 * slotWeight j := by
  have hi : 0 < indexHeight j.1 := lt_of_lt_of_le zero_lt_one (height_one _)
  have hj : 0 < indexHeight j.2 := lt_of_lt_of_le zero_lt_one (height_one _)
  have hC₀ : 0 < C := by linarith
  unfold slotTerm slotWeight
  split_ifs with h
  · let T := max 1 ‖slotPos o d P j‖
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨hl, hr⟩ := hc j h
    have hp : indexHeight j.1 ^ 4 * indexHeight j.2 ^ 4 ≤
        C ^ 8 * T ^ 8 := by
      calc
        _ ≤ (C * T) ^ 4 * (C * T) ^ 4 :=
          mul_le_mul (pow_le_pow_left₀ hi.le hl 4)
            (pow_le_pow_left₀ hj.le hr 4) (by positivity) (by positivity)
        _ = _ := by ring
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖f (slotPos o d P j)‖ * (C ^ 8 * T ^ 8) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = (T ^ 8 * ‖f (slotPos o d P j)‖) * C ^ 8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hf _) (by positivity)
  · rw [norm_zero]
    positivity

private lemma slot_sum_eq {V : Type} [NormedAddCommGroup V] [CompleteSpace V]
    (o : E4 ≃ₗᵢ[ℝ] E4) (d : ℝ) (P : PairIndex → LayerRecord)
    (f : E4 → V) :
    (∑' j : active P, f (slotPos o d P j.val)) =
      ∑' j : SiteIndex, slotTerm o d P f j := by
  have he : (active P).indicator (fun j => f (slotPos o d P j)) =
      slotTerm o d P f := by
    funext j
    by_cases h : (P j.1).1 = 1
    · have hm : j ∈ active P := h
      simp [slotTerm, hm, h]
    · have hm : j ∉ active P := h
      simp [slotTerm, hm, h]
  rw [← he]
  exact tsum_subtype (active P) (fun j => f (slotPos o d P j))

private lemma slot_sum_limit {V : Type} [NormedAddCommGroup V] [CompleteSpace V]
    (o : E4 ≃ₗᵢ[ℝ] E4) {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    {P : ℕ → PairIndex → LayerRecord} {Q : PairIndex → LayerRecord}
    (hp : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (Q i)))
    (he : ∀ i, ∀ᶠ n in atTop, (P n i).1 = (Q i).1)
    (hb : ∀ n i, (P n i).1 = 1 → SlotBounds R (P n i))
    (hq : ∀ i, (Q i).1 = 1 → SlotBounds R (Q i))
    {f : E4 → V} (hf : Continuous f) (hdec : DecayEight f) :
    Summable (fun j : active Q => f (slotPos o d Q j.val)) ∧
    Tendsto (fun n => ∑' j : active (P n), f (slotPos o d (P n) j.val))
      atTop (𝓝 (∑' j : active Q, f (slotPos o d Q j.val))) := by
  obtain ⟨C, hC, hc⟩ := slot_control o hR hd
  obtain ⟨A, hA, hfa⟩ := hdec
  have hs : Summable (fun j => A * C ^ 8 * slotWeight j) :=
    summable_slotWeight.mul_left _
  have hterm : ∀ j, Tendsto (fun n => slotTerm o d (P n) f j)
      atTop (𝓝 (slotTerm o d Q f j)) := by
    intro j
    have ht : Tendsto (fun n => f (slotPos o d (P n) j)) atTop
        (𝓝 (f (slotPos o d Q j))) :=
      (hf.tendsto _).comp (((slotPoint_continuous o d j).tendsto _).comp
        (hp j.1))
    by_cases h : (Q j.1).1 = 1
    · rw [slotTerm, if_pos h]
      apply ht.congr'
      filter_upwards [he j.1] with n hn
      simp [slotTerm, hn, h]
    · rw [slotTerm, if_neg h]
      apply tendsto_const_nhds.congr'
      filter_upwards [he j.1] with n hn
      simp [slotTerm, hn, h]
  constructor
  · have hs' := hs.comp_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : active Q → SiteIndex))
    apply hs'.of_norm_bounded
    intro j
    have hm : (Q j.val.1).1 = 1 := j.property
    simpa only [slotTerm, if_pos hm, Function.comp_apply] using
      slotTerm_bound hC hA hfa (hc Q hq) j.val
  · simp_rw [slot_sum_eq]
    apply tendsto_tsum_of_dominated_convergence hs hterm
    exact Eventually.of_forall fun n j =>
      slotTerm_bound hC hA hfa (hc (P n) (hb n)) j

private lemma translated_gap_sum {X : Config} (hg : X.UnitGap) (t : E4)
    (f : 𝓢(E4, ℂ)) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Metric.ball (0 : E4) 1) :
    (∑' i : X.Site, (𝓕 f) (X.pos i + t)) = (1 / 2 : ℂ) * f 0 := by
  let a : E4 → ℂ := fun x =>
    Complex.exp (((-2 * Real.pi * ⟪x, t⟫_ℝ : ℝ) : ℂ) * Complex.I)
  let g : E4 → ℂ := fun x => a x * f x
  have ha : ContDiff ℝ ∞ a := by
    have hi : ContDiff ℝ ∞ (fun x : E4 => ⟪x, t⟫_ℝ) := by
      have he : (fun x : E4 => ⟪x, t⟫_ℝ) = fun x => ⟪t, x⟫_ℝ :=
        funext fun x => real_inner_comm _ _
      rw [he]
      exact (innerSL ℝ t).contDiff
    have hr : ContDiff ℝ ∞ (fun x : E4 => -2 * Real.pi * ⟪x, t⟫_ℝ) :=
      contDiff_const.mul hi
    have hc' : ContDiff ℝ ∞ (fun x : E4 =>
        ((-2 * Real.pi * ⟪x, t⟫_ℝ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hr
    unfold a
    fun_prop
  have hgs : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro x hx
    change f x ≠ 0
    intro hz
    apply hx
    simp [g, hz]
  have hgc : HasCompactSupport g := by
    change IsCompact (tsupport g)
    have hk : IsCompact (tsupport f) := hc
    exact hk.of_isClosed_subset (isClosed_tsupport _) hgs
  let G : 𝓢(E4, ℂ) := hgc.toSchwartzMap (ha.mul (f.smooth ⊤))
  have hG : ∀ x : E4, (𝓕 G) x = (𝓕 f) (x + t) := by
    intro x
    change 𝓕 (g : E4 → ℂ) x = 𝓕 (f : E4 → ℂ) (x + t)
    rw [Real.fourier_eq', Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with y
    simp only [smul_eq_mul, g, a, inner_add_right]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hzero : G 0 = f 0 := by
    change a 0 * f 0 = f 0
    simp [a]
  have h := (hg G hgc (hgs.trans hs)).tsum_eq
  simp only [hG, hzero] at h
  exact h

private lemma translated_count_limit {X : Config} (hb : X.TranslationBounded)
    (o : E4 ≃ₗᵢ[ℝ] E4) (d : ℝ)
    {P : ℕ → PairIndex → LayerRecord} {Q : PairIndex → LayerRecord}
    (hp : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (Q i)))
    (he : ∀ i, ∀ᶠ n in atTop, (P n i).1 = (Q i).1)
    (τ : ℕ → E4)
    (e : ∀ n, active (P n) ≃ X.Site)
    (hx : ∀ n j, X.pos (e n j) + τ n = slotPos o d (P n) j.val) :
    ∃ N : ℕ, ∀ (t : E4) (s : Finset (active Q)),
      (∀ j ∈ s, ‖slotPos o d Q j.val + t‖ < 1) → s.card ≤ N := by
  obtain ⟨N, hN⟩ := hb
  refine ⟨N, ?_⟩
  intro t s hs
  have hev : ∀ᶠ n in atTop, ∀ j : s,
      j.val.val ∈ active (P n) ∧
      ‖slotPos o d (P n) j.val.val + t‖ < 1 := by
    rw [Filter.eventually_all]
    intro j
    let u := j.val.val
    have ht : Tendsto (fun n => ‖slotPos o d (P n) u + t‖) atTop
        (𝓝 ‖slotPos o d Q u + t‖) :=
      ((((slotPoint_continuous o d u).tendsto _).comp
        (hp u.1)).add tendsto_const_nhds).norm
    filter_upwards [he u.1, ht.eventually (Iio_mem_nhds (hs j.val j.property))]
      with n hn hn'
    exact ⟨hn.trans j.val.property, hn'⟩
  obtain ⟨n, hn⟩ := hev.exists
  let F : s → active (P n) := fun j => ⟨j.val.val, (hn j).1⟩
  let B := (X.translate (τ n + t)).window 1
  have hmem : ∀ j : s, e n (F j) ∈ B := by
    intro j
    unfold B
    refine (mem_config_window (X.translate (τ n + t)) (e n (F j)) 1).mpr ?_
    change ‖X.pos (e n (F j)) + (τ n + t)‖ < 1
    rw [← add_assoc, hx]
    exact (hn j).2
  let G : s → B := fun j => ⟨e n (F j), hmem j⟩
  have hinj : Function.Injective G := by
    intro i j hij
    have h₁ : e n (F i) = e n (F j) := congrArg Subtype.val hij
    have h₂ := (e n).injective h₁
    have h₃ : i.val.val = j.val.val :=
      congrArg (fun z : active (P n) => z.val) h₂
    exact Subtype.ext (Subtype.ext h₃)
  have hcard := Fintype.card_le_of_injective G hinj
  rw [Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard.trans (hN _)

private lemma slot_limit_config {X : Config} (hb : X.TranslationBounded)
    (hg : X.UnitGap) (o : E4 ≃ₗᵢ[ℝ] E4) {R d : ℝ}
    (hR : 1 ≤ R) (hd : 0 < d)
    {P : ℕ → PairIndex → LayerRecord} {Q : PairIndex → LayerRecord}
    (hp : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (Q i)))
    (he : ∀ i, ∀ᶠ n in atTop, (P n i).1 = (Q i).1)
    (hbnd : ∀ n i, (P n i).1 = 1 → SlotBounds R (P n i))
    (τ : ℕ → E4)
    (e : ∀ n, active (P n) ≃ X.Site)
    (hx : ∀ n j, X.pos (e n j) + τ n = slotPos o d (P n) j.val) :
    ∃ (Y : Config) (E : PlanarLayerDecomp Y),
      Config.Vague (fun n => X.translate (τ n)) Y ∧
      Y.TranslationBounded ∧ Y.UnitGap ∧
      (∀ l, area2 (E.basis l) ≤ 2) ∧
      ∀ l : E.Layer, ∃ i, (Q i).1 = 1 ∧
        E.transverse l = anchor d i + (Q i).2.1 := by
  have hq : ∀ i, (Q i).1 = 1 → SlotBounds R (Q i) := by
    intro i hi
    apply slotBounds_limit (hp i)
    filter_upwards [he i] with n hn
    exact hbnd n i (hn.trans hi)
  obtain ⟨C, hC, hc⟩ := slot_control o hR hd
  let Y : Config :=
    { Site := active Q
      pos := fun j => slotPos o d Q j.val
      finite := finite_slots o hC Q (hc Q hq) }
  let I := {i : PairIndex | (Q i).1 = 1}
  let label : I × PairIndex ≃ active Q :=
    { toFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
      invFun := fun j => (⟨j.val.1, j.property⟩, j.val.2)
      left_inv := by rintro ⟨⟨i, hi⟩, j⟩; rfl
      right_inv := by rintro ⟨⟨i, j⟩, h⟩; rfl }
  have hind : ∀ l : I, LinearIndependent ℝ (Q l.val).2.2.2 := by
    intro l
    apply independent_of_det_ne
    intro hz
    have h := (hq l.val l.property).2.2.2.1
    norm_num [area2, hz] at h
  let E : PlanarLayerDecomp Y :=
    { orient := o
      Layer := I
      transverse := fun l => anchor d l.val + (Q l.val).2.1
      offset := fun l => (Q l.val).2.2.1
      basis := fun l => (Q l.val).2.2.2
      indep := hind
      label := label
      sites := fun _ _ => rfl }
  refine ⟨Y, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf hfc
    have ht := (slot_sum_limit o hR hd hp he hbnd hq hf
      (compact_decay hf hfc)).2
    apply ht.congr'
    filter_upwards with n
    change (∑' j : active (P n), f (slotPos o d (P n) j.val)) =
      ∑' i : X.Site, f (X.pos i + τ n)
    rw [← (e n).tsum_eq (fun i => f (X.pos i + τ n))]
    exact tsum_congr fun j => congrArg f (hx n j).symm
  · obtain ⟨N, hN⟩ := translated_count_limit hb o d hp he τ e hx
    refine ⟨N, ?_⟩
    intro t
    apply hN t
    intro j hj
    exact (mem_config_window (Y.translate t) j 1).mp hj
  · intro f hfc hfs
    obtain ⟨hsum, ht⟩ := slot_sum_limit o hR hd hp he hbnd hq
      (𝓕 f).continuous (schwartz_decay (𝓕 f))
    have hconst : ∀ n, (∑' j : active (P n),
        (𝓕 f) (slotPos o d (P n) j.val)) = (1 / 2 : ℂ) * f 0 := by
      intro n
      rw [← translated_gap_sum hg (τ n) f hfc hfs]
      let F : E4 → ℂ := (𝓕 f : 𝓢(E4, ℂ))
      let g : X.Site → ℂ := fun i => F (X.pos i + τ n)
      refine Eq.trans ?_ ((e n).tsum_eq g)
      exact tsum_congr fun j => congrArg F (hx n j).symm
    have heq := tendsto_nhds_unique ht
      (show Tendsto (fun n => ∑' j : active (P n),
        (𝓕 f) (slotPos o d (P n) j.val)) atTop (𝓝 ((1 / 2 : ℂ) * f 0)) from
        tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hconst n).symm))
    rw [← heq]
    exact hsum.hasSum
  · change ∀ l : I, area2 (Q l.val).2.2.2 ≤ 2
    intro l
    exact (hq l.val l.property).2.2.2.2
  · change ∀ l : I, ∃ i, (Q i).1 = 1 ∧
      anchor d l.val + (Q l.val).2.1 = anchor d i + (Q i).2.1
    intro l
    exact ⟨l.val, l.property, rfl⟩

end LayerCompactness

private lemma layer_limit {X : Config} (hb : X.TranslationBounded) (hg : X.UnitGap)
    {D : PlanarLayerDecomp X} (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (r : ℕ → D.Layer) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → E4) (Y : Config) (E : PlanarLayerDecomp Y),
      Tendsto φ atTop atTop ∧
      Config.Vague (fun n => X.translate (τ n)) Y ∧
      Y.TranslationBounded ∧ Y.UnitGap ∧
      (∀ l, area2 (E.basis l) ≤ 2) ∧
      ∀ l : E.Layer, ∃ s : ℕ → D.Layer,
        Tendsto (fun n => D.transverse (s n) - D.transverse (r (φ n)))
          atTop (𝓝 (E.transverse l)) := by
  have td := transverse_data_of_unit_gap X hb hg D harea
  obtain ⟨R, d, P, τ, hR, hd, hsize, hflag, hbnd, hrep, hlab⟩ :=
    slot_presentations hb D td harea r
  obtain ⟨φ, Q, hφ, hp, he⟩ := extract_slots P hsize hflag
  choose e hx using hlab
  obtain ⟨Y, E, hv, hYb, hYg, hYa, hE⟩ :=
    slot_limit_config hb hg D.orient hR hd
      (P := fun n => P (φ n)) (Q := Q) hp he
      (fun n => hbnd (φ n)) (fun n => τ (φ n))
      (fun n => e (φ n)) (fun n => hx (φ n))
  refine ⟨φ, fun n => τ (φ n), Y, E, hφ, hv, hYb, hYg, hYa, ?_⟩
  intro l
  obtain ⟨i, hi, htrans⟩ := hE l
  have hex : ∀ n, ∃ m : D.Layer, (P (φ n) i).1 = 1 →
      D.transverse m - D.transverse (r (φ n)) =
        anchor d i + (P (φ n) i).2.1 := by
    intro n
    by_cases h : (P (φ n) i).1 = 1
    · obtain ⟨m, hm⟩ := hrep (φ n) i h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨r (φ n), fun h' => False.elim (h h')⟩
  choose s hs using hex
  refine ⟨s, ?_⟩
  rw [htrans]
  have hy : Tendsto (fun n => (P (φ n) i).2.1)
      atTop (𝓝 (Q i).2.1) :=
    (continuous_snd.fst.tendsto (Q i)).comp (hp i)
  have ht : Tendsto (fun n => anchor d i + (P (φ n) i).2.1)
      atTop (𝓝 (anchor d i + (Q i).2.1)) :=
    tendsto_const_nhds.add hy
  apply ht.congr'
  filter_upwards [he i] with n hn
  exact (hs n (hn.trans hi)).symm

private lemma phase_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {q : ℕ → E2} {p : E2} (hq : Tendsto q atTop (𝓝 p))
    {z w : E2}
    (hclose : ∀ n, ‖q n‖ ≤ (φ n : ℝ) →
      ‖wave (q n) z - wave (q n) w‖ < 1 / ((φ n : ℝ) + 1)) :
    wave p z = wave p w := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖p‖
  have hwindow : ∀ᶠ n in atTop, ‖q n‖ ≤ (φ n : ℝ) := by
    filter_upwards [hq.norm.eventually (Iio_mem_nhds hm),
      hφ.eventually (eventually_ge_atTop m)] with n hn hn'
    have hmn : (m : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hn'
    exact le_trans (le_of_lt hn) hmn
  have hp : Tendsto (fun n => ‖wave (q n) z - wave (q n) w‖) atTop
      (𝓝 ‖wave p z - wave p w‖) :=
    (((continuous_wave z).tendsto p).comp hq).sub
      (((continuous_wave w).tendsto p).comp hq) |>.norm
  have hu : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ
  have hzero : Tendsto (fun n => ‖wave (q n) z - wave (q n) w‖)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hu
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · filter_upwards [hwindow] with n hn
      exact (hclose n hn).le
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hp hzero))

/-- Part II.3 main theorem: given `SubfamilyLimitData` at either square `(4, 1/√2, 1/2)` or
triangular `(3, 1/√3, 1/√12)` equality, recovers all unselected positions in a translated
limit and proves `X.Rigid` via companion paper K (Part II) and companion paper H (Theorem 2). -/
theorem rigid_of_subfamily_equality
    (hK : Input_K) (hH : Input_H)
    {X : Config} (hb : X.TranslationBounded) (hg : X.UnitGap)
    {D : PlanarLayerDecomp X} (harea : ∀ l, area2 (D.basis l) ≤ 2)
    {S : Set D.Layer} {a : E2} {k : ℕ} {h t : ℝ}
    (L : SubfamilyLimitData D S a k h t) :
    X.Rigid := by
  obtain ⟨z, r, hz, hr⟩ := good_roots L
  obtain ⟨φ, τ, Y, E, hφ, hvague, hYb, hYg, hYarea, hsites⟩ :=
    layer_limit hb hg harea r
  obtain ⟨bT, hind, hcov, hdual⟩ := dual_frame_of_phases L.hkht hz
  have hinj : Function.Injective E.transverse :=
    (transverse_data_of_unit_gap Y hYb hYg E hYarea).inj
  have hmem : ∀ l, E.transverse l ∈ (fun v => (0 : E2) + v) '' Lattice2 bT := by
    intro l
    refine ⟨E.transverse l, hdual (E.transverse l) ?_, zero_add _⟩
    obtain ⟨s, hs⟩ := hsites l
    intro i
    apply phase_limit hφ hs
    intro n hn
    exact hr (φ n) (s n) hn i
  have hYr : Y.Rigid := hK Y hYb hYg E bT 0 hind hcov hinj hmem
  exact hH X hb hg ⟨τ, Y, hvague, hYr⟩

/-- Proof of Theorem 2, part 1. -/
theorem theorem_2_part1_proof
    (hY : Input_Y) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hshort : HasShortReciprocal D (1 / Real.sqrt 2)) :
    X.Rigid := by
  obtain ⟨S, a, ⟨L⟩⟩ := subfamily_case1_equality hY X hb hg D harea hshort
  exact rigid_of_subfamily_equality hK hH hb hg harea L

/-- Proof of Theorem 2, rectangular corollary. -/
theorem theorem_2_rectangular_proof
    (hY : Input_Y) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hrect : HasRectangularLongSide D (Real.sqrt 2)) :
    X.Rigid := by
  obtain ⟨l, b, hb_indep, hlat, horth, hmax⟩ := hrect
  obtain ⟨a, ha, ha0, hnorm⟩ :=
    PartIIIGeometry.short_dual_of_rectangular b hb_indep horth (by positivity) hmax
  have ha' : a ∈ DualLattice2 (D.basis l) := by
    intro n
    have hmem : shift2 (D.basis l) n ∈ Lattice2 b := by
      rw [hlat]; exact ⟨n, rfl⟩
    rcases hmem with ⟨m, hm⟩
    rw [← hm]
    exact ha m
  exact theorem_2_part1_proof hY hK hH X hb hg D harea ⟨l, a, ha', ha0, hnorm⟩

/-- Proof of Theorem 2, part 2. -/
theorem theorem_2_part2_proof
    (hY : Input_Y) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hiso : HasIsolatedLargeType D) :
    X.Rigid := by
  obtain ⟨S, a, k, h, t, ⟨L⟩⟩ := subfamily_case2_equality hY X hb hg D harea hiso
  exact rigid_of_subfamily_equality hK hH hb hg harea L

/-- Proof of Theorem 2, disjoint-reciprocal corollary. -/
theorem theorem_2_disjoint_proof
    (hY : Input_Y) (hJ : Input_J) (hK : Input_K) (hH : Input_H)
    (X : Config) (hb : X.TranslationBounded) (hg : X.UnitGap)
    (D : PlanarLayerDecomp X) (harea : ∀ l, area2 (D.basis l) ≤ 2)
    (hdisj : DisjointShortReciprocals D) :
    X.Rigid := by
  by_cases hbig : ∃ l₀, Real.sqrt 3 ≤ area2 (D.basis l₀)
  · obtain ⟨l₀, hl₀⟩ := hbig
    refine theorem_2_part2_proof hY hK hH X hb hg D harea ⟨l₀, hl₀, ?_⟩
    intro a ha ha0 ha1 l hal
    exact hdisj l l₀ a hal ha ha0 ha1
  · push Not at hbig
    exact hJ X hb hg D (fun l => (hbig l).le)

end RotationsPlanar.PartIIRecovery
