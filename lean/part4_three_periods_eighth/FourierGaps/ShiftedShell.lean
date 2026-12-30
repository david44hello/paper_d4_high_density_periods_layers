-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.FinalDirection
public import FourierGaps.Grid
public import FourierGaps.Normalization
public import D4GaussianOptimality.Proofs.AppendixQ_Kernel

@[expose] public section
noncomputable section
namespace FourierGaps

set_option autoImplicit false
set_option maxHeartbeats 1200000

open D4GaussianOptimality
open scoped Classical InnerProductSpace Matrix SchwartzMap Topology

/-- The point of the normalized checkerboard corresponding to `z ∈ D₄`. -/
def scaledD4Point (z : D4) : E4 :=
  (1 / Real.sqrt 2 : ℝ) • z.val

/-- The lattice `Δ = D₄ / √2` of minimum one. -/
def scaledD4 : Set E4 := Set.range scaledD4Point

theorem scaledD4_nonempty : scaledD4.Nonempty :=
  ⟨scaledD4Point ⟨0, d4_zero_mem⟩, ⟨⟨0, d4_zero_mem⟩, rfl⟩⟩

theorem scaledD4_add (x y : E4) (hx : x ∈ scaledD4) (hy : y ∈ scaledD4) :
    x + y ∈ scaledD4 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨⟨a.val + b.val, d4_add_mem a.property b.property⟩, ?_⟩
  exact smul_add (1 / Real.sqrt 2 : ℝ) a.val b.val

theorem scaledD4_sub (x y : E4) (hx : x ∈ scaledD4) (hy : y ∈ scaledD4) :
    x - y ∈ scaledD4 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨⟨a.val - b.val, d4_sub_mem a.property b.property⟩, ?_⟩
  exact smul_sub (1 / Real.sqrt 2 : ℝ) a.val b.val

theorem le_scaledD4_infDist (w : E4) (r : ℝ) :
    r ≤ Metric.infDist w scaledD4 ↔ ∀ x ∈ scaledD4, r ≤ ‖w - x‖ := by
  constructor
  · intro h x hx
    by_contra! hl
    apply (not_lt_of_ge h)
    exact (Metric.infDist_lt_iff scaledD4_nonempty).mpr
      ⟨x, hx, by rwa [dist_eq_norm]⟩
  · intro h
    by_contra! hl
    obtain ⟨x, hx, hlt⟩ := (Metric.infDist_lt_iff scaledD4_nonempty).mp hl
    rw [dist_eq_norm] at hlt
    exact (not_lt_of_ge (h x hx)) hlt

theorem scaledD4_infDist_eq (w : E4) (z : D4)
    (hz : ∀ t : D4, ‖w - scaledD4Point z‖ ≤ ‖w - scaledD4Point t‖) :
    Metric.infDist w scaledD4 = ‖w - scaledD4Point z‖ := by
  apply le_antisymm
  · exact (le_scaledD4_infDist w (Metric.infDist w scaledD4)).mp le_rfl
      (scaledD4Point z) ⟨z, rfl⟩
  · apply (le_scaledD4_infDist w ‖w - scaledD4Point z‖).mpr
    rintro x ⟨t, rfl⟩
    exact hz t

/-! The four roots used in the nearest-point chamber. -/

private def shellR1 : D4 :=
  ⟨WithLp.toLp 2 ![1, 1, 0, 0],
    ⟨![1, 1, 0, 0], fun i => by fin_cases i <;> simp, ⟨1, by decide⟩⟩⟩

private def shellR2 : D4 :=
  ⟨WithLp.toLp 2 ![1, 0, 1, 0],
    ⟨![1, 0, 1, 0], fun i => by fin_cases i <;> simp, ⟨1, by decide⟩⟩⟩

private def shellR3 : D4 :=
  ⟨WithLp.toLp 2 ![1, 0, 0, 1],
    ⟨![1, 0, 0, 1], fun i => by fin_cases i <;> simp, ⟨1, by decide⟩⟩⟩

private def shellR4 : D4 :=
  ⟨WithLp.toLp 2 ![1, 0, 0, -1],
    ⟨![1, 0, 0, -1], fun i => by fin_cases i <;> simp, ⟨0, by decide⟩⟩⟩

private theorem shell_root_norms :
    ‖shellR1.val‖ ^ 2 = 2 ∧ ‖shellR2.val‖ ^ 2 = 2 ∧
    ‖shellR3.val‖ ^ 2 = 2 ∧ ‖shellR4.val‖ ^ 2 = 2 := by
  norm_num [shellR1, shellR2, shellR3, shellR4, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

private theorem shell_root_inner (u : E4) :
    ⟪u, shellR1.val⟫_ℝ = u 0 + u 1 ∧
    ⟪u, shellR2.val⟫_ℝ = u 0 + u 2 ∧
    ⟪u, shellR3.val⟫_ℝ = u 0 + u 3 ∧
    ⟪u, shellR4.val⟫_ℝ = u 0 - u 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [shellR1, shellR2, shellR3, shellR4,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_four]
  ring

private theorem shell_inner_coords (u y : E4) :
    ⟪u, y⟫_ℝ =
      y 0 * u 0 + y 1 * u 1 + y 2 * u 2 + y 3 * u 3 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_four]

/-- A signed permutation places a nearest-point residual in the closed chamber.
The inverse permutation carries every checkerboard point back to the checkerboard. -/
private theorem shell_chamber (d : E4)
    (hnear : ∀ z : D4, ‖d‖ ≤ ‖d - z.val‖) :
    ∃ P : E4 ≃ₗᵢ[ℝ] E4,
      (∀ z : D4, P.symm z.val ∈ D4) ∧
      P d 1 ≤ P d 0 ∧ P d 2 ≤ P d 1 ∧ P d 3 ≤ P d 2 ∧
      0 ≤ P d 3 ∧ P d 0 + P d 1 ≤ 1 := by
  let σ : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 => -|d i|)
  let s : Fin 4 → ℝ := fun i => if 0 ≤ d (σ i) then 1 else -1
  have hs (i : Fin 4) : s i = 1 ∨ s i = -1 := by
    dsimp [s]
    split_ifs <;> simp
  have hmul (i : Fin 4) (a : ℝ) : s i * (s i * a) = a := by
    rcases hs i with h | h <;> simp [h]
  let e : E4 ≃ₗ[ℝ] E4 :=
    { toFun := fun x => WithLp.toLp 2 (fun i => s i * x (σ i))
      invFun := fun x => WithLp.toLp 2 (fun i => s (σ.symm i) * x (σ.symm i))
      left_inv := by
        intro x
        ext i
        change s (σ.symm i) * (s (σ.symm i) * x (σ (σ.symm i))) = x i
        rw [σ.apply_symm_apply, hmul]
      right_inv := by
        intro x
        ext i
        change s i * (s (σ.symm (σ i)) * x (σ.symm (σ i))) = x i
        rw [σ.symm_apply_apply, hmul]
      map_add' := by
        intro x y
        ext i
        change s i * (x (σ i) + y (σ i)) = s i * x (σ i) + s i * y (σ i)
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        ext i
        change s i * (c * x (σ i)) = c * (s i * x (σ i))
        ring }
  have he (x : E4) (i : Fin 4) : e x i = s i * x (σ i) := rfl
  have hn (x : E4) : ‖e x‖ = ‖x‖ := by
    have hi (i : Fin 4) : ‖e x i‖ ^ 2 = ‖x (σ i)‖ ^ 2 := by
      rw [he]
      rcases hs i with h | h <;> simp [h]
    have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp_rw [hi]
      exact Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)
    rw [← Real.sqrt_sq (norm_nonneg (e x)), hsq, Real.sqrt_sq (norm_nonneg x)]
  let P : E4 ≃ₗᵢ[ℝ] E4 :=
    { toLinearEquiv := e
      norm_map' := hn }
  have hP (z : D4) : P.symm z.val ∈ D4 :=
    signedPerm_mem_D4 σ.symm (fun i => s (σ.symm i))
      (fun i => hs (σ.symm i)) z.val z.property
  have habs (i : Fin 4) : P d i = |d (σ i)| := by
    change s i * d (σ i) = |d (σ i)|
    dsimp [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hmono : Monotone (fun i : Fin 4 => -|d (σ i)|) :=
    Tuple.monotone_sort (fun i : Fin 4 => -|d i|)
  have horder (i j : Fin 4) (hij : i ≤ j) : P d j ≤ P d i := by
    rw [habs, habs]
    exact neg_le_neg_iff.mp (hmono hij)
  refine ⟨P, hP, horder 0 1 (by decide), horder 1 2 (by decide),
    horder 2 3 (by decide), ?_, ?_⟩
  · rw [habs]
    exact abs_nonneg _
  · have hsub : P d - shellR1.val = P (d - P.symm shellR1.val) := by
      rw [map_sub, P.apply_symm_apply]
    have hmin : ‖P d‖ ^ 2 ≤ ‖P d - shellR1.val‖ ^ 2 := by
      rw [hsub, P.norm_map, P.norm_map]
      exact pow_le_pow_left₀ (norm_nonneg d)
        (hnear ⟨P.symm shellR1.val, hP shellR1⟩) 2
    rw [norm_sub_sq_real, shell_root_norms.1, (shell_root_inner (P d)).1] at hmin
    linarith only [hmin]

/-- In the exceptional hyperplane the fourth vector is obtained by reversing
the sign of the last coordinate of the third root. -/
private theorem shell_fourth (y : E4)
    (h12 : y 2 ≤ y 1) (h23 : y 3 ≤ y 2)
    (h30 : 0 ≤ y 3) (hsum : y 0 + y 1 ≤ 1)
    (ha : 0 < y 0) (hy : ‖y‖ ^ 2 < 2) :
    ∃ p : D4, ‖y - p.val‖ ^ 2 < 2 ∧
      ∀ u : E4, ⟪u, y⟫_ℝ = ⟪u, p.val⟫_ℝ →
        ⟪u, y⟫_ℝ = u 0 + u 1 →
        ⟪u, y⟫_ℝ = u 0 + u 2 →
        ⟪u, y⟫_ℝ = u 0 + u 3 → u = 0 := by
  by_cases he : y 0 = y 1 + y 2 + y 3
  · have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
        Real.norm_eq_abs, sq_abs]
    have h2 : 0 ≤ y 2 := h30.trans h23
    have hbound : ‖y‖ ^ 2 ≤ y 0 := by
      have hm := mul_le_mul_of_nonneg_left hsum ha.le
      have hm' : y 1 * y 0 = y 1 * (y 1 + y 2 + y 3) := by rw [he]
      have hc := mul_le_mul_of_nonneg_right h12 h2
      have hd := mul_le_mul_of_nonneg_right (h23.trans h12) h30
      linarith only [hsq, hm, hm', hc, hd]
    have hlt : ‖y‖ ^ 2 < 2 * (y 0 - y 3) := by
      linarith only [hbound, he, h12, h23, ha]
    have ha1 : y 0 - 1 ≠ 0 := by
      intro hh
      linarith only [hh, he, h12, h23, hsum]
    refine ⟨shellR4, ?_, ?_⟩
    · rw [norm_sub_sq_real, shell_root_norms.2.2.2,
        (shell_root_inner y).2.2.2]
      linarith only [hlt]
    · intro u hp h1 h2' h3
      rw [(shell_root_inner u).2.2.2] at hp
      have hu3 : u 3 = 0 := by linarith only [hp, h3]
      have hu1 : u 1 = 0 := by linarith only [hp, h1, hu3]
      have hu2 : u 2 = 0 := by linarith only [hp, h2', hu3]
      have hz : (y 0 - 1) * u 0 = 0 := by
        have h := shell_inner_coords u y
        rw [hu1, hu2, hu3] at h
        linarith only [h, hp, hu3]
      have hu0 := (mul_eq_zero.mp hz).resolve_left ha1
      ext i
      fin_cases i <;> simp [hu0, hu1, hu2, hu3]
  · refine ⟨⟨0, d4_zero_mem⟩, ?_, ?_⟩
    · change ‖y - 0‖ ^ 2 < 2
      rwa [sub_zero]
    · intro u hp h1 h2 h3
      change ⟪u, y⟫_ℝ = ⟪u, (0 : E4)⟫_ℝ at hp
      rw [inner_zero_right] at hp
      have hu1 : u 1 = -u 0 := by linarith only [hp, h1]
      have hu2 : u 2 = -u 0 := by linarith only [hp, h2]
      have hu3 : u 3 = -u 0 := by linarith only [hp, h3]
      have hz : (y 0 - (y 1 + y 2 + y 3)) * u 0 = 0 := by
        have h := shell_inner_coords u y
        rw [hu1, hu2, hu3] at h
        linarith only [h, hp]
      have hu0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)
      ext i
      fin_cases i <;> simp [hu0, hu1, hu2, hu3]

/-- Four short vectors in the unscaled chamber have trivial common orthogonal
complement. The strict bound uses the smallest coordinate as well as the largest. -/
private theorem shell_chamber_vectors (y : E4) (hy : y ≠ 0)
    (h01 : y 1 ≤ y 0) (h12 : y 2 ≤ y 1) (h23 : y 3 ≤ y 2)
    (h30 : 0 ≤ y 3) (hsum : y 0 + y 1 ≤ 1) :
    ∃ q : Fin 4 → D4, (∀ i, ‖y - (q i).val‖ ^ 2 < 2) ∧
      ∀ u : E4, (∀ i, ⟪u, y - (q i).val⟫_ℝ = 0) → u = 0 := by
  have ha : 0 < y 0 := by
    by_contra! h
    apply hy
    ext i
    fin_cases i <;> simp <;> linarith only [h, h01, h12, h23, h30]
  have h2 : 0 ≤ y 2 := h30.trans h23
  have h1 : 0 ≤ y 1 := h2.trans h12
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
      Real.norm_eq_abs, sq_abs]
  have hshort : ‖y‖ ^ 2 < 2 * (y 0 + y 3) := by
    have hm := mul_le_mul_of_nonneg_left hsum ha.le
    have hb := mul_le_mul_of_nonneg_right h01 h1
    have hc := pow_le_pow_left₀ h2 h12 2
    have hd := mul_le_mul_of_nonneg_right
      (show y 3 ≤ 1 by linarith only [h23, h12, hsum, ha]) h30
    linarith only [hsq, hm, hb, hc, hd, h30, pow_pos ha 2]
  have hy2 : ‖y‖ ^ 2 < 2 := by
    linarith only [hshort, hsum, h12, h23]
  obtain ⟨hr1, hr2, hr3, _⟩ := shell_root_norms
  obtain ⟨hi1, hi2, hi3, _⟩ := shell_root_inner y
  have hs1 : ‖y - shellR1.val‖ ^ 2 < 2 := by
    rw [norm_sub_sq_real, hr1, hi1]
    linarith only [hshort, h12, h23]
  have hs2 : ‖y - shellR2.val‖ ^ 2 < 2 := by
    rw [norm_sub_sq_real, hr2, hi2]
    linarith only [hshort, h23]
  have hs3 : ‖y - shellR3.val‖ ^ 2 < 2 := by
    rw [norm_sub_sq_real, hr3, hi3]
    linarith only [hshort]
  obtain ⟨p, hp, ht⟩ := shell_fourth y h12 h23 h30 hsum ha hy2
  let q : Fin 4 → D4 := ![p, shellR1, shellR2, shellR3]
  refine ⟨q, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hp
    · exact hs1
    · exact hs2
    · exact hs3
  · intro u hu
    have hh (i : Fin 4) : ⟪u, y⟫_ℝ = ⟪u, (q i).val⟫_ℝ := by
      have h := hu i
      rw [inner_sub_right] at h
      exact sub_eq_zero.mp h
    obtain ⟨h1', h2', h3', _⟩ := shell_root_inner u
    exact ht u (hh 0) ((hh 1).trans h1') ((hh 2).trans h2') ((hh 3).trans h3')

/-- A square family in four-space is independent if its common orthogonal
complement is zero. -/
private theorem shell_independent (v : Fin 4 → E4)
    (hv : ∀ u : E4, (∀ i, ⟪u, v i⟫_ℝ = 0) → u = 0) :
    LinearIndependent ℝ v := by
  let A : E4 →ₗ[ℝ] E4 :=
    { toFun := fun u => WithLp.toLp 2 (fun i => ⟪u, v i⟫_ℝ)
      map_add' := by
        intro x y
        ext i
        change ⟪x + y, v i⟫_ℝ = ⟪x, v i⟫_ℝ + ⟪y, v i⟫_ℝ
        rw [inner_add_left]
      map_smul' := by
        intro c x
        ext i
        change ⟪c • x, v i⟫_ℝ = c * ⟪x, v i⟫_ℝ
        rw [real_inner_smul_left] }
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro u hu
    apply hv u
    intro i
    exact congrArg (fun x : E4 => x i) hu
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  obtain ⟨u, hu⟩ :=
    (LinearMap.injective_iff_surjective.mp hinj) (WithLp.toLp 2 c)
  have he (i : Fin 4) : ⟪u, v i⟫_ℝ = c i :=
    congrArg (fun x : E4 => x i) hu
  have hz : (∑ i : Fin 4, c i ^ 2) = 0 := by
    have h := congrArg (fun x : E4 => ⟪u, x⟫_ℝ) hc
    simpa only [inner_sum, real_inner_smul_right, he, inner_zero_right, sq] using h
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).mp
      hz j (Finset.mem_univ j))

/-- The nearest-point existence part of the imported kernel estimate supplies
the reduction. The four-vector construction itself is geometric. -/
private theorem shell_pointwise (w : E4) (hw : w ∉ scaledD4) :
    ∃ v : Fin 4 → E4, (∀ i, v i - w ∈ scaledD4) ∧
      (∀ i, ‖v i‖ ^ 2 < 1) ∧
      ∀ u : E4, (∀ i, ⟪u, v i⟫_ℝ = 0) → u = 0 := by
  let a : ℝ := 1 / Real.sqrt 2
  let x : E4 := Real.sqrt 2 • w
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hx : a • x = w := by
    dsimp [a, x]
    rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
  obtain ⟨z, hz, _⟩ := SQuad_hAux_lower T₀ le_rfl (a • x) 0
  let d : E4 := x - z.val
  have hd : d ≠ 0 := by
    intro h
    have he : x = z.val := sub_eq_zero.mp h
    apply hw
    refine ⟨z, ?_⟩
    change a • z.val = w
    rw [← he, hx]
  have hnear (p : D4) : ‖d‖ ≤ ‖d - p.val‖ := by
    have h := hz ⟨z.val + p.val, d4_add_mem z.property p.property⟩
    change ‖a • x - a • z.val‖ ≤ ‖a • x - a • (z.val + p.val)‖ at h
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le] at h
    have he : d - p.val = x - (z.val + p.val) := by
      dsimp [d]
      abel
    rw [he]
    exact le_of_mul_le_mul_left h ha
  obtain ⟨P, hP, h01, h12, h23, h30, hsum⟩ := shell_chamber d hnear
  have hPd : P d ≠ 0 := by
    intro h
    exact hd (P.injective (h.trans (map_zero P).symm))
  obtain ⟨q, hq, ho⟩ :=
    shell_chamber_vectors (P d) hPd h01 h12 h23 h30 hsum
  let b : Fin 4 → E4 := fun i => d - P.symm (q i).val
  have hb (i : Fin 4) : P (b i) = P d - (q i).val := by
    dsimp only [b]
    rw [map_sub, P.apply_symm_apply]
  refine ⟨fun i => a • b i, ?_, ?_, ?_⟩
  · intro i
    have hm : b i - x ∈ D4 := by
      have he : b i - x = -z.val - P.symm (q i).val := by
        dsimp only [b, d]
        abel
      rw [he]
      exact d4_sub_mem (d4_neg_mem z.property) (hP (q i))
    refine ⟨⟨b i - x, hm⟩, ?_⟩
    change a • (b i - x) = a • b i - w
    rw [smul_sub, hx]
  · intro i
    have hn : ‖b i‖ ^ 2 < 2 := by
      rw [← P.norm_map (b i), hb]
      exact hq i
    change ‖(1 / Real.sqrt 2 : ℝ) • b i‖ ^ 2 < 1
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity),
      one_div, inv_pow, Real.sq_sqrt (by norm_num), inv_mul_eq_div,
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact hn
  · intro u hu
    have hzero : P u = 0 := by
      apply ho
      intro i
      rw [← hb i, P.inner_map_map]
      have hi : ⟪u, a • b i⟫_ℝ = 0 := hu i
      rw [real_inner_smul_right] at hi
      exact (mul_eq_zero.mp hi).resolve_left ha.ne'
    exact P.injective (hzero.trans (map_zero P).symm)

/-- Every nontrivial translate of `Δ = D₄ / √2` contains four linearly
independent vectors strictly inside the unit ball. -/
theorem shifted_vectors (w : E4) (hw : w ∉ scaledD4) :
    ∃ v : Fin 4 → E4, LinearIndependent ℝ v ∧
      (∀ i, v i - w ∈ scaledD4) ∧ ∀ i, ‖v i‖ < 1 := by
  obtain ⟨v, hm, hn, ho⟩ := shell_pointwise w hw
  refine ⟨v, shell_independent v ho, hm, ?_⟩
  intro i
  nlinarith only [hn i, sq_nonneg (‖v i‖ - 1)]

/-! Uniform selection of the four vectors. -/

private theorem shell_positive (v : Fin 4 → E4)
    (ho : ∀ u : E4, (∀ i, ⟪u, v i⟫_ℝ = 0) → u = 0)
    (u : E4) (hu : u ∈ Metric.sphere (0 : E4) 1) :
    0 < ∑ i : Fin 4, ⟪u, v i⟫_ℝ ^ 2 := by
  by_contra! h
  have hz : (∑ i : Fin 4, ⟪u, v i⟫_ℝ ^ 2) = 0 :=
    le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hu0 : u = 0 := by
    apply ho u
    intro i
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (⟪u, v j⟫_ℝ))).mp hz i (Finset.mem_univ i))
  rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hu
  exact zero_ne_one hu

private theorem shell_rescale_bound (v : Fin 4 → E4) (t : ℝ)
    (h : ∀ u ∈ Metric.sphere (0 : E4) 1, t < ∑ i, ⟪u, v i⟫_ℝ ^ 2)
    (u : E4) :
    t * ‖u‖ ^ 2 ≤ ∑ i, ⟪u, v i⟫_ℝ ^ 2 := by
  by_cases hu : u = 0
  · subst u
    simp
  have hp := norm_pos_iff.mpr hu
  have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E4) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hp.ne']
  calc
    t * ‖u‖ ^ 2 = ‖u‖ ^ 2 * t := mul_comm _ _
    _ ≤ ‖u‖ ^ 2 * ∑ i, ⟪‖u‖⁻¹ • u, v i⟫_ℝ ^ 2 :=
      mul_le_mul_of_nonneg_left (h _ hmem).le (sq_nonneg _)
    _ = ∑ i, ⟪u, v i⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, ← mul_pow, ← mul_assoc,
        mul_inv_cancel₀ hp.ne', one_mul]

/-- A single family of four vectors must pass every unit-direction test. -/
private def shellChoices : Set (ℝ × E4) :=
  {p | ∃ v : Fin 4 → E4,
    (∀ i, v i - p.2 ∈ scaledD4) ∧
    (∀ i, ‖v i‖ ^ 2 < 1 - p.1) ∧
    ∀ u ∈ Metric.sphere (0 : E4) 1, p.1 < ∑ i, ⟪u, v i⟫_ℝ ^ 2}

private theorem shellChoices_open : IsOpen shellChoices := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨v, hm, hn, ht⟩
  let f : (ℝ × E4) → Fin 4 → E4 :=
    fun q i => v i - p.2 + q.2
  have hf (i : Fin 4) : f p i = v i := sub_add_cancel _ _
  let A : Set (ℝ × E4) :=
    ⋂ i : Fin 4, {q : ℝ × E4 | ‖f q i‖ ^ 2 < 1 - q.1}
  have hA : IsOpen A := by
    refine isOpen_iInter_of_finite fun i => ?_
    have hleft : Continuous (fun q : ℝ × E4 => ‖f q i‖ ^ 2) := by
      dsimp only [f]
      fun_prop
    have hright : Continuous (fun q : ℝ × E4 => 1 - q.1) := by fun_prop
    exact isOpen_lt hleft hright
  let W : Set ((ℝ × E4) × E4) :=
    {b | b.1.1 < ∑ i : Fin 4, ⟪b.2, f b.1 i⟫_ℝ ^ 2}
  have hW : IsOpen W := by
    have hleft : Continuous (fun b : (ℝ × E4) × E4 => b.1.1) := by fun_prop
    have hright : Continuous (fun b : (ℝ × E4) × E4 =>
        ∑ i : Fin 4, ⟪b.2, f b.1 i⟫_ℝ ^ 2) := by
      dsimp only [f]
      fun_prop
    exact isOpen_lt hleft hright
  have hsub : ({p} : Set (ℝ × E4)) ×ˢ Metric.sphere (0 : E4) 1 ⊆ W := by
    rintro ⟨q, u⟩ ⟨hq, hu⟩
    change q = p at hq
    subst q
    change p.1 < ∑ i : Fin 4, ⟪u, f p i⟫_ℝ ^ 2
    simpa only [hf] using ht u hu
  obtain ⟨U, V, hU, _, hp, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) hW hsub
  refine ⟨A ∩ U, ?_, hA.inter hU, ?_⟩
  · intro q hq
    refine ⟨f q, ?_, ?_, ?_⟩
    · intro i
      change v i - p.2 + q.2 - q.2 ∈ scaledD4
      rw [add_sub_cancel_right]
      exact hm i
    · intro i
      exact Set.mem_iInter.mp hq.1 i
    · intro u hu
      exact hUV (show (q, u) ∈ U ×ˢ V from ⟨hq.2, hV hu⟩)
  · refine ⟨Set.mem_iInter.mpr ?_, hp rfl⟩
    intro i
    change ‖f p i‖ ^ 2 < 1 - p.1
    rw [hf]
    exact hn i

private theorem shell_outer_coords (x u : E4) (c : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, outerSq x i j * c * u j * u i) =
      ⟪u, x⟫_ℝ ^ 2 * c := by
  rw [sq (⟪u, x⟫_ℝ)]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, outerSq, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Evaluation of the sum of the four rank-one outer products. -/
theorem shifted_outer_sum (v : Fin 4 → E4) (u : E4) :
    ⟪u, (∑ i, outerSq (v i)).toEuclideanLin u⟫_ℝ =
      ∑ i, ⟪u, v i⟫_ℝ ^ 2 := by
  rw [map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, toEuclideanLin_apply_coord, Finset.sum_mul, mul_one]
    using shell_outer_coords (v i) u 1

/-- On any compact family of nontrivial translates the squared-length margin
and the lower bound on the four outer products can be chosen uniformly. -/
theorem compact_shifted_vectors (K : Set E4) (hK : IsCompact K)
    (hdis : ∀ w ∈ K, w ∉ scaledD4) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ w ∈ K, ∃ v : Fin 4 → E4, LinearIndependent ℝ v ∧
        (∀ i, v i - w ∈ scaledD4) ∧
        (∀ i, ‖v i‖ ^ 2 ≤ 1 - δ) ∧
        ∀ u : E4, c * ‖u‖ ^ 2 ≤
          ⟪u, (∑ i, outerSq (v i)).toEuclideanLin u⟫_ℝ := by
  have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ shellChoices := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    change t = 0 at ht
    subst t
    obtain ⟨v, hm, hn, ho⟩ := shell_pointwise w (hdis w hw)
    refine ⟨v, hm, ?_, ?_⟩
    · intro i
      change ‖v i‖ ^ 2 < 1 - (0 : ℝ)
      rw [sub_zero]
      exact hn i
    · intro u hu
      exact shell_positive v ho u hu
  obtain ⟨U, V, hU, _, h0, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK shellChoices_open hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 (h0 rfl)
  let t : ℝ := ε / 2
  have ht : 0 < t := half_pos hε
  have htU : t ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    exact half_lt_self hε
  refine ⟨t, t, ht, ht, ?_⟩
  intro w hw
  have hmem : (t, w) ∈ shellChoices :=
    hUV (show (t, w) ∈ U ×ˢ V from ⟨htU, hV hw⟩)
  obtain ⟨v, hm, hn, hv⟩ := hmem
  have hbound (u : E4) : t * ‖u‖ ^ 2 ≤ ∑ i, ⟪u, v i⟫_ℝ ^ 2 :=
    shell_rescale_bound v t hv u
  have ho (u : E4) (hu : ∀ i, ⟪u, v i⟫_ℝ = 0) : u = 0 := by
    by_contra hu0
    have hz : (∑ i : Fin 4, ⟪u, v i⟫_ℝ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hu i]
      norm_num
    have hp : 0 < t * ‖u‖ ^ 2 := mul_pos ht (pow_pos (norm_pos_iff.mpr hu0) 2)
    exact (not_le_of_gt hp) ((hbound u).trans_eq hz)
  refine ⟨v, shell_independent v ho, hm, fun i => (hn i).le, ?_⟩
  intro u
  rw [shifted_outer_sum]
  exact hbound u

/-- Uniform four-vector selection away from the lattice, without restricting
the translate to a particular fundamental region. -/
theorem uniform_shifted_vectors (r : ℝ) (hr : 0 < r) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∀ w : E4, r ≤ Metric.infDist w scaledD4 →
        ∃ v : Fin 4 → E4, LinearIndependent ℝ v ∧
          (∀ i, v i - w ∈ scaledD4) ∧
          (∀ i, ‖v i‖ ^ 2 ≤ 1 - δ) ∧
          ∀ u : E4, c * ‖u‖ ^ 2 ≤
            ⟪u, (∑ i, outerSq (v i)).toEuclideanLin u⟫_ℝ := by
  let K : Set E4 := Metric.closedBall (0 : E4) 1 ∩
    {x : E4 | r ≤ Metric.infDist x scaledD4}
  have hclosed : IsClosed {x : E4 | r ≤ Metric.infDist x scaledD4} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt scaledD4)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E4) 1).of_isClosed_subset
      (Metric.isClosed_closedBall.inter hclosed) (fun _ hx => hx.1)
  have hnot (w : E4) (hw : r ≤ Metric.infDist w scaledD4) : w ∉ scaledD4 := by
    intro hm
    have h := (le_scaledD4_infDist w r).mp hw w hm
    rw [sub_self, norm_zero] at h
    exact (not_le_of_gt hr) h
  obtain ⟨δ, c, hδ, hc, hsel⟩ :=
    compact_shifted_vectors K hK (fun w hw => hnot w hw.2)
  refine ⟨δ, c, hδ, hc, ?_⟩
  intro w hw
  obtain ⟨a, _, ha, hl⟩ := shifted_vectors w (hnot w hw)
  have hdist : r ≤ Metric.infDist (a 0) scaledD4 := by
    apply (le_scaledD4_infDist (a 0) r).mpr
    intro y hy
    have h := (le_scaledD4_infDist w r).mp hw (y - (a 0 - w))
      (scaledD4_sub y (a 0 - w) hy (ha 0))
    rwa [show w - (y - (a 0 - w)) = a 0 - y by abel] at h
  have hmem : a 0 ∈ K := by
    refine ⟨?_, hdist⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hl 0).le
  obtain ⟨v, hi, hm, hn, hb⟩ := hsel (a 0) hmem
  refine ⟨v, hi, ?_, hn, hb⟩
  intro i
  have h := scaledD4_add (v i - a 0) (a 0 - w) (hm i) (ha 0)
  rwa [show v i - a 0 + (a 0 - w) = v i - w by abel] at h

/-! The shifted second-moment matrix and equation (2a). -/

/-- The second-moment matrix of a radial profile on a translate of `Δ`. -/
def shiftedShellMoment (h : ℝ → ℝ) (w : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    ∑' z : D4, outerSq (scaledD4Point z + w) i j *
      h (‖scaledD4Point z + w‖ ^ 2)

theorem shiftedShellMoment_symm (h : ℝ → ℝ) (w : E4) :
    (shiftedShellMoment h w).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  simp only [Matrix.transpose_apply, shiftedShellMoment, Matrix.of_apply]
  refine tsum_congr fun z => ?_
  simp only [outerSq, Matrix.of_apply]
  ring

private theorem shell_grid_inner (i : Fin 4) (x : E4) :
    ⟪gridBasis i, x⟫_ℝ = x i := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp [gridBasis]
  · intro j _ hji
    simp [gridBasis, Matrix.one_apply, hji]
  · simp

/-- Absolute convergence of every entry of the shifted moment matrix. -/
theorem shiftedShellMoment_summable (T : ℝ) (hT : 0 < T) (w : E4)
    (i j : Fin 4) :
    Summable fun z : D4 => outerSq (scaledD4Point z + w) i j *
      hAux T (‖scaledD4Point z + w‖ ^ 2) := by
  let f : E4 → ℂ := fun x =>
    ((⟪gridBasis i, x⟫_ℝ * ⟪gridBasis j, x⟫_ℝ : ℝ) : ℂ)
  have hf : Function.HasTemperateGrowth f :=
    Complex.hasTemperateGrowth_ofReal.comp
      ((Function.hasTemperateGrowth_inner_right (gridBasis i)).mul
        (Function.hasTemperateGrowth_inner_right (gridBasis j)))
  let G : 𝓢(E4, ℂ) := SchwartzMap.smulLeftCLM ℂ f (hAuxSchwartz T hT)
  have hG (x : E4) :
      G x = ((outerSq x i j * hAux T (‖x‖ ^ 2) : ℝ) : ℂ) := by
    change (SchwartzMap.smulLeftCLM ℂ f (hAuxSchwartz T hT)) x = _
    rw [SchwartzMap.smulLeftCLM_apply_apply hf, smul_eq_mul, hAuxSchwartz_apply]
    simp only [f, shell_grid_inner, outerSq, Matrix.of_apply, Complex.ofReal_mul]
  let e : E4 ≃ₗ[ℝ] E4 :=
    { toFun := fun x => (1 / Real.sqrt 2 : ℝ) • x
      invFun := fun x => Real.sqrt 2 • x
      left_inv := by
        intro x
        change Real.sqrt 2 • ((1 / Real.sqrt 2 : ℝ) • x) = x
        rw [smul_smul, mul_one_div_cancel (by positivity), one_smul]
      right_inv := by
        intro x
        change (1 / Real.sqrt 2 : ℝ) • (Real.sqrt 2 • x) = x
        rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
      map_add' := fun x y => smul_add (1 / Real.sqrt 2 : ℝ) x y
      map_smul' := fun r x => smul_comm (1 / Real.sqrt 2 : ℝ) r x }
  let F : 𝓢(E4, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv
      (SchwartzMap.compSubConstCLM ℂ (-w) G)
  refine summable_reference F
    (g := fun x : E4 =>
      outerSq ((1 / Real.sqrt 2 : ℝ) • x + w) i j *
        hAux T (‖(1 / Real.sqrt 2 : ℝ) • x + w‖ ^ 2)) ?_
  intro x
  change (SchwartzMap.compSubConstCLM ℂ (-w) G)
    ((1 / Real.sqrt 2 : ℝ) • x) = _
  rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, hG]

/-- Entrywise summation agrees with the quadratic form used in Appendix Q. -/
theorem shiftedShellMoment_inner (T : ℝ) (hT : 0 < T) (w u : E4) :
    ⟪u, (shiftedShellMoment (hAux T) w).toEuclideanLin u⟫_ℝ =
      SQuad (hAux T) w u := by
  let b : Fin 4 → Fin 4 → D4 → ℝ := fun i j z =>
    outerSq (scaledD4Point z + w) i j *
      hAux T (‖scaledD4Point z + w‖ ^ 2) * u j * u i
  have hb (i j : Fin 4) : Summable (b i j) :=
    ((shiftedShellMoment_summable T hT w i j).mul_right (u j)).mul_right (u i)
  have hrow (i : Fin 4) : Summable (fun z : D4 => ∑ j, b i j z) :=
    summable_sum (s := Finset.univ) (f := b i) (fun j _ => hb i j)
  calc
    ⟪u, (shiftedShellMoment (hAux T) w).toEuclideanLin u⟫_ℝ =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑' z : D4, b i j z := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, toEuclideanLin_apply_coord, shiftedShellMoment,
        Matrix.of_apply, Finset.sum_mul, b, tsum_mul_right]
    _ = ∑' z : D4, ∑ i : Fin 4, ∑ j : Fin 4, b i j z := by
      symm
      rw [Summable.tsum_finsetSum
        (f := fun i z => ∑ j : Fin 4, b i j z)
        (s := Finset.univ) (fun i _ => hrow i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Summable.tsum_finsetSum (f := b i) (s := Finset.univ)
        (fun j _ => hb i j)
    _ = SQuad (hAux T) w u := by
      unfold SQuad
      refine tsum_congr fun z => ?_
      exact shell_outer_coords (scaledD4Point z + w) u
        (hAux T (‖scaledD4Point z + w‖ ^ 2))

/-- Equation (2a) in quadratic-form notation, with the actual distance to `Δ`
and the absolute coefficient supplied by the kernel construction. -/
theorem SQuad_hAux_infDist_lower (T : ℝ) (hT : T₀ ≤ T) (w u : E4) :
    2 * Metric.infDist w scaledD4 ^ 2 * ‖u‖ ^ 2 ≤
      SQuad (hAux T) w u - SQuad (hAux T) 0 u := by
  obtain ⟨z, hz, h⟩ := SQuad_hAux_lower T hT w u
  rw [scaledD4_infDist_eq w z hz]
  exact h

/-- Equation (2a) for the symmetric shifted second-moment matrices.
The same positive coefficient works for every `T ≥ T₀` and every translate. -/
theorem shifted_shell_lower (T : ℝ) (hT : T₀ ≤ T) (w u : E4) :
    2 * Metric.infDist w scaledD4 ^ 2 * ‖u‖ ^ 2 ≤
      ⟪u, (shiftedShellMoment (hAux T) w -
        shiftedShellMoment (hAux T) 0).toEuclideanLin u⟫_ℝ := by
  have hp : 0 < T := T0_pos.trans_le hT
  rw [map_sub, LinearMap.sub_apply, inner_sub_right,
    shiftedShellMoment_inner T hp w u, shiftedShellMoment_inner T hp 0 u]
  exact SQuad_hAux_infDist_lower T hT w u

end FourierGaps
