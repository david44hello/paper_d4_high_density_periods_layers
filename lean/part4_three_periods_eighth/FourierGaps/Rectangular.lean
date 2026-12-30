-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.PeriodicCounting
public import FourierGaps.LatticePoisson

@[expose] public section
noncomputable section

namespace FourierGaps

set_option autoImplicit false

open D4GaussianOptimality MeasureTheory Filter
open scoped Matrix Topology Classical

/-- The coordinate period vectors of a rectangular cell. -/
def rectBasis (L : Fin 4 → ℝ) : Fin 4 → E4 :=
  fun i => L i • EuclideanSpace.single i 1

private theorem rect_basis_apply (L : Fin 4 → ℝ) (j i : Fin 4) :
    rectBasis L j i = if i = j then L i else 0 := by
  by_cases hij : i = j
  · subst j
    simp [rectBasis, EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul]
  · simp [rectBasis, EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul, hij]

private theorem rect_sum_apply (L t : Fin 4 → ℝ) (i : Fin 4) :
    (∑ j : Fin 4, t j • rectBasis L j).ofLp i = L i * t i := by
  have hs : (∑ j : Fin 4, t j • rectBasis L j).ofLp i =
      ∑ j : Fin 4, t j * rectBasis L j i := by
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hs, Finset.sum_eq_single i]
  · simp [rect_basis_apply, mul_comm]
  · intro j _ hji
    simp [rect_basis_apply, Ne.symm hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem rect_shift (L : Fin 4 → ℝ) (n : Fin 4 → ℤ) (i : Fin 4) :
    latticeShift (rectBasis L) n i = L i * n i :=
  rect_sum_apply L (fun j => (n j : ℝ)) i

theorem rect_cell (L : Fin 4 → ℝ) (h : ∀ i, 0 < L i) :
    latticeFundDomain (rectBasis L) =
      {x : E4 | ∀ i, 0 ≤ x i ∧ x i < L i} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩ i
    rw [rect_sum_apply]
    exact ⟨mul_nonneg (h i).le (ht i).1,
      (mul_lt_mul_of_pos_left (ht i).2 (h i)).trans_eq (mul_one (L i))⟩
  · intro hx
    change ∀ i : Fin 4, 0 ≤ x i ∧ x i < L i at hx
    refine ⟨fun i => x i / L i, ?_, ?_⟩
    · intro i
      exact ⟨div_nonneg (hx i).1 (h i).le, (div_lt_one (h i)).mpr (hx i).2⟩
    · ext i
      rw [rect_sum_apply, mul_comm, div_mul_cancel₀ _ (h i).ne']

theorem rect_volume (L : Fin 4 → ℝ) (h : ∀ i, 0 < L i) :
    volume.real (latticeFundDomain (rectBasis L)) = ∏ i, L i := by
  have hmat : latticeMatrix (rectBasis L) = Matrix.diagonal L := by
    ext i j
    change rectBasis L j i = Matrix.diagonal L i j
    by_cases hij : i = j
    · subst j
      simp [rect_basis_apply]
    · simp [rect_basis_apply, hij]
  rw [volume_real_latticeFundDomain, hmat, Matrix.det_diagonal]
  exact abs_of_pos (Finset.prod_pos fun i _ => h i)

private theorem rect_independent (L : Fin 4 → ℝ) (h : ∀ i, 0 < L i) :
    LinearIndependent ℝ (rectBasis L) := by
  apply Fintype.linearIndependent_iff.mpr
  intro t ht i
  have hz : L i * t i = 0 := by
    simpa [ht] using (rect_sum_apply L t i).symm
  exact (mul_eq_zero.mp hz).resolve_left (h i).ne'

/-- The inverse period map is bounded on differences between points of a
closed ball and motif positions. Hence one finite integer box suffices for
all motif labels, including labels at coincident positions. -/
private theorem rect_finite {m : ℕ} (b : Fin 4 → E4)
    (hb : LinearIndependent ℝ b) (p : Fin m → E4) (r : ℝ) :
    {q : Fin m × (Fin 4 → ℤ) | ‖p q.1 + latticeShift b q.2‖ < r}.Finite := by
  let T := latticeLinearEquiv b hb
  have hp : IsCompact (Set.range p) := (Set.finite_range p).isCompact
  have hc : Continuous (fun z : E4 × E4 => T.symm (z.1 - z.2)) :=
    T.symm.continuous.comp (continuous_fst.sub continuous_snd)
  obtain ⟨R, hR⟩ :=
    ((isCompact_closedBall (0 : E4) r).prod hp).exists_bound_of_continuousOn
      (f := fun z : E4 × E4 => T.symm (z.1 - z.2)) hc.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let B : Finset (Fin 4 → ℤ) :=
    Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)
  refine ((Finset.univ : Finset (Fin m)).product B).finite_toSet.subset ?_
  rintro ⟨j, n⟩ hn
  change ‖p j + latticeShift b n‖ < r at hn
  have hx : p j + latticeShift b n ∈ Metric.closedBall (0 : E4) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hn.le
  have ht : ‖T.symm (p j + latticeShift b n - p j)‖ ≤ R :=
    hR (p j + latticeShift b n, p j) ⟨hx, ⟨j, rfl⟩⟩
  have he : T (intVec n) = latticeShift b n :=
    latticeLinearEquiv_intVec b hb n
  rw [add_sub_cancel_left, ← he, T.symm_apply_apply] at ht
  have hbound : ‖intVec n‖ ≤ (N : ℝ) := ht.trans hN.le
  change (j, n) ∈ (Finset.univ : Finset (Fin m)).product B
  refine Finset.mem_product.mpr ⟨Finset.mem_univ j, ?_⟩
  change n ∈ B
  simp only [B, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : |(n i : ℝ)| ≤ (N : ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (intVec n) i).trans hbound
  constructor
  · exact_mod_cast (abs_le.mp hi).1
  · exact_mod_cast (abs_le.mp hi).2

/-- Periodize an arbitrary labelled motif with the given rectangular periods. -/
theorem rect_presentation {m : ℕ} (L : Fin 4 → ℝ) (h : ∀ i, 0 < L i)
    (p : Fin m → E4) :
    ∃ (Y : Config) (P : Presentation Y) (e : Fin m ≃ Fin P.size),
      P.basis = rectBasis L ∧ (∀ i, P.motif (e i) = p i) := by
  have hb := rect_independent L h
  let Y : Config :=
    { Site := Fin m × (Fin 4 → ℤ)
      pos := fun q => p q.1 + latticeShift (rectBasis L) q.2
      finite := rect_finite (rectBasis L) hb p }
  let P : Presentation Y :=
    { basis := rectBasis L
      size := m
      motif := p
      label := Equiv.refl (Fin m × (Fin 4 → ℤ))
      independent := hb
      sites := fun _ _ => rfl }
  exact ⟨Y, P, Equiv.refl (Fin m), rfl, fun _ => rfl⟩

/-- A rectangular cell of volume twice the number of labels gives half density. -/
theorem rect_half_density {m : ℕ} (L : Fin 4 → ℝ) (h : ∀ i, 0 < L i)
    (p : Fin m → E4) (hm : 0 < m) (hv : (∏ i, L i) = 2 * (m : ℝ)) :
    ∃ (Y : Config) (P : Presentation Y) (e : Fin m ≃ Fin P.size),
      P.basis = rectBasis L ∧ (∀ i, P.motif (e i) = p i) ∧ Y.HalfDensity := by
  obtain ⟨Y, P, e, hb, hp⟩ := rect_presentation L h p
  refine ⟨Y, P, e, hb, hp, ?_⟩
  have hs : P.size = m := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.symm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : (P.size : ℝ) / volume.real (latticeFundDomain P.basis) = 1 / 2 := by
    rw [hs, hb, rect_volume L h, hv]
    apply (div_eq_iff (mul_pos (by norm_num : (0 : ℝ) < 2) hm').ne').mpr
    ring
  have ht := P.density_tendsto
  rw [hd] at ht
  unfold Config.HalfDensity
  exact ht

end FourierGaps
