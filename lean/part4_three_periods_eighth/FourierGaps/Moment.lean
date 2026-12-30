-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

noncomputable section

namespace FourierGaps

set_option autoImplicit false

open scoped InnerProductSpace

section Stationary

variable (E : Type*) [AddCommGroup E]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Translation invariance of all scalar cross moments of the
stationary displacement field. -/
def StationaryMoments (V : E → Fin 4 → H) : Prop :=
  ∀ (x y t : E) (i j : Fin 4),
    ⟪V (x + t) i, V (y + t) j⟫_ℝ = ⟪V x i, V y j⟫_ℝ

/-- The four half-diagonal increments, with the output index first. -/
def G (V : E → Fin 4 → H) (p q : Fin 4 → E) (i j : Fin 4) : H :=
  (1 / 2 : ℝ) • (V (p j) i - V (q j) i)

/-- The sum of the six principal two-row minors, with scalar
products replaced by real inner products. -/
def e₂ (A : Fin 4 → Fin 4 → H) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
    (⟪A i i, A j j⟫_ℝ - ⟪A i j, A j i⟫_ℝ)

/-- Expansion of the cross moment of two half-diagonal increments. -/
theorem inner_half_differences (a b c d : H) :
    ⟪(1 / 2 : ℝ) • (a - b), (1 / 2 : ℝ) • (c - d)⟫_ℝ =
      (1 / 4 : ℝ) *
        (⟪a, c⟫_ℝ - ⟪a, d⟫_ℝ - ⟪b, c⟫_ℝ + ⟪b, d⟫_ℝ) := by
  simp only [real_inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right]
  ring

/-- If the two opposite pairs have the same sum, translation by
`y' - x` sends the ordered pair `(x,y)` to `(y',x')`. -/
theorem stationary_opposite
    (V : E → Fin 4 → H)
    (hV : StationaryMoments E H V)
    (i j : Fin 4) (x x' y y' : E)
    (hop : x + x' = y + y') :
    ⟪V x i, V y j⟫_ℝ = ⟪V y' i, V x' j⟫_ℝ := by
  have hx : x + (y' - x) = y' := by
    abel
  have hy : y + (y' - x) = x' := by
    calc
      y + (y' - x) = (y + y') - x := by abel
      _ = (x + x') - x := congrArg (fun z : E => z - x) hop.symm
      _ = x' := by abel
  have h := hV x y (y' - x) i j
  rw [hx, hy] at h
  exact h.symm

/-- The cross moment of two half-diagonal increments is invariant
under exchange of their column indices. -/
theorem stationary_G_swap
    (V : E → Fin 4 → H)
    (hV : StationaryMoments E H V)
    (p q : Fin 4 → E)
    (hcell : ∀ k l : Fin 4, p k + q k = p l + q l)
    (i j k l : Fin 4) :
    ⟪G E H V p q i k, G E H V p q j l⟫_ℝ =
      ⟪G E H V p q i l, G E H V p q j k⟫_ℝ := by
  have r := stationary_opposite E H V hV i j
  have hpp := r (p k) (q k) (p l) (q l) (hcell k l)
  have hpq := r (p k) (q k) (q l) (p l)
    ((hcell k l).trans (add_comm (p l) (q l)))
  have hqp := r (q k) (p k) (p l) (q l)
    ((add_comm (q k) (p k)).trans (hcell k l))
  have hqq := (r (p l) (q l) (p k) (q k) (hcell l k)).symm
  simp only [G, inner_half_differences H]
  rw [hpp, hpq, hqp, hqq]
  ring

/-- Cancellation of each principal two-row minor separately. -/
theorem stationary_minor
    (V : E → Fin 4 → H)
    (hV : StationaryMoments E H V)
    (p q : Fin 4 → E)
    (hcell : ∀ k l : Fin 4, p k + q k = p l + q l)
    (i j : Fin 4) :
    ⟪G E H V p q i i, G E H V p q j j⟫_ℝ =
      ⟪G E H V p q i j, G E H V p q j i⟫_ℝ :=
  stationary_G_swap E H V hV p q hcell i j i j

/-- The stationary cancellation holds on every individual cell. -/
theorem stationary_e₂
    (V : E → Fin 4 → H)
    (hV : StationaryMoments E H V)
    (p q : Fin 4 → E)
    (hcell : ∀ k l : Fin 4, p k + q k = p l + q l) :
    e₂ H (G E H V p q) = 0 := by
  unfold e₂
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro j _
  exact sub_eq_zero.mpr (stationary_minor E H V hV p q hcell i j)

/-- The arithmetic mean over any finite indexed family of cells.
Each cell may have its own opposite-endpoint sum. -/
theorem stationary_mean_e₂
    (V : E → Fin 4 → H)
    (hV : StationaryMoments E H V)
    (C : Type*) [Fintype C]
    (p q : C → Fin 4 → E)
    (hcell : ∀ (c : C) (k l : Fin 4),
      p c k + q c k = p c l + q c l) :
    (1 / (Fintype.card C : ℝ)) *
      (∑ c : C, e₂ H (G E H V (p c) (q c))) = 0 := by
  have hz (c : C) : e₂ H (G E H V (p c) (q c)) = 0 :=
    stationary_e₂ E H V hV (p c) (q c) (hcell c)
  simp only [hz, Finset.sum_const_zero, mul_zero]

/-- Equation (12) with the normalization of the 24 reference cells
incident to the origin in Section 4.2. -/
theorem stationary_mean_e₂_24
    (V : E → Fin 4 → H)
    (hV : StationaryMoments E H V)
    (p q : Fin 24 → Fin 4 → E)
    (hcell : ∀ (c : Fin 24) (k l : Fin 4),
      p c k + q c k = p c l + q c l) :
    (1 / 24 : ℝ) *
      (∑ c : Fin 24, e₂ H (G E H V (p c) (q c))) = 0 := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    (stationary_mean_e₂ E H V hV (Fin 24) p q hcell)

end Stationary

section ZeroCharacter

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Polarization for the zero-character tensor of Section 4.1.
Additivity in the first and third slots and vanishing on their
diagonal imply skew symmetry in those slots. Symmetry in the last
two slots then forces the tensor to vanish. -/
theorem zero_character_polarization
    (X : Type*) [Add X]
    (T : X → X → X → H)
    (hfirst : ∀ a b y z : X, T (a + b) y z = T a y z + T b y z)
    (hlast : ∀ x y a b : X, T x y (a + b) = T x y a + T x y b)
    (hsym : ∀ x y z : X, T x y z = T x z y)
    (hdiag : ∀ v w : X, T v w v = 0)
    (x y z : X) :
    T x y z = 0 := by
  have hskew (a b c : X) : T a b c = -T c b a := by
    have h := hdiag (a + c) b
    rw [hfirst a c b (a + c), hlast a b a c, hlast c b a c,
      hdiag a b, hdiag c b, zero_add, add_zero] at h
    calc
      T a b c = (T a b c + T c b a) + -T c b a := by
        rw [add_assoc, add_neg_cancel, add_zero]
      _ = -T c b a := by rw [h, zero_add]
  have hneg : T x y z = -T x y z := by
    calc
      T x y z = -T z y x := hskew x y z
      _ = -T z x y := by rw [hsym z y x]
      _ = T y x z := by rw [hskew z x y, neg_neg]
      _ = T y z x := hsym y x z
      _ = -T x z y := hskew y z x
      _ = -T x y z := by rw [hsym x z y]
  have htwo : (2 : ℝ) • T x y z = 0 := by
    rw [two_smul]
    calc
      T x y z + T x y z = -T x y z + T x y z :=
        congrArg (fun u : H => u + T x y z) hneg
      _ = 0 := neg_add_cancel (T x y z)
  calc
    T x y z = (1 / 2 : ℝ) • ((2 : ℝ) • T x y z) := by
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    _ = 0 := by rw [htwo, smul_zero]

/-- The symmetric bilinear second derivative at the zero character
vanishes if every longitudinal contraction `v · B(w,v)` vanishes. -/
theorem zero_character_bilinear
    (B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → H))
    (hsym : ∀ w v : Fin 4 → ℝ, B w v = B v w)
    (hdiag : ∀ w v : Fin 4 → ℝ,
      (∑ i : Fin 4, v i • B w v i) = 0) :
    B = 0 := by
  let T (u w v : Fin 4 → ℝ) : H :=
    ∑ i : Fin 4, u i • B w v i
  have hfirst (a b w v : Fin 4 → ℝ) :
      T (a + b) w v = T a w v + T b w v := by
    simp only [T, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hlast (u w a b : Fin 4 → ℝ) :
      T u w (a + b) = T u w a + T u w b := by
    simp only [T, map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have hsymT (u w v : Fin 4 → ℝ) :
      T u w v = T u v w := by
    unfold T
    rw [hsym w v]
  have hdiagT (v w : Fin 4 → ℝ) : T v w v = 0 :=
    hdiag w v
  have hzero (u w v : Fin 4 → ℝ) : T u w v = 0 :=
    zero_character_polarization H (Fin 4 → ℝ) T
      hfirst hlast hsymT hdiagT u w v
  apply LinearMap.ext
  intro w
  apply LinearMap.ext
  intro v
  funext i
  change B w v i = 0
  let e : Fin 4 → ℝ := fun k => if k = i then 1 else 0
  calc
    B w v i = ∑ k : Fin 4, e k • B w v k := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro k _ hki
        simp [e, hki]
      · simp
    _ = 0 := hzero e w v

end ZeroCharacter

end FourierGaps
