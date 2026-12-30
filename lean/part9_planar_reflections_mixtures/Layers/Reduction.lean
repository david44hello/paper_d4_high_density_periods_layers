-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Layers.Roles
public import Layers.Endpoint
public import Layers.Triangle

@[expose] public section
noncomputable section

namespace Layers
open D4GaussianOptimality FourierGaps Real Filter
open scoped InnerProductSpace Topology Classical


open InnerProductGeometry

/-- We need a bound on the effective weight for a label confined to a
single class, even if that class has zero ambient density. -/
theorem exclusive_lens (hl : LabelEstimate)
    {X : Config} (h : Exact X) {D : PlanarLayerDecomp X} (ha : Areas D 2)
    {i : D.Layer} (he : Exclusive D i) {x : ℝ} (hx : HasSq (D.basis i) x)
    (hx₀ : 1 / 2 < x) (hx₁ : x ≤ 0.578) :
    π * √(x * (1 - x)) / (2 * arcsin (√x)) ≤ area2 (D.basis i) / 2 := by
  obtain ⟨a,ha',rfl⟩ := hx
  obtain ⟨S,U,hs,ht,hu⟩ := hl h D ha i a ha' hx₀ hx₁
  have hpos (j : D.Layer) : 0 < area2 (D.basis j) / 2 :=
    half_pos (abs_pos.mpr (det2_ne_zero_of_indep (D.indep j)))
  apply hu.trans
  apply le_of_tendsto ht
  filter_upwards with n
  have heq (j : D.Layer) (hj : j ∈ S n) :
      area2 (D.basis i) = area2 (D.basis j) :=
    (he i (Congruent.refl _) a ha' (by nlinarith) j (hs n j hj)).area_eq
  rw [Finset.sum_congr rfl (show ∀ j ∈ S n, (area2 (D.basis j) / 2)⁻¹ =
    (area2 (D.basis i) / 2)⁻¹ from fun j hj => by rw [heq j hj])]
  exact ratio_upper (fun _ => area2 (D.basis i) / 2) (hpos i).le
    (fun _ => hpos i) (fun _ => le_rfl) (S n)

/-- The two trigonometric forms of the single-label estimate coincide. -/
theorem lens_rewrite {x : ℝ} (hx : 1 / 2 ≤ x) (hx1 : x < 1) :
    √(1 - 4 * (x - 1 / 2) ^ 2) / (1 + 2 / π * arcsin (2 * (x - 1 / 2))) =
    π * √(x * (1 - x)) / (2 * arcsin (√x)) := by
  have hx0 : 0 < x := by linarith
  have ha : 0 < arcsin (√x) := arcsin_pos.mpr (by positivity)
  have hb : √x ≤ 1 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have hs : arcsin (2 * (x - 1 / 2)) = 2 * arcsin (√x) - π / 2 := by
    have he : 2 * (x - 1 / 2) = sin (2 * arcsin (√x) - π / 2) := by
      rw [sin_sub_pi_div_two, cos_two_mul', sin_arcsin (by linarith [sqrt_nonneg x]) hb,
        sq_sqrt hx0.le]
      have hp := Real.sin_sq_add_cos_sq (arcsin (√x))
      rw [sin_arcsin (by linarith [sqrt_nonneg x]) hb, sq_sqrt hx0.le] at hp
      linarith
    rw [he, arcsin_sin (by linarith) (by linarith [arcsin_le_pi_div_two (√x)])]
  rw [hs,show 1 - 4 * (x - 1 / 2) ^ 2 = 2 ^ 2 * (x * (1 - x)) by ring,
    sqrt_mul (by norm_num), sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    show 1 + 2 / π * (2 * arcsin (√x) - π / 2) = 4 * arcsin (√x) / π by
      field_simp; ring]
  field_simp
  norm_num

structure Shape (u x y z : ℝ) : Prop where
  large : √3 / 2 ≤ u
  cap : u ≤ 1
  half : 1 / 2 < x
  xy : x ≤ y
  yz : y ≤ z
  acute : z < x + y
  det : u ^ (-2 : ℤ) = 4 * x * y - (x + y - z) ^ 2
  product : u ^ 2 * (4 * x * y - (x + y - z) ^ 2) = 1
  lo : 1 ≤ 4 * x * y - (x + y - z) ^ 2
  hi : 4 * x * y - (x + y - z) ^ 2 ≤ 4 / 3
  xCap : x ≤ 2 / 3
  yCap : y ≤ 19 / 24
  dx : 1 / (2 * u) < x
  single : x ≤ 0.578 →
    √(1 - 4 * (x - 1 / 2) ^ 2) / (1 + 2 / π * arcsin (2 * (x - 1 / 2))) ≤ u

theorem make_shape {u x y z : ℝ} (hu : √3 / 2 ≤ u) (hu' : u ≤ 1)
    (hx : 1 / 2 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ x + y)
    (hdet : u ^ (-2 : ℤ) = 4 * x * y - (x + y - z) ^ 2)
    (hl : x ≤ 0.578 → π * √(x * (1 - x)) / (2 * arcsin (√x)) ≤ u) : Shape u x y z := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hprod : u ^ 2 * (4 * x * y - (x + y - z) ^ 2) = 1 := by
    rw [(Endpoint.determinant_forms hdet).1]; field_simp
  have lo : 1 ≤ 4 * x * y - (x + y - z) ^ 2 := by
    rw [(Endpoint.determinant_forms hdet).1]
    nlinarith [(one_le_div hu0).mpr hu']
  have hi : 4 * x * y - (x + y - z) ^ 2 ≤ 4 / 3 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hu0)).mp
    rw [hprod]
    nlinarith [pow_le_pow_left₀ (by positivity) hu 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h1 : 4 * x * y - x ^ 2 ≤ 4 / 3 := by
    have h := mul_self_le_mul_self (sub_nonneg.mpr hz) (show x+y-z ≤ x by linarith)
    nlinarith
  have h2 : x ≤ 2 / 3 := by nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr hxy)]
  have h3 : y ≤ 19 / 24 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ 4*y-x-1/2 by linarith)]
  have hs : x ≤ 0.578 →
      √(1 - 4 * (x - 1 / 2) ^ 2) / (1 + 2 / π * arcsin (2 * (x - 1 / 2))) ≤ u :=
    fun h => (lens_rewrite hx.le (by linarith)).trans_le (hl h)
  have hdx := Endpoint.D_lt_x_of_gain hu hx (fun hh => hs (by linarith))
  have hstrict : z < x + y := by
    apply lt_of_le_of_ne hz
    intro he
    have h := (Endpoint.determinant_forms hdet).2
    rw [he] at h
    nlinarith [mul_lt_mul_of_pos_left hdx (by linarith : 0 < x),
      mul_lt_mul_of_pos_right hdx (by positivity : 0 < 1 / (2 * u)),
      mul_le_mul_of_nonneg_left hxy (by linarith : 0 ≤ x)]
  exact ⟨hu,hu',hx,hxy,hyz,hstrict,hdet,hprod,lo,hi,h2,h3,hdx,hs⟩

theorem selected_shape (hl : LabelEstimate) {X : Config} (h : Exact X)
    {D : PlanarLayerDecomp X} (ha : Areas D 2) (hs : ¬Short D)
    {i : D.Layer} (hi : √3 ≤ area2 (D.basis i)) (he : Exclusive D i)
    (R : ReducedBasis2 (DualLattice2 (D.basis i)))
    (hr : area2 ![R.v,R.w] = (area2 (D.basis i))⁻¹) :
    Shape (area2 (D.basis i)/2) (‖R.v‖^2) (‖R.w‖^2) (‖R.v - R.w‖^2) := by
  let u := area2 (D.basis i) / 2
  have hu : 0 < u := half_pos (abs_pos.mpr (det2_ne_zero_of_indep (D.indep i)))
  have hv : 1/2 < ‖R.v‖ ^ 2 := lt_of_not_ge (fun hle => hs ⟨i,_,R.hasSq_v,hle⟩)
  have harea : area2 ![R.v,R.w] = 1 / (2 * u) := by rw [hr]; dsimp [u]; field_simp
  obtain ⟨hxy,hyz,hz,hd⟩ := reduced_det_identity R u hu harea
  exact make_shape (by linarith) (by linarith [ha i]) hv hxy hyz hz hd
    (exclusive_lens hl h ha he R.hasSq_v hv)

end Layers
