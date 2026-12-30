-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Repack
public import FourierGaps.Detection

/-!
# Local copies in the row of padded cells
Version 1.00. A test supported in the observation ball sees one entire patch of the original configuration.
-/

@[expose] public section
noncomputable section
namespace FourierGaps.Row
open D4GaussianOptimality
open scoped Classical

variable (D : Row)

/-- A translate in the period cell uses the observation center L - h. -/
def lower (R : ℝ) (j : D.core) : E4 :=
  WithLp.toLp 2 fun k => D.L k - D.anchor (D.outer j) k - D.A + R

def safe (R : ℝ) (j : D.core) : Set E4 :=
  {h | ∀ k, D.lower R j k < h k ∧ h k < D.lower R j k + (D.A - 2 * R)}

def center (h : E4) : E4 := WithLp.toLp 2 D.L - h

theorem inner {R : ℝ} {j : D.core} {h : E4} (hh : h ∈ D.safe R j) (k : Fin 4) :
    R < (D.center h - D.anchor (D.outer j)) k ∧
      (D.center h - D.anchor (D.outer j)) k < D.A - R := by
  have hk := hh k
  simp only [lower, WithLp.ofLp_toLp] at hk
  simp only [center, PiLp.sub_apply]
  constructor <;> linarith

theorem inside_center {R : ℝ} {j : D.core} {h : E4}
    (hR : 0 < R) (hh : h ∈ D.safe R j) :
    D.Inside (D.center h - D.anchor (D.outer j)) := by
  intro k
  obtain ⟨hl, hr⟩ := D.inner hh k
  exact ⟨(hR.trans hl).le, hr.trans (sub_lt_self _ hR)⟩

theorem safe_subset {R : ℝ} (hR : 0 < R) (j : D.core) :
    D.safe R j ⊆ latticeFundDomain (rectBasis D.L) := by
  rw [rect_cell _ D.pos_L]
  intro h hh k
  have hi := D.inner hh k
  simp only [center, PiLp.sub_apply] at hi
  have hb := D.anchor_bounds (D.outer j) k
  constructor <;> linarith

theorem safe_disjoint {R : ℝ} (hR : 0 < R) :
    Pairwise (Function.onFun Disjoint (D.safe R)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro h hi hj
  have hm : latticeShift (rectBasis D.L) 0 = 0 := by
    ext k
    simp [rect_shift]
  have he := D.near (D.inside_center hR hi) (D.inside_center hR hj)
    (m := 0) (by rw [add_sub_cancel, add_sub_cancel, sub_self, hm, add_zero, norm_zero]; exact D.hg)
  exact hij (D.outer_injective he.1)

def move (j : D.core) (h : E4) : E4 :=
  D.d⁻¹ • (D.anchor (D.outer j) - D.A • intVec j.val - D.center h)

theorem moved (j : D.core) (h x : E4) :
    D.d • (x + D.move j h) =
      D.loc j.val x - (D.center h - D.anchor (D.outer j)) := by
  rw [move, smul_add, smul_inv_smul₀ D.hd.ne', loc]
  abel

theorem original_hit {R : ℝ} {j : D.core} {h : E4}
    (hh : h ∈ D.safe R j) {x : E4} (hx : ‖D.d • (x + D.move j h)‖ < R) :
    D.Inside (D.loc j.val x) := by
  rw [D.moved] at hx
  intro k
  have hcoord := (PiLp.norm_apply_le _ k).trans_lt hx
  rw [Real.norm_eq_abs, PiLp.sub_apply, abs_lt] at hcoord
  constructor <;> linarith [D.inner hh k]

def lastShift : Z := fun _ => -1

theorem translated (x h : E4) (m : Z) :
    x + latticeShift (rectBasis D.L) m + h =
      x - D.center h + latticeShift (rectBasis D.L) (m - lastShift) := by
  ext k
  simp only [center, PiLp.add_apply, PiLp.sub_apply, rect_shift,
    Pi.sub_apply, lastShift, Int.cast_sub, Int.cast_neg, Int.cast_one]
  ring

variable {D} {X Y : Config} {P : Presentation Y} {e : ↥(X.window D.r) ≃ Fin P.size}

theorem Realizes.hit (p : D.Realizes X P e) {R : ℝ} (hR : 0 < R) (hg : R ≤ D.g)
    {j : D.core} {h : E4} (hh : h ∈ D.safe R j)
    {i : ↥(X.window D.r)} {m : Z} (hi : ‖Y.pos (P.label (e i, m)) + h‖ < R) :
    D.label X i = D.outer j ∧ m = lastShift := by
  rw [P.sites, p.basis, p.points, D.translated] at hi
  have he := D.near (D.label_inside X i) (D.inside_center hR hh)
    (m := m - lastShift) (by rw [add_sub_cancel]; exact hi.trans_le hg)
  exact ⟨he.1, sub_eq_zero.mp he.2⟩

theorem Realizes.matching (p : D.Realizes X P e) {j : D.core}
    (h : E4) {i : ↥(X.window D.r)} (hi : D.label X i = D.outer j) :
    Y.pos (P.label (e i, lastShift)) + h = D.d • (X.pos i.val + D.move j h) := by
  have hz : latticeShift (rectBasis D.L) 0 = 0 := by
    ext k
    simp [rect_shift]
  rw [P.sites, p.basis, p.points, D.translated, sub_self, hz, add_zero, place, hi, D.moved]
  change D.anchor (D.outer j) + D.loc j.val (X.pos i.val) - D.center h = _
  abel

theorem Realizes.local_copy (p : D.Realizes X P e) {R : ℝ} (hR : 0 < R) (hg : R ≤ D.g)
    {j : D.core} {h : E4} (hh : h ∈ D.safe R j) :
    LocalCopy (X.translate (D.move j h)) (Y.translate h) D.d R := by
  intro f _ hf
  let F (i : X.Site) := f (D.d • (X.pos i + D.move j h))
  let G (i : Y.Site) := f (Y.pos i + h)
  let pick (i : ↥(X.window D.r)) := P.label (e i, lastShift)
  have hp : Function.Injective pick := fun _ _ h =>
    e.injective (congrArg Prod.fst (P.label.injective h))
  have ho : ∀ i, i ∉ X.window D.r → F i = 0 := by
    intro i hi
    exact hf _ (le_of_not_gt fun hl => hi (Config.mem_window.mpr
      (D.core_mem j _ (D.original_hit hh hl))))
  have hi : ∀ i, i ∉ Set.range pick → G i = 0 := by
    intro i hu
    obtain ⟨⟨k, m⟩, rfl⟩ := P.label.surjective i
    obtain ⟨a, rfl⟩ := e.surjective k
    exact hf _ (le_of_not_gt fun hl => hu ⟨a, by rw [(p.hit hR hg hh hl).2]⟩)
  have he (i : ↥(X.window D.r)) : G (pick i) = F i.val := by
    by_cases hji : D.label X i = D.outer j
    · exact congrArg f (p.matching h hji)
    · have hl : G (pick i) = 0 :=
        hf _ (le_of_not_gt fun hl => hji (p.hit hR hg hh hl).1)
      rw [hl]
      symm
      exact hf _ (le_of_not_gt fun hl => hji
        (Subtype.ext ((D.inside_iff _ _).mp (D.original_hit hh hl))))
  change (∑' i, G i) = ∑' i, F i
  rw [tsum_eq_sum ho, ← Finset.sum_coe_sort]
  apply HasSum.tsum_eq
  apply (hp.hasSum_iff hi).mp
  exact (hasSum_fintype (fun i : ↥(X.window D.r) => F i.val)).congr_fun
    he

end FourierGaps.Row
