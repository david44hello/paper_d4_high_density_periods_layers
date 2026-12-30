-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MarkedGaps.CircleAverage
public import MarkedGaps.DiskArea

/-!
# Moving disks of radius one half
Version 1.00. Average over a circle of arbitrary radius up to one half. The angular fraction is used only on the exterior annulus.
-/
@[expose] public section
noncomputable section
namespace MarkedGaps.Moving
open Real MeasureTheory Set Metric CircleAverage Lens
open scoped InnerProductSpace

def diskAt (s θ : ℝ) := ball (s • n θ) (1 / 2)

theorem disk_sub {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) (θ : ℝ) :
    diskAt s θ ⊆ ball (0 : Plane) 1 := by
  intro x hx
  have h := dist_triangle x (s • n θ) 0
  rw [dist_zero_right (s • _),norm_smul,norm_n,mul_one,Real.norm_of_nonneg hs] at h
  exact mem_ball.mpr (by linarith [mem_ball.mp hx])

theorem cos_beta {s r : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (hr : 1/2 ≤ r) (ht : r < 1/2+s) :
    2*s*r*cos (beta s r) = b s r := by
  have hb := b_pos hs hr
  have hr' : 0 < r := by linarith
  have h : (2*s*r / b s r)^2 = 1 + (c s r / b s r)^2 := by
    rw [div_pow, div_pow, c_sq hs hs' hr ht]
    field_simp
    unfold a b
    ring
  have hrt : √(1+(c s r/b s r)^2) = 2*s*r/b s r := by
    rw [← h,Real.sqrt_sq (by positivity)]
  rw [beta, Real.cos_arctan, hrt]
  field_simp

theorem arc {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (x : Plane)
    (hr : 1/2 ≤ ‖x‖) : angles.real {θ | x ∈ diskAt s θ} = G s ‖x‖ := by
  have hr' : 0 < ‖x‖ := by linarith
  by_cases ht : ‖x‖ < 1/2+s
  · have hβ : beta s ‖x‖ ≤ π := by
      unfold beta
      linarith [Real.arctan_lt_pi_div_two (c s ‖x‖ / b s ‖x‖),Real.pi_pos]
    rw [G_overlap hr ht,← angles_cone x hr' (beta_pos hs hs' hr ht).le hβ]
    congr 1
    ext θ
    simp only [mem_ofPred_eq,diskAt,mem_ball,dist_eq_norm]
    rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2), norm_sub_sq_real,
      real_inner_smul_right,norm_smul,norm_n,mul_one,Real.norm_of_nonneg hs.le]
    have h := cos_beta hs hs' hr ht
    unfold b at h
    conv_rhs => rw [← mul_lt_mul_iff_right₀ (show 0 < 2*s by positivity)]
    constructor <;> intro hg <;> linarith only [h,hg]
  · have hempty : {θ | x ∈ diskAt s θ} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro θ hx
      have h := dist_triangle x (s • n θ) 0
      rw [dist_zero_right,dist_zero_right,norm_smul,norm_n,mul_one,Real.norm_of_nonneg hs.le] at h
      exact ht (by linarith [mem_ball.mp hx])
    rw [hempty,measureReal_empty,G_no_overlap (le_of_not_gt ht)]

variable (η : Measure Plane) [IsLocallyFiniteMeasure η]

def radial (μ : Measure Plane) := μ.map (fun x => ‖x‖)

instance : IsLocallyFiniteMeasure (radial η) := isLocallyFiniteMeasure_map_norm η

def HalfDisks (μ : Measure Plane) : Prop :=
  ∀ z : Plane, ‖z‖ ≤ 1/2 → μ.real (ball z (1/2)) ≤ 1

theorem integral_G {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (hη : ∀ᵐ x ∂η, 1/2 ≤ ‖x‖) :
    (∫ r, G s r ∂(radial η)) = ∫ θ, η.real (diskAt s θ) ∂angles := by
  have hm : MeasurableSet {p : ℝ × Plane | p.2 ∈ diskAt s p.1} := by
    simp only [diskAt,mem_ball]
    exact measurableSet_lt (by fun_prop) measurable_const
  rw [radial,integral_map (by fun_prop) (measurable_G s).aestronglyMeasurable,
    (average_mass η _ hm (disk_sub hs.le hs')).2.2]
  exact integral_congr_ae (hη.mono fun x hx => (arc hs hs' x hx).symm)

theorem G_le {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (hη : ∀ᵐ x ∂η, 1/2 ≤ ‖x‖) (hB : HalfDisks η) :
    (∫ r, G s r ∂(radial η)) ≤ 1 := by
  have hm : MeasurableSet {p : ℝ × Plane | p.2 ∈ diskAt s p.1} := by
    simp only [diskAt,mem_ball]
    exact measurableSet_lt (by fun_prop) measurable_const
  rw [integral_G η hs hs' hη]
  have hi := (average_mass η _ hm (disk_sub hs.le hs')).1
  have hl : ∀ θ, η.real (diskAt s θ) ≤ 1 :=
    fun θ => hB _ (by rwa [norm_smul,norm_n,mul_one,Real.norm_of_nonneg hs.le])
  simpa using integral_mono hi (integrable_const (μ := angles) (1 : ℝ)) hl

def overlap (s t : ℝ) (x : Plane) := volume.real (ball (0 : Plane) s ∩ ball x t)

def gainAt (μ : Measure Plane) (s : ℝ) := π*s^2 - ∫ x, overlap (1/2) s x ∂μ

omit [IsLocallyFiniteMeasure η] in
theorem gain_eq {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (hη : ∀ᵐ x ∂η, 1/2 ≤ ‖x‖) :
    gainAt η s = gain s (radial η) := by
  rw [gainAt,gain,radial,integral_map (by fun_prop) (measurable_F s).aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards [hη] with x hx
  simpa only [overlap,dist_zero_left] using
    DiskArea.volumeReal_ball_inter_ball_eq_lens 0 x hs hs' (by simpa using hx)

omit [IsLocallyFiniteMeasure η] in
theorem gain_zero : gainAt η 0 = 0 := by
  simp [gainAt,overlap]

theorem choice_gain {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hη : ∀ᵐ x ∂η, r ≤ ‖x‖) (hB : HalfDisks η) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ s ∧ (t = 0 ∨ 1/2 ≤ r) ∧ optionalL s r ≤ gainAt η t := by
  rcases hs.eq_or_lt with h|hs
  · subst s
    exact ⟨0,le_rfl,le_rfl,Or.inl rfl,by rw [optionalL_zero,gain_zero]⟩
  by_cases hr : 1/2 ≤ r
  · have hη' := hη.mono fun _ h => hr.trans h
    rw [optionalL,ite_eq_left hr]
    rcases le_total (L s r) 0 with h|h
    · exact ⟨0,le_rfl,hs.le,Or.inl rfl,by rw [max_eq_left h,gain_zero]⟩
    refine ⟨s,hs.le,le_rfl,Or.inr hr,?_⟩
    rw [max_eq_right h,gain_eq η hs hs' hη']
    exact L_le_gain hs hs' hr (ae_map_norm_ge η hη) (G_le η hs hs' hη' hB)
  · exact ⟨0,le_rfl,hs.le,Or.inl rfl,by rw [optionalL,ite_eq_right hr,gain_zero]⟩

end MarkedGaps.Moving
