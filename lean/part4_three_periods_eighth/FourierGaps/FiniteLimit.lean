-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.ChartData

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality Filter
open scoped Topology InnerProductSpace

set_option autoImplicit false

private theorem finite_limit_all (D : ℕ → ChartData) (S b θ T : ℕ → ℝ)
    {C : ℝ} {k : ℕ} {K : DriftBound} (hc : 0 < C)
    (hS : ∀ n, 0 < S n) (ht : Tendsto θ atTop (𝓝 0))
    (hb : Tendsto (fun n => b n / S n) atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (hm : ∀ n, (D n).Moments (S n) (b n) (θ n) C k K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ energyForm (T n) (D n).V := by
  have hlim (f : ℕ → ℝ) (l A : ℝ)
      (hf : ∀ n, S n * |f n - l| ≤ A * (θ n * S n + b n)) :
      Tendsto f atTop (𝓝 l) := by
    have hu : Tendsto (fun n => A * (θ n + b n / S n)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (ht.add hb).const_mul A
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => abs_nonneg (f n - l)) ?_
    intro n
    calc
      |f n - l| ≤ A * (θ n * S n + b n) / S n := by
        rw [le_div_iff₀ (hS n), mul_comm |f n - l|]
        exact hf n
      _ = A * (θ n + b n / S n) := by
        rw [div_eq_iff (hS n).ne', mul_assoc A, add_mul,
          div_mul_cancel₀ _ (hS n).ne']
  refine normalized_field_lower (G := fun n => (D n).H) (U := fun n => (D n).V)
    (T := T) (C := C) (k := k) hT hc
    (fun n => (hm n).growth) (fun n => (hm n).centered)
    (fun n => (hm n).symmetry) ?_ ?_
  · intro a d x y t
    refine hlim (fun n => drift (D n).V a d x y t) 0 (K a d x y t) ?_
    intro n
    rw [sub_zero]
    exact (hm n).covariance a d x y t
  · exact hlim (fun n => 4 * longRoots (D n).V) 1 C (fun n => (hm n).strain)

theorem finite_limit (D : ℕ → ChartData) (S b θ T : ℕ → ℝ)
    {C : ℝ} {k : ℕ} {K : DriftBound} (hc : 0 < C)
    (hS : ∀ n, 0 < S n) (ht : Tendsto θ atTop (𝓝 0))
    (hb : Tendsto (fun n => b n / S n) atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (hm : ∀ᶠ n in atTop, (D n).Moments (S n) (b n) (θ n) C k K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ energyForm (T n) (D n).V := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hm
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_add_atTop_nat N
  obtain ⟨c, hc', hlow⟩ := finite_limit_all
    (fun n => D (n + N)) (fun n => S (n + N)) (fun n => b (n + N))
    (fun n => θ (n + N)) (fun n => T (n + N))
    (C := C) (k := k) (K := K) hc (fun n => hS (n + N))
    (ht.comp hshift) (hb.comp hshift) (hT.comp hshift)
    (fun n => hN (n + N) (Nat.le_add_left N n))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlow
  refine ⟨c, hc', eventually_atTop.mpr ⟨M + N, ?_⟩⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_right_comm M N m]
  exact hM (M + m) (Nat.le_add_right M m)

end FourierGaps
