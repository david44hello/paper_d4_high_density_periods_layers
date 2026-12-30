-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Reciprocal
public import FourierGaps.ExtendLattice
public import FourierGaps.LiftMinimum

/-!
# Closing the classification when short common generators exist
Version 1.00. The observed step between two consecutive origins is a period
modulo their common direct lattice. The full dual has the extremal minimum.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality
open scoped InnerProductSpace Classical

theorem direct_criterion {v : E4} {b : Frame} (h : NormalFrame v b) (x : E4) :
    x ∈ Set.range (shift b) ↔ ⟪v,x⟫_ℝ = 0 ∧
      ∀ y ∈ spectrum3 v b, ∃ k : ℤ, ⟪x,y⟫_ℝ = k := by
  obtain ⟨_,_,he,hf⟩ := reciprocal_frame h
  rw [← hf, ← he]
  constructor
  · rintro ⟨hx,hi⟩
    refine ⟨hx,?_⟩
    rintro _ ⟨n,rfl⟩
    choose m hm using hi
    refine ⟨∑ i, n i * m i,?_⟩
    simp only [shift,inner_sum,real_inner_smul_right,hm,Int.cast_sum,Int.cast_mul]
  · exact fun h' => ⟨h'.1,fun i => h'.2 _ (LayerFrame.mem _ i)⟩

namespace Progression
variable {X : Config} {u : ℝ} {D : Stack X u} (P : Progression D)

def allCoherent : Prop :=
  ∀ y, P.present y → P.coherent y

theorem common_coherence (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hc : P.commonBasis) : P.allCoherent := by
  obtain ⟨b,hb,hs⟩ := hc
  intro y hy
  obtain ⟨n,hn⟩ := hy
  rw [hb] at hn
  refine coherent_span (b := b) (fun i => P.short_coherent hu ht hg ?_ (hs i)) hn
  intro k
  rw [hb]
  exact LayerFrame.mem _ i

theorem same_labels (hc : P.allCoherent) (n m : ℤ) : P.labels n = P.labels m :=
  Set.ext fun y => ⟨fun h => (hc y ⟨n,h⟩).1 m, fun h => (hc y ⟨m,h⟩).1 n⟩

theorem offsets (hc : P.allCoherent) (n : ℤ) :
    P.defect n ∈ Set.range (shift (D.b (P.e n))) := by
  rw [direct_criterion (D.normal _)]
  exact ⟨P.defect_horizontal n, fun y hy => (hc y ⟨n,hy⟩).2 n⟩

theorem same_direct (hc : P.allCoherent) (n m : ℤ) :
    Set.range (shift (D.b (P.e n))) = Set.range (shift (D.b (P.e m))) := by
  apply Set.ext
  intro x
  have he : spectrum3 D.v (D.b (P.e n)) = spectrum3 D.v (D.b (P.e m)) :=
    P.same_labels hc n m
  rw [direct_criterion (D.normal _), direct_criterion (D.normal _), he]

theorem physical_orbit (hc : P.allCoherent) :
    Set.range X.pos = (fun z => P.point 0 + z) '' orbit4 (extend4 P.stepVector (D.b (P.e 0))) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨⟨l,m⟩,rfl⟩ := D.e.surjective i
    obtain ⟨n,rfl⟩ := P.e.surjective l
    obtain ⟨k,hk⟩ := P.offsets hc n
    have hh : shift (D.b (P.e n)) (k+m) ∈ Set.range (shift (D.b (P.e 0))) := by
      rw [P.same_direct hc 0 n]
      exact Set.mem_range_self _
    obtain ⟨r,hr⟩ := hh
    refine ⟨_,(extend_orbit _ _ _).mpr ⟨n,r,rfl⟩,?_⟩
    rw [hr,PeriodOrbits.shift_add,hk,defect,D.pos]
    change P.point 0 + _ = P.point n + _
    abel
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨n,m,rfl⟩ := (extend_orbit _ _ _).mp hz
    have hh : shift (D.b (P.e 0)) m ∈ Set.range (shift (D.b (P.e n))) := by
      rw [P.same_direct hc n 0]
      exact Set.mem_range_self _
    obtain ⟨r,hr⟩ := hh
    obtain ⟨k,hk⟩ := P.offsets hc n
    refine ⟨D.e (P.e n,r-k), ?_⟩
    have hs : shift (D.b (P.e n)) (r-k) =
        shift (D.b (P.e n)) r - shift (D.b (P.e n)) k := by
      simp [shift,sub_smul,Finset.sum_sub_distrib]
    rw [D.pos,hs,hr,hk,defect]
    change P.point n + _ = P.point 0 + _
    abel

theorem dual_lower (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hc : P.allCoherent) :
    MinLength (dual4 (extend4 P.stepVector (D.b (P.e 0)))) 1 := by
  refine ⟨one_pos, fun x hx hn => ?_⟩
  let y := horizontal D.v x
  have hy : y ∈ P.labels 0 := by
    change (⟪D.v,y⟫_ℝ = 0 ∧ ∀ i, ∃ m : ℤ, ⟪y,D.b (P.e 0) i⟫_ℝ = m)
    constructor
    · simp [y,horizontal,inner_sub_right,real_inner_smul_right, D.unit]
    · intro i
      obtain ⟨m,hm⟩ := hx i.succ
      change ⟪x,D.b (P.e 0) i⟫_ℝ = m at hm
      exact ⟨m,by simp [y,horizontal,inner_sub_left,real_inner_smul_left,(D.normal _).2.2,hm]⟩
  obtain ⟨k,hk⟩ := hx 0
  change ⟪x,P.stepVector⟫_ℝ = (k:ℝ) at hk
  rw [real_inner_comm] at hk
  have he : P.lift y k = x := by
    have he' : u * ((k:ℝ) - ⟪P.stepVector,y⟫_ℝ) = ⟪D.v,x⟫_ℝ := by
      unfold y horizontal
      rw [inner_sub_right,real_inner_smul_right,hk,
        real_inner_comm D.v P.stepVector,step_height]
      field_simp
      ring
    rw [lift,he']
    exact sub_add_cancel _ _
  rw [← he] at hn ⊢
  exact P.minimum_lift hu ht hg (hc y ⟨0,hy⟩) _ hn

theorem rigid (hu : 0 < u) (ht : X.TranslationBounded) (hg : X.UnitGap)
    (hc : P.commonBasis) : X.Rigid := by
  have h := P.common_coherence hu ht hg hc
  have h' : ⟪D.v,P.stepVector⟫_ℝ ≠ 0 := by rw [step_height]; positivity
  obtain ⟨hi,hv⟩ := extend_basis (D.normal (P.e 0)) h'
  rw [step_height,abs_of_pos (by positivity : 0 < 1/u),D.vol] at hv
  obtain ⟨hd,he,hx,hy⟩ := dual_basis4 _ hi
  refine rigid_of_dual (P.injective hu) hd ?_ ?_ (a := P.point 0) ?_
  · rw [hx]
    exact P.dual_lower hu ht hg h
  · rw [he,hv]
    exact le_of_eq (by field_simp)
  · rw [hy]
    exact P.physical_orbit h

end Progression
end FourierGaps
