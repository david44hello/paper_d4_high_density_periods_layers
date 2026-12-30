-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.MovingParameter
public import FourierGaps.RootOrbit
public import FourierGaps.MeanSymmetry

/-!
# Compactness of the normalized strain fields
Version 1.10. Approximate stationarity of the measured quantities suffices.
In the normalized lower bound the signed energy parameter tends to infinity.
-/
@[expose] public section
noncomputable section
namespace FourierGaps
open Filter D4GaussianOptimality
open scoped Topology InnerProductSpace Classical

variable {G : ℕ → Type} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℝ (G n)]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : ∀ n, Field4 L (G n)} {V : Field4 L H}

theorem TraceSymmetry.roots {V : Field4 L H} (hs : TraceSymmetry V) (n : ℕ) :
    RootSymmetry (stationarize (avgBall n) V) := by
  constructor
  · intro v hv σ s h
    obtain ⟨e, he, hv'⟩ := signed_aut σ s h
    let x : L := ⟨v, hv⟩
    have hi : WithLp.toLp 2 (fun i => s i * v (σ i)) = (e x).val := by
      ext i
      exact (hv' x i).symm
    dsimp only
    rw [hi, latticePoint_coe, show latticePoint v = x from latticePoint_coe x]
    exact hs.averaged n e he x
  · let w := plusEnd 0 - plusEnd 1
    have hw : w.val ∈ D4Roots := (cell_roots 0 1 (by decide)).1
    refine ⟨stepSq (stationarize (avgBall n) V) w, ?_⟩
    intro v hv
    let x : L := ⟨v, hv.1⟩
    obtain ⟨e, he, hx⟩ := root_transitive w x hw hv
    rw [show latticePoint v = x from latticePoint_coe x, ← hx]
    exact hs.averaged n e he w

theorem GramConverges.trace (h : GramConverges U V) (hs : ∀ n, TraceSymmetry (U n)) :
    TraceSymmetry V := by
  have ht (x y : L) : Tendsto (fun n => gramTrace (U n) x y) atTop (𝓝 (gramTrace V x y)) :=
    tendsto_finsetSum _ fun i _ => h x y i i
  intro e he x y
  exact tendsto_nhds_unique ((ht (e x) (e y)).congr fun n => hs n e he x y) (ht x y)

theorem GramConverges.zero (h : GramConverges U V) (hz : ∀ n, U n 0 = 0) : V 0 = 0 := by
  funext i
  have hh := h 0 0 i i
  simp only [hz, Pi.zero_apply, inner_zero_right] at hh
  exact inner_self_eq_zero.mp (tendsto_nhds_unique hh tendsto_const_nhds)

theorem GramConverges.roots (h : GramConverges U V)
    (hn : Tendsto (fun n => 4 * longRoots (U n)) atTop (𝓝 1)) :
    4 * longRoots V = 1 := by
  have ht : Tendsto (fun n => longRoots (U n)) atTop (𝓝 (longRoots V)) :=
    tendsto_finsetSum _ fun i _ => h.long i
  exact tendsto_nhds_unique (ht.const_mul 4) hn

theorem compact_field {C : ℝ} {k : ℕ} (hb : ∀ n, FieldBound (U n) C k) :
    ∃ (s : ℕ → ℕ) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (V : Field4 L H), StrictMono s ∧ FieldBound V C k ∧
      GramConverges (G := fun n => G (s n)) (fun n => U (s n)) V := by
  let : Countable L := checkerboard.countable
  obtain ⟨s, H, hH, hi, hc, V, hs, hV, hl⟩ := gram_subsequence
    (fun n (p : L × Fin 4) => U n p.1 p.2)
    (fun p => C * (1 + ‖p.1.val‖) ^ k) (fun n p => hb n p.1 p.2)
  exact ⟨s, H, hH, hi, hc, fun v i => V (v,i), hs, fun v i => hV (v,i),
    fun x y i j => hl (x,i) (y,j)⟩

theorem AlmostStationary.comp (h : AlmostStationary U) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) :
    AlmostStationary (G := fun n => G (s n)) (fun n => U (s n)) :=
  fun a b x y z => (h a b x y z).comp hs

/-- A positive lower bound on every sequence of normalized observations,
with no uniform bound required on the size of the averaging cell. -/
theorem normalized_field_lower {T : ℕ → ℝ} {C : ℝ} {k : ℕ}
    (ht : Tendsto T atTop atTop) (hc : 0 < C)
    (hb : ∀ n, FieldBound (U n) C k)
    (hz : ∀ n, U n 0 = 0) (hs : ∀ n, TraceSymmetry (U n))
    (ho : AlmostStationary U)
    (hn : Tendsto (fun n => 4 * longRoots (U n)) atTop (𝓝 1)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ energyForm (T n) (U n) := by
  obtain ⟨c, hpos, h⟩ := strain_field_estimate
  refine ⟨c / 8, by positivity, ?_⟩
  by_contra hbad
  have hf : ∃ᶠ n in atTop, ¬ c / 8 ≤ energyForm (T n) (U n) := not_eventually.mp hbad
  choose s hge hu using frequently_atTop.mp hf
  have hst : Tendsto s atTop atTop := tendsto_atTop_mono hge tendsto_id
  obtain ⟨r, J, hJ, hi, hcomp, V, hr, hv, hg⟩ :=
    compact_field (G := fun n => G (s n)) (U := fun n => U (s n)) (fun n => hb (s n))
  let f (n : ℕ) := s (r n)
  have hf' : Tendsto f atTop atTop := hst.comp hr.tendsto_atTop
  have hT : ∀ᶠ n in atTop, T₀ ≤ T (f n) :=
    (ht.comp hf').eventually (eventually_ge_atTop T₀)
  have hg' : GramConverges (G := fun n => G (f n)) (fun n => U (f n)) V := hg
  have he := hg'.energy (T := fun n => T (f n)) hT hc (fun n => hb (f n)) hv
  have hr' := hg'.roots (hn.comp hf')
  have hv0 := hg'.zero (fun n => hz (f n))
  have htrace := hg'.trace (fun n => hs (f n))
  obtain ⟨S, hS, h₂, h₁, hcell⟩ := (hg'.stationary (ho.comp hf')).shifts
  obtain ⟨n, htn, hen⟩ := (hT.and (he.eventually
    (lt_mem_nhds (by linarith : -(c / 8) < 0)))).exists
  have hl := h _ htn S V hS hv0 h₂ h₁ hcell htrace.roots C k hc hv
  exact hu (r n) (show c / 8 ≤ energyForm (T (f n)) (U (f n)) by
    linarith only [hl, hen, congrArg (fun x : ℝ => c * x) hr'])

end FourierGaps
