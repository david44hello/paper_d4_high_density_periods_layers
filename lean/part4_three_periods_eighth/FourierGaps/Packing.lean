-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FourierGaps.Collar
public import FourierGaps.PackingScales
public import FourierGaps.PackedRows
public import FourierGaps.VanishingCollar

/-!
# Periodizing an improvement at fixed parameter
Version 1.00. The finite motifs contain all occurrences in the selected balls.
The padded boxes form one long rectangular period of exact half-density.
-/

@[expose] public section
noncomputable section
namespace FourierGaps
open D4GaussianOptimality MeasureTheory Filter Real
open scoped Topology Classical

/-- Choose arbitrarily large low-energy windows and a compatible rectangular row.
The padding is wide enough that even the total population times one tail tends to zero. -/
theorem select_row {X : Config} {a B R ε C : ℝ}
    (hd : X.HalfDensity) (ha : 0 < a) (hR : 0 < R) (hε : 0 < ε) (hC : 0 < C)
    (hw : ∃ᶠ r : ℝ in atTop, X.finiteEnergy a r < B) :
    ∃ D : Row, 0 < (X.window D.r).card ∧
      (D.boxes.card : ℝ) * D.t ^ 4 = 2 * (X.window D.r).card ∧
      |D.d - 1| ≤ ε ∧ R ≤ D.g ∧ 2 * R < D.A ∧
      1 - (D.core.card : ℝ) * (D.A - 2 * R) ^ 4 / (D.boxes.card * D.t ^ 4) ≤ ε ∧
      max 1 (D.d ^ 4)⁻¹ * (X.finiteEnergy a D.r + 1) +
        ((X.window D.r).card : ℝ) * (C * exp (-a * D.g ^ 2 / 2)) ≤ B + 1 + ε := by
  have hrw (n : ℕ) : ∃ r : ℝ, (n : ℝ) ^ 4 ≤ r ∧ X.finiteEnergy a r < B :=
    frequently_atTop.mp hw _
  choose r hr hwin using hrw
  have hr' : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have hV := grid_ball_pos 1 one_pos
  have hn := hd.ball_count.comp hr'
  have hsc := packing_scales (fun n => ((X.window (r n)).card : ℝ))
    (fun n => ((grid ((n : ℝ) + 2)).card : ℝ))
    (fun n => ((grid ((n : ℝ) + -2)).card : ℝ)) r
    (volume.real (Metric.ball (0 : E4) 1)) R B ε hV hR hε hr hn (grid_count 2) (grid_count (-2))
  have htail := ((hd.packing_tail ha C).comp hr').eventually (gt_mem_nhds (half_pos hε))
  have hcount := hn.eventually (lt_mem_nhds (half_pos hV))
  obtain ⟨n, ⟨t, g, d, ht, hg, hd', hde, hgr, hwide, hwidth, hvol, hexc, hcost⟩,
      hc, hnpos, hrp, hR2, ht'⟩ :=
    (hsc.and (hcount.and ((eventually_gt_atTop (0 : ℕ)).and
      ((hr'.eventually (eventually_gt_atTop (0 : ℝ))).and
        ((hr'.eventually (eventually_ge_atTop (R ^ 2))).and htail))))).exists
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hnpos
  let D : Row := ⟨n, r n, t, g, d, hnr, hrp, ht, hg, hd', hwidth⟩
  have hN : 0 < ((X.window (r n)).card : ℝ) :=
    by simpa using (lt_div_iff₀ (pow_pos hrp 4)).mp hc
  have hgR : R ≤ g := by nlinarith
  refine ⟨D, by change 0 < (X.window (r n)).card; exact_mod_cast hN, hvol,
    hde, hgR, hwide, hexc, ?_⟩
  have hfirst := (mul_le_mul_of_nonneg_left (add_le_add_left (hwin n).le 1)
    (le_trans zero_le_one (le_max_left (1 : ℝ) (d ^ 4)⁻¹))).trans hcost
  have hsecond : ((X.window (r n)).card : ℝ) * (C * exp (-a * g ^ 2 / 2)) ≤ ε / 2 := by
    refine le_trans ?_ (le_of_lt ht')
    apply mul_le_mul_of_nonneg_left _ hN.le
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hgr ha.le]
  exact (add_le_add hfirst hsecond).trans (le_of_eq (by ring))

/-- A finite-ball improvement can be periodized with arbitrarily small losses in
energy, dilation and the fraction of translations excluded from a local copy. -/
theorem packing : Packing := by
  intro X a B hd _ ha hw R ε hR hε
  obtain ⟨C, hC, hbound⟩ := packed_rows a ha
  obtain ⟨D, hn, hvol, hdil, hg, hwide, hexc, hcost⟩ :=
    select_row hd ha hR hε hC hw
  obtain ⟨Y, P, e, hy, hp⟩ := D.realize X hn hvol
  obtain ⟨q, hq, hi, he, hc⟩ := hp.exceptional hR hg hwide
  refine ⟨Y, P, q, D.d, hy, ?_, D.hd, hdil, hq, hi, he.trans_le hexc, hc⟩
  have hb := (hbound X Y P D.r D.d D.g D.L e hn D.hd D.hg.le hp.basis
    D.one_le_L hp.bounds hp.pairs).trans hcost
  linarith

end FourierGaps
