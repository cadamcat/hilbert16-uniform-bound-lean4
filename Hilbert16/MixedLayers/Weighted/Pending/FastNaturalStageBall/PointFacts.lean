import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastLateArgumentMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.RatioMotionNext
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.ShiftedMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioNext
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLowerBall
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Extraction points on the natural ball

On the ball of radius `c₀ δ / (W^{m+1} 2^p)` about a point of bin `p` in the stage-false room of the band after the ratio
node, the extraction points keep the room with a slot margin, the ratio keeps the size `≍ 2^p`, the sector, half the
separation margin and a pole-free detuning disk, and the extracted power bases stay `≤ K W`.
Source: `08-mixed.tex:105–137,646–651,664–670`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


open Lean in
local macro "pfWideHelper% " n:ident : term => do
  let base := Name.mkNum `_private.Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide 0
  pure (mkCIdent (base ++ `Hilbert16.MixedLayers ++ n.getId.eraseMacroScopes))

private theorem pf_ord_sub_le (x x₀ : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  have h := norm_le_pi_norm (x - x₀) (Fin.castAdd k j)
  simpa [complexOrdinaryPart] using h

/-- Separation from the pole lattices of a charge gives the pole margin of the chart. -/
private theorem pf_margin_of_separated (ν : ℝ) {c : ℂ} {δ : ℝ} (hsep : (fastPoleLattices S ν).Separated c δ)
    (μ : MixedFastIndex S) (l : ℤ) (hl : l ≠ 0) (hlM : l.natAbs ≤ fastFiberOrder ν) :
    δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ := by
  obtain ⟨z, hz⟩ := (pfWideHelper% mixedChartImbalance_eq_omega_mul_int) S μ
  have himb : (mixedChartImbalance S μ : ℂ) = ((fastOmega S : ℚ) : ℂ) * (z : ℂ) := by
    rw [hz]; push_cast; ring
  have hpos : 1 ≤ l.natAbs := Int.natAbs_pos.mpr hl
  have key : ∀ q : ℤ, δ ≤ ‖((l.natAbs : ℕ) : ℂ) * c - ((fastOmega S : ℚ) : ℂ) * (q : ℂ)‖ := by
    intro q
    have h := hsep ⟨l.natAbs - 1, by show l.natAbs - 1 < fastFiberOrder ν; omega⟩ q
    simp only [fastPoleLattices] at h
    convert h using 3
    · rw [Nat.cast_sub hpos]; push_cast; ring
    · push_cast; ring
  rcases lt_or_gt_of_ne hl with hneg | hposl
  · have habs : ((l.natAbs : ℕ) : ℂ) = -(l : ℂ) := by
      rw [show ((l.natAbs : ℕ) : ℂ) = ((l.natAbs : ℤ) : ℂ) from (Int.cast_natCast _).symm,
        Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
    have h := key z
    rw [habs] at h
    calc δ ≤ ‖-(l : ℂ) * c - ((fastOmega S : ℚ) : ℂ) * (z : ℂ)‖ := h
      _ = ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ := by
        rw [himb, ← norm_neg]; congr 1; ring
  · have habs : ((l.natAbs : ℕ) : ℂ) = (l : ℂ) := by
      rw [show ((l.natAbs : ℕ) : ℂ) = ((l.natAbs : ℤ) : ℂ) from (Int.cast_natCast _).symm,
        Int.natAbs_of_nonneg hposl.le]
    have h := key (-z)
    rw [habs] at h
    calc δ ≤ ‖(l : ℂ) * c - ((fastOmega S : ℚ) : ℂ) * ((-z : ℤ) : ℂ)‖ := h
      _ = ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * c‖ := by
        rw [himb]; congr 1; push_cast; ring

/- Proof sketch. Write `B := fastBasePres …`, `j := ratioNode + 1`, `X := B.pointAt j x`, `Y := B.pointAt j y`, `C(·)` the
retained ratio, `M := fastFiberOrder ν`, `Dv(·) := fastSlotAt g ·.1 .shift trivial`. Constants: `C₀ κ₄` from
`fastLateArgument_relative_motion`, `C₀' κ₅ ε₁` from `fastRatio_relative_motion_next` (RatioMotionNext.lean), `C₀'' κ₆` from `fastShifted_relative_motion`; `Ĉ := max C₀ (max C₀' C₀'')` (the motion lemmas
hold on the smaller balls of `Ĉ`); `U` the ratio unit bound of `fastRatioUnit_upper_ball` and
`U₀ := 2 · (5/3) U 4` (`fastPole_value_le_bin_scale`: `‖C(X)‖ ≤ (5/3) U 2^{p+2}`); `p₀`: bins with
`2^p < 256·3/(20 U)` contain no point (`256 ≤ ‖C(X)‖` by `norm_ge_of_poleRatioSector`). Choose `c₀ > 0` so small that
for `ε := c₀ δ Ĉ^{m+1} / 2^p` (then `c₀ δ / (W^{m+1} 2^p) = ε / (Ĉ W)^{m+1}` and `ε ≤ c₀ Ĉ^{m+1} 20 U / 768`):
`ε ≤ min 1 ε₁`, `ε κ₄ card ≤ 1/4`, `ε κ₄ card κ.slot ≤ δ / (64 M)`, `ε κ₅ U₀ 2^p ≤ δ / (64 M)` (here `2^p` cancels),
`ε κ₆ card ≤ 1`, and the ball radius `≤ κ.radius / 2`.
(1) Ordinary part: `κ.box_inner` and `‖y - x‖ < κ.radius/2` put `complexOrdinaryPart y` in `ball b κ.radius`; `κ.ball_inside`
(ordinary domain), `κ.ball_cover` (amplitude, state, parameter `< κ`), `fastRatioUnit_lower_ball` with `κ.cutoff_small`
(`4096 ε ≤ unit`).
(2) Slots: early slots of `Y` are `0`; late ones move by `≤ ε κ₄ ∑_late ‖X.1‖ ≤ ε κ₄ card κ.slot ≤ κ.slot / 4`
(`fastLateArgument_relative_motion`, `X` in the room: `‖X.1 t‖ < κ.slot`), so `‖Y.1 t‖ ≤ 5/4 κ.slot`; `Regular Y` and
the bounds `3/5 ≤ C / (unit Z_k) ≤ 5/3` from `fastRatio_norm_bounds_next`.
(3) Ratio: `‖C(Y) - C(X)‖ ≤ ε κ₅ ‖C(X)‖ ≤ δ / (64 M)` and relatively `≤ 1/(64·256)` (`fastRatio_relative_motion_next`).
At `X`: `256 ≤ ‖C(X)‖`, `-‖C(X)‖/4 ≤ Re C(X)` (`quarter_sector_of_poleRatioSector`), `‖C(X)‖ ≥ (3/5) ‖unit‖ |Z_k| ≥
(3/5) 2048 ε 2^{p-2}` (`fastRatio_norm_bounds_next`, the room's unit floor, `binRange`); so at `Y`: `300 ε 2^p ≤ ‖C(Y)‖`,
`240 ≤ ‖C(Y)‖`, `-‖C(Y)‖/3 ≤ Re C(Y)`, `‖C(Y)‖ ≤ U₀ 2^p`.
(4) Margin: `Separated` with multiple `i + 1` and offset `0` gives `δ ≤ ‖imb μ + l C(X)‖` for `0 < |l| ≤ M` (the imbalance
is an integer multiple of `ω`, as `leftCharge_mul_den_eq_int` in FastChargeCutoffTail.lean; take `q := ∓ imb/ω`), hence
`δ / 2 ≤ ‖imb μ + l C(Y)‖`.
(5) Pole-free disk: the room gives `mixedChartPoleFree M C(X) z` for `‖z‖ ≤ 2 ‖Dv(X)‖`, and the margin for `‖z‖ < δ / M`.
For `‖z‖ ≤ ‖Dv(Y)‖ + δ/(32 M)` write `C(Y) - z = C(X) - w`, `‖w‖ ≤ ‖Dv(X)‖ + 3δ/(32M)` (`‖Dv(Y) - Dv(X)‖ ≤ δ/(64M)`, the
shift slot is late); if `‖Dv(X)‖ ≥ 3δ/(32M)` then `‖w‖ ≤ 2 ‖Dv(X)‖`, else `‖w‖ < 6δ/(32M) < δ/M`.
(6) Power bases: `‖B.shifted j t y‖ ≤ ‖B.shifted j t x‖ + ε κ₆ ∑ ‖B.shifted j t' x‖ ≤ (1 + card) W =: K₆ W`
(`fastShifted_relative_motion`). -/
set_option maxHeartbeats 1600000 in
/-- On the natural ball about a point of bin `p` in the stage-false room of the band after the ratio node, the extraction
points satisfy the hypotheses of the stage difference estimates (slot margin, ratio size `≍ 2^p`, sector, half the
separation margin, a pole-free detuning disk) and the extracted power bases are at most `K₆ W`.
Source: `08-mixed.tex:105–137,646–651,664–670`. -/
theorem fastNaturalBall_point_facts {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ (c₀ U₀ K₆ : ℝ), 0 < c₀ ∧ 0 < U₀ ∧ 0 ≤ K₆ ∧ ∀ (p : ℤ) (W δ : ℝ) (x : ComplexSpace (n + k)),
      1 ≤ W → 0 < δ → δ ≤ 1 →
      poleRatioSector (1 / 256) ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) →
      (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) δ →
      complexOrdinaryPart x ∈ κ.box →
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x ∈
        fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p →
      binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
      (∀ l : Fin m, g.ratioNode.val + 1 ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
      (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (g.ratioNode.val + 1) t x‖ ≤ W) →
      ∀ y ∈ Metric.ball x (c₀ * δ / (W ^ (m + 1) * 2 ^ p)),
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y).2 ∈
          (fastChartData A).ordinaryDomain ∧
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y).2 ∈
          Metric.closedBall (fun i => (b i : ℂ)) (3 / 2 * κ.radius) ∧
        2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D)
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y).2‖ ∧
        ‖fastAmplitudes (fastCoefficientPoint (fastChartData A)
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y).2)‖ ≤
          5 / 4 * κ.amplitude ∧
        ‖(fastCoefficientPoint (fastChartData A)
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y).2).2.2.1‖ ≤
          5 / 4 * κ.state ∧
        ‖(fastCoefficientPoint (fastChartData A)
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y).2).2.2.2 -
            complexify S.parameterCenter‖ ≤ 5 / 4 * κ.parameter ∧
        (∀ t, ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y).1 t‖ ≤
          5 / 4 * κ.slot) ∧
        (fastPoleRatio g (fastExtension D)).Regular
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y) ∧
        300 * κ.cutoff * (2 : ℝ) ^ p ≤ ‖(fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y)‖ ∧
        240 ≤ ‖(fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y)‖ ∧
        -‖(fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y)‖ / 3 ≤
          ((fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y)).re ∧
        ‖(fastPoleRatio g (fastExtension D)).value
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y)‖ ≤
          U₀ * 2 ^ p ∧
        (∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ fastFiberOrder ν →
          δ / 2 ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y)‖) ∧
        (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
            (g.ratioNode.val + 1) y).1 .shift trivial‖ + δ / 2 / (16 * (fastFiberOrder ν : ℝ)) →
          mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value
            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) y)) z) ∧
        (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (g.ratioNode.val + 1) t y‖ ≤
          K₆ * W) := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  obtain ⟨C₄, κ₄, hC₄, hκ₄, hlateM⟩ := fastLateArgument_relative_motion g Φ κ ν hν
  obtain ⟨C₅, κ₅, ε₁, hC₅, hκ₅, hε₁, hratioM⟩ := fastRatio_relative_motion_next g Φ κ ν hν
  obtain ⟨C₆, κ₆, hC₆, hκ₆, hshM⟩ := fastShifted_relative_motion g Φ κ ν hν
  set Ĉ : ℝ := max C₄ (max C₅ C₆) with hĈ
  have hĈ4 : C₄ ≤ Ĉ := le_max_left _ _
  have hĈ5 : C₅ ≤ Ĉ := (le_max_left _ _).trans (le_max_right _ _)
  have hĈ6 : C₆ ≤ Ĉ := (le_max_right _ _).trans (le_max_right _ _)
  have hĈ1 : 1 ≤ Ĉ := hC₄.trans hĈ4
  set U : ℝ := g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (3 * κ.backgroundBound) with hU
  have hU0 : 0 < U := mul_pos (div_pos (g.leading_pos 1) (g.leading_pos 0)) (Real.exp_pos _)
  set cd : ℝ := (Fintype.card (FastSlotIndex g) : ℝ) with hcd
  have hcd0 : 0 ≤ cd := Nat.cast_nonneg _
  set Mr : ℝ := (fastFiberOrder ν : ℝ) with hMr
  have hMr1 : 1 ≤ Mr := by
    have : 1 ≤ fastFiberOrder ν := le_max_right _ _
    rw [hMr]; exact_mod_cast this
  have hsl := κ.slot_pos
  have hrad := κ.radius_pos
  have hcut := κ.cutoff_pos
  have t1 : 0 ≤ 4 * κ₄ * cd := by positivity
  have t2 : 0 ≤ 64 * Mr * κ₄ * cd * κ.slot := by positivity
  have t3 : 0 ≤ 64 * κ₅ := by positivity
  have t4 : 0 ≤ 16300 * Mr * κ₅ := by positivity
  have t5 : 0 ≤ κ₆ * cd := by positivity
  have t0 : 0 ≤ ε₁⁻¹ := inv_nonneg.mpr hε₁.le
  set Sg : ℝ := ε₁⁻¹ + 4 * κ₄ * cd + 64 * Mr * κ₄ * cd * κ.slot + 64 * κ₅ + 16300 * Mr * κ₅ + κ₆ * cd
    with hSg
  have hSg0 : 0 ≤ Sg := by rw [hSg]; linarith
  set e : ℝ := 1 / (1 + Sg) with he
  have he0 : 0 < e := by positivity
  have hemul : ∀ T : ℝ, T ≤ Sg → e * T ≤ 1 := fun T hT => by
    rw [he, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; linarith
  have heε₁ : e ≤ ε₁ := by
    have h1 : ε₁⁻¹ ≤ 1 + Sg := by rw [hSg]; linarith
    calc e ≤ 1 / ε₁⁻¹ := one_div_le_one_div_of_le (inv_pos.mpr hε₁) h1
      _ = ε₁ := by rw [one_div, inv_inv]
  have he4 : e * (4 * κ₄ * cd) ≤ 1 := hemul _ (by rw [hSg]; linarith)
  have he64s : e * (64 * Mr * κ₄ * cd * κ.slot) ≤ 1 := hemul _ (by rw [hSg]; linarith)
  have he64 : e * (64 * κ₅) ≤ 1 := hemul _ (by rw [hSg]; linarith)
  have he163 : e * (16300 * Mr * κ₅) ≤ 1 := hemul _ (by rw [hSg]; linarith)
  have he6 : e * (κ₆ * cd) ≤ 1 := hemul _ (by rw [hSg]; linarith)
  set G : ℝ := Ĉ ^ (m + 1) * U with hG
  have hG0 : 0 < G := by positivity
  set c₀ : ℝ := min (38 * e / G) (19 * κ.radius / U) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hc₀G : c₀ * G ≤ 38 * e := by
    have := min_le_left (38 * e / G) (19 * κ.radius / U)
    rw [← hc₀] at this
    calc c₀ * G ≤ 38 * e / G * G := mul_le_mul_of_nonneg_right this hG0.le
      _ = 38 * e := by field_simp
  have hc₀U : c₀ * U ≤ 19 * κ.radius := by
    have := min_le_right (38 * e / G) (19 * κ.radius / U)
    rw [← hc₀] at this
    calc c₀ * U ≤ 19 * κ.radius / U * U := mul_le_mul_of_nonneg_right this hU0.le
      _ = 19 * κ.radius := by field_simp
  refine ⟨c₀, 7 * U, 2, hc₀0, by positivity, by norm_num, ?_⟩
  intro p W δ x hW hδ hδ1 hsec hsep hbox hroom hbin hscale hshift y hy
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  set b' : ComplexSpace n := fun i => (b i : ℂ) with hb'
  set j : ℕ := g.ratioNode.val + 1 with hj
  have hxball : complexOrdinaryPart x ∈ Metric.ball b' κ.radius := (κ.box_sub hbox).2
  have hxinner : complexOrdinaryPart x ∈ Metric.ball b' (κ.radius / 2) := κ.box_inner hbox
  obtain ⟨_hXord, _hXamp, _hXstate, _hXparam, hXslot, _hXunitne, hXfalse, hXunit⟩ := hroom
  obtain ⟨_hXreg, _hXdom, hXpf⟩ := hXfalse rfl
  set X := B.pointAt j x with hX
  set Y := B.pointAt j y with hY
  set Cx := (fastPoleRatio g (fastExtension D)).value X with hCx
  set Cy := (fastPoleRatio g (fastExtension D)).value Y with hCy
  have hXslot2 : ∀ t, ‖X.1 t‖ ≤ 2 * κ.slot := fun t => (hXslot t).le.trans (by linarith)
  have hxcb2 : complexOrdinaryPart x ∈ Metric.closedBall b' (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hxinner)
  have hCx256 : 256 ≤ ‖Cx‖ := norm_ge_of_poleRatioSector hsec
  have hTp : (2 : ℝ) ^ (p + 2) = 4 * 2 ^ p := by
    rw [zpow_add₀ (two_ne_zero), mul_comm]; norm_num
  have hTm : (2 : ℝ) ^ (p - 2) = 2 ^ p / 4 := by
    rw [zpow_sub₀ (two_ne_zero)]; norm_num
  have hT0 : 0 < (2 : ℝ) ^ p := by positivity
  have hCxle : ‖Cx‖ ≤ 20 / 3 * U * 2 ^ p := by
    have := fastPole_value_le_bin_scale g Φ κ ν hν p x hxcb2 hXslot2 hbin
    rw [hTp] at this
    calc ‖Cx‖ ≤ 5 / 3 * U * (4 * 2 ^ p) := this
      _ = 20 / 3 * U * 2 ^ p := by ring
  have hnbX := fastRatio_norm_bounds_next g Φ κ ν hν x hXslot2
  have hZk : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
  have hCxlow : 307 * κ.cutoff * 2 ^ p ≤ ‖Cx‖ := by
    have h1 := hnbX.2.1
    have hu : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ := hXunit
    rw [hTm] at hZk
    calc 307 * κ.cutoff * 2 ^ p = 307 * (κ.cutoff * 2 ^ p) := by ring
      _ ≤ 1536 / 5 * (κ.cutoff * 2 ^ p) := by gcongr; norm_num
      _ = 3 / 5 * (2048 * κ.cutoff) * (2 ^ p / 4) := by ring
      _ ≤ 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
          ‖flagScales (fastExtension D) x g.ratioNode‖ := by gcongr
      _ ≤ ‖Cx‖ := h1
  have hTlow : 38 / U ≤ (2 : ℝ) ^ p := by
    rw [div_le_iff₀ hU0]
    have := hCx256.trans hCxle
    linarith
  have hTinv : ((2 : ℝ) ^ p)⁻¹ ≤ U / 38 := by
    rw [inv_le_comm₀ hT0 (by positivity), inv_div]; exact hTlow
  -- the motion parameter
  set ε : ℝ := c₀ * δ * Ĉ ^ (m + 1) / 2 ^ p with hε
  have hε0 : 0 < ε := by positivity
  have hεT : ε * 2 ^ p = c₀ * δ * Ĉ ^ (m + 1) := by rw [hε]; field_simp
  have hεe : ε ≤ e * δ := by
    calc ε = c₀ * Ĉ ^ (m + 1) * δ * ((2 : ℝ) ^ p)⁻¹ := by rw [hε]; ring
      _ ≤ c₀ * Ĉ ^ (m + 1) * δ * (U / 38) := by gcongr
      _ = c₀ * G * δ / 38 := by rw [hG]; ring
      _ ≤ 38 * e * δ / 38 := by gcongr
      _ = e * δ := by ring
  have heδ : e * δ ≤ e := mul_le_of_le_one_right he0.le hδ1
  have hε1 : ε ≤ 1 := (hεe.trans heδ).trans he1
  have hεε₁ : ε ≤ ε₁ := (hεe.trans heδ).trans heε₁
  have hR : c₀ * δ / (W ^ (m + 1) * 2 ^ p) = ε / (Ĉ * W) ^ (m + 1) := by
    rw [hε, mul_pow]; field_simp
  have hyx : ‖y - x‖ < ε / (Ĉ * W) ^ (m + 1) := by
    rw [← hR, ← dist_eq_norm]; exact Metric.mem_ball.mp hy
  have hRle : ∀ C' : ℝ, 1 ≤ C' → C' ≤ Ĉ → ε / (Ĉ * W) ^ (m + 1) ≤ ε / (C' * W) ^ (m + 1) := by
    intro C' hC'1 hC'
    exact div_le_div_of_nonneg_left hε0.le (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC' hW0.le) _)
  have hRrad : c₀ * δ / (W ^ (m + 1) * 2 ^ p) ≤ κ.radius / 2 := by
    have hW1 : 1 ≤ W ^ (m + 1) := one_le_pow₀ hW
    calc c₀ * δ / (W ^ (m + 1) * 2 ^ p) ≤ c₀ * 1 / (1 * 2 ^ p) := by gcongr
      _ = c₀ * ((2 : ℝ) ^ p)⁻¹ := by ring
      _ ≤ c₀ * (U / 38) := by gcongr
      _ = c₀ * U / 38 := by ring
      _ ≤ 19 * κ.radius / 38 := by gcongr
      _ = κ.radius / 2 := by ring
  -- the ordinary part of `y`
  have hyx' : ‖y - x‖ < κ.radius / 2 := by
    have := Metric.mem_ball.mp hy; rw [dist_eq_norm] at this; linarith
  have hyord : ‖complexOrdinaryPart y - b'‖ < κ.radius := by
    have h1 := pf_ord_sub_le y x
    have h2 : ‖complexOrdinaryPart x - b'‖ < κ.radius / 2 := by
      have := Metric.mem_ball.mp hxinner; rwa [dist_eq_norm] at this
    calc ‖complexOrdinaryPart y - b'‖ ≤ ‖complexOrdinaryPart y - complexOrdinaryPart x‖ +
          ‖complexOrdinaryPart x - b'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < κ.radius / 2 + κ.radius / 2 := by linarith
      _ = κ.radius := by ring
  have hyb : complexOrdinaryPart y ∈ Metric.ball b' κ.radius := by rw [Metric.mem_ball, dist_eq_norm]; exact hyord
  have hyb2 : complexOrdinaryPart y ∈ Metric.ball b' (2 * κ.radius) := Metric.ball_subset_ball (by linarith) hyb
  have hycb : complexOrdinaryPart y ∈ Metric.closedBall b' (3 / 2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hyb)
  have hycb2 : complexOrdinaryPart y ∈ Metric.closedBall b' (2 * κ.radius) :=
    Metric.ball_subset_closedBall hyb2
  have hYord : Y.2 = complexOrdinaryPart y := rfl
  obtain ⟨hcov1, hcov2, hcov3⟩ := κ.ball_cover _ hyb2
  -- late arguments
  have hlate_sum : (∑ t', if B.Early j t' then (0 : ℝ) else ‖B.argument t' x‖) ≤ cd * κ.slot := by
    calc (∑ t', if B.Early j t' then (0 : ℝ) else ‖B.argument t' x‖) ≤ ∑ _t' : Fin B.count, κ.slot := by
          refine Finset.sum_le_sum fun t' _ => ?_
          by_cases ht : B.Early j t'
          · simp only [ht, if_true]; exact hsl.le
          · simp only [ht, if_false]
            have h := hXslot t'
            have hXt : X.1 t' = B.argument t' x := by simp [hX, FlagPresentation.pointAt, ht]
            rw [hXt] at h; exact h.le
      _ = cd * κ.slot := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  have hlate_bd : ∀ t, ¬ B.Early j t → ‖B.argument t y - B.argument t x‖ ≤ ε * κ₄ * (cd * κ.slot) := by
    intro t ht
    have h := hlateM j W ε hW hε0 hε1 x y hxball hscale (lt_of_lt_of_le hyx (hRle C₄ hC₄ hĈ4)) t ht
    exact h.trans (by gcongr)
  have hmot1 : ε * κ₄ * (cd * κ.slot) ≤ κ.slot / 4 := by
    have : ε * (4 * κ₄ * cd) ≤ 1 := (mul_le_mul_of_nonneg_right (hεe.trans heδ) (by positivity)).trans he4
    calc ε * κ₄ * (cd * κ.slot) = ε * (4 * κ₄ * cd) * (κ.slot / 4) := by ring
      _ ≤ 1 * (κ.slot / 4) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = κ.slot / 4 := one_mul _
  have hmot2 : ε * κ₄ * (cd * κ.slot) ≤ δ / (64 * Mr) := by
    rw [le_div_iff₀ (by positivity)]
    calc ε * κ₄ * (cd * κ.slot) * (64 * Mr) = ε * (64 * Mr * κ₄ * cd * κ.slot) := by ring
      _ ≤ e * δ * (64 * Mr * κ₄ * cd * κ.slot) := mul_le_mul_of_nonneg_right hεe (by positivity)
      _ = δ * (e * (64 * Mr * κ₄ * cd * κ.slot)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left he64s hδ.le
      _ = δ := mul_one δ
  have hYX : ∀ t, ‖Y.1 t - X.1 t‖ ≤ ε * κ₄ * (cd * κ.slot) := by
    intro t
    by_cases ht : B.Early j t
    · have h1 : Y.1 t = 0 := by simp [hY, FlagPresentation.pointAt, ht]
      have h2 : X.1 t = 0 := by simp [hX, FlagPresentation.pointAt, ht]
      rw [h1, h2, sub_zero, norm_zero]; positivity
    · have h1 : Y.1 t = B.argument t y := by simp [hY, FlagPresentation.pointAt, ht]
      have h2 : X.1 t = B.argument t x := by simp [hX, FlagPresentation.pointAt, ht]
      rw [h1, h2]; exact hlate_bd t ht
  have hYslot : ∀ t, ‖Y.1 t‖ ≤ 5 / 4 * κ.slot := by
    intro t
    have h1 := norm_le_norm_add_norm_sub' (Y.1 t) (X.1 t)
    have h2 := hYX t
    have h3 := (hXslot t).le
    linarith
  have hYslot2 : ∀ t, ‖Y.1 t‖ ≤ 2 * κ.slot := fun t => (hYslot t).trans (by linarith)
  have hnbY := fastRatio_norm_bounds_next g Φ κ ν hν y hYslot2
  -- the ratio
  have hΔC : ‖Cy - Cx‖ ≤ ε * κ₅ * ‖Cx‖ :=
    hratioM W ε hW hε0 hεε₁ x y hbox hscale (fun t => (hXslot t).le)
      (lt_of_lt_of_le hyx (hRle C₅ hC₅ hĈ5))
  have hη : ε * κ₅ ≤ 1 / 64 := by
    have : ε * (64 * κ₅) ≤ 1 := (mul_le_mul_of_nonneg_right (hεe.trans heδ) (by positivity)).trans he64
    linarith
  have hΔC1 : ‖Cy - Cx‖ ≤ ‖Cx‖ / 64 := by
    refine hΔC.trans ?_
    calc ε * κ₅ * ‖Cx‖ ≤ 1 / 64 * ‖Cx‖ := mul_le_mul_of_nonneg_right hη (norm_nonneg _)
      _ = ‖Cx‖ / 64 := by ring
  have hΔC2 : ‖Cy - Cx‖ ≤ δ / (64 * Mr) := by
    refine hΔC.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 : ε * κ₅ * ‖Cx‖ ≤ ε * κ₅ * (20 / 3 * U * 2 ^ p) := by gcongr
    have h2 : ε * κ₅ * (20 / 3 * U * 2 ^ p) = 20 / 3 * κ₅ * (c₀ * G) * δ := by
      rw [show ε * κ₅ * (20 / 3 * U * 2 ^ p) = 20 / 3 * κ₅ * U * (ε * 2 ^ p) by ring, hεT, hG]; ring
    have h3 : 20 / 3 * κ₅ * (c₀ * G) * δ ≤ 20 / 3 * κ₅ * (38 * e) * δ := by gcongr
    have h4 : 20 / 3 * κ₅ * (38 * e) * δ * (64 * Mr) ≤ δ := by
      have h5 : e * (16300 * Mr * κ₅) * δ ≤ δ := mul_le_of_le_one_left hδ.le he163
      have h6 : 0 ≤ e * Mr * κ₅ * δ := by positivity
      linarith
    have hX : ε * κ₅ * ‖Cx‖ ≤ 20 / 3 * κ₅ * (38 * e) * δ := by linarith
    calc ε * κ₅ * ‖Cx‖ * (64 * Mr) ≤ 20 / 3 * κ₅ * (38 * e) * δ * (64 * Mr) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ ≤ δ := h4
  have hCy_lo : 63 / 64 * ‖Cx‖ ≤ ‖Cy‖ := by
    have := norm_sub_norm_le Cx Cy
    rw [norm_sub_rev] at this
    linarith
  have hCy_hi : ‖Cy‖ ≤ 65 / 64 * ‖Cx‖ := by
    have := norm_le_norm_add_norm_sub' Cy Cx
    linarith
  -- the margin at `x`
  have hmarX : ∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ fastFiberOrder ν →
      δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * Cx‖ :=
    fun μ l hl hlM => pf_margin_of_separated ν hsep μ l hl hlM
  -- the damping argument moves by little
  have hDv : ‖fastSlotAt g Y.1 .shift trivial - fastSlotAt g X.1 .shift trivial‖ ≤ δ / (64 * Mr) :=
    (hYX _).trans hmot2
  refine ⟨?_, hycb, ?_, ?_, ?_, ?_, hYslot, hnbY.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact κ.ball_inside (Metric.ball_subset_ball (by linarith) hyb)
  · have h1 := fastRatioUnit_lower_ball g Φ κ (complexOrdinaryPart y) hycb
    have h2 := κ.cutoff_small
    show 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart y)‖
    linarith
  · exact hcov1.le.trans (by linarith [κ.amplitude_pos])
  · exact hcov2.le.trans (by linarith [κ.state_pos])
  · exact hcov3.le.trans (by linarith [κ.parameter_pos])
  · have := mul_pos hcut hT0; linarith
  · linarith
  · have hre := quarter_sector_of_poleRatioSector hsec
    have h1 : Cx.re - ‖Cy - Cx‖ ≤ Cy.re := by
      have := Complex.abs_re_le_norm (Cy - Cx)
      rw [Complex.sub_re] at this
      have := neg_abs_le (Cy.re - Cx.re)
      linarith
    linarith
  · calc ‖Cy‖ ≤ 65 / 64 * ‖Cx‖ := hCy_hi
      _ ≤ 65 / 64 * (20 / 3 * U * 2 ^ p) := by gcongr
      _ ≤ 7 * U * 2 ^ p := by have := mul_pos hU0 hT0; linarith
  · intro μ l hl hlM
    have h1 := hmarX μ l hl hlM
    have hl' : ‖(l : ℂ)‖ ≤ Mr := by
      rw [Complex.norm_intCast]
      have : ((l.natAbs : ℕ) : ℝ) ≤ Mr := by rw [hMr]; exact_mod_cast hlM
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    have h2 : ‖(l : ℂ) * (Cy - Cx)‖ ≤ δ / 64 := by
      rw [norm_mul]
      calc ‖(l : ℂ)‖ * ‖Cy - Cx‖ ≤ Mr * (δ / (64 * Mr)) := mul_le_mul hl' hΔC2 (norm_nonneg _) (by linarith)
        _ = δ / 64 := by field_simp
    have h3 : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * Cy =
        ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * Cx) + (l : ℂ) * (Cy - Cx) := by ring
    rw [h3]
    have := norm_sub_norm_le ((mixedChartImbalance S μ : ℂ) + (l : ℂ) * Cx) (-((l : ℂ) * (Cy - Cx)))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  · intro z hz μ l hl hlM hzero
    set w : ℂ := z + (Cx - Cy) with hw
    have hl' : ‖(l : ℂ)‖ ≤ Mr := by
      rw [Complex.norm_intCast]
      have : ((l.natAbs : ℕ) : ℝ) ≤ Mr := by rw [hMr]; exact_mod_cast hlM
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    have hwle : ‖w‖ ≤ ‖fastSlotAt g X.1 .shift trivial‖ + δ / (16 * Mr) := by
      have h1 : ‖fastSlotAt g Y.1 .shift trivial‖ ≤ ‖fastSlotAt g X.1 .shift trivial‖ + δ / (64 * Mr) := by
        have := norm_le_norm_add_norm_sub' (fastSlotAt g Y.1 .shift trivial) (fastSlotAt g X.1 .shift trivial)
        linarith
      have h2 : ‖Cx - Cy‖ ≤ δ / (64 * Mr) := by rw [norm_sub_rev]; exact hΔC2
      have h3 : ‖w‖ ≤ ‖z‖ + ‖Cx - Cy‖ := norm_add_le _ _
      have h4 : δ / 2 / (16 * Mr) = δ / (32 * Mr) := by field_simp; ring
      have h5 : δ / (64 * Mr) + δ / (32 * Mr) + δ / (64 * Mr) = δ / (16 * Mr) := by field_simp; ring
      rw [h4] at hz
      linarith
    have heq : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (Cx - w) = 0 := by
      rw [show Cx - w = Cy - z by rw [hw]; ring]; exact hzero
    by_cases hD : δ / (16 * Mr) ≤ ‖fastSlotAt g X.1 .shift trivial‖
    · exact hXpf w (by linarith) μ l hl hlM heq
    · push_neg at hD
      have hw8 : ‖w‖ < δ / (8 * Mr) := by
        have : δ / (16 * Mr) + δ / (16 * Mr) = δ / (8 * Mr) := by field_simp; ring
        linarith
      have h1 := hmarX μ l hl hlM
      have h2 : ‖(l : ℂ) * w‖ ≤ δ / 8 := by
        rw [norm_mul]
        calc ‖(l : ℂ)‖ * ‖w‖ ≤ Mr * (δ / (8 * Mr)) := mul_le_mul hl' hw8.le (norm_nonneg _) (by linarith)
          _ = δ / 8 := by field_simp
      have h3 : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * Cx = (l : ℂ) * w := by
        linear_combination heq
      rw [h3] at h1
      linarith
  · intro t
    have h := hshM j W ε hW hε0 hε1 x y hxball hscale (lt_of_lt_of_le hyx (hRle C₆ hC₆ hĈ6)) t
    have hsum : (∑ t', ‖B.shifted j t' x‖) ≤ cd * W := by
      calc (∑ t', ‖B.shifted j t' x‖) ≤ ∑ _t' : Fin B.count, W := Finset.sum_le_sum fun t' _ => hshift t'
        _ = cd * W := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
    have h1 : ε * κ₆ * (∑ t', ‖B.shifted j t' x‖) ≤ W := by
      have : ε * (κ₆ * cd) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hεe.trans heδ) (by positivity)).trans he6
      calc ε * κ₆ * (∑ t', ‖B.shifted j t' x‖) ≤ ε * κ₆ * (cd * W) := by gcongr
        _ = ε * (κ₆ * cd) * W := by ring
        _ ≤ 1 * W := by gcongr
        _ = W := one_mul W
    have h2 := norm_le_norm_add_norm_sub' (B.shifted j t y) (B.shifted j t x)
    have h3 := hshift t
    linarith

end Hilbert16.MixedLayers
