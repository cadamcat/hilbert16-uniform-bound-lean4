import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMarginPowerFactor
import Hilbert16.ChartRoomContinuation.SampleLogarithms
import Hilbert16.FlagContours.Trig
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # The common fourth-power barrier at a matched chart sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.RetainedContours (atHeight_signedHeight)
open Hilbert16.Separation (signedPhase signedPhase_lt_pi_div_two signedPhase_nonnegative)

/-- At a positive-height matched sample, using side power four increases
the real barrier. When the original power is at most three the increase
absorbs a fixed fraction of its polynomial margin.
Source `02-flags.tex:602–619,636–697` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_barrier_re_four_gain
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (height : 0 ≤ signedHeight sign z) (error : T.geometry.error.value z.re ≤ 1 / 100)
    (reference : 11 ≤ T.path.referenceLog j z.re)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z) :
    let G := T.geometry
    let f := T.path.referenceLog j z.re
    let old := ((G.determination sign j).barrier j G.sideWeight G.sidePower z).re
    let D := chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
    let new := (D.barrier j G.sideWeight 4 z).re
    old ≤ new ∧ (G.sidePower ≤ 3 → old + Real.exp f / (16 * (1 + f) ^ (G.sidePower + 1)) ≤ new) := by
  let G := T.geometry
  let f := T.path.referenceLog j z.re
  let L := (G.determination sign j).logarithm j z
  let D := chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic
  let old := ((G.determination sign j).barrier j G.sideWeight G.sidePower z).re
  let new := (D.barrier j G.sideWeight 4 z).re
  let oldMargin := (Complex.exp L / Complex.exp ((G.sidePower : ℂ) * Complex.log L)).re
  let newMargin := (Complex.exp L / Complex.exp ((4 : ℂ) * Complex.log L)).re
  have realError : |L.re - f| ≤ G.error.value z.re := G.angular_real sign j j z le_rfl inside
  have logLarge : 10 ≤ L.re := by linarith only [reference, error, (abs_le.mp realError).1]
  have inSlice : atHeight sign z.re (signedHeight sign z) ∈ (G.room sign j).domain := by
    rwa [atHeight_signedHeight]
  have phaseLower := signedPhase_nonnegative G inSlice le_rfl height (error.trans (by norm_num))
  have phaseUpper := signedPhase_lt_pi_div_two G inSlice le_rfl (error.trans_lt (by norm_num))
  simp only [signedPhase, atHeight_signedHeight] at phaseLower phaseUpper
  change 0 ≤ lateralSign sign * L.im at phaseLower
  change lateralSign sign * L.im < Real.pi / 2 at phaseUpper
  have phase : |L.im| ≤ Real.pi / 2 := by
    have same : |lateralSign sign * L.im| = |L.im| := by
      cases sign <;> simp [lateralSign]
    rw [← same, abs_of_nonneg phaseLower]
    exact phaseUpper.le
  have gain := initialMargin_four_re_gain logLarge phase G.sidePower_lower G.sidePower_upper
  have logarithm (i : Fin m) : D.logarithm i z = (G.determination sign j).logarithm i z :=
    chartDetermination_logarithm_eq_at_sample E T rooms inside P ordinary.value ordinary.domain
      ordinary.domain_open ordinary.holomorphic value freeLog i
  have formula : new = old + oldMargin - newMargin := by
    simp only [new, old, oldMargin, newMargin, L, BandDetermination.barrier,
      BandDetermination.scale, logarithm, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_ofNat]
    ring
  change old ≤ new ∧ (G.sidePower ≤ 3 → _)
  refine ⟨?_, fun small => ?_⟩
  · have compare : newMargin ≤ oldMargin := gain.1
    linarith only [formula, compare]
  · have compare : newMargin ≤ oldMargin / 2 := gain.2 small
    have expHalf : Real.exp f / 2 ≤ Real.exp L.re := by
      have lower : f - 1 / 100 ≤ L.re := by linarith only [error, (abs_le.mp realError).1]
      have smallExp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(1 / 100 : ℝ))]
      calc
        _ = Real.exp f * (1 / 2) := by ring
        _ ≤ Real.exp f * Real.exp (-(1 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left smallExp (Real.exp_pos f).le
        _ = Real.exp (f - 1 / 100) := by rw [sub_eq_add_neg, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr lower
    have powerPositive : 0 ≤ G.sidePower + 1 := by linarith only [G.sidePower_lower]
    have logH : L.re ≤ 1 + f := by linarith only [error, (abs_le.mp realError).2]
    have logPos : 0 < L.re := by linarith only [logLarge]
    have denom := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow logPos.le logH powerPositive)
      (by norm_num : (0 : ℝ) ≤ 4)
    have marginLower : Real.exp f / (8 * (1 + f) ^ (G.sidePower + 1)) ≤ oldMargin := by
      calc
        _ = (Real.exp f / 2) / (4 * (1 + f) ^ (G.sidePower + 1)) := by rw [div_div]; ring
        _ ≤ Real.exp L.re / (4 * (1 + f) ^ (G.sidePower + 1)) :=
          div_le_div_of_nonneg_right expHalf (by positivity)
        _ ≤ Real.exp L.re / (4 * L.re ^ (G.sidePower + 1)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) denom
        _ ≤ _ := Hilbert16.FlagContours.margin_re_lower logLarge phase G.sidePower_lower G.sidePower_upper
    have marginHalf : Real.exp f / (16 * (1 + f) ^ (G.sidePower + 1)) ≤ oldMargin / 2 := by
      rw [show (16 : ℝ) * (1 + f) ^ (G.sidePower + 1) =
        (8 * (1 + f) ^ (G.sidePower + 1)) * 2 by ring, ← div_div]
      exact div_le_div_of_nonneg_right marginLower (by norm_num)
    linarith only [marginHalf, compare, formula]

#print axioms initialMatchedChart_barrier_re_four_gain

end Hilbert16.FramePolynomial.ChartRoomAssembly
