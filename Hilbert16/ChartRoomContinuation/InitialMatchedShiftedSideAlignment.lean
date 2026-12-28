import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialMatchedFourthPowerBarrier
import Hilbert16.ChartRoomContinuation.InitialOldRoomHeight
import Hilbert16.ChartRoomContinuation.InitialShiftedSideComparison
import Hilbert16.ChartRoomContinuation.SampleLogarithms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # Alignment with an exactly matched original side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Separation (atHeight_mem_band_iff signedPhase signedPhase_lt_pi_div_two)

/-- Matching the chart value at the original side makes the corrected
fourth-power side at least as high when the real correction pays the
original side approximation error.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_oldSide_le_shifted_side
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (sign : Bool) (j : Fin m) {u r shift : ℝ}
    (oldLate : (T.geometry.room sign j).start < u) (late : S.S0 < u)
    (det : D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (weight : S.w = T.geometry.sideWeight) (power : S.K = 4)
    (rate : P.rate j u = T.path.rate j u) (freeLog : P.freeLog = T.path.freeLog)
    (error : T.geometry.error.value u ≤ 1 / 100) (refLarge : 11 ≤ T.path.referenceLog j u)
    (value : let w := atHeight sign u ((T.geometry.room sign j).side u)
      ordinary.value w = T.ordinary.value w)
    (shiftPays : T.geometry.error.value u ≤ shift) (lower : S.lroot sign j 1 u ≤ r)
    (root : ((D sign j).barrier j S.w S.K (atHeight sign u r)).re + shift = 0) :
    (T.geometry.room sign j).side u ≤ r := by
  let G := T.geometry
  let B := G.room sign j
  let s := B.side u
  let w := atHeight sign u s
  have wRe : w.re = u := atHeight_re _ _ _
  obtain ⟨oldLower, oldMiddle, oldUpper⟩ := B.ordered u oldLate
  have collar := B.collar_positive u oldLate
  have sideWidth := B.side_positive u oldLate
  have good := (B.collar_small u oldLate).1
  have sPositive : 0 < s := by dsimp only [s]; linarith only [good, collar, sideWidth, oldMiddle]
  have inside : w ∈ B.domain := (atHeight_mem_band_iff B u s).mpr
    ⟨oldLate, by dsimp only [s]; linarith only [oldLower, oldMiddle, collar, sideWidth],
      by dsimp only [s]; linarith only [oldUpper, sideWidth]⟩
  have sSigned : signedHeight sign w = s := signedHeight_atHeight _ _ _
  have smallError : G.error.value w.re ≤ 1 / 100 := by rwa [wRe]
  have largeReference : 11 ≤ T.path.referenceLog j w.re := by rwa [wRe]
  have gain := (initialMatchedChart_barrier_re_four_gain E T rooms inside
    (by rw [sSigned]; exact sPositive.le) smallError largeReference ordinary value (congrFun freeLog w)).1
  have barrierCompare : ((G.determination sign j).barrier j G.sideWeight G.sidePower w).re ≤
      ((D sign j).barrier j S.w S.K w).re := by
    simpa only [det, weight, power] using gain
  have oldEquation : (G.sideDefining sign j w).re = 0 := G.side_equation sign j u oldLate
  have approximate := (Complex.abs_re_le_norm _).trans (G.side_approximation sign j w inside)
  rw [Complex.sub_re, oldEquation, zero_sub, abs_neg, wRe] at approximate
  have correctedNonnegative : 0 ≤ ((D sign j).barrier j S.w S.K w).re + shift := by
    linarith only [(abs_le.mp approximate).1, barrierCompare, shiftPays]
  have height : |s| ≤ 2 / P.rate j u := by
    have oldHeight := initialOldRoom_height_le_two_div_rate E T rooms inside smallError
    simpa only [wRe, w, abs_atHeight_im, rate] using oldHeight
  have sameLog := chartDetermination_logarithm_eq_at_sample E T rooms inside P ordinary.value
    ordinary.domain ordinary.domain_open ordinary.holomorphic value (congrFun freeLog w) j
  have phase : th (D sign j) sign j u s ≤ Real.pi / 2 := by
    change lateralSign sign * ((D sign j).logarithm j w).im ≤ Real.pi / 2
    rw [det, sameLog]
    exact (signedPhase_lt_pi_div_two G inside le_rfl (error.trans_lt (by norm_num))).le
  change s ≤ r
  by_contra! order
  have anti := initialSetup_barrier_strictAntiOn_above_level_one S sign j late height phase
  have h := anti ⟨lower, order.le⟩ ⟨lower.trans order.le, le_rfl⟩ order
  change ((D sign j).barrier j S.w S.K w).re <
    ((D sign j).barrier j S.w S.K (atHeight sign u r)).re at h
  linarith only [h, correctedNonnegative, root]

#print axioms initialMatchedChart_oldSide_le_shifted_side

end Hilbert16.FramePolynomial.ChartRoomAssembly
