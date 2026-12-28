import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialOldRoomHeight
import Hilbert16.ChartRoomContinuation.InitialOuterEdge
import Hilbert16.ChartRoomContinuation.SampleLogarithms
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerSourceCosines
/-! # The side displacement of a matched chart sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.RetainedContours
open Hilbert16.Separation (signedPhase signedPhase_lt_pi_div_two)

/-- At a matched chart sample, the original room supplies the height and
phase bounds for measuring displacement from the new side by its barrier
deficit. Source `02-flags.tex:602–619,659–697` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_height_lt_side_add_of_barrier
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (error : T.geometry.error.value z.re ≤ 1 / 100)
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z)
    (rate : P.rate j z.re = T.path.rate j z.re)
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (S : Setup H)
    (det : D sign j =
      chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic)
    (late : S.S0 < z.re) {e radius : ℝ}
    (barrier : -e ≤ ((D sign j).barrier j S.w S.K z).re)
    (positive : 0 < radius)
    (budget : e < (9 / 10) * (Real.exp (P.referenceLog j z.re) * P.rate j z.re) * radius) :
    signedHeight sign z < S.side sign j z.re + radius := by
  apply initialSetup_height_lt_side_add_of_barrier S sign j late _ _ _ positive budget
  · rw [signedHeight, abs_mul, abs_lateralSign, one_mul, rate]
    exact initialOldRoom_height_le_two_div_rate E T rooms inside error
  · have inSlice : atHeight sign z.re (signedHeight sign z) ∈ (T.geometry.room sign j).domain := by
      rwa [atHeight_signedHeight]
    have oldPhase := signedPhase_lt_pi_div_two T.geometry inSlice le_rfl (error.trans_lt (by norm_num))
    have sameLog := chartDetermination_logarithm_eq_at_sample E T rooms inside P ordinary.value
      ordinary.domain ordinary.domain_open ordinary.holomorphic value freeLog j
    change lateralSign sign * ((D sign j).logarithm j
      (atHeight sign z.re (signedHeight sign z))).im ≤ Real.pi / 2
    rw [atHeight_signedHeight, det, sameLog]
    simpa only [signedPhase, atHeight_signedHeight] using oldPhase.le
  · rwa [atHeight_signedHeight]

#print axioms initialMatchedChart_height_lt_side_add_of_barrier

end Hilbert16.FramePolynomial.ChartRoomAssembly
