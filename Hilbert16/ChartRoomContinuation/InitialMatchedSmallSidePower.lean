import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialFourthPowerDeficitBudget
import Hilbert16.ChartRoomContinuation.InitialMatchedFourthPowerBarrier
import Hilbert16.ChartRoomContinuation.InitialOldNormalizedDeficit
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
/-! # The common barrier at samples above a smaller-power side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply

/-- At an above-side sample in a room with side power at most three,
the increase from using power four pays the entire old barrier deficit
once the reference logarithm satisfies the stated bounds.
Source `02-flags.tex:602–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialMatchedChart_aboveSide_four_barrier_nonnegative
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (rooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (inside : z ∈ (T.geometry.room sign j).domain)
    (above : (T.geometry.room sign j).side z.re ≤ signedHeight sign z)
    (error : T.geometry.error.value z.re ≤ 1 / 100) (refLarge : 11 ≤ T.path.referenceLog j z.re)
    (referenceOrder : ∀ i, j ≤ i → T.path.referenceLog i z.re ≤ T.path.referenceLog j z.re)
    (smallPower : T.geometry.sidePower ≤ 3)
    (separation : 32 * (4 * (3 + T.geometry.sideWeight * (m : ℝ))) ≤ 1 + T.path.referenceLog j z.re)
    (exponential : 32 * (1 + T.path.referenceLog j z.re) ^ 4 ≤ Real.exp (T.path.referenceLog j z.re))
    {P : FreePath F} {M : ℕ} (ordinary : OrdinaryTest n b M)
    (value : ordinary.value z = T.ordinary.value z) (freeLog : P.freeLog z = T.path.freeLog z) :
    0 ≤ ((chartDetermination E P ordinary.value ordinary.domain ordinary.domain_open ordinary.holomorphic).barrier
      j T.geometry.sideWeight 4 z).re := by
  have height : 0 ≤ signedHeight sign z := by
    let B := T.geometry.room sign j
    have good := (B.collar_small z.re inside.1).1
    have collar := B.collar_positive z.re inside.1
    have width := B.side_positive z.re inside.1
    have ordered := (B.ordered z.re inside.1).2.1
    change B.side z.re ≤ signedHeight sign z at above
    linarith only [good, collar, width, ordered, above]
  have normalized := initialOldRoom_barrier_re_ge_normalized_deficit E T rooms inside above error
    (by linarith only [refLarge]) referenceOrder
  have gain := (initialMatchedChart_barrier_re_four_gain E T rooms inside height error refLarge
    ordinary value freeLog).2 smallPower
  have paid := initialAboveSide_deficit_le_fourth_power_gain
    (by linarith only [refLarge] : 1 ≤ T.path.referenceLog j z.re)
    smallPower rooms.2.2.1 (error.trans (by norm_num)) separation exponential
  dsimp only at gain normalized
  linarith only [normalized, gain, paid]

#print axioms initialMatchedChart_aboveSide_four_barrier_nonnegative

end Hilbert16.FramePolynomial.ChartRoomAssembly
