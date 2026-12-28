import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.FrameSamplesWithCoverage
import Hilbert16.ChartRoomContinuation.MixedBoundsFromRuns
import Hilbert16.ChartRoomContinuation.NormalizedOwnerTailContinuation
/-! # The mixed chart-frame arm of chart-room continuation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

/-- The selected chart rooms, reconstructed sample atoms and the exact
growth bounds of the input responses give the continued frame histories.
Source: `03-separation.tex:91–147,1211–1287` and `04-calculus.tex:46–77,223–241,288–310`. -/
theorem frameChartRoomContinuation : FrameChartRoomContinuation := by
  intro a m n k Kr F b model C A word E V P admission copies
  exact frameChartRoomLifts_of_covered_samples interpolatedPathEstimates P (frameSamplesWithCoverage P) admission copies
    (chartFrameGrowthSupply_of_owner_tails P admission copies)

#print axioms frameChartRoomContinuation

end Hilbert16.FramePolynomial.ChartRoomAssembly
