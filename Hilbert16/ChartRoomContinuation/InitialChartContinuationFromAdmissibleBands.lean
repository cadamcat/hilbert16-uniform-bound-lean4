import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.ChartRoomContinuation.InitialSamplesFromAdmissibleBands
import Hilbert16.ChartRoomContinuation.MixedBoundsFromRuns
import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
/-! # Initial chart-room lifts from admissible bands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- The selected samples and the saturated reference flag give the initial
chart-room lifts, with the selected tests registered on their actual paths.
Source: `03-separation.tex:91–112,142–147,1211–1287` and `04-calculus.tex:663–817`. -/
theorem initialChartRoomLifts_from_admissible_bands
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C) :
    InitialChartRoomLifts C hm E :=
  initialChartRoomLifts_of_selection C hm E
    (fun B i rooms I => chartRetainedTestRoom_of_estimates B i rooms I
      (interpolatedPathEstimates_of_saturated E B i I C.flag_saturated))
    (initialSamples_from_admissible_bands C hm E)

#print axioms initialChartRoomLifts_from_admissible_bands

end Hilbert16.FramePolynomial.ChartRoomAssembly
