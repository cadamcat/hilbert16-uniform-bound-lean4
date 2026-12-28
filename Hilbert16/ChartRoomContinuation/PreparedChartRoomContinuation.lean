import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.FrameContinuation
import Hilbert16.ChartRoomContinuation.InitialChartContinuationFromAdmissibleBands
import Hilbert16.ChartRoomContinuation.PreparedCohortRecipeContinuation
import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
/-! # Chart-room continuation for the prepared chart constructions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

/-- The selected initial chart, frame, and prepared cohort polynomial each
continue their local samples with the actual registered histories.
Source: `03-separation.tex:91–112,142–147,1211–1287`, `04-calculus.tex:95–109,223–241,245–346,663–817`. -/
theorem chartRoom_continuation_prepared : ChartRoomContinuation :=
  chartRoomContinuation_of_preparedRecipes initialChartRoomLifts_from_admissible_bands frameChartRoomContinuation

#print axioms chartRoom_continuation_prepared

end Hilbert16.FramePolynomial.ChartRoomAssembly
