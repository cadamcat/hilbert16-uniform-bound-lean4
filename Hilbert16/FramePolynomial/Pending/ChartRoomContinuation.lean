import Hilbert16.ChartRoomContinuation.PreparedChartRoomContinuation
import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
/-! # Chart-room continuation -/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial

/-- Finite-order interpolation in the chart rooms gives complete paths
on the initial chart, the chart frame and the polynomial of its atoms.
Each input and output family has a common side and a common vector of join angles.
The angles at retained joins agree across the lift. The continued
determinations agree locally at the complex sample.
Source: `03-separation.tex:39–43,141–147`, `04-calculus.tex:46–77,223–241,663–673,695–794`. -/
theorem chartRoom_continuation : ChartRoomContinuation :=
  ChartRoomAssembly.chartRoom_continuation_prepared

#print axioms chartRoom_continuation

end Hilbert16.FramePolynomial
