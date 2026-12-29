import Hilbert16.Preparation.BoundaryFiberFiniteness
import Hilbert16.Preparation.SetCellRefinement
/-!
# Equivalent cell decomposition requirements

Compatible analytic decomposition of definable sets is equivalent to
analytic refinement of finite definable function families. It also
supplies uniform finiteness of the required boundary-fiber pieces.
-/

namespace Hilbert16.Preparation

/-- Compatible analytic decomposition of sets implies uniform finiteness
of the required point and regular-arc boundary pieces. -/
theorem CompatibleAnalyticCellDecomposition.uniformBoundaryFiberFiniteness
    (h : CompatibleAnalyticCellDecomposition) : UniformBoundaryFiberFiniteness :=
  uniformBoundaryFiberFiniteness_of_analyticCellRefinement
    (analyticCellRefinement_of_compatibleAnalyticCellDecomposition h)

end Hilbert16.Preparation
