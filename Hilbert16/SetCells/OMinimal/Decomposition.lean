import Hilbert16.Preparation.SetCellConsequences
import Hilbert16.Preparation.SetCellRefinement
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.Assembly
import Hilbert16.SetCells.OMinimal.Finiteness
import Hilbert16.SetCells.OMinimal.Statements
/-!
# Analytic cell decomposition from o-minimality and generic analyticity

If every definable subset of the line has finite frontier and every
definable function on an open definable set is analytic off a definable
set with empty interior, then finitely many definable sets admit a
compatible analytic cylindrical cell decomposition in every dimension, and
finitely many definable functions can be made analytic, with constant
signs, on its cells.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation

/-- Compatible analytic cylindrical decomposition of finitely many definable sets. -/
theorem compatibleAnalyticCellDecomposition_of_oMinimal (hO : OMinimalLine)
    (hΩ : GenericAnalyticity) : CompatibleAnalyticCellDecomposition :=
  compatibleAnalyticCellDecomposition_of_finiteness hO hΩ
    (fun _ hP => finiteFiberBound_of_refinement hP)

/-- Analytic refinement of finitely many definable sets and functions. -/
theorem analyticCellRefinement_of_oMinimal (hO : OMinimalLine) (hΩ : GenericAnalyticity) :
    AnalyticCellRefinement :=
  analyticCellRefinement_of_compatibleAnalyticCellDecomposition
    (compatibleAnalyticCellDecomposition_of_oMinimal hO hΩ)

/-- Uniform finiteness of boundary-fiber pieces. -/
theorem uniformBoundaryFiberFiniteness_of_oMinimal (hO : OMinimalLine)
    (hΩ : GenericAnalyticity) : UniformBoundaryFiberFiniteness :=
  (compatibleAnalyticCellDecomposition_of_oMinimal hO hΩ).uniformBoundaryFiberFiniteness

end Hilbert16.SetCells.OMinimal
