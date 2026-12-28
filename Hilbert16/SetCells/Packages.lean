import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.SetCells.OMinimal.Decomposition
import Hilbert16.SetCells.Reduced.Corollaries
import Hilbert16.SetCells.Reduced.Generic
/-!
# Analytic cell refinement and boundary-fiber finiteness

Both requirements follow from compatible analytic cylindrical cell
decomposition of globally subanalytic sets. That decomposition is proved by
induction on the dimension from two facts about restricted analytic
functions: every definable subset of the line has finite frontier, and a
definable function on an open set is analytic off a definable set with empty
interior. Both facts come from the reduced functions of Lion and Rolin.
-/

namespace Hilbert16.Blueprint.Packages

open Hilbert16.SetCells

/-- Compatible analytic cylindrical pieces with sign refinements.
Source: 09-subdivision.tex:50–67. -/
theorem analytic_cell_refinement_proof : Preparation.AnalyticCellRefinement :=
  OMinimal.analyticCellRefinement_of_oMinimal Reduced.oMinimalLine_of_reduced
    Reduced.genericAnalyticity_of_reduced

/-- A uniform finite number of points and regular analytic boundary arcs in
every planar parameter fiber. Source: 09-subdivision.tex:57–67, 670–681. -/
theorem boundary_fiber_finiteness_proof : Preparation.UniformBoundaryFiberFiniteness :=
  OMinimal.uniformBoundaryFiberFiniteness_of_oMinimal Reduced.oMinimalLine_of_reduced
    Reduced.genericAnalyticity_of_reduced

#print axioms Hilbert16.Blueprint.Packages.analytic_cell_refinement_proof

#print axioms Hilbert16.Blueprint.Packages.boundary_fiber_finiteness_proof

end Hilbert16.Blueprint.Packages
