import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.SetCells.Packages

/-!
# `analytic_cell_refinement`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Compatible analytic cylindrical pieces with sign refinements.
Source: 09-subdivision.tex:50–67. -/
theorem analytic_cell_refinement : Preparation.AnalyticCellRefinement := @_root_.Hilbert16.Blueprint.Packages.analytic_cell_refinement_proof
