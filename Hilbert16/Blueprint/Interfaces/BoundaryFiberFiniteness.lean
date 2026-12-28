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
# `boundary_fiber_finiteness`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- A uniform finite number of points and regular analytic boundary arcs in
every planar parameter fiber. Source: 09-subdivision.tex:670–681. -/
theorem boundary_fiber_finiteness : Preparation.UniformBoundaryFiberFiniteness := @_root_.Hilbert16.Blueprint.Packages.boundary_fiber_finiteness_proof
