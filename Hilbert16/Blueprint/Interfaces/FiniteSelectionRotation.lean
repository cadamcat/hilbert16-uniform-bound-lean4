import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Rotation.FiniteSelectionRotation
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum

/-!
# `finite_selection_rotation`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- A common small rotation realizes at least the total size of any finite
selection by hyperbolic orbits inside the square. The count is over the union
of neighborhoods. Source: 11-counting.tex:938–998. -/
theorem finite_selection_rotation : FiniteSelectionRotation := @_root_.Hilbert16.Blueprint.Packages.finite_selection_rotation_proof
