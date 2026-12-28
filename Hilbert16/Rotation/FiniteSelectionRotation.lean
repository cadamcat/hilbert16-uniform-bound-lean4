import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Rotation.LocalRealization
import Hilbert16.Rotation.Reduction
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-! # Finite selection of hyperbolic cycles by constant rotation -/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- A common small nonzero constant rotation realizes at least the size of any finite selection
of isolated periodic orbits by hyperbolic orbits inside the square. -/
theorem finite_selection_rotation_proof : FiniteSelectionRotation :=
  Hilbert16.Rotation.finite_selection_rotation_of_local_realization
    Hilbert16.Rotation.local_return_realization

end Hilbert16.Blueprint.Packages
