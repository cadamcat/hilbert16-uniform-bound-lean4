import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Scaling.FiniteSelection
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum

/-!
# `finite_selection_scaling`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Affine spatial scaling of an arbitrary finite selection preserves degree,
isolation, and distinctness, and puts the images strictly inside the square.
Source: 09-subdivision.tex:3–10; 11-counting.tex:1017–1025. -/
theorem finite_selection_scaling : FiniteSelectionScaling := @_root_.Hilbert16.Blueprint.Packages.finite_selection_scaling_proof
