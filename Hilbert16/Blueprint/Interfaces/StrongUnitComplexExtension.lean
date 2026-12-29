import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Preparation.Isolation
import Hilbert16.Blueprint.Kernels
import Hilbert16.ComplexExtension.StrongUnit

/-!
# `strong_unit_complex_extension`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Positive analytic strong units extend holomorphically and without zeros
around the compact real argument cube. Source: 09-subdivision.tex:69–76. -/
theorem strong_unit_complex_extension : Preparation.StrongUnitComplexExtension := @_root_.Hilbert16.Blueprint.Packages.strong_unit_complex_extension_proof
