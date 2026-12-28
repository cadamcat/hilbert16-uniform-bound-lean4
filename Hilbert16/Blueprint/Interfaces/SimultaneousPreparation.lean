import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Packages
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum

/-!
# `simultaneous_preparation`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Simultaneous preparation with common centers, rational powers, bounded
monomial arguments and positive analytic units on larger neighborhoods.
Source: 09-subdivision.tex:23–67. -/
theorem simultaneous_preparation : Preparation.SimultaneousPreparation := @_root_.Hilbert16.Blueprint.Packages.simultaneous_preparation_proof
