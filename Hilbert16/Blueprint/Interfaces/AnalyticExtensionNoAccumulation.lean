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

/-!
# `analytic_extension_no_accumulation`

One declaration of `Hilbert16.Blueprint.Interfaces`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

/-- Open original restrictions do not create isolated-zero accumulation at an
analytic extension point. Source: 05-elimination.tex:1086–1094. -/
theorem analytic_extension_no_accumulation
    (h : Preparation.LocalIsolatedZeroFiniteness) :
    Preparation.AnalyticExtensionNoAccumulation := by
  exact Preparation.analyticExtensionNoAccumulation_of_localIsolatedZeroFiniteness h
