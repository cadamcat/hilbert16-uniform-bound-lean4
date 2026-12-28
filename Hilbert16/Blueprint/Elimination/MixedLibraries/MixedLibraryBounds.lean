import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `MixedLibraryBounds`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

/-- Positive input bounds for the original independent field. Large-clock
thresholds belong to individual packet requests, rather than a restriction
on the entire mixed kernel domain.
Source: `08-mixed.tex:28–64,209–343,1245–1336`. -/
structure MixedLibraryBounds (S : MixedSpec) where
  amplitude : ℝ
  amplitude_positive : 0 < amplitude
  amplitude_inside : 16 * amplitude < S.profileRadius
  inputRadius : ℝ
  input_positive : 0 < inputRadius
  input_inside : 16 * inputRadius < S.stateRadius
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_inside : 16 * parameterRadius < S.parameterRadius
