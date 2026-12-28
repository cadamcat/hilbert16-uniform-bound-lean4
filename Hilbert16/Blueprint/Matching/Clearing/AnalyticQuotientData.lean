import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Systems

/-!
# `AnalyticQuotientData`

One declaration of `Hilbert16.Blueprint.Matching.Clearing`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

namespace OpenSystem.Expression

variable {a n m extra : ℕ} {S : OpenSystem a n m}

end OpenSystem.Expression

/-- An analytic numerator and denominator near a finite enlarged tuple.
The denominator is permitted to vanish at that tuple.
Source: 11-counting.tex:611–666. -/
structure AnalyticQuotientData {D : ℕ} (b : Space D) where
  numerator : Space D → ℝ
  denominator : Space D → ℝ
  numerator_analytic : AnalyticAt ℝ numerator b
  denominator_analytic : AnalyticAt ℝ denominator b
