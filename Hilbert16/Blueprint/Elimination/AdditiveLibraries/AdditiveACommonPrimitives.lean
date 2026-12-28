import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.CanonicalInfinitePrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `AdditiveACommonPrimitives`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Canonical graph/fiber word primitives on one positive common room.
Optimal orders and constants may depend on the word and derivative request;
the available input radii do not. Both lateral determinations are retained.
Source: `06-additive.tex:755–811,813–826,978–1002,1023–1063`. -/
structure AdditiveACommonPrimitives {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} (A : AdditiveASlowCoefficientLibrary L) where
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profile_inside : 8 * profileRadius < A.formal.profileRadius
  parameterRadius : ℝ
  parameterRadius_positive : 0 < parameterRadius
  parameter_inside : 8 * parameterRadius < A.formal.parameterRadius
  formal : ∀ length (entries : Fin length → AdditiveASlowEntry) (degree : Fin length → ℚ),
    FormalSlowPrimitives (A.formal.series entries degree)
  formal_profile : ∀ length entries degree,
    8 * profileRadius ≤ (formal length entries degree).profileRadius
  formal_parameter : ∀ length entries degree,
    8 * parameterRadius ≤ (formal length entries degree).parameterRadius
  finite : ∀ length entries degree D upper,
    NormalizedRadialPrimitives
      (A.radial length entries degree (formal length entries degree) D upper)
  infinite : ∀ length entries degree D upper,
    CanonicalInfinitePrimitives
      (A.infinite length entries degree (formal length entries degree) D upper)
      (finite length entries degree D upper)
