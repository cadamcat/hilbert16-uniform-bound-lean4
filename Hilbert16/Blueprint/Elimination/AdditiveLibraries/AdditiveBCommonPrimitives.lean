import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.CanonicalInfinitePrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.NormalizedRadialPrimitives
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `AdditiveBCommonPrimitives`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Canonical residual-drift word primitives on a common room. The state
remains an independent ordinary argument, and its derivatives are taken
before endpoint or initial-inverse substitutions. Balanced transfer words
use the actual rational degrees `κ + 1`.
Source: `06-additive.tex:735–741,755–811,978–1002,1023–1063`. -/
structure AdditiveBCommonPrimitives {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (A : AdditiveBSlowCoefficientLibrary T) where
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profile_inside : 8 * profileRadius < A.formal.profileRadius
  ordinaryRadius : ℝ
  ordinaryRadius_positive : 0 < ordinaryRadius
  ordinary_inside : 8 * ordinaryRadius < A.formal.ordinaryRadius
  formal : ∀ length (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ),
    FormalSlowPrimitives (A.formal.series entries degree)
  formal_profile : ∀ length entries degree,
    8 * profileRadius ≤ (formal length entries degree).profileRadius
  formal_ordinary : ∀ length entries degree,
    8 * ordinaryRadius ≤ (formal length entries degree).parameterRadius
  finite : ∀ length entries degree D upper,
    NormalizedRadialPrimitives
      (A.radial length entries degree (formal length entries degree) D upper)
  infinite : ∀ length entries degree D upper,
    CanonicalInfinitePrimitives
      (A.infinite length entries degree (formal length entries degree) D upper)
      (finite length entries degree D upper)
