import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFieldAt
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableSlowPoint
import Hilbert16.Blueprint.PrimitiveModels
/-! # A stable normalization for zero forcing -/

namespace Hilbert16.Blueprint.Elimination

/-- The zero forcing has the identity fiber transformation and zero
slow graph and slope. The full normalization includes uniqueness and
one summable majorant for all fiber degrees.
Source: 07-regular.tex:205–219,305–332. -/
def ZeroStableNormalizationStatement : Prop :=
  ∀ S : StableSpec, (∀ x v, stableFieldAt S x v = 0) →
    Nonempty (StableFormalNormalization S)

end Hilbert16.Blueprint.Elimination
