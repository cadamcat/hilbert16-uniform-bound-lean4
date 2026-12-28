import Mathlib.Util.TermReduce
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels

/-!
# The statement of `one_rate_layer_normalization`

The type of one declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, for the modules below its proof that refer to it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- The type of `Hilbert16.Blueprint.Packages.one_rate_layer_normalization`. -/
def one_rate_layer_normalization_wiredStatement : Prop :=
  ∀ {S : LayerSpec} (R : LayerRectification S),
    Nonempty (LayerFormalNormalization R)
