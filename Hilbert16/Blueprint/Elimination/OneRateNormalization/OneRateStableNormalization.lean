import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateStable.Package

/-!
# `one_rate_stable_normalization`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

end Elimination

namespace Packages

open Elimination

/-- Construct the unique stable slow graph and tangent-to-identity fiber
change from the original analytic forcing. The bounded inverse of the
integer fiber diagonal gives one summable fiber-disk majorant, uniformly
in slow order on a smaller fixed strip and parameter box. The fiber room is
an explicit fraction of the state radius, fixed by the stable room data.
Source: `07-regular.tex:205–219,305–332`. -/
theorem one_rate_stable_normalization : ∃ κ : StableRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ S : StableSpec, ∃ N : StableFormalNormalization S,
      κ (stableRoomData S) * S.stateRadius ≤ N.fiberRadius := @_root_.Hilbert16.Blueprint.Packages.one_rate_stable_normalization_proof
