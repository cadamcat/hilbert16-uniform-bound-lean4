import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `EveryColumnPrimitiveLibrary.toLibrary`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

end Elimination

namespace Elimination

/-- Forgetting the stronger all-column bound gives the exact shared
primitive library carrier used by terminal expressions. -/
def EveryColumnPrimitiveLibrary.toLibrary {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} (L : EveryColumnPrimitiveLibrary model) :
    RetestablePrimitiveLibrary model := L.library
