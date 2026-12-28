import Hilbert16.Blueprint.Elimination.AdditiveLibraries.ToAdmittedPrimitive
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `EveryColumnPrimitiveLibrary.toAdmittedPrimitive`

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

/-- The terminal adapter retains the original independent kernel and the
separately supplied actual vertical state room. -/
def EveryColumnPrimitiveLibrary.toAdmittedPrimitive {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} (L : EveryColumnPrimitiveLibrary model)
    (room : UniformKernelStateRoom K) (working : model.WorkingRoom) : AdmittedPrimitive a :=
  L.library.toAdmittedPrimitive room working
