import Mathlib.Algebra.MvPolynomial.Eval
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `RetestablePrimitiveLibrary.toAdmittedPrimitive`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

end Elimination

/-- A constructed primitive library and the actual terminal state tube give
exactly the terminal expression carrier, with the same independent kernel.
The tube is an explicit geometric input, not inferred from a model label.
Source: `10-terminal.tex:9–49,846–946,964–1036`. -/
def RetestablePrimitiveLibrary.toAdmittedPrimitive {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} (L : RetestablePrimitiveLibrary model)
    (room : UniformKernelStateRoom K) (working : model.WorkingRoom) : AdmittedPrimitive a :=
  ⟨K, model, L, room, working⟩
