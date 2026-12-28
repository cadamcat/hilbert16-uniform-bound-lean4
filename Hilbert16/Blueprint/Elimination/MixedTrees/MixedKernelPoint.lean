import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedKernelPoint`

One declaration of `Hilbert16.Blueprint.Elimination.MixedTrees`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

def mixedKernelPoint {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) : MixedCoefficientPoint S :=
  let (_, _, e, d, z, η) := C.layout x
  (complexify e, complexify d, (z : ℂ), complexify η)
