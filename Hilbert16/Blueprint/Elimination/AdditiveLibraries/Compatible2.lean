import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `AdditiveBLibrarySize.Compatible`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

def AdditiveBLibrarySize.Compatible {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} (B : AdditiveBLibrarySize P)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S) : Prop :=
  B.threshold ≤ C.threshold ∧ C.amplitude ≤ B.amplitude ∧
    C.inputRadius ≤ B.inputRadius ∧ C.parameterSlack ≤ B.parameterRadius
