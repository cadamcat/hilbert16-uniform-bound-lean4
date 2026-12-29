import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize

/-!
# `AdditiveALibrarySize.Compatible`

One declaration of `Hilbert16.Blueprint.Elimination.AdditiveLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- Compatibility consists of concrete comparisons of the independent
kernel box with the fixed canonical library box. -/
def AdditiveALibrarySize.Compatible {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    {P : AdditiveACommonPrimitives A} (B : AdditiveALibrarySize P)
    {a : ℕ} {K : ScalarKernel a} (C : AdditiveACertificate K S) : Prop :=
  B.threshold ≤ C.threshold ∧ C.amplitude ≤ B.amplitude ∧ C.parameterSlack ≤ B.parameterRadius
