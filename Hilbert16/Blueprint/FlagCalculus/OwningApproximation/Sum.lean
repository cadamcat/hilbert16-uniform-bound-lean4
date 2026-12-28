import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.CurrentScale
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningRootExpansion
import Hilbert16.Blueprint.PacketTests

/-!
# `OwningRootExpansion.sum`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OwningApproximation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

def OwningRootExpansion.sum {p q N N' : ℕ} {P Q : ComplexTubeEquation p q}
    {T : ComplexTubeTrial P N} {U : ComplexTubeTrial Q N'}
    {B : ComplexTubeRoot T} {D : ComplexTubeRoot U} (A : OwningRootExpansion B D)
    (y : ComplexSpace p) : ComplexSpace q := fun j =>
  ∑ a ∈ A.terms, Complex.exp (-(a : ℂ) * A.currentScale y) * A.coefficient a (y, D.value y) j
