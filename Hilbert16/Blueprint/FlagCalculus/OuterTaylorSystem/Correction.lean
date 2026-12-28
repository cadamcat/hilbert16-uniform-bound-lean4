import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningFormalCorrection
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `FiniteOuterTaylorSystem.correction`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

namespace Packages

end Packages

/-- The actual tensors feed the proved formal factory directly. -/
def FiniteOuterTaylorSystem.correction {sign : Bool} {band : Fin m}
    {C : FiniteOwningCoefficientField P sign band} (J : FiniteOuterTaylorSystem C) :
    OwningFormalCorrection (n + k) q :=
  owningFormalCorrection (finiteOwningSeeds C.terms C.positive) J.equation
