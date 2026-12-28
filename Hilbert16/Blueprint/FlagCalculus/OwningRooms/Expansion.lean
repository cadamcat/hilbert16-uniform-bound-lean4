import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningRootExpansion
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.ActualPacketComplexTrial
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `ActualFiniteOwningPair.expansion`

One declaration of `Hilbert16.Blueprint.FlagCalculus.OwningRooms`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

namespace Packages

end Packages

/-- An actual ambient tensor construction gives the exact existing
current-symbol expansion for this pair, with its original inner rate. -/
def ActualFiniteOwningPair.expansion {S : RealSquarePacketSystem P}
    {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
    {O : PacketRequest m n k b} {U : PacketTest F n b O}
    {sign : Bool} {band : Fin m} {z : ℂ} {budget : ℝ}
    {selected : FiniteOwningTruncations P sign band budget}
    {N r broadOrder : ℕ} {M L broadConstant C precision : ℝ}
    (V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
      M L broadConstant C precision) {J : FiniteOuterTaylorSystem V.outer}
    (A : AmbientOuterTaylorSystem J) (terms : Finset ℝ) (positive : ∀ a ∈ terms, 0 < a) :
    OwningRootExpansion V.innerRoot V.outer.outerRoot :=
  A.expansion V.innerRoot (fun _ hy => V.same_source ▸ hy) terms positive V.rate
