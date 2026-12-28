import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `PacketRealImplicitRoom.actual_zero`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealPacketEquation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

namespace Packages

end Packages

/-- The numerical root solves the actual packet equations at their
original selected real determinations. -/
theorem PacketRealImplicitRoom.actual_zero {S : RealSquarePacketSystem P}
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    {y : Space (n + k)} (hy : y ∈ R.problem.sourceDomain) (i : Fin q) :
    ((S.tuple.core i).realCentral (realOrdinaryGraphInput y (B.value y))
      (R.equation_room y hy _ (R.root_room B hy) i)).value = 0 := by
  have hz := congrArg (fun z : Space q => z i) (B.equation y hy)
  rw [R.actual_equation, S.equation_append] at hz
  calc
    _ = ((S.field i).value (realOrdinaryGraphInput y (B.value y)) : ℂ) :=
      (S.field i).actual _ (R.equation_room y hy _ (R.root_room B hy) i)
    _ = 0 := by simpa using congrArg (fun v : ℝ => (v : ℂ)) hz
