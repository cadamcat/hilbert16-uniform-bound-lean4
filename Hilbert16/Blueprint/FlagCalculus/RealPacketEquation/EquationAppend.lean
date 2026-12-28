import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `RealSquarePacketSystem.equation_append`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealPacketEquation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Reordering the independent coordinates leaves the actual equation
unchanged. No graph has been imposed on its unknown variables. -/
theorem RealSquarePacketSystem.equation_append (S : RealSquarePacketSystem P)
    (y : Space (n + k)) (x : Space q) (i : Fin q) :
    S.equation (Fin.append y x) i = (S.field i).value (realOrdinaryGraphInput y x) := by
  simp only [RealSquarePacketSystem.equation, Fin.append_left, Fin.append_right]
