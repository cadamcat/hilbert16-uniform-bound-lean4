import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets

/-!
# `RealSquarePacketSystem.equation`

One declaration of `Hilbert16.Blueprint.FlagCalculus.RealPacketEquation`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- The fixed actual equation, in source-then-unknown coordinates required
by the numerical real implicit theorem. -/
def RealSquarePacketSystem.equation (S : RealSquarePacketSystem P)
    (z : Space ((n + k) + q)) : Space q := fun i =>
  (S.field i).value (realOrdinaryGraphInput
    (fun j => z (Fin.castAdd q j)) (fun j => z (Fin.natAdd (n + k) j)))
