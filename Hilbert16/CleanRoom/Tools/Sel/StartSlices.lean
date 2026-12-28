import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
/-! # The initial slices for the lift comparison

The two histories keep the original free slices. Exact retained readings
then extend across the slice by the real analytic identity theorem.
Source: `04-calculus.tex:1112–1125`, `05-elimination.tex:233–245,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

/-- The two incoming charts keep their original free slices. -/
class StartSlices (R : LiftRequest X I L) : Prop where
  old : X.history.chain.cutsKeepSlices
  new : I.history.chain.cutsKeepSlices

end Hilbert16.CleanRoom.LiftRequest
