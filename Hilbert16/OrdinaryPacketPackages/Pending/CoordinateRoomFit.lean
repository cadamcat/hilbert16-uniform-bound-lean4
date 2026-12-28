import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.PreparationRoomFitComp
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareRoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanRoomFit
/-! # Room fit of the coordinate preparation

The room-fit sidecar of the coordinate leaf's preparation after its source plan, read by its
overlay transport. The preparation alone has the clause (`coordinatePrepare_roomFit`, the field
`prepare_roomFit` of `coordinateMap`), now that the coordinate core lists the base domains its
preparation uses (Coordinate/Items.lean). The fitted source plan has the clause of the coordinate
core onto itself (`coordinatePreplan_roomFit`): its room is monotone in the request, and the
coordinate core lists, for every item, the base domains of the uses its source plan generates from
it. The two clauses compose (`PreparationRoomFit.comp`).
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,90–158. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The room-fit sidecar of the coordinate preparation after its fitted source plan.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,90–158. -/
theorem coordinatePrep_roomFit (P : RealPacketField Tag F n b) (j : Fin n) :
    PreparationRoomFit P.core (coordinateCore P j)
      (fun R => (coordinateMap P j).prepare ((coordinatePreplan P j R).working)) :=
  PreparationRoomFit.comp coordinateRefines (coordinatePrepare_roomFit P j)
    (coordinatePreplan_roomFit P j)

end Hilbert16.OrdinaryPacketPackages
