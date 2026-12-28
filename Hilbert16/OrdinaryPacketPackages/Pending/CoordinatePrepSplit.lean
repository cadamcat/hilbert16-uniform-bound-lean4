import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareRetention
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanKeepsRooms
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanRoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.PreparedSourceRoomRetention
/-! # The coordinate preparation keeps fitted comparison rooms

The coordinate leaf prepares a request by its fitted source plan (the source floor of the room cut
to the ball of the least key radius of the request) and then by `coordinatePrepare` (the coordinate
tree's transition uses, on the ball of radius one about the germ inside the room). The source plan
keeps a fitted comparison room when the later request has the same room
(`coordinatePreplan_keepsFittedRooms`); `coordinatePrepare` keeps every comparison room already
inside its later input room (`coordinatePrepare_fittedRoomRetention`); with the room-fit clause of
the source plan they compose (`preparedSource_keepsFittedRooms`). The source room depends on the
items of the request, so the composite does not act on rooms through a room map alone.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,90–158. -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The coordinate preparation after its fitted source plan keeps fitted comparison rooms at equal
input rooms.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77,90–158. -/
theorem coordinatePrep_keepsFittedRooms (P : RealPacketField Tag F n b) (j : Fin n) :
    PreparationKeepsFittedRooms (coordinateCore P j)
      (fun R => (coordinateMap P j).prepare ((coordinatePreplan P j R).working)) :=
  preparedSource_keepsFittedRooms (coordinateCore P j) (coordinateCore P j) coordinatePrepare
    (fun R => (coordinatePreplan P j R).working) coordinateRefines (coordinatePreplan_roomFit P j)
    (coordinatePreplan_keepsFittedRooms P j) (coordinatePrepare_fittedRoomRetention _)

end Hilbert16.OrdinaryPacketPackages
