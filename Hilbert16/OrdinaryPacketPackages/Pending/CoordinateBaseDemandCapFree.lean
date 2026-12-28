import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareCapFree
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePreplanCapFree
import Hilbert16.OrdinaryPacketPackages.SourceControls.Foundations
/-! # Original demand of the prepared coordinate request -/

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual request passed to the base packet by the coordinate source
construction depends only on the original full cap-free demand.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
theorem coordinateBaseDemand_capFree (P : RealPacketField Tag F n b) (j : Fin n)
    (R R' : PacketRequest m n k b) (hR : R.capFree = R'.capFree) :
    ((coordinateMap P j).prepare (coordinatePreplan P j R).working).capFree =
      ((coordinateMap P j).prepare (coordinatePreplan P j R').working).capFree :=
  coordinatePrepare_capFree _ _ (coordinatePreplan_capFree P j R R' hR)

end Hilbert16.OrdinaryPacketPackages
