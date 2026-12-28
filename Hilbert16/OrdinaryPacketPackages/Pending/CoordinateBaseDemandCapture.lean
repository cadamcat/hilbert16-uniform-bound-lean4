import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Coordinate.SourceDemand
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateBaseDemandCapFree
import Hilbert16.OrdinaryPacketPackages.SourceControls.Foundations
import Hilbert16.OrdinaryPacketPackages.SourceDemand
/-! # Capturing the actual coordinate base demand -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold coordinateBaseDemandKey. The capFree of
sourceDemandRequest R.capFree is definitionally R.capFree: unit caps are
forgotten, with all other data retained. Apply coordinateBaseDemand_capFree
to that representative and R. No equality of P.data.plan outputs is used. -/
/-- The key of the original demand is the actual prepared coordinate base
request's full cap-free demand.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
theorem coordinateBaseDemandKey_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) :
    coordinateBaseDemandKey P j R.capFree =
      ((coordinateMap P j).prepare (coordinatePreplan P j R).working).capFree :=
  coordinateBaseDemand_capFree P j (sourceDemandRequest R.capFree) R rfl

end Hilbert16.OrdinaryPacketPackages
