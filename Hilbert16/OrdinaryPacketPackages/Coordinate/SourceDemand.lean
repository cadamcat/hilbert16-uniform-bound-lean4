import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateBaseDemandCapFree
import Hilbert16.OrdinaryPacketPackages.SourceControls.Foundations
import Hilbert16.OrdinaryPacketPackages.SourceDemand
/-!
# The original finite demand passed to the coordinate source

The coordinate source cuts and preparation determine a cap-free base request
from the original full demand. This map stops before invoking the input
packet's plan, whose dependence on collar caps is a separate question.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The base demand of the coordinate construction, computed with unit caps
on the original request. -/
def coordinateBaseDemandKey {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (j : Fin n)
    (δ : CapFreeDemand m n k b) : CapFreeDemand m n k b :=
  ((coordinateMap P j).prepare
    (coordinatePreplan P j (sourceDemandRequest δ)).working).capFree

end Hilbert16.OrdinaryPacketPackages
