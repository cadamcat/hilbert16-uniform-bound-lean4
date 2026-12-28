import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRequestFacts
/-!
# Coordinate evaluations on overlay tests

The coordinate leaf evaluation of a base evaluation along a test of a base
request refining the prepared request, placed on the overlay of the demand
onto the base request (`preparedOverlayEvaluation`).
Source: 04-calculus.tex:93–127,210–285.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every request refines its coordinate preparation. -/
theorem coordinateRefines (R : PacketRequest m n k b) : R.Refines (coordinatePrepare R) :=
  (coordinateRequestFacts m n k b).refines R

/-- The coordinate leaf evaluated on a base test, placed on the overlay of the demand. -/
def coordinateOverlayEvaluate (P : RealPacketField Tag F n b) (j : Fin n) :
    PreparedOverlayEvaluate P.core (coordinateCore P j) coordinatePrepare coordinateRefines :=
  fun R _ hPO _ E =>
    coordinateEvaluation P j (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) E

abbrev coordinateOverlayEvaluation (P : RealPacketField Tag F n b) (j : Fin n)
    {R O : PacketRequest m n k b} (hPO : (coordinatePrepare R).Refines O)
    {T : PacketTest F n b O} (E : PacketEvaluation P.core T) :
    PacketEvaluation (coordinateCore P j)
      (T.weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO))) :=
  preparedOverlayEvaluation coordinatePrepare coordinateRefines
    (coordinateOverlayEvaluate P j) hPO E

/-- The overlay family of a base family. -/
abbrev coordinateOverlayFamily {ι : Type} {R O : PacketRequest m n k b}
    (hPO : (coordinatePrepare R).Refines O) (A_base : ControlledPacketTests F b O ι) :
    ControlledPacketTests F b (R.overlay O) ι :=
  A_base.weaken (PacketRequest.overlay_refines_right ((coordinateRefines R).trans hPO)) rfl

end Hilbert16.OrdinaryPacketPackages
