import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Evaluate
import Hilbert16.OrdinaryPacketPackages.Coordinate.KeepsHeld
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateBounds
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateGrowth
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareRoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinatePrepareShape
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateRequestFacts
import Hilbert16.PreparationRooms.Pending.Coordinate
/-!
# The prepared evaluation map of the ordinary coordinate leaf

Evaluations of `P` along prepared tests give coordinate leaf evaluations with
the same lifts; request-level growth and differentiated bounds transport at the
growth `|K| + coordinateGrowthConst b j` with no side weight.
Source: 04-calculus.tex:93–127,210–285.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The prepared evaluation map from `P` to its ordinary coordinate leaf.
Source: 04-calculus.tex:93–127,210–285. -/
def coordinateMap (P : RealPacketField Tag F n b) (j : Fin n) :
    PreparedPacketEvaluationMap P.core (coordinateCore P j) where
  prepare := coordinatePrepare
  refines := coordinateRefines
  controlsSame := (coordinateRequestFacts m n k b).controlsSame
  evaluate := coordinateEvaluate P j coordinateRefines
  coverage := coordinateEvaluate_coverage P j coordinateRefines
  lifts := fun _ _ _ => rfl
  terminal_lifts := fun _ _ _ => rfl
  evaluateOn := coordinateOverlayEvaluate P j
  evaluateOn_lift := fun _ _ _ _ _ => rfl
  evaluateOn_terminalLift := fun _ _ _ _ _ => rfl
  growthTransport := fun _ K => |K| + coordinateGrowthConst b j
  growthTransport_raiseSideWeight := fun _ _ _ => rfl
  growthControlInvariant := fun _ _ h => ⟨fun _ => rfl, coordinatePrepare_sameShape h⟩
  sideNeed := fun _ _ => 0
  sideNeed_raiseSideWeight := fun _ _ _ => rfl
  prepare_transitions := fun L R => TransitionOrigins.identity L.transitions R.transitions
  prepare_growthExtension := (coordinateRequestFacts m n k b).growthExtension
  prepare_raiseSideWeight := (coordinateRequestFacts m n k b).raiseSideWeight
  growthOfBase := coordinate_growthOfBase P j
  boundsOfBase := fun ι R O hPO A_base E_base _ B _ _ =>
    coordinate_boundsOfBase P j ι R O hPO A_base E_base B
  prepare_roomFit := coordinatePrepare_roomFit P j
  prepare_keepsIn := coordinatePrepare_keepsIn P j
  prepare_held := coordinatePrepare_keepsHeld P.core

end Hilbert16.OrdinaryPacketPackages
