import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionPreparedEvaluations
import Hilbert16.OrdinaryPacketPackages.Coordinate.KeepsHeld
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Bounds
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Evaluate
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.FactorTransport
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Growth
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Numerical.BoundsMetadata
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.RoomFit
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Prepared ordinary function evaluation with numerical factor transport -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual function evaluator keeps the original determinations and
transports growth and differentiated bounds on the same independent inputs.
Source: 04-calculus.tex:95–158,623–652. -/
def Input.map (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparedPacketEvaluationMap P.core (I.core P) where
  prepare := I.prepare
  refines := I.refines
  controlsSame := I.controlsSame
  evaluate := I.evaluate P
  coverage := ComplexContinuation.functionPreparedEvaluate_coverage I P
  lifts := fun _ _ _ => rfl
  terminal_lifts := fun _ _ _ => rfl
  evaluateOn := I.evaluateOn P
  evaluateOn_lift := fun _ _ _ _ _ => rfl
  evaluateOn_terminalLift := fun _ _ _ _ _ => rfl
  growthTransport := fun L K => |K| + I.growthConst L
  growthTransport_raiseSideWeight := fun _ _ _ => rfl
  growthControlInvariant := by
    intro L L' h
    refine ⟨?_, I.prepare_sameShape h⟩
    intro K
    dsimp only [Input.growthConst]
    rw [h.2.2.2]
  sideNeed := fun _ _ => 0
  sideNeed_raiseSideWeight := fun _ _ _ => rfl
  prepare_transitions := fun L R => TransitionOrigins.identity L.transitions R.transitions
  prepare_growthExtension := fun _ _ h => I.prepare_growthExtension h
  prepare_raiseSideWeight := I.prepare_raiseSideWeight
  growthOfBase := I.growthOfBase P
  boundsOfBase := by
    intro ι R O hPO A E K B _ _
    obtain ⟨B', hOut, _, _, _⟩ := boundsOfBase P I ι R O hPO A E B
    exact ⟨B', hOut⟩
  prepare_roomFit := I.prepare_roomFit P
  prepare_keepsIn := I.prepare_keepsIn P
  prepare_held := coordinateSource_keepsHeld_inRoom P.core fun R =>
    ballRoom R.ordinary I.radius I.radius_pos

/-- The same chosen bounds transport every numerical factor modulus, with
the current-level join weight unchanged.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–429,623–652. -/
theorem Input.map_scaleLossTransport (I : Input n b) (P : RealPacketField Tag F n b) :
    PreparedScaleLossTransport (I.map P) := by
  intro ι R O hPO A E K B _ _
  obtain ⟨B', hOut, hnorm, _, _⟩ := boundsOfBase P I ι R O hPO A E B
  exact ⟨B', hOut, factorTransport P I hPO A E B B' hnorm⟩

end Hilbert16.OrdinaryPacketPackages.FunctionSource
