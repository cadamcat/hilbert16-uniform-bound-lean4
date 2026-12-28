import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FittedCoordinateItemReceipt
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Bounds
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Numerical.BoundsMetadata
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailBounds
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailEvaluation
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TailPlan
/-! # Recursive background-tail data on the retained function chart -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

variable {start : Fin (m + 1)} {V : LaterTailAtlas Tag F n b start}

/- The histories of the function plans over the tail's own availability. A
later request asks only for its own source plan, whose held items the earlier
history has paid; the added demands of the tail plan belong to the plan alone. -/
private def demandAvailability (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) :
    PacketAvailability (I.core P) (demandPlan P I D) :=
  have fitted := fittedCoordinate_itemReceipt (Q := I.core P) D.availability (fun _ => 1)
    (fun _ => one_pos) (fun S => (I.map P).prepare (buildInitialSourcePlan (I.core P) S).working)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ => rfl)
  PacketAvailability.ofPreparedEvaluationMap D.availability (I.restriction P)
    (I.map P) (fun S => (buildInitialSourcePlan (I.core P) S).working)
    (fun S => (buildInitialSourcePlan (I.core P) S).refines)
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ ht _ => ht)
    { origins := fun h => fitted.origins ⟨h.request, h.baseHistory, h.prep_refines, h.joins_eq⟩
      transitionParents := fun h =>
        fitted.transitionParents ⟨h.request, h.baseHistory, h.prep_refines, h.joins_eq⟩
      prepared_zeros := fun h =>
        fitted.prepared_zeros ⟨h.request, h.baseHistory, h.prep_refines, h.joins_eq⟩
      prepared_held := fun h =>
        fitted.prepared_held ⟨h.request, h.baseHistory, h.prep_refines, h.joins_eq⟩ }
    (fun _ => rfl) (fun _ => rfl)
    (fun h => (boundsOfBase P I Unit _ _ h.prep_refines
      (D.availability.state h.baseHistory).family
      (D.availability.state h.baseHistory).evaluation
      (D.availability.state h.baseHistory).bounds).choose) (I.map P).coverage

/-- The same histories, indexed by the plans which retain the tail's demands. -/
def tailAvailability (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) :
    PacketAvailability (I.core P) (tailPlan P I D) :=
  { demandAvailability P I D with
    initial_joins := fun R => (demandAvailability P I D).initial_joins (tailDemand D R)
    through_anchors := fun R targets =>
      (demandAvailability P I D).through_anchors (tailDemand D R) targets }

def laterTailData (P : RealPacketField Tag F n b) (I : Input n b)
    (D : LaterTailData P.core V) : LaterTailData (I.core P) V where
  plan := tailPlan P I D
  plan_held := tailPlan_held P I D
  root_requested := fun R sign => tailPlanOriginalLabels P I D R
    (D.root_requested R sign)
  root_fringe_use := fun R sign l hl => tailPlanOriginalUses P I D R _
    (D.root_fringe_use R sign l hl)
  truncation := fun R t ht htail => D.truncation R t
    ((D.plan R).refines.2.2.2.2.2.2.1 t ht) htail
  child_use := fun R t ht htail a ha => tailPlanOriginalUses P I D R _
    (D.child_use R t ((D.plan R).refines.2.2.2.2.2.2.1 t ht) htail a ha)
  availability := tailAvailability P I D
  history_tail := fun h u => tailEvaluation P I h.prep_refines
    ((D.availability.state h.baseHistory).evaluation u) (D.history_tail h.baseHistory u)
  history_bounds := fun h => ⟨(tailBounds P I h.prep_refines
    (D.availability.state h.baseHistory).family
    (D.availability.state h.baseHistory).evaluation
    (D.history_tail h.baseHistory) (D.history_bounds h.baseHistory).some)⟩

def backgroundTailData (P : RealPacketField Tag F n b) (I : Input n b)
    (D : BackgroundTailData P.core) : BackgroundTailData (I.core P) :=
  fun l => laterTailData P I (D l)

#print axioms backgroundTailData

end Hilbert16.OrdinaryPacketPackages.FunctionSource
