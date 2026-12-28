import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.FittedCoordinateItemReceipt
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Bounds
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Numerical.BoundsMetadata
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Projection
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
/-! # Finite plans and path availability of an ordinary function -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The finite source radius fits both the retained item domains and the
fixed compact argument room of the holomorphic function. -/
def Input.sourceRadius (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) : ℝ :=
  min (coordinateSourceRadius P.core R) I.radius

theorem Input.sourceRadius_pos (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) : 0 < I.sourceRadius P R :=
  lt_min (coordinateSourceRadius_pos P.core R) I.radius_pos

/-- The source plan fixes all finite truncations before choosing tests. -/
abbrev Input.preplan (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) : PlannedPacketRequest (I.core P) R :=
  (fittedSourcePlan (I.core P) R (I.sourceRadius P R)
    (I.sourceRadius_pos P R)).toPlannedPacketRequest

theorem Input.prep_controlsSame (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) :
    (I.prepare (I.preplan P R).working).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Retain the actual base plan at the prepared source request. -/
abbrev Input.basePlan (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) :
    PlannedPacketRequest P.core (I.prepare (I.preplan P R).working) :=
  P.data.plan (I.prepare (I.preplan P R).working)

theorem Input.preplan_refines_base (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) :
    (I.preplan P R).working.Refines (I.basePlan P R).working :=
  (I.refines _).trans (I.basePlan P R).refines

/-- Overlay the finite function demands on the prepared base plan, retaining
the base background truncations and its comparison expressions.
Source: 03-separation.tex:91–112; 04-calculus.tex:95–158. -/
def Input.plan (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) : PlannedPacketRequest (I.core P) R :=
  { (I.preplan P R).ofOverlay (I.basePlan P R)
      (I.preplan_refines_base P R) (I.prep_controlsSame P R) with
    backgroundTruncation := fun l sign j t ht matchAt =>
      (I.basePlan P R).backgroundTruncation l sign j t
        ((I.preplan_refines_base P R).2.2.2.2.2.2.1 t ht) matchAt
    backgroundTruncation_terms := fun l sign j t ht matchAt =>
      (I.basePlan P R).backgroundTruncation_terms l sign j t
        ((I.preplan_refines_base P R).2.2.2.2.2.2.1 t ht) matchAt
    background_child_use := fun l sign j t ht matchAt a ha =>
      (I.preplan P R).background_child_use l sign j t ht matchAt a
        (plannedBackgroundTerm_mem_source (I.basePlan P R) l sign j t
          ((I.preplan_refines_base P R).2.2.2.2.2.2.1 t ht) matchAt
          ((I.basePlan P R).backgroundTruncation_terms _ _ _ _ _ _) ha) }

theorem Input.plan_working (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) :
    (I.plan P R).working = (I.preplan P R).working.overlay (I.basePlan P R).working := rfl

theorem Input.plan_comparisons (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) :
    (I.plan P R).comparisons = (I.basePlan P R).comparisons := rfl

/-- The function core retains the original flag and cuts only its ordinary
real domain; prepared target sequences lie in that cut. -/
def Input.restriction (I : Input n b) (P : RealPacketField Tag F n b) :
    PacketRestriction P.core (I.core P) where
  backgroundAtlas := rfl
  background := rfl
  logarithm := rfl
  lift := rfl
  real_subset := fun _ h => (I.productRoom P.core).real_subset h
  cofinal := fun R => ⟨I.prepare R, I.refines R, I.core_cofinal P R⟩

/-- Transport differentiated bounds along the actual overlay evaluator. -/
theorem Input.overlayBoundsOfBase (I : Input n b) (P : RealPacketField Tag F n b)
    (ι : Type) {R O : PacketRequest m n k b}
    (hPO : (I.prepare (I.preplan P R).working).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P.core (A.test i))
    (B : DifferentiatedPacketBounds A E) :
    Nonempty (DifferentiatedPacketBounds
      (A.weaken (PacketRequest.overlay_refines_right
        ((I.refines (I.preplan P R).working).trans hPO)) rfl)
      (fun i => (I.map P).evaluateOverlay hPO (E i))) := by
  obtain ⟨B', _, _, _, _⟩ := boundsOfBase P I ι _ O hPO A E B
  exact ⟨B'⟩

/-- The selected ordinary function preparation has paid its earlier items. -/
theorem Input.itemReceipt (I : Input n b) (P : RealPacketField Tag F n b) :
    OverlayHistory.ItemReceipt P.data.availability (fun R => (I.preplan P R).working)
      (fun R => I.prepare (I.preplan P R).working) :=
  fittedCoordinate_itemReceipt P.data.availability (I.sourceRadius P)
    (I.sourceRadius_pos P) _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ => rfl)

/-- Paths of the base availability carry the function evaluations and their
transported bounds, with the original path functions and lifts. -/
def Input.availability (I : Input n b) (P : RealPacketField Tag F n b) :
    PacketAvailability (I.core P) (I.plan P) :=
  PacketAvailability.ofPreparedEvaluationMap P.data.availability (I.restriction P)
    (I.map P) (fun R => (I.preplan P R).working)
    (fun R => (I.preplan P R).refines) (I.prep_controlsSame P) (fun _ _ ht _ => ht)
    (I.itemReceipt P)
    (I.plan_working P) (I.plan_comparisons P)
    (fun h => (I.overlayBoundsOfBase P Unit h.prep_refines
      (P.data.availability.state h.baseHistory).family
      (P.data.availability.state h.baseHistory).evaluation
      (P.data.availability.state h.baseHistory).bounds).some) (I.map P).coverage

end Hilbert16.OrdinaryPacketPackages.FunctionSource

#print axioms Hilbert16.OrdinaryPacketPackages.FunctionSource.Input.availability
