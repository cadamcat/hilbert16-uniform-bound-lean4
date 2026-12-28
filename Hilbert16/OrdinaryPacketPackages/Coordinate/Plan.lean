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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Overlay
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateBounds
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.FittedCoordinateItemReceipt
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.OrdinaryPacketPackages.Pending.PlannedBackgroundTerms
/-!
# Finite request plans of the ordinary coordinate leaf

The plan of a request `R` is the fitted source plan of the coordinate core
(`fittedSourcePlan` of `buildInitialSourcePlan`: the coordinate tree truncations,
their child uses, the source background truncations and their child uses, on the
source floor of the room of `R` cut to the ball of the coordinate source radius of
`R`) overlaid on the plan of `P` for the prepared request. The
background truncations are those of the plan of `P`: their terms are among the
source background terms, whose child uses the source plan contains, and the
transported bounds of `P` use exactly these truncations.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77,101–158.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The source plan of the coordinate core, on its fitted room: the source floor of the room of
the request cut to the ball of the least key radius of the request (Pending/CoordinateSourceCuts.lean).
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–158. -/
abbrev coordinatePreplan (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    PlannedPacketRequest (coordinateCore P j) R :=
  (fittedSourcePlan (coordinateCore P j) R (coordinateSourceRadius P.core R)
    (coordinateSourceRadius_pos P.core R)).toPlannedPacketRequest

/-- The source plan and the preparation keep every control of the request. -/
theorem coordinate_prep_controlsSame (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) :
    ((coordinateMap P j).prepare (coordinatePreplan P j R).working).ControlsSame R :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The base plan of `P` for the prepared source request. -/
abbrev coordinateBasePlan (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    PlannedPacketRequest P.core ((coordinateMap P j).prepare (coordinatePreplan P j R).working) :=
  P.data.plan ((coordinateMap P j).prepare (coordinatePreplan P j R).working)

theorem coordinatePreplan_refines_base (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) :
    (coordinatePreplan P j R).working.Refines (coordinateBasePlan P j R).working :=
  ((coordinateMap P j).refines _).trans (coordinateBasePlan P j R).refines

/-- The plan of the coordinate leaf. -/
def coordinatePlan (P : RealPacketField Tag F n b) (j : Fin n) (R : PacketRequest m n k b) :
    PlannedPacketRequest (coordinateCore P j) R :=
  { (coordinatePreplan P j R).ofOverlay (coordinateBasePlan P j R)
      (coordinatePreplan_refines_base P j R) (coordinate_prep_controlsSame P j R) with
    backgroundTruncation := fun l sign i t ht matchAt =>
      (coordinateBasePlan P j R).backgroundTruncation l sign i t
        ((coordinatePreplan_refines_base P j R).2.2.2.2.2.2.1 t ht) matchAt
    backgroundTruncation_terms := fun l sign i t ht matchAt =>
      (coordinateBasePlan P j R).backgroundTruncation_terms l sign i t
        ((coordinatePreplan_refines_base P j R).2.2.2.2.2.2.1 t ht) matchAt
    background_child_use := fun l sign i t ht matchAt a ha =>
      (coordinatePreplan P j R).background_child_use l sign i t ht matchAt a
        (plannedBackgroundTerm_mem_source (coordinateBasePlan P j R) l sign i t
          ((coordinatePreplan_refines_base P j R).2.2.2.2.2.2.1 t ht) matchAt
          ((coordinateBasePlan P j R).backgroundTruncation_terms _ _ _ _ _ _) ha) }

/-- The plan of the coordinate leaf is the overlay of its source plan on the
base plan, with the base comparisons. -/
theorem coordinatePlan_working (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) :
    (coordinatePlan P j R).working =
      (coordinatePreplan P j R).working.overlay (coordinateBasePlan P j R).working := rfl

theorem coordinatePlan_comparisons (P : RealPacketField Tag F n b) (j : Fin n)
    (R : PacketRequest m n k b) :
    (coordinatePlan P j R).comparisons = (coordinateBasePlan P j R).comparisons := rfl

/-- The coordinate core restricts `P`: same background atlases, backgrounds,
logarithms, lifts and real domain. -/
def coordinateRestriction (P : RealPacketField Tag F n b) (j : Fin n) :
    PacketRestriction P.core (coordinateCore P j) where
  backgroundAtlas := rfl
  background := rfl
  logarithm := rfl
  lift := rfl
  real_subset := fun _ h => h
  cofinal := fun R => ⟨R, PacketRequest.refines_refl R, fun T =>
    Filter.Eventually.of_forall T.point_admissible⟩

/-- Differentiated bounds of coordinate overlay evaluations of base families. -/
theorem coordinateBoundsOfBase (P : RealPacketField Tag F n b) (j : Fin n) (ι : Type)
    {R O : PacketRequest m n k b}
    (hPO : ((coordinateMap P j).prepare (coordinatePreplan P j R).working).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation P.core (A_base.test i))
    (B : DifferentiatedPacketBounds A_base E_base) :
    Nonempty (DifferentiatedPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right
        (((coordinateMap P j).refines (coordinatePreplan P j R).working).trans hPO)) rfl)
      (fun i => (coordinateMap P j).evaluateOverlay hPO (E_base i))) :=
  ⟨(coordinate_boundsOfBase P j ι _ O hPO A_base E_base B).choose⟩

/-- The selected coordinate source preparation has paid its earlier items. -/
theorem coordinate_itemReceipt (P : RealPacketField Tag F n b) (j : Fin n) :
    OverlayHistory.ItemReceipt P.data.availability (fun R => (coordinatePreplan P j R).working)
      (fun R => (coordinateMap P j).prepare (coordinatePreplan P j R).working) :=
  fittedCoordinate_itemReceipt P.data.availability (coordinateSourceRadius P.core)
    (coordinateSourceRadius_pos P.core) _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ => rfl)

/-- Path availability of the coordinate leaf: overlay histories over the
availability of `P`, with the transported bounds. -/
def coordinateAvailability (P : RealPacketField Tag F n b) (j : Fin n) :
    PacketAvailability (coordinateCore P j) (coordinatePlan P j) :=
  PacketAvailability.ofPreparedEvaluationMap P.data.availability (coordinateRestriction P j)
    (coordinateMap P j) (fun R => (coordinatePreplan P j R).working)
    (fun R => (coordinatePreplan P j R).refines) (coordinate_prep_controlsSame P j) (fun _ _ ht _ => ht)
    (coordinate_itemReceipt P j)
    (coordinatePlan_working P j) (coordinatePlan_comparisons P j)
    (fun h => (coordinateBoundsOfBase P j Unit h.prep_refines
      (P.data.availability.state h.baseHistory).family
      (P.data.availability.state h.baseHistory).evaluation
      (P.data.availability.state h.baseHistory).bounds).some) (coordinateMap P j).coverage

/-- The regime witness of `P` is one of the coordinate leaf. -/
def coordinateRegime (P : RealPacketField Tag F n b) (j : Fin n) :
    PacketRegimeWitness (coordinateCore P j) where
  point := P.data.regime.point
  admissible := P.data.regime.admissible
  ordinary_converges := P.data.regime.ordinary_converges
  flag := P.data.regime.flag
  flag_saturated := P.data.regime.flag_saturated
  flag_scale := P.data.regime.flag_scale
  flag_background := P.data.regime.flag_background

end Hilbert16.OrdinaryPacketPackages

#print axioms Hilbert16.OrdinaryPacketPackages.coordinateAvailability
