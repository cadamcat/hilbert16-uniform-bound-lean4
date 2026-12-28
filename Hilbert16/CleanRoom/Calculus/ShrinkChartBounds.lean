import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.ShrinkChartPlans
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.NumericalControl
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RequestRooms.AngularRooms
/-! # Bounds of a dispersal on a smaller chart frame

The tests of a restricted chart use the older chart on their ordinary
range. The differentiated estimates keep their canonical truncations,
cutoff sources and safe columns when read on that same range in the
restricted atlas.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:90–158,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)}
  {E E' : FlagChartExtension C} {array : PairedArray m n b} {X : ChartDispersal G word array E}

set_option maxHeartbeats 850000 in
/-- The good sets and column estimates persist for the fitted plans of
a smaller chart. Every good set is read at the fitted request of the
original dispersal. -/
theorem PlannedBoundsWithin.onShrink
    {Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))}
    {width : PacketRequest m n k b → ℝ}
    (bounds : PlannedBoundsWithin E (flagChartRegular E) X.core X.plan Good width)
    (S : X.toFlagRawJet.ChartShrink E') :
    PlannedBoundsWithin E' (flagChartRegular E') (S.jet.toCore X.nodes_pos) (X.restrictPlan S)
      (fun R => Good (E'.fitChartRequest R)) width := by
  intro R O refines ι A angular rooms seed
  have within i := S.room_subset_of_flag X.nodes_pos (seed i)
  obtain ⟨Ev, B, lifts, frame, canon, background, cutoffs, cross, safe⟩ :=
    bounds (E'.fitChartRequest R) O refines A angular
      (fun i => FlagRawJet.ChartShrink.chartTestRooms_old S.inside (within i) (rooms i))
      (fun i => S.flagToOld X.nodes_pos (seed i))
  refine ⟨fun i => S.toNew X.nodes_pos (Ev i) (within i), S.toDifferentiatedBounds X.nodes_pos within B,
    lifts, fun i => S.chartBackground_toNew X.nodes_pos (within i) (frame i), canon, background,
    fun src => (S.ofIndex_joinIndex X.nodes_pos within src).trans (cutoffs (S.ofIndex X.nodes_pos within src)),
    S.numericalCrossControl_toNew X.nodes_pos within cross, ?_⟩
  intro i u after ready good
  exact S.safeColumn_toNew X.nodes_pos within (safe i u after ready good)

/-- The good-window bounds at the safe interval length persist on the
fitted requests of a smaller chart. -/
theorem PlannedBounds.onShrink
    {Good : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k))}
    (bounds : PlannedBounds E (flagChartRegular E) X.core X.plan Good)
    (S : X.toFlagRawJet.ChartShrink E') :
    PlannedBounds E' (flagChartRegular E') (S.jet.toCore X.nodes_pos) (X.restrictPlan S)
      (fun R => Good (E'.fitChartRequest R)) :=
  PlannedBoundsWithin.onShrink bounds S

/-- When every ready column is safe, restriction keeps this property. -/
theorem PlannedBoundsAll.onShrink (bounds : PlannedBoundsAll E (flagChartRegular E) X.core X.plan)
    (S : X.toFlagRawJet.ChartShrink E') :
    PlannedBoundsAll E' (flagChartRegular E') (S.jet.toCore X.nodes_pos) (X.restrictPlan S) :=
  plannedBounds_univ_iff.mp ((bounds.toPlannedBounds (fun _ _ _ => univ)).onShrink S)

/-- The chart packet named by a plan trace inherits the estimates of the
dispersal at each of its finite requests. -/
theorem ChartFrameCohortPlanTrace.plannedChartBounds {V : Set (Space k)} {Q : ChartFramePacket G word E' V}
    (trace : ChartFrameCohortPlanTrace X Q) (bounds : PlannedBoundsAll E (flagChartRegular E) X.core X.plan) :
    PlannedChartBounds Q := by
  have transport (K : PacketCore (FlagLift F) F n b)
      (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest K R)
      (core : K = trace.shrink.jet.toCore X.nodes_pos) (same : HEq plan (X.restrictPlan trace.shrink)) :
      PlannedBoundsAll E' Q.regular K plan := by
    subst K
    obtain rfl := eq_of_heq same
    exact bounds.onShrink trace.shrink
  exact transport Q.core Q.data.plan trace.core trace.plan

#print axioms PlannedBoundsWithin.onShrink
#print axioms PlannedBounds.onShrink
#print axioms PlannedBoundsAll.onShrink
#print axioms ChartFrameCohortPlanTrace.plannedChartBounds

end Hilbert16.CleanRoom.JointGrowth
