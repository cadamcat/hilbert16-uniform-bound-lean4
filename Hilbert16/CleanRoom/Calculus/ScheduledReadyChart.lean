import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredChart
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOwnExtension
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RequestRooms.AngularRooms
/-! # Finite source classes on primitive charts with all columns safe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)}
  {E E' : FlagChartExtension C} {array : PairedArray m n b} {X : ChartDispersal G word array E}
  {V : Set (Space k)} {U : ChartFramePacket G word E' V}

/-- On an ordinary primitive chart it is enough to bound the source
precision for fixed working labels and word lengths.
Source: `04-calculus.tex:34–77,95–127`; `08-mixed.tex:1428–1437`. -/
def MeasuredReadyPlans (E : FlagChartExtension C) (P : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest P R) : Prop :=
  (∀ R, (plan R).working.derivatives = R.derivatives) ∧
  ∀ (labels : Finset (Bool × PacketLabel m)) (N : ℕ), ∃ floor : ℝ, 0 < floor ∧
    ∀ R, requestedMainLabels (plan R).working ⊆ labels → (plan R).working.derivatives.sup List.length ≤ N →
      ∃ source join : ℝ, floor ≤ source ∧
      PlannedBoundsWithinAtPrecision E (flagChartRegular E) P plan (fun _ _ _ => univ)
        (fun O => O.safeIntervalLength / 3) R source join

theorem MeasuredReadyPlans.onTrace (measured : MeasuredReadyPlans E X.core X.plan)
    (trace : ChartFrameCohortPlanTrace X U) :
    MeasuredReadyPlans E' U.core U.data.plan := by
  have move (P : PacketCore (FlagLift F) F n b)
      (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest P R)
      (core : P = trace.shrink.jet.toCore X.nodes_pos)
      (same : HEq plan (X.restrictPlan trace.shrink)) : MeasuredReadyPlans E' P plan := by
    subst P
    obtain rfl := eq_of_heq same
    refine ⟨fun R => measured.1 (E'.fitChartRequest R), ?_⟩
    intro labels N
    obtain ⟨floor, positive, read⟩ := measured.2 labels N
    refine ⟨floor, positive, fun R limited order => ?_⟩
    obtain ⟨source, join, low, bounds⟩ := read (E'.fitChartRequest R) limited order
    exact ⟨source, join, low, bounds.onShrink trace.shrink⟩
  exact move U.core U.data.plan trace.core trace.plan

theorem MeasuredReadyPlans.own (measured : MeasuredReadyPlans E' U.core U.data.plan)
    (plans : ChartPlans U) {K : PacketCore (FlagLift F) F n b} (chart : ServedChart K)
    (Z : FrameAtom K) (same : Z.core = U.core) :
    ∃ own : SweptOwnPlans chart Z U.growthBound, own.MeasuredItems := by
  obtain ⟨native, plan, _⟩ := plans.exists_ownPlanRequests Z same
  refine ChartFramePacket.measuredOwnPlans chart Z same native id (congrFun plan)
    (fun _ => GoodSweeps.empty chart.chart) (fun _ => subset_univ _) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun R => by rw [plan]; exact measured.1 R) ?_
  intro labels N
  obtain ⟨floor, positive, read⟩ := measured.2 labels N
  refine ⟨floor, positive, fun R limited order _ _ => ?_⟩
  rw [plan] at limited order
  obtain ⟨source, join, low, bounds⟩ := read R limited order
  refine ⟨source, join, low, ?_⟩
  intro O fit ι A angular rooms seed
  obtain ⟨Ev, B, precision, seam, lifts, frame, canon, background, cutoffs, cross, safe⟩ :=
    bounds O fit A angular rooms seed
  exact ⟨Ev, B, precision, seam, lifts, frame, canon, background, cutoffs, cross,
    fun i u after ready _ => safe i u after ready ⟨mem_univ _, fun _ _ _ _ _ _ => mem_univ _⟩⟩

#print axioms MeasuredReadyPlans.onTrace
#print axioms MeasuredReadyPlans.own

end Hilbert16.CleanRoom.JointGrowth
