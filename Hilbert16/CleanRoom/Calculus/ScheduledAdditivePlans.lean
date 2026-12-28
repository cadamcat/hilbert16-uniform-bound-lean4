import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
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
import Hilbert16.CleanRoom.Calculus.AngularAdditivePlannedPrecision
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.ScheduledReadyChart
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite source classes of an additive primitive -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.AdditiveA

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

/-- The fixed depth of the independent words and the actual working
labels suffice for the additive source exponent.
Source: `04-calculus.tex:34–77,95–127`; `06-additive.tex:1436–1587`. -/
theorem additive_measuredReadyPlans (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) :
    MeasuredReadyPlans (additiveChartExtension G)
      ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word)) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro labels depth
  obtain ⟨precision, positive, serve⟩ := additive_plannedBounds_atItems hmodel X G word labels depth
  refine ⟨precision, positive, fun Rq limited bounded => ⟨precision, 1, le_rfl, ?_⟩⟩
  intro O refines ι tests _ rooms seed
  obtain ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
    serve Rq limited bounded O refines tests rooms seed
  exact ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control,
    fun i u after ready _ =>
      safe i u (((tests.test i).path_backstep.trans_eq (tests.test i).geometry_backstep.symm).trans_lt after) ready⟩

#print axioms additive_measuredReadyPlans

end Hilbert16.CleanRoom.JointGrowth
