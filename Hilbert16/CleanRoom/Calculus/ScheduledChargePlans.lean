import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.CleanRoom.Calculus.AngularMeasuredChartReply
import Hilbert16.CleanRoom.Calculus.MixedChargeChartLeaf
import Hilbert16.CleanRoom.Calculus.ScheduledReadyChart
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite source classes of a charge chart -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.MixedLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The analytic charge chart has empty source lists, so unit
precision serves every finite inventory.
Source: `04-calculus.tex:95–127,407–429`; `08-mixed.tex:438–517,1138–1423`. -/
theorem charge_measuredReadyPlans (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    (harray : array = X.array) :
    MeasuredReadyPlans X.extension ((X.jet array).toCore X.nodes_pos) (X.plan array) := by
  refine ⟨fun _ => rfl, fun _ _ => ⟨1, one_pos, fun Rq _ _ => ⟨1, 1, le_rfl, ?_⟩⟩⟩
  intro O refines ι tests _ rooms seed
  obtain ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control, safe⟩ :=
    charge_plannedBounds X array harray Rq O refines tests rooms seed
  exact ⟨Ev, Db, rate, join, lift, frame, truncations, backgrounds, cutoffs, control,
    fun i u after ready _ =>
      safe i u (((tests.test i).path_backstep.trans_eq (tests.test i).geometry_backstep.symm).trans_lt after) ready⟩

#print axioms charge_measuredReadyPlans

end Hilbert16.CleanRoom.JointGrowth
