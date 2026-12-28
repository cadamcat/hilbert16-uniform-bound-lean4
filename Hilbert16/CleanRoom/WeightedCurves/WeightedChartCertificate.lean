import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.ChartCertificate
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.WeightedCurves.WeightedChartPlans
import Hilbert16.CleanRoom.WeightedCurves.WeightedCurveSweeps
import Hilbert16.CleanRoom.WeightedCurves.WeightedPlannedBounds
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartFrameProvenance
import Hilbert16.RequestRooms.AngularRooms
/-! # The certificate of the packet of a weighted chart

The packet of the dispersal of a weighted chart in its chart frame has the three facts of a chart packet
(`ChartCertificate`) once the chart has the pole sweeps along columns (`MixedWeightedChart.ColumnSweeps`, which the
small and fast constructions carry). Its plans have the laws of chart plans (`MixedWeightedChart.weightedPlan_*`). The
good sets of a request are the safe sets, at one detuning fixed with the request, of the real sweeps of the pole lattices
of the weighted labels of its working request (`MixedWeightedChart.goodSweeps`): on them the planned bounds have safe
columns (`MixedWeightedChart.weighted_plannedBounds` at the safe interval length of the controls), and they meet the slow
real curves of the core band by band (`GoodSweeps.meetsCurves`, in the box room of the chart).
Source: `08-mixed.tex:579–644,1138–1225,1285–1297`; `03-separation.tex:91–112,149–205`; `04-calculus.tex:90–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (columns : X.ColumnSweeps) (array : PairedArray m n b)

/-- The good sweeps of a weighted chart at a request: the real sweeps of the pole lattices of the weighted labels of its
working request, along the slow real curves of the core. -/
def goodSweeps (R : PacketRequest m n k b) : GoodSweeps ((X.jet array).toCore X.nodes_pos) :=
  ⟨X.CurveSweepIndex array R, inferInstance, X.curveSweeps columns array R⟩

/-- The detuning of the good sets at a request: at most one half and at most the detuning up to which the good sweeps
meet the curves. -/
def goodDetuning (R : PacketRequest m n k b) : ℝ :=
  min (1 / 2) (X.goodSweeps columns array R).meetsCurves.choose

theorem goodDetuning_pos (R : PacketRequest m n k b) : 0 < X.goodDetuning columns array R :=
  lt_min (by norm_num) (X.goodSweeps columns array R).meetsCurves.choose_spec.1

theorem goodDetuning_le_half (R : PacketRequest m n k b) : X.goodDetuning columns array R ≤ 1 / 2 :=
  min_le_left _ _

/-- The good sets of the packet of a weighted chart: at each request the safe sets of its good sweeps at its detuning,
the same at every lift. -/
def goodSets : PacketRequest m n k b → (Bool → Fin m → FlagLift F) → Option (Fin m) → Set (Space (n + k)) :=
  fun R _ => (X.goodSweeps columns array R).sets (X.goodDetuning columns array R)

/-- The plans of a weighted chart have the laws of chart plans. -/
theorem weightedPlan_laws : PlanLaws ((X.jet array).toCore X.nodes_pos) (X.plan array) where
  angles := X.weightedPlan_lowerAngles array
  closed := X.weightedPlan_closed array
  named := X.weightedPlan_named array
  items h := X.weightedPlan_sameItems array h
  listItems h := X.weightedPlan_sameListItems array h
  before h := X.weightedPlan_before array h
  floor := X.weightedPlan_floor array

/-- **The planned bounds of a weighted chart are safe on its good sets.** -/
theorem weighted_plannedBoundsOn (harray : array = X.array) :
    PlannedBounds X.extension (flagChartRegular X.extension) ((X.jet array).toCore X.nodes_pos) (X.plan array)
      (X.goodSets columns array) := by
  intro R O refines ι Af _ rooms seed
  obtain ⟨Ev, Db, lift, frame, trunc, back, cut, cross, safe⟩ :=
    X.weighted_plannedBounds columns array harray R O refines Af rooms seed (X.goodDetuning columns array R)
      (X.goodDetuning_pos columns array R) (X.goodDetuning_le_half columns array R) O.safeIntervalLength
      O.safeIntervalLength_positive
  exact ⟨Ev, Db, lift, frame, trunc, back, cut, cross,
    fun i u start ready good => safe i u start ready good.column good.window⟩

/-- **The good sets of a weighted chart meet the slow real curves of its core**, band by band, in the box room, at
every length and the collar window constant of every request. -/
theorem goodSets_meetsCurves (R : PacketRequest m n k b) (length : ℝ) (hlength : 0 < length)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → FlagLift F) :
    MeetsCurves ((X.jet array).toCore X.nodes_pos) (fun f => X.goodSets columns array R (mark f)) X.boxRoom 2 length
      R.collarWindowConstant :=
  (X.goodSweeps columns array R).meetsCurves.choose_spec.2 _ (min_le_right _ _) X.boxRoom subset_rfl length
    R.collarWindowConstant hlength R.collarWindowConstant_positive.le

include columns in
/-- **The packet of a weighted chart is certified.** For a weighted chart with the pole sweeps along columns, the
packet of its dispersal in its own chart frame has its core and its array, and the three facts of a chart packet: chart
plans, planned bounds safe on the good sets of the curve sweeps, and those sets meeting the slow real curves.
Source: `08-mixed.tex:579–644,1138–1225,1285–1297`; `03-separation.tex:91–112,149–205`; `04-calculus.tex:90–158`. -/
theorem exists_chartCertificate (harray : array = X.array) :
    ∃ U : ChartFramePacket A word X.extension (X.dispersal array harray).freeDomain,
      U.core = (X.dispersal array harray).core ∧ U.core.tree.array = array ∧ ChartCertificate U := by
  obtain ⟨U, hcore, hplan, -, harr, -, -, -⟩ := (X.dispersal array harray).exists_chartFramePacket_with_core
  have transport : ∀ (core : PacketCore (FlagLift F) F n b)
      (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R),
      core = (X.dispersal array harray).core → HEq plan (X.dispersal array harray).plan →
      PlanLaws core plan ∧ PlannedBounds X.extension U.regular core plan (X.goodSets columns array) := by
    rintro core plan rfl same
    obtain rfl := eq_of_heq same
    exact ⟨X.weightedPlan_laws array, X.weighted_plannedBoundsOn columns array harray⟩
  obtain ⟨plans, bounds⟩ := transport U.core U.data.plan hcore hplan
  refine ⟨U, hcore, harr, (chartPlans_iff_planLaws U).mpr plans, X.goodSets columns array, bounds, ?_⟩
  intro R
  refine ⟨X.boxRoom, X.boxRoom_open, X.germ_mem_boxRoom, 2, fun length three _ mark => ?_⟩
  rw [hcore]
  exact X.goodSets_meetsCurves columns array R length (by linarith) mark

end MixedWeightedChart

#print axioms MixedWeightedChart.weightedPlan_laws
#print axioms MixedWeightedChart.weighted_plannedBoundsOn
#print axioms MixedWeightedChart.goodSets_meetsCurves
#print axioms MixedWeightedChart.exists_chartCertificate

end Hilbert16.MixedLayers
