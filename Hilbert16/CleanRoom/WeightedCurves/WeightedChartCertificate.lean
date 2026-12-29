import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.WeightedCurves.WeightedChartPlans
import Hilbert16.CleanRoom.WeightedCurves.WeightedPlannedBounds
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.CleanRoom.Calculus.PlannedRequests
/-! # The certificate of the packet of a weighted chart

The packet of the dispersal of a weighted chart in its chart frame has the three facts of a chart packet
(`ChartCertificate`) once the chart has the pole sweeps along columns (`MixedWeightedChart.ColumnSweeps`, which the
small and fast constructions carry). Its plans have the laws of chart plans (`MixedWeightedChart.weightedPlan_*`). The
good sets of a request are the safe sets, at one detuning fixed with the request, of the real sweeps of the pole lattices
of the weighted labels of its working request (`MixedWeightedChart.goodSweeps`): on them the planned bounds have safe
columns (`MixedWeightedChart.weighted_plannedBounds` at the safe interval length of the controls), and they meet the slow
real curves of the core band by band (`GoodSweeps.meetsCurves`, in the box room of the chart).
Source: `08-mixed.tex:579–644,1138–1225,1285–1297`; `03-separation.tex:91–112,149–205`; `04-calculus.tex:90–158`. -/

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

/-- The plans of a weighted chart have the laws of chart plans. -/
theorem weightedPlan_laws : PlanLaws ((X.jet array).toCore X.nodes_pos) (X.plan array) where
  angles := X.weightedPlan_lowerAngles array
  closed := X.weightedPlan_closed array
  named := X.weightedPlan_named array
  items h := X.weightedPlan_sameItems array h
  listItems h := X.weightedPlan_sameListItems array h
  before h := X.weightedPlan_before array h
  floor := X.weightedPlan_floor array

end MixedWeightedChart

end Hilbert16.MixedLayers
