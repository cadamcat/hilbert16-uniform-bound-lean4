import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.LayerChartLeaf
import Hilbert16.CleanRoom.Calculus.LayerListAnswers
import Hilbert16.CleanRoom.Calculus.LayerPlanLaws
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ShrinkChartBounds
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerDispersal
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.PlanRoom
/-! # The estimates retained by the trace of a layer

The layer's canonical requests and safe column estimates belong to its
dispersal. They hold on the same core and fitted plans of each chart
packet selected from that dispersal.
Source: `04-calculus.tex:90–158,1107–1137`; `07-regular.tex:511–641`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
  {b : Space n} {D : RealFlagCoordinates F n b}

/-- A layer dispersal has closed plans and the estimates with every ready
column safe. -/
theorem layerDispersal_leaf (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (columns : NumericalChartColumnStructure (layerJet X C fit A word) (layerMap_nodes_pos A)
      (layerRequestPlan X C fit A word)) :
    DispersalLeaf (layerChartDispersal X C fit A word columns) := by
  refine ⟨?_, layer_plannedBoundsPremise X C fit A word _⟩
  exact ⟨layerRequestPlan_lowerAngles X C fit A word, layerRequestPlan_closed X C fit A word,
    layerRequestPlan_requirements X C fit A word, fun h => layerRequestPlan_sameItems X C fit A word h,
    fun h => layerRequestPlan_sameListItems X C fit A word h, fun h => layerRequestPlan_before X C fit A word h,
    0, 1, fun _ => ⟨⟨Nat.zero_le _, le_max_right _ _⟩, le_max_left _ _, le_rfl⟩⟩

#print axioms layerDispersal_leaf

end Hilbert16.CleanRoom.JointGrowth
