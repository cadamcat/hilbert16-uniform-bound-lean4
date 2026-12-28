import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Common imports of the small-damping pre-chart

The presentation data, constants and room facts of the small-damping pre-chart, imported by its field
statements. Source: `08-mixed.tex:519–770,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The presentation of a charge at a stage and a bin, with its room and value. -/
abbrev smallStagePres {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) : FlagPresentation (fastExtension D) :=
  (smallBasePres g (fastChartData A) ν hν).withRoomValue
    (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν st p)
    (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν st p)
    (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν st p)
    (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν st p)
      (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν st p))

end Hilbert16.MixedLayers
