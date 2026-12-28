import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.WeightedCurves.ChartColumns
import Hilbert16.CleanRoom.WeightedCurves.FastColumnSweeps
import Hilbert16.CleanRoom.WeightedCurves.SmallColumnSweeps
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SweepColumnDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FastSourceChart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SmallSourceChart
/-! # The real sweeps of the replayed weighted charts

The small-slope and fast-damping replay charts use the lattice sweeps
of their own geometry and constants.
Source: `08-mixed.tex:611–631,1285–1297,1510–1528`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {K : ScalarKernel a} {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The selected small-slope replay has the real sweeps at its own constants. -/
theorem smallSourceChart_columnSweeps {G : MixedTreeCoefficients S}
    (P : MixedSmallPassage G) (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (compatible : (mixedTreeSize G).Compatible C) :
    (smallSourceChart P g I κ word compatible).ColumnSweeps :=
  fun ν hν j h₁ h₂ M pw εm => smallColumn_pole_sweeps g G κ ν hν j h₁ h₂ M pw εm

/-- The selected fast-damping replay has the real sweeps at its own constants. -/
theorem fastSourceChart_columnSweeps (h : S.damped = true) (P : MixedFastPassage S)
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) : (fastSourceChart h P g Φ κ word).ColumnSweeps := by
  intro ν hν j h₁ h₂ M pw εm
  obtain ⟨Cs, nonneg, far⟩ := fastColumn_pole_sweeps h g Φ κ ν hν j h₁ h₂ M pw εm
  refine ⟨Cs, nonneg, fun Xv V => ?_⟩
  obtain ⟨H, comparison, sweeps⟩ := far Xv V
  exact ⟨H, comparison, fun O T controlled _ => sweeps O T controlled⟩

#print axioms smallSourceChart_columnSweeps
#print axioms fastSourceChart_columnSweeps

end Hilbert16.MixedLayers
