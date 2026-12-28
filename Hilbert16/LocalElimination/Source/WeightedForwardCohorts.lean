import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.WeightedCurves.ChartColumns
import Hilbert16.LocalElimination.Source.ForwardCohortRoom
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.MixedForwardRoom
import Hilbert16.LocalElimination.Source.PassiveRooms
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.WeightedCompatible
/-! # Forward free rooms of the selected weighted charts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.MixedLayers

variable {m n k a : ℕ} {K : ScalarKernel a} {F : FlagSignature m k}
  {b : Space n} {D : RealFlagCoordinates F n b} {S : MixedSpec}

/-- The fast-damping array and the forward coverage of its free room come
from the same weighted chart used to produce the smaller packets.
Source: 04-calculus.tex:90–158; 08-mixed.tex:918–1225. -/
theorem mixedFast_forwardPlanSource (damped : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    (C : MixedCertificate K S) (compatible : (mixedDampedSize G Φ).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (order : reg.order = .gt)
    (A : PrimitiveFlagMap (.mixed S C) D) (regime : mixedRegime A = reg) :
    ChartFramedWithForwardPlanSource A word
      (mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A) := by
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 1 reg
    (by simpa [unbalancedMixedOrder] using order) regime
  obtain ⟨X, array, _, _, _, _, _, sweeps, κ, passage, free⟩ :=
    exists_mixedFastWeightedChart_over_geometry_with_passage_columns
      damped G Q Φ C compatible word reg order A regime g
  rw [← array]
  apply weighted_forwardPlanSource X (.fast damped G Φ compatible (regime ▸ order)) sweeps
  · intro l old keep parent
    rw [free]
    exact PrimitiveRooms.fast_slice passage κ keep parent
  intro parent
  rw [free]
  exact fastMixed_forwardFreeSet passage κ parent

/-- The small-slope array and the forward coverage of its free room come
from the same weighted chart used to produce the smaller packets.
Source: 04-calculus.tex:90–158; 08-mixed.tex:519–770,1138–1225. -/
theorem mixedSmall_forwardPlanSource (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (C : MixedCertificate K S) (compatible : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (order : reg.order = .lt)
    (A : PrimitiveFlagMap (.mixed S C) D) (regime : mixedRegime A = reg) :
    ChartFramedWithForwardPlanSource A word
      (mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A) := by
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 0 reg
    (by simpa [unbalancedMixedOrder] using order) regime
  obtain ⟨X, array, _, _, _, _, _, sweeps, κ, passage, free⟩ :=
    exists_mixedSmallWeightedChart_over_geometry_with_passage_columns
      G Q C compatible word reg order A regime g
  rw [← array]
  apply weighted_forwardPlanSource X (.small G compatible (regime ▸ order)) sweeps
  · intro l old keep parent
    rw [free]
    exact PrimitiveRooms.small_slice passage κ keep parent
  intro parent
  rw [free]
  exact smallMixed_forwardFreeSet passage κ parent

/-- The actual fast-damping plan supplies the forward cohort. -/
theorem mixedFast_forwardFreeRoomCohort (damped : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    (C : MixedCertificate K S) (compatible : (mixedDampedSize G Φ).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (order : reg.order = .gt)
    (A : PrimitiveFlagMap (.mixed S C) D) (regime : mixedRegime A = reg) :
    ForwardFreeRoomCohort A word
      (mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A) :=
  (mixedFast_forwardPlanSource damped G Q Φ C compatible word reg order A regime).forwardCohort

/-- The actual small-slope plan supplies the forward cohort. -/
theorem mixedSmall_forwardFreeRoomCohort (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (C : MixedCertificate K S) (compatible : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (order : reg.order = .lt)
    (A : PrimitiveFlagMap (.mixed S C) D) (regime : mixedRegime A = reg) :
    ForwardFreeRoomCohort A word
      (mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A) :=
  (mixedSmall_forwardPlanSource G Q C compatible word reg order A regime).forwardCohort

#print axioms mixedFast_forwardPlanSource
#print axioms mixedSmall_forwardPlanSource
#print axioms mixedFast_forwardFreeRoomCohort
#print axioms mixedSmall_forwardFreeRoomCohort

end Hilbert16.LocalElimination
