import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.PrefixValueSmooth
import Hilbert16.OneRateLayers.Pending.PrefixValueSmoothEarly
/-!
# Smoothness of the prefix functions of the atlas's chart data

After the leading band the prefix functions of the chart data of the layer atlas are real analytic on their domains:
on the weighted bands through the bidisk estimates, after the first index of the inverse leading clock because the
inverse-clock sum is finite there. Source: `07-regular.tex:459–526`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S}

/-- The chart data of the layer atlas have smooth prefix functions. Source: `07-regular.tex:459–526`. -/
theorem layerPrefixSmooth_chartData (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.layer S C) D) : LayerPrefixSmooth X C word (layerChartData A) := by
  intro j hj α hl
  by_cases hσ : j ≤ layerInverseIndex A
  · exact contDiffOn_layerPrefixValue_early X C word A j hj α hl hσ
  · exact contDiffOn_layerPrefixValue_late X C word (layerChartData A) j hj α (Nat.lt_of_not_le hσ)

end Hilbert16.OneRateLayers
