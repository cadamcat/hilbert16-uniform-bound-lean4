import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixValueSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixValueSmoothEarly
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Smoothness of the prefix functions of the atlas's chart data

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

After the leading band the prefix functions of the chart data of the stable atlas are real analytic on their domains:
on the weighted bands through the bidisk estimates, after the first index of the inverse leading clock because the
inverse-clock sum is finite there. Source: `07-regular.tex:459–526`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S}

/-- The chart data of the stable atlas have smooth prefix functions. Source: `07-regular.tex:459–526`. -/
theorem stablePrefixSmooth_chartData (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    (A : PrimitiveFlagMap (.stable S C) D) : StablePrefixSmooth X C word (stableChartData A) := by
  intro j hj α hl
  by_cases hσ : j ≤ stableInverseIndex A
  · exact contDiffOn_stablePrefixValue_early X C word A j hj α hl hσ
  · exact contDiffOn_stablePrefixValue_late X C word (stableChartData A) j hj α (Nat.lt_of_not_le hσ)

end Hilbert16.OneRateLayers
