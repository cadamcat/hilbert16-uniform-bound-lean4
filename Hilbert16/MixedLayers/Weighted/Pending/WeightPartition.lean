import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitSymbols.Jets
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.TransitionDefs
/-!
# Local form and jets of bin-weighted sums
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A)

/- Proof sketch. `X.weight p x = binWeight p (binModulus X.extension X.binNode x)` and `0 < binModulus` (`binOpen` lies in
`(0, ∞)`): `finsum_binWeight`. -/
/-- The bin weights sum to one at every point of positive bin modulus.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem finsum_weight {x : ComplexSpace (n + k)} (hx : 0 < binModulus X.extension X.binNode x) :
    ∑ᶠ p : ℤ, X.weight p x = 1 := by
  simpa [MixedWeightedChart.weight] using finsum_binWeight hx

end MixedWeightedChart

end Hilbert16.MixedLayers
