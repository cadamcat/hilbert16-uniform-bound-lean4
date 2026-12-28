import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastConstruction
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.OneRateLayers.ChartFrame
/-!
# Fast-damping packets in chart frames
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As `mixed_fast_construction` (`MixedLayers/FastConstruction.lean:43`):
`obtain ⟨X, hX⟩ := exists_mixedFastWeightedChart h G Q Φ C hC word reg hreg A hA`; the weighted
chart dispersal `X.dispersal X.array rfl` (`MixedLayers/Weighted/Dispersal.lean:79`) has
`chartFramed` (`OneRateLayers/ChartFrame.lean`) for `X.array`, and `hX` rewrites it to the target.
Source: `08-mixed.tex:771–1225`; `04-calculus.tex:90–158`. -/
/-- The fast-damping terminal arrays are realized in every chart frame inside an own one.
Source: `08-mixed.tex:771–1225`; `11-counting.tex:838–871`. -/
theorem mixed_fast_chartFramed {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ChartFramed A word
      (mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A) := by
  obtain ⟨X, hX⟩ := exists_mixedFastWeightedChart h G Q Φ C hC word reg hreg A hA
  have hframe : ChartFramed A word X.array := (X.dispersal X.array rfl).chartFramed
  rw [hX] at hframe
  exact hframe

end Hilbert16.MixedLayers
