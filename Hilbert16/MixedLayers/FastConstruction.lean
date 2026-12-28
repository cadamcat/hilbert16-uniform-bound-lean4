import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibility
import Hilbert16.MixedLayers.FastChartConstruction
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Dispersal
/-!
# Weighted charts of fast damping

The universal endpoint recipe is independent of numerical charge cutoffs. The input chart acts on
the first half, the joint identity identifies the two coordinates at the midpoint, and the output
chart acts on the second half. Frozen charge cutoffs and then inverse-ratio orders are interpolated
by smooth dyadic weights. Source: `08-mixed.tex:918–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The fast-damping producer for a weighted chart with the canonical full-chart array.
Source: `08-mixed.tex:791–815,918–1137,1138–1225`.

Use charge cutoff `N_p <= epsilon 2^p` with `epsilon < 1/256`, keeping the domain's margin
`64(N_p+1) < |c|`; use separate small arguments `D` and `LD`. The ratio-fringe replacement is
made before dispersing these arguments when their first index equals the ratio node. -/
theorem exists_mixedFastWeightedChart {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A := by
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 1 reg
    (by simpa [unbalancedMixedOrder] using hreg) hA
  obtain ⟨X, harray, _⟩ := exists_mixedFastWeightedChart_over_geometry h G Q Φ C hC word reg hreg A hA g
  exact ⟨X, harray⟩

/-- Packets obtained by dispersing a fast-damping weighted chart.
Source: `08-mixed.tex:1138–1225`. -/
theorem mixed_fast_construction {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedFastRecipe C)) A := by
  obtain ⟨X, hX⟩ := exists_mixedFastWeightedChart h G Q Φ C hC word reg hreg A hA
  obtain ⟨P, hP⟩ := X.exists_construction
  exact ⟨P, hP.trans hX⟩

end Hilbert16.MixedLayers
