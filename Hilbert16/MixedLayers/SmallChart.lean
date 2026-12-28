import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChartConstruction
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.GeometricMoments
/-!
# Weighted charts of small slopes

The main-charge residue recipe is fixed at slope zero. Retain the slopes below a small proportional
cutoff on fixed-factor bins of the ratio modulus; replace them by full sums and optimal inverse-ratio
polynomials at the ratio fringe. The numerical cutoffs cease to enter after the first index of the
inverse-ratio monomial. Source: `08-mixed.tex:519–770,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The small-slope producer for a weighted chart with the prescribed residue array.
Source: `08-mixed.tex:525–553,677–770,1138–1225`.

The chart's leading node is that of `L`; its bin node is that of the logarithm of `L/W`.
Before the first of the damping and ratio transitions the source cost is
`exp(Re f_i) cos(Im f_n)`; after the ratio transition it is `exp(Re f_k)`.
The C-infinity partition is the dyadic partition of the ratio modulus. -/
theorem exists_mixedSmallWeightedChart {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∃ X : MixedWeightedChart word A, X.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A := by
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 0 reg
    (by simpa [unbalancedMixedOrder] using hreg) hA
  obtain ⟨X, harray, _⟩ := exists_mixedSmallWeightedChart_over_geometry G Q C hC word reg hreg A hA g
  exact ⟨X, harray⟩

end Hilbert16.MixedLayers
