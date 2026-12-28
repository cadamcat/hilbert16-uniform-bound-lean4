import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChart
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Dispersal
/-!
# Packets of small slopes

When the first clock leads (`W/L → 0`), the exact residue formula separates every collision cluster
of main charge `A` into the pole values `A + B δ`, `δ = W/L`: the terms are the separated residue
terms at slope `0`, `e^{-AL - BW} L^l δ^e`. For a fixed `A` infinitely many slopes `B` occur, and the
Taylor radius in `δ` of the outside factors `(A_j - A + (B_j - B) δ)⁻¹` shrinks like `1/(1 + |B|)`, so
the packets retain the slopes below a moving cutoff comparable to `ε/|δ|` (frozen on fixed-factor
bins, interpolated by smooth weights), with `D = e^{-ω W}` as an additional small argument.

Source: `08-mixed.tex:519–770,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Small-slope packets obtained from the bin-weighted residue chart.
Source: `08-mixed.tex:519–770,1138–1225`. -/
theorem mixed_small_construction {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array =
      mixedTerminalArray (fun _ => mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A := by
  obtain ⟨X, hX⟩ := exists_mixedSmallWeightedChart G Q C hC word reg hreg A hA
  obtain ⟨P, hP⟩ := X.exists_construction
  exact ⟨P, hP.trans hX⟩

end Hilbert16.MixedLayers
