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
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedExistence
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartDispersal
/-!
# Packets of comparable slopes without proportional clocks

Source: `08-mixed.tex:209–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Packets of the separated recipe along every comparable flag substitution without proportional
clocks: as for proportional clocks (the same continued passage and central function up to the leading
node of `L`), with presentations per main charge `ν` whose clock slots are `Z_i^a Z_{i'}^s e^{-νL - BH}` for
the finitely many slopes `B` of `ν`, the inverse clocks `h₀ = 1/(A_L Z_i)`, `h_H = 1/(A_H Z_{i'})` and the
ratio slots of both clocks. Source: `08-mixed.tex:209–517,1138–1225`. -/
theorem mixed_separated_construction {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (hprop : reg.proportional = false)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array =
      mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C) A := by
  obtain ⟨X⟩ := exists_mixedSeparatedChart G Q C hC word reg hreg hprop A hA
  exact (X.toChargeChart hC).exists_construction

end Hilbert16.MixedLayers
