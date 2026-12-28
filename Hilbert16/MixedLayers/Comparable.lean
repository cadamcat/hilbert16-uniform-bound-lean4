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
import Hilbert16.MixedLayers.ChartExistence
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableInstance
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.ComparableAdmissible
import Hilbert16.MixedLayers.Pending.SeparatedAdmissible
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Separated
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartDispersal
/-!
# Mixed packets at comparable slopes

With proportional clocks the recipe is the cluster recipe of the tree
expansion, differentiated along the ambient word; its packets are built by the
mixed flag dispersal. Without proportionality the separated residue formula
gives exact shifts `e^{-νL - BH}` with powers of `L` and of the inverse
detuning.

Source: `08-mixed.tex:209–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Packets of the cluster recipe along every comparable proportional flag substitution: the
chart choice is a charge chart (central value the actual passage through the leading band,
presentations per charge with the clock-weighted exponentials `Z_i^p e^{-νL}`, the inverse clock and
the ratio slots, and the analytic facts of the dispersal), whose flag dispersal gives the packets.
Source: `08-mixed.tex:209–517,1138–1225`. -/
theorem mixed_comparable_proportional_construction {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (hprop : reg.proportional = true)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array =
      mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S reg.ratio)).restrict C) A := by
  obtain ⟨X⟩ := exists_mixedComparableChart G Q C hC word reg hreg hprop A hA
  exact (X.toChargeChart hC).exists_construction

/-- Comparable slopes without proportional clocks: the detuning `H = W - c₀ L` is a
primary combination with a later leading node; the separated residue formula
(`MixedClusterCalculus.separated`, distinct `B` values of a cluster) gives exact
shifts `e^{-νL - BH}`, boundedly many powers of `L` and `δ⁻¹ = L H⁻¹`, and the Taylor
coefficients in `δ` of the analytic jets of the outside product; partial fractions
keep one detuning slope per monomial. Source: `08-mixed.tex:468–517`. -/
theorem mixed_comparable_separated {S : MixedSpec} (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .eq) (hprop : reg.proportional = false) :
    ∃ R : MixedTerminalRecipe a, ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
      (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap (.mixed S C) D), mixedRegime A = reg →
        MixedRecipeAdmissible R A ∧
          ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = mixedTerminalArray (fun _ => R) A := by
  refine ⟨(MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C, fun m n k F b D A hA =>
    ⟨mixedSeparatedRecipe_admissible G C (mixedTreeSize_compatible_bounds hC) word reg hreg hprop A hA,
      mixed_separated_construction G Q C hC word reg hreg hprop A hA⟩⟩

end Hilbert16.MixedLayers
