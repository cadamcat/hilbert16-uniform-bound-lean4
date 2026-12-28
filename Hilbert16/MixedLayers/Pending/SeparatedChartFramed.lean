import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Separated
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedExistence
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartFrame
/-!
# Separated comparable packets in chart frames
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As `mixed_separated_construction` (`MixedLayers/Separated.lean:27`):
`obtain ⟨X⟩ := exists_mixedSeparatedChart G Q C hC word reg hreg hprop A hA`; the charge chart
`X.toChargeChart hC` has the chart dispersal `(X.toChargeChart hC).dispersal _ rfl`
(`MixedLayers/Charge/Dispersal.lean:78`), whose `chartFramed` (`OneRateLayers/ChartFrame.lean`)
realizes `(X.toChargeChart hC).array`, which is the target (the recipe of the regime is the restricted complex jet).
Source: `08-mixed.tex:468–517,1138–1225`; `04-calculus.tex:90–158`. -/
/-- The separated comparable terminal arrays are realized in every chart frame inside an own
one. Source: `08-mixed.tex:468–517,1138–1225`; `11-counting.tex:838–871`. -/
theorem mixed_separated_chartFramed {S : MixedSpec} (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S)
    (hC : (mixedTreeSize G).Compatible C) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .eq) (hprop : reg.proportional = false)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.mixed S C) D) (hA : mixedRegime A = reg) :
    ChartFramed A word
      (mixedTerminalArray (fun _ => (MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C) A) := by
  obtain ⟨X⟩ := exists_mixedSeparatedChart G Q C hC word reg hreg hprop A hA
  exact ((X.toChargeChart hC).dispersal _ rfl).chartFramed

end Hilbert16.MixedLayers
