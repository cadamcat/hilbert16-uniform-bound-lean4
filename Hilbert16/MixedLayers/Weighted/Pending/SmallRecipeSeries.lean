import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff
import Hilbert16.MixedLayers.Weighted.Pending.SmallFlagEvaluation
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotForm
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.FormalArray
/-!
# Flag evaluations of the word jets of the small-damping stage-true values

After the bin transition the flag evaluation of the word jet of the small-damping presentation value of a charge `ν`
at bin `p` has, at every exponent, the coefficient of the selected terms of the word jet of the separated recipe at
slope `0`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

open Classical in
/-- After the bin transition, at every exponent the flag evaluation of the word jet of the small-damping presentation
value of a charge `ν` at bin `p` has the coefficient of the selected terms of the word jet of the separated recipe at
slope `0`. Source: `08-mixed.tex:468–517,525–553,691–705,737–768,1130–1135,1166–1183,1366–1408`;
`07-regular.tex:478–509`. -/
theorem smallValue_true_flagEvaluation_coeff {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (sign : Bool) (e : Space m) :
    ((smallBasePres g (fastChartData A) ν hν).flagEvaluation
        (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p)).coeff (exponentOfCoordinates m e) =
      ∑ᶠ q : ℕ, if SmallRecipeJetSelected S ν (fastGevreyDegree κ.gevrey p) word.length q then
        (mixedTerm (mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0)) A sign q).coeff (exponentOfCoordinates m e)
      else 0 :=
  smallValue_true_flagEvaluation_coeff_aux g G I κ word ν hν p sign e

end Hilbert16.MixedLayers
