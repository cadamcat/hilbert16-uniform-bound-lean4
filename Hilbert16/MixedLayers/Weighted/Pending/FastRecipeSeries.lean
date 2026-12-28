import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotForm
import Hilbert16.MixedLayers.Weighted.Pending.FastFlagEvaluation
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.Retest.FormalArray
/-!
# Flag evaluations of the word jets of the stage-true values

After the ratio transition the flag evaluation of the word jet of the presentation value of a natural charge `r` at
bin `p` has, at every exponent, the coefficient of the selected terms of the word jet of the endpoint recipe: the terms
of charge `r` whose recipe index has inverse-slope degree below the bin's truncation degree.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

open Classical in
/-- After the ratio transition, at every exponent the flag evaluation of the word jet of the presentation value of a
natural charge `r` at bin `p` has the coefficient of the selected terms of the word jet of the endpoint recipe.
Source: `08-mixed.tex:918–927,1009–1022,1130–1135,1166–1183,1366–1408`; `07-regular.tex:478–509`. -/
theorem fastValue_true_flagEvaluation_coeff (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (r : ℕ) (p : ℤ) (sign : Bool) (e : Space m) :
    ((fastBasePres g (fastChartData A) (fastOmega_pos S) (r : ℝ) (Nat.cast_nonneg r)).flagEvaluation
        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey (r : ℝ) true p)).coeff (exponentOfCoordinates m e) =
      ∑ᶠ q : ℕ, if FastRecipeJetSelected r (fastGevreyDegree κ.gevrey p) word.length q then
        (mixedTerm (mixedRecipeJet C.layout word (mixedFastRecipe C)) A sign q).coeff (exponentOfCoordinates m e)
      else 0 :=
  fastValue_true_flagEvaluation_coeff_aux h g Φ κ word r p sign e

end Hilbert16.MixedLayers
