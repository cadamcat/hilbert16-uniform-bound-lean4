import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.SmallPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The coefficient points of the doubled chart ball lie in the inner box of the small-slope passage.
Source: `08-mixed.tex:306–325,1138–1155`. -/
theorem smallConstants_passage_box {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) :
    ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedSmallInnerBox G := by
  intro w hw
  have hpt := κ.coefficient_cover w hw
  let β := mixedContourBase (mixedRoomData S)
  have hβ : (1 : ℝ) ≤ β := one_le_mixedContourBase (mixedRoomData S)
  have hden : 0 < (128 : ℝ) * β := by nlinarith [hβ]
  change fastCoefficientPoint (fastChartData A) w ∈ mixedCoefficientBox S
      (2 * G.amplitude / (128 * β)) (2 * G.inputRadius / (128 * β))
      (2 * G.parameterRadius / (128 * β)) at hpt
  change fastCoefficientPoint (fastChartData A) w ∈ mixedCoefficientBox S
      G.amplitude G.inputRadius G.parameterRadius
  rcases hpt with ⟨ha, hi, hs, hp⟩
  have htwo : (2 : ℝ) ≤ 128 * β := by nlinarith [hβ]
  have hdiv (r : ℝ) (hr : 0 < r) : 2 * r / (128 * β) ≤ r := by
    rw [div_le_iff₀ hden, mul_comm (2 : ℝ) r]
    exact mul_le_mul_of_nonneg_left htwo hr.le
  exact ⟨ha.trans_le (hdiv G.amplitude G.amplitude_positive),
    hi.trans_le (hdiv G.amplitude G.amplitude_positive),
    hs.trans_le (hdiv G.inputRadius G.input_positive),
    hp.trans_le (hdiv G.parameterRadius G.parameter_positive)⟩

end Hilbert16.MixedLayers
