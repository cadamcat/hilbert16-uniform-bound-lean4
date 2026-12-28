import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FastEndpointTermAnalytic
import Hilbert16.MixedLayers.Pending.FastEndpointTermBound
import Hilbert16.MixedLayers.Pending.MixedCoefficientBoxOpen
import Hilbert16.MixedLayers.Pending.NormalSeriesFiniteDim
import Hilbert16.MixedLayers.Pending.NormalSeriesPi
/-! # Normal analyticity of the original endpoint charge grouping -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Regrouping a fixed inverse-slope coefficient preserves joint ordinary analyticity.
Source: `08-mixed.tex:1009–1022,1094–1118,1130–1135,1377–1400`. -/
theorem fastTerminalCoefficient_regular_from_data {S : MixedSpec} {degree ell q : ℕ} {rE rv reta : ℝ}
    (D : FastEndpointCoefficientData S degree ell q rE rv reta) (tau : ℚ) :
    AnalyticOnNhd ℂ (fastTerminalCoefficient S degree tau ell q) (mixedCoefficientBox S rE rv reta) := by
  have hnorm := fastEndpoint_weightedTerm_bound D tau
  have han := normalSeries_finiteDimensional_analytic_bound
    (fun d U hU f v hv hv0 hf hb => normalSeries_pi_analytic_bound hU f v hv hv0 hf hb)
    (isOpen_mixedCoefficientBox S rE rv reta) (fastEndpointWeightedTerm S degree tau ell q)
    (fun μ => D.majorant μ * rE ^ (additiveFastDegree μ.1 + additiveFastDegree μ.2)) D.summable
    (fun μ => mul_nonneg (D.nonnegative μ) (pow_nonneg D.amplitude_positive.le _))
    (fastEndpoint_weightedTerm_analytic D tau) hnorm
  have hfun : (fun x => ∑' μ : MixedFastIndex S × MixedFastIndex S,
      fastEndpointWeightedTerm S degree tau ell q μ x) = fastTerminalCoefficient S degree tau ell q := by
    funext x
    rfl
  exact hfun ▸ han.1

end Hilbert16.MixedLayers
