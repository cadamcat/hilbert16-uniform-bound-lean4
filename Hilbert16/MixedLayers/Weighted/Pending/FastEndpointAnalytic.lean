import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- (R9: the field `MixedFastConstants.endpoint_analytic` exists; this is that field.) Proof sketch. Needs one more field of the constants, beside `κ.endpoint_gevrey` (same producer, same radii): analyticity of
the endpoint inverse-slope coefficients on twice the state and parameter radii. The producer has it from the analytic clause of
`fastEndpoint_gevrey` (`Weighted/Pending/FastEndpointGevrey.lean`) at radii inside the damped size, exactly as for the bound
clause. With that field the statement is the field. -/
/-- The endpoint inverse-slope coefficients are holomorphic on twice the state and parameter radii of the constants.
Source: `08-mixed.tex:1009–1022,1073–1137`. -/
theorem fastConstants_endpoint_analytic {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 1}
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    ∀ (degree ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
      AnalyticOnNhd ℂ (fastEndpointInfinityCoefficient S degree ell q μ)
        {v : FastEndpointOrdinaryPoint S | ‖v.1‖ < 2 * κ.state ∧ ‖v.2 - complexify S.parameterCenter‖ < 2 * κ.parameter} :=
  κ.endpoint_analytic

end Hilbert16.MixedLayers
