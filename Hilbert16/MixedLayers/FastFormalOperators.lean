import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.BalancedProjectionNorm
import Hilbert16.MixedLayers.Pending.CompensatedDerivativeProduct
import Hilbert16.MixedLayers.Pending.CompensatedPrimitiveNorm
import Hilbert16.MixedLayers.Pending.CompensatedPrimitiveSpec
import Hilbert16.MixedLayers.Pending.DegreeWeightRadiusLoss
import Hilbert16.MixedLayers.Pending.DiagonalPrimitiveSpec
import Hilbert16.MixedLayers.Pending.ImbalanceDegreeBound
import Hilbert16.MixedLayers.Pending.OffPrimitiveNorm
import Hilbert16.MixedLayers.Pending.SnormDiagonalRadiusLoss
import Hilbert16.MixedLayers.Pending.StateZeroDerivativeProduct
/-! # Bounds for finite inverse-slope coefficient operations -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/-- The diagonal and state operators obey the bounds used by the formal equations.
Source: `08-mixed.tex:825–850,1084–1118`. -/
theorem fastFormalOperatorBounds (S : MixedSpec) : FastFormalOperatorBounds S := by
  refine ⟨?_, snorm_fastBalancedPart_le S, snorm_fastOffPrimitive_le S,
    fast_diagonal_primitive_spec S, stateCompensatedPrimitive_spec,
    jnorm_stateCompensatedPrimitive_le, ?_, ?_⟩
  · intro r R hr hrR
    obtain ⟨K, hK⟩ := degree_weight_radius_loss hr hrR
    refine ⟨fastImbalanceSize S * K, ?_⟩
    intro T f
    simpa only [ENNReal.coe_mul] using
      snorm_wderiv_of_weight_loss T r R (fastImbalanceSize S) K (imbW S)
        (norm_imbW_le_degree S) hK f
  · intro T hT w r hr g f
    exact jnorm_compensated_derivative_product_le hT w r hr g f
  · intro T hT w r hr g f
    exact snorm_stateZero_derivative_product_le hT w r hr g f

end Hilbert16.MixedLayers
