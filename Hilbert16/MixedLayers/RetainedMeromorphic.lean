import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.PolynomialGeometricLoss
import Hilbert16.MixedLayers.Pending.RealAffineAngle
import Hilbert16.MixedLayers.Pending.ReciprocalJetDerivative
import Hilbert16.MixedLayers.Pending.ReciprocalJetNorm
import Hilbert16.MixedLayers.Pending.RetainedAngularMargin
import Hilbert16.MixedLayers.Pending.RetainedComponent
import Hilbert16.MixedLayers.Pending.RetainedHighMargin
import Hilbert16.MixedLayers.Pending.RetainedJetFactorial
import Hilbert16.MixedLayers.Pending.RetainedJetRaw
import Hilbert16.MixedLayers.Pending.RetainedLatticeSafe
import Hilbert16.MixedLayers.Pending.RetainedPoleOrder
import Hilbert16.MixedLayers.Pending.RetainedProduct
import Hilbert16.MixedLayers.Pending.RetainedRealMargin
import Hilbert16.MixedLayers.Pending.RightSectorAffine
import Hilbert16.MixedLayers.Pending.SmallInnerJetBound
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCoefficientBounds
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallResidueDefs
/-! # Meromorphic residue bounds with a fixed pole order -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Separate the fixed low-cost pole loss from the common factorial event gain.
Source: `08-mixed.tex:529–675`. -/
theorem mixedRetainedMeromorphicControl {S : MixedSpec} (R : MixedSmallResidueCalculus)
    (J : MixedSmallCostControl S) : MixedRetainedMeromorphicControl S := by
  have hh := mixedRetained_high_margin J norm_real_add_nonneg_mul_rightSector
  have hp := mixedRetained_outer_product_bound explicitSortedProductCalculus J hh.2
  have hr := mixedRetained_outerJet_raw_bound R hh.2 hp
  have hj := mixedRetained_outerJet_factorial_bound hr polynomial_loss_le_geometric
  have hinner : ∀ ν : ℝ, 0 ≤ ν → ∀ (T : OrderedMixedTree S) B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty → ∀ k : ℕ, k ≤ mixedSmallClusterBound S ν →
      ‖iteratedDeriv k (mixedInnerFactor T.cost 0 ν B) 0 / (k.factorial : ℂ)‖ ≤
        mixedSmallInnerPrefactor S ν := by
    intro ν hν T B hg k hk
    exact mixedSmall_inner_jet_bound J
      (fun r U d hd q => reciprocalProductJet_eq_iteratedDeriv U d hd q)
      (fun r U d q => norm_reciprocalProductJet_le U d q) ν hν T B hg k hk
  exact
    { radius_positive := hh.1
      high_margin := hh.2
      product := hp
      jet := hj
      component := mixedRetained_component_bound J hj hinner
      pole_order := mixedRetained_prefactor_pole_order S
      angular := mixedRetained_angular_margin J norm_real_affine_mul_im_le
      real_margin := mixedRetained_real_margin J
      lattice_safe := mixedRetained_realGap_of_lattice_safe J }

end Hilbert16.MixedLayers
