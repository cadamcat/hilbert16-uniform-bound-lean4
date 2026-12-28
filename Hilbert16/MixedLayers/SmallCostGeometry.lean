import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.InputCount
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.HomogeneousCostBound
import Hilbert16.MixedLayers.Pending.PrimaryLeadingLimit
import Hilbert16.MixedLayers.Pending.SmallCostGap
import Hilbert16.MixedLayers.Pending.SmallCostLattice
import Hilbert16.MixedLayers.Pending.SmallCostMain
import Hilbert16.MixedLayers.Pending.SmallCostMassSlope
import Hilbert16.MixedLayers.Pending.SmallModelLimit
import Hilbert16.MixedLayers.Pending.SmallNegativeCostSlope
import Hilbert16.MixedLayers.Pending.SmallOuterJetDisk
import Hilbert16.MixedLayers.Pending.SmallPoleDisk
import Hilbert16.MixedLayers.Pending.SmallRateData
import Hilbert16.MixedLayers.Pending.SmallReferenceRatio
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
/-! # Cost lattices and shrinking coefficient disks at small slopes -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

/-- The original model has zero limiting slope whenever its undamped substitution is unbalanced
with the first clock leading. Source: `08-mixed.tex:3–65,105–127`. -/
theorem mixedSmall_rateData_of_geometry {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {C : MixedCertificate K S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : MixedSmallRateData S := by
  apply mixedSmall_rateData S
  apply mixedSmall_model_limit_zero A
  apply mixedSmall_reference_ratio g
  intro j
  exact primaryCombination_leading_limit (A.primary (g.primaryIndex j)) (g.leadingNode j)
    (g.leading_pos j) (g.leading_before j)

/-- Lattice, mass, one-sided slope and fast gap bounds of the original costs.
Source: `08-mixed.tex:306–358,529–565,737–746`. -/
theorem mixedSmallCostControl {S : MixedSpec} (R : MixedSmallRateData S) :
    MixedSmallCostControl S where
  denominator_positive := (mixedTree_cost_common_denominator S).1
  lattice := (mixedTree_cost_common_denominator S).2
  mass_slope := mixedSmall_cost_mass_slope S
    (fun T g => (mixedTree_homogeneousCost_bound T g).2)
  negative_slope := mixedSmall_cost_negative_slope R
  main_nonnegative := fun T => (mixedSmall_mainCost_bounds R T).1
  main_pair := fun T => (mixedSmall_mainCost_bounds R T).2
  main_gap := (mixedSmall_cost_lattice_gap S (mixedTree_cost_common_denominator S).1
    (mixedTree_cost_common_denominator S).2).1
  slope_gap := (mixedSmall_cost_lattice_gap S (mixedTree_cost_common_denominator S).1
    (mixedTree_cost_common_denominator S).2).2

/-- Holomorphic retained components on explicit mass-dependent ratio disks. The original reciprocal
product is retained in the bound for the later sorted-cost estimate.
Source: `08-mixed.tex:546–565,737–746`. -/
theorem mixedSmallDiskControl {S : MixedSpec} (R : MixedSmallResidueCalculus)
    (J : MixedSmallCostControl S) : MixedSmallDiskControl S := by
  have hD : 0 < (mixedRateDenominator S : ℝ) := by exact_mod_cast J.denominator_positive
  have hinside : ∀ (T : OrderedMixedTree S) ν B,
      (mixedSlopeGroup T.cost 0 ν B).Nonempty →
      Metric.closedBall (0 : ℂ) (2 * mixedSmallRatioRadius S / (1 + (T.mass : ℝ))) ⊆
        mixedSmallPoleRoom T.cost 0 ν B := by
    intro T ν B hg h hh j hj
    have hm := ((mixedSmall_pole_disk_margin J).2 T ν B hg h
      (mem_closedBall_zero_iff.mp hh) j hj).1
    have hpos : 0 < (1 : ℝ) / (2 * (mixedRateDenominator S : ℝ)) := by positivity
    intro hz
    rw [hz, norm_zero] at hm
    exact (not_le_of_gt hpos) hm
  refine
    { radius_positive := (mixedSmall_pole_disk_margin J).1
      denominator_margin := (mixedSmall_pole_disk_margin J).2
      disk_inside := hinside
      outerJet_bound := ?_
      component_analytic := ?_ }
  · intro T ν B hg u h hh
    exact mixedSmall_outerJet_disk_bound R J T ν B u h
      (fun j hj => ((mixedSmall_pole_disk_margin J).2 T ν B hg h hh j hj).1)
  · intro T ν B hg l k
    exact (R.component_analytic T.cost 0 ν B l k).mono (hinside T ν B hg)

end Hilbert16.MixedLayers
