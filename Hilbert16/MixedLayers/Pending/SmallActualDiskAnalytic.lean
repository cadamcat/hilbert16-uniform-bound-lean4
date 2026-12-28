import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.Mass
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–746`.

The ordinary weight and slow-exponential power are constant in h. If the slope group is empty the finite regularized sum is0. Otherwise P.disk_inside for the doubled disk contains the requested closed disk, so restrict W.analytic to it and multiply by the constants.
Constants: radius rho/(1+mass), with the existing factor-two margin; no common disk for the infinite sum. -/
theorem mixedSmall_actualTerm_disk_analytic {S : MixedSpec} (P : MixedSmallDiskControl S) (W : MixedSmallRegularComponents S) :
    ∀ ν l i (y : ℂ × MixedCoefficientPoint S),
    AnalyticOnNhd ℂ (fun h => mixedSmallActualTerm S ν l i (h, y))
      (Metric.closedBall (0 : ℂ) (mixedSmallRatioRadius S / (1 + (i.2.mass : ℝ)))) := by
  classical
  intro ν l i y
  rcases i with ⟨m, T⟩
  by_cases hcharge : ν ∈ mixedMainCharges T.cost 0
  · let B := mixedSmallSlopeIndex S ν m
    by_cases hgroup : (mixedSlopeGroup T.cost 0 ν B).Nonempty
    · have hden : 0 < 1 + (T.mass : ℝ) := by positivity
      have hdouble : mixedSmallRatioRadius S / (1 + (T.mass : ℝ)) ≤
          (2 * mixedSmallRatioRadius S) / (1 + (T.mass : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith [P.radius_positive]) hden.le
      have hreg : AnalyticOnNhd ℂ (fun h => mixedSmallRegularized S ν T B l h)
          (Metric.closedBall (0 : ℂ) (mixedSmallRatioRadius S / (1 + (T.mass : ℝ)))) :=
        (W.analytic ν T B l).mono
          (Set.Subset.trans (Metric.closedBall_subset_closedBall hdouble)
            (P.disk_inside T ν B hgroup))
      have hweight : AnalyticOnNhd ℂ (fun _ : ℂ => T.weight y.2)
          (Metric.closedBall (0 : ℂ) (mixedSmallRatioRadius S / (1 + (T.mass : ℝ)))) :=
        analyticOnNhd_const
      have hslow : AnalyticOnNhd ℂ (fun _ : ℂ => y.1 ^ m)
          (Metric.closedBall (0 : ℂ) (mixedSmallRatioRadius S / (1 + (T.mass : ℝ)))) :=
        analyticOnNhd_const
      simpa [mixedSmallActualTerm, hcharge, B] using (hweight.mul hreg).mul hslow
    · have hgroup_empty : mixedSlopeGroup T.cost 0 ν B = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hgroup
      simpa [mixedSmallActualTerm, hcharge, B, mixedSmallRegularized, hgroup_empty] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ))
          (Metric.closedBall (0 : ℂ) (mixedSmallRatioRadius S / (1 + (T.mass : ℝ)))))
  · simpa [mixedSmallActualTerm, hcharge] using
      (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ))
        (Metric.closedBall (0 : ℂ) (mixedSmallRatioRadius S / (1 + (T.mass : ℝ)))) )

end Hilbert16.MixedLayers
