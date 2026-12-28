import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCostList
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedOutsideCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.NormalizedCircleIntegral
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `mixedClusterContribution`

One declaration of `Hilbert16.Blueprint.Elimination.MixedConvolution`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Analytic collision contribution. Detuning `H` stays an independent
ordinary argument, and the ratio in the outside product is exactly `H/L`.
Source: `08-mixed.tex:468–479`. -/
def mixedClusterContribution {r : ℕ} (cost : MixedCostList r) (c₀ ν radius : ℝ)
    (x : ℂ × ℂ) : ℂ :=
  Complex.exp (-(ν : ℂ) * x.1) *
    x.1 ^ ((mixedCollisionCluster cost c₀ ν).card - 1) *
      normalizedCircleIntegral radius (fun z =>
        Complex.exp z * mixedOutsideCluster cost c₀ ν (z / x.1) (x.2 / x.1) /
          (∏ j ∈ mixedCollisionCluster cost c₀ ν, (z + ((cost j).2 : ℂ) * x.2)))
