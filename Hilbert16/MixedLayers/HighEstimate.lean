import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterContribution
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedCollisionCluster
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedExactCosts
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.Pending.ContourHighSplit
import Hilbert16.MixedLayers.Pending.HighEstimatePieces
import Hilbert16.MixedLayers.SeparatedEstimate
/-!
# The high-residue estimate

The gap costs of a tree at a comparable point are `ν_j + β_j` with `β_j = B_j H/L`, and the
cluster contributions are the residues of the convolution kernel at the low charges. With
the detuning small for the cutoff, the perturbations are small relative to the charges, and
the cluster circles enclose exactly the poles of their charge: the low ones keep the gap of
the finitely many main costs below `2N + 1`, the high ones are far. The abstract high-pole
bound of nearly real costs concludes.

Source: `08-mixed.tex:345–437`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The high-residue estimate: the convolution minus the cluster contributions of main charge below `N` is
`O(K^{r+1}/r! e^{-(N - ε) Re L})` on a comparable domain (`lem:mixed-tree`: cap `Re s = -N'` and rays of angles `π ± κρ`
enclosing the high poles, `N' ∈ [2N, 3N]` separated from the finitely many low values; the low clusters are the circle
integrals `mixedClusterContribution` with the radius of `mixedReducedCluster`). The detuning is small for `N`: then the
cluster circles exclude the other poles, and the shifts `e^{-B_j H}` of the high poles stay within the slack `ε`. The bound
is claimed where `‖L‖ ≤ (Re L)^σ`, for every `σ`: on the logarithmic sector alone a cluster of charge just above `N` carries
`‖L‖^{|J| - 1}`, which `e^{ε Re L}` does not absorb (the source cuts at a gap threshold in `[2N, 3N]` and claims
`e^{-bN Re L}`, `08-mixed.tex:358–369`); the leading fringe lies in this polylogarithmic part. The detuning `H = W - c₀ L`
is small against `‖L‖` and its real part against `Re L` (`|δ| → 0` on the band and `|Re H| ≤ Re L/(2K₀)`, `08-mixed.tex:217–246`):
its imaginary part is not bounded by `Re L` when the clocks are separated; the poles still lie in the cone of angle `κρ`.
Source: `08-mixed.tex:345–437`. -/
theorem mixed_contour_high (D : MixedRoomData) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ S : MixedSpec, mixedRoomData S = D → ∀ c₀ : ℝ, 0 < c₀ →
      ((∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) →
      ((∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate c₀ j) ∧ ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate c₀ j) →
      ∃ T₀ κ₀ δ₀ : ℝ, 1 ≤ T₀ ∧ 0 < κ₀ ∧ 0 < δ₀ ∧
        ∀ (N ε : ℝ) (σ : ℕ), 0 < ε → ∃ L₁ KN δN : ℝ, 0 ≤ KN ∧ 0 < δN ∧
          ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
          L₁ ≤ p.1.re → ‖p.1‖ ≤ p.1.re ^ σ → ‖p.2 - (c₀ : ℂ) * p.1‖ ≤ δN * ‖p.1‖ →
          |(p.2 - (c₀ : ℂ) * p.1).re| ≤ δN * p.1.re →
          ‖exponentialConvolution (List.ofFn (mixedExactCosts T.cost p.1 p.2)) p.1 -
              ∑ ν ∈ (mixedMainCharges T.cost c₀).filter (· < N),
                mixedClusterContribution T.cost c₀ ν
                  (1 + ∑ j ∈ mixedCollisionCluster T.cost c₀ ν, ‖((T.cost j).2 : ℂ)‖ * ‖p.2 - (c₀ : ℂ) * p.1‖)
                  (p.1, p.2 - (c₀ : ℂ) * p.1)‖ ≤
            KN * (K ^ (T.eventCount + 1) / (T.eventCount.factorial : ℝ)) * Real.exp (-((N - ε) * p.1.re)) :=
  mixed_contour_high_split D

end Hilbert16.MixedLayers
