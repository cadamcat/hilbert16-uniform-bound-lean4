import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The continued mixed passage at comparable slopes

At comparable slopes `W = (c₀ + δ) L` with `δ` small, the actual passage
continues holomorphically to a sector of complex clocks, uniformly on the
doubled coefficient box: for comparable or small slopes the polygon
`0, S, L - S, L` with `S = K log |L|` keeps the fast profiles integrable, and
Picard iteration contracts in a fixed state box. On the same domain the
ordered-tree expansion converges and represents it: the convolution of each
tree is bounded by its sorted-cost contour estimate and the factorial gain
pays the orderings.

Source: `08-mixed.tex:209–343,345–437`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The continued passage of a mixed field at a positive limiting slope `c₀`, on
complex comparable clocks and the doubled tree box of the input room: holomorphic,
bounded with a unit margin, equal to the actual transfer on admitted real
arguments of compatible certificates, and represented there by the ordered-tree
expansion. -/
structure MixedComparablePassage {S : MixedSpec} (G : MixedTreeCoefficients S) (c₀ : ℝ) where
  output : ℂ × ℂ → MixedCoefficientPoint S → ℂ
  threshold : ℝ
  slope : ℝ
  slope_positive : 0 < slope
  ratioRadius : ℝ
  ratioRadius_positive : 0 < ratioRadius
  analytic : AnalyticOnNhd ℂ (Function.uncurry output)
    (mixedComparableDomain c₀ threshold slope ratioRadius ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius))
  tree_expansion : ∀ p ∈ mixedComparableDomain c₀ threshold slope ratioRadius,
    ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius),
      HasSum (fun T : OrderedMixedTree S => T.term p.1 p.2 x) (output p x - mixedFreeOutput S p.2 x)
  real_identity : ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
    (mixedTreeSize G).Compatible C → ∀ x ∈ K.domain,
      let (L, W, _, _, _, _) := C.layout x
      ((L : ℂ), (W : ℂ)) ∈ mixedComparableDomain c₀ threshold slope ratioRadius →
        (K.transfer x : ℂ) = output ((L : ℂ), (W : ℂ)) (mixedKernelPoint C x)
  outerThreshold : ℝ
  outerSlope : ℝ
  outer_analytic : AnalyticOnNhd ℂ (Function.uncurry output)
    (mixedComparableDomain c₀ outerThreshold outerSlope (2 * ratioRadius) ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius))
  margin : ∀ p ∈ mixedComparableDomain c₀ threshold slope ratioRadius,
    Metric.ball p 1 ⊆ mixedComparableDomain c₀ outerThreshold outerSlope (2 * ratioRadius)
  outputBound : ℝ
  output_bounded : ∀ p ∈ mixedComparableDomain c₀ outerThreshold outerSlope (2 * ratioRadius),
    ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius), ‖output p x‖ ≤ outputBound


end Hilbert16.MixedLayers
