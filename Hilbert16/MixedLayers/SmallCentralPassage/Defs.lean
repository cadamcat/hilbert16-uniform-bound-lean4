import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.OneRateLayers.ChartRestriction
/-!
# The continued small-slope passage and the central function

For `c = W/L → 0` the passage is the sum of its ordered integration trees (each term a monomial weight times the
convolution of the gap exponentials, entire in the clocks) plus the free term `e^{-W} v_in` (damped) or `z_in`
(undamped). Integrating one fast factor per vertex on the polygon `0, S, L - S, L` (`S` a fixed multiple of `log |L|`)
bounds the trees on complex clocks with a large real part of `L`, a nearly nonnegative homogeneous action, monotone
damping on the middle side, and slope `W/L` small against every rate ratio; the sum is then holomorphic and bounded.
At real admitted clocks it is the actual transfer by the real tree expansion. The central function of the
small-damping pre-chart is the jet of this sum at the complex passage point.
Source: `08-mixed.tex:3–65,198–206,209–325,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The rates at slope zero: nonnegative intercepts, a nonnegative slope where the intercept vanishes, and fast
intercepts at least half the fast lower bound (the limits of the admitted rates along a sequence with `W/L → 0`).
Source: `08-mixed.tex:3–65,118–127`. -/
def MixedSmallZeroRates (S : MixedSpec) : Prop :=
  (∀ j, 0 ≤ S.left.intercept j ∧ (S.left.intercept j = 0 → 0 ≤ S.left.slope j)) ∧
  (∀ j, 0 ≤ S.right.intercept j ∧ (S.right.intercept j = 0 → 0 ≤ S.right.slope j)) ∧
  (∀ j ∈ S.left.fast, S.fastLower / 2 ≤ (S.left.intercept j : ℝ)) ∧
  (∀ j ∈ S.right.fast, S.fastLower / 2 ≤ (S.right.intercept j : ℝ))

/-- Clocks of the small-slope passage: the polygon clocks of the fast passage (large real parts, the polygon offset
fits, nearly nonnegative homogeneous action, monotone damping on the middle side) with the slope `W/L` small against
the rate ratios, in modulus and in real part. Source: `08-mixed.tex:198–206,261–290`. -/
def mixedSmallClocks (S : MixedSpec) (T K δ : ℝ) : Set (ℂ × ℂ) :=
  {p | p ∈ mixedFastPolygonClocks T K δ ∧ ‖p.2‖ < δ * mixedSmallSlope S * ‖p.1‖ ∧
    p.2.re < δ * mixedSmallSlope S * p.1.re}

/-- The inner coefficient box of the small-slope passage: the tree-coefficient room. -/
def mixedSmallInnerBox {S : MixedSpec} (G : MixedTreeCoefficients S) : Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S G.amplitude G.inputRadius G.parameterRadius

/-- The outer coefficient box of the small-slope passage: twice the tree-coefficient room (the tree weights are
holomorphic and majorized on four times it). -/
def mixedSmallOuterBox {S : MixedSpec} (G : MixedTreeCoefficients S) : Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S (2 * G.amplitude) (2 * G.inputRadius) (2 * G.parameterRadius)

/-- The tree output: the free term plus the sum of the ordered trees at complex clocks.
Source: `08-mixed.tex:305–325`. -/
def mixedSmallTreeOutput {S : MixedSpec} (G : MixedTreeCoefficients S) (p : ℂ × ℂ) (x : MixedCoefficientPoint S) : ℂ :=
  mixedFreeOutput S p.2 x + ∑' T : OrderedMixedTree S, T.term p.1 p.2 x

/-- The continued small-slope passage: the tree series converges, and its sum is holomorphic and bounded, on the outer
clocks and the outer coefficient box. Source: `08-mixed.tex:209–325` (`lem:mixed-actual`). -/
structure MixedSmallPassage {S : MixedSpec} (G : MixedTreeCoefficients S) where
  threshold : ℝ
  offset : ℝ
  offset_large : 1 ≤ offset
  threshold_large : 64 * offset + 68 ≤ threshold
  summable : ∀ q ∈ mixedSmallClocks S (threshold / 2) (offset / 2) 17 ×ˢ mixedSmallOuterBox G,
    Summable (fun T : OrderedMixedTree S => T.term q.1.1 q.1.2 q.2)
  analytic : AnalyticOnNhd ℂ (Function.uncurry (mixedSmallTreeOutput G))
    (mixedSmallClocks S (threshold / 2) (offset / 2) 17 ×ˢ mixedSmallOuterBox G)
  outputBound : ℝ
  output_bounded : ∀ p ∈ mixedSmallClocks S (threshold / 2) (offset / 2) 17, ∀ x ∈ mixedSmallOuterBox G,
    ‖mixedSmallTreeOutput G p x‖ ≤ outputBound

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The central domain: ordinary part in the inner chart ball and complex clocks in the inner clocks of the passage.
Source: `08-mixed.tex:209–305,1138–1155`. -/
def smallCentralDomain {G : MixedTreeCoefficients S} (P : MixedSmallPassage G) {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) : Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) κ.radius ∧
    ((fastChartData A).point x).1 ∈ mixedSmallClocks S P.threshold P.offset 1}

/-- The central value: the jet of the tree output at the complex passage point. Source: `08-mixed.tex:209–325,1140–1151`. -/
def smallCentralValue (G : MixedTreeCoefficients S) (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)) :
    ComplexSpace (n + k) → ℂ :=
  fun x => mixedOutputJet C (Function.uncurry (mixedSmallTreeOutput G)) word ((fastChartData A).point x)

/-- The free inputs at which every real point of the restricted chart ball lies in the central domain (an open set). -/
def smallFreeDomain {G : MixedTreeCoefficients S} (P : MixedSmallPassage G) {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G) : Set (Space k) :=
  interior {s | s ∈ D.freeDomain ∧ ∀ t ∈ Metric.ball b ((fastExtension D).restrict κ.radius κ.radius_pos).radius,
    complexify (Fin.append t s) ∈ smallCentralDomain P κ}

end Hilbert16.MixedLayers
