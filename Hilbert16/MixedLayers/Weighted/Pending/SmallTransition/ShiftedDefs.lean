import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The leading small-slope transition at shifted points
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The leading small-slope transition at shifted points: on the balls of `SmallTransitionBalls` about far fringe points,
every ball point lies in the expansion base, and for every shift `v` of the clocks and the coefficient point of size
`< ρ` the shifted mixed point lies where the tree output is holomorphic, the shifted small arguments of every charge
below `N` lie in the joint wide room, and the tree output at the shifted point is within `K₁ e^{-(N - ε) A_L Re Z_i}` of
the sum of the shifted presentation values below `N`. Cauchy estimates in the shift turn this into the transition of
every word jet. Source: `08-mixed.tex:677–690,1130–1135,1216–1222`; `02-flags.tex:602–618`. -/
def SmallShiftedTransitionBalls {G : MixedTreeCoefficients S} (P : MixedSmallPassage G) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (N ε K₁ ρ : ℝ) : Prop :=
  ∃ (C₀ : ℝ) (ε₀ : ℝ),
    1 ≤ C₀ ∧
      0 < ε₀ ∧
        ∀ (W : PacketRequest m n k b),
          max 1 (N / ε) * (2 + (fastExtraWeight g + smallSlopeWeight g)) ≤ W.minimumSideWeight →
            ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus),
              ∃ (H : RateThreshold m),
                (∀ e ∈ H.comparisons, ChartComparison e) ∧
                  ∀ (T : PacketTest F n b W),
                    (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                      ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                        T.geometry.constant ≤ M →
                          T.geometry.bufferPower ≤ pw →
                            T.geometry.polylogPower ≤ pw →
                              (∀ (u : ℝ), T.geometry.error.value u ≤ εm.value u) →
                                ∀ (sign : Bool),
                                  ∀ z ∈ (T.geometry.room sign (g.leadingNode 0)).fringe,
                                    H.Ready T.path z.re →
                                      ∀ (p : ℤ) (Wb : ℝ),
                                        1 ≤ Wb →
                                          binModulus (fastExtension D) g.ratioNode (T.input z) ∈
                                            Set.Icc ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1)) →
                                            (∀ (l : Fin m),
                                                g.leadingNode 0 ≤ l →
                                                  ‖flagScales (fastExtension D) (T.input z) l‖ ≤ Wb) →
                                              ∀ x ∈ Metric.ball (T.input z) (ε₀ / (C₀ * Wb) ^ (m + 1)),
                                                x ∈ smallExpansionBase P g I κ [] N p ∧
                                                  ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < ρ →
                                                    (fastChartData A).point x + v ∈
                                                        mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ×ˢ
                                                          mixedSmallOuterBox G ∧
                                                      (∀ (ν : ℝ) (hν : 0 ≤ ν), ν ∈ smallChargeSet S → ν < N →
                                                        ((smallSlotShift g ν v.1
                                                              ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).1,
                                                            ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2),
                                                          fastCoefficientPoint (fastChartData A)
                                                              ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x).2 +
                                                            v.2) ∈
                                                          smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν false
                                                            p) ∧
                                                      ‖Function.uncurry (mixedSmallTreeOutput G)
                                                            ((fastChartData A).point x + v) -
                                                          ∑ᶠ (ν : ℝ) (_ : ν ∈ {ν : ℝ | ν ∈ smallChargeSet S ∧ ν < N}),
                                                            if hν : 0 ≤ ν then
                                                              smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν
                                                                false p
                                                                ((smallBasePres g (fastChartData A) ν hν).pointAt 0 x) v
                                                            else 0‖ ≤
                                                        K₁ * Real.exp (-((N - ε) * g.leadingCoeff 0 *
                                                          (flagScales (fastExtension D) x (g.leadingNode 0)).re))

end Hilbert16.MixedLayers
