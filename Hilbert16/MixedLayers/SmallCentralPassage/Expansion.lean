import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The leading small-slope expansion of the central function

The expansion domain of a cutoff `N`, a slack `ε` and a bin `p`: central points in the bin whose charge presentations
below `N` all extract at the root and at which the central function is within the expansion constant times
`e^{-(N - ε) A_L Re Z_i}` of its charge parts below `N`. The constant is the one supplied by the leading transition of
the retained low-charge residue sum on balls about the far fringe points, for requests whose side weight is scaled with
the depth (at least `max 1 (N / ε)` times `2 + fastExtraWeight g`).
Source: `08-mixed.tex:677–690,1216–1222`; `02-flags.tex:602–615`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Central points in the bin `p` at which every charge presentation below `N` extracts at the root. -/
def smallExpansionBase {G : MixedTreeCoefficients S} (P : MixedSmallPassage G) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (N : ℝ) (p : ℤ) : Set (ComplexSpace (n + k)) :=
  smallCentralDomain P κ ∩
    {x : ComplexSpace (n + k) |
      binModulus (fastExtension D) g.ratioNode x ∈ binRange p ∧
        ∀ (ν : ℝ) (hν : 0 ≤ ν),
          ν ∈ smallChargeSet S →
            ν < N →
              x ∈
                ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                      (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
                      (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
                      (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
                      (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
                        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).extractDomain
                  (0)}

/-- The sum of the charge parts below `N` in the bin `p`. -/
def smallExpansionSum {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (N : ℝ) (p : ℤ) (x : ComplexSpace (n + k)) : ℂ :=
  ∑ᶠ (ν : ℝ) (_ : ν ∈ {ν : ℝ | ν ∈ smallChargeSet S ∧ ν < N}),
    if hν : 0 ≤ ν then
      ((smallBasePres g (fastChartData A) ν hν).withRoomValue
            (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
            (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p)
            (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
            (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
              (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p))).chargePart
        x
    else 0

/-- The leading transition on balls about far fringe points with the expansion constant `K₁`: the balls of radius
`ε₀ (C₀ W)^{-(m+1)}` about far fringe points of the leading band lie in the expansion base of their bin and the
central function is there within `K₁ e^{-(N - ε) A_L Re Z_i}` of its charge parts below `N`. The bin of a ball is one
whose dyadic bin `[2^{p-1}, 2^{p+1}]` contains the ratio-node modulus of the center; the base asks the enlarged bin
`binRange p` on the whole ball. The requests' side weight is at least
`max 1 (N / ε) * (2 + (fastExtraWeight g + smallSlopeWeight g))`: the slope weight makes `Re W < σ Re L` at the fringe
points (side dominance makes `Re W / Re L` smaller than a fixed constant once its constant is chosen, `08-mixed.tex:202–204`;
`smallCentral_cover`), which the expansion base needs even for `N ≤ ε`; it is the extra weight of the small chart.
Source: `08-mixed.tex:202–204,677–690,1216–1222`; `02-flags.tex:602–618`. -/
def SmallTransitionBalls {G : MixedTreeCoefficients S} (P : MixedSmallPassage G) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (N ε K₁ : ℝ) : Prop :=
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
                                                x ∈ smallExpansionBase P g I κ word N p ∧
                                                  ‖smallCentralValue G A word x - smallExpansionSum g I κ word N p x‖ ≤
                                                    K₁ * Real.exp (-((N - ε) * g.leadingCoeff 0 *
                                                      (flagScales (fastExtension D) x (g.leadingNode 0)).re))

open Classical in
/-- The expansion constant of a cutoff and a slack. -/
def smallExpansionConstant {G : MixedTreeCoefficients S} (P : MixedSmallPassage G) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (N ε : ℝ) : ℝ :=
  if h : ∃ K₁, SmallTransitionBalls P g I κ word N ε K₁ then h.choose else 0

/-- The expansion domain of a cutoff, a slack and a bin. -/
def smallExpansionDomain {G : MixedTreeCoefficients S} (P : MixedSmallPassage G) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (N ε : ℝ) (p : ℤ) : Set (ComplexSpace (n + k)) :=
  {x | x ∈ smallExpansionBase P g I κ word N p ∧
    ‖smallCentralValue G A word x - smallExpansionSum g I κ word N p x‖ ≤
      smallExpansionConstant P g I κ word N ε *
        Real.exp (-((N - ε) * g.leadingCoeff 0 * (flagScales (fastExtension D) x (g.leadingNode 0)).re))}

theorem smallExpansionDomain_sub {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (N ε : ℝ) (p : ℤ) :
    smallExpansionDomain P g I κ word N ε p ⊆ smallExpansionBase P g I κ word N p := fun _ hx => hx.1

theorem smallExpansionDomain_bound {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (N ε : ℝ) (p : ℤ) :
    ∀ x ∈ smallExpansionDomain P g I κ word N ε p,
      ‖smallCentralValue G A word x - smallExpansionSum g I κ word N p x‖ ≤
        smallExpansionConstant P g I κ word N ε *
          Real.exp (-((N - ε) * g.leadingCoeff 0 * (flagScales (fastExtension D) x (g.leadingNode 0)).re)) :=
  fun _ hx => hx.2

/-- The transition on balls with the chosen constant. -/
theorem smallTransitionBalls_constant {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) (N ε : ℝ)
    (h : ∃ K₁, SmallTransitionBalls P g I κ word N ε K₁) :
    SmallTransitionBalls P g I κ word N ε (smallExpansionConstant P g I κ word N ε) := by
  unfold smallExpansionConstant
  rw [dif_pos h]
  exact h.choose_spec

end Hilbert16.MixedLayers
