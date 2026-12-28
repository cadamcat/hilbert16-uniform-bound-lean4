import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralDefs
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The leading fast-damping expansion of the central function

The expansion domain of a cutoff `N`, a slack `ε` and a bin `p`: central points in the bin whose charge
presentations below `N` all extract at the root and at which the central function is within the
expansion constant times `e^{-(N - ε) A_W Re Z_i}` of its charge parts below `N`. The constant is the one
supplied by the leading transition on balls about the far fringe points. The depth is measured at the leading scale
`A_W Re Z_i` of `W`; the tests' side weight is therefore scaled with the depth, at least `max 1 (N / ε)` times
`2 + fastExtraWeight g`, so that on the fringe the later nodes of `W` cost at most `ε / (4 N)` of that scale and a depth
in `Re W` is a depth at the leading scale up to the slack.
Source: `08-mixed.tex:677–690,918–1006`; `02-flags.tex:602–615`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Central points in the bin `p` at which every charge presentation below `N` extracts at the root. -/
def fastExpansionBase (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a))
    (N : ℝ) (p : ℤ) : Set (ComplexSpace (n + k)) :=
  fastCentralDomain P κ ∩
    {x : ComplexSpace (n + k) |
      binModulus (fastExtension D) g.ratioNode x ∈ binRange p ∧
        ∀ (ν : ℝ) (hν : 0 ≤ ν),
          ν ∈ fastChargeSet →
            ν < N →
              x ∈
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
                      (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
                      (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
                        p)
                      (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p)
                      (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
                        (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                          false p))).extractDomain
                  (0)}

/-- The sum of the charge parts below `N` in the bin `p`. -/
def fastExpansionSum {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a))
    (N : ℝ) (p : ℤ) (x : ComplexSpace (n + k)) : ℂ :=
  ∑ᶠ (ν : ℝ) (_ : ν ∈ {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N}),
    if hν : 0 ≤ ν then
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
            (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
            (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false
              p)
            (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p)
            (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
              (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
                false p))).chargePart
        x
    else 0

/-- The leading transition on balls about far fringe points with the expansion constant `K₁`: the
balls of radius `ε₀ (C₀ W)^{-(m+1)}` about far fringe points of the leading band lie in the expansion
base of their bin and the central function is there within `K₁ e^{-(N - ε) A_W Re Z_i}` of its charge
parts below `N`. The bin of a ball is one whose dyadic bin `[2^{p-1}, 2^{p+1}]` contains the ratio-node modulus
of the center; the base asks the enlarged bin `binRange p` on the whole ball. The requests' side weight is at least
`max 1 (N / ε) * (2 + fastExtraWeight g)`: the lemma holds for every fixed depth in `Re W`, and on the fringe the side
buffer turns `(N - ε / 2) Re W` into `(N - ε) A_W Re Z_i` up to a constant only for a side weight of this size (the
large fixed side weight of the barrier, chosen after the finite depth).
Source: `08-mixed.tex:677–690,918–1006,1216–1222`; `02-flags.tex:602–618,692–697`; `03-separation.tex:49–54,132–145`. -/
def FastTransitionBalls (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (N ε K₁ : ℝ) : Prop :=
  ∃ (C₀ : ℝ) (ε₀ : ℝ),
    1 ≤ C₀ ∧
      0 < ε₀ ∧
        ∀ (W : PacketRequest m n k b),
          max 1 (N / ε) * (2 + fastExtraWeight g) ≤ W.minimumSideWeight →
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
                                  ∀ z ∈ (T.geometry.room sign (g.leadingNode 1)).fringe,
                                    H.Ready T.path z.re →
                                      ∀ (p : ℤ) (Wb : ℝ),
                                        1 ≤ Wb →
                                          binModulus (fastExtension D) g.ratioNode (T.input z) ∈
                                            Set.Icc ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1)) →
                                            (∀ (l : Fin m),
                                                g.leadingNode 1 ≤ l →
                                                  ‖flagScales (fastExtension D) (T.input z) l‖ ≤ Wb) →
                                              ∀ x ∈ Metric.ball (T.input z) (ε₀ / (C₀ * Wb) ^ (m + 1)),
                                                x ∈ fastExpansionBase P g Φ κ word N p ∧
                                                  ‖fastCentralValue P A word x - fastExpansionSum g Φ κ word N p x‖ ≤
                                                    K₁ * Real.exp (-((N - ε) * g.leadingCoeff 1 *
                                                      (flagScales (fastExtension D) x (g.leadingNode 1)).re))

/-- The leading transition at shifted points: on the same balls about far fringe points, for every shift `v` of the
clocks and the coefficient point of size `< ρ`, the shifted mixed point lies where the continued passage is holomorphic,
the shifted small arguments of every charge below `N` lie in the joint wide room, and the continued passage at the
shifted point is within `K₁ e^{-(N - ε) A_W Re Z_i}` of the sum of the shifted presentation values below `N`. Cauchy
estimates in the shift turn this into the transition of every word jet. The bin of a ball and the depth-scaled side
weight are as in `FastTransitionBalls`. Source: `08-mixed.tex:918–1006,1130–1135,1216–1222`; `02-flags.tex:602–615`. -/
def FastShiftedTransitionBalls (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (N ε K₁ ρ : ℝ) : Prop :=
  ∃ (C₀ : ℝ) (ε₀ : ℝ),
    1 ≤ C₀ ∧
      0 < ε₀ ∧
        ∀ (W : PacketRequest m n k b),
          max 1 (N / ε) * (2 + fastExtraWeight g) ≤ W.minimumSideWeight →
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
                                  ∀ z ∈ (T.geometry.room sign (g.leadingNode 1)).fringe,
                                    H.Ready T.path z.re →
                                      ∀ (p : ℤ) (Wb : ℝ),
                                        1 ≤ Wb →
                                          binModulus (fastExtension D) g.ratioNode (T.input z) ∈
                                            Set.Icc ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1)) →
                                            (∀ (l : Fin m),
                                                g.leadingNode 1 ≤ l →
                                                  ‖flagScales (fastExtension D) (T.input z) l‖ ≤ Wb) →
                                              ∀ x ∈ Metric.ball (T.input z) (ε₀ / (C₀ * Wb) ^ (m + 1)),
                                                x ∈ fastExpansionBase P g Φ κ [] N p ∧
                                                  ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S, ‖v‖ < ρ →
                                                    (fastChartData A).point x + v ∈
                                                        mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ×ˢ
                                                          mixedFastOuterBox S ∧
                                                      (∀ (ν : ℝ) (hν : 0 ≤ ν), ν ∈ fastChargeSet → ν < N →
                                                        ((fastSlotShift g (fastOmega S : ℝ) ν v.1
                                                              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
                                                                0 x).1,
                                                            ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
                                                              0 x).2),
                                                          fastCoefficientPoint (fastChartData A)
                                                              ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt
                                                                0 x).2 + v.2) ∈
                                                          fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude
                                                            κ.state κ.parameter ν false p) ∧
                                                      ‖Function.uncurry P.output ((fastChartData A).point x + v) -
                                                          ∑ᶠ (ν : ℝ) (_ : ν ∈ {ν : ℝ | ν ∈ fastChargeSet ∧ ν < N}),
                                                            if hν : 0 ≤ ν then
                                                              fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p
                                                                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν
                                                                  hν).pointAt 0 x) v
                                                            else 0‖ ≤
                                                        K₁ * Real.exp (-((N - ε) * g.leadingCoeff 1 *
                                                          (flagScales (fastExtension D) x (g.leadingNode 1)).re))

open Classical in
/-- The expansion constant of a cutoff and a slack. -/
def fastExpansionConstant (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (N ε : ℝ) : ℝ :=
  if h : ∃ K₁, FastTransitionBalls P g Φ κ word N ε K₁ then h.choose else 0

/-- The expansion domain of a cutoff, a slack and a bin. -/
def fastExpansionDomain (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (N ε : ℝ) (p : ℤ) : Set (ComplexSpace (n + k)) :=
  {x | x ∈ fastExpansionBase P g Φ κ word N p ∧
    ‖fastCentralValue P A word x - fastExpansionSum g Φ κ word N p x‖ ≤
      fastExpansionConstant P g Φ κ word N ε *
        Real.exp (-((N - ε) * g.leadingCoeff 1 * (flagScales (fastExtension D) x (g.leadingNode 1)).re))}

theorem fastExpansionDomain_sub (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (N ε : ℝ) (p : ℤ) :
    fastExpansionDomain P g Φ κ word N ε p ⊆ fastExpansionBase P g Φ κ word N p := fun _ hx => hx.1

theorem fastExpansionDomain_bound (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (N ε : ℝ) (p : ℤ) :
    ∀ x ∈ fastExpansionDomain P g Φ κ word N ε p,
      ‖fastCentralValue P A word x - fastExpansionSum g Φ κ word N p x‖ ≤
        fastExpansionConstant P g Φ κ word N ε *
          Real.exp (-((N - ε) * g.leadingCoeff 1 * (flagScales (fastExtension D) x (g.leadingNode 1)).re)) :=
  fun _ hx => hx.2

/-- The transition on balls with the chosen constant. -/
theorem fastTransitionBalls_constant (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (N ε : ℝ) (h : ∃ K₁, FastTransitionBalls P g Φ κ word N ε K₁) :
    FastTransitionBalls P g Φ κ word N ε (fastExpansionConstant P g Φ κ word N ε) := by
  unfold fastExpansionConstant
  rw [dif_pos h]
  exact h.choose_spec

end Hilbert16.MixedLayers
