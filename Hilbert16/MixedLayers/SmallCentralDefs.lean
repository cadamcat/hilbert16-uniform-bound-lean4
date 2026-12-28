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
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The central data of the small-damping pre-chart

The continued passage through the leading band, its holomorphic central value and its finite expansion in the
retained low-charge residues at the leading fringe, as required by the small-damping pre-chart.
Source: `08-mixed.tex:209–305,677–690,1140–1151`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The positive part of an intercept, replaced by `1` when it is not positive. -/
def smallPositiveIntercept (q : ℚ) : ℝ := if q ≤ 0 then 1 else (q : ℝ)

/-- The slope fraction of the small-slope passage: small against every ratio `|slope| / intercept` of the layer rates,
so that on clocks with `Re W < 17 σ Re L` and `|W| < 17 σ |L|` every signed slope correction `β W/L` of a rate with a
positive intercept `α` costs at most `α / 2` of its real action along the passage polygon. Source: `08-mixed.tex:282–290`. -/
def mixedSmallSlope (S : MixedSpec) : ℝ :=
  1 / (64 * (1 + ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| +
    ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)|))

/-- The side weight the small-slope passage needs beyond the presentation's: on the far rooms up to the leading band of
`L`, the side dominance with this weight makes `Re W` at most a small multiple of the slope fraction times `Re L`
(`W` has only later nodes). Source: `08-mixed.tex:198–206,282–290`. -/
def smallSlopeWeight {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) : ℝ :=
  64 * (1 + ∑ l, |(A.primary (g.primaryIndex 1)).coefficient l|) / |g.leadingCoeff 0 * mixedSmallSlope S|

theorem smallSlopeWeight_nonneg {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) :
    0 ≤ smallSlopeWeight g := by
  unfold smallSlopeWeight
  positivity

/-- The continued passage and its leading expansion: the central fields of the small-damping pre-chart.
Source: `08-mixed.tex:209–305,677–690,1140–1151,1222–1224`. -/
structure MixedSmallCentralData {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a))
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) where
  /-- The continued passage jet, holomorphic on the central domain, equal to the actual jet on the real packet domain (`08-mixed.tex:209–305,1138–1225`; `lem:mixed-actual`). Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  centralDomain : Set (ComplexSpace (n + k))
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  centralDomain_open : IsOpen centralDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  centralValue : ComplexSpace (n + k) → ℂ
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  central_analytic : AnalyticOnNhd ℂ centralValue centralDomain
  /-- Central representatives stay on the inner ordinary chart ball. Source: `08-mixed.tex:1138–1155,1216–1224`. -/
  central_ordinary : ∀ x ∈ centralDomain,
      complexOrdinaryPart x ∈ Metric.ball (fun (j : Fin n) => Complex.ofReal (b j)) κ.radius
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  freeDomain : Set (Space k)
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  freeDomain_open : IsOpen freeDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  freeDomain_inside : freeDomain ⊆ D.freeDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  reference : ∀ᶠ (q : ℕ) in Filter.atTop, (fun (j : Fin k) => D.reference q (Fin.natAdd n j)) ∈ freeDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  real_central : ∀ x ∈ flagRealDomain ((fastExtension D).restrict κ.radius κ.radius_pos) freeDomain,
      complexify x ∈ centralDomain
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  central_real : ∀ x ∈ flagRealDomain ((fastExtension D).restrict κ.radius κ.radius_pos) freeDomain,
      centralValue (complexify x) = Complex.ofReal (independentJet word K.transfer (A.arguments x))
  /-- The continued central value uses no free input preceding the leading clock. Source: `08-mixed.tex:65–95,1140–1151`. -/
  central_independent : ∀ j ≤ g.leadingNode 0,
      ∀ x ∈ centralDomain,
        ∀ y ∈ centralDomain,
          complexOrdinaryPart x = complexOrdinaryPart y →
            (∀ (s : Fin k), j.val ≤ (F.freeNode s).val → complexFreePart x s = complexFreePart y s) →
              centralValue x = centralValue y
  /-- Up to the leading node: the central function is holomorphic and bounded on balls of radius `ε₀ (C₀ W)^{-(m+1)}` about central points of the box room whose scales from the band on are `≤ W`. Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  central_ball : ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ),
      1 ≤ C₀ ∧
        0 < ε₀ ∧
          0 ≤ M ∧
            ∀ j ≤ g.leadingNode 0,
              ∀ (W : ℝ),
                1 ≤ W →
                  ∀ x₀ ∈ centralDomain,
                    (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                      AnalyticOnNhd ℂ centralValue (Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1))) ∧
                        ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)), ‖centralValue x‖ ≤ M
  /-- The far rooms up to the leading band map into the central domain, for requests whose side weight also carries
  the slope weight of the passage. Source: `08-mixed.tex:198–206,209–305,1140–1151,1222–1224`. -/
  central_cover : ∀ (W : PacketRequest m n k b),
      2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (j : Fin m) (z : ℂ),
                              j ≤ g.leadingNode 0 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re → T.input z ∈ centralDomain
  /-- The charge expansion of the passage at the leading fringe, on the expansion domain of a cutoff `N`, a slack `ε` and a bin (the leading transition of the retained low-charge residue sum, `08-mixed.tex:677–690`). Source: `08-mixed.tex:677–690`. -/
  expansionDomain : ℝ → ℝ → ℤ → Set (ComplexSpace (n + k))
  /-- Source: `08-mixed.tex:677–690`. -/
  expansionDomain_sub : ∀ (N ε : ℝ) (p : ℤ),
      expansionDomain N ε p ⊆
        centralDomain ∩
          {x : ComplexSpace (n + k) |
            binModulus (fastExtension D) g.ratioNode x ∈ binRange p ∧
              ∀ (ν : ℝ) (hν : 0 ≤ ν),
                ν ∈ smallChargeSet S →
                  ν < N →
                    x ∈
                      ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                            (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
                            (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false
                              p)
                            (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
                            (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
                              (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν
                                false p))).extractDomain
                        (0)}
  /-- Source: `08-mixed.tex:677–690`. -/
  expansion : ∀ (N ε : ℝ),
      0 < ε →
        ∃ (K₁ : ℝ),
          ∀ (p : ℤ),
            ∀ x ∈ expansionDomain N ε p,
              ‖centralValue x -
                    ∑ᶠ (ν : ℝ) (_ : ν ∈ {ν : ℝ | ν ∈ smallChargeSet S ∧ ν < N}),
                      if hν : 0 ≤ ν then
                        ((smallBasePres g (fastChartData A) ν hν).withRoomValue
                              (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p)
                              (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false
                                p)
                              (smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p)
                              (AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
                                (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν
                                  false p))).chargePart
                          x
                      else 0‖ ≤
                K₁ *
                  Real.exp
                    (-((N - ε) * g.leadingCoeff 0 *
                        (flagScales (fastExtension D) x (g.leadingNode 0)).re))
  /-- Far fringe points of the leading band carry balls inside the expansion domains of the bins whose dyadic bin `[2^{p-1}, 2^{p+1}]` contains the ratio-node modulus of the center, for requests whose side weight is scaled with the depth (`max 1 (N / ε)` times `2 + (fastExtraWeight g + smallSlopeWeight g)`, the extra weight of the small chart; the depth is at the leading scale `A_L Re Z_i`, and the slope weight gives `Re W < σ Re L` at the fringe points). Source: `08-mixed.tex:202–204,677–690,1216–1222`; `02-flags.tex:602–615`. -/
  expansion_cover : ∀ (N ε : ℝ),
      0 < ε →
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
                                                    Metric.ball (T.input z) (ε₀ / (C₀ * Wb) ^ (m + 1)) ⊆
                                                      expansionDomain N ε p

end Hilbert16.MixedLayers
