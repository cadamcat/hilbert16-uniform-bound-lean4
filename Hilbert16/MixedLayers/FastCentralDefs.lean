import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The central data of the fast-damping pre-chart

The continued passage through the leading band, its holomorphic central value and its finite fast-damping
expansion at the leading fringe, as required by the fast-damping pre-chart.
Source: `08-mixed.tex:209–305,677–690,918–1006,1140–1151`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The continued passage and its leading expansion: the central fields of the fast-damping pre-chart.
Source: `08-mixed.tex:209–305,677–690,918–1006,1140–1151,1222–1224`. -/
structure MixedFastCentralData {A : PrimitiveFlagMap (.mixed S C) D} (word : List (Fin a))
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) where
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
  central_independent : ∀ j ≤ g.leadingNode 1,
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
            ∀ j ≤ g.leadingNode 1,
              ∀ (W : ℝ),
                1 ≤ W →
                  ∀ x₀ ∈ centralDomain,
                    (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                      AnalyticOnNhd ℂ centralValue (Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1))) ∧
                        ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)), ‖centralValue x‖ ≤ M
  /-- Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
  central_cover : ∀ (W : PacketRequest m n k b),
      2 + fastExtraWeight g ≤ W.minimumSideWeight →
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
                              j ≤ g.leadingNode 1 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re → T.input z ∈ centralDomain
  /-- The charge expansion of the passage at the leading fringe, on the expansion domain of a cutoff `N`, a slack `ε` and a bin (`08-mixed.tex:677–690`, `lem:mixed-fast-transition`). Source: `08-mixed.tex:677–690,918–1006`. -/
  expansionDomain : ℝ → ℝ → ℤ → Set (ComplexSpace (n + k))
  /-- Source: `08-mixed.tex:677–690,918–1006`. -/
  expansionDomain_sub : ∀ (N ε : ℝ) (p : ℤ),
      expansionDomain N ε p ⊆
        centralDomain ∩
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
  /-- Source: `08-mixed.tex:677–690,918–1006`. -/
  expansion : ∀ (N ε : ℝ),
      0 < ε →
        ∃ (K₁ : ℝ),
          ∀ (p : ℤ),
            ∀ x ∈ expansionDomain N ε p,
              ‖centralValue x -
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
                      else 0‖ ≤
                K₁ *
                  Real.exp
                    (-((N - ε) * g.leadingCoeff 1 *
                        (flagScales (fastExtension D) x (g.leadingNode 1)).re))
  /-- Far fringe points of the leading band carry balls inside the expansion domains of the bins whose dyadic bin `[2^{p-1}, 2^{p+1}]` contains the ratio-node modulus of the center, for requests whose side weight is scaled with the depth (`max 1 (N / ε)` times `2 + fastExtraWeight g`; the depth is at the leading scale `A_W Re Z_i`). Source: `08-mixed.tex:677–690,918–1006,1216–1222`; `02-flags.tex:602–615`. -/
  expansion_cover : ∀ (N ε : ℝ),
      0 < ε →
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
                                                    Metric.ball (T.input z) (ε₀ / (C₀ * Wb) ^ (m + 1)) ⊆
                                                      expansionDomain N ε p

end Hilbert16.MixedLayers
