import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralAnalytic.ChartPoint
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralAnalytic.ClocksMargin
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. As `analyticOnNhd_fastCentralValue` (`FastCentralAnalytic.lean`, proved), with `P.analytic` on
`mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ×ˢ mixedSmallOuterBox G`: at a central point the clocks lie in
the inner clocks and have a neighbourhood inside the outer clocks (the margin of `FastClocksMargin.lean` for the polygon
part; the slope conditions pass from factor `1` to `17` with room), the coefficient point lies in the inner box (`hbox`),
whose `1/2`-neighbourhood is in the outer box (radii doubled); the word jet `mixedOutputJet` of an analytic function is
analytic on the open set (iterated `fderiv` along the fixed layout directions), composed with the analytic chart point. -/
/-- The central value is holomorphic on the central domain. Source: `08-mixed.tex:209–325,1140–1151`. -/
theorem analyticOnNhd_smallCentralValue {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0} (κ : MixedSmallConstants g G)
    (word : List (Fin a))
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedSmallInnerBox G) :
    AnalyticOnNhd ℂ (smallCentralValue G A word) (smallCentralDomain P κ) := by
  intro x hx
  rcases hx with ⟨hball, hclocks⟩
  have hcenter : ((fastChartData A).point x).1 ∈ Metric.ball ((fastChartData A).point x).1 1 :=
    Metric.mem_ball_self zero_lt_one
  have houterClocks : ((fastChartData A).point x).1 ∈
      mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 :=
    mixedSmallClocks_margin P.offset_large P.threshold_large _ hclocks hcenter
  have hwide2 : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hball
  have hwide4 : complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hball
  have houterBox : ((fastChartData A).point x).2 ∈ mixedSmallOuterBox G := by
    have hpt : ((fastChartData A).point x).2 =
        fastCoefficientPoint (fastChartData A) (complexOrdinaryPart x) := rfl
    rw [hpt]
    exact mixedSmallInnerBox_subset_outer G (hbox _ hwide2)
  have hpoint := analyticAt_smallChartData_point κ x hwide4
  have htree := P.analytic ((fastChartData A).point x) ⟨houterClocks, houterBox⟩
  have hjet := analyticAt_mixedOutputJet_of_analyticAt C
    (Function.uncurry (mixedSmallTreeOutput G)) htree word
  exact AnalyticAt.comp (f := (fastChartData A).point) (x := x) hjet hpoint

end Hilbert16.MixedLayers
