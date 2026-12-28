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
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralBall.Motion
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralBall.OutputJetBound
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. As `fastCentral_ball` (`FastCentralBall.lean`, proved, over `fastCentral_ball_motion`,
`FastOutputJetBound`, `FastChartPointAnalytic`): on balls of radius `ε₀ (C₀ W)^{-(m+1)}` about central points whose
scales from the band on are `≤ W`, the ordinary part stays in the doubled ball and the clocks move by `< 1/2` (the motion
lemma depends only on `κ.radius` and the flag scales; restate it for `MixedSmallConstants` or port it), so the clocks
stay in the outer clocks (margin) and the coefficient points in the outer box (`hbox`, doubled radii); the jet is then
holomorphic there and bounded by Cauchy estimates from `P.output_bounded` (`M` depends on `P.outputBound`, the word
length and the Cauchy radius `1/2`). -/
/-- Up to the leading node the central function is holomorphic and bounded on balls about central points.
Source: `08-mixed.tex:209–325,1140–1151,1222–1224`. -/
theorem smallCentral_ball {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G)
    (word : List (Fin a))
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedSmallInnerBox G) :
    ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ),
      1 ≤ C₀ ∧
        0 < ε₀ ∧
          0 ≤ M ∧
            ∀ j ≤ g.leadingNode 0,
              ∀ (W : ℝ),
                1 ≤ W →
                  ∀ x₀ ∈ smallCentralDomain P κ,
                    (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                      AnalyticOnNhd ℂ (smallCentralValue G A word) (Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1))) ∧
                        ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)), ‖smallCentralValue G A word x‖ ≤ M := by
  obtain ⟨C₀, ε₀, hC₀, hε₀, -, hmove⟩ := smallCentral_ball_motion g κ
  obtain ⟨M, hM0, hM⟩ := mixedSmallOutputJet_bound P C word
  refine ⟨C₀, ε₀, M, hC₀, hε₀, hM0, fun j hj W hW x₀ hx₀ hsc => ?_⟩
  have hmarg := mixedSmallClocks_margin P.offset_large P.threshold_large _ hx₀.2
  have key : ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)),
      Metric.ball ((fastChartData A).point x).1 (1 / 2) ⊆
          mixedSmallClocks S (P.threshold / 2) (P.offset / 2) 17 ∧
        ((fastChartData A).point x).2 ∈ mixedSmallInnerBox G ∧
          complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) := by
    intro x hx
    obtain ⟨hord, hdist⟩ := hmove j hj W hW x₀ hx₀.1 hsc x hx
    refine ⟨fun p hp => hmarg ?_, hbox _ hord, hord⟩
    rw [Metric.mem_ball] at hp ⊢
    calc dist p ((fastChartData A).point x₀).1
        ≤ dist p ((fastChartData A).point x).1 +
            dist ((fastChartData A).point x).1 ((fastChartData A).point x₀).1 :=
          dist_triangle _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hp hdist
      _ = 1 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => (hM _ _ (key x hx).1 (key x hx).2.1).2⟩
  obtain ⟨h1, h2, h3⟩ := key x hx
  have hJ := (hM _ _ h1 h2).1
  have h4 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) h3
  have hP := analyticAt_smallChartData_point κ x h4
  exact AnalyticAt.comp (f := (fastChartData A).point) (x := x) hJ hP

end Hilbert16.MixedLayers
