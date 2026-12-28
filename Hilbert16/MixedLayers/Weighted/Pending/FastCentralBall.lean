import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastCentralBallMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastChartPointAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastClocksMargin
import Hilbert16.MixedLayers.Weighted.Pending.FastClocksOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastOutputJetBound
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof structure. On the balls the ordinary part stays in the doubled chart ball and the clocks move by less than `1/2`
(`fastCentral_ball_motion`), so the clocks keep a margin `1/2` inside the outer clocks (`mixedFastClocks_margin` at the inner clocks of the
centre) and the coefficient point stays in the inner box (`hbox`); the jet is holomorphic and bounded there (`mixedOutputJet_bound`) and
the passage point is holomorphic (`analyticAt_fastChartData_point`). -/
/-- Up to the leading node the central value is holomorphic and bounded on balls of radius `ε₀ (C₀ W)^{-(m+1)}` about
central points whose scales from the band on are `≤ W`. Source: `08-mixed.tex:209–305,1140–1151,1222–1224`. -/
theorem fastCentral_ball (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ)
    (word : List (Fin a))
    (hbox : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * κ.radius),
      fastCoefficientPoint (fastChartData A) w ∈ mixedFastInnerBox S) :
    ∃ (C₀ : ℝ) (ε₀ : ℝ) (M : ℝ),
      1 ≤ C₀ ∧
        0 < ε₀ ∧
          0 ≤ M ∧
            ∀ j ≤ g.leadingNode 1,
              ∀ (W : ℝ),
                1 ≤ W →
                  ∀ x₀ ∈ fastCentralDomain P κ,
                    (∀ (l : Fin m), j ≤ l → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
                      AnalyticOnNhd ℂ (fastCentralValue P A word) (Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1))) ∧
                        ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)), ‖fastCentralValue P A word x‖ ≤ M := by
  obtain ⟨C₀, ε₀, hC₀, hε₀, -, hmove⟩ := fastCentral_ball_motion g κ
  obtain ⟨M, hM0, hM⟩ := mixedOutputJet_bound P C word
  refine ⟨C₀, ε₀, M, hC₀, hε₀, hM0, fun j hj W hW x₀ hx₀ hsc => ?_⟩
  have hmarg := mixedFastClocks_margin P.offset_large P.threshold_large _ hx₀.2
  have key : ∀ x ∈ Metric.ball x₀ (ε₀ / (C₀ * W) ^ (m + 1)),
      Metric.ball ((fastChartData A).point x).1 (1 / 2) ⊆
          mixedFastClocks (P.threshold / 2) (P.offset / 2) 17 ∧
        ((fastChartData A).point x).2 ∈ mixedFastInnerBox S ∧
          complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) := by
    intro x hx
    obtain ⟨hord, hdist⟩ := hmove j hj W hW x₀ hx₀.1 hsc x hx
    refine ⟨fun p hp => hmarg ?_, hbox _ hord, hord⟩
    rw [Metric.mem_ball] at hp ⊢
    calc dist p ((fastChartData A).point x₀).1
        ≤ dist p ((fastChartData A).point x).1 + dist ((fastChartData A).point x).1 ((fastChartData A).point x₀).1 :=
          dist_triangle _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hp hdist
      _ = 1 := by norm_num
  refine ⟨fun x hx => ?_, fun x hx => (hM _ _ (key x hx).1 (key x hx).2.1).2⟩
  obtain ⟨h1, h2, h3⟩ := key x hx
  have hJ := (hM _ _ h1 h2).1
  have h4 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) h3
  have hP := analyticAt_fastChartData_point κ x h4
  exact AnalyticAt.comp (f := (fastChartData A).point) (x := x) hJ hP

end Hilbert16.MixedLayers
