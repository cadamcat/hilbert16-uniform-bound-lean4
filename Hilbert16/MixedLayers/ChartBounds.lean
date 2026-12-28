import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.ComparableFactorAnalytic
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Bounds of the chart data on the inner chart ball

The base chart data of a comparable chart choice are holomorphic on the ball of four
times the chart radius, so every ordinary datum is bounded on the ball of three times
the radius (its closure is compact inside the domain).

Source: `08-mixed.tex:100–208`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- A function holomorphic on a set containing a ball of radius `2 ρ` is bounded on the
concentric ball of radius `3/2 ρ`. -/
theorem exists_bound_of_ball_inside {N : ℕ} {f : ComplexSpace N → ℂ} {U : Set (ComplexSpace N)}
    (hf : AnalyticOnNhd ℂ f U) {c : ComplexSpace N} {ρ : ℝ} (hρ : 0 < ρ)
    (hU : Metric.ball c (2 * ρ) ⊆ U) : ∃ K : ℝ, ∀ w ∈ Metric.ball c (3 / 2 * ρ), ‖f w‖ ≤ K := by
  have hsub : Metric.closedBall c (3 / 2 * ρ) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hU
  obtain ⟨K, hK⟩ := (isCompact_closedBall c (3 / 2 * ρ)).exists_bound_of_continuousOn
    (fun w hw => (hf w (hsub hw)).continuousAt.continuousWithinAt)
  exact ⟨K, fun w hw => hK w (Metric.ball_subset_closedBall hw)⟩

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedComparableChart

variable (X : MixedComparableChart G c₀ word A)

/-- The ordinary factors of a charge presentation are bounded on the inner chart ball. -/
theorem exists_factor_bound (ν : ℝ) (P : ℕ) :
    ∃ K₁ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ t,
      ‖mixedFactor X.data ν P t w‖ ≤ K₁ := by
  have h4 : Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆ X.baseData.ordinaryDomain := by
    rw [show 2 * (2 * X.radius) = 4 * X.radius by ring]; exact X.ball_inside
  choose Kt hKt using fun t : Fin (P + m + 2) =>
    exists_bound_of_ball_inside (analyticOnNhd_mixedFactor X.baseData ν P t) (by linarith [X.radius_pos]) h4
  have hsub : Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) ⊆
      Metric.ball (fun j => (b j : ℂ)) (3 / 2 * (2 * X.radius)) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos])
  refine ⟨∑ t, |Kt t|, fun w hw t => (hKt t w (hsub hw)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun t => |Kt t|) (fun t _ => abs_nonneg _) (Finset.mem_univ t)

/-- The ordinary parts of both clocks are bounded on the inner chart ball. -/
theorem exists_clock_bound :
    ∃ K₀ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ i,
      ‖(X.data.clock i).value w‖ ≤ K₀ := by
  have hinside : ∀ i, Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆ (X.baseData.clock i).domain := by
    intro i w hw
    have h := X.ball_inside (by rw [show 4 * X.radius = 2 * (2 * X.radius) by ring]; exact hw)
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  choose Kc hKc using fun i : Fin 2 =>
    exists_bound_of_ball_inside (X.baseData.clock i).analytic (by linarith [X.radius_pos]) (hinside i)
  have hsub : Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) ⊆
      Metric.ball (fun j => (b j : ℂ)) (3 / 2 * (2 * X.radius)) :=
    Metric.ball_subset_ball (by linarith [X.radius_pos])
  refine ⟨∑ i, |Kc i|, fun w hw i => (hKc i w (hsub hw)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |Kc i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

end MixedComparableChart

end Hilbert16.MixedLayers
