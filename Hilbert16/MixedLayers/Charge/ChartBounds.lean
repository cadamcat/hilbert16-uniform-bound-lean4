import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Bounds of the data of a charge chart on the inner chart ball

Source: `08-mixed.tex:100–208`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A)

theorem ball_inside_two : Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆ X.baseData.ordinaryDomain := by
  rw [show 2 * (2 * X.radius) = 4 * X.radius by ring]; exact X.ball_inside

theorem ball_sub_three : Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius) ⊆
    Metric.ball (fun j => (b j : ℂ)) (3 / 2 * (2 * X.radius)) :=
  Metric.ball_subset_ball (by linarith [X.radius_pos])

/-- The factors of the presentations are bounded on the inner chart ball. -/
theorem exists_factor_bound (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ K₁ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ t,
      ‖(X.pres ν hν).factor t w‖ ≤ K₁ := by
  have h4 : Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆ (X.pres ν hν).ordinaryDomain := by
    rw [X.pres_ordinary]; exact X.ball_inside_two
  choose Kt hKt using fun t : Fin (X.pres ν hν).count =>
    exists_bound_of_ball_inside ((X.pres ν hν).factor_analytic t) (by linarith [X.radius_pos]) h4
  refine ⟨∑ t, |Kt t|, fun w hw t => (hKt t w (X.ball_sub_three hw)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun t => |Kt t|) (fun t _ => abs_nonneg _) (Finset.mem_univ t)

/-- The ordinary parts of both clocks are bounded on the inner chart ball. -/
theorem exists_clock_bound :
    ∃ K₀ : ℝ, ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (3 / 2 * X.radius), ∀ i,
      ‖(X.baseData.clock i).value w‖ ≤ K₀ := by
  have hinside : ∀ i, Metric.ball (fun j => (b j : ℂ)) (2 * (2 * X.radius)) ⊆ (X.baseData.clock i).domain := by
    intro i w hw
    have h := X.ball_inside_two hw
    fin_cases i
    · exact h.1.1.2
    · exact h.1.2
  choose Kc hKc using fun i : Fin 2 =>
    exists_bound_of_ball_inside (X.baseData.clock i).analytic (by linarith [X.radius_pos]) (hinside i)
  refine ⟨∑ i, |Kc i|, fun w hw i => (hKc i w (X.ball_sub_three hw)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |Kc i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

end MixedChargeChart

end Hilbert16.MixedLayers
