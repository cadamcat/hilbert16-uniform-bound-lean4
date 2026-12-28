import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
/-! # Uniform background differences near a compact chart range -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- Chart backgrounds are uniformly Lipschitz for short displacements
from a compact range in the chart. The derivatives are bounded on a fixed
closed thickening of that range. Source: `04-calculus.tex:755–784,795–812`. -/
theorem chartBackground_lipschitz_near_compact
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {K : Set (ComplexSpace n)} (compact : IsCompact K) (inside : K ⊆ E.domain) :
    ∃ (δ L : ℝ), 0 < δ ∧ 0 ≤ L ∧
      ∀ x ∈ K, ∀ y, ‖y - x‖ ≤ δ →
        y ∈ E.domain ∧ ‖E.background y - E.background x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨δ, positive, thickeningInside⟩ :=
    compact.exists_cthickening_subset_open E.domain_open inside
  have analytic : AnalyticOnNhd ℂ E.background E.domain :=
    analyticOnNhd_pi_iff.mpr E.background_analytic
  have derivativeContinuous : ContinuousOn (fderiv ℂ E.background) E.domain :=
    (analytic.contDiffOn_of_completeSpace (n := 1)).continuousOn_fderiv_of_isOpen E.domain_open le_rfl
  obtain ⟨L, derivativeBound⟩ :=
    compact.cthickening.exists_bound_of_continuousOn (derivativeContinuous.mono thickeningInside)
  refine ⟨δ, max L 0, positive, le_max_right _ _, ?_⟩
  intro x hx y hy
  have ballInside : closedBall x δ ⊆ cthickening δ K := closedBall_subset_cthickening hx δ
  have yBall : y ∈ closedBall x δ := by simpa only [mem_closedBall, dist_eq_norm] using hy
  refine ⟨thickeningInside (ballInside yBall), ?_⟩
  exact (convex_closedBall x δ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
    (fun z hz => (analytic z (thickeningInside (ballInside hz))).differentiableAt)
    (fun z hz => (derivativeBound z (ballInside hz)).trans (le_max_left _ _))
    (mem_closedBall_self positive.le) yBall

#print axioms chartBackground_lipschitz_near_compact

end Hilbert16.FramePolynomial.ChartRoomAssembly
