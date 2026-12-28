import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.CompactAnalyticDefinability
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.AnalyticRoomCuts
/-! # Definability of a holomorphic root center

The real part of a holomorphic function along the real slice is real
analytic, hence definable on every ball whose double lies in its domain:
its compact closure sits inside the larger room. Through a definable
ordinary map this gives definable chart centers for state shells.
Source: 09-subdivision.tex:50–67,370–378.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

/-- The real part of a holomorphic function along the real slice is real
analytic at every point of its domain. -/
theorem holomorphic_real_analyticAt {k : ℕ} (R0 : ComplexSpace k → ℂ)
    {c₀ : ComplexSpace k} {r : ℝ}
    (hR0 : AnalyticOnNhd ℂ R0 (Metric.ball c₀ (2 * r)))
    (y : Space k) (hy : complexify y ∈ Metric.ball c₀ (2 * r)) :
    AnalyticAt ℝ (fun y => (R0 (complexify y)).re) y :=
  (Complex.reCLM.analyticAt _).comp
    ((hR0 _ hy).restrictScalars.comp (complexify_real_analytic k y))

/-- The real part of a holomorphic function along the real slice is
definable on every ball whose double lies in its domain. -/
theorem holomorphic_real_definable {k : ℕ} (R0 : ComplexSpace k → ℂ)
    (c₀ : ComplexSpace k) {r : ℝ} (hr : 0 < r)
    (hR0 : AnalyticOnNhd ℂ R0 (Metric.ball c₀ (2 * r))) :
    GloballySubanalyticOn {y : Space k | complexify y ∈ Metric.ball c₀ r}
      (fun y => (R0 (complexify y)).re) := by
  set S : Set (Space k) := {y | complexify y ∈ Metric.ball c₀ r} with hSdef
  have hS : GloballySubanalytic S := globallySubanalytic_complexBall c₀ hr
  have hcont : Continuous (@complexify k) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hclosed : closure S ⊆ {y | complexify y ∈ Metric.closedBall c₀ r} :=
    closure_minimal (fun y hy => Metric.ball_subset_closedBall hy)
      (Metric.isClosed_closedBall.preimage hcont)
  have hbounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖c₀‖ + r, fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hj : dist (complexify y j) (c₀ j) < r :=
      (dist_le_pi_dist (complexify y) c₀ j).trans_lt hy
    have hCj : ‖c₀ j‖ ≤ ‖c₀‖ := norm_le_pi_norm c₀ j
    have hyj : ‖y j‖ = ‖complexify y j‖ := by
      simp [complexify, Real.norm_eq_abs, Complex.norm_real]
    rw [hyj]
    calc ‖complexify y j‖ ≤ ‖complexify y j - c₀ j‖ + ‖c₀ j‖ :=
          norm_le_norm_sub_add _ _
      _ ≤ r + ‖c₀‖ := by
        rw [← dist_eq_norm]
        linarith
      _ = ‖c₀‖ + r := add_comm _ _
  have hK : IsCompact (closure S) := hbounded.isCompact_closure
  refine Hilbert16.Preparation.IsCompact.globallySubanalyticOn_subset_of_analyticOnNhd
    hK subset_closure hS ?_
  intro y hy
  apply holomorphic_real_analyticAt R0 hR0 y
  have hy' := hclosed hy
  rw [Metric.mem_ball]
  have hle : dist (complexify y) c₀ ≤ r := Metric.mem_closedBall.mp hy'
  linarith

end Hilbert16.TerminalModels
