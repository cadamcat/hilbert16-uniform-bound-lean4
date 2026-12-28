import Mathlib.Analysis.Complex.Liouville
import Hilbert16.MixedLayers.GeometricGevreyDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–768`.

Restrict the analytic closed-ball function to DiffContOnCl on the open ball, apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le, then divide by the positive real factorial using norm_div. The boundary bound is a restriction of hbound.
Constants: exact C/R^q with no function-dependent constant. -/
theorem gevrey_cauchy_coefficient (f : ℂ → ℂ) (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R)) (hbound : ∀ h, ‖h‖ ≤ R → ‖f h‖ ≤ C) :
    ∀ q, ‖gevreyTaylorCoefficient f q‖ ≤ C / R ^ q := by
  intro q
  have hdiff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) R) :=
    DiffContOnCl.mk_ball (hf.differentiableOn.mono Metric.ball_subset_closedBall)
      hf.continuousOn
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ C :=
    fun z hz => hbound z (by simpa using Metric.sphere_subset_closedBall hz)
  have hcauchy : ‖iteratedDeriv q f 0‖ ≤ (q.factorial : ℝ) * C / R ^ q :=
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hR hdiff hsphere
  rw [gevreyTaylorCoefficient, norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast q.factorial_pos
  rw [div_le_iff₀ hfac]
  calc ‖iteratedDeriv q f 0‖ ≤ (q.factorial : ℝ) * C / R ^ q := hcauchy
    _ = C / R ^ q * (q.factorial : ℝ) := by ring

end Hilbert16.MixedLayers
