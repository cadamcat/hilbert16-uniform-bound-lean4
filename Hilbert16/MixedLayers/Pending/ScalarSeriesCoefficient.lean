import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:836–850,1084–1092,1130–1135`.

For norm(v)<r, compare norm(c_m*v^m) to norm(c_m)*r^m to get absolute summability. Put p=FormalMultilinearSeries.ofScalars Complex c. Mathlib hasFPowerSeriesAt_iff (Analysis/Analytic/Basic:1109) converts the eventual HasSum on ball0(r) into HasFPowerSeriesAt of the ACTUAL tsum function. Its analyticAt.hasFPowerSeriesAt (Calculus/IteratedDeriv/Defs:339) supplies the normalized derivative series. HasFPowerSeriesAt.eq_formalMultilinearSeries (Analytic/Uniqueness:113) identifies the two series; apply their scalar coeff and simplify coeff_ofScalars. No separate analytic extension is introduced.
Constants: ANY positive radius r with weighted absolute summability; q=0 included; no function-dependent shrink. -/
theorem normalizedDeriv_tsum_mul_pow (c : ℕ → ℂ) (r : ℝ)
    (hr : 0 < r) (hc : Summable (fun m : ℕ => ‖c m‖ * r ^ m)) :
    ∀ q : ℕ, iteratedDeriv q (fun v : ℂ => ∑' m : ℕ, c m * v ^ m) 0 / (q.factorial : ℂ) = c q := by
  intro q
  let f : ℂ → ℂ := fun v => ∑' m : ℕ, c m * v ^ m
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrepr : HasFPowerSeriesAt f p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with v hv
    have hv' : ‖v‖ < r := by simpa using hv
    have hs : Summable (fun m : ℕ => v ^ m • p.coeff m) := by
      apply Summable.of_norm_bounded hc
      intro m
      simp only [norm_smul, norm_pow, p, FormalMultilinearSeries.coeff_ofScalars]
      calc
        ‖v‖ ^ m * ‖c m‖ = ‖c m‖ * ‖v‖ ^ m := by ring
        _ ≤ ‖c m‖ * r ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv'.le m) (norm_nonneg _)
    simpa [f, p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hs.hasSum
  have hderiv := hrepr.analyticAt.hasFPowerSeriesAt
  have hcoeff := congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff q)
    (hrepr.eq_formalMultilinearSeries hderiv)
  simpa [f, p, FormalMultilinearSeries.coeff_ofScalars] using hcoeff.symm

end Hilbert16.MixedLayers
