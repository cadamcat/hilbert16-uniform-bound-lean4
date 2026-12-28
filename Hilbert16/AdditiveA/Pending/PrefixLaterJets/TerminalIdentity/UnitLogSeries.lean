import Hilbert16.AdditiveA.Pending.FlagEvaluationSeries
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The flag evaluation of the logarithm of a unit -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- The logarithmic series `∑ logCoefficient j * z ^ j` converges to `log (1 + z)` on the open unit
disk. The logarithm is complex differentiable on the disk `1 + z ∈ slitPlane`, so its Cauchy power
series on each smaller closed disk is its Taylor series at `0`; uniqueness of power series identifies
it with the series of `log (1 + ·)` at `0`, whose coefficients are `-(-1) ^ n / n`. -/
private theorem hasSum_logCoefficient_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ => logCoefficient j * z ^ j) (Complex.log (1 + z)) := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 ≤ r := le_trans (norm_nonneg z) hzr.le
  obtain ⟨R, hRr⟩ : ∃ R : NNReal, (R : ℝ) = r := ⟨r.toNNReal, Real.coe_toNNReal r hr0⟩
  have hRpos : 0 < R := by
    rw [← NNReal.coe_pos, hRr]
    exact lt_of_le_of_lt (norm_nonneg z) hzr
  have hslit : ∀ x ∈ Metric.closedBall (0 : ℂ) (R : ℝ), 1 + x ∈ Complex.slitPlane := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, hRr] at hx
    rw [Complex.mem_slitPlane_iff]
    left
    have h1 := abs_le.mp (Complex.abs_re_le_norm x)
    simp only [Complex.add_re, Complex.one_re]
    linarith [h1.1]
  have hdiff : DifferentiableOn ℂ (fun x : ℂ => Complex.log (1 + x))
      (Metric.closedBall (0 : ℂ) (R : ℝ)) := by
    intro x hx
    exact (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).clog
      (hslit x hx)).differentiableWithinAt
  have hfps := hdiff.hasFPowerSeriesOnBall hRpos
  have hEq := hasFPowerSeriesAt_clog_one_add.eq_formalMultilinearSeries hfps.hasFPowerSeriesAt
  have hmem : z ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, hRr]
    exact hzr
  have hsum := hfps.hasSum hmem
  rw [← hEq] at hsum
  simp only [zero_add] at hsum
  have hfun : (fun j : ℕ => logCoefficient j * z ^ j) = fun n : ℕ =>
      (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => -(-1 : ℂ) ^ n / n) n) (fun _ => z) := by
    funext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    unfold logCoefficient
    by_cases hn : n = 0
    · subst hn
      simp
    · simp only [hn, ↓reduceIte]
      ring
  rw [hfun]
  exact hsum

/-- The flag evaluation of `log (1 + θ)` for a small-analytic `θ` vanishing at zero small arguments is
the logarithmic series of the flag evaluation of `θ`.

Proof sketch. Apply `constantSeries_flagEvaluation` (`AdditiveA/Pending/FlagEvaluationSeries.lean:830`)
with `ρ = 1`, `c = logCoefficient` (`TerminalArray.lean:57`), `g z = Complex.log (1 + z)`; the expansion
is `Complex.hasSum_taylorSeries_log` (`Mathlib/Analysis/SpecialFunctions/Complex/LogBounds.lean:248`,
`HasSum (fun j => (-1) ^ (j + 1) * z ^ j / j) (log (1 + z))` for `‖z‖ < 1`), rewritten termwise:
for `j = 0` both terms are `0` (`Nat.cast_zero`, `div_zero`), for `j ≠ 0`
`logCoefficient j * z ^ j = (-1) ^ (j + 1) * z ^ j / j` (`if_neg`, `div_mul_eq_mul_div`, `mul_comm`).
Source: `06-additive.tex:1185–1196,1211–1218`. -/
theorem flagEvaluation_log_one_add (P : FlagPresentation E)
    {θ : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hθ : P.SmallAnalytic θ)
    (hθ0 : ∀ w : ComplexSpace n, θ (0, w) = 0) :
    P.flagEvaluation (fun y => Complex.log (1 + θ y)) =
      constantSeries logCoefficient (P.flagEvaluation θ) := by
  have hg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ => logCoefficient j * z ^ j) (Complex.log (1 + z)) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hasSum_logCoefficient_mul_pow hz
  exact (constantSeries_flagEvaluation P hθ hθ0 (c := logCoefficient)
    (g := fun z => Complex.log (1 + z)) (ρ := 1) one_pos hg).symm

end Hilbert16.AdditiveA
