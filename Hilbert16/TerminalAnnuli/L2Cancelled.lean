import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.TerminalAnnuli.L2Amp
/-!
# Cancelled right amplitudes via the displacement

The right amplitude after cancellation is the actual right profile times
`exp(-β z)` where `z` is the normalized displacement. Hence it is below
`ε exp(βmax |z|)`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Cancellation identity: drifted exponent equals right exponent minus `β z`. -/
theorem l2_cancellation_eq (χj aR β vL vR A0 L z : ℝ)
    (hz : vR - vL - A0 * L = z) :
    χj * Real.exp (aR + β * vL + β * (A0 * L)) =
      (χj * Real.exp (aR + β * vR)) * Real.exp (-β * z) := by
  have hlin : vL + A0 * L = vR - z := by linarith
  have hexp : aR + β * vL + β * (A0 * L) = (aR + β * vR) + (-β * z) := by
    linear_combination β * hlin
  rw [hexp, Real.exp_add]
  ring

/-- Cancelled amplitude bound from the right profile bound. -/
theorem l2_cancelled_amp_le (χj aR β vL vR A0 L z : ℝ)
    (hz : vR - vL - A0 * L = z)
    (βmax : ℝ) (hβ : |β| ≤ βmax)
    (ε : ℝ) (hprof : |χj * Real.exp (aR + β * vR)| ≤ ε) :
    |χj * Real.exp (aR + β * vL + β * (A0 * L))| ≤ ε * Real.exp (βmax * |z|) := by
  have heq := l2_cancellation_eq χj aR β vL vR A0 L z hz
  have hexp_pos : 0 < Real.exp (-β * z) := Real.exp_pos _
  have hexp_le : Real.exp (-β * z) ≤ Real.exp (βmax * |z|) := by
    apply Real.exp_le_exp.mpr
    have h1 : -β * z ≤ |β * z| := by
      have h := neg_le_abs (β * z)
      simpa [neg_mul] using h
    have h2 : |β * z| = |β| * |z| := abs_mul β z
    have h3 : |β| * |z| ≤ βmax * |z| :=
      mul_le_mul_of_nonneg_right hβ (abs_nonneg _)
    linarith
  have habs : |χj * Real.exp (aR + β * vL + β * (A0 * L))| =
      |χj * Real.exp (aR + β * vR)| * Real.exp (-β * z) := by
    rw [heq, abs_mul, abs_of_pos hexp_pos]
  rw [habs]
  have hle : |χj * Real.exp (aR + β * vR)| * Real.exp (-β * z) ≤
      ε * Real.exp (-β * z) :=
    mul_le_mul_of_nonneg_right hprof hexp_pos.le
  have hlt : ε * Real.exp (-β * z) ≤ ε * Real.exp (βmax * |z|) := by
    by_cases hε : 0 ≤ ε
    · exact mul_le_mul_of_nonneg_left hexp_le hε
    · have hε' : ε < 0 := lt_of_not_ge hε
      have hprof_nn : 0 ≤ |χj * Real.exp (aR + β * vR)| := abs_nonneg _
      linarith
  linarith

#print axioms l2_cancellation_eq
#print axioms l2_cancelled_amp_le

end Hilbert16.TerminalAnnuli
