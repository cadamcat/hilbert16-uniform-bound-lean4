import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.BoxKernels.LogSegment
/-!
# Signed clock-power weight on a logarithmic segment

The chain-rule factor `(v - u) (exp (logSegment u v s))^λ` equals
`σ |v - u| (exp dominant)^λ exp(-|λ| |v - u| s_e)`. The sign `σ` is the
sign of `v - u`. The dominant logarithm is the larger endpoint when
`λ ≥ 0` and the smaller endpoint when `λ < 0`. The time `s_e` is the
remaining fraction of the segment toward that dominant endpoint.
Source: 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Classical

/-- Absolute logarithmic length of a clock segment. -/
def powerLogLength (u v : ℝ) : ℝ := |v - u|

/-- Sign of `v - u`, with value `0` when the endpoints agree. -/
def powerLengthSign (u v : ℝ) : ℝ :=
  if v = u then 0 else (v - u) / |v - u|

/-- Endpoint logarithm that dominates the weight `τ^λ`. -/
def powerDominantLog (lam u v : ℝ) : ℝ :=
  if 0 ≤ lam then max u v else min u v

/-- Clock recovered from the dominant endpoint logarithm. -/
def powerDominantClock (lam u v : ℝ) : ℝ :=
  Real.exp (powerDominantLog lam u v)

/-- Normalized time remaining until the dominant endpoint. -/
def powerEndTime (lam u v s : ℝ) : ℝ :=
  if 0 ≤ lam then (if u ≤ v then 1 - s else s) else (if u ≤ v then s else 1 - s)

theorem powerLengthSign_mul_length (u v : ℝ) :
    powerLengthSign u v * powerLogLength u v = v - u := by
  by_cases h : v = u
  · simp [powerLengthSign, powerLogLength, h]
  · have hnz : |v - u| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr h)
    simp only [powerLengthSign, powerLogLength, h]
    exact div_mul_cancel₀ (v - u) hnz

theorem power_segment_rpow_eq (lam u v s : ℝ) :
    Real.rpow (Real.exp (logSegment u v s)) lam =
      Real.rpow (powerDominantClock lam u v) lam *
        Real.exp (-|lam| * powerLogLength u v * powerEndTime lam u v s) := by
  have hseg :
      Real.rpow (Real.exp (logSegment u v s)) lam =
        Real.exp (logSegment u v s * lam) := by
    rw [Real.exp_mul]
    exact Real.rpow_eq_pow _ _
  have hdom :
      Real.rpow (powerDominantClock lam u v) lam =
        Real.exp (powerDominantLog lam u v * lam) := by
    rw [powerDominantClock, Real.exp_mul]
    exact Real.rpow_eq_pow _ _
  rw [hseg, hdom, ← Real.exp_add]
  congr 1
  by_cases hlam : 0 ≤ lam
  · rw [abs_of_nonneg hlam]
    by_cases huv : u ≤ v
    · have hL : powerLogLength u v = v - u := by
        rw [powerLogLength, abs_of_nonneg (sub_nonneg.mpr huv)]
      have hdomLog : powerDominantLog lam u v = v := by
        unfold powerDominantLog
        rw [ite_eq_left hlam, max_eq_right huv]
      have hse : powerEndTime lam u v s = 1 - s := by
        unfold powerEndTime
        rw [ite_eq_left hlam, ite_eq_left huv]
      rw [hL, hdomLog, hse, logSegment]
      ring
    · have hvlt : v < u := lt_of_not_ge huv
      have hL : powerLogLength u v = u - v := by
        rw [powerLogLength, abs_of_neg (sub_neg.mpr hvlt)]
        ring
      have hdomLog : powerDominantLog lam u v = u := by
        unfold powerDominantLog
        rw [ite_eq_left hlam, max_eq_left (le_of_lt hvlt)]
      have hse : powerEndTime lam u v s = s := by
        unfold powerEndTime
        rw [ite_eq_left hlam, ite_eq_right huv]
      rw [hL, hdomLog, hse, logSegment]
      ring
  · rw [abs_of_neg (lt_of_not_ge hlam)]
    by_cases huv : u ≤ v
    · have hL : powerLogLength u v = v - u := by
        rw [powerLogLength, abs_of_nonneg (sub_nonneg.mpr huv)]
      have hdomLog : powerDominantLog lam u v = u := by
        unfold powerDominantLog
        rw [ite_eq_right hlam, min_eq_left huv]
      have hse : powerEndTime lam u v s = s := by
        unfold powerEndTime
        rw [ite_eq_right hlam, ite_eq_left huv]
      rw [hL, hdomLog, hse, logSegment]
      ring
    · have hvlt : v < u := lt_of_not_ge huv
      have hL : powerLogLength u v = u - v := by
        rw [powerLogLength, abs_of_neg (sub_neg.mpr hvlt)]
        ring
      have hdomLog : powerDominantLog lam u v = v := by
        unfold powerDominantLog
        rw [ite_eq_right hlam, min_eq_right (le_of_lt hvlt)]
      have hse : powerEndTime lam u v s = 1 - s := by
        unfold powerEndTime
        rw [ite_eq_right hlam, ite_eq_right huv]
      rw [hL, hdomLog, hse, logSegment]
      ring

/-- The signed increment times the moving clock power is the dominant-clock
weight `σ |v - u| τ_e^λ exp(-|λ| |v - u| s_e)`. -/
theorem power_clock_weight_eq (lam u v s : ℝ) :
    (v - u) * Real.rpow (Real.exp (logSegment u v s)) lam =
      powerLengthSign u v * powerLogLength u v *
        Real.rpow (powerDominantClock lam u v) lam *
        Real.exp (-|lam| * powerLogLength u v * powerEndTime lam u v s) := by
  rw [power_segment_rpow_eq, ← powerLengthSign_mul_length]
  ring

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.powerLengthSign_mul_length
#print axioms Hilbert16.BoxKernels.power_segment_rpow_eq
#print axioms Hilbert16.BoxKernels.power_clock_weight_eq
