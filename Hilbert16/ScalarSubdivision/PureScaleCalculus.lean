import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Hilbert16.ScalarSubdivision.ContactComplexPowers
/-! # Analytic pure scales and their exact Euler logarithmic derivatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem real_rpow_analyticAt {t : ℝ} (ht : 0 < t) (r : ℝ) :
    AnalyticAt ℝ (fun x => Real.rpow x r) t := by
  have ha : AnalyticAt ℝ (fun x => Real.exp (Real.log x * r)) t :=
    analyticAt_rexp.comp ((analyticAt_log ht).mul analyticAt_const)
  apply ha.congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
  exact (Real.rpow_def_of_pos hx r).symm

theorem pureScale_analyticAt (C r : ℝ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun x => C * Real.rpow x r) t :=
  analyticAt_const.mul (real_rpow_analyticAt ht r)

theorem pureScale_hasDerivAt (C r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => C * Real.rpow x r) (C * (r * Real.rpow t (r - 1))) t := by
  simpa only [Real.rpow_eq_pow] using
    (Real.hasDerivAt_rpow_const (p := r) (Or.inl (ne_of_gt ht))).const_mul C

/-- A pure scale has exactly its prepared exponent as logarithmic
Euler derivative, retaining the comparable-state correction.
Source: 09-subdivision.tex:271–280. -/
theorem pureScale_logarithmic_derivative {C t : ℝ} (hC : C ≠ 0) (ht : 0 < t) (r : ℝ) :
    t * deriv (fun x => C * Real.rpow x r) t / (C * Real.rpow t r) = r := by
  rw [(pureScale_hasDerivAt C r ht).deriv]
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub ht, Real.rpow_one]
  field_simp

#print axioms real_rpow_analyticAt
#print axioms pureScale_logarithmic_derivative

end Hilbert16.ScalarSubdivision
