import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticTaylorRemainders
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchExtensions
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.ScalarJetBounds
/-! # Exact uniformly bounded Taylor remainders at actual critical centers -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

theorem taylorSum_corrected (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) (m : ℕ) (r : ℂ) :
    complexTaylorSum (C.shiftedExtension q) (m + 1) r -
      (q (Fin.last a) * clockDerivative C.center.center q : ℝ) =
        ∑ k ∈ Finset.range (m + 1), (C.coefficient k q : ℂ) * r ^ k := by
  simp only [complexTaylorSum, Finset.sum_range_succ', C.shiftedExtension_jet hq,
    coefficient, Nat.succ_ne_zero, ite_false, ite_true, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero, mul_one, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_mul]
  ring

theorem scale_div_leading_bound (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) :
    scalarBoxScale P B (Fin.init q) (q (Fin.last a)) / |C.coefficient (n + 1) q| ≤
      (n + 1).factorial / θ := by
  have hfact : (0 : ℝ) < (n + 1).factorial := by positivity
  have heq : ((n + 1).factorial : ℝ) * |C.coefficient (n + 1) q| = |C.jet (n + 1) q| := by
    simp only [coefficient, if_neg (Nat.succ_ne_zero n), abs_div, abs_of_pos hfact]
    field_simp
  have hmargin : θ * scalarBoxScale P B (Fin.init q) (q (Fin.last a)) ≤
      ((n + 1).factorial : ℝ) * |C.coefficient (n + 1) q| := by
    rw [heq]
    exact C.jet_margin hq
  apply (div_le_iff₀ (abs_pos.mpr (C.coefficient_leading_ne_zero hq))).mpr
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ C.margin_positive).mpr (by simpa only [mul_comm] using hmargin)

def remainderConstant (_C : RegularCriticalBranch P B n θ) : ℝ :=
  ((n + 3 : ℕ) * (B.constant * boxJetSumConstant B) / (B.radius / 2) ^ (n + 2)) *
    ((n + 1).factorial / θ)

theorem remainderConstant_positive (C : RegularCriticalBranch P B n θ) :
    0 < C.remainderConstant := by
  have hB := B.constant_positive
  have hD := boxJetSumConstant_positive B
  have hR := B.radius_positive
  have hθ := C.margin_positive
  unfold remainderConstant
  positivity

/-- The exact translated field has a bounded analytic remainder relative
to its nonzero leading coefficient, uniformly over the whole branch.
The constant coefficient keeps the full center drift.
Source: 09-subdivision.tex:411–419,461–465. -/
theorem exists_bounded_remainder (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 B.radius) ∧
      (∀ r, C.translatedExtension q r =
        (∑ k ∈ Finset.range (n + 2), (C.coefficient k q : ℂ) * r ^ k) +
          (C.coefficient (n + 1) q : ℂ) * r ^ (n + 2) * H r) ∧
      ∀ r ∈ Metric.closedBall (0 : ℂ) (B.radius / 2), ‖H r‖ ≤ C.remainderConstant := by
  obtain ⟨G, hG, heq, hbound⟩ := bounded_analytic_taylor_remainder B.radius_positive
    (C.shiftedExtension_analytic hq) (C.shiftedExtension_bound hq) (n + 2)
  have hlead : (C.coefficient (n + 1) q : ℂ) ≠ 0 := by
    exact_mod_cast C.coefficient_leading_ne_zero hq
  refine ⟨fun r => G r / (C.coefficient (n + 1) q : ℂ), hG.div_const, ?_, ?_⟩
  · intro r
    have hpoly := C.taylorSum_corrected hq (n + 1) r
    have hcancel : (C.coefficient (n + 1) q : ℂ) * r ^ (n + 2) *
        (G r / (C.coefficient (n + 1) q : ℂ)) = r ^ (n + 2) * G r := by
      field_simp
    unfold translatedExtension
    rw [heq r, hcancel]
    linear_combination hpoly
  · intro r hr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    apply (div_le_div_of_nonneg_right (hbound r hr) (abs_nonneg _)).trans
    calc
      _ = ((n + 3 : ℕ) * (B.constant * boxJetSumConstant B) /
          (B.radius / 2) ^ (n + 2)) *
          (scalarBoxScale P B (Fin.init q) (q (Fin.last a)) / |C.coefficient (n + 1) q|) := by
        push_cast
        ring
      _ ≤ C.remainderConstant := by
        apply mul_le_mul_of_nonneg_left (C.scale_div_leading_bound hq)
        have hB := B.constant_positive
        have hD := boxJetSumConstant_positive B
        have hR := B.radius_positive
        positivity

end RegularCriticalBranch

#print axioms RegularCriticalBranch.taylorSum_corrected
#print axioms RegularCriticalBranch.scale_div_leading_bound
#print axioms RegularCriticalBranch.remainderConstant_positive
#print axioms RegularCriticalBranch.exists_bounded_remainder

end Hilbert16.ScalarSubdivision
