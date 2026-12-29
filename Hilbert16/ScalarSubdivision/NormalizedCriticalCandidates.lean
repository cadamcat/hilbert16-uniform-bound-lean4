import Hilbert16.ScalarSubdivision.RationalCriticalRootGraphs
import Hilbert16.ScalarSubdivision.RationalBoxRealRoom
/-! # Complete normalized critical candidates for actual scalar boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic AnalyticCellRefinement)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {R : RationalScalarData P M q} {ρ : ℝ}

theorem RationalDiskData.normalizedData_real_denominator_ne (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {v : Space (a + 1)} (hv : v ∈ D.base) {s : ℝ} (hs : |s| < 2 * ρ) :
    ((D.normalizedData hN).denominator v).eval s ≠ 0 := by
  have hcomplex := D.denominator_regular v hv (s : ℂ)
    (show (s : ℂ) ∈ Metric.ball 0 (2 * ρ) by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hs)
  have heval : (R.denominator v).eval₂ Complex.ofRealHom (s : ℂ) =
      (((R.denominator v).eval s : ℝ) : ℂ) := by
    change (R.denominator v).eval₂ Complex.ofRealHom (Complex.ofRealHom s) = _
    rw [Polynomial.eval₂_at_apply]
    rfl
  have hraw : (R.denominator v).eval s ≠ 0 := by
    intro hz
    exact hcomplex (by rw [heval, hz, Complex.ofReal_zero])
  change (Polynomial.C (((R.denominator v).eval 0)⁻¹) * R.denominator v).eval s ≠ 0
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  exact mul_ne_zero (inv_ne_zero (D.denominator_center_ne hv)) hraw

end Hilbert16.ScalarSubdivision
