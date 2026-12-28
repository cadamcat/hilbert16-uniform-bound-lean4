import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.StateScalingGeometry
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Actual rational scalar data after state scaling -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem stateScalingPiece_clockBasePoint (s : Space a → ℝ → ℝ)
    (D : StateScalingDomain P s) (x : Space (a + 2)) :
    clockBasePoint (stateScalingPiece P s D) x = clockBasePoint P x := by
  rw [clockBasePoint_eq, clockBasePoint_eq]
  rfl

/-- The scaled rational numerator retains the full logarithmic derivative
of the state scale. The state-degree bound grows by at most one.
Source: 09-subdivision.tex:271–289,479–493. -/
def RationalScalarData.stateScaling (R : RationalScalarData P M q)
    (s : Space a → ℝ → ℝ) (D : StateScalingDomain P s) :
    RationalScalarData (stateScalingPiece P s D) (max M (q + 1)) q where
  numerator v := rescaledNumerator (R.numerator v) (R.denominator v)
    (s (Fin.init v) (v (Fin.last a)))
    (v (Fin.last a) * deriv (s (Fin.init v)) (v (Fin.last a)) / s (Fin.init v) (v (Fin.last a)))
  denominator v := rescaledDenominator (R.denominator v) (s (Fin.init v) (v (Fin.last a)))
  numerator_degree v := (natDegree_rescaledNumerator_le _ _ _ _).trans
    (max_le_max (R.numerator_degree v) (Nat.add_le_add_right (R.denominator_degree v) 1))
  denominator_degree v := (natDegree_rescaledDenominator_le _ _).trans (R.denominator_degree v)
  denominator_nonzero x hx := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let u := (P.coordinate x).2
    have hs : s p τ ≠ 0 := D.scale_nonzero x hx
    simp only [stateScalingPiece_clockBasePoint, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last,
      stateScalingPiece, stateScalingCoordinate, Hilbert16.ScalarSubdivision.stateScaling]
    change (rescaledDenominator (R.denominator (Fin.snoc p τ)) (s p τ)).eval (u / s p τ) ≠ 0
    rw [rescaledDenominator, Polynomial.eval_mul, Polynomial.eval_C, eval_translatedPolynomial,
      zero_add, mul_div_cancel₀ _ hs]
    apply mul_ne_zero hs
    simpa only [clockBasePoint_eq] using R.denominator_nonzero x (D.subset hx)
  actual x hx := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let u := (P.coordinate x).2
    let v := clockBasePoint P x
    let γ := τ * deriv (s p) τ / s p τ
    have hs : s p τ ≠ 0 := D.scale_nonzero x hx
    have hD : (R.denominator v).eval (s p τ * (u / s p τ)) ≠ 0 := by
      rw [mul_div_cancel₀ _ hs]
      exact R.denominator_nonzero x (D.subset hx)
    have h := rescaledRational_identity (R.numerator v) (R.denominator v) (s p τ) γ (u / s p τ) hs hD
    rw [mul_div_cancel₀ _ hs, ← R.actual x (D.subset hx)] at h
    change P.scalar p (stateScalingInverse (s p) (Hilbert16.ScalarSubdivision.stateScaling (s p) (P.coordinate x))) /
      s p τ - γ * (u / s p τ) = _
    rw [stateScaling_leftInverse _ _ hs]
    simpa only [stateScalingPiece_clockBasePoint, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last,
      stateScalingPiece, stateScalingCoordinate, Hilbert16.ScalarSubdivision.stateScaling,
      v, p, τ, u, γ] using h

#print axioms stateScalingPiece_clockBasePoint
#print axioms RationalScalarData.stateScaling

end Hilbert16.ScalarSubdivision
