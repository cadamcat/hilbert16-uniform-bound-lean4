import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Finite rational scalar data through moving-center charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem movingCenterPiece_clockBasePoint (c : Space a → ℝ → ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (D : MovingCenterDomain P c σ)
    (x : Space (a + 2)) :
    clockBasePoint (movingCenterPiece P c hσ D) x = clockBasePoint P x := by
  rw [clockBasePoint_eq, clockBasePoint_eq]
  rfl

/-- Moving-center translation retains actual rational coefficients and
the full derivative correction, with a fixed state-degree bound.
Source: 09-subdivision.tex:164–174,407–419. -/
def RationalScalarData.movingCenter (R : RationalScalarData P M q)
    (c : Space a → ℝ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (D : MovingCenterDomain P c σ) :
    RationalScalarData (movingCenterPiece P c hσ D) (max M q) q where
  numerator v := translatedNumerator (R.numerator v) (R.denominator v)
    (c (Fin.init v) (v (Fin.last a))) σ (v (Fin.last a))
    (deriv (c (Fin.init v)) (v (Fin.last a)))
  denominator v := translatedPolynomial (R.denominator v) (c (Fin.init v) (v (Fin.last a))) σ
  numerator_degree v := (natDegree_translatedNumerator_le _ _ _ _ _ _).trans
    (max_le_max (R.numerator_degree v) (R.denominator_degree v))
  denominator_degree v := (natDegree_translatedPolynomial_le _ _ _).trans (R.denominator_degree v)
  denominator_nonzero x hx := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let u := (P.coordinate x).2
    have hcancel : c p τ + σ * (σ * (u - c p τ)) = u := by
      rcases hσ with rfl | rfl <;> ring
    simp only [movingCenterPiece_clockBasePoint, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last,
      movingCenterPiece, movingCenterCoordinate, signedShear, eval_translatedPolynomial]
    change (R.denominator (Fin.snoc p τ)).eval (c p τ + σ * (σ * (u - c p τ))) ≠ 0
    rw [hcancel]
    simpa only [clockBasePoint_eq] using R.denominator_nonzero x (D.subset hx)
  actual x hx := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    let u := (P.coordinate x).2
    let v := clockBasePoint P x
    let z := σ * (u - c p τ)
    have hcancel : c p τ + σ * z = u := by
      dsimp only [z]
      rcases hσ with rfl | rfl <;> ring
    have hR : P.scalar p (τ, c p τ + σ * z) =
        (R.numerator v).eval (c p τ + σ * z) / (R.denominator v).eval (c p τ + σ * z) := by
      rw [hcancel]
      exact R.actual x (D.subset hx)
    have hD : (R.denominator v).eval (c p τ + σ * z) ≠ 0 := by
      rw [hcancel]
      exact R.denominator_nonzero x (D.subset hx)
    have h := movingCenterScalar_rational P c σ p τ z (R.numerator v) (R.denominator v) hR hD
    change movingCenterScalar P c σ p (τ, z) = _
    simpa only [movingCenterPiece_clockBasePoint, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last,
      movingCenterPiece, movingCenterCoordinate, signedShear, v, p, τ, u, z]
      using h

#print axioms movingCenterPiece_clockBasePoint
#print axioms RationalScalarData.movingCenter

end Hilbert16.ScalarSubdivision
