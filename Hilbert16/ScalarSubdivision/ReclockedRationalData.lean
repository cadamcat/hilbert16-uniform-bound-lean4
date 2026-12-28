import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.SignedClock
/-! # Rational coefficient data through actual Euler-clock changes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def previousClockBase (c : Space a → ℝ) (σ : ℝ) (v : Space (a + 1)) : Space (a + 1) :=
  Fin.snoc (Fin.init v) (c (Fin.init v) + σ * v (Fin.last a))

theorem previousClockBase_actual (c : Space a → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (D : ClockChangeDomain P c σ) (x : Space (a + 2)) :
    previousClockBase c σ (clockBasePoint (clockChangePiece P c hσ D) x) = clockBasePoint P x := by
  simp only [previousClockBase, clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last,
    clockChangePiece, clockChangeCoordinate, signedClock]
  congr 1
  rcases hσ with rfl | rfl <;> ring

/-- A clock change composes the coefficient base with its actual inverse
clock and multiplies the numerator by the full Euler-clock ratio.
Source: 09-subdivision.tex:78–105,384–401. -/
def RationalScalarData.clockChange (R : RationalScalarData P M q)
    (c : Space a → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (D : ClockChangeDomain P c σ) : RationalScalarData (clockChangePiece P c hσ D) M q where
  numerator v := Polynomial.C (σ * v (Fin.last a) / (c (Fin.init v) + σ * v (Fin.last a))) *
    R.numerator (previousClockBase c σ v)
  denominator v := R.denominator (previousClockBase c σ v)
  numerator_degree v := (Polynomial.natDegree_C_mul_le _ _).trans (R.numerator_degree _)
  denominator_degree v := R.denominator_degree _
  denominator_nonzero x hx := by
    rw [previousClockBase_actual]
    exact R.denominator_nonzero x (D.subset hx)
  actual x hx := by
    let p : Space a := fun j => x (Fin.castAdd 2 j)
    let τ := (P.coordinate x).1
    have hc := clockChangePiece_scalar P c hσ D p (P.coordinate x)
    change (clockChangePiece P c hσ D).scalar p
      (signedClock (c p) σ (P.coordinate x)) = _
    rw [hc, Polynomial.eval_mul, Polynomial.eval_C, previousClockBase_actual]
    have hratio : σ * (σ * (τ - c p)) / (c p + σ * (σ * (τ - c p))) = (τ - c p) / τ := by
      rcases hσ with rfl | rfl <;> ring
    simp only [clockBasePoint_eq, Fin.init_snoc, Fin.snoc_last,
      clockChangePiece, clockChangeCoordinate, signedClock]
    change (τ - c p) / τ * P.scalar p (P.coordinate x) =
      σ * (σ * (τ - c p)) / (c p + σ * (σ * (τ - c p))) *
        (R.numerator (Fin.snoc p τ)).eval (P.coordinate x).2 /
        (R.denominator (Fin.snoc p τ)).eval (P.coordinate x).2
    have hR : P.scalar p (P.coordinate x) =
        (R.numerator (Fin.snoc p τ)).eval (P.coordinate x).2 /
        (R.denominator (Fin.snoc p τ)).eval (P.coordinate x).2 := by
      simpa only [clockBasePoint_eq] using R.actual x (D.subset hx)
    rw [hratio, mul_div_assoc, ← hR]

#print axioms previousClockBase_actual
#print axioms RationalScalarData.clockChange

end Hilbert16.ScalarSubdivision
