import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.ScalarSubdivision.PhysicalScalarData
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Finite rational data retained by actual scalar charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a}

/-- Numerator and denominator polynomials represent the actual scalar
field, with fixed state-degree bounds and a nonzero physical denominator.
Source: 09-subdivision.tex:148–174,326–340,384–419. -/
structure RationalScalarData (P : ScalarIdentityPiece A) (M q : ℕ) where
  numerator : Space (a + 1) → Polynomial ℝ
  denominator : Space (a + 1) → Polynomial ℝ
  numerator_degree : ∀ v, (numerator v).natDegree ≤ M
  denominator_degree : ∀ v, (denominator v).natDegree ≤ q
  denominator_nonzero : ∀ x ∈ P.region,
    (denominator (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0
  actual : ∀ x ∈ P.region,
    P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) =
      (numerator (clockBasePoint P x)).eval (P.coordinate x).2 /
        (denominator (clockBasePoint P x)).eval (P.coordinate x).2

namespace RationalScalarData

variable {P : ScalarIdentityPiece A}

def restrict (R : RationalScalarData P M q) (U : Set (Space (a + 2)))
    (hsub : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : Preparation.GloballySubanalytic U) :
    RationalScalarData (restrictScalarPiece P U hsub hopen hdef) M q where
  numerator := R.numerator
  denominator := R.denominator
  numerator_degree := R.numerator_degree
  denominator_degree := R.denominator_degree
  denominator_nonzero := fun x hx => R.denominator_nonzero x (hsub hx)
  actual := fun x hx => R.actual x (hsub hx)

theorem eval_eq_sum_coeff {m : ℕ} (N : Polynomial ℝ) (hN : N.natDegree ≤ m) (z : ℝ) :
    N.eval z = ∑ k : Fin (m + 1), N.coeff k.val * z ^ k.val := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
  exact (Fin.sum_univ_eq_sum_range (fun k => N.coeff k * z ^ k) (m + 1)).symm

end RationalScalarData

end Hilbert16.ScalarSubdivision
