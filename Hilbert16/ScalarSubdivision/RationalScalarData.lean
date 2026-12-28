import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.PhysicalScalarData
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

def coefficients (R : RationalScalarData P M q) (v : Space (a + 1)) : Space ((M + 1) + (q + 1)) :=
  Fin.append (fun k : Fin (M + 1) => (R.numerator v).coeff k.val)
    (fun k : Fin (q + 1) => (R.denominator v).coeff k.val)

def coefficientState (R : RationalScalarData P M q) (x : Space (a + 2)) :
    Space ((M + 1) + (q + 1) + 1) :=
  Fin.append (R.coefficients (clockBasePoint P x)) (fun _ : Fin 1 => (P.coordinate x).2)

theorem eval_eq_sum_coeff {m : ℕ} (N : Polynomial ℝ) (hN : N.natDegree ≤ m) (z : ℝ) :
    N.eval z = ∑ k : Fin (m + 1), N.coeff k.val * z ^ k.val := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
  exact (Fin.sum_univ_eq_sum_range (fun k => N.coeff k * z ^ k) (m + 1)).symm

theorem rationalStateFunction_coefficientState (R : RationalScalarData P M q)
    (x : Space (a + 2)) :
    rationalStateFunction M q (complexify (R.coefficientState x)) =
      (((R.numerator (clockBasePoint P x)).eval (P.coordinate x).2 /
        (R.denominator (clockBasePoint P x)).eval (P.coordinate x).2 : ℝ) : ℂ) := by
  rw [rationalStateFunction, rationalStateNumerator_complexify, rationalStateDenominator_complexify,
    ← Complex.ofReal_div]
  simp only [coefficientState, coefficients, Fin.append_left, Fin.append_right]
  rw [← eval_eq_sum_coeff _ (R.numerator_degree _), ← eval_eq_sum_coeff _ (R.denominator_degree _)]

theorem coefficientState_actual (R : RationalScalarData P M q)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    rationalStateFunction M q (complexify (R.coefficientState x)) =
      (P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) : ℂ) := by
  rw [R.rationalStateFunction_coefficientState, R.actual x hx]

theorem coefficientState_regular (R : RationalScalarData P M q)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    rationalStateDenominator M q (complexify (R.coefficientState x)) ≠ 0 := by
  rw [rationalStateDenominator_complexify]
  simp only [coefficientState, coefficients, Fin.append_left, Fin.append_right]
  rw [← eval_eq_sum_coeff _ (R.denominator_degree _)]
  exact_mod_cast R.denominator_nonzero x hx

end RationalScalarData

#print axioms RationalScalarData.restrict
#print axioms RationalScalarData.coefficientState_actual
#print axioms RationalScalarData.coefficientState_regular

end Hilbert16.ScalarSubdivision
