import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.NormalizedRationalCoefficientImages
import Hilbert16.ScalarSubdivision.RationalAnalytic
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Positive-scale rational data retained by physical scalar charts -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a}

/-- A positive base scale is retained separately from the finite rational
coefficient tuple. Source: 09-subdivision.tex:326–340,384–401. -/
structure ScaledRationalScalarData (P : ScalarIdentityPiece A) (M q : ℕ) where
  numerator : Space (a + 1) → Polynomial ℝ
  denominator : Space (a + 1) → Polynomial ℝ
  numerator_degree : ∀ v, (numerator v).natDegree ≤ M
  denominator_degree : ∀ v, (denominator v).natDegree ≤ q
  scale : Space (a + 1) → ℝ
  scale_positive : ∀ x ∈ P.region, 0 < scale (clockBasePoint P x)
  denominator_nonzero : ∀ x ∈ P.region,
    (denominator (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0
  actual : ∀ x ∈ P.region,
    P.scalar (fun j => x (Fin.castAdd 2 j)) (P.coordinate x) =
      scale (clockBasePoint P x) *
        ((numerator (clockBasePoint P x)).eval (P.coordinate x).2 /
          (denominator (clockBasePoint P x)).eval (P.coordinate x).2)

variable {P : ScalarIdentityPiece A}

def RationalDiskData.normalizedData {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ)
    (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0) :
    ScaledRationalScalarData P M q where
  numerator v := normalizedRationalNumerator M (R.numerator v) (R.denominator v)
  denominator v := normalizedRationalDenominator (R.denominator v)
  numerator_degree v := (normalizedRationalNumerator_degree M _ _).trans (R.numerator_degree v)
  denominator_degree v := (normalizedRationalDenominator_degree _).trans (R.denominator_degree v)
  scale v := rationalCoefficientScale M (R.numerator v) (R.denominator v)
  scale_positive x hx := rationalCoefficientScale_positive _ _ (R.numerator_degree _)
    (hN x hx) (D.denominator_center_ne (D.base_actual x hx))
  denominator_nonzero x hx := by
    change (Polynomial.C (((R.denominator (clockBasePoint P x)).eval 0)⁻¹) *
      R.denominator (clockBasePoint P x)).eval (P.coordinate x).2 ≠ 0
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (inv_ne_zero (D.denominator_center_ne (D.base_actual x hx)))
      (R.denominator_nonzero x hx)
  actual x hx := by
    have h := congrArg Complex.re (D.normalized_actual hx (hN x hx))
    rw [normalizedRationalCoefficientState_identity _ _ (R.numerator_degree _) (R.denominator_degree _),
      complexRational_real, ← Complex.ofReal_mul] at h
    simpa only [Complex.ofReal_re] using h

namespace ScaledRationalScalarData

def coefficients (R : ScaledRationalScalarData P M q) (v : Space (a + 1)) :
    Space ((M + 1) + (q + 1)) :=
  Fin.append (fun k => (R.numerator v).coeff k.val) (fun k => (R.denominator v).coeff k.val)

def DefinableOn (R : ScaledRationalScalarData P M q) (B : Set (Space (a + 1))) : Prop :=
  DefinablePolynomialFamily B R.numerator ∧ DefinablePolynomialFamily B R.denominator ∧
    Preparation.GloballySubanalyticOn B R.scale

def restrict (R : ScaledRationalScalarData P M q) (U : Set (Space (a + 2)))
    (hsub : U ⊆ P.region)
    (hopen : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ U})
    (hdef : Preparation.GloballySubanalytic U) :
    ScaledRationalScalarData (restrictScalarPiece P U hsub hopen hdef) M q where
  numerator := R.numerator
  denominator := R.denominator
  numerator_degree := R.numerator_degree
  denominator_degree := R.denominator_degree
  scale := R.scale
  scale_positive x hx := R.scale_positive x (hsub hx)
  denominator_nonzero x hx := R.denominator_nonzero x (hsub hx)
  actual x hx := R.actual x (hsub hx)

end ScaledRationalScalarData

theorem RationalDiskData.normalizedData_definable {R : RationalScalarData P M q} {ρ : ℝ}
    (D : RationalDiskData R ρ) (hN : ∀ x ∈ P.region, R.numerator (clockBasePoint P x) ≠ 0)
    {B : Set (Space (a + 1))} (hB : Preparation.GloballySubanalytic B) (hR : R.DefinableOn B) :
    (D.normalizedData hN).DefinableOn B :=
  ⟨normalizedRationalNumerator_definable hB hR.1 hR.2 M,
    centerNormalizedPolynomial_definable hB hR.2 hR.2,
    rationalCoefficientScale_definable hB hR.1 hR.2 M⟩

#print axioms RationalDiskData.normalizedData
#print axioms RationalDiskData.normalizedData_definable
#print axioms ScaledRationalScalarData.restrict

end Hilbert16.ScalarSubdivision
