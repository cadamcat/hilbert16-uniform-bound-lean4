import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
/-! # Exact numerator and denominator profiles in one fixed preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

def scaledNumeratorSlot (M q : ℕ) (k : Fin (M + 1)) :
    Fin ((((M + 1) + (q + 1)) + 1) + 1) :=
  scaledCoefficientSlot (M := M) (q := q) (Fin.castAdd (q + 1) k)

def scaledDenominatorSlot (M q : ℕ) (k : Fin (q + 1)) :
    Fin ((((M + 1) + (q + 1)) + 1) + 1) :=
  scaledCoefficientSlot (M := M) (q := q) (Fin.natAdd (M + 1) k)

def scaledCoefficientCorrectionData (M q : ℕ) (r : Fin (M + 1)) :
    CoefficientRationalData ((((M + 1) + (q + 1)) + 1) + 1)
      (Finset.univ.erase r).card (Finset.univ.erase (0 : Fin (q + 1))).card where
  amplitude := scaledScaleSlot M q
  leading := scaledNumeratorSlot M q r
  denominatorConstant := scaledDenominatorSlot M q 0
  oldClock := scaledClockSlot M q
  numerator k := scaledNumeratorSlot M q (nonleadingIndex r k)
  denominator k := scaledDenominatorSlot M q (nonleadingIndex 0 k)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

def preparedNumeratorCoefficientProfiles (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) : ScalarProfiles a :=
  numeratorProfiles (fun k => Q.coefficient (scaledNumeratorSlot M q k))
    (fun k => Q.exponent (scaledNumeratorSlot M q k)) r

def preparedDenominatorCoefficientProfiles (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) : ScalarProfiles a :=
  numeratorProfiles (fun k => Q.coefficient (scaledDenominatorSlot M q k))
    (fun k => Q.exponent (scaledDenominatorSlot M q k)) 0

def preparedCoefficientCorrectionProfiles (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) : ScalarProfiles a :=
  appendScalarProfiles (pureTimeProfiles Q.argumentCoefficient Q.argumentExponent)
    (appendScalarProfiles (preparedNumeratorCoefficientProfiles R Q r)
      (preparedDenominatorCoefficientProfiles R Q))

def preparedCoefficientCorrectionInput (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ) :
    Space (Q.argumentCount + ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card)) :=
  Fin.append (preparationArguments Q p τ)
    (Fin.append ((preparedNumeratorCoefficientProfiles R Q r).value p τ u)
      ((preparedDenominatorCoefficientProfiles R Q).value p τ u))

end Hilbert16.ScalarSubdivision
