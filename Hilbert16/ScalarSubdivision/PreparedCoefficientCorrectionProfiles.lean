import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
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

/-- The ordinary zero-exponent unit arguments and actual pure profiles
reconstruct the independent coefficient correction without new preparation.
Source: 09-subdivision.tex:384–401,433–470. -/
theorem preparedCoefficientCorrectionInput_split (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ) :
    splitArgumentMap Q.argumentExponent
      (Fin.append (ordinaryPureData Q.argumentCoefficient Q.argumentExponent p)
        ((preparedCoefficientCorrectionProfiles R Q r).value p τ u)) =
      preparedCoefficientCorrectionInput R Q r p τ u := by
  dsimp only [preparedCoefficientCorrectionProfiles, appendScalarProfiles, pureTimeProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles,
    preparedCoefficientCorrectionInput, ScalarProfiles.value]
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases h : Q.argumentExponent k = 0 <;>
      simp [ScalarProfiles.value, splitArgumentMap, reconstructPureArguments, ordinaryPureData, preparationArguments, h]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [ScalarProfiles.value, splitArgumentMap, Fin.append_left, Fin.append_right]

#print axioms preparedCoefficientCorrectionInput_split

end Hilbert16.ScalarSubdivision
