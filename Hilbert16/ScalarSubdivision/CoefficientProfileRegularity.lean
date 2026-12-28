import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Definability of ordinary and mixed coefficient correction profiles -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalyticOn parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

theorem preparedCoefficientOrdinary_definable (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (k : Fin Q.argumentCount) :
    GloballySubanalyticOn (parameterBase V)
      (fun p => ordinaryPureData Q.argumentCoefficient Q.argumentExponent p k) := by
  by_cases h : Q.argumentExponent k = 0
  · simpa only [ordinaryPureData, h, ↓reduceIte] using Q.argumentDefinable k
  · simpa only [ordinaryPureData, h, ↓reduceIte, MvPolynomial.eval_C] using
      globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain (Q.argumentDefinable k))
        (MvPolynomial.C (0 : ℝ))

theorem preparedCoefficientProfiles_definable (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (k : Fin (preparedCoefficientCorrectionProfiles R Q r).count) :
    GloballySubanalyticOn (parameterBase V)
      (fun p => (preparedCoefficientCorrectionProfiles R Q r).coefficient k p) := by
  dsimp only [preparedCoefficientCorrectionProfiles, appendScalarProfiles, pureTimeProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · by_cases h : Q.argumentExponent k = 0
    · simpa only [preparedCoefficientCorrectionProfiles, appendScalarProfiles, pureTimeProfiles,
        Fin.append_left, h, ↓reduceIte, MvPolynomial.eval_C] using
        globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain (Q.argumentDefinable k))
          (MvPolynomial.C (0 : ℝ))
    · simpa only [preparedCoefficientCorrectionProfiles, appendScalarProfiles, pureTimeProfiles,
        Fin.append_left, h, ↓reduceIte] using Q.argumentDefinable k
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa only [preparedCoefficientCorrectionProfiles, appendScalarProfiles,
        preparedNumeratorCoefficientProfiles, numeratorProfiles, Fin.append_left, Fin.append_right] using
        globallySubanalyticOn_div (Q.coefficientDefinable (scaledNumeratorSlot M q (nonleadingIndex r k)))
          (Q.coefficientDefinable (scaledNumeratorSlot M q r))
    · simpa only [preparedCoefficientCorrectionProfiles, appendScalarProfiles,
        preparedDenominatorCoefficientProfiles, numeratorProfiles, Fin.append_right] using
        globallySubanalyticOn_div (Q.coefficientDefinable (scaledDenominatorSlot M q (nonleadingIndex 0 k)))
          (Q.coefficientDefinable (scaledDenominatorSlot M q 0))

/-- Zero-exponent arguments always stay in the same closed unit cube,
independently of final profile tolerances. -/
theorem preparedCoefficientOrdinary_cube (R : ScaledRationalScalarData P M q)
    (hV : Hilbert16.Preparation.GloballySubanalytic V)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P V) :
    ordinaryPureData Q.argumentCoefficient Q.argumentExponent (fun j => x (Fin.castAdd 2 j)) ∈
      Hilbert16.Preparation.argumentCube Q.argumentCount := by
  have hb := preparedClockPiece_bounded_arguments P hV hopen Q x hx
  intro k
  by_cases h : Q.argumentExponent k = 0
  · simpa only [ordinaryPureData, h, ↓reduceIte, Rat.cast_zero, Real.rpow_eq_pow,
      Real.rpow_zero, mul_one] using hb k
  · simp only [ordinaryPureData, h, ↓reduceIte, abs_zero, zero_le_one]

#print axioms preparedCoefficientOrdinary_definable
#print axioms preparedCoefficientProfiles_definable
#print axioms preparedCoefficientOrdinary_cube

end Hilbert16.ScalarSubdivision
