import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
/-! # Definability of ordinary and mixed coefficient correction profiles -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalyticOn parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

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

end Hilbert16.ScalarSubdivision
