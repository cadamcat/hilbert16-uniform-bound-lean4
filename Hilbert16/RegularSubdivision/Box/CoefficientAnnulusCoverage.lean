import Hilbert16.ScalarSubdivision.TimeContactSelection
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.ScalarSubdivision.ContactProfileRegularity
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactScalar
import Hilbert16.ScalarSubdivision.CoefficientContactBaselines
import Hilbert16.ScalarSubdivision.CoefficientScalarFactors
import Hilbert16.ScalarSubdivision.CoefficientContactKernels
import Hilbert16.RegularSubdivision.Box.AnnulusRoomSubdivision
import Hilbert16.ScalarSubdivision.CoefficientAmplitude
import Hilbert16.ScalarSubdivision.CoefficientProfileRegularity
import Hilbert16.ScalarSubdivision.ContactProfileSmallness
/-! # Complete coefficient annulus coverage with contact bins -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.RegularSubdivision (RegBox regBox_of_nozero BoxStateRegular RegAnn)

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

theorem preparedCoefficientCorrectionProfiles_small_reg (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hpure : ∀ k, Q.argumentExponent k ≠ 0 →
      |Q.argumentCoefficient k p * Real.rpow τ (Q.argumentExponent k : ℝ)| < δ)
    (hmixed : ∀ k, |(preparedCoefficientMixedProfiles R Q r).value p τ u k| < δ) :
    ‖(preparedCoefficientCorrectionProfiles R Q r).value p τ u‖ < δ := by
  have ht := pureTimeProfiles_small Q.argumentCoefficient Q.argumentExponent p τ u hδ hpure
  dsimp only [preparedCoefficientCorrectionProfiles, appendScalarProfiles, pureTimeProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles]
  apply (pi_norm_lt_iff hδ).mpr
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [pureTimeProfiles, ScalarProfiles.value, Fin.append_left] using
      (norm_le_pi_norm ((pureTimeProfiles Q.argumentCoefficient Q.argumentExponent).value p τ u) k).trans_lt ht
  · have h := hmixed k
    dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
      preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles] at h
    simpa only [ScalarProfiles.value, Fin.append_left, Fin.append_right, Real.norm_eq_abs] using h

end Hilbert16.ScalarSubdivision
