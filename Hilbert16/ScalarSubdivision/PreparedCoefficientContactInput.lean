import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoefficientContactFields
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ContactArgumentMap
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.ContactProfiles
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Exact coefficient-ratio inputs in a contact clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

def preparedCoefficientMixedProfiles (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) : ScalarProfiles a :=
  appendScalarProfiles (preparedNumeratorCoefficientProfiles R Q r)
    (preparedDenominatorCoefficientProfiles R Q)

theorem preparedCoefficientMixedProfiles_state_ne (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (k : Fin (preparedCoefficientMixedProfiles R Q r).count) :
    (preparedCoefficientMixedProfiles R Q r).statePower k ≠ 0 := by
  dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
    numeratorProfiles] at k ⊢
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
  · intro h
    apply nonleadingIndex_ne r k
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp h
  · intro h
    apply nonleadingIndex_ne (0 : Fin (q + 1)) k
    apply Fin.ext
    exact_mod_cast sub_eq_zero.mp h

def preparedCoefficientContactBaseline (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (baseline : Space a → ℝ) (p : Space a) :
    Space Q.argumentCount :=
  fun k => Q.argumentCoefficient k p * Real.rpow (baseline p) (Q.argumentExponent k : ℝ)

def preparedCoefficientContactProfiles (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (baseline : Space a → ℝ) : ScalarProfiles a :=
  appendScalarProfiles (contactClockProfiles baseline)
    (contactMixedProfiles (preparedCoefficientMixedProfiles R Q r) baseline
      (preparedCoefficientMixedProfiles_state_ne R Q r))

def preparedCoefficientContactInput (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (baseline : Space a → ℝ) (p : Space a) (θ u : ℝ) :
    Space (Q.argumentCount + (1 +
      ((Finset.univ.erase r).card + (Finset.univ.erase (0 : Fin (q + 1))).card))) :=
  Fin.append (preparedCoefficientContactBaseline R Q baseline p)
    ((preparedCoefficientContactProfiles R Q r baseline).value p θ u)

theorem preparedCoefficientCorrectionInput_pure_mixed (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1)) (p : Space a) (τ u : ℝ) :
    preparedCoefficientCorrectionInput R Q r p τ u =
      Fin.append (fun k => Q.argumentCoefficient k p * Real.rpow τ (Q.argumentExponent k : ℝ))
        ((preparedCoefficientMixedProfiles R Q r).value p τ u) := by
  simp only [preparedCoefficientCorrectionInput, preparedCoefficientMixedProfiles,
    appendScalarProfiles_value]
  rfl

/-- The contact argument map reconstructs every old unit argument and
every numerator and denominator ratio in the original preparation.
Source: 09-subdivision.tex:122–146,467–477. -/
theorem preparedCoefficientContactInput_identity (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (baseline : Space a → ℝ) (p : Space a) {θ : ℝ}
    (ht : 0 < baseline p) (hθ : 0 < θ) (u : ℝ) :
    contactRealArgumentMap (fun k => (Q.argumentExponent k : ℝ))
      (fun k => ((preparedCoefficientMixedProfiles R Q r).clockPower k : ℝ))
      (preparedCoefficientContactInput R Q r baseline p θ u) =
        preparedCoefficientCorrectionInput R Q r p (baseline p + θ) u :=
  (contactRealArgumentMap_profiles Q.argumentCoefficient Q.argumentExponent
    (preparedCoefficientMixedProfiles R Q r) baseline
    (preparedCoefficientMixedProfiles_state_ne R Q r) p ht hθ u).trans
      (preparedCoefficientCorrectionInput_pure_mixed R Q r p _ u).symm

theorem preparedCoefficientContactInput_argument (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (baseline : Space a → ℝ) (p : Space a) (θ u : ℝ) :
    contactArgument Q.argumentCount (preparedCoefficientMixedProfiles R Q r).count
      (preparedCoefficientContactInput R Q r baseline p θ u) = θ / baseline p := by
  dsimp only [preparedCoefficientContactInput, preparedCoefficientContactProfiles,
    preparedCoefficientMixedProfiles, preparedNumeratorCoefficientProfiles,
    preparedDenominatorCoefficientProfiles, numeratorProfiles, appendScalarProfiles,
    contactClockProfiles, contactMixedProfiles, contactArgument]
  simp only [ScalarProfiles.value, Fin.append_left, Fin.append_right,
    Rat.cast_one, Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_one, Real.rpow_zero, mul_one]
  ring

theorem preparedCoefficientContactInput_complex_identity (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (baseline : Space a → ℝ) (p : Space a) {θ : ℝ}
    (ht : 0 < baseline p) (hθ : 0 < θ) (u : ℝ) :
    contactArgumentMap (fun k => (Q.argumentExponent k : ℝ))
      (fun k => ((preparedCoefficientMixedProfiles R Q r).clockPower k : ℝ))
      (complexify (preparedCoefficientContactInput R Q r baseline p θ u)) =
        complexify (preparedCoefficientCorrectionInput R Q r p (baseline p + θ) u) := by
  have hp : 0 ≤ 1 + contactArgument Q.argumentCount (preparedCoefficientMixedProfiles R Q r).count
      (preparedCoefficientContactInput R Q r baseline p θ u) := by
    rw [preparedCoefficientContactInput_argument]
    positivity
  exact (contactArgumentMap_complexify _ _ _ hp).trans
    (congrArg complexify (preparedCoefficientContactInput_identity R Q r baseline p ht hθ u))

theorem preparedCoefficientContactFunction_value (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) (baseline : Space a → ℝ) (p : Space a) {θ : ℝ}
    (ht : 0 < baseline p) (hθ : 0 < θ) (u power : ℝ) :
    coefficientContactFunction E (scaledCoefficientCorrectionData M q r) power
      (fun k => (Q.argumentExponent k : ℝ))
      (fun k => ((preparedCoefficientMixedProfiles R Q r).clockPower k : ℝ))
      (complexify (preparedCoefficientContactInput R Q r baseline p θ u)) =
      (Real.rpow (1 + θ / baseline p) (power - 1) : ℂ) *
        coefficientRationalFunction E (scaledCoefficientCorrectionData M q r)
          (complexify (preparedCoefficientCorrectionInput R Q r p (baseline p + θ) u)) := by
  have harg := preparedCoefficientContactInput_complex_identity R Q r baseline p ht hθ u
  have hp : contactArgument Q.argumentCount (preparedCoefficientMixedProfiles R Q r).count
      (complexify (preparedCoefficientContactInput R Q r baseline p θ u)) = (θ / baseline p : ℝ) :=
    congrArg Complex.ofReal (preparedCoefficientContactInput_argument R Q r baseline p θ u)
  have hpower := (congrArg (contactComplexPower (power - 1)) hp).trans
    (contactComplexPower_real (power - 1) (θ / baseline p) (by positivity))
  exact congrArg₂ (fun z w : ℂ => z * w) hpower
    (congrArg (coefficientRationalFunction E (scaledCoefficientCorrectionData M q r)) harg)

#print axioms preparedCoefficientMixedProfiles_state_ne
#print axioms preparedCoefficientCorrectionInput_pure_mixed
#print axioms preparedCoefficientContactInput_identity
#print axioms preparedCoefficientContactInput_argument
#print axioms preparedCoefficientContactInput_complex_identity
#print axioms preparedCoefficientContactFunction_value

end Hilbert16.ScalarSubdivision
