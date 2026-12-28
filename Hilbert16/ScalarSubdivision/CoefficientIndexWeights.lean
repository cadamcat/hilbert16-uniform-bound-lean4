import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.PreparedCoefficientContactInput
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Coefficient profile weights fixed by degree indices -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

/-- State weights of the nonleading numerator and denominator ratios.
A numerator slot `l` contributes `l - r` and a denominator slot `k`
contributes `k`. No prepared coefficient or exponent is used.
Source: 09-subdivision.tex:213–242,467–477. -/
def coefficientMixedStateWeight (M q : ℕ) (r : Fin (M + 1)) :
    Fin ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q + 1))).card) → ℝ :=
  Fin.append
    (fun j => ((nonleadingIndex r j).val : ℝ) - (r.val : ℝ))
    (fun j => ((nonleadingIndex (0 : Fin (q + 1)) j).val : ℝ))

/-- Pure-time slots have state weight zero. The remaining weights are
the degree-index weights of the coefficient ratios.
Source: 09-subdivision.tex:233–254,467–477. -/
def coefficientCorrectionStateWeight (n M q : ℕ) (r : Fin (M + 1)) :
    Fin (n + ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ :=
  Fin.append (fun _ : Fin n => (0 : ℝ)) (coefficientMixedStateWeight M q r)

/-- The contact-clock coordinate has state weight zero. Mixed contact
coordinates keep the degree-index state weights.
Source: 09-subdivision.tex:122–137,467–477. -/
def coefficientContactStateWeight (M q : ℕ) (r : Fin (M + 1)) :
    Fin (1 + ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q + 1))).card)) → ℝ :=
  Fin.append (fun _ : Fin 1 => (0 : ℝ)) (coefficientMixedStateWeight M q r)

/-- Mixed clock powers are differences of the original prepared
exponents of the selected coefficient slots.
Source: 09-subdivision.tex:384–401,467–477. -/
def preparedMixedClockPower {a M q : ℕ} {V : Set (Space (a + 1))}
    {g : Fin ((((M + 1) + (q + 1)) + 1) + 1) → Space (a + 1) → ℝ}
    (Q : PreparedFamily V g) (r : Fin (M + 1)) :
    Fin ((Finset.univ.erase r).card +
      (Finset.univ.erase (0 : Fin (q + 1))).card) → ℝ :=
  Fin.append
    (fun j => (Q.exponent (scaledNumeratorSlot M q (nonleadingIndex r j)) -
      Q.exponent (scaledNumeratorSlot M q r) : ℝ))
    (fun j => (Q.exponent (scaledDenominatorSlot M q
        (nonleadingIndex (0 : Fin (q + 1)) j)) -
      Q.exponent (scaledDenominatorSlot M q 0) : ℝ))

/-- The old-clock monomial power is fixed by the scale, leading
numerator, denominator-constant and clock exponents.
Source: 09-subdivision.tex:384–401,467–477. -/
def preparedExponentClockPower {a M q : ℕ} {V : Set (Space (a + 1))}
    {g : Fin ((((M + 1) + (q + 1)) + 1) + 1) → Space (a + 1) → ℝ}
    (Q : PreparedFamily V g) (r : Fin (M + 1)) : ℚ :=
  1 + (Q.exponent (scaledScaleSlot M q) + Q.exponent (scaledNumeratorSlot M q r)) -
    Q.exponent (scaledDenominatorSlot M q 0) - Q.exponent (scaledClockSlot M q)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

theorem preparedCoefficientMixedProfiles_stateWeight
    (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (k : Fin (preparedCoefficientMixedProfiles R Q r).count) :
    ((preparedCoefficientMixedProfiles R Q r).statePower k : ℝ) =
      coefficientMixedStateWeight M q r k := by
  dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
    numeratorProfiles, coefficientMixedStateWeight] at k ⊢
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left, Rat.cast_sub, Rat.cast_natCast]
  · simp only [Fin.append_right, Fin.val_zero, Nat.cast_zero, sub_zero, Rat.cast_natCast]

theorem preparedCoefficientCorrectionProfiles_stateWeight
    (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (k : Fin (preparedCoefficientCorrectionProfiles R Q r).count) :
    ((preparedCoefficientCorrectionProfiles R Q r).statePower k : ℝ) =
      coefficientCorrectionStateWeight Q.argumentCount M q r k := by
  dsimp only [preparedCoefficientCorrectionProfiles, appendScalarProfiles, pureTimeProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
    numeratorProfiles, coefficientCorrectionStateWeight, coefficientMixedStateWeight] at k ⊢
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left, Rat.cast_zero]
  · simp only [Fin.append_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left, Rat.cast_sub, Rat.cast_natCast]
    · simp only [Fin.append_right, Fin.val_zero, Nat.cast_zero, sub_zero, Rat.cast_natCast]

theorem preparedCoefficientContactProfiles_stateWeight
    (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (baseline : Space a → ℝ)
    (k : Fin (preparedCoefficientContactProfiles R Q r baseline).count) :
    ((preparedCoefficientContactProfiles R Q r baseline).statePower k : ℝ) =
      coefficientContactStateWeight M q r k := by
  dsimp only [preparedCoefficientContactProfiles, appendScalarProfiles, contactClockProfiles,
    contactMixedProfiles, preparedCoefficientMixedProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
    numeratorProfiles, coefficientContactStateWeight, coefficientMixedStateWeight] at k ⊢
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left, Rat.cast_zero]
  · simp only [Fin.append_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left, Rat.cast_sub, Rat.cast_natCast]
    · simp only [Fin.append_right, Fin.val_zero, Nat.cast_zero, sub_zero, Rat.cast_natCast]

theorem preparedCoefficientMixedProfiles_clockPower_cast
    (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily V R.preparationData) (r : Fin (M + 1))
    (k : Fin (preparedCoefficientMixedProfiles R Q r).count) :
    ((preparedCoefficientMixedProfiles R Q r).clockPower k : ℝ) =
      preparedMixedClockPower Q r k := by
  dsimp only [preparedCoefficientMixedProfiles, appendScalarProfiles,
    preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles,
    numeratorProfiles, preparedMixedClockPower] at k ⊢
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [Fin.append_left, Rat.cast_sub]
  · simp only [Fin.append_right, Rat.cast_sub]

#print axioms preparedCoefficientMixedProfiles_stateWeight
#print axioms preparedCoefficientCorrectionProfiles_stateWeight
#print axioms preparedCoefficientContactProfiles_stateWeight
#print axioms preparedCoefficientMixedProfiles_clockPower_cast

end Hilbert16.ScalarSubdivision
