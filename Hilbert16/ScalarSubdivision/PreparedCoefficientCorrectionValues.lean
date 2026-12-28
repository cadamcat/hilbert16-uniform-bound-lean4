import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.NormalizedNumerator
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedCoefficientCorrectionProfiles
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.RationalCorrectionCoordinates
import Hilbert16.ScalarSubdivision.RationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Reconstruction of the exact coefficient correction on physical points -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

theorem numeratorProfiles_sum_units {a K : ℕ} (b : Fin (K + 1) → Space a → ℝ)
    (α : Fin (K + 1) → ℚ) (r : Fin (K + 1)) (p : Space a)
    (U c : Fin (K + 1) → ℝ) {τ : ℝ} (hτ : 0 < τ) (u : ℝ)
    (hc : ∀ k, c k = b k p * Real.rpow τ (α k : ℝ) * U k) :
    (∑ k : Fin (Finset.univ.erase r).card,
      (numeratorProfiles b α r).value p τ u k * (U (nonleadingIndex r k) / U r)) =
        numeratorCorrection c r u := by
  rw [numeratorCorrection_eq_nonleading_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [show c = (fun j => b j p * Real.rpow τ (α j : ℝ) * U j) from funext hc]
  exact (numeratorProfiles_ratio b α r p U hτ k).symm

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {V : Set (Space (a + 1))}

theorem preparedScaledNumerator_representation (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P V)
    (k : Fin (M + 1)) :
    (R.numerator (clockBasePoint P x)).coeff k.val =
      Q.coefficient (scaledNumeratorSlot M q k) (fun j => x (Fin.castAdd 2 j)) *
        Real.rpow ((preparedClockPiece P hV hopen Q).coordinate x).1
          (Q.exponent (scaledNumeratorSlot M q k) : ℝ) *
        Q.unit (scaledNumeratorSlot M q k) (preparationArguments Q (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hV hopen Q).coordinate x).1) := by
  have h := preparedClockPiece_representation P hV hopen Q (scaledNumeratorSlot M q k) x hx
  change R.preparationData (scaledCoefficientSlot (Fin.castAdd (q + 1) k)) (clockBasePoint P x) = _ at h
  rw [R.preparationData_coefficient] at h
  unfold preparationArguments
  simpa only [ScaledRationalScalarData.coefficients, Fin.append_left] using h

theorem preparedScaledDenominator_representation (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P V)
    (k : Fin (q + 1)) :
    (R.denominator (clockBasePoint P x)).coeff k.val =
      Q.coefficient (scaledDenominatorSlot M q k) (fun j => x (Fin.castAdd 2 j)) *
        Real.rpow ((preparedClockPiece P hV hopen Q).coordinate x).1
          (Q.exponent (scaledDenominatorSlot M q k) : ℝ) *
        Q.unit (scaledDenominatorSlot M q k) (preparationArguments Q (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hV hopen Q).coordinate x).1) := by
  have h := preparedClockPiece_representation P hV hopen Q (scaledDenominatorSlot M q k) x hx
  change R.preparationData (scaledCoefficientSlot (Fin.natAdd (M + 1) k)) (clockBasePoint P x) = _ at h
  rw [R.preparationData_coefficient] at h
  unfold preparationArguments
  simpa only [ScaledRationalScalarData.coefficients, Fin.append_right] using h

/-- The independent holomorphic function evaluates to the entire exact
coefficient correction, including the normalization scale and old clock
units. Source: 09-subdivision.tex:384–401,407–419,467–477. -/
theorem preparedCoefficientCorrectionFunction_value (R : ScaledRationalScalarData P M q)
    (hV : GloballySubanalytic V) (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
    (Q : PreparedFamily V R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (r : Fin (M + 1)) {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P V) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hV hopen Q).coordinate x).1
    let Y := preparationArguments Q p τ
    let v := clockBasePoint P x
    let u := (P.coordinate x).2
    coefficientRationalFunction E (scaledCoefficientCorrectionData M q r)
      (complexify (preparedCoefficientCorrectionInput R Q r p τ u)) =
        ((Q.unit (scaledScaleSlot M q) Y * Q.unit (scaledNumeratorSlot M q r) Y /
          Q.unit (scaledDenominatorSlot M q 0) Y / Q.unit (scaledClockSlot M q) Y) *
          (1 + numeratorCorrection (fun k : Fin (M + 1) => (R.numerator v).coeff k.val) r u) /
          (1 + numeratorCorrection (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) 0 u) : ℝ) := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := ((preparedClockPiece P hV hopen Q).coordinate x).1
  let Y := preparationArguments Q p τ
  let v := clockBasePoint P x
  let u := (P.coordinate x).2
  have hτ : 0 < τ := (preparedClockPiece P hV hopen Q).positive_clock x hx
  have hnum := numeratorProfiles_sum_units
    (fun k => Q.coefficient (scaledNumeratorSlot M q k))
    (fun k => Q.exponent (scaledNumeratorSlot M q k)) r p
    (fun k => Q.unit (scaledNumeratorSlot M q k) Y)
    (fun k : Fin (M + 1) => (R.numerator v).coeff k.val) hτ u
    (preparedScaledNumerator_representation R hV hopen Q hx)
  have hden := numeratorProfiles_sum_units
    (fun k => Q.coefficient (scaledDenominatorSlot M q k))
    (fun k => Q.exponent (scaledDenominatorSlot M q k)) 0 p
    (fun k => Q.unit (scaledDenominatorSlot M q k) Y)
    (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) hτ u
    (preparedScaledDenominator_representation R hV hopen Q hx)
  have hY : complexify Y ∈ E.domain := E.cube ⟨Y,
    preparedClockPiece_bounded_arguments P hV hopen Q x hx, rfl⟩
  let Z := preparedCoefficientCorrectionInput R Q r p τ u
  have hZY : coefficientUnitArguments Z = Y := by
    funext k
    simp only [coefficientUnitArguments, Z, preparedCoefficientCorrectionInput, Fin.append_left]
    rfl
  have hZX : coefficientNumeratorArguments Z = (preparedNumeratorCoefficientProfiles R Q r).value p τ u := by
    funext k
    dsimp only [coefficientNumeratorArguments, Z, preparedCoefficientCorrectionInput,
      preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles]
    simp only [ScalarProfiles.value, Fin.append_left, Fin.append_right]
  have hZD : coefficientDenominatorArguments Z = (preparedDenominatorCoefficientProfiles R Q).value p τ u := by
    funext k
    dsimp only [coefficientDenominatorArguments, Z, preparedCoefficientCorrectionInput,
      preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles, numeratorProfiles]
    simp only [ScalarProfiles.value, Fin.append_right]
  have hZ : complexify (coefficientUnitArguments Z) ∈ E.domain := by
    rw [hZY]
    exact hY
  change coefficientRationalFunction E (scaledCoefficientCorrectionData M q r) (complexify Z) = _
  rw [coefficientRationalFunction_real E (scaledCoefficientCorrectionData M q r) Z hZ]
  apply congrArg Complex.ofReal
  change _ = (Q.unit (scaledScaleSlot M q) Y * Q.unit (scaledNumeratorSlot M q r) Y /
    Q.unit (scaledDenominatorSlot M q 0) Y / Q.unit (scaledClockSlot M q) Y) *
      (1 + numeratorCorrection (fun k : Fin (M + 1) => (R.numerator v).coeff k.val) r u) /
      (1 + numeratorCorrection (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) 0 u)
  unfold coefficientRationalFormula
  rw [hZY, hZX, hZD]
  dsimp only [scaledCoefficientCorrectionData, preparedNumeratorCoefficientProfiles, preparedDenominatorCoefficientProfiles]
  rw [hnum, hden]

#print axioms numeratorProfiles_sum_units
#print axioms preparedCoefficientCorrectionFunction_value

end Hilbert16.ScalarSubdivision
