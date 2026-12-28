import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Exact prepared normalized coefficients with the scale-to-clock unit -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic argumentCube)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def preparedScaledCoefficientInput {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (p : Space a) (τ z : ℝ) : Space ((Q.argumentCount + ((M + 1) + (q + 1))) + 1) :=
  stateProfileArguments (preparationArguments Q p τ)
    (fun k => Q.coefficient (scaledCoefficientSlot k) p *
      Real.rpow τ (Q.exponent (scaledCoefficientSlot k) : ℝ)) z

/-- The normalized coefficient input retains the full scale-to-clock
unit quotient in the joint rational field.
Source: 09-subdivision.tex:384–401. -/
theorem preparedScaledRationalCoefficientMap_state_coefficients_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) (z : ℝ) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let y := preparationArguments Q p τ
    let v := clockBasePoint P x
    preparedRationalCoefficientMap E.scaleClockQuotient Q.side
      (complexify (preparedScaledCoefficientInput R Q p τ z)) =
      complexify (stateProfileArguments (fun k : Fin (M + 1) =>
        Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y) *
          (R.numerator v).coeff k.val)
        (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) z) := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
  let y := preparationArguments Q p τ
  let t : Space ((M + 1) + (q + 1)) := fun k => Q.coefficient (scaledCoefficientSlot k) p *
    Real.rpow τ (Q.exponent (scaledCoefficientSlot k) : ℝ)
  let v := clockBasePoint P x
  let α := Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y)
  have hy : y ∈ argumentCube Q.argumentCount := preparedClockPiece_bounded_arguments P hC hopen Q x hx
  have hcoeff (k : Fin ((M + 1) + (q + 1))) :
      t k * Q.unit (scaledCoefficientSlot k) y = R.coefficients v k := by
    have h := preparedClockPiece_representation P hC hopen Q (scaledCoefficientSlot k) x hx
    rw [ScaledRationalScalarData.preparationData_coefficient] at h
    exact h.symm
  have hunit : preparedRationalUnitArguments
      (complexify (preparedScaledCoefficientInput R Q p τ z)) ∈
        E.scaleClockQuotient.domain := by
    have hargs : preparedRationalUnitArguments
        (complexify (preparedScaledCoefficientInput R Q p τ z)) = complexify y := by
      unfold preparedRationalUnitArguments
      funext k
      simp only [complexify, preparedScaledCoefficientInput, stateProfileArguments, Fin.append_left]
      rfl
    rw [hargs]
    exact E.scaleClockQuotient.cube ⟨y, hy, rfl⟩
  have hmap : preparedRationalCoefficientMap E.scaleClockQuotient Q.side
      (complexify (preparedScaledCoefficientInput R Q p τ z)) =
      complexify (stateProfileArguments (fun k : Fin (M + 1) => α * (R.numerator v).coeff k.val)
        (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) z) := by
    rw [preparedRationalCoefficientMap_real E.scaleClockQuotient Q.side _ hunit]
    congr 1
    funext k
    dsimp only [preparedRationalRealMap, preparedScaledCoefficientInput, stateProfileArguments]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left, Fin.append_right, scaleClockUnitFamily, Fin.snoc_castSucc, Fin.snoc_last]
        change α * t (Fin.castAdd (q + 1) k) * Q.unit (scaledCoefficientSlot (Fin.castAdd (q + 1) k)) y = _
        rw [mul_assoc, hcoeff]
        simp only [ScaledRationalScalarData.coefficients, Fin.append_left]
      · simp only [Fin.append_left, Fin.append_right, scaleClockUnitFamily, Fin.snoc_castSucc]
        change t (Fin.natAdd (M + 1) k) * Q.unit (scaledCoefficientSlot (Fin.natAdd (M + 1) k)) y = _
        rw [hcoeff]
        simp only [ScaledRationalScalarData.coefficients, Fin.append_right]
    · simp only [Fin.append_right]
  exact hmap

theorem preparedScaledRationalCoefficientMap_coefficients_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let y := preparationArguments Q p τ
    let v := clockBasePoint P x
    preparedRationalCoefficientMap E.scaleClockQuotient Q.side
      (complexify (preparedScaledCoefficientInput R Q p τ (P.coordinate x).2)) =
      complexify (stateProfileArguments (fun k : Fin (M + 1) =>
        Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y) *
          (R.numerator v).coeff k.val)
        (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) (P.coordinate x).2) := by
  exact preparedScaledRationalCoefficientMap_state_coefficients_actual R hC hopen Q E hx (P.coordinate x).2

theorem preparedScaledRationalCoefficientMap_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let y := preparationArguments Q p τ
    let v := clockBasePoint P x
    rationalStateFunction M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
      (complexify (preparedScaledCoefficientInput R Q p τ (P.coordinate x).2))) =
      ((Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y) *
        ((R.numerator v).eval (P.coordinate x).2 /
          (R.denominator v).eval (P.coordinate x).2) : ℝ) : ℂ) := by
  dsimp only
  rw [preparedScaledRationalCoefficientMap_coefficients_actual R hC hopen Q E hx,
    rationalStateFunction_arguments]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,
    ← RationalScalarData.eval_eq_sum_coeff _ (R.numerator_degree _),
    ← RationalScalarData.eval_eq_sum_coeff _ (R.denominator_degree _), mul_div_assoc]

#print axioms preparedScaledRationalCoefficientMap_state_coefficients_actual
#print axioms preparedScaledRationalCoefficientMap_coefficients_actual
#print axioms preparedScaledRationalCoefficientMap_actual

end Hilbert16.ScalarSubdivision
