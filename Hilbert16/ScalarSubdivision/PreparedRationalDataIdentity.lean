import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockData
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Actual reconstruction of prepared rational coefficients -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn argumentCube)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def RationalScalarData.clockPreparationData (R : RationalScalarData P M q) :
    Fin (((M + 1) + (q + 1)) + 1) → Space (a + 1) → ℝ :=
  Fin.snoc R.preparationData (fun v => v (Fin.last a))

theorem RationalScalarData.clockPreparationData_definable (R : RationalScalarData P M q)
    {B : Set (Space (a + 1))} (hB : GloballySubanalytic B) (hR : R.DefinableOn B)
    (k : Fin (((M + 1) + (q + 1)) + 1)) : GloballySubanalyticOn B (R.clockPreparationData k) := by
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simpa only [RationalScalarData.clockPreparationData, Fin.snoc_last, MvPolynomial.eval_X] using
      globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X (Fin.last a))
  · simpa only [RationalScalarData.clockPreparationData, Fin.snoc_castSucc] using
      R.preparationData_definable hR k

def preparedCoefficientInput {C : Set (Space (a + 1))} (R : RationalScalarData P M q)
    (Q : PreparedFamily C R.clockPreparationData) (p : Space a) (τ z : ℝ) :
    Space ((Q.argumentCount + ((M + 1) + (q + 1))) + 1) :=
  stateProfileArguments (preparationArguments Q p τ)
    (fun k : Fin ((M + 1) + (q + 1)) => Q.coefficient k.castSucc p * Real.rpow τ (Q.exponent k.castSucc : ℝ)) z

/-- The actual prepared input reconstructs the old rational field times
the orientation and reciprocal old-clock unit. No center drift or clock
multiplier is discarded. Source: 09-subdivision.tex:384–401,407–419. -/
theorem preparedRationalCoefficientMap_actual {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.clockPreparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let y := preparationArguments Q p τ
    rationalStateFunction M q (preparedRationalCoefficientMap E Q.side
      (complexify (preparedCoefficientInput R Q p τ (P.coordinate x).2))) =
      ((Q.side / Q.unit (Fin.last ((M + 1) + (q + 1))) y *
        P.scalar p (P.coordinate x) : ℝ) : ℂ) := by
  let p : Space a := fun j => x (Fin.castAdd 2 j)
  let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
  let y := preparationArguments Q p τ
  let t : Space ((M + 1) + (q + 1)) :=
    fun k => Q.coefficient k.castSucc p * Real.rpow τ (Q.exponent k.castSucc : ℝ)
  let v := clockBasePoint P x
  let α := Q.side / Q.unit (Fin.last ((M + 1) + (q + 1))) y
  have hy : y ∈ argumentCube Q.argumentCount := preparedClockPiece_bounded_arguments P hC hopen Q x hx
  have hcoeff (k : Fin ((M + 1) + (q + 1))) : t k * Q.unit k.castSucc y = R.coefficients v k := by
    have h := preparedClockPiece_representation P hC hopen Q k.castSucc x hx
    simp only [RationalScalarData.clockPreparationData, Fin.snoc_castSucc,
      RationalScalarData.preparationData] at h
    dsimp only [t, y, preparationArguments, p, τ, v]
    exact h.symm
  have hunit : preparedRationalUnitArguments
      (complexify (preparedCoefficientInput R Q p τ (P.coordinate x).2)) ∈ E.domain := by
    have hargs : preparedRationalUnitArguments
        (complexify (preparedCoefficientInput R Q p τ (P.coordinate x).2)) = complexify y := by
      unfold preparedRationalUnitArguments
      funext k
      simp only [complexify, preparedCoefficientInput, stateProfileArguments, Fin.append_left]
      rfl
    rw [hargs]
    exact E.cube ⟨y, hy, rfl⟩
  have hmap : preparedRationalCoefficientMap E Q.side
      (complexify (preparedCoefficientInput R Q p τ (P.coordinate x).2)) =
      complexify (stateProfileArguments (fun k : Fin (M + 1) => α * (R.numerator v).coeff k.val)
        (fun k : Fin (q + 1) => (R.denominator v).coeff k.val) (P.coordinate x).2) := by
    rw [preparedRationalCoefficientMap_real E Q.side _ hunit]
    congr 1
    funext k
    dsimp only [preparedRationalRealMap, preparedCoefficientInput, stateProfileArguments]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [Fin.append_left, Fin.append_right]
        change α * t (Fin.castAdd (q + 1) k) * Q.unit (Fin.castAdd (q + 1) k).castSucc y = _
        rw [mul_assoc, hcoeff]
        simp only [RationalScalarData.coefficients, Fin.append_left]
      · simp only [Fin.append_left, Fin.append_right]
        change t (Fin.natAdd (M + 1) k) * Q.unit (Fin.natAdd (M + 1) k).castSucc y = _
        rw [hcoeff]
        simp only [RationalScalarData.coefficients, Fin.append_right]
    · simp only [Fin.append_right]
  change rationalStateFunction M q _ = ((α * P.scalar p (P.coordinate x) : ℝ) : ℂ)
  rw [hmap, rationalStateFunction_arguments]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,
    ← RationalScalarData.eval_eq_sum_coeff _ (R.numerator_degree v),
    ← RationalScalarData.eval_eq_sum_coeff _ (R.denominator_degree v), mul_div_assoc,
    ← R.actual x hx.1]

#print axioms RationalScalarData.clockPreparationData_definable
#print axioms preparedRationalCoefficientMap_actual

end Hilbert16.ScalarSubdivision
