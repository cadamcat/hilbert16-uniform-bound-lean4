import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRationalPowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PolynomialFamilyEvaluation
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedClockContinuity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Definability and physical continuity of prepared rational jets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def ScaledRationalScalarData.rationalValue (R : ScaledRationalScalarData P M q)
    (x : Space (a + 2)) : ℝ :=
  (R.numerator (clockBasePoint P x)).eval (P.coordinate x).2 /
    (R.denominator (clockBasePoint P x)).eval (P.coordinate x).2

def ScaledRationalScalarData.rationalStateDerivative (R : ScaledRationalScalarData P M q)
    (x : Space (a + 2)) : ℝ :=
  deriv (fun z : ℝ => (R.numerator (clockBasePoint P x)).eval z /
    (R.denominator (clockBasePoint P x)).eval z) (P.coordinate x).2

theorem preparedScaled_coefficients_continuous {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (k : Fin ((M + 1) + (q + 1))) (p : Space a) :
    ContinuousOn (fun z : Plane => R.coefficients (clockBasePoint P
      (Fin.append p (planeCoordinates z))) k)
      {z | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C} := by
  simpa only [ScaledRationalScalarData.preparationData_coefficient] using
    preparedClockDatum_continuous P hC hopen Q (scaledCoefficientSlot k) p

/-- Full coefficient preparation makes the normalized value and its
state derivative definable and continuous on every physical fiber.
No openness in ordinary parameters is required.
Source: 09-subdivision.tex:355–401. -/
theorem preparedScaledRationalJets_regular {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (hR : R.DefinableOn C) (Q : PreparedFamily C R.preparationData) :
    GloballySubanalyticOn (preparedClockRegion P C) R.rationalValue ∧
      GloballySubanalyticOn (preparedClockRegion P C) R.rationalStateDerivative ∧
      (∀ p : Space a, ContinuousOn (fun z : Plane => R.rationalValue (Fin.append p (planeCoordinates z)))
        {z | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C}) ∧
      (∀ p : Space a, ContinuousOn (fun z : Plane => R.rationalStateDerivative
        (Fin.append p (planeCoordinates z)))
        {z | Fin.append p (planeCoordinates z) ∈ preparedClockRegion P C}) := by
  let T := preparedClockPiece P hC hopen Q
  let N (x : Space (a + 2)) := R.numerator (clockBasePoint P x)
  let D (x : Space (a + 2)) := R.denominator (clockBasePoint P x)
  let z (x : Space (a + 2)) := (P.coordinate x).2
  have hclock (j) : GloballySubanalyticOn T.region (clockInput P j) :=
    globallySubanalyticOn_mono (clockInput_definable P j) T.region_definable (fun _ hx => hx.1)
  have hN : DefinablePolynomialFamily T.region N :=
    hR.1.comp_tuple T.region_definable (clockInput P) hclock (fun _ hx => hx.2)
  have hD : DefinablePolynomialFamily T.region D :=
    hR.2.1.comp_tuple T.region_definable (clockInput P) hclock (fun _ hx => hx.2)
  have hz : GloballySubanalyticOn T.region z :=
    globallySubanalyticOn_mono (by simpa [z] using P.coordinate_definable 1)
      T.region_definable (fun _ hx => hx.1)
  have hNe := hN.eval_at (fun x => R.numerator_degree _) hz
  have hDe := hD.eval_at (fun x => R.denominator_degree _) hz
  have hNd := hN.derivative.eval_at
    (fun x => (N x).natDegree_derivative_le.trans ((Nat.sub_le _ _).trans (R.numerator_degree _))) hz
  have hDd := hD.derivative.eval_at
    (fun x => (D x).natDegree_derivative_le.trans ((Nat.sub_le _ _).trans (R.denominator_degree _))) hz
  have hnum := globallySubanalyticOn_signed_sub
    (globallySubanalyticOn_mul hNd hDe) (globallySubanalyticOn_mul hNe hDd) 1
  simp only [one_mul] at hnum
  have hformula (x : Space (a + 2)) (hx : x ∈ T.region) :
      R.rationalStateDerivative x =
        ((N x).derivative.eval (z x) * (D x).eval (z x) -
          (N x).eval (z x) * (D x).derivative.eval (z x)) / (D x).eval (z x) ^ 2 :=
    deriv_polynomial_quotient _ _ (R.denominator_nonzero x hx.1)
  refine ⟨globallySubanalyticOn_div hNe hDe,
    globallySubanalyticOn_eqOn (globallySubanalyticOn_div hnum (globallySubanalyticOn_pow hDe 2))
      (fun x hx => (hformula x hx).symm), ?_⟩
  have hregular (p : Space a) :
      ContinuousOn (fun w : Plane => R.rationalValue (Fin.append p (planeCoordinates w)))
        {w | Fin.append p (planeCoordinates w) ∈ T.region} ∧
      ContinuousOn (fun w : Plane => R.rationalStateDerivative (Fin.append p (planeCoordinates w)))
        {w | Fin.append p (planeCoordinates w) ∈ T.region} := by
    have hcN (k : ℕ) : ContinuousOn (fun w : Plane =>
        (N (Fin.append p (planeCoordinates w))).coeff k)
        {w | Fin.append p (planeCoordinates w) ∈ T.region} := by
      by_cases hk : k < M + 1
      · change ContinuousOn (fun w : Plane =>
          (R.numerator (clockBasePoint P (Fin.append p (planeCoordinates w)))).coeff k)
          {w | Fin.append p (planeCoordinates w) ∈ preparedClockRegion P C}
        simpa only [ScaledRationalScalarData.coefficients, Fin.append_left] using
          preparedScaled_coefficients_continuous R hC hopen Q (Fin.castAdd (q + 1) ⟨k, hk⟩) p
      · have heq : (fun w : Plane => (N (Fin.append p (planeCoordinates w))).coeff k) = fun _ => 0 := by
          funext w
          exact Polynomial.coeff_eq_zero_of_natDegree_lt ((R.numerator_degree _).trans_lt (by omega))
        rw [heq]
        exact continuousOn_const
    have hcD (k : ℕ) : ContinuousOn (fun w : Plane =>
        (D (Fin.append p (planeCoordinates w))).coeff k)
        {w | Fin.append p (planeCoordinates w) ∈ T.region} := by
      by_cases hk : k < q + 1
      · change ContinuousOn (fun w : Plane =>
          (R.denominator (clockBasePoint P (Fin.append p (planeCoordinates w)))).coeff k)
          {w | Fin.append p (planeCoordinates w) ∈ preparedClockRegion P C}
        simpa only [ScaledRationalScalarData.coefficients, Fin.append_right] using
          preparedScaled_coefficients_continuous R hC hopen Q (Fin.natAdd (M + 1) ⟨k, hk⟩) p
      · have heq : (fun w : Plane => (D (Fin.append p (planeCoordinates w))).coeff k) = fun _ => 0 := by
          funext w
          exact Polynomial.coeff_eq_zero_of_natDegree_lt ((R.denominator_degree _).trans_lt (by omega))
        rw [heq]
        exact continuousOn_const
    have hzc : ContinuousOn (fun w : Plane => z (Fin.append p (planeCoordinates w)))
        {w | Fin.append p (planeCoordinates w) ∈ T.region} :=
      fun w hw => (P.coordinate_analytic p w hw.1).continuousAt.snd.continuousWithinAt
    have hNc := polynomialFamily_eval_continuousOn (fun _ => R.numerator_degree _) hcN hzc
    have hDc := polynomialFamily_eval_continuousOn (fun _ => R.denominator_degree _) hcD hzc
    have hNdc := polynomialFamily_eval_continuousOn
      (fun _ => (N _).natDegree_derivative_le.trans ((Nat.sub_le _ _).trans (R.numerator_degree _)))
      (polynomialFamily_derivative_coeff_continuousOn hcN) hzc
    have hDdc := polynomialFamily_eval_continuousOn
      (fun _ => (D _).natDegree_derivative_le.trans ((Nat.sub_le _ _).trans (R.denominator_degree _)))
      (polynomialFamily_derivative_coeff_continuousOn hcD) hzc
    refine ⟨hNc.div hDc (fun w hw => R.denominator_nonzero _ hw.1), ?_⟩
    apply (((hNdc.mul hDc).sub (hNc.mul hDdc)).div (hDc.pow 2)
      (fun w hw => pow_ne_zero 2 (R.denominator_nonzero _ hw.1))).congr
    intro w hw
    exact hformula _ hw
  exact ⟨fun p => (hregular p).1, fun p => (hregular p).2⟩

#print axioms preparedScaled_coefficients_continuous
#print axioms preparedScaledRationalJets_regular

end Hilbert16.ScalarSubdivision
