import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.MovingCenterRationalData
import Hilbert16.ScalarSubdivision.PhysicalCharts
import Hilbert16.ScalarSubdivision.PhysicalPoleRational
import Hilbert16.ScalarSubdivision.PhysicalRationalScalarData
import Hilbert16.ScalarSubdivision.RationalPolynomialDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ShiftedDenominators
import Hilbert16.ScalarSubdivision.StateScaling
import Hilbert16.ScalarSubdivision.StateScalingRationalData
/-! # Definable finite rational coefficients retained during subdivision -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def RationalScalarData.DefinableOn (R : RationalScalarData P M q) (B : Set (Space (a + 1))) : Prop :=
  DefinablePolynomialFamily B R.numerator ∧ DefinablePolynomialFamily B R.denominator

def RationalScalarData.preparationData (R : RationalScalarData P M q) :
    Fin ((M + 1) + (q + 1)) → Space (a + 1) → ℝ := fun k v => R.coefficients v k

theorem RationalScalarData.preparationData_definable (R : RationalScalarData P M q)
    {B : Set (Space (a + 1))} (hR : R.DefinableOn B) (k : Fin ((M + 1) + (q + 1))) :
    GloballySubanalyticOn B (R.preparationData k) := by
  change GloballySubanalyticOn B (fun v => R.coefficients v k)
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [RationalScalarData.preparationData, RationalScalarData.coefficients, Fin.append_left] using hR.1 k.val
  · simpa only [RationalScalarData.preparationData, RationalScalarData.coefficients, Fin.append_right] using hR.2 k.val

theorem horizontalRationalScalarData_definable (A : PolynomialFieldFamily d a)
    {B : Set (Space (a + 1))} (hB : GloballySubanalytic B) :
    (horizontalRationalScalarData A).DefinableOn B :=
  ⟨fiberPolynomial_definable _ hB, fiberPolynomial_definable _ hB⟩

theorem verticalRationalScalarData_definable (A : PolynomialFieldFamily d a)
    {B : Set (Space (a + 1))} (hB : GloballySubanalytic B) :
    (verticalRationalScalarData A).DefinableOn B :=
  ⟨fiberPolynomial_definable _ hB, fiberPolynomial_definable _ hB⟩

theorem RationalScalarData.movingCenter_definable (R : RationalScalarData P M q)
    (c : Space a → ℝ → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (D : MovingCenterDomain P c σ) {B : Set (Space (a + 1))} (hB : GloballySubanalytic B)
    (hR : R.DefinableOn B)
    (hc : GloballySubanalyticOn B (fun v => c (Fin.init v) (v (Fin.last a))))
    (hdc : GloballySubanalyticOn B (fun v => deriv (c (Fin.init v)) (v (Fin.last a)))) :
    (R.movingCenter c hσ D).DefinableOn B := by
  have ht : GloballySubanalyticOn B (fun v => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X (Fin.last a))
  have hs : GloballySubanalyticOn B (fun _ => σ) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C σ)
  exact ⟨translatedNumerator_definable hB hR.1 hR.2
      (fun v _ => R.numerator_degree v) (fun v _ => R.denominator_degree v) hc ht hdc σ,
    translatedPolynomial_definable hB hR.2 (fun v _ => R.denominator_degree v) hc hs⟩

theorem RationalScalarData.stateScaling_definable (R : RationalScalarData P M q)
    (s : Space a → ℝ → ℝ) (D : StateScalingDomain P s)
    {B : Set (Space (a + 1))} (hB : GloballySubanalytic B) (hR : R.DefinableOn B)
    (hs : GloballySubanalyticOn B (fun v => s (Fin.init v) (v (Fin.last a))))
    (hγ : GloballySubanalyticOn B (fun v => v (Fin.last a) *
      deriv (s (Fin.init v)) (v (Fin.last a)) / s (Fin.init v) (v (Fin.last a)))) :
    (R.stateScaling s D).DefinableOn B :=
  rescaledPolynomials_definable hB hR.1 hR.2
    (fun v _ => R.numerator_degree v) (fun v _ => R.denominator_degree v) hs hγ

#print axioms RationalScalarData.preparationData_definable
#print axioms horizontalRationalScalarData_definable
#print axioms verticalRationalScalarData_definable
#print axioms RationalScalarData.movingCenter_definable
#print axioms RationalScalarData.stateScaling_definable

end Hilbert16.ScalarSubdivision
