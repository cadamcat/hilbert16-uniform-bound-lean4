import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateContactArguments
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # Exact normalized coefficient inputs in a contact clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def preparedScaledContactInput {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (baseline : Space a → ℝ) (p : Space a) (θ s : ℝ) :
    Space ((Q.argumentCount + ((M + 1) + (q + 1))) + 1 + 1) :=
  stateContactArguments (fun j => scaledPreparedMonomials R Q j p *
    Real.rpow (baseline p) (scaledPreparedPowers R Q j : ℝ)) (θ / baseline p) s

theorem preparedScaledCoefficientInput_pure {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (p : Space a) (τ s : ℝ) :
    preparedScaledCoefficientInput R Q p τ s =
      Fin.append (fun j => scaledPreparedMonomials R Q j p *
        Real.rpow τ (scaledPreparedPowers R Q j : ℝ)) (fun _ : Fin 1 => s) := by
  exact (statePureArgumentMap_scaledInput R Q p τ s).symm.trans
    (statePureArgumentMap_profiles (scaledPreparedMonomials R Q) (scaledPreparedPowers R Q) p τ s)

/-- Contact reconstruction retains every normalized coefficient slot,
every common unit argument and the same independent state coordinate.
Source: 09-subdivision.tex:122–146,384–401. -/
theorem preparedScaledContactInput_identity {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (baseline : Space a → ℝ) (p : Space a) {θ : ℝ}
    (ht : 0 < baseline p) (hθ : 0 < θ) (s : ℝ) :
    stateContactArgumentMap (fun j => (scaledPreparedPowers R Q j : ℝ))
      (complexify (preparedScaledContactInput R Q baseline p θ s)) =
      complexify (preparedScaledCoefficientInput R Q p (baseline p + θ) s) :=
  (stateContactArgumentMap_profiles (scaledPreparedMonomials R Q) (scaledPreparedPowers R Q)
    p ht hθ s).trans (congrArg complexify (preparedScaledCoefficientInput_pure R Q p _ s).symm)

def preparedScaledContactFunction {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (E : RealComplexStrongUnits Q.unit)
    (z : ComplexSpace ((Q.argumentCount + ((M + 1) + (q + 1))) + 1 + 1)) : ℂ :=
  contactComplexPower ((preparedScaledPower R Q : ℝ) - 1) (stateContactParameter z) *
    rationalStateFunction M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
      (stateContactArgumentMap (fun j => (scaledPreparedPowers R Q j : ℝ)) z))

theorem preparedScaledContactFunction_value {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (E : RealComplexStrongUnits Q.unit) (baseline : Space a → ℝ) (p : Space a) {θ : ℝ}
    (ht : 0 < baseline p) (hθ : 0 < θ) (s : ℝ) :
    preparedScaledContactFunction R Q E
      (complexify (preparedScaledContactInput R Q baseline p θ s)) =
      (Real.rpow (1 + θ / baseline p) ((preparedScaledPower R Q : ℝ) - 1) : ℂ) *
        rationalStateFunction M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
          (complexify (preparedScaledCoefficientInput R Q p (baseline p + θ) s))) := by
  rw [preparedScaledContactFunction, preparedScaledContactInput_identity R Q baseline p ht hθ s]
  congr 1
  have hp : stateContactParameter (complexify (preparedScaledContactInput R Q baseline p θ s)) =
      (θ / baseline p : ℝ) := by
    rw [preparedScaledContactInput, stateContactArguments_complexify, stateContactParameter_arguments]
  rw [hp]
  exact contactComplexPower_real _ _ (by positivity)

#print axioms preparedScaledCoefficientInput_pure
#print axioms preparedScaledContactInput_identity
#print axioms preparedScaledContactFunction_value

end Hilbert16.ScalarSubdivision
