import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.PreparedBoundedOrdinaryData
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Preparing normalized coefficients with their scale and old clock -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def scaledCoefficientSlot (k : Fin ((M + 1) + (q + 1))) :
    Fin ((((M + 1) + (q + 1)) + 1) + 1) := k.castSucc.castSucc

def scaledScaleSlot (M q : ℕ) : Fin ((((M + 1) + (q + 1)) + 1) + 1) :=
  (Fin.last ((M + 1) + (q + 1))).castSucc

def scaledClockSlot (M q : ℕ) : Fin ((((M + 1) + (q + 1)) + 1) + 1) :=
  Fin.last (((M + 1) + (q + 1)) + 1)

def ScaledRationalScalarData.preparationData (R : ScaledRationalScalarData P M q) :
    Fin ((((M + 1) + (q + 1)) + 1) + 1) → Space (a + 1) → ℝ :=
  Fin.snoc (Fin.snoc (fun k v => R.coefficients v k) R.scale) (fun v => v (Fin.last a))

theorem ScaledRationalScalarData.preparationData_coefficient (R : ScaledRationalScalarData P M q)
    (k : Fin ((M + 1) + (q + 1))) (v : Space (a + 1)) :
    R.preparationData (scaledCoefficientSlot k) v = R.coefficients v k := by
  simp only [preparationData, scaledCoefficientSlot, Fin.snoc_castSucc]

theorem ScaledRationalScalarData.preparationData_scale (R : ScaledRationalScalarData P M q)
    (v : Space (a + 1)) : R.preparationData (scaledScaleSlot M q) v = R.scale v := by
  simp only [preparationData, scaledScaleSlot, Fin.snoc_castSucc, Fin.snoc_last]

theorem ScaledRationalScalarData.preparationData_clock (R : ScaledRationalScalarData P M q)
    (v : Space (a + 1)) : R.preparationData (scaledClockSlot M q) v = v (Fin.last a) := by
  simp only [preparationData, scaledClockSlot, Fin.snoc_last]

theorem ScaledRationalScalarData.preparationData_definable (R : ScaledRationalScalarData P M q)
    {B : Set (Space (a + 1))} (hB : GloballySubanalytic B) (hR : R.DefinableOn B)
    (k : Fin ((((M + 1) + (q + 1)) + 1) + 1)) : GloballySubanalyticOn B (R.preparationData k) := by
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simpa only [preparationData, Fin.snoc_last, MvPolynomial.eval_X] using
      globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X (Fin.last a))
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa only [preparationData, Fin.snoc_castSucc, Fin.snoc_last] using hR.2.2
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simpa only [preparationData, Fin.snoc_castSucc, coefficients, Fin.append_left] using hR.1 k.val
      · simpa only [preparationData, Fin.snoc_castSucc, coefficients, Fin.append_right] using hR.2.1 k.val

def scaledPreparedMonomials {C : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily C R.preparationData) :
    Fin (Q.argumentCount + ((M + 1) + (q + 1))) → Space a → ℝ :=
  Fin.append Q.argumentCoefficient (fun k => Q.coefficient (scaledCoefficientSlot k))

def scaledPreparedPowers {C : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily C R.preparationData) :
    Fin (Q.argumentCount + ((M + 1) + (q + 1))) → ℚ :=
  Fin.append Q.argumentExponent (fun k => Q.exponent (scaledCoefficientSlot k))

theorem scaledPreparedOrdinary_bounded {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ p ∈ Preparation.parameterBase C,
      ‖ordinaryPureData (scaledPreparedMonomials R Q) (scaledPreparedPowers R Q) p‖ ≤ L := by
  apply PreparedFamily.bounded_ordinary_data Q scaledCoefficientSlot hB
  intro v hv k
  simpa only [ScaledRationalScalarData.preparationData_coefficient] using hb v hv k

#print axioms ScaledRationalScalarData.preparationData_definable
#print axioms scaledPreparedOrdinary_bounded

end Hilbert16.ScalarSubdivision
