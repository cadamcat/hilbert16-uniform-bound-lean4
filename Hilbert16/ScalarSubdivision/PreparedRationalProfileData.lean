import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalDataIdentity
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # Definability of the actual prepared rational profile data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def preparedRationalOrdinary {C : Set (Space (a + 1))} (R : RationalScalarData P M q)
    (Q : PreparedFamily C R.clockPreparationData) : Space a → Space (Q.argumentCount + ((M + 1) + (q + 1))) :=
  ordinaryPureData (preparedCoefficientMonomials R Q) (preparedCoefficientPowers R Q)

def preparedRationalProfiles {C : Set (Space (a + 1))} (R : RationalScalarData P M q)
    (Q : PreparedFamily C R.clockPreparationData) : ScalarProfiles a :=
  pureTimeProfiles (preparedCoefficientMonomials R Q) (preparedCoefficientPowers R Q)

theorem preparedParameterDatum_definable {C : Set (Space (a + 1))}
    (P : ScalarIdentityPiece A) (hC : GloballySubanalytic C) {f : Space a → ℝ}
    (hf : GloballySubanalyticOn (parameterBase C) f) :
    GloballySubanalyticOn (preparedClockRegion P C) (fun x => f (fun j => x (Fin.castAdd 2 j))) := by
  have hreg : GloballySubanalytic (preparedClockRegion P C) :=
    globallySubanalytic_definable_preimage P.region_definable (clockInput P) (clockInput_definable P) hC
  have hp := globallySubanalyticOn_polynomial_preimage hf
    (fun j => MvPolynomial.X (Fin.castAdd 2 j))
  simp only [MvPolynomial.eval_X] at hp
  exact globallySubanalyticOn_mono hp hreg (fun x hx =>
    ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩)

theorem preparedCoefficientMonomials_definable {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (Q : PreparedFamily C R.clockPreparationData)
    (k : Fin (Q.argumentCount + ((M + 1) + (q + 1)))) :
    GloballySubanalyticOn (parameterBase C) (preparedCoefficientMonomials R Q k) := by
  dsimp only [preparedCoefficientMonomials]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [Fin.append_left] using Q.argumentDefinable k
  · simpa only [Fin.append_right] using Q.coefficientDefinable k.castSucc

theorem preparedRationalOrdinary_definable {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (hC : GloballySubanalytic C)
    (Q : PreparedFamily C R.clockPreparationData)
    (k : Fin (Q.argumentCount + ((M + 1) + (q + 1)))) :
    GloballySubanalyticOn (preparedClockRegion P C)
      (fun x => preparedRationalOrdinary R Q (fun j => x (Fin.castAdd 2 j)) k) := by
  have hb := preparedParameterDatum_definable P hC (preparedCoefficientMonomials_definable R Q k)
  by_cases h : preparedCoefficientPowers R Q k = 0
  · simpa only [preparedRationalOrdinary, ordinaryPureData, h, ↓reduceIte] using hb
  · have hz := globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain hb) (0 : MvPolynomial (Fin (a + 2)) ℝ)
    simpa only [preparedRationalOrdinary, ordinaryPureData, h, ↓reduceIte, map_zero] using hz

theorem preparedRationalProfiles_coefficient_definable {C : Set (Space (a + 1))}
    (R : RationalScalarData P M q) (hC : GloballySubanalytic C)
    (Q : PreparedFamily C R.clockPreparationData) (k : Fin (preparedRationalProfiles R Q).count) :
    GloballySubanalyticOn (preparedClockRegion P C)
      (fun x => (preparedRationalProfiles R Q).coefficient k (fun j => x (Fin.castAdd 2 j))) := by
  have hb := preparedParameterDatum_definable P hC (preparedCoefficientMonomials_definable R Q k)
  by_cases h : preparedCoefficientPowers R Q k = 0
  · have hz := globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain hb) (0 : MvPolynomial (Fin (a + 2)) ℝ)
    simpa only [preparedRationalProfiles, pureTimeProfiles, h, ↓reduceIte, map_zero] using hz
  · simpa only [preparedRationalProfiles, pureTimeProfiles, h, ↓reduceIte] using hb

theorem preparedRationalSplit_domain_open {s : ℕ}
    {U : Fin (((M + 1) + (q + 1)) + 1) → Space s → ℝ} (E : RealComplexStrongUnits U)
    (r : Fin (s + ((M + 1) + (q + 1))) → ℚ) :
    IsOpen {z : ComplexSpace ((s + ((M + 1) + (q + 1))) + (s + ((M + 1) + (q + 1))) + 1) |
      preparedRationalUnitArguments (statePureArgumentMap r z) ∈ E.domain} := by
  have hargs : Continuous (preparedRationalUnitArguments (s := s) (M := M) (q := q)) :=
    continuous_pi (fun _ => continuous_apply _)
  exact E.domain_open.preimage (hargs.comp
    (continuous_iff_continuousAt.mpr (fun z => (statePureArgumentMap_analytic r z).continuousAt)))

#print axioms preparedParameterDatum_definable
#print axioms preparedCoefficientMonomials_definable
#print axioms preparedRationalOrdinary_definable
#print axioms preparedRationalProfiles_coefficient_definable
#print axioms preparedRationalSplit_domain_open

end Hilbert16.ScalarSubdivision
