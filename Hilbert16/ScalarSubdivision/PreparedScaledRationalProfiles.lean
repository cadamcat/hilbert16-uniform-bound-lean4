import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledRationalClock
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # Bounded ordinary data and pure-time profiles of normalized scalar fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic GloballySubanalyticOn parameterBase)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def preparedScaledOrdinary {C : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily C R.preparationData) : Space a → Space (Q.argumentCount + ((M + 1) + (q + 1))) :=
  ordinaryPureData (scaledPreparedMonomials R Q) (scaledPreparedPowers R Q)

def preparedScaledProfiles {C : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily C R.preparationData) : ScalarProfiles a :=
  pureTimeProfiles (scaledPreparedMonomials R Q) (scaledPreparedPowers R Q)

def preparedScaledAmplitude {C : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily C R.preparationData) (p : Space a) : ℝ :=
  Q.coefficient (scaledScaleSlot M q) p / Q.coefficient (scaledClockSlot M q) p

def preparedScaledPower {C : Set (Space (a + 1))} (R : ScaledRationalScalarData P M q)
    (Q : PreparedFamily C R.preparationData) : ℚ :=
  1 + Q.exponent (scaledScaleSlot M q) - Q.exponent (scaledClockSlot M q)

theorem statePureArgumentMap_scaledInput {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (p : Space a) (τ z : ℝ) :
    statePureArgumentMap (scaledPreparedPowers R Q)
      (stateProfileArguments (preparedScaledOrdinary R Q p)
        ((preparedScaledProfiles R Q).value p τ 1) z) =
      preparedScaledCoefficientInput R Q p τ z := by
  simp only [preparedScaledOrdinary, preparedScaledProfiles]
  rw [statePureArgumentMap_profiles]
  change Fin.append (fun k => scaledPreparedMonomials R Q k p *
      Real.rpow τ (scaledPreparedPowers R Q k : ℝ)) (fun _ : Fin 1 => z) =
    Fin.append (Fin.append (preparationArguments Q p τ)
      (fun k => Q.coefficient (scaledCoefficientSlot k) p *
        Real.rpow τ (Q.exponent (scaledCoefficientSlot k) : ℝ))) (fun _ : Fin 1 => z)
  congr 1
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
    simp only [scaledPreparedMonomials, scaledPreparedPowers, preparationArguments,
      Fin.append_left, Fin.append_right]

/-- The actual normalized field retains its positive scale-to-clock
amplitude, rational power and complete joint analytic coefficient map.
Source: 09-subdivision.tex:384–401. -/
theorem preparedScaledSplit_scalar_identity {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let T := preparedClockPiece P hC hopen Q
    let τ := (T.coordinate x).1
    0 < preparedScaledAmplitude R Q p ∧ T.scalar p (T.coordinate x) =
      preparedScaledAmplitude R Q p * Real.rpow τ (preparedScaledPower R Q : ℝ) *
        (rationalStateFunction M q
          (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
            (complexify (stateProfileArguments (preparedScaledOrdinary R Q p)
              ((preparedScaledProfiles R Q).value p τ 1) (T.coordinate x).2)))).re := by
  have h := preparedScaledRationalClock_identity R hC hopen Q E hx
  dsimp only
  unfold preparedRationalSplitMap
  rw [statePureArgumentMap_complexify, statePureArgumentMap_scaledInput]
  exact h

theorem scaledPreparedMonomials_definable {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    (k : Fin (Q.argumentCount + ((M + 1) + (q + 1)))) :
    GloballySubanalyticOn (parameterBase C) (scaledPreparedMonomials R Q k) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simpa only [scaledPreparedMonomials, Fin.append_left] using Q.argumentDefinable k
  · simpa only [scaledPreparedMonomials, Fin.append_right] using Q.coefficientDefinable (scaledCoefficientSlot k)

theorem preparedScaledOrdinary_definable {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (Q : PreparedFamily C R.preparationData)
    (k : Fin (Q.argumentCount + ((M + 1) + (q + 1)))) :
    GloballySubanalyticOn (preparedClockRegion P C)
      (fun x => preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)) k) := by
  have hb := preparedParameterDatum_definable P hC (scaledPreparedMonomials_definable R Q k)
  by_cases h : scaledPreparedPowers R Q k = 0
  · simpa only [preparedScaledOrdinary, ordinaryPureData, h, ↓reduceIte] using hb
  · have hz := globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain hb)
      (0 : MvPolynomial (Fin (a + 2)) ℝ)
    simpa only [preparedScaledOrdinary, ordinaryPureData, h, ↓reduceIte, map_zero] using hz

theorem preparedScaledProfiles_coefficient_definable {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (Q : PreparedFamily C R.preparationData) (k : Fin (preparedScaledProfiles R Q).count) :
    GloballySubanalyticOn (preparedClockRegion P C)
      (fun x => (preparedScaledProfiles R Q).coefficient k (fun j => x (Fin.castAdd 2 j))) := by
  have hb := preparedParameterDatum_definable P hC (scaledPreparedMonomials_definable R Q k)
  by_cases h : scaledPreparedPowers R Q k = 0
  · have hz := globallySubanalytic_polynomialGraphOn (globallySubanalyticOn_domain hb)
      (0 : MvPolynomial (Fin (a + 2)) ℝ)
    simpa only [preparedScaledProfiles, pureTimeProfiles, h, ↓reduceIte, map_zero] using hz
  · simpa only [preparedScaledProfiles, pureTimeProfiles, h, ↓reduceIte] using hb

theorem preparedScaledOrdinaryState_isCompact {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (Q : PreparedFamily C R.preparationData)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ) :
    IsCompact (closure ((fun x : Space (a + 2) =>
      (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
        preparedClockRegion P C)) := by
  obtain ⟨L, _, hL⟩ := scaledPreparedOrdinary_bounded R Q hB hb
  apply ((isCompact_closedBall (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) L).prod
    (isCompact_Icc : IsCompact (Icc (-ρ) ρ))).of_isClosed_subset isClosed_closure
  apply (Metric.isClosed_closedBall.prod isClosed_Icc).closure_subset_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, abs_le.mp (hs x hx)⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply hL
  exact ⟨(P.coordinate x).1, by simpa only [clockBasePoint_eq] using hx.2⟩

#print axioms statePureArgumentMap_scaledInput
#print axioms preparedScaledSplit_scalar_identity
#print axioms scaledPreparedMonomials_definable
#print axioms preparedScaledOrdinary_definable
#print axioms preparedScaledProfiles_coefficient_definable
#print axioms preparedScaledOrdinaryState_isCompact

end Hilbert16.ScalarSubdivision
