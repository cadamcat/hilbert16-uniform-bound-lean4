import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PairedStateFirstJets
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalJetRegularity
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledContactInput
import Hilbert16.ScalarSubdivision.PreparedScaledDerivativeMargins
import Hilbert16.ScalarSubdivision.PreparedScaledPureFields
import Hilbert16.ScalarSubdivision.PreparedScaledPureState
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledStateDerivatives
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # First-jet margins on the full prepared pure-state closure -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The full pure-time coefficient tuple recovers the normalized rational
state function for every state, including its old clock quotient.
Source: 09-subdivision.tex:384–401. -/
theorem preparedScaledPure_state_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (F : BoundedAnalyticField ((Q.argumentCount + ((M + 1) + (q + 1))) + 1))
    (hF : F.value = fun z => rationalStateFunction M q
      (preparedRationalCoefficientMap E.scaleClockQuotient Q.side z))
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) (s : ℝ) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let y := preparationArguments Q p τ
    pairedStateValue F (preparedScaledPureState R hC hopen Q x).1 s =
      Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y) *
        ((R.numerator (clockBasePoint P x)).eval s /
          (R.denominator (clockBasePoint P x)).eval s) := by
  dsimp only
  change (F.value (complexify (Fin.append (preparedScaledPureState R hC hopen Q x).1
    (fun _ : Fin 1 => s)))).re = _
  rw [hF]
  have hpure : Fin.append (preparedScaledPureState R hC hopen Q x).1
      (fun _ : Fin 1 => s) = preparedScaledCoefficientInput R Q
        (fun j => x (Fin.castAdd 2 j)) ((preparedClockPiece P hC hopen Q).coordinate x).1 s :=
    (preparedScaledCoefficientInput_pure R Q _ _ s).symm
  rw [hpure]
  simpa only [preparedRationalSplitMap, statePureArgumentMap_complexify,
    statePureArgumentMap_scaledInput] using preparedScaledSplit_state_actual R hC hopen Q E hx s

theorem preparedScaledPure_firstJet_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (F : BoundedAnalyticField ((Q.argumentCount + ((M + 1) + (q + 1))) + 1))
    (hF : F.value = fun z => rationalStateFunction M q
      (preparedRationalCoefficientMap E.scaleClockQuotient Q.side z))
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    let p := fun j : Fin a => x (Fin.castAdd 2 j)
    let τ := ((preparedClockPiece P hC hopen Q).coordinate x).1
    let y := preparationArguments Q p τ
    pairedStateFirstJet F (preparedScaledPureState R hC hopen Q x) =
      |Q.side / (Q.unit (scaledClockSlot M q) y / Q.unit (scaledScaleSlot M q) y)| *
        (|R.rationalValue x| + |R.rationalStateDerivative x|) := by
  dsimp only
  have hfun := funext (preparedScaledPure_state_actual R hC hopen Q E F hF hx)
  rw [pairedStateFirstJet, hfun, deriv_const_mul_field, abs_mul, abs_mul, mul_add]
  rfl

/-- The first-jet margin survives on the entire compact closure of actual
pure-state inputs, before contact widths are chosen.
Source: 09-subdivision.tex:384–401. -/
theorem preparedScaledPure_firstJet_closure {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    (F : BoundedAnalyticField ((Q.argumentCount + ((M + 1) + (q + 1))) + 1))
    (hF : F.value = fun z => rationalStateFunction M q
      (preparedRationalCoefficientMap E.scaleClockQuotient Q.side z))
    (hFD : ∀ v ∈ closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C),
      complexify (Fin.append v.1 (fun _ : Fin 1 => v.2)) ∈ F.domain)
    {c : ℝ} (hc : 0 < c)
    (hsum : ∀ x ∈ preparedClockRegion P C,
      c ≤ |R.rationalValue x| + |R.rationalStateDerivative x|) :
    ∀ v ∈ closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C),
      c / E.scaleClockQuotient.bound ≤ pairedStateFirstJet F v := by
  let S := preparedScaledPureState R hC hopen Q '' preparedClockRegion P C
  have hcont : ContinuousOn (pairedStateFirstJet F) (closure S) :=
    fun v hv => (pairedStateFirstJet_continuousAt F v (hFD v hv)).continuousWithinAt
  have hmaps : MapsTo (pairedStateFirstJet F) S (Ici (c / E.scaleClockQuotient.bound)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [preparedScaledPure_firstJet_actual R hC hopen Q E F hF hx]
    calc
      c / E.scaleClockQuotient.bound = (1 / E.scaleClockQuotient.bound) * c := by ring
      _ ≤ _ := mul_le_mul (preparedScaled_unit_multiplier_bounds R hC hopen Q E hx).1
        (hsum x hx) hc.le (abs_nonneg _)
  have hlim := hmaps.closure_of_continuousOn hcont
  rwa [isClosed_Ici.closure_eq] at hlim

#print axioms preparedScaledPure_state_actual
#print axioms preparedScaledPure_firstJet_actual
#print axioms preparedScaledPure_firstJet_closure

end Hilbert16.ScalarSubdivision
