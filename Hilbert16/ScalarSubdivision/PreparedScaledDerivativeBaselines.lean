import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CompactProfileBaselineMargins
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledBoundedFields
import Hilbert16.ScalarSubdivision.PreparedScaledDerivativeMargins
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # Compact regular state-derivative baselines from actual prepared fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- An actual selected normalized derivative margin transfers to the
whole compact zero-profile baseline after a fixed profile cut.
Source: 09-subdivision.tex:365–401. -/
theorem preparedScaled_derivative_baseline {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {ν : ℝ} (hν : 0 < ν)
    (hmargin : ∀ x ∈ preparedClockRegion P C,
      ν ≤ |deriv (fun z : ℝ => (R.numerator (clockBasePoint P x)).eval z /
        (R.denominator (clockBasePoint P x)).eval z) (P.coordinate x).2|) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ K : Set (Space (Q.argumentCount + ((M + 1) + (q + 1))) × ℝ), IsCompact K ∧
      ∃ F : BoundedAnalyticField ((Q.argumentCount + ((M + 1) + (q + 1))) +
          (Q.argumentCount + ((M + 1) + (q + 1))) + 1),
        F.value = (fun z => rationalStateFunction M q
          (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q) z)) ∧
        (∀ v ∈ K, complexify (stateProfileArguments v.1
          (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) v.2) ∈ F.domain) ∧
        (∀ v ∈ K, ν / E.scaleClockQuotient.bound / 2 ≤ |stateFieldDerivative F ((v.1, 0), v.2)|) ∧
        ∀ x ∈ preparedClockRegion P C,
          ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
            ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ →
          (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2) ∈ K := by
  obtain ⟨δ₀, hδ₀, K₁, hK₁, F, hF, _hFD, hKD, hactual₁⟩ :=
    preparedScaled_bounded_field R hC hopen Q E hB hb hs hK₀ hregular hactual
  let n := Q.argumentCount + ((M + 1) + (q + 1))
  let b (x : Space (a + 2)) : Space n × ℝ :=
    (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)
  let Y (x : Space (a + 2)) : Space n := (preparedScaledProfiles R Q).value
    (fun j => x (Fin.castAdd 2 j)) ((preparedClockPiece P hC hopen Q).coordinate x).1 1
  let V := {x | x ∈ preparedClockRegion P C ∧ ‖Y x‖ < δ₀}
  let W := {v : (Space n × Space n) × ℝ |
    complexify (stateProfileArguments v.1.1 v.1.2 v.2) ∈ F.domain}
  have hW : IsOpen W := F.domain_open.preimage
    ((complexify_continuous _).comp (stateProfileArguments_continuous n n))
  have hd : ContinuousOn (fun v => |stateFieldDerivative F v|) W :=
    fun v hv => ((stateFieldDerivative_continuousAt F v hv).abs).continuousWithinAt
  have hμ : 0 < ν / E.scaleClockQuotient.bound := div_pos hν
    (zero_lt_one.trans_le E.scaleClockQuotient.bound_one)
  have hfun (y : Space n) (Z : Space n) : stateFieldValue F y Z = fun z =>
      (rationalStateFunction M q (preparedRationalSplitMap E.scaleClockQuotient Q.side
        (scaledPreparedPowers R Q) (complexify (stateProfileArguments y Z z)))).re := by
    funext z
    change (F.value _).re = _
    rw [hF]
    rfl
  have hm (x : Space (a + 2)) (hx : x ∈ V) :
      ν / E.scaleClockQuotient.bound ≤ |stateFieldDerivative F (((b x).1, Y x), (b x).2)| := by
    change ν / E.scaleClockQuotient.bound ≤ |deriv (stateFieldValue F (b x).1 (Y x)) (b x).2|
    rw [hfun]
    exact preparedScaledSplit_state_derivative_margin R hC hopen Q E hν.le hmargin hx.1
  obtain ⟨δ₁, hδ₁, hK, hsub, hderiv⟩ := compact_profile_baseline_margin V b Y hW
    (fun v => |stateFieldDerivative F v|) hd hK₁
    (fun x hx => hactual₁ x hx.1 hx.2) hKD hμ hm
  let K := closure (b '' {x | x ∈ V ∧ ‖Y x‖ < δ₁})
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, K, hK, F, hF,
    fun v hv => hKD v (hsub hv), hderiv, ?_⟩
  intro x hx hsmall
  exact subset_closure ⟨x, ⟨⟨hx, hsmall.trans_le (min_le_left _ _)⟩,
    hsmall.trans_le (min_le_right _ _)⟩, rfl⟩

#print axioms preparedScaled_derivative_baseline

end Hilbert16.ScalarSubdivision
