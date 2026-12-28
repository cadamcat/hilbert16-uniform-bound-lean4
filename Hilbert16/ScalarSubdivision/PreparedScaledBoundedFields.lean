import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalProfileData
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledDenominatorBaselines
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RationalCoefficientFields
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
/-! # Bounded joint analytic fields from actual prepared rational baselines -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Actual compact normalized coefficients supply a bounded joint field
around the entire compact zero-profile baseline after one physical cut.
Source: 09-subdivision.tex:384–401. -/
theorem preparedScaled_bounded_field {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ K : Set (Space (Q.argumentCount + ((M + 1) + (q + 1))) × ℝ), IsCompact K ∧
      ∃ F : BoundedAnalyticField ((Q.argumentCount + ((M + 1) + (q + 1))) +
          (Q.argumentCount + ((M + 1) + (q + 1))) + 1),
        F.value = (fun z => rationalStateFunction M q
          (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q) z)) ∧
        (∀ z ∈ F.domain, preparedRationalUnitArguments (statePureArgumentMap (scaledPreparedPowers R Q) z) ∈
          E.scaleClockQuotient.domain ∧ rationalStateDenominator M q
            (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q) z) ≠ 0) ∧
        (∀ v ∈ K, complexify (stateProfileArguments v.1
          (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) v.2) ∈ F.domain) ∧
        ∀ x ∈ preparedClockRegion P C,
          ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
            ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ →
          (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2) ∈ K := by
  obtain ⟨δ, hδ, hK, hKU, hden⟩ :=
    preparedScaled_regular_baseline R hC hopen Q E hB hb hs hK₀ hregular hactual
  let n := Q.argumentCount + ((M + 1) + (q + 1))
  let K := closure ((fun x : Space (a + 2) =>
    (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
      {x | x ∈ preparedClockRegion P C ∧
        ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j))
          ((preparedClockPiece P hC hopen Q).coordinate x).1 1‖ < δ})
  let J : Space n × ℝ → Space (n + n + 1) :=
    fun v => stateProfileArguments v.1 (0 : Space n) v.2
  have hJK : IsCompact (J '' K) := hK.image (zeroStateProfileArguments_continuous n n)
  obtain ⟨F, hF, hFD, hKF, _⟩ := exists_rationalCoefficientField M q
    (preparedRationalSplit_domain_open E.scaleClockQuotient (scaledPreparedPowers R Q))
    (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q))
    (preparedRationalSplitMap_analytic E.scaleClockQuotient Q.side (scaledPreparedPowers R Q))
    (fun x => preparedRationalRealMap (scaleClockUnitFamily Q.unit) Q.side
      (statePureArgumentMap (scaledPreparedPowers R Q) x))
    (preparedRationalSplitMap_real E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)) hJK
    (by rintro _ ⟨v, hv, rfl⟩; exact hKU v hv)
    (by rintro _ ⟨v, hv, rfl⟩; exact hden v hv)
  refine ⟨δ, hδ, K, hK, F, hF, hFD, ?_, ?_⟩
  · intro v hv
    exact hKF _ ⟨v, hv, rfl⟩
  · intro x hx hsmall
    exact subset_closure ⟨x, ⟨hx, hsmall⟩, rfl⟩

#print axioms preparedScaled_bounded_field

end Hilbert16.ScalarSubdivision
