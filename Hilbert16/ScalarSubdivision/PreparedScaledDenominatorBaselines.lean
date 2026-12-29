import Hilbert16.ScalarSubdivision.PreparedScaledBaselineMargins
import Hilbert16.ScalarSubdivision.PreparedScaledCoefficientValues
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
/-! # Regular prepared baselines from actual compact normalized coefficients -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The compact regular actual coefficient family supplies a denominator
margin. A uniform small-profile cut transfers that margin to the entire
compact zero-profile baseline closure.
Source: 09-subdivision.tex:326–340,384–401. -/
theorem preparedScaled_regular_baseline {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀) :
    ∃ δ : ℝ, 0 < δ ∧
      let T := preparedClockPiece P hC hopen Q
      let K := closure ((fun x : Space (a + 2) =>
        (preparedScaledOrdinary R Q (fun j => x (Fin.castAdd 2 j)), (P.coordinate x).2)) ''
          {x | x ∈ preparedClockRegion P C ∧
            ‖(preparedScaledProfiles R Q).value (fun j => x (Fin.castAdd 2 j)) (T.coordinate x).1 1‖ < δ})
      IsCompact K ∧
        (∀ v ∈ K, preparedRationalUnitArguments (statePureArgumentMap (scaledPreparedPowers R Q)
          (complexify (stateProfileArguments v.1
            (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) v.2))) ∈ E.scaleClockQuotient.domain) ∧
        ∀ v ∈ K, rationalStateDenominator M q
          (preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
            (complexify (stateProfileArguments v.1
              (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) v.2))) ≠ 0 := by
  obtain ⟨η, hη, hm⟩ := R.actual_denominator_margin hK₀ hregular hactual
  have hg : Continuous (fun z => ‖rationalStateDenominator M q z‖) :=
    (continuous_iff_continuousAt.mpr (fun z => (rationalStateDenominator_analytic M q z).continuousAt)).norm
  obtain ⟨δ, hδ, hK, hKU, hmargin⟩ := preparedScaled_compact_baseline_margin R hC hopen Q E hB hb hs
    (fun z => ‖rationalStateDenominator M q z‖) hg hη (by
      intro x hx
      rw [preparedScaledSplit_denominator_actual R hC hopen Q E hx]
      exact hm x hx.1)
  exact ⟨δ, hδ, hK, hKU, fun v hv => norm_pos_iff.mp ((half_pos hη).trans_le (hmargin v hv))⟩

end Hilbert16.ScalarSubdivision
