import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedRationalTimeProfiles
import Hilbert16.ScalarSubdivision.PreparedScaledBaselineMargins
import Hilbert16.ScalarSubdivision.PreparedScaledCoefficientValues
import Hilbert16.ScalarSubdivision.PreparedScaledDenominatorBaselines
import Hilbert16.ScalarSubdivision.PreparedScaledNumeratorMargins
import Hilbert16.ScalarSubdivision.PreparedScaledRationalProfiles
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StatePureArgumentSplit
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Simultaneous regular and nozero prepared baselines -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A selected positive lower bound for the normalized rational field
and compact actual denominator regularity give one small-profile cut
whose entire compact baseline has nonzero numerator and denominator.
The scale-to-clock unit is retained in the numerator margin.
Source: 09-subdivision.tex:367–401. -/
theorem preparedScaled_nozero_baseline {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀)
    {ν : ℝ} (hν : 0 < ν)
    (hratio : ∀ x ∈ preparedClockRegion P C,
      ν ≤ |(R.numerator (clockBasePoint P x)).eval (P.coordinate x).2 /
        (R.denominator (clockBasePoint P x)).eval (P.coordinate x).2|) :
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
        ∀ v ∈ K,
          let c := preparedRationalSplitMap E.scaleClockQuotient Q.side (scaledPreparedPowers R Q)
            (complexify (stateProfileArguments v.1
              (0 : Space (Q.argumentCount + ((M + 1) + (q + 1)))) v.2))
          rationalStateDenominator M q c ≠ 0 ∧ rationalStateNumerator M q c ≠ 0 := by
  obtain ⟨η, hη, hden⟩ := R.actual_denominator_margin hK₀ hregular hactual
  have hnum (x : Space (a + 2)) (hx : x ∈ preparedClockRegion P C) :
      ν * η ≤ |(R.numerator (clockBasePoint P x)).eval (P.coordinate x).2| := by
    have hd : 0 < |(R.denominator (clockBasePoint P x)).eval (P.coordinate x).2| :=
      abs_pos.mpr (R.denominator_nonzero x hx.1)
    have hdx : η ≤ |(R.denominator (clockBasePoint P x)).eval (P.coordinate x).2| := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hden x hx.1
    have hn := hratio x hx
    rw [abs_div, le_div_iff₀ hd] at hn
    exact (mul_le_mul_of_nonneg_left hdx hν.le).trans hn
  let ζ := min η (ν * η / E.scaleClockQuotient.bound)
  have hζ : 0 < ζ := lt_min hη (div_pos (mul_pos hν hη)
    (zero_lt_one.trans_le E.scaleClockQuotient.bound_one))
  let g := fun z : ComplexSpace ((M + 1) + (q + 1) + 1) =>
    min ‖rationalStateNumerator M q z‖ ‖rationalStateDenominator M q z‖
  have hg : Continuous g :=
    ((continuous_iff_continuousAt.mpr (fun z =>
      (rationalStateNumerator_analytic M q z).continuousAt)).norm).min
    ((continuous_iff_continuousAt.mpr (fun z =>
      (rationalStateDenominator_analytic M q z).continuousAt)).norm)
  obtain ⟨δ, hδ, hK, hKU, hm⟩ := preparedScaled_compact_baseline_margin R hC hopen Q E hB hb hs g hg hζ (by
    intro x hx
    apply le_min
    · exact (min_le_right _ _).trans (preparedScaledSplit_numerator_margin R hC hopen Q E hnum hx)
    · rw [preparedScaledSplit_denominator_actual R hC hopen Q E hx]
      exact (min_le_left _ _).trans (hden x hx.1))
  refine ⟨δ, hδ, hK, hKU, fun v hv => ?_⟩
  have hp : 0 < g _ := (half_pos hζ).trans_le (hm v hv)
  exact ⟨norm_pos_iff.mp ((lt_min_iff.mp hp).2), norm_pos_iff.mp ((lt_min_iff.mp hp).1)⟩

#print axioms preparedScaled_nozero_baseline

end Hilbert16.ScalarSubdivision
