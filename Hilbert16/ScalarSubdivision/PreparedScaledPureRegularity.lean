import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRatioProfiles
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedScaledPureState
import Hilbert16.ScalarSubdivision.PreparedScaledRationalIdentity
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Denominator regularity on the complete pure-state closure -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem preparedScaledPureState_denominator_actual {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {x : Space (a + 2)} (hx : x ∈ preparedClockRegion P C) :
    rationalStateDenominator M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
      (complexify (Fin.append (preparedScaledPureState R hC hopen Q x).1
        (fun _ : Fin 1 => (preparedScaledPureState R hC hopen Q x).2)))) =
      (((R.denominator (clockBasePoint P x)).eval (P.coordinate x).2 : ℝ) : ℂ) := by
  rw [preparedScaledPureState_input,
    preparedScaledRationalCoefficientMap_coefficients_actual R hC hopen Q E hx,
    rationalStateDenominator_complexify]
  simp only [stateProfileArguments, Fin.append_left, Fin.append_right]
  rw [← RationalScalarData.eval_eq_sum_coeff _ (R.denominator_degree _)]

/-- The full compact normalized coefficient family supplies a positive
denominator margin on the closure of every actual pure-state input.
No small-profile cut is required. Source: 09-subdivision.tex:326–340,384–401. -/
theorem preparedScaledPureState_regular {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀) :
    let K := closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C)
    IsCompact K ∧
      (∀ v ∈ K, preparedRationalUnitArguments (complexify (Fin.append v.1
        (fun _ : Fin 1 => v.2))) ∈ E.scaleClockQuotient.domain) ∧
      ∃ ν : ℝ, 0 < ν ∧ ∀ v ∈ K,
        ν ≤ ‖rationalStateDenominator M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
          (complexify (Fin.append v.1 (fun _ : Fin 1 => v.2))))‖ := by
  let n := Q.argumentCount + ((M + 1) + (q + 1))
  let K := closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C)
  let J : Space n × ℝ → ComplexSpace (n + 1) :=
    fun v => complexify (Fin.append v.1 (fun _ : Fin 1 => v.2))
  have hJreal : Continuous (fun v : Space n × ℝ => Fin.append v.1 (fun _ : Fin 1 => v.2)) := by
    apply continuous_pi
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [Fin.append_right]
      exact continuous_snd
  have hJ : Continuous J := (complexify_continuous _).comp hJreal
  have hKU : ∀ v ∈ K, preparedRationalUnitArguments (J v) ∈ E.scaleClockQuotient.domain :=
    fun v hv => preparedScaledPureState_unit_domain R hC hopen Q E hv
  let F := fun v : Space n × ℝ =>
    ‖rationalStateDenominator M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side (J v))‖
  have hcoef : ContinuousOn
      (fun v => preparedRationalCoefficientMap E.scaleClockQuotient Q.side (J v)) K :=
    (preparedRationalCoefficientMap_analytic E.scaleClockQuotient Q.side).continuousOn.comp
      hJ.continuousOn (fun v hv => hKU v hv)
  have hF : ContinuousOn F K :=
    ((continuous_iff_continuousAt.mpr (fun z =>
      (rationalStateDenominator_analytic M q z).continuousAt)).comp_continuousOn hcoef).norm
  obtain ⟨ν, hν, hmargin⟩ := R.actual_denominator_margin hK₀ hregular hactual
  have hmaps : MapsTo F (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C) (Ici ν) := by
    rintro _ ⟨x, hx, rfl⟩
    change ν ≤ ‖rationalStateDenominator M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side
      (complexify (Fin.append (preparedScaledPureState R hC hopen Q x).1
        (fun _ : Fin 1 => (preparedScaledPureState R hC hopen Q x).2))))‖
    rw [preparedScaledPureState_denominator_actual R hC hopen Q E hx]
    exact hmargin x hx.1
  have hlim := hmaps.closure_of_continuousOn hF
  rw [isClosed_Ici.closure_eq] at hlim
  exact ⟨preparedScaledPureState_isCompact R hC hopen Q hB hb hs, hKU, ν, hν, hlim⟩

#print axioms preparedScaledPureState_denominator_actual
#print axioms preparedScaledPureState_regular

end Hilbert16.ScalarSubdivision
