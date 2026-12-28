import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedRationalCoefficientMap
import Hilbert16.ScalarSubdivision.PreparedScaledPureRegularity
import Hilbert16.ScalarSubdivision.PreparedScaledPureState
import Hilbert16.ScalarSubdivision.RationalCoefficientFields
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.ScaleClockStrongUnits
import Hilbert16.ScalarSubdivision.ScaledCoefficientRegularity
import Hilbert16.ScalarSubdivision.ScaledRationalPreparationData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Joint rational fields around the entire prepared pure-state family -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily GloballySubanalytic)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The full bounded pure-state closure has one joint analytic rational
field, with no profile cut and no additional preparation.
Source: 09-subdivision.tex:130–146,384–401. -/
theorem preparedScaledPure_bounded_field {C : Set (Space (a + 1))}
    (R : ScaledRationalScalarData P M q) (hC : GloballySubanalytic C)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ C})
    (Q : PreparedFamily C R.preparationData) (E : RealComplexStrongUnits Q.unit)
    {B ρ : ℝ} (hB : 0 ≤ B) (hb : ∀ v ∈ C, ∀ k, |R.coefficients v k| ≤ B)
    (hs : ∀ x ∈ preparedClockRegion P C, |(P.coordinate x).2| ≤ ρ)
    {K₀ : Set (Space ((M + 1) + (q + 1) + 1))} (hK₀ : IsCompact K₀)
    (hregular : ∀ v ∈ K₀, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K₀) :
    let K := closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C)
    IsCompact K ∧ ∃ F : BoundedAnalyticField ((Q.argumentCount + ((M + 1) + (q + 1))) + 1),
      F.value = (fun z => rationalStateFunction M q
        (preparedRationalCoefficientMap E.scaleClockQuotient Q.side z)) ∧
      (∀ z ∈ F.domain, preparedRationalUnitArguments z ∈ E.scaleClockQuotient.domain ∧
        rationalStateDenominator M q (preparedRationalCoefficientMap E.scaleClockQuotient Q.side z) ≠ 0) ∧
      ∀ v ∈ K, complexify (Fin.append v.1 (fun _ : Fin 1 => v.2)) ∈ F.domain := by
  obtain ⟨hK, hKU, ν, hν, hm⟩ :=
    preparedScaledPureState_regular R hC hopen Q E hB hb hs hK₀ hregular hactual
  let n := Q.argumentCount + ((M + 1) + (q + 1))
  let K := closure (preparedScaledPureState R hC hopen Q '' preparedClockRegion P C)
  let J : Space n × ℝ → Space (n + 1) := fun v => Fin.append v.1 (fun _ : Fin 1 => v.2)
  have hJ : Continuous J := by
    apply continuous_pi
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [J, Fin.append_left]
      exact (continuous_apply j).comp continuous_fst
    · simp only [J, Fin.append_right]
      exact continuous_snd
  let U := (preparedRationalUnitArguments (M := M) (q := q)) ⁻¹' E.scaleClockQuotient.domain
  have hU : IsOpen U := E.scaleClockQuotient.domain_open.preimage
    (continuous_pi (fun _ => continuous_apply _))
  obtain ⟨F, hF, hFD, hKF, _⟩ := exists_rationalCoefficientField M q hU
    (preparedRationalCoefficientMap E.scaleClockQuotient Q.side)
    (preparedRationalCoefficientMap_analytic E.scaleClockQuotient Q.side)
    (preparedRationalRealMap (scaleClockUnitFamily Q.unit) Q.side)
    (preparedRationalCoefficientMap_real E.scaleClockQuotient Q.side)
    (hK.image hJ) (by rintro _ ⟨v, hv, rfl⟩; exact hKU v hv)
    (by
      rintro _ ⟨v, hv, rfl⟩
      exact norm_pos_iff.mp (hν.trans_le (hm v hv)))
  exact ⟨hK, F, hF, hFD, fun v hv => hKF _ ⟨v, hv, rfl⟩⟩

#print axioms preparedScaledPure_bounded_field

end Hilbert16.ScalarSubdivision
