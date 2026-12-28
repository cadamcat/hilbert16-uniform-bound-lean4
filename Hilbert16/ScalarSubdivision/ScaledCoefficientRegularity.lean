import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.BoundedRationalStateFields
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Uniform denominator margins for actual scaled rational coefficients -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem compact_rational_denominator_margin (M q : ℕ)
    {K : Set (Space ((M + 1) + (q + 1) + 1))} (hK : IsCompact K)
    (hregular : ∀ x ∈ K, rationalStateDenominator M q (complexify x) ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, η ≤ ‖rationalStateDenominator M q (complexify x)‖ := by
  let F := fun x : Space ((M + 1) + (q + 1) + 1) => ‖rationalStateDenominator M q (complexify x)‖
  have hc : Continuous F := ((continuous_iff_continuousAt.mpr
    (fun x => (rationalStateDenominator_analytic M q x).continuousAt)).comp
      (complexify_continuous _)).norm
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨F x, norm_pos_iff.mpr (hregular x hx), fun y hy => hmin hy⟩
  · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

def ScaledRationalScalarData.coefficientState (R : ScaledRationalScalarData P M q)
    (x : Space (a + 2)) : Space ((M + 1) + (q + 1) + 1) :=
  Fin.append (R.coefficients (clockBasePoint P x)) (fun _ : Fin 1 => (P.coordinate x).2)

theorem ScaledRationalScalarData.coefficientState_denominator (R : ScaledRationalScalarData P M q)
    (x : Space (a + 2)) :
    rationalStateDenominator M q (complexify (R.coefficientState x)) =
      (((R.denominator (clockBasePoint P x)).eval (P.coordinate x).2 : ℝ) : ℂ) := by
  rw [rationalStateDenominator_complexify]
  simp only [coefficientState, coefficients, Fin.append_left, Fin.append_right]
  rw [← RationalScalarData.eval_eq_sum_coeff _ (R.denominator_degree _)]

theorem ScaledRationalScalarData.actual_denominator_margin (R : ScaledRationalScalarData P M q)
    {K : Set (Space ((M + 1) + (q + 1) + 1))} (hK : IsCompact K)
    (hregular : ∀ v ∈ K, rationalStateDenominator M q (complexify v) ≠ 0)
    (hactual : ∀ x ∈ P.region, R.coefficientState x ∈ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ P.region,
      η ≤ ‖(((R.denominator (clockBasePoint P x)).eval (P.coordinate x).2 : ℝ) : ℂ)‖ := by
  obtain ⟨η, hη, hm⟩ := compact_rational_denominator_margin M q hK hregular
  refine ⟨η, hη, fun x hx => ?_⟩
  simpa only [R.coefficientState_denominator x] using hm _ (hactual x hx)

#print axioms compact_rational_denominator_margin
#print axioms ScaledRationalScalarData.coefficientState_denominator
#print axioms ScaledRationalScalarData.actual_denominator_margin

end Hilbert16.ScalarSubdivision
