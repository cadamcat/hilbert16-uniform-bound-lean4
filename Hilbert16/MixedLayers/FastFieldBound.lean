import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.Pending.FieldStateAnalytic
/-!
# Cauchy bounds for the field coefficients of the fast charts

The fast Taylor coefficients of the field at a fixed state are bounded by the
field bound times a geometric factor in the profile radius, and their state
Taylor coefficients at zero by a further geometric factor in the state radius.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The field argument with fast variables `X`, state `v` and parameter `η`. -/
private def chartArgument (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) (v : ℂ)
    (X : ComplexSpace (S.left.count + S.right.count)) :
    ComplexSpace (S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (fun i => X (Fin.castAdd S.right.count i))
    (fun i => X (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => v)) η

private theorem chartArgument_analyticAt (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension)
    (v : ℂ) (X₀ : ComplexSpace (S.left.count + S.right.count)) :
    AnalyticAt ℂ (chartArgument S η v) X₀ := by
  apply AnalyticAt.pi
  intro i
  let n := S.left.count + S.right.count
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · have hcoord : AnalyticAt ℂ (fun X : ComplexSpace n => X (Fin.castAdd S.right.count l)) X₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.castAdd S.right.count l)).analyticAt X₀
        simpa [chartArgument, Fin.append_left, Fin.append_right] using hcoord
      · have hcoord : AnalyticAt ℂ (fun X : ComplexSpace n => X (Fin.natAdd S.left.count l)) X₀ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ)
            (Fin.natAdd S.left.count l)).analyticAt X₀
        simpa [chartArgument, Fin.append_left, Fin.append_right] using hcoord
    · simpa [chartArgument, Fin.append_left, Fin.append_right] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => v) X₀)
  · simpa [chartArgument, Fin.append_right] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace n => η j) X₀)

/-- Cauchy bound for the fast Taylor coefficients of the field at a fixed state.
Source: `08-mixed.tex:794–799`. -/
theorem mixedChartField_norm_le (S : MixedSpec) {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) {v : ℂ}
    (hv : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius) (κ : MixedFastIndex S) :
    ‖mixedChartField S η κ v‖ ≤ S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ := by
  set s := S.left.count + S.right.count with hs
  have hR := S.profileRadius_positive
  let r : Fin s → ℝ := fun _ => S.profileRadius / 2
  have hr : ∀ i, 0 < r i := fun _ => by positivity
  let U : Set (ComplexSpace s) := chartArgument S η v ⁻¹' S.field.domain
  have hU : ∀ X : ComplexSpace s, (∀ i, ‖X i - (0 : ComplexSpace s) i‖ ≤ r i) → X ∈ U := by
    intro X hX
    have hX' : ∀ i, ‖X i‖ ≤ S.profileRadius / 2 := fun i => by simpa [r] using hX i
    have hleft : ‖fun i : Fin S.left.count => X (Fin.castAdd S.right.count i)‖ <
        S.profileRadius :=
      lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hX' _)
        (half_lt_self hR)
    have hright : ‖fun i : Fin S.right.count => X (Fin.natAdd S.left.count i)‖ <
        S.profileRadius :=
      lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => hX' _)
        (half_lt_self hR)
    exact S.larger_room _ _ _ _ hleft hright hv hη
  have hf : AnalyticOnNhd ℂ (fun X => S.field.value (chartArgument S η v X)) U :=
    S.field.analytic.comp (fun X _ => chartArgument_analyticAt S η v X) (fun X hX => hX)
  have hM : ∀ X : ComplexSpace s, (∀ i, ‖X i - (0 : ComplexSpace s) i‖ ≤ r i) →
      ‖S.field.value (chartArgument S η v X)‖ ≤ S.field.bound :=
    fun X hX => S.field.bounded _ (hU X hX)
  have hmain := norm_complexProfileJet_div_factorial_le hf hr hU hM κ
  have hprod : ∏ i : Fin s, (r i)⁻¹ ^ κ i = (2 / S.profileRadius) ^ additiveFastDegree κ := by
    simp only [r, inv_div]
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod] at hmain
  have hzero0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  change ‖profileTaylorCoefficient (p := 0) κ
    (fun X => S.field.value (chartArgument S η v X)) 0‖ ≤ _
  rw [profileTaylorCoefficient]
  simp only [hzero0, Fin.append_elim0]
  exact hmain

end Hilbert16.MixedLayers
