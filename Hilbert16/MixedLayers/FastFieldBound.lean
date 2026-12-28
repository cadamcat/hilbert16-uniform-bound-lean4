import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.FieldStateAnalytic
import Hilbert16.MixedLayers.PolydiscCauchy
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

/-- Cauchy bound for the state Taylor coefficients of the reduced field at zero.
Source: `08-mixed.tex:794–799`. -/
theorem fastTaylor_norm_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (κ : MixedFastIndex S)
    (j : ℕ) :
    ‖fastTaylor S η κ j‖ ≤ S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ *
      (2 / S.stateRadius) ^ j := by
  have hB := S.field.bound_positive
  have hR := S.profileRadius_positive
  have hRs := S.stateRadius_positive
  by_cases hκ : κ = 0
  · have hz : fastField S η κ = fun _ => 0 := by simp [fastField, hκ]
    rw [fastTaylor, hz]
    have h0 : iteratedDeriv j (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
      cases j with
      | zero => simp
      | succ j => simp [iteratedDeriv_const]
    rw [h0, zero_div, norm_zero]
    positivity
  have hfield : fastField S η κ = mixedChartField S η κ := by simp [fastField, hκ]
  rw [fastTaylor, hfield, norm_div]
  have hcenter : (S.stateCenter : ℂ) = 0 := by rw [S.damped_center h]; simp
  set C := S.field.bound * (2 / S.profileRadius) ^ additiveFastDegree κ with hC
  have hr : 0 < S.stateRadius / 2 := by positivity
  have han := mixedChartField_state_analytic S h hη κ
  have hdiff : DifferentiableOn ℂ (mixedChartField S η κ)
      (closure (Metric.ball (0 : ℂ) (S.stateRadius / 2))) := by
    rw [closure_ball _ hr.ne']
    intro z hz
    refine (han z ?_).differentiableAt.differentiableWithinAt
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) (S.stateRadius / 2),
      ‖mixedChartField S η κ z‖ ≤ C := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    apply mixedChartField_norm_le S hη
    rw [hcenter, sub_zero, hz]
    linarith
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    hdiff.diffContOnCl hsphere
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [Complex.norm_natCast, div_le_iff₀ hfac]
  calc
    _ ≤ (j.factorial : ℝ) * C / (S.stateRadius / 2) ^ j := hcauchy
    _ = C * (2 / S.stateRadius) ^ j * (j.factorial : ℝ) := by
      rw [div_pow, div_pow]
      field_simp

end Hilbert16.MixedLayers
