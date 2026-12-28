import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Bounded analytic coefficient corrections around compact baselines -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {s n N q : ℕ} {U : Fin s → Space n → ℝ}

theorem coefficientUnitArguments_analytic (z : ComplexSpace (n + (N + q))) :
    AnalyticAt ℂ (@coefficientUnitArguments ℂ n N q) z := by
  apply AnalyticAt.pi
  intro k
  exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z

theorem coefficientRationalFunction_analyticAt (E : RealComplexStrongUnits U)
    (C : CoefficientRationalData s N q) (z : ComplexSpace (n + (N + q)))
    (hY : coefficientUnitArguments z ∈ E.domain)
    (hD : coefficientDenominatorArguments z = 0) :
    AnalyticAt ℂ (coefficientRationalFunction E C) z := by
  have hv (k : Fin s) : AnalyticAt ℂ (fun w => E.value k (coefficientUnitArguments w)) z :=
    (E.analytic k _ hY).comp (coefficientUnitArguments_analytic z)
  have hnum : AnalyticAt ℂ (fun w => 1 + ∑ k,
      coefficientNumeratorArguments w k *
        (E.value (C.numerator k) (coefficientUnitArguments w) /
          E.value C.leading (coefficientUnitArguments w))) z :=
    analyticAt_const.add (Finset.analyticAt_fun_sum Finset.univ (fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z).mul
        ((hv _).div (hv _) (E.nonzero _ _ hY))))
  have hden : AnalyticAt ℂ (fun w => 1 + ∑ k,
      coefficientDenominatorArguments w k *
        (E.value (C.denominator k) (coefficientUnitArguments w) /
          E.value C.denominatorConstant (coefficientUnitArguments w))) z :=
    analyticAt_const.add (Finset.analyticAt_fun_sum Finset.univ (fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z).mul
        ((hv _).div (hv _) (E.nonzero _ _ hY))))
  have hden_ne : (1 : ℂ) + ∑ k, coefficientDenominatorArguments z k *
      (E.value (C.denominator k) (coefficientUnitArguments z) /
        E.value C.denominatorConstant (coefficientUnitArguments z)) ≠ 0 := by
    simp only [hD, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    norm_num
  exact ((((hv _).mul (hv _)).div (hv _) (E.nonzero _ _ hY)).div (hv _)
    (E.nonzero _ _ hY)).mul hnum |>.div hden hden_ne

theorem coefficientRationalFunction_baseline_nonzero (E : RealComplexStrongUnits U)
    (C : CoefficientRationalData s N q) (z : ComplexSpace (n + (N + q)))
    (hY : coefficientUnitArguments z ∈ E.domain)
    (hX : coefficientNumeratorArguments z = 0) (hD : coefficientDenominatorArguments z = 0) :
    coefficientRationalFunction E C z ≠ 0 := by
  rw [coefficientRationalFunction, hX, hD, coefficientRationalFormula_zero]
  exact div_ne_zero (div_ne_zero (mul_ne_zero (E.nonzero _ _ hY) (E.nonzero _ _ hY))
    (E.nonzero _ _ hY)) (E.nonzero _ _ hY)

/-- The coefficient correction, including all scale, leading, denominator
and clock units, has bounded analytic room on one compact baseline family.
Source: 09-subdivision.tex:69–76,384–401,467–477. -/
theorem exists_coefficientRationalField (E : RealComplexStrongUnits U)
    (C : CoefficientRationalData s N q) {S : Set (ComplexSpace (n + (N + q)))}
    (hS : IsCompact S) (hY : ∀ z ∈ S, coefficientUnitArguments z ∈ E.domain)
    (hD : ∀ z ∈ S, coefficientDenominatorArguments z = 0) :
    ∃ F : BoundedAnalyticField (n + (N + q)), S ⊆ F.domain ∧
      F.domain ⊆ coefficientUnitArguments ⁻¹' E.domain ∧
      F.value = coefficientRationalFunction E C := by
  let W := coefficientUnitArguments ⁻¹' E.domain ∩
    {z | AnalyticAt ℂ (coefficientRationalFunction E C) z}
  have hc : Continuous (@coefficientUnitArguments ℂ n N q) :=
    continuous_iff_continuousAt.mpr (fun z => (coefficientUnitArguments_analytic z).continuousAt)
  have hW : IsOpen W := (E.domain_open.preimage hc).inter
    (isOpen_analyticAt ℂ (coefficientRationalFunction E C))
  have hSW : S ⊆ W := fun z hz => ⟨hY z hz,
    coefficientRationalFunction_analyticAt E C z (hY z hz) (hD z hz)⟩
  obtain ⟨O, hSO, hO, hb⟩ :=
    Metric.exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hS
      (fun z hz => (hSW hz).2.continuousAt)
  obtain ⟨K, hK⟩ := hb.exists_norm_le
  refine ⟨{
    domain := O ∩ W
    domain_open := hO.inter hW
    value := coefficientRationalFunction E C
    analytic := fun _ hz => hz.2.2
    bound := max 1 K
    bound_positive := zero_lt_one.trans_le (le_max_left _ _)
    bounded := fun z hz => (hK _ ⟨z, hz.1, rfl⟩).trans (le_max_right _ _)
    real_values := ?_ }, fun z hz => ⟨hSO hz, hSW hz⟩, fun _ hz => hz.2.1, rfl⟩
  intro x hx
  change (coefficientRationalFunction E C (complexify x)).im = 0
  have h := congrArg Complex.im (coefficientRationalFunction_real E C x hx.2.1)
  simpa only [Complex.ofReal_im] using h

#print axioms coefficientRationalFunction_analyticAt
#print axioms coefficientRationalFunction_baseline_nonzero
#print axioms exists_coefficientRationalField

end Hilbert16.ScalarSubdivision
