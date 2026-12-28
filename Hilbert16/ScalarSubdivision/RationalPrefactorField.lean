import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.RationalCorrectionArguments
import Hilbert16.ScalarSubdivision.RationalCorrectionField
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Exact leading and clock units in bounded rational scalar fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {s n N q : ℕ} {U : Fin s → Space n → ℝ}

/-- The numerator leading unit, real denominator prefactor unit and old
physical-clock unit are retained as separate exact factors.
Source: 09-subdivision.tex:78–105,233–254. -/
def rationalPrefactorFunction (E : RealComplexStrongUnits U) (C : RationalCorrectionData s N q)
    (denominator oldClock : Fin s) (z : ComplexSpace (n + (q + q) + (N + q))) : ℂ :=
  E.value C.leading (correctionUnitArguments z) /
    E.value denominator (correctionUnitArguments z) /
    E.value oldClock (correctionUnitArguments z) * rationalCorrectionFunction E C z

theorem rationalPrefactorFunction_analyticAt (E : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (denominator oldClock : Fin s)
    (z : ComplexSpace (n + (q + q) + (N + q)))
    (hY : correctionUnitArguments z ∈ E.domain) (hP : correctionPoleArguments z = 0) :
    AnalyticAt ℂ (rationalPrefactorFunction E C denominator oldClock) z := by
  have hv (k : Fin s) : AnalyticAt ℂ (fun w => E.value k (correctionUnitArguments w)) z :=
    AnalyticAt.comp (f := @correctionUnitArguments ℂ n N q) (x := z)
      (E.analytic k _ hY) (correctionUnitArguments_analytic z)
  exact (((hv _).div (hv _) (E.nonzero _ _ hY)).div (hv _) (E.nonzero _ _ hY)).mul
    (rationalCorrectionFunction_analyticAt E C z hY hP)

theorem rationalPrefactorFunction_real (E : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (denominator oldClock : Fin s)
    (x : Space (n + (q + q) + (N + q)))
    (hx : correctionUnitArguments (complexify x) ∈ E.domain) :
    rationalPrefactorFunction E C denominator oldClock (complexify x) =
      (U C.leading (correctionUnitArguments x) / U denominator (correctionUnitArguments x) /
        U oldClock (correctionUnitArguments x) *
        rationalCorrectionFormula C (fun k => U k (correctionUnitArguments x))
          (correctionDirectionReal x) (correctionDirectionImag x)
          (correctionNumeratorArguments x) (correctionPoleArguments x) : ℝ) := by
  have hv (k : Fin s) : E.value k (correctionUnitArguments (complexify x)) =
      (U k (correctionUnitArguments x) : ℂ) := E.all_real_eq k _ hx
  unfold rationalPrefactorFunction
  rw [hv, hv, hv, rationalCorrectionFunction_real E C x hx,
    ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul]

theorem rationalPrefactorFunction_baseline_nonzero (E : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (denominator oldClock : Fin s)
    (z : ComplexSpace (n + (q + q) + (N + q))) (hY : correctionUnitArguments z ∈ E.domain)
    (hX : correctionNumeratorArguments z = 0) (hP : correctionPoleArguments z = 0) :
    rationalPrefactorFunction E C denominator oldClock z ≠ 0 := by
  rw [rationalPrefactorFunction, rationalCorrectionFunction_normalized E C z hX hP, mul_one]
  exact div_ne_zero (div_ne_zero (E.nonzero _ _ hY) (E.nonzero _ _ hY)) (E.nonzero _ _ hY)

/-- The full rational correction with its leading and old-clock units
has bounded analytic room around a compact zero-pole-profile family.
Source: 09-subdivision.tex:69–105,233–261. -/
theorem exists_rationalPrefactorField (E : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (denominator oldClock : Fin s)
    {S : Set (ComplexSpace (n + (q + q) + (N + q)))} (hS : IsCompact S)
    (hY : ∀ z ∈ S, correctionUnitArguments z ∈ E.domain)
    (hP : ∀ z ∈ S, correctionPoleArguments z = 0) :
    ∃ F : BoundedAnalyticField (n + (q + q) + (N + q)), S ⊆ F.domain ∧
      F.domain ⊆ correctionUnitArguments ⁻¹' E.domain ∧
      F.value = rationalPrefactorFunction E C denominator oldClock := by
  obtain ⟨G, hSG, hGY, hG⟩ := exists_rationalCorrectionField E C hS hY hP
  have hv (z : ComplexSpace (n + (q + q) + (N + q))) (hz : z ∈ G.domain) (k : Fin s) :
      AnalyticAt ℂ (fun w => E.value k (correctionUnitArguments w)) z :=
    AnalyticAt.comp (f := @correctionUnitArguments ℂ n N q) (x := z)
      (E.analytic k _ (hGY hz)) (correctionUnitArguments_analytic z)
  refine ⟨{
    domain := G.domain
    domain_open := G.domain_open
    value := rationalPrefactorFunction E C denominator oldClock
    analytic := ?_
    bound := E.bound ^ 3 * G.bound
    bound_positive := mul_pos (pow_pos (zero_lt_one.trans_le E.bound_one) _) G.bound_positive
    bounded := ?_
    real_values := ?_ }, hSG, hGY, rfl⟩
  · intro z hz
    have hcorr : AnalyticAt ℂ (rationalCorrectionFunction E C) z := by
      rw [← hG]
      exact G.analytic z hz
    exact (((hv z hz _).div (hv z hz _) (E.nonzero _ _ (hGY hz))).div
      (hv z hz _) (E.nonzero _ _ (hGY hz))).mul hcorr
  · intro z hz
    have hquot := E.toComplexStrongUnits.quotient_bound C.leading denominator
      (correctionUnitArguments z) (hGY hz)
    have hinv := (E.bounded oldClock (correctionUnitArguments z) (hGY hz)).2
    have hunit : ‖E.value C.leading (correctionUnitArguments z) /
        E.value denominator (correctionUnitArguments z) /
        E.value oldClock (correctionUnitArguments z)‖ ≤ E.bound ^ 3 := by
      rw [div_eq_mul_inv, norm_mul]
      calc
        _ ≤ E.bound ^ 2 * E.bound := mul_le_mul hquot hinv (norm_nonneg _)
          (sq_nonneg _)
        _ = _ := by ring
    rw [rationalPrefactorFunction, norm_mul, ← hG]
    exact mul_le_mul hunit (G.bounded z hz) (norm_nonneg _) (pow_nonneg
      (zero_le_one.trans E.bound_one) _)
  · intro x hx
    change (rationalPrefactorFunction E C denominator oldClock (complexify x)).im = 0
    have h := congrArg Complex.im (rationalPrefactorFunction_real E C denominator oldClock x (hGY hx))
    simpa only [Complex.ofReal_im] using h

#print axioms rationalPrefactorFunction_analyticAt
#print axioms rationalPrefactorFunction_real
#print axioms rationalPrefactorFunction_baseline_nonzero
#print axioms exists_rationalPrefactorField

end Hilbert16.ScalarSubdivision
