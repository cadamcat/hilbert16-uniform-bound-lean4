import Mathlib.Analysis.Analytic.ChangeOrigin
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.RationalCorrectionArguments
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Bounded holomorphic rational corrections in independent arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {s n N q : ℕ} {U : Fin s → Space n → ℝ}

def rationalCorrectionFunction (E : RealComplexStrongUnits U) (C : RationalCorrectionData s N q)
    (z : ComplexSpace (n + (q + q) + (N + q))) : ℂ :=
  rationalCorrectionFormula C (fun k => E.value k (correctionUnitArguments z))
    (correctionDirectionReal z) (correctionDirectionImag z)
    (correctionNumeratorArguments z) (correctionPoleArguments z)

theorem rationalCorrectionFunction_normalized (E : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (z : ComplexSpace (n + (q + q) + (N + q)))
    (hX : correctionNumeratorArguments z = 0) (hP : correctionPoleArguments z = 0) :
    rationalCorrectionFunction E C z = 1 := by
  unfold rationalCorrectionFunction
  rw [hX, hP]
  exact rationalCorrectionFormula_zero _ _ _ _

theorem rationalCorrectionFunction_real (E : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (x : Space (n + (q + q) + (N + q)))
    (hx : correctionUnitArguments (complexify x) ∈ E.domain) :
    rationalCorrectionFunction E C (complexify x) =
      (rationalCorrectionFormula C (fun k => U k (correctionUnitArguments x))
        (correctionDirectionReal x) (correctionDirectionImag x)
        (correctionNumeratorArguments x) (correctionPoleArguments x) : ℝ) := by
  have hv (k : Fin s) : E.value k (correctionUnitArguments (complexify x)) =
      (U k (correctionUnitArguments x) : ℂ) := E.all_real_eq k _ hx
  unfold rationalCorrectionFunction
  simp_rw [hv]
  exact (rationalCorrectionFormula_map Complex.ofRealHom C
    (fun k => U k (correctionUnitArguments x)) (correctionDirectionReal x)
    (correctionDirectionImag x) (correctionNumeratorArguments x) (correctionPoleArguments x)).symm

/-- No independent direction variable is constrained to lie on a unit
circle. Every zero-pole-profile point in the common unit domain has a
holomorphic neighborhood for the entire exact rational correction.
Source: 09-subdivision.tex:223–261. -/
theorem rationalCorrectionFunction_analyticAt (E : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (z : ComplexSpace (n + (q + q) + (N + q)))
    (hY : correctionUnitArguments z ∈ E.domain) (hP : correctionPoleArguments z = 0) :
    AnalyticAt ℂ (rationalCorrectionFunction E C) z := by
  apply rationalCorrectionFormula_analyticAt C
    (fun k w => E.value k (correctionUnitArguments w))
    (fun k w => correctionDirectionReal w k) (fun k w => correctionDirectionImag w k)
    (fun k w => correctionPoleArguments w k) (fun k w => correctionNumeratorArguments w k) z
  · intro k
    exact AnalyticAt.comp (f := @correctionUnitArguments ℂ n N q) (x := z)
      (E.analytic k _ hY) (correctionUnitArguments_analytic z)
  · intro k
    exact E.nonzero k _ hY
  · intro k
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z
  · intro k
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z
  · intro k
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z
  · intro k
    exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt z
  · intro k
    exact congrFun hP k

/-- The rational correction, with all real and conjugate-pair factors,
has a single bounded analytic realization around any compact family of
zero pole profiles. All its independent real arguments have real values.
Source: 09-subdivision.tex:69–76,223–261. -/
theorem exists_rationalCorrectionField (E : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q)
    {S : Set (ComplexSpace (n + (q + q) + (N + q)))} (hS : IsCompact S)
    (hY : ∀ z ∈ S, correctionUnitArguments z ∈ E.domain)
    (hP : ∀ z ∈ S, correctionPoleArguments z = 0) :
    ∃ G : BoundedAnalyticField (n + (q + q) + (N + q)), S ⊆ G.domain ∧
      G.domain ⊆ correctionUnitArguments ⁻¹' E.domain ∧ G.value = rationalCorrectionFunction E C := by
  let W : Set (ComplexSpace (n + (q + q) + (N + q))) :=
    correctionUnitArguments ⁻¹' E.domain ∩ {z | AnalyticAt ℂ (rationalCorrectionFunction E C) z}
  have hcont : Continuous (@correctionUnitArguments ℂ n N q) :=
    continuous_iff_continuousAt.mpr (fun z => (correctionUnitArguments_analytic z).continuousAt)
  have hW : IsOpen W := (E.domain_open.preimage hcont).inter
    (isOpen_analyticAt ℂ (rationalCorrectionFunction E C))
  have hSW : S ⊆ W := fun z hz => ⟨hY z hz,
    rationalCorrectionFunction_analyticAt E C z (hY z hz) (hP z hz)⟩
  obtain ⟨O, hSO, hO, hb⟩ :=
    Metric.exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hS
      (fun z hz => (hSW hz).2.continuousAt)
  obtain ⟨K, hK⟩ := hb.exists_norm_le
  refine ⟨{
    domain := O ∩ W
    domain_open := hO.inter hW
    value := rationalCorrectionFunction E C
    analytic := fun _ hz => hz.2.2
    bound := max 1 K
    bound_positive := zero_lt_one.trans_le (le_max_left _ _)
    bounded := fun z hz => (hK _ ⟨z, hz.1, rfl⟩).trans (le_max_right _ _)
    real_values := ?_ }, fun z hz => ⟨hSO hz, hSW hz⟩, fun _ hz => hz.2.1, rfl⟩
  intro x hx
  change (rationalCorrectionFunction E C (complexify x)).im = 0
  have h := congrArg Complex.im (rationalCorrectionFunction_real E C x hx.2.1)
  simpa only [Complex.ofReal_im] using h

#print axioms rationalCorrectionFunction_normalized
#print axioms rationalCorrectionFunction_real
#print axioms rationalCorrectionFunction_analyticAt
#print axioms exists_rationalCorrectionField

end Hilbert16.ScalarSubdivision
