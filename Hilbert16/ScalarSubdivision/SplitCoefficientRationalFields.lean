import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.CoefficientRationalFields
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.PureTimeSplit
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.SplitAnalyticField
/-! # Jointly normalized coefficient corrections after the pure-time split -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (argumentCube)

theorem coefficientSplit_baseline {n N q : ℕ} (r : Fin n → ℚ) (y : Space n) :
    let z := splitArgumentMap r (complexify (Fin.append y (0 : Space (n + (N + q)))))
    coefficientUnitArguments z = complexify (fun k => if r k = 0 then y k else 0) ∧
      coefficientNumeratorArguments z = (0 : ComplexSpace N) ∧
      coefficientDenominatorArguments z = (0 : ComplexSpace q) := by
  dsimp only
  rw [complexify_append, complexify_zero, splitArgumentMap_zero]
  refine ⟨?_, ?_, ?_⟩ <;> funext k
  · by_cases h : r k = 0 <;>
      simp only [coefficientUnitArguments, Fin.append_left, complexify, h, ↓reduceIte, Complex.ofReal_zero]
  · simp only [coefficientNumeratorArguments, Fin.append_right, Pi.zero_apply]
  · simp only [coefficientDenominatorArguments, Fin.append_right, Pi.zero_apply]

theorem coefficientSplit_baseline_domain {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (r : Fin n → ℚ) (y : Space n) (hy : y ∈ argumentCube n) :
    coefficientUnitArguments
      (splitArgumentMap r (complexify (Fin.append y (0 : Space (n + (N + q)))))) ∈ E.domain := by
  rw [(coefficientSplit_baseline (N := N) (q := q) r y).1]
  apply E.cube
  refine ⟨_, ?_, rfl⟩
  intro k
  by_cases h : r k = 0
  · simpa only [h, ↓reduceIte] using hy k
  · simp only [h, ↓reduceIte, abs_zero, zero_le_one]

/-- The entire exact coefficient correction has one compact ordinary
baseline family, a nonzero real baseline and a jointly analytic normalized
field before any small-profile or physical outer cut is imposed.
Source: 09-subdivision.tex:69–76,384–401,467–477. -/
theorem exists_splitCoefficientRationalFields {s n N q : ℕ} {U : Fin s → Space n → ℝ}
    (E : RealComplexStrongUnits U) (C : CoefficientRationalData s N q) (r : Fin n → ℚ) :
    ∃ F G : BoundedAnalyticField (n + (n + (N + q))),
      F.value = (fun z => coefficientRationalFunction E C (splitArgumentMap r z)) ∧
      G.value = normalizedProfileValue F ∧ G.domain ⊆ profileNormalizationDomain F ∧
      ∀ y ∈ argumentCube n,
        complexify (Fin.append y (0 : Space (n + (N + q)))) ∈ F.domain ∧
        F.value (complexify (Fin.append y (0 : Space (n + (N + q))))) ≠ 0 ∧
        complexify (Fin.append y (0 : Space (n + (N + q)))) ∈ G.domain := by
  let J (y : Space n) : ComplexSpace (n + (N + q)) :=
    splitArgumentMap r (complexify (Fin.append y (0 : Space (n + (N + q)))))
  have happend : Continuous (fun y : Space n => Fin.append y (0 : Space (n + (N + q)))) :=
    (continuous_iff_continuousAt.mpr (fun z =>
      (appendPair_real_analytic n (n + (N + q)) z).continuousAt)).comp
        (continuous_id.prodMk continuous_const)
  have hJ : Continuous J := (continuous_iff_continuousAt.mpr
    (fun z => (splitArgumentMap_analytic (m := N + q) r z).continuousAt)).comp
      ((complexify_continuous _).comp happend)
  have hY : ∀ z ∈ J '' argumentCube n, coefficientUnitArguments z ∈ E.domain := by
    rintro _ ⟨y, hy, rfl⟩
    exact coefficientSplit_baseline_domain E r y hy
  have hX (y : Space n) : coefficientNumeratorArguments (J y) = (0 : ComplexSpace N) :=
    (coefficientSplit_baseline r y).2.1
  have hD (y : Space n) : coefficientDenominatorArguments (J y) = (0 : ComplexSpace q) :=
    (coefficientSplit_baseline r y).2.2
  obtain ⟨B, hJB, _, hB⟩ := exists_coefficientRationalField E C
    ((argumentCube_isCompact n).image hJ) hY (by rintro _ ⟨y, hy, rfl⟩; exact hD y)
  let F := splitPureField B r
  have hFD (y : Space n) (hy : y ∈ argumentCube n) :
      complexify (Fin.append y (0 : Space (n + (N + q)))) ∈ F.domain := hJB ⟨y, hy, rfl⟩
  have hn (y : Space n) (hy : y ∈ argumentCube n) :
      F.value (complexify (Fin.append y (0 : Space (n + (N + q))))) ≠ 0 := by
    change B.value (J y) ≠ 0
    rw [hB]
    exact coefficientRationalFunction_baseline_nonzero E C (J y) (hY _ ⟨y, hy, rfl⟩) (hX y) (hD y)
  obtain ⟨G, hG, hGD, hGF⟩ := exists_normalizedField_on_zeroSlice F
    (argumentCube_isCompact n) hFD hn
  refine ⟨F, G, ?_, hG, hGF, fun y hy => ⟨hFD y hy, hn y hy, hGD y hy⟩⟩
  funext z
  exact congrFun hB (splitArgumentMap r z)

#print axioms coefficientSplit_baseline_domain
#print axioms exists_splitCoefficientRationalFields

end Hilbert16.ScalarSubdivision
