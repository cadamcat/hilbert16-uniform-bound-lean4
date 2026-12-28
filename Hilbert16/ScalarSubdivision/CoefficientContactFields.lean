import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.CoefficientRationalCorrection
import Hilbert16.ScalarSubdivision.CoefficientRationalFields
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.ContactAnalyticField
import Hilbert16.ScalarSubdivision.ContactArgumentMap
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Bounded coefficient corrections after a contact-clock change -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {s n N q : ℕ} {U : Fin s → Space n → ℝ}

def coefficientContactFunction (E : RealComplexStrongUnits U)
    (C : CoefficientRationalData s N q) (power : ℝ)
    (r : Fin n → ℝ) (a : Fin (N + q) → ℝ)
    (z : ComplexSpace (n + (1 + (N + q)))) : ℂ :=
  contactComplexPower (power - 1) (contactArgument n (N + q) z) *
    coefficientRationalFunction E C (contactArgumentMap r a z)

/-- Every coefficient and clock unit is retained in a common normalized
contact field on a compact admissible baseline family.
Source: 09-subdivision.tex:130–146,243–261,467–477. -/
theorem exists_coefficientContactFields (E : RealComplexStrongUnits U)
    (C : CoefficientRationalData s N q) (power : ℝ)
    (r : Fin n → ℝ) (a : Fin (N + q) → ℝ)
    {S : Set (Space n)} (hS : IsCompact S)
    (hY : ∀ y ∈ S, complexify y ∈ E.domain) :
    ∃ F G : BoundedAnalyticField (n + (1 + (N + q))),
      F.value = coefficientContactFunction E C power r a ∧
      G.value = normalizedProfileValue F ∧
      ∀ y ∈ S, complexify (Fin.append y (0 : Space (1 + (N + q)))) ∈ F.domain ∧
        F.value (complexify (Fin.append y (0 : Space (1 + (N + q))))) ≠ 0 ∧
        complexify (Fin.append y (0 : Space (1 + (N + q)))) ∈ G.domain := by
  let J : Space n → ComplexSpace (n + (N + q)) :=
    fun y => complexify (Fin.append y (0 : Space (N + q)))
  have happend : Continuous (fun y : Space n => Fin.append y (0 : Space (N + q))) :=
    (continuous_iff_continuousAt.mpr (fun z =>
      (appendPair_real_analytic n (N + q) z).continuousAt)).comp
        (continuous_id.prodMk continuous_const)
  have hJ : Continuous J := (complexify_continuous _).comp happend
  have hJY (y : Space n) (hy : y ∈ S) : coefficientUnitArguments (J y) ∈ E.domain := by
    have heq : coefficientUnitArguments (J y) = complexify y := by
      funext k
      simp only [J, coefficientUnitArguments, complexify, Fin.append_left]
    rw [heq]
    exact hY y hy
  have hJX (y : Space n) : coefficientNumeratorArguments (J y) = (0 : ComplexSpace N) := by
    funext k
    simp only [J, coefficientNumeratorArguments, complexify, Fin.append_right,
      Pi.zero_apply, Complex.ofReal_zero]
  have hJD (y : Space n) : coefficientDenominatorArguments (J y) = (0 : ComplexSpace q) := by
    funext k
    simp only [J, coefficientDenominatorArguments, complexify, Fin.append_right,
      Pi.zero_apply, Complex.ofReal_zero]
  obtain ⟨B, hBD, _, hB⟩ := exists_coefficientRationalField E C
    (hS.image hJ) (by rintro _ ⟨y, hy, rfl⟩; exact hJY y hy)
    (by rintro _ ⟨y, hy, rfl⟩; exact hJD y)
  have hBn (y : Space n) (hy : y ∈ S) : B.value (J y) ≠ 0 := by
    rw [hB]
    exact coefficientRationalFunction_baseline_nonzero E C (J y) (hJY y hy) (hJX y) (hJD y)
  obtain ⟨F, G, hF, hG, hbase⟩ := exists_normalizedContactField B power r a hS
    (fun y hy => hBD ⟨y, hy, rfl⟩) hBn
  refine ⟨F, G, ?_, hG, hbase⟩
  funext z
  rw [hF, contactLeadingFunction, hB]
  rfl

#print axioms exists_coefficientContactFields

end Hilbert16.ScalarSubdivision
