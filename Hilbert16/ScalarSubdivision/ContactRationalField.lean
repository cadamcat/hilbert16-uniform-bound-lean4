import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ComplexStrongUnits
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.ContactAnalyticField
import Hilbert16.ScalarSubdivision.ContactArgumentMap
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.RationalCorrectionArguments
import Hilbert16.ScalarSubdivision.RationalCorrectionFormula
import Hilbert16.ScalarSubdivision.RationalPrefactorField
import Hilbert16.ScalarSubdivision.RealComplexStrongUnits
/-! # Exact bounded rational prefactors in independent contact arguments -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {s n N q : ℕ} {U : Fin s → Space n → ℝ}

def contactRationalPrefactorFunction (V : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (denominator oldClock : Fin s)
    (power : ℝ) (r : Fin (n + (q + q)) → ℝ) (a : Fin (N + q) → ℝ)
    (z : ComplexSpace ((n + (q + q)) + (1 + (N + q)))) : ℂ :=
  contactComplexPower (power - 1) (contactArgument (n + (q + q)) (N + q) z) *
    rationalPrefactorFunction V C denominator oldClock (contactArgumentMap r a z)

/-- The complete rational prefactor, including its leading and old-clock
units, has one bounded normalized contact realization on any compact
admissible baseline family. Source: 09-subdivision.tex:130–146,233–269. -/
theorem exists_contactRationalFields (V : RealComplexStrongUnits U)
    (C : RationalCorrectionData s N q) (denominator oldClock : Fin s)
    (power : ℝ) (r : Fin (n + (q + q)) → ℝ) (a : Fin (N + q) → ℝ)
    {S : Set (Space (n + (q + q)))} (hS : IsCompact S)
    (hY : ∀ y ∈ S, complexify (fun k => y (Fin.castAdd (q + q) k)) ∈ V.domain) :
    ∃ F G : BoundedAnalyticField ((n + (q + q)) + (1 + (N + q))),
      F.value = contactRationalPrefactorFunction V C denominator oldClock power r a ∧
      G.value = normalizedProfileValue F ∧
      ∀ y ∈ S, complexify (Fin.append y (0 : Space (1 + (N + q)))) ∈ F.domain ∧
        F.value (complexify (Fin.append y (0 : Space (1 + (N + q))))) ≠ 0 ∧
        complexify (Fin.append y (0 : Space (1 + (N + q)))) ∈ G.domain := by
  let J : Space (n + (q + q)) → ComplexSpace ((n + (q + q)) + (N + q)) :=
    fun y => complexify (Fin.append y (0 : Space (N + q)))
  have happend : Continuous
      (fun y : Space (n + (q + q)) => Fin.append y (0 : Space (N + q))) :=
    (continuous_iff_continuousAt.mpr (fun z =>
      (appendPair_real_analytic (n + (q + q)) (N + q) z).continuousAt)).comp
        (continuous_id.prodMk continuous_const)
  have hJ : Continuous J := (complexify_continuous _).comp happend
  have hJY (y : Space (n + (q + q))) (hy : y ∈ S) : correctionUnitArguments (J y) ∈ V.domain := by
    have heq : correctionUnitArguments (J y) =
        complexify (fun k => y (Fin.castAdd (q + q) k)) := by
      funext k
      simp only [J, correctionUnitArguments, complexify, Fin.append_left]
    rw [heq]
    exact hY y hy
  have hJX (y : Space (n + (q + q))) : correctionNumeratorArguments (J y) = (0 : ComplexSpace N) := by
    funext k
    simp only [J, correctionNumeratorArguments, complexify, Fin.append_right,
      Pi.zero_apply, Complex.ofReal_zero]
  have hJP (y : Space (n + (q + q))) : correctionPoleArguments (J y) = (0 : ComplexSpace q) := by
    funext k
    simp only [J, correctionPoleArguments, complexify, Fin.append_right,
      Pi.zero_apply, Complex.ofReal_zero]
  obtain ⟨B, hBD, _, hB⟩ := exists_rationalPrefactorField V C denominator oldClock
    (hS.image hJ) (by rintro _ ⟨y, hy, rfl⟩; exact hJY y hy)
    (by rintro _ ⟨y, hy, rfl⟩; exact hJP y)
  have hBn (y : Space (n + (q + q))) (hy : y ∈ S) : B.value (J y) ≠ 0 := by
    rw [hB]
    exact rationalPrefactorFunction_baseline_nonzero V C denominator oldClock (J y)
      (hJY y hy) (hJX y) (hJP y)
  obtain ⟨F, G, hF, hG, hbase⟩ := exists_normalizedContactField B power r a hS
    (fun y hy => hBD ⟨y, hy, rfl⟩) hBn
  refine ⟨F, G, ?_, hG, hbase⟩
  funext z
  rw [hF, contactLeadingFunction, hB]
  rfl

#print axioms exists_contactRationalFields

end Hilbert16.ScalarSubdivision
