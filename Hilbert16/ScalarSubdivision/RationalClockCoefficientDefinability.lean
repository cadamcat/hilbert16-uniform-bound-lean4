import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockChange
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalPolynomialDefinability
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ReclockedRationalData
import Hilbert16.ScalarSubdivision.ReflectedRationalData
import Hilbert16.ScalarSubdivision.StateReflection
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Definable rational coefficients under reflection and clock changes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a M q : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

theorem RationalScalarData.reflection_definable (R : RationalScalarData P M q)
    {B : Set (Space (a + 1))} (hB : GloballySubanalytic B) (hR : R.DefinableOn B) :
    R.reflection.DefinableOn B := by
  have hz : GloballySubanalyticOn B (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB 0
  have hs : GloballySubanalyticOn B (fun _ => (-1 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C (-1))
  have hn := translatedPolynomial_definable hB hR.1 (fun v _ => R.numerator_degree v) hz hs
  have hd := translatedPolynomial_definable hB hR.2 (fun v _ => R.denominator_degree v) hz hs
  refine ⟨?_, hd⟩
  change DefinablePolynomialFamily B (fun v => -translatedPolynomial (R.numerator v) 0 (-1))
  simpa only [zero_sub] using (DefinablePolynomialFamily.constant hB (0 : Polynomial ℝ)).sub hn

theorem RationalScalarData.clockChange_definable (R : RationalScalarData P M q)
    (c : Space a → ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (D : ClockChangeDomain P c σ)
    {B V : Set (Space (a + 1))} (hV : GloballySubanalytic V) (hR : R.DefinableOn B)
    (hc : GloballySubanalyticOn V (fun v => c (Fin.init v)))
    (hmap : ∀ v ∈ V, previousClockBase c σ v ∈ B) :
    (R.clockChange c hσ D).DefinableOn V := by
  have ht : GloballySubanalyticOn V (fun v => v (Fin.last a)) := by
    simpa using globallySubanalytic_polynomialGraphOn hV (MvPolynomial.X (Fin.last a))
  have hs : GloballySubanalyticOn V (fun _ => σ) := by
    simpa using globallySubanalytic_polynomialGraphOn hV (MvPolynomial.C σ)
  have hst := globallySubanalyticOn_mul hs ht
  have hclock := globallySubanalyticOn_add hc hst
  have htuple (j : Fin (a + 1)) : GloballySubanalyticOn V (fun v => previousClockBase c σ v j) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [previousClockBase, Fin.snoc_last] using hclock
    · simpa only [previousClockBase, Fin.snoc_castSucc, Fin.init, MvPolynomial.eval_X] using
        globallySubanalytic_polynomialGraphOn hV (MvPolynomial.X j.castSucc)
  have hn := DefinablePolynomialFamily.comp_tuple hV
    (fun j v => previousClockBase c σ v j) htuple hmap hR.1
  have hd := DefinablePolynomialFamily.comp_tuple hV
    (fun j v => previousClockBase c σ v j) htuple hmap hR.2
  exact ⟨(DefinablePolynomialFamily.C hV (globallySubanalyticOn_div hst hclock)).mul hV hn, hd⟩

#print axioms RationalScalarData.reflection_definable
#print axioms RationalScalarData.clockChange_definable

end Hilbert16.ScalarSubdivision
