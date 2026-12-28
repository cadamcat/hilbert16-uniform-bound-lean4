import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Definability of translated and rescaled polynomial families -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

namespace DefinablePolynomialFamily

variable {n : ℕ} {B : Set (Space n)} {P Q : Space n → Polynomial ℝ}
    {c s : Space n → ℝ}

theorem translated (hB : GloballySubanalytic B) (hP : DefinablePolynomialFamily B P)
    (N : ℕ) (hdegree : ∀ x ∈ B, (P x).natDegree ≤ N)
    (hc : GloballySubanalyticOn B c) (hs : GloballySubanalyticOn B s) :
    DefinablePolynomialFamily B (fun x => translatedPolynomial (P x) (c x) (s x)) :=
  hP.comp hB ((C hB hc).add ((C hB hs).mul hB (constant hB Polynomial.X))) N hdegree

theorem rescaledDenominator (hB : GloballySubanalytic B)
    (hQ : DefinablePolynomialFamily B Q) (M : ℕ)
    (hdegree : ∀ x ∈ B, (Q x).natDegree ≤ M) (hs : GloballySubanalyticOn B s) :
    DefinablePolynomialFamily B (fun x => ScalarSubdivision.rescaledDenominator (Q x) (s x)) := by
  have hz : GloballySubanalyticOn B (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB 0
  exact (C hB hs).mul hB (hQ.translated hB M hdegree hz hs)

theorem rescaledNumerator (hB : GloballySubanalytic B)
    (hP : DefinablePolynomialFamily B P) (hQ : DefinablePolynomialFamily B Q)
    (N M : ℕ) (hPdegree : ∀ x ∈ B, (P x).natDegree ≤ N)
    (hQdegree : ∀ x ∈ B, (Q x).natDegree ≤ M) (hs : GloballySubanalyticOn B s) (γ : ℝ) :
    DefinablePolynomialFamily B (fun x => ScalarSubdivision.rescaledNumerator (P x) (Q x) (s x) γ) := by
  have hz : GloballySubanalyticOn B (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB 0
  have hγ : GloballySubanalyticOn B (fun _ => γ) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C γ)
  exact (hP.translated hB N hPdegree hz hs).sub
    (((C hB (globallySubanalyticOn_mul hs hγ)).mul hB (constant hB Polynomial.X)).mul hB
      (hQ.translated hB M hQdegree hz hs))

end DefinablePolynomialFamily

#print axioms DefinablePolynomialFamily.translated
#print axioms DefinablePolynomialFamily.rescaledNumerator

end Hilbert16.ScalarSubdivision
