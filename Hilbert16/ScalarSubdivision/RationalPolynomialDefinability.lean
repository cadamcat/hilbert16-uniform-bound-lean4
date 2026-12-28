import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.RescaledRational
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Definable coefficients of translated and scaled rational fields -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

variable {n M q : ℕ} {B : Set (Space n)} {N D : Space n → Polynomial ℝ}

theorem translatedPolynomial_definable (hB : GloballySubanalytic B)
    (hN : DefinablePolynomialFamily B N) (hdegree : ∀ v ∈ B, (N v).natDegree ≤ M)
    {c s : Space n → ℝ} (hc : GloballySubanalyticOn B c) (hs : GloballySubanalyticOn B s) :
    DefinablePolynomialFamily B (fun v => translatedPolynomial (N v) (c v) (s v)) := by
  exact hN.comp hB ((DefinablePolynomialFamily.C hB hc).add
    ((DefinablePolynomialFamily.C hB hs).mul hB (DefinablePolynomialFamily.constant hB Polynomial.X))) M hdegree

theorem translatedNumerator_definable (hB : GloballySubanalytic B)
    (hN : DefinablePolynomialFamily B N) (hD : DefinablePolynomialFamily B D)
    (hNdegree : ∀ v ∈ B, (N v).natDegree ≤ M) (hDdegree : ∀ v ∈ B, (D v).natDegree ≤ q)
    {c τ k : Space n → ℝ} (hc : GloballySubanalyticOn B c)
    (hτ : GloballySubanalyticOn B τ) (hk : GloballySubanalyticOn B k) (σ : ℝ) :
    DefinablePolynomialFamily B (fun v => translatedNumerator (N v) (D v) (c v) σ (τ v) (k v)) := by
  have hσ : GloballySubanalyticOn B (fun _ => σ) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C σ)
  have hn := translatedPolynomial_definable hB hN hNdegree hc hσ
  have hd := translatedPolynomial_definable hB hD hDdegree hc hσ
  exact ((DefinablePolynomialFamily.C hB hσ).mul hB hn).sub
    ((DefinablePolynomialFamily.C hB
      (globallySubanalyticOn_mul (globallySubanalyticOn_mul hσ hτ) hk)).mul hB hd)

theorem rescaledPolynomials_definable (hB : GloballySubanalytic B)
    (hN : DefinablePolynomialFamily B N) (hD : DefinablePolynomialFamily B D)
    (hNdegree : ∀ v ∈ B, (N v).natDegree ≤ M) (hDdegree : ∀ v ∈ B, (D v).natDegree ≤ q)
    {s γ : Space n → ℝ} (hs : GloballySubanalyticOn B s) (hγ : GloballySubanalyticOn B γ) :
    DefinablePolynomialFamily B (fun v => rescaledNumerator (N v) (D v) (s v) (γ v)) ∧
      DefinablePolynomialFamily B (fun v => rescaledDenominator (D v) (s v)) := by
  have hz : GloballySubanalyticOn B (fun _ => (0 : ℝ)) := by
    simpa using globallySubanalytic_polynomialGraphOn hB 0
  have hn := translatedPolynomial_definable hB hN hNdegree hz hs
  have hd := translatedPolynomial_definable hB hD hDdegree hz hs
  exact ⟨hn.sub (((DefinablePolynomialFamily.C hB (globallySubanalyticOn_mul hs hγ)).mul hB
    (DefinablePolynomialFamily.constant hB Polynomial.X)).mul hB hd),
    (DefinablePolynomialFamily.C hB hs).mul hB hd⟩

#print axioms translatedPolynomial_definable
#print axioms translatedNumerator_definable
#print axioms rescaledPolynomials_definable

end Hilbert16.ScalarSubdivision
