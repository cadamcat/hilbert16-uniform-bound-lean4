import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Definable translated numerators with the exact center correction -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem translated_fiberPolynomial_eq {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (p : Space n) (c σ : ℝ) :
    translatedPolynomial (fiberPolynomial f p) c σ =
      MvPolynomial.eval₂ Polynomial.C
        (Fin.snoc (fun i => Polynomial.C (p i))
          (Polynomial.C c + Polynomial.C σ * Polynomial.X)) f := by
  unfold translatedPolynomial Polynomial.comp fiberPolynomial
  change (Polynomial.eval₂RingHom Polynomial.C _)
    (MvPolynomial.eval₂ Polynomial.C _ f) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r
    simp
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem translatedFiberPolynomial_definable {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) {B : Set (Space n)}
    (hB : GloballySubanalytic B) {c : Space n → ℝ}
    (hc : GloballySubanalyticOn B c) (σ : ℝ) :
    DefinablePolynomialFamily B
      (fun x => translatedPolynomial (fiberPolynomial f x) (c x) σ) := by
  have h := DefinablePolynomialFamily.eval₂ hB f
    (fun i x => (Fin.snoc (fun j => Polynomial.C (x j))
      (Polynomial.C (c x) + Polynomial.C σ * Polynomial.X) :
        Fin (n + 1) → Polynomial ℝ) i) (fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact (DefinablePolynomialFamily.C hB hc).add
            ((DefinablePolynomialFamily.constant hB (Polynomial.C σ)).mul hB
              (DefinablePolynomialFamily.constant hB Polynomial.X))
        · simp only [Fin.snoc_castSucc]
          exact DefinablePolynomialFamily.C hB
            (by simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.X j)))
  intro k
  simpa only [translated_fiberPolynomial_eq] using h k

/-- Numerator coefficients retain the full derivative of the moving center.
Source: 09-subdivision.tex:164–174. -/
theorem translatedNumerator_fibers_definable {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) ℝ) {B : Set (Space n)}
    (hB : GloballySubanalytic B) {c τ k : Space n → ℝ}
    (hc : GloballySubanalyticOn B c) (hτ : GloballySubanalyticOn B τ)
    (hk : GloballySubanalyticOn B k) (σ : ℝ) :
    DefinablePolynomialFamily B (fun x => translatedNumerator
      (fiberPolynomial f x) (fiberPolynomial g x) (c x) σ (τ x) (k x)) := by
  have hn := translatedFiberPolynomial_definable f hB hc σ
  have hd := translatedFiberPolynomial_definable g hB hc σ
  have hσ : GloballySubanalyticOn B (fun _ => σ) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C σ)
  have hcorrection := globallySubanalyticOn_mul (globallySubanalyticOn_mul hσ hτ) hk
  exact ((DefinablePolynomialFamily.constant hB (Polynomial.C σ)).mul hB hn).sub
    ((DefinablePolynomialFamily.C hB hcorrection).mul hB hd)

theorem ClockBandCenter.translatedNumerator_definable {a : ℕ} (C : ClockBandCenter a)
    (f g : MvPolynomial (Fin (a + 1 + 1)) ℝ) (σ : ℝ) :
    DefinablePolynomialFamily C.base (fun x => translatedNumerator
      (fiberPolynomial f x) (fiberPolynomial g x) (C.center x) σ (x (Fin.last a))
      (deriv (C.value (Fin.init x)) (x (Fin.last a)))) := by
  exact translatedNumerator_fibers_definable f g C.base_definable C.center_definable
    (by
      simpa using globallySubanalytic_polynomialGraphOn C.base_definable
        (MvPolynomial.X (Fin.last a))) C.derivative_definable σ

#print axioms translatedNumerator_fibers_definable
#print axioms ClockBandCenter.translatedNumerator_definable

end Hilbert16.ScalarSubdivision
