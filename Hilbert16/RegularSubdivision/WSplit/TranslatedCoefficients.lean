import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.WSplit.PolyFamily
import Hilbert16.RegularSubdivision.WSplit.RegularPoles
import Hilbert16.ScalarSubdivision.CellFibers
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComposition
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableRescaling
import Hilbert16.ScalarSubdivision.MovingCenter
import Hilbert16.ScalarSubdivision.RegularPoles
import Hilbert16.ScalarSubdivision.TranslatedCoefficients
import Hilbert16.ScalarSubdivision.TranslatedRational
/-! # Definable translated numerators with the exact center correction -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem translatedFiberPolynomial_definable_w {n : ℕ}
    (f : PolyFamily_w (n)) {B : Set (Space n)}
    (hB : GloballySubanalytic B) {c : Space n → ℝ}
    (hc : GloballySubanalyticOn B c) (σ : ℝ) :
    DefinablePolynomialFamily B
      (fun x => translatedPolynomial (fiberPolynomial_w f x) (c x) σ) :=
  DefinablePolynomialFamily.translated hB (fiberPolynomial_definable_w f hB) f.totalDegree
    (fun x _ => f.natDegree_le x) hc
    (by simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C σ))

/-- Numerator coefficients retain the full derivative of the moving center.
Source: 09-subdivision.tex:164–174. -/
theorem translatedNumerator_fibers_definable_w {n : ℕ}
    (f g : PolyFamily_w (n)) {B : Set (Space n)}
    (hB : GloballySubanalytic B) {c τ k : Space n → ℝ}
    (hc : GloballySubanalyticOn B c) (hτ : GloballySubanalyticOn B τ)
    (hk : GloballySubanalyticOn B k) (σ : ℝ) :
    DefinablePolynomialFamily B (fun x => translatedNumerator
      (fiberPolynomial_w f x) (fiberPolynomial_w g x) (c x) σ (τ x) (k x)) := by
  have hn := translatedFiberPolynomial_definable_w f hB hc σ
  have hd := translatedFiberPolynomial_definable_w g hB hc σ
  have hσ : GloballySubanalyticOn B (fun _ => σ) := by
    simpa using globallySubanalytic_polynomialGraphOn hB (MvPolynomial.C σ)
  have hcorrection := globallySubanalyticOn_mul (globallySubanalyticOn_mul hσ hτ) hk
  exact ((DefinablePolynomialFamily.constant hB (Polynomial.C σ)).mul hB hn).sub
    ((DefinablePolynomialFamily.C hB hcorrection).mul hB hd)

theorem ClockBandCenter.translatedNumerator_definable_w {a : ℕ} (C : ClockBandCenter a)
    (f g : PolyFamily_w (a + 1)) (σ : ℝ) :
    DefinablePolynomialFamily C.base (fun x => translatedNumerator
      (fiberPolynomial_w f x) (fiberPolynomial_w g x) (C.center x) σ (x (Fin.last a))
      (deriv (C.value (Fin.init x)) (x (Fin.last a)))) := by
  exact translatedNumerator_fibers_definable_w f g C.base_definable C.center_definable
    (by
      simpa using globallySubanalytic_polynomialGraphOn C.base_definable
        (MvPolynomial.X (Fin.last a))) C.derivative_definable σ

#print axioms translatedNumerator_fibers_definable_w
#print axioms ClockBandCenter.translatedNumerator_definable_w

end Hilbert16.ScalarSubdivision
