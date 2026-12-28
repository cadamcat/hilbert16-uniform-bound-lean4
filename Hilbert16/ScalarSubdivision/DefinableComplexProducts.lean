import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinableComplexProductsGoal
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
/-! # Definability of finite complex products by real coordinates

This file proves that real and imaginary coordinates of a finite product of
complex-valued functions are globally subanalytic whenever each factor's
real and imaginary components are globally subanalytic.
-/

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalyticOn_sub {n : ℕ} {B : Set (Space n)}
    {f g : Space n → ℝ} (hf : GloballySubanalyticOn B f)
    (hg : GloballySubanalyticOn B g) :
    GloballySubanalyticOn B (fun p => f p - g p) := by
  simpa only [one_mul] using globallySubanalyticOn_signed_sub hf hg 1

theorem definable_complex_mul {n : ℕ} {B : Set (Space n)}
    {z w : Space n → ℂ}
    (hz : GloballySubanalyticOn B (fun x => (z x).re) ∧ GloballySubanalyticOn B (fun x => (z x).im))
    (hw : GloballySubanalyticOn B (fun x => (w x).re) ∧ GloballySubanalyticOn B (fun x => (w x).im)) :
    GloballySubanalyticOn B (fun x => (z x * w x).re) ∧
      GloballySubanalyticOn B (fun x => (z x * w x).im) := by
  constructor
  · simp only [Complex.mul_re]
    exact globallySubanalyticOn_sub (globallySubanalyticOn_mul hz.1 hw.1) (globallySubanalyticOn_mul hz.2 hw.2)
  · simp only [Complex.mul_im]
    exact globallySubanalyticOn_add (globallySubanalyticOn_mul hz.1 hw.2) (globallySubanalyticOn_mul hz.2 hw.1)

/-- Real and imaginary parts of a finite complex product are globally subanalytic on `B`
if each factor's real and imaginary parts are globally subanalytic on `B`. -/
theorem definable_complex_products : DefinableComplexProductsStatement := by
  intro n N
  induction N with
  | zero =>
    intro B hB f _
    simp only [Fin.prod_univ_zero]
    constructor
    · simpa using globallySubanalytic_polynomialGraphOn hB 1
    · simpa using globallySubanalytic_polynomialGraphOn hB 0
  | succ N ih =>
    intro B hB f hf
    simp only [Fin.prod_univ_succ]
    apply definable_complex_mul (hf 0)
    apply ih B hB (fun k => f k.succ)
    intro k
    exact hf k.succ

#print axioms Hilbert16.ScalarSubdivision.definable_complex_products

end Hilbert16.ScalarSubdivision
