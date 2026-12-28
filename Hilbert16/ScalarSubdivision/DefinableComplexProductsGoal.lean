import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.DefinableCoefficients
/-! # Definability of finite complex products by real coordinates -/

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

/-- Real and imaginary coordinates of a finite product are definable
whenever every factor coordinate is definable on the same base.
Source: 09-subdivision.tex:180–194,223–233. -/
def DefinableComplexProductsStatement : Prop :=
  ∀ (n N : ℕ) (B : Set (Space n)), GloballySubanalytic B →
    ∀ f : Fin N → Space n → ℂ,
      (∀ k, GloballySubanalyticOn B (fun x => (f k x).re) ∧
        GloballySubanalyticOn B (fun x => (f k x).im)) →
      GloballySubanalyticOn B (fun x => (∏ k, f k x).re) ∧
        GloballySubanalyticOn B (fun x => (∏ k, f k x).im)

end Hilbert16.ScalarSubdivision
