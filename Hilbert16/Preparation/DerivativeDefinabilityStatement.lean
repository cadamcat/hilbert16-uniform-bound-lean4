import Hilbert16.Preparation.Statements
/-!
# Definability of directional derivatives

The requirement below concerns scalar differentiation along a fixed
real direction, with the usual zero value when the derivative does not exist.
-/

namespace Hilbert16.Preparation

open Set

/-- Scalar directional derivatives of globally definable functions are globally definable. -/
def DefinableDirectionalDerivatives : Prop :=
  ∀ (n : ℕ) (f : Space n → ℝ), GloballySubanalyticOn univ f →
    ∀ v : Space n, GloballySubanalyticOn univ
      (fun x : Space n => deriv (fun t : ℝ => f (x + t • v)) 0)

end Hilbert16.Preparation
