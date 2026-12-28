import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Finite exponential polynomials before exponent truncation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries

variable {m d : ℕ}

/-- The complete finite product, without intermediate exponent cutoffs.
Source: 04-calculus.tex:245–277,299–313,325–346. -/
def fullPower (x : TaylorSeries m d) : ℕ → TaylorSeries m d
  | 0 => one
  | n + 1 => mul (fullPower x n) x

/-- The first N exponential Taylor terms, retaining every product occurrence.
Source: 04-calculus.tex:299–313,325–346. -/
def exponentialPolynomial (N : ℕ) (x : TaylorSeries m d) : TaylorSeries m d :=
  (List.range N).flatMap fun n =>
    smul ((Nat.factorial n : ℂ)⁻¹) (fullPower x n)

end Hilbert16.ExponentialMonomial.TaylorSeries
