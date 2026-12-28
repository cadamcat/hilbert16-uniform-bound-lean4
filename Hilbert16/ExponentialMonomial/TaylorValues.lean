import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
/-!
# Values of Taylor terms and series at one point

A Taylor term is evaluated from the values at one point of its background-atlas
factors, of the current backgrounds and of the current scales. A series in the
extracted factor `W = exp (-Z)` is evaluated with `W^e = exp (-e Z)`. The band
expansion is compared with the actual raw functions through these values.
Source: 04-calculus.tex:315–354.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m : ℕ}

/-- Values at one point: background-atlas factors, current backgrounds and
current scales. -/
structure TermValuation (m d : ℕ) where
  factor : Fin m × Space d → ℂ
  background : Fin m → ℂ
  scale : Fin m → ℂ

namespace TaylorTerm

variable {d : ℕ}

/-- The value of one term; only the rates `l ≥ d` enter its tail monomial. -/
def value (v : TermValuation m d) (τ : TaylorTerm m d) : ℂ :=
  τ.coeff * (τ.factors.map v.factor).prod *
    Complex.exp (∑ l, (τ.background l : ℂ) * v.background l) *
    Complex.exp (-∑ l ∈ Finset.univ.filter (fun l : Fin m => d ≤ l.val),
      (τ.rate l : ℂ) * v.scale l)

end TaylorTerm

namespace TaylorSeries

variable {d : ℕ}

/-- The power `W^e = exp (-e Z)` of the extracted factor. -/
def weight (Z : ℂ) (e : ℝ) : ℂ := Complex.exp (-(e : ℂ) * Z)

/-- The value of a finite series at extracted rate `Z`. -/
def value (v : TermValuation m d) (Z : ℂ) (x : TaylorSeries m d) : ℂ :=
  (x.map fun p => weight Z p.1 * p.2.value v).sum

end TaylorSeries

end Hilbert16.ExponentialMonomial
