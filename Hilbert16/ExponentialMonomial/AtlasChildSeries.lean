import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Finite series of actual background-atlas children -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d : ℕ}

/-- The finite child list supplied by a background transition, with its
original exponents and atlas prefixes. No additional truncation is taken.
Source: 04-calculus.tex:141–158,291–308,315–346. -/
def atlasChildSeries (l : Fin m) (α : Space d) (children : Finset ℝ) :
    TaylorSeries m (d + 1) :=
  children.toList.map fun a => (a, TaylorTerm.factor l (Fin.snoc α a))

/-- Every child coefficient, before any filtering or multiplication.
Source: 04-calculus.tex:141–158,291–308. -/
def atlasChildTerms (l : Fin m) (α : Space d) (children : Finset ℝ) :
    List (TaylorTerm m (d + 1)) :=
  (atlasChildSeries l α children).map Prod.snd

end Hilbert16.ExponentialMonomial
