import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.FormulaSyntax
/-! # Exact collection of exponential factors before inversion -/

noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

abbrev ProductTerm (d n m k : ℕ) := Space m × List (PacketFormula d n m k)

def joinTerm (a b : ProductTerm d n m k) : ProductTerm d n m k :=
  (a.1 + b.1, a.2 ++ b.2)

/-- Distribute the arithmetic and combine all monomials of each
product. Keep ordinary functions, stored slots and jets intact.
In particular an exponential growing on its own need not leave
a divisor in a product of positive order.
Source: `05-elimination.tex:178–182,264–269,283–293,452–461`. -/
def products : PacketFormula d n m k → List (ProductTerm d n m k)
  | .monomial γ => [(γ,[])]
  | .add f g => f.products ++ g.products
  | .mul f g => f.products.flatMap fun a => g.products.map (joinTerm a)
  | f => [(0,[f])]

/-- At each boundary of an independent jet or analytic argument
repeat the collection in that expression's own arithmetic.
Source: `05-elimination.tex:264–269,305–316,452–461`. -/
def innerExponents : PacketFormula d n m k → List (Space m)
  | .base _ | .ordinary _ | .monomial _ | .const _ => []
  | .add f g | .mul f g => f.innerExponents ++ g.innerExponents
  | .deriv _ f | .freeDeriv _ f => f.products.map Prod.fst ++ f.innerExponents
  | .analytic _ _ _ fs =>
      (List.ofFn fun i => (fs i).products.map Prod.fst ++ (fs i).innerExponents).flatten

def exponents (f : PacketFormula d n m k) : List (Space m) :=
  f.products.map Prod.fst ++ f.innerExponents

variable (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)
  (x : Space (n + k))

end Hilbert16.CleanRoom.PacketFormula
