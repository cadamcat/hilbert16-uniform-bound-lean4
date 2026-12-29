import Hilbert16.CleanRoom.PassiveChanges
/-! # The number of independent added positions before each promotion

Every exogenous input survives the preceding changes. Before a promotion
the designated residual supplies one further position. It cannot survive
that promotion, even when the remaining changes preserve its numerical
value at a particular input.
Source: `05-elimination.tex:84–98,100–118,254–269,413–418,660–668`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k a b d x y t : ℕ}

namespace Shape

open Classical in
def passiveInputs (old : Fin b → Fin (n + k)) (ss : List (Shape m k)) : Finset (Fin (n + k)) :=
  Finset.univ.filter fun i => i ∉ range old ∧ ∃ q, Follows Shape.keeps ss (InputPlace.ofIndex i) q

end Shape

namespace Change

open Shape

end Change
end Hilbert16.CleanRoom
