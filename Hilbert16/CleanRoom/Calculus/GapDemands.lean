import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.AngularRooms
/-! # Demands with gap transitions at their retained joins

At a retained join the gap of the band to the zero prefix is asked as a zero-prefix transition with a positive budget,
for both signs. A demand gets these transitions by adding them to its list; the labels, the joins, the words, the orders
and the room stay as they are, so two demands which keep their labels still do so with the added transitions.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:494–537,571–573`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The zero-prefix transitions with budget one at the given joins, for both signs. -/
def gapTransitionList (held : Finset (Fin m)) : List (TransitionRequest m) :=
  held.toList.flatMap fun j => [true, false].map fun sign => ⟨sign, j, 0, 1⟩

/-- A request asks a zero-prefix transition with a positive budget at every retained join, for both signs.
Source: `04-calculus.tex:494–537,571–573`. -/
def GapTransitionsAtJoins (R : PacketRequest m n k b) : Prop :=
  ∀ sign, ∀ j ∈ R.retainedJoins,
    ∃ t ∈ R.transitions, t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget

end Hilbert16.CleanRoom
