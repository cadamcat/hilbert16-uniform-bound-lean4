import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.Retest.PrefixSupport
/-! # The kinds of operations a replay reconstructs

A replay reconstructs a store, a narrowing, a selection, a correction,
an interchange and a regular coordinate replacement one for one. A
store, a selection, a regular solve, a passive insertion and an
interchange keep the power balls about the anchors.
Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:254–262,495–506`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

/-- The changes which a replay reconstructs one for one. -/
def Change.Replayable {m k : ℕ} : Change m k → Prop
  | .store _ | .narrow .. | .select | .adjust | .affine .. | .regular .. => True
  | _ => False

/-- The operations which keep power rooms about the anchors. -/
def Instruction.KeepsRoom : Instruction → Prop
  | .absorb _ | .select | .solve .. | .passive _ | .affine .. => True
  | _ => False

end Hilbert16.CleanRoom
