import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.WidthPositions
/-! # The shape of a replayed width change

The equation takes the original positive power of the
width. A scaling has power one and uses the same equation
as a thickness. The matched expression is precisely the
one stored at the beginning of this change.
Source: `05-elimination.tex:254–269,345–352,750–766,917–926`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k m' k' n l d : ℕ} {c : Change m k} {a : Space l} {u : Space 1}
  {t : ThicknessFloor d l m k}

def Change.floorShape (c : Change m k) (a : Space l) (u : Space 1)
    (t : ThicknessFloor d l m k) : Prop :=
  c.shape = some (.thickness a u t.width.exponent t.power) ∨
    ∃ j, c.shape = some (.scaling a u t.width.exponent j) ∧ t.power = 1

theorem Change.floorShape.active (form : c.floorShape a u t) : c.shape.isSome := by
  rcases form with eq | ⟨_, eq, _⟩ <;> rw [eq] <;> rfl

theorem Change.floorShape.paired (form : c.floorShape a u t) {q : Change m' k'}
    {v : Space m'} {b : Space n} (same : HEq v t.width.exponent)
    (shape : q.shape = some (.thickness b u v t.power)) :
    List.Forall₂ Shape.lifted c.shape.toList q.shape.toList := by
  rw [shape]
  rcases form with eq | ⟨j, eq, power⟩
  · rw [eq]
    exact .cons ⟨rfl, same.symm, rfl⟩ .nil
  · rw [eq]
    exact .cons ⟨rfl, same.symm, power⟩ .nil

#print axioms Change.floorShape.active
#print axioms Change.floorShape.paired

end Hilbert16.CleanRoom
