import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.StructuralList
/-! # Reading the equation tuple at a solve

The last instruction of a regular change selects an ordered
list of actual slots. Read their limiting germs on the chart
where the unknowns are still independent.
Source: `05-elimination.tex:319–328,408–418,474–493,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k N l q j : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E U : Endpoint source}
  {p : Position source N}

theorem Position.equation.unique {x y : GermTuple} (left : p.equation x) (right : p.equation y) :
    x = y := by
  obtain ⟨_, _, _, _, _, old, rfl⟩ := left
  obtain ⟨_, _, _, _, _, new, rfl⟩ := right
  cases old.symm.trans new
  rfl

theorem Position.equationTuple_some {g : GermTuple} (read : p.equation g) :
    p.equationTuple = some g := by
  have yes : ∃ t, p.equation t := ⟨_, read⟩
  rw [equationTuple, dite_eq_left yes, yes.choose_spec.unique read]

theorem Position.equationTuple_none (absent : ¬ p.instruction.solves) :
    p.equationTuple = none := by
  have no : ¬ ∃ t, p.equation t := by
    rintro ⟨_, _, _, _, _, _, eq, _⟩
    rw [eq] at absent
    exact absent trivial
  rw [equationTuple, dite_eq_right no]

def Endpoint.equationAt (E : Endpoint source) (j : ℕ) :=
  E.path[j]?.bind Position.equationTuple

theorem Endpoint.read_solve {c : Space l} {v : Space q} {idx : Fin q → Fin (U.d + 1)}
    (last : E.instructions[j]? = some (.solve c v idx)) (before : E.atStep j = U) :
    E.equationAt j = some (GermTuple.read (U.slots ∘ idx)) := by
  rw [instructions, List.getElem?_map] at last
  obtain ⟨p, path, read⟩ := Option.map_eq_some_iff.mp last
  have point : p.before = U := by
    rw [← before, atStep, path]
    rfl
  clear before
  subst U
  rw [equationAt, path, Option.bind_some]
  exact Position.equationTuple_some ⟨_, _, c, v, idx, read, rfl⟩

#print axioms Position.equation.unique
#print axioms Position.equationTuple_some
#print axioms Position.equationTuple_none
#print axioms Endpoint.read_solve

end Hilbert16.CleanRoom
