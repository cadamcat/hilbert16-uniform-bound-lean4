import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationInterval
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreshPositions
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictWidthStep
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WidthEntry
import Hilbert16.CleanRoom.WrittenSlot
/-! # The initial limiting tuple for the prescribed thickness

The width and its defining equation are the two scalar writes
of the change. They enclose exactly one ordinary insertion
and the permutation that places the transverse unknown last.
Source: `05-elimination.tex:233–239,254–262,345–352,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {c : Space l} {u : Space 1}
  {t : ThicknessFloor d l I.m I.k}

theorem thickness_store_of_heq {d' n' m' k' : ℕ}
    {f : PacketFormula d' n' m' k'} {w : Width d' n' m' k'}
    (type : Instruction.absorb t.width.formula = .absorb f) (same : HEq w t.width) :
    Instruction.absorb t.width.formula = .absorb w.formula := by
  cases type
  obtain rfl := eq_of_heq same
  rfl

theorem thickness_entry (hc : C.changes[a]? = some (.thickness c u t))
    (valid : C.validChange a (.thickness c u t)) :
    C.equations (C.structuralIndex a) = [GermTuple.transverse c u] := by
  obtain ⟨len, first, enter, move, read, last⟩ :=
    fresh_indices (b₀ := c) (z := 0) (u := u) (f := t.width.formula)
      (g := Replacement.widthEquation d l I.m I.k t.power) hc rfl
  change E.instructions[C.boundary a]? = some (.absorb t.width.formula) at first
  obtain ⟨w, same, regular⟩ := valid
  obtain ⟨_, _, _, typed, _⟩ := E.each_write _ _ first d rfl
  rw [thickness_store_of_heq typed same] at first
  have strict := Endpoint.stored_width_strict w regular first
  obtain ⟨actual, dim, base⟩ := (strict.passive enter).affine move
  have tuple := Endpoint.width_entry t.positive actual dim base read last
  rw [equations_of_change hc rfl, len, show C.boundary a + 5 - 1 = C.boundary a + 4 by omega, tuple]
  rfl

#print axioms thickness_entry

end Hilbert16.CleanRoom.Segment
