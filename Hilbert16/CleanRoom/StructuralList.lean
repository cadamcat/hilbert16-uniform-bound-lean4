import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Segment
import Hilbert16.EliminationNumerics.LocalInverse
/-!
# Structural data retained when Taylor depths vary

Read limiting arguments from the calculated expression packets and
regular equations from the selected slots of the implicit step.
Formulas stored between two coordinate changes do not constitute
further changes of coordinates.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Position

variable {N : ℕ} (p : Position source N)

end Position

namespace Endpoint

/-- Prefix just before instruction `j`, with the endpoint used after
the last instruction. -/
def atStep (E : Endpoint source) (j : ℕ) : Endpoint source :=
  ((E.path[j]?).map Position.before).getD E

end Endpoint

namespace Segment

variable {X I E : Endpoint source} (C : Segment X I E)

def boundary (j : ℕ) : ℕ :=
  I.instructions.length + ((C.changes.take j).flatMap Change.instructions).length

def stage (j : ℕ) : Endpoint source := E.atStep (C.boundary j)

def structuralIndex (j : ℕ) : ℕ := ((C.changes.take j).filterMap Change.shape).length

/-- Positions in one change, with the independent arguments of
its defining equation. -/
def inside (j : ℕ) : List (Position source (E.n + E.k)) :=
  (E.path.drop (C.boundary j)).take (C.boundary (j + 1) - C.boundary j)

/-- All instructions in this interval of the structural list,
in chronological order. This includes the scalar operations stored
before the corresponding change of variables. -/
def interval (a : ℕ) : List (Position source (E.n + E.k)) :=
  ((List.range C.changes.length).filter (fun j => C.structuralIndex j == a)).flatMap C.inside

end Segment

end Hilbert16.CleanRoom
