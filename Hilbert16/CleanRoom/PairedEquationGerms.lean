import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationInterval
import Hilbert16.CleanRoom.EquationRead
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Paired equations at an actual structural position

Keep the coefficient comparison with the independent equation
until the last solve of the replacement has been located on
each history. It then determines the whole list at this index.
Source: `05-elimination.tex:319–332,408–418,474–493,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r l l' d d' q pw i j : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U Y J D W : Endpoint source}
  {C : Segment Y J D} {V : Segment X I E}
  {L : Layout C e r} {R : LiftRequest X I L}
  {idx : Fin q → Fin (d + 1)} {idx' : Fin q → Fin (d' + 1)}

def Endpoint.selectedGerms (U : Endpoint source) (idx : Fin q → Fin (d + 1)) (h : d = U.d) :
    GermTuple :=
  GermTuple.read (U.slots ∘ (Fin.cast (congrArg Nat.succ h) ∘ idx))

theorem Endpoint.selectedGerms_read {a : Space l} {v : Space q}
    (ins : E.instructions[i]? = some (.solve a v idx)) (same : d = (E.atStep i).d) :
    E.equationAt i = some ((E.atStep i).selectedGerms idx same) := by
  subst d
  exact Endpoint.read_solve ins rfl

namespace LiftRequest

def pairedEquation (R : LiftRequest X I L) (U W : Endpoint source) (accuracy : ℕ)
    (idx : Fin q → Fin (d + 1)) (idx' : Fin q → Fin (d' + 1)) : Prop :=
  R.ordinaryEquation U W accuracy idx idx' ∧
  (R.mode.fresh = 1 → ∃ (old : d = U.d) (new : d' = W.d),
    W.selectedGerms idx' new = GermTuple.front R.mode.baseValue (U.selectedGerms idx old))

theorem pairedEquation.entries {c : Change J.m J.k} {c' : Change I.m I.k}
    {a : Space l} {a' : Space l'} {v : Space q}
    (hc : C.changes[i]? = some c) (hd : V.changes[j]? = some c')
    (active : c.shape.isSome) (active' : c'.shape.isSome)
    (old : D.instructions[C.boundary (i + 1) - 1]? = some (.solve a v idx))
    (new : E.instructions[V.boundary (j + 1) - 1]? = some (.solve a' v idx'))
    (pair : R.pairedEquation (D.atStep (C.boundary (i + 1) - 1))
      (E.atStep (V.boundary (j + 1) - 1)) pw idx idx')
    (thick : R.mode.fresh = 1) :
    V.equations (V.structuralIndex j) =
      (C.equations (C.structuralIndex i)).map (GermTuple.front R.mode.baseValue) := by
  obtain ⟨hu, hw, same⟩ := pair.2 thick
  rw [Segment.equations_of_change hd active', Segment.equations_of_change hc active,
    Endpoint.selectedGerms_read old hu, Endpoint.selectedGerms_read new hw, same]
  rfl

#print axioms pairedEquation.entries

end LiftRequest
end Hilbert16.CleanRoom
