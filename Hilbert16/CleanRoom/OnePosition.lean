import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # The single instruction of an elementary change

Use the endpoint preceding the given position in the final
list. It agrees with the same endpoint in every earlier
prefix that includes the instruction.
Source: `05-elimination.tex:48–58,254–269,310–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  (C : Segment X I E) {t : ℕ} {c : Change I.m I.k} {a : Instruction}

theorem one_position (hc : C.changes[t]? = some c) (one : c.instructions = [a]) :
    ∃ q, C.inside t = [q] ∧ q.before = C.stage t ∧ q.instruction = a ∧
      q.before.path.length + 1 = C.boundary (t + 1) := by
  have ins := C.inside_instructions hc
  rw [one] at ins
  obtain ⟨q, eq, item⟩ : ∃ q, C.inside t = [q] ∧ q.instruction = a := by
    cases eq : C.inside t with
    | nil => rw [eq] at ins; contradiction
    | cons q qs =>
      rw [eq, List.map_cons] at ins
      obtain ⟨same, rest⟩ := List.cons.inj ins
      have empty := List.map_eq_nil_iff.mp rest
      exact ⟨q, by rw [empty], same⟩
  have atq : E.path[C.boundary t]? = some q := by
    have read := congrArg (fun l => l[0]?) eq
    rw [inside, C.boundary_succ hc, one, List.length_singleton, Nat.add_sub_cancel_left,
      List.getElem?_take_of_lt (by decide : 0 < 1), List.getElem?_drop, Nat.add_zero] at read
    exact read
  refine ⟨q, eq, ?_, item, ?_⟩
  · rw [stage, Endpoint.atStep, atq]
    rfl
  · rw [E.ordered _ _ atq, C.boundary_succ hc, one, List.length_singleton]

theorem prefix_position {V : Segment X I Z} (prior : E.Earlier Z)
    (initial : V.changes.take C.changes.length = C.changes)
    (hc : C.changes[t]? = some c) (one : c.instructions = [a]) :
    ∃ q, V.inside t = [q] ∧ q.before = C.stage t ∧ q.instruction = a := by
  have lt := (List.getElem?_eq_some_iff.mp hc).choose
  have get := congrArg (fun l => l[t]?) initial
  rw [List.getElem?_take_of_lt lt, hc] at get
  obtain ⟨q, single, before, same, _⟩ := V.one_position get one
  rw [stage, (C.structuralIndex_prefix initial lt.le).2, prior.atStep_le (C.boundary_le t)] at before
  exact ⟨q, single, before, same⟩

#print axioms one_position
#print axioms prefix_position

end Hilbert16.CleanRoom.Segment
