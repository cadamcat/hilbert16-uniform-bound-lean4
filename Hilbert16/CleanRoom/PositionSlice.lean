import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # Consecutive instructions inside a coordinate replacement

A block of equations may have any finite number of preceding
scalar stores. Split the positions at the ends of that block
while retaining the original input maps and indices.
Source: `05-elimination.tex:264–269,310–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k a s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E Z : Endpoint source}

namespace Endpoint

def positions (E : Endpoint source) (a s : ℕ) :=
  (E.path.drop a).take s

theorem positions_split (E : Endpoint source) (a s t : ℕ) :
    E.positions a (s + t) = E.positions a s ++ E.positions (a + s) t := by
  unfold positions
  rw [← List.drop_drop, List.take_add]

theorem positions_one {i : Instruction} (get : E.instructions[a]? = some i) :
    ∃ p, E.positions a 1 = [p] ∧ p.instruction = i ∧ p.before = E.atStep a ∧
      p.before.path.length = a := by
  rw [instructions, List.getElem?_map] at get
  obtain ⟨p, atp, rfl⟩ := Option.map_eq_some_iff.mp get
  have lt := (List.getElem?_eq_some_iff.mp atp).choose
  refine ⟨p, ?_, rfl, ?_, E.ordered _ _ atp⟩
  · rw [List.getElem?_eq_getElem lt] at atp
    rw [positions, List.drop_eq_getElem_cons lt, Option.some.inj atp]
    rfl
  · rw [atStep, atp]
    rfl

theorem positions_get (E : Endpoint source) (a : ℕ) {j : ℕ} (hj : j < s) :
    (E.positions a s)[j]? = E.path[a + j]? := by
  rw [positions, List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem positions_sublist (E : Endpoint source) (a s : ℕ) :
    (E.positions a s).Sublist E.path :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem positions_instructions (E : Endpoint source) (a s : ℕ) :
    (E.positions a s).map Position.instruction = (E.instructions.drop a).take s := by
  rw [positions, List.map_take, List.map_drop]
  rfl

theorem Earlier.position_one (h : E.Earlier Z) {i : Instruction}
    (get : E.instructions[a]? = some i) :
    ∃ p, Z.positions a 1 = [p] ∧ p.instruction = i ∧ p.before = E.atStep a := by
  have low : a < E.path.length := by
    simpa [instructions] using (List.getElem?_eq_some_iff.mp get).choose
  rw [← h.instructions_eq, List.getElem?_take_of_lt low] at get
  obtain ⟨p, one, step, eq, _⟩ := positions_one get
  exact ⟨p, one, step, eq.trans (h.atStep_lt low)⟩

end Endpoint

theorem Segment.inside_positions {X I : Endpoint source} (V : Segment X I E)
    {c : Change I.m I.k} (hc : V.changes[t]? = some c) :
    V.inside t = E.positions (V.boundary t) c.instructions.length := by
  rw [inside, V.boundary_succ hc, Nat.add_sub_cancel_left]
  rfl

#print axioms Endpoint.positions_split
#print axioms Endpoint.positions_one
#print axioms Endpoint.positions_get
#print axioms Endpoint.positions_sublist
#print axioms Endpoint.positions_instructions
#print axioms Endpoint.Earlier.position_one
#print axioms Segment.inside_positions

end Hilbert16.CleanRoom
