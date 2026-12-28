import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The stores before a prescribed change of coordinates

Appending a change adds its internal instructions to exactly
one structural interval. Taking the prefix in the final list
retains the independent inputs of that final calculation.
Source: `05-elimination.tex:254–269,310–332,408–423,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  (C : Segment X I E)

def prefixInterval (t a : ℕ) : List (Position source (E.n + E.k)) :=
  ((List.range t).filter (fun j => C.structuralIndex j == a)).flatMap C.inside

theorem prefixInterval_full (a : ℕ) :
    C.prefixInterval C.changes.length a = C.interval a := rfl

theorem prefixInterval_succ (t a : ℕ) :
    C.prefixInterval (t + 1) a =
      C.prefixInterval t a ++ if C.structuralIndex t = a then C.inside t else [] := by
  by_cases eq : C.structuralIndex t = a <;>
    simp [prefixInterval, List.range_succ, List.filter_append, List.flatMap_append, eq]

theorem prefixInterval_subset {t a : ℕ} (ht : t ≤ C.changes.length) :
    C.prefixInterval t a ⊆ C.interval a := by
  intro p mem
  obtain ⟨j, inRange, inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨before, seen⟩ := List.mem_filter.mp inRange
  exact List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr
    ⟨List.mem_range.mpr ((List.mem_range.mp before).trans_le ht), seen⟩, inside⟩

theorem inside_instructions {j : ℕ} {c : Change I.m I.k} (hc : C.changes[j]? = some c) :
    (C.inside j).map Position.instruction = c.instructions := by
  rw [inside, C.boundary_succ hc, Nat.add_sub_cancel_left, List.map_take, List.map_drop]
  exact C.instructions_change hc

theorem no_stores_inside {j : ℕ} {c : Change I.m I.k} (hc : C.changes[j]? = some c)
    (absent : ∀ i ∈ c.instructions, i.writesSlot = none ∧ ¬ i.solves) :
    ∀ q ∈ C.inside j, q.instruction.writesSlot = none ∧ ¬ q.instruction.solves := by
  intro q hq
  apply absent
  rw [← C.inside_instructions hc]
  exact List.mem_map_of_mem hq

theorem structuralIndex_prefix {V : Segment X I Z}
    (initial : V.changes.take C.changes.length = C.changes)
    {t : ℕ} (ht : t ≤ C.changes.length) :
    V.structuralIndex t = C.structuralIndex t ∧ V.boundary t = C.boundary t := by
  have eq := congrArg (List.take t) initial
  rw [List.take_take, Nat.min_eq_left ht] at eq
  simp only [structuralIndex, boundary, eq, and_self]

#print axioms prefixInterval_succ
#print axioms prefixInterval_subset
#print axioms inside_instructions
#print axioms no_stores_inside
#print axioms structuralIndex_prefix

end Hilbert16.CleanRoom.Segment
