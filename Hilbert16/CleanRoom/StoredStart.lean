import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # The stage storing the ordinary inputs before replacement

The selected boundary belongs to the initial stretch of scalar
calculations. Every subsequent structural prefix can thus read
all the original ordinary inputs using the same stored slots.
Source: `05-elimination.tex:48–58,84–98,254–269,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  {V : Segment X I E}

/-- The prefix before `s` contains a literal store of each ordinary input. -/
def LiteralOrdinaryStart (C : Segment X I E) (s : ℕ) : Prop :=
  ∀ j : Fin I.n, ∃ i < s, ∃ (d l : ℕ) (z : Fin l), z.val = j.val ∧
    C.changes[i]? = some (.store (.ordinary z : PacketFormula d l I.m I.k))

/-- Before the first structural change the calculation has stored every
ordinary input of its start, by a literal store of that input. -/
def StoredStart (V : Segment X I E) : Prop :=
  ∃ s ≤ V.changes.length, V.structuralIndex s = 0 ∧ (V.earlier_stage s).StoresOrdinary ∧
    V.LiteralOrdinaryStart s

theorem StoredStart.of_last (empty : V.shape = []) (stored : V.earlier.StoresOrdinary)
    (literal : V.LiteralOrdinaryStart V.changes.length) :
    V.StoredStart := by
  refine ⟨V.changes.length, le_rfl, ?_, ?_, literal⟩
  · rw [V.structuralIndex_last, empty]
    rfl
  · have h : ∃ start : I.Earlier (V.stage V.changes.length), start.StoresOrdinary := by
      rw [V.stage_last]
      exact ⟨V.earlier, stored⟩
    exact h.choose_spec

theorem StoredStart.extend (stored : V.StoredStart) (S : Segment E E Z) :
    (V.extend S).StoredStart := by
  obtain ⟨s, le, zero, slots, literal⟩ := stored
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · rw [V.extend_changes, List.length_append]
    omega
  · unfold structuralIndex
    rw [V.extend_changes, List.take_append_of_le_length le]
    exact zero
  · have h : ∃ start : I.Earlier ((V.extend S).stage s), start.StoresOrdinary := by
      rw [V.extend_stage S le]
      exact ⟨V.earlier_stage s, slots⟩
    exact h.choose_spec
  · intro j
    obtain ⟨i, hi, d, l, z, hz, at_i⟩ := literal j
    refine ⟨i, hi, d, l, z, hz, ?_⟩
    rw [Segment.extend_changes, List.getElem?_append_left (by omega)]
    exact at_i

theorem StoredStart.last (stored : V.StoredStart) : V.earlier.StoresOrdinary := by
  obtain ⟨s, _, _, slots, _⟩ := stored
  exact slots.extend (V.stage_earlier s)

theorem StoredStart.after (stored : V.StoredStart) {j : ℕ} (pos : 0 < V.structuralIndex j) :
    (V.earlier_stage j).StoresOrdinary := by
  obtain ⟨s, _, zero, slots, _⟩ := stored
  exact V.stored_at_positive zero slots pos

#print axioms StoredStart.of_last
#print axioms StoredStart.extend
#print axioms StoredStart.last
#print axioms StoredStart.after

end Hilbert16.CleanRoom.Segment
