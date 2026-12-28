import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExecutedStore
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.IntervalCover
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassivePosition
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TubeAt
import Hilbert16.CleanRoom.WrittenSlot
/-! # The positions of a square system

The independent block precedes every scalar used in its
construction. The only solve is the final instruction, and
it uses the prescribed tuple of the accumulated slots.
Source: `05-elimination.tex:264–269,310–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k t d l q s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y J D : Endpoint source}
  {C : Segment Y J D} {c : Space l} {v : Space q}
  {fs : ∀ i : Fin s, PacketFormula (d + i.val + 1) (l + q) J.m J.k}
  {idx : Fin q → Fin (d + s + 1)}

variable (hc : C.changes[t]? = some (.block d c v fs idx))
include hc

theorem block_length : C.boundary (t + 1) = C.boundary t + 1 + s + 1 := by
  rw [C.boundary_succ hc]
  simp only [Change.instructions, Replacement.system, List.length_cons, List.length_append,
    List.length_ofFn, List.length_nil]
  omega

theorem block_first : D.instructions[C.boundary t]? = some (.passive v) := by
  have length := block_length hc
  rw [C.instruction_inside hc le_rfl (by omega), Nat.sub_self]
  rfl

theorem block_last :
    D.instructions[C.boundary t + 1 + s]? = some (.solve c v idx) := by
  have length := block_length hc
  rw [C.instruction_inside hc (by omega) (by omega),
    show C.boundary t + 1 + s - C.boundary t = s + 1 by omega, Change.instructions,
    Replacement.system, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

theorem block_store_index (i : Fin s) :
    D.instructions[C.boundary t + 1 + i.val]? = some (.absorb (fs i)) := by
  have length := block_length hc
  rw [C.instruction_inside hc (by omega) (by omega),
    show C.boundary t + 1 + i.val - C.boundary t = i.val + 1 by omega, Change.instructions,
    Replacement.system, List.getElem?_cons_succ, List.getElem?_append_left (by simpa using i.isLt),
    List.getElem?_ofFn, dite_eq_left i.isLt]

theorem block_store_positions :
    ∀ i < s, ∃ p ∈ C.interval (C.structuralIndex t),
      D.positions (C.boundary t + 1 + i) 1 = [p] ∧ p.before = D.atStep (C.boundary t + 1 + i) ∧
      p.before.path.length = C.boundary t + 1 + i ∧
      ∃ f : p.before.Expression, p.instruction = .absorb f := by
  intro i hi
  obtain ⟨p, one, step, before, length⟩ := Endpoint.positions_one (block_store_index hc ⟨i, hi⟩)
  have size := block_length hc
  have mem : p ∈ C.inside t := by
    refine List.mem_iff_getElem?.mpr ⟨i + 1, ?_⟩
    have read := (D.positions_get (C.boundary t + 1 + i) (by decide : 0 < 1)).symm
    rw [one, Nat.add_zero] at read
    rw [inside, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      show C.boundary t + (i + 1) = C.boundary t + 1 + i by omega]
    exact read
  have inList := C.inside_interval (List.getElem?_eq_some_iff.mp hc).choose mem
  have wrote : p.instruction.writesSlot = some (d + i + 1) := by rw [step]; rfl
  obtain ⟨_, _, f, eq, _⟩ := D.write_at_position p (interval_path inList).1 _ wrote
  exact ⟨p, inList, one, before, length, f, eq⟩

#print axioms block_length
#print axioms block_first
#print axioms block_last
#print axioms block_store_index
#print axioms block_store_positions

end Hilbert16.CleanRoom.Segment
