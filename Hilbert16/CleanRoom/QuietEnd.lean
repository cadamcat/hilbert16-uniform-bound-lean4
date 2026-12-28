import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
/-! # The last structural boundary before replay

After the transverse substitution and its permutation there
are only selections, an adjustment and a restriction. No
scalar from those steps can contribute a further analytic site.
Source: `05-elimination.tex:233–245,254–269,383–400,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Z : Endpoint source}
  {V : Segment X I E} {W : Segment X I Z}

theorem Change.instructions_cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') (c : Change m k) :
    (c.cast hm hk).instructions = c.instructions := by
  subst m'
  subst k'
  rfl

namespace Segment

def quietEnd (V : Segment X I E) : Prop :=
  ∀ j c, V.changes[j]? = some c → V.shape.length ≤ V.structuralIndex j →
    ∀ q ∈ c.instructions, q.writesSlot = none

theorem quietEnd.of_last {xs ys : List (Change I.m I.k)} {c : Change I.m I.k}
    (split : V.changes = xs ++ c :: ys) (active : c.shape.isSome)
    (none : ∀ d ∈ ys, ∀ q ∈ d.instructions, q.writesSlot = Option.none) :
    V.quietEnd := by
  have item : V.changes[xs.length]? = some c := by
    rw [split, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have le := (List.getElem?_eq_some_iff.mp item).choose
  have size := (V.boundaries_mono le).2.trans_eq V.structuralIndex_last
  rw [V.structuralIndex_succ item active] at size
  intro j d read bound
  have before : xs.length < j := by
    by_contra! h
    have := (V.boundaries_mono h).2
    omega
  apply none
  rw [split, List.getElem?_append_right before.le] at read
  obtain ⟨t, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show j - xs.length ≠ 0 by omega)
  rw [eq, List.getElem?_cons_succ] at read
  exact List.mem_of_getElem? read

theorem quietEnd.extend (h : V.quietEnd) (S : Segment E E Z)
    (none : ∀ d ∈ S.changes, ∀ q ∈ d.instructions, q.writesSlot = Option.none) :
    (V.extend S).quietEnd := by
  intro j d read bound
  have size : V.shape.length ≤ (V.extend S).shape.length := by
    rw [shape, shape, V.extend_changes, List.filterMap_append, List.length_append]
    exact Nat.le_add_right _ _
  rw [V.extend_changes] at read
  rcases lt_or_ge j V.changes.length with lt | le
  · rw [List.getElem?_append_left lt] at read
    apply h j d read
    rw [structuralIndex, V.extend_changes, List.take_append_of_le_length lt.le] at bound
    exact size.trans bound
  rw [List.getElem?_append_right le] at read
  obtain ⟨d', mem, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? read)
  rw [Change.instructions_cast]
  exact none d' mem

theorem quietEnd.no_write (h : V.quietEnd)
    (sub : W.changes.take V.changes.length = V.changes) (i : ℕ)
    (q : Position source (Z.n + Z.k))
    (seen : q ∈ W.prefixInterval V.changes.length (V.shape.length + i)) :
    q.instruction.writesSlot = none := by
  obtain ⟨j, inRange, inside⟩ := List.mem_flatMap.mp seen
  obtain ⟨before, atIndex⟩ := List.mem_filter.mp inRange
  have lt := List.mem_range.mp before
  have item := List.getElem?_eq_getElem lt
  have read := congrArg (fun l => l[j]?) sub
  rw [List.getElem?_take_of_lt lt, item] at read
  have same := (V.structuralIndex_prefix sub lt.le).1
  have idx := beq_iff_eq.mp atIndex
  apply h j _ item (by omega)
  rw [← W.inside_instructions read]
  exact List.mem_map_of_mem inside

#print axioms quietEnd.of_last
#print axioms quietEnd.extend
#print axioms quietEnd.no_write

end Segment
end Hilbert16.CleanRoom
