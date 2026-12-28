import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargePosition
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Locating each instruction in its structural interval

The last interval includes any stores after the last
replacement. Thus every later store that reads an earlier
slot is in one of the intervals of the comparison.
Source: `05-elimination.tex:48–58,254–269,310–332,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E) {q : Position source (E.n + E.k)}

theorem inside_interval {i : ℕ} (hi : i < C.changes.length) (mem : q ∈ C.inside i) :
    q ∈ C.interval (C.structuralIndex i) :=
  List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp⟩, mem⟩

theorem interval_cover (mem : q ∈ E.path)
    (later : I.instructions.length ≤ q.before.instructions.length) :
    ∃ a ≤ C.shape.length, q ∈ C.interval a := by
  obtain ⟨j, atj⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp atj).choose
  have start : C.boundary 0 ≤ j := by
    rw [show q.before.instructions.length = q.before.path.length from List.length_map _,
      E.ordered _ _ atj] at later
    simpa [boundary] using later
  have stop : j < C.boundary C.changes.length := by
    have eq := congrArg List.length C.expands
    rw [List.length_append] at eq
    rw [boundary, List.take_length, eq]
    simpa only [Endpoint.instructions, List.length_map] using lt
  have split : ∀ i ≤ C.changes.length, j < C.boundary i →
      ∃ l < i, C.boundary l ≤ j ∧ j < C.boundary (l + 1) := by
    intro i le
    induction i with
    | zero => intro bound; exact False.elim (start.not_gt bound)
    | succ i ih =>
      intro bound
      rcases lt_or_ge j (C.boundary i) with h | h
      · obtain ⟨l, hl, ok⟩ := ih (by omega) h
        exact ⟨l, by omega, ok⟩
      · exact ⟨i, Nat.lt_succ_self i, h, bound⟩
  obtain ⟨i, hi, lo, top⟩ := split _ le_rfl stop
  refine ⟨C.structuralIndex i, (C.boundaries_mono hi.le).2.trans_eq C.structuralIndex_last,
    C.inside_interval hi ?_⟩
  refine List.mem_iff_getElem?.mpr ⟨j - C.boundary i, ?_⟩
  rw [inside, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' lo]
  exact atj

#print axioms inside_interval
#print axioms interval_cover

end Hilbert16.CleanRoom.Segment
