import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # The initial instructions of a stage

The input maps in a longer calculation use the same positions and
instructions. Any two ordered positions within the list are ancestors
in that order.
Source: `05-elimination.tex:254–262,319–332,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}

theorem Earlier.instructions_eq (h : U.Earlier E) :
    E.instructions.take U.path.length = U.instructions := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simp [instructions]
  apply List.ext_getElem?
  intro i
  by_cases lt : i < p.before.path.length
  · obtain ⟨q, hq⟩ : ∃ q, p.before.path[i]? = some q := ⟨_, List.getElem?_eq_getElem lt⟩
    have mem := E.composed p hp q (List.mem_of_getElem? hq)
    have pos := E.before_instruction mem
    have len : q.before.instructions.length = i := by
      rw [instructions, List.length_map, p.before.ordered i q hq]
    change E.instructions[q.before.instructions.length]? = some q.instruction at pos
    rw [len] at pos
    rw [List.getElem?_take_of_lt lt, pos]
    simp [instructions, hq]
  · have len : p.before.instructions.length ≤ i := by simpa [instructions] using le_of_not_gt lt
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none len]

theorem atStep_path_length (E : Endpoint source) {i : ℕ} (hi : i ≤ E.path.length) :
    (E.atStep i).path.length = i := by
  rcases hi.lt_or_eq with lt | rfl
  · obtain ⟨p, hp⟩ : ∃ p, E.path[i]? = some p := ⟨_, List.getElem?_eq_getElem lt⟩
    rw [atStep, hp]
    exact E.ordered i p hp
  · rw [atStep_length]

theorem atStep_instructions (E : Endpoint source) {i : ℕ} (hi : i ≤ E.path.length) :
    (E.atStep i).instructions = E.instructions.take i := by
  have eq := (E.atStep_earlier i).instructions_eq
  rw [E.atStep_path_length hi] at eq
  exact eq.symm

theorem atStep_mono (E : Endpoint source) {i j : ℕ} (h : i ≤ j) (hj : j ≤ E.path.length) :
    (E.atStep i).Earlier (E.atStep j) := by
  have eq := (E.atStep_earlier j).atStep_le
    (show i ≤ (E.atStep j).path.length by rwa [E.atStep_path_length hj])
  rw [eq]
  exact (E.atStep j).atStep_earlier i

theorem Earlier.atStep_after (h : U.Earlier E) {i : ℕ} (le : U.instructions.length ≤ i)
    (hi : i ≤ E.path.length) : U.Earlier (E.atStep i) := by
  rw [instructions, List.length_map] at le
  have prior := E.atStep_mono le hi
  rwa [h.atStep_length] at prior

#print axioms Earlier.instructions_eq
#print axioms atStep_instructions
#print axioms atStep_mono
#print axioms Earlier.atStep_after

end Hilbert16.CleanRoom.Endpoint
