import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CompletedRetestedReference
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionChangeList
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
/-! # The grouped active suffix of an exact retest

The matching ancestor gives the starting boundary of the replay.
The paired instructions in its suffix recover the actual grouped
changes, including earlier promotion records when the insertion
adds only free inputs. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:233–269,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}

/-- The suffix after the matching ancestor has the actual paired
instruction receipts at every position. -/
theorem chronological.lifted_suffix (chron : p.chronological s) (B : Segment X I E)
    (boundary : J.path.length + E.path.length = K.path.length + I.path.length) :
    List.Forall₂ (LiftedInstruction source (K.n-E.n) K.m K.k)
      (B.changes.flatMap Change.instructions) (K.instructions.drop J.path.length) := by
  obtain ⟨_,_,skip,bound,selected,steps⟩ := chron
  have receipts : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨q,t,stage,ins,step,_,_⟩
    exact ⟨q,t,stage,ins,step⟩
  have len : K.path.length = E.path.length + skip := by
    have eq := steps.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ K.path.length
    · omega
    · have hskip : skip = 1 := by omega
      have first := selected hskip
      have lt := (List.getElem?_eq_some_iff.mp first).1
      simp [Endpoint.instructions] at lt
      omega
  have atSuffix := List.forall₂_drop I.path.length (receipts.lifted_instructions bound selected rfl rfl rfl)
  have atStart : I.path.length + skip = J.path.length := by omega
  rw [← B.expands,show I.path.length = I.instructions.length from (List.length_map _).symm,List.drop_left] at atSuffix
  rw [List.drop_drop] at atSuffix
  have position : skip + I.instructions.length = J.path.length := by
    simpa only [Endpoint.instructions,List.length_map,Nat.add_comm] using atStart
  rwa [position] at atSuffix

/-- A free insertion into a completed active block has a genuine
new grouped list on the same suffix, without changing its record
classification. -/
theorem chronological.free_insertion_suffix (chron : p.chronological s) (B : Segment X I E)
    (h : J.Earlier K)
    (boundary : J.path.length + E.path.length = K.path.length + I.path.length) (ordinary : K.n = E.n) :
    ∃ changes : List (Change K.m K.k),
      J.instructions ++ changes.flatMap Change.instructions = K.instructions ∧
      List.Forall₂ (FreeRetestedChange source) B.changes changes := by
  have matched := chron.lifted_suffix B boundary
  rw [ordinary,Nat.sub_self] at matched
  obtain ⟨changes,eq,read⟩ := Change.replay_free_insertion_list B.changes _ matched
  refine ⟨changes,?_,read⟩
  rw [eq,← h.instructions_eq,List.take_append_drop]

#print axioms chronological.lifted_suffix
#print axioms chronological.free_insertion_suffix

end Hilbert16.CleanRoom.Retention
