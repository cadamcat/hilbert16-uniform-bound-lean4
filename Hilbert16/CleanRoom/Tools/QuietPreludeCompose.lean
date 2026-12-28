import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
/-! # The counted prelude in the full chronological calculation

The quiet steps at the end of the completed block occupy their
actual positions before the pending suffix. Appending later
coordinate replacements preserves those positions. Source:
`05-elimination.tex:653–659,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J K E : Endpoint source} {C : Segment X J K} {start finish : ℕ}

/-- The two indexed boundaries are actual stages of the same
history in their chronological order. -/
theorem QuietPrelude.earlier (h : C.QuietPrelude start finish) : (C.stage start).Earlier (C.stage finish) :=
  C.stage_mono h.1

/-- Later appended changes leave the counted prelude and its
actual chronological boundaries intact. -/
theorem QuietPrelude.extend (h : C.QuietPrelude start finish) (S : Segment K K E) :
    (C.extend S).QuietPrelude start finish := by
  refine ⟨h.1,?_,?_⟩
  · rw [Segment.extend_changes,List.length_append,List.length_map]
    exact h.2.1.trans (Nat.le_add_right _ _)
  · intro c hc
    have bound : start ≤ C.changes.length := h.1.trans h.2.1
    have span : finish-start ≤ (C.changes.drop start).length := by
      rw [List.length_drop]
      have := h.2.1
      omega
    rw [Segment.extend_changes,List.drop_append_of_le_length bound,List.take_append_of_le_length span] at hc
    exact h.2.2 c hc

/-- The entire actual quiet continuation after a fixed prefix is
its counted prelude in the composite history. -/
theorem quiet_continuation (C : Segment X J K) (S : Segment K K E)
    (h : S.QuietPrelude 0 S.changes.length) :
    (C.extend S).QuietPrelude C.changes.length (C.extend S).changes.length := by
  let Q := C.extend S
  have length : Q.changes.length=C.changes.length+S.changes.length := by
    rw [Segment.extend_changes,List.length_append,List.length_map]
  refine ⟨by rw [length]; omega,le_rfl,?_⟩
  intro c hc
  change c ∈ (Q.changes.drop C.changes.length).take (Q.changes.length-C.changes.length) at hc
  rw [length,Nat.add_sub_cancel_left,Segment.extend_changes,List.drop_left,← List.map_take,List.take_length] at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have quiet := h.2.2 d (by simpa using hd)
  have castQuiet {m₀ k₀ m₁ k₁ : ℕ} (hm : m₀=m₁) (hk : k₀=k₁) (d : Change m₀ k₀)
      (q : d.shape=none ∧ d≠.adjust) : (d.cast hm hk).shape=none ∧ d.cast hm hk≠.adjust := by
    subst m₁ k₁
    exact q
  exact castQuiet _ _ _ quiet

#print axioms QuietPrelude.earlier
#print axioms QuietPrelude.extend
#print axioms quiet_continuation

end Hilbert16.CleanRoom.Segment
