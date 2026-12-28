import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The continuation part of a concatenated segment -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Changes with no admission test of their own: everything except a
thickness, a scaling and a promotion. -/
def Change.Structural {m k : ℕ} : Change m k → Prop
  | .thickness .. => False
  | .scaling .. => False
  | .promotion .. => False
  | _ => True

theorem Change.Structural.cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') {c : Change m k}
    (h : c.Structural) : (Change.cast hm hk c).Structural := by
  subst hm
  subst hk
  exact h

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Segment

variable {X I E E' : Endpoint source}

/-- A structural change is admissible at every position. -/
theorem validChange_of_structural (C : Segment X I E) (j : ℕ) (c : Change I.m I.k)
    (h : c.Structural) : C.validChange j c := by
  cases c
  all_goals first
    | exact True.intro
    | exact False.elim h

variable (V : Segment X I E) (S : Segment E E E')

theorem extend_boundary_tail (j : ℕ) :
    (V.extend S).boundary (V.changes.length + j) = S.boundary j := by
  have total := congrArg List.length V.expands
  simp only [List.length_append] at total
  have count : E.instructions.length = I.instructions.length +
      (V.changes.flatMap Change.instructions).length := total.symm
  unfold boundary
  rw [extend_changes, List.take_length_add_append, List.flatMap_append, List.length_append,
    ← List.map_take, Change.flatMap_cast]
  omega

/-- After the end of the first segment, the concatenation passes
through the stages of the continuation. -/
theorem extend_stage_tail (j : ℕ) :
    (V.extend S).stage (V.changes.length + j) = S.stage j := by
  unfold stage
  rw [extend_boundary_tail]

theorem extend_getElem?_tail (j : ℕ) :
    (V.extend S).changes[V.changes.length + j]? =
      (S.changes[j]?).map (Change.cast V.sameFlag.symm V.sameFree.symm) := by
  rw [extend_changes, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_map]

/-- A concatenation is admissible when its first segment is and its
continuation uses only structural changes.
Source: `05-elimination.tex:35–58,100–118,254–262`. -/
theorem extend_valid (valid : ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c)
    (structural : ∀ (j : ℕ) (c : Change E.m E.k), S.changes[j]? = some c → c.Structural) :
    ∀ (j : ℕ) (c : Change I.m I.k), (V.extend S).changes[j]? = some c →
      (V.extend S).validChange j c := by
  intro j c hc
  by_cases lt : j < V.changes.length
  · exact extend_valid_prefix V S valid j lt c hc
  · obtain ⟨i, rfl⟩ : ∃ i, j = V.changes.length + i := ⟨j - V.changes.length, by omega⟩
    rw [extend_getElem?_tail] at hc
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
    exact validChange_of_structural _ _ _ ((structural i c' hc').cast _ _)

end Segment

#print axioms Change.Structural.cast
#print axioms Segment.validChange_of_structural
#print axioms Segment.extend_boundary_tail
#print axioms Segment.extend_stage_tail
#print axioms Segment.extend_getElem?_tail
#print axioms Segment.extend_valid

end Hilbert16.CleanRoom
