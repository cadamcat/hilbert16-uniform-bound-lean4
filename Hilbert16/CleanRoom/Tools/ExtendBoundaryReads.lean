import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundaryReads
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # Bounded readings at the boundaries of a continued segment

A bounded reading depends only on the stage and on the map from its chart to the
start. An added ordinary input which the first segment keeps as a coordinate is
a bounded reading at every boundary of the continuation at which that coordinate
is one. An added ordinary input which the first segment stores after keeping it
is a bounded reading at every boundary of the concatenation.
Source: `05-elimination.tex:35–58,84–98,334–352,413–418,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Segment

variable {X Y I K E Z Z' : Endpoint source}

/-- A bounded reading depends only on the stage and on the start. -/
theorem boundedOutput_stage_congr (h : Z = Z') (B : Segment X I Z) (B' : Segment Y I Z')
    (i : Fin (I.n + I.k)) : B.boundedOutput i ↔ B'.boundedOutput i := by
  subst h
  exact Iff.rfl

/-- The suffix of a segment reads its start at each boundary as the segment does. -/
theorem suffix_atBoundary_boundedOutput (S : Segment Y K E) (j : ℕ) (i : Fin (K.n + K.k)) :
    (S.suffix.atBoundary j).boundedOutput i ↔ (S.atBoundary j).boundedOutput i :=
  Iff.rfl

/-- An added ordinary input which the prefix keeps, at any place, is a bounded
reading at the boundary. -/
theorem boundary_read_of_preserved (Q : Segment X I E) (j : ℕ) (i : Fin I.n) {v : InputPlace}
    (keep : Change.preserves (Q.changes.take j) (.ordinary i.val) v) :
    (Q.atBoundary j).boundedOutput (Fin.castAdd I.k i) := by
  obtain ⟨z, rfl⟩ := Shape.follows_keeps_ordinary _ keep
  obtain ⟨_, _, through⟩ := (Q.atBoundary j).retained_changes
  have valid : z < (Q.stage j).n :=
    (through _ _ (Change.preserves.instructions (cs := (Q.atBoundary j).changes) keep) i.isLt).1
  exact Q.boundary_read_of_kept j i ⟨z, valid⟩ keep

/-- An added ordinary input which the first segment keeps as a coordinate is
read by the concatenation as that coordinate is read by the continuation. -/
theorem extend_boundedOutput_of_kept (G : Segment X I K) (S : Segment K K Z) (i : Fin I.n) (z : Fin K.n)
    (keep : Change.preserves G.changes (.ordinary i.val) (.ordinary z.val))
    (read : S.boundedOutput (Fin.castAdd K.k z)) :
    (G.extend S).boundedOutput (Fin.castAdd I.k i) := by
  obtain ⟨f, wf, kind, val⟩ := read
  refine ⟨f, wf, kind, fun x hx => ?_⟩
  rw [extend_atStart, Function.comp_apply]
  have keep' : Change.preserves G.changes (InputPlace.ofIndex (Fin.castAdd I.k i))
      (InputPlace.ofIndex (Fin.castAdd K.k z)) := by
    rw [InputPlace.ofIndex_left, InputPlace.ofIndex_left]
    exact keep
  rw [G.read_retained keep' (S.atStart x)]
  exact val x hx

/-- The prefixes of a concatenation up to the end of the first segment are those
of the first segment. -/
theorem extend_take_head (G : Segment X I K) (S : Segment K K E) {j : ℕ} (hj : j ≤ G.changes.length) :
    (G.extend S).changes.take j = G.changes.take j := by
  rw [extend_changes, List.take_append_of_le_length hj]

/-- A path kept through a list is kept through each of its prefixes, to some place. -/
theorem preserves_take {m' k' : ℕ} (cs : List (Change m' k')) (j : ℕ) {u v : InputPlace}
    (keep : Change.preserves cs u v) : ∃ w, Change.preserves (cs.take j) u w := by
  unfold Change.preserves at keep
  rw [← List.take_append_drop j cs, List.filterMap_append, follows_append] at keep
  obtain ⟨w, hw, -⟩ := keep
  exact ⟨w, hw⟩

/-- An added ordinary input which the first segment keeps as a coordinate that
the continuation reads boundedly at each of its boundaries is a bounded reading
at every boundary of the concatenation. -/
theorem extend_boundary_read_of_kept (G : Segment X I K) (S : Segment K K E) (i : Fin I.n) (z : Fin K.n)
    (keep : Change.preserves G.changes (.ordinary i.val) (.ordinary z.val))
    (read : ∀ j ≤ S.changes.length, (S.atBoundary j).boundedOutput (Fin.castAdd K.k z)) :
    ∀ j ≤ (G.extend S).changes.length, ((G.extend S).atBoundary j).boundedOutput (Fin.castAdd I.k i) := by
  intro j hj
  by_cases head : j ≤ G.changes.length
  · obtain ⟨w, hw⟩ := preserves_take G.changes j keep
    apply (G.extend S).boundary_read_of_preserved j i (v := w)
    rw [extend_take_head G S head]
    exact hw
  · obtain ⟨j', rfl⟩ : ∃ j', j = G.changes.length + j' := ⟨j - G.changes.length, by omega⟩
    have hj' : j' ≤ S.changes.length := by
      rw [extend_changes, List.length_append, List.length_map] at hj
      omega
    apply (boundedOutput_stage_congr (G.extend_stage_tail S j') _ (G.extend (S.atBoundary j')) _).mpr
    exact G.extend_boundedOutput_of_kept (S.atBoundary j') i z keep (read j' hj')

/-- An added ordinary input which the first segment stores after keeping it is a
bounded reading at every boundary of the concatenation. -/
theorem extend_boundary_read_of_stored (G : Segment X I K) (S : Segment K K E) {t d l : ℕ} {z : Fin l}
    (lt : t < G.changes.length) (i : Fin I.n)
    (changeAt : G.changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)))
    (keep : Change.preserves (G.changes.take t) (.ordinary i.val) (.ordinary z.val)) :
    ∀ j ≤ (G.extend S).changes.length, ((G.extend S).atBoundary j).boundedOutput (Fin.castAdd I.k i) := by
  intro j _
  by_cases early : j ≤ t
  · obtain ⟨w, hw⟩ := preserves_take (G.changes.take t) j keep
    apply (G.extend S).boundary_read_of_preserved j i (v := w)
    rw [extend_take_head G S (by omega)]
    rw [List.take_take, Nat.min_eq_left early] at hw
    exact hw
  · have changeAt' : (G.extend S).changes[t]? = some (.store (.ordinary z : PacketFormula d l I.m I.k)) := by
      rw [extend_getElem? G S lt]
      exact changeAt
    have keep' : Change.preserves ((G.extend S).changes.take t) (.ordinary i.val) (.ordinary z.val) := by
      rw [extend_take_head G S lt.le]
      exact keep
    exact (G.extend S).boundary_read_of_stored (by omega) i changeAt' keep'

end Segment

#print axioms Segment.boundedOutput_stage_congr
#print axioms Segment.suffix_atBoundary_boundedOutput
#print axioms Segment.boundary_read_of_preserved
#print axioms Segment.extend_boundedOutput_of_kept
#print axioms Segment.extend_take_head
#print axioms Segment.preserves_take
#print axioms Segment.extend_boundary_read_of_kept
#print axioms Segment.extend_boundary_read_of_stored

end Hilbert16.CleanRoom
