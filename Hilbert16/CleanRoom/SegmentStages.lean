import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The stages of a concatenated segment -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

theorem atStep_length (X : Endpoint source) : X.atStep X.path.length = X := by
  simp [atStep]

theorem Earlier.atStep_length {E Z : Endpoint source} (h : E.Earlier Z) :
    Z.atStep E.path.length = E := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simp [atStep]
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    simp [atStep, Z.ordered i p hi, hi]

/-- A later stage of the same calculation has the same prefix before
each earlier instruction. Source: `05-elimination.tex:256–262,653–673`. -/
theorem Earlier.atStep_lt {E Z : Endpoint source} (h : E.Earlier Z) {k : ℕ}
    (hk : k < E.path.length) : Z.atStep k = E.atStep k := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · rfl
  obtain ⟨q, hq⟩ : ∃ q, p.before.path[k]? = some q := ⟨_, List.getElem?_eq_getElem hk⟩
  have mem : q ∈ p.before.path := List.mem_of_getElem? hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (Z.composed p hp q mem)
  have same : i = k := (Z.ordered i _ hi).symm.trans (p.before.ordered k q hq)
  subst same
  simp only [atStep, hi, hq, Option.map_some, Option.getD_some]

theorem Earlier.atStep_le {E Z : Endpoint source} (h : E.Earlier Z) {k : ℕ}
    (hk : k ≤ E.path.length) : Z.atStep k = E.atStep k := by
  rcases hk.lt_or_eq with lt | rfl
  · exact h.atStep_lt lt
  · rw [h.atStep_length, E.atStep_length]

end Endpoint

namespace Segment

variable {X I E E' : Endpoint source} (V : Segment X I E) (S : Segment E E E')

theorem boundary_le (j : ℕ) : V.boundary j ≤ E.path.length := by
  have total := congrArg List.length V.expands
  have split := congrArg (fun l => (l.flatMap Change.instructions).length)
    (List.take_append_drop j V.changes)
  simp only [List.flatMap_append, List.length_append] at total split
  have count : E.instructions.length = E.path.length := List.length_map _
  unfold boundary
  omega

theorem extend_boundary {j : ℕ} (hj : j ≤ V.changes.length) :
    (V.extend S).boundary j = V.boundary j := by
  unfold boundary
  rw [extend_changes, List.take_append_of_le_length hj]

/-- Up to the end of the first segment, the concatenation passes
through the same stages. -/
theorem extend_stage {j : ℕ} (hj : j ≤ V.changes.length) :
    (V.extend S).stage j = V.stage j := by
  unfold stage
  rw [extend_boundary V S hj]
  exact S.earlier.atStep_le (V.boundary_le j)

theorem extend_getElem? {j : ℕ} (hj : j < V.changes.length) :
    (V.extend S).changes[j]? = V.changes[j]? := by
  rw [extend_changes, List.getElem?_append_left hj]

theorem extend_validChange {j : ℕ} (hj : j ≤ V.changes.length) (c : Change I.m I.k) :
    (V.extend S).validChange j c ↔ V.validChange j c := by
  have h := extend_stage V S hj
  have first : (V.extend S).structuralIndex j = V.structuralIndex j := by
    unfold structuralIndex
    rw [extend_changes, List.take_append_of_le_length hj]
  unfold validChange
  rw [h, first, extend_changes, List.take_append_of_le_length hj]
  all_goals exact Iff.rfl

/-- Every admissible change of the first segment remains admissible
in the concatenation. Source: `05-elimination.tex:35–58,100–118`. -/
theorem extend_valid_prefix (valid : ∀ j c, V.changes[j]? = some c → V.validChange j c) :
    ∀ j < V.changes.length, ∀ c, (V.extend S).changes[j]? = some c →
      (V.extend S).validChange j c := by
  intro j hj c hc
  rw [extend_getElem? V S hj] at hc
  exact (extend_validChange V S hj.le c).mpr (valid j c hc)

end Segment

#print axioms Endpoint.Earlier.atStep_le
#print axioms Segment.extend_stage
#print axioms Segment.extend_validChange
#print axioms Segment.extend_valid_prefix

end Hilbert16.CleanRoom
