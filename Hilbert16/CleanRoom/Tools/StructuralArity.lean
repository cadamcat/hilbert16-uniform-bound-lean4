import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
/-! # Ordinary arity along a full-dimensional prefix

A structural list never increases the completed ordinary arity.
A zero-section restriction decreases it strictly. When the initial
and final arities agree, every completed boundary has the original
arity and no restriction can occur. Source: `05-elimination.tex:43–58,84–98`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k : ℕ}

/-- Every completed structural shape has nonincreasing ordinary arity. -/
theorem Shape.fits.le {s : Shape m k} {a b : ℕ} (h : s.fits a b) : b ≤ a := by
  cases s <;> simp only [Shape.fits] at h <;> omega

/-- No zero-section restriction is possible when the ordinary arity
of a whole list is unchanged. -/
theorem Follows.shape_no_restriction {ss : List (Shape m k)} {a b : ℕ}
    (h : Follows Shape.fits ss a b) : b ≤ a ∧ (a = b → ∀ l, Shape.restrict l ∉ ss) := by
  induction ss generalizing a with
  | nil =>
    change a = b at h
    subst b
    simp
  | cons s ss ih =>
    obtain ⟨mid,head,tail⟩ := h
    obtain ⟨le,remaining⟩ := ih tail
    have bound := head.le
    refine ⟨le.trans bound,?_⟩
    intro equal l mem
    rcases List.mem_cons.mp mem with rfl | later
    · change a = l+1 ∧ mid = l at head
      omega
    · exact remaining (by omega) l later

variable {T : Type} {n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

namespace Segment

/-- In particular, a dimension-preserving segment has no restriction. -/
theorem noRestriction_of_ordinaryCount (C : Segment X I E) (dim : I.n = E.n) : C.noRestriction := by
  have arity := Change.fits_list C.changes C.retained_changes.2.1
  have none := (arity.shape_no_restriction).2 dim
  intro l mem
  exact none l (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)

/-- Every boundary of a segment of unchanged ordinary arity has
that same arity. -/
theorem boundary_ordinaryCount (C : Segment X I E) (dim : I.n = E.n) (j : ℕ) :
    (C.stage j).n = I.n := by
  have startFit := Change.fits_list (C.atBoundary j).changes (C.atBoundary j).retained_changes.2.1
  have le := startFit.shape_no_restriction |>.1
  have tail : Follows Instruction.fits (E.instructions.drop (C.stage j).instructions.length)
      (C.stage j).n E.n := (E.retained_suffixes _ (C.stage_earlier j)).2.1
  have take : Follows Shape.fits (C.changes.drop j |>.filterMap Change.shape) (C.stage j).n E.n := by
    have split : E.instructions = (C.stage j).instructions ++ (C.changes.drop j).flatMap Change.instructions := by
      rw [← (C.atBoundary j).expands]
      change E.instructions = (I.instructions ++ (C.changes.take j).flatMap Change.instructions) ++
        (C.changes.drop j).flatMap Change.instructions
      rw [List.append_assoc,← List.flatMap_append,List.take_append_drop]
      exact C.expands.symm
    rw [split,List.drop_left] at tail
    exact Change.fits_list _ tail
  have low := take.shape_no_restriction |>.1
  omega

#print axioms noRestriction_of_ordinaryCount
#print axioms boundary_ordinaryCount

end Segment
end Hilbert16.CleanRoom
