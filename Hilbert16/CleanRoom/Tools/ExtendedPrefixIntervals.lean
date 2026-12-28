import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
/-! # The structural intervals of an extended calculation

All earlier positions retain their instruction and the chart where
it was evaluated. Their maps and clocks are composed with the actual
continuation, leaving the equation and analytic argument germs
unchanged. Source: `05-elimination.tex:408–423,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I E Z X : Endpoint source}

namespace Endpoint.Earlier

/-- Compose a position with an actual continuation. -/
def extendPosition (h : E.Earlier Z) (p : Position source (E.n+E.k)) :
    Position source (Z.n+Z.k) :=
  ⟨p.before,p.instruction,p.input ∘ E.inputAt Z h,p.index ∘ E.indexAt Z h⟩

theorem positions_extend (h : E.Earlier Z) (a l : ℕ) (le : a+l ≤ E.path.length) :
    Z.positions a l = (E.positions a l).map h.extendPosition := by
  have slice : (Z.path.drop a).take l = ((Z.path.take E.path.length).drop a).take l := by
    rw [List.drop_take,List.take_take,Nat.min_eq_left (show l ≤ E.path.length-a by omega)]
  unfold Endpoint.positions
  rw [slice,h.path_take_eq,← List.map_drop,← List.map_take]
  rfl

end Endpoint.Earlier

namespace Segment

variable (C : Segment X I E) (S : Segment E E Z)

/-- Internal positions of an earlier change are evaluated at the
same intermediate charts, with the remaining suffix composed. -/
theorem inside_extend_prefix {j : ℕ} (hj : j < C.changes.length) :
    (C.extend S).inside j = (C.inside j).map S.earlier.extendPosition := by
  have prev := C.extend_boundary S hj.le
  have next := C.extend_boundary S (Nat.succ_le_of_lt hj)
  change Z.positions ((C.extend S).boundary j)
    ((C.extend S).boundary (j+1)-(C.extend S).boundary j) = _
  rw [prev,next]
  apply S.earlier.positions_extend
  have mono := (C.boundaries_mono (Nat.le_succ j)).1
  have endLe := C.boundary_le (j+1)
  change C.boundary j + (C.boundary (j+1)-C.boundary j) ≤ E.path.length
  rw [Nat.add_sub_of_le mono]
  exact endLe

/-- The structural prefix up through any earlier change retains its
entire list of regular equation and analytic argument positions. -/
theorem prefixInterval_extend_prefix {t : ℕ} (ht : t ≤ C.changes.length) (a : ℕ) :
    (C.extend S).prefixInterval t a = (C.prefixInterval t a).map S.earlier.extendPosition := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have index : (C.extend S).structuralIndex t = C.structuralIndex t := by
      unfold structuralIndex
      rw [C.extend_changes,List.take_append_of_le_length (Nat.le_of_succ_le ht)]
    rw [prefixInterval_succ,prefixInterval_succ,ih (Nat.le_of_succ_le ht),index,List.map_append]
    by_cases eq : C.structuralIndex t=a
    · simp [eq,C.inside_extend_prefix S (Nat.lt_of_succ_le ht)]
    · simp [eq]

end Segment

#print axioms Endpoint.Earlier.positions_extend
#print axioms Segment.inside_extend_prefix
#print axioms Segment.prefixInterval_extend_prefix

end Hilbert16.CleanRoom
