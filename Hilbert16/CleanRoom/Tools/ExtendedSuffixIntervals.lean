import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ExtendedPrefixIntervals
/-! # The structural intervals of a concatenated family

The structural index of the continuation is shifted by the number
of earlier coordinate replacements. Its actual sites and equation
tuples are read at that shifted index, including any preceding scalar
stores in the common boundary interval.
Source: `05-elimination.tex:408–423,649–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I E Z X : Endpoint source}

namespace Change

theorem shape_length_cast {m k m' k' : ℕ} (hm : m=m') (hk : k=k') (cs : List (Change m k)) :
    ((cs.map (Change.cast hm hk)).filterMap Change.shape).length = (cs.filterMap Change.shape).length := by
  subst m' k'
  rw [show Change.cast (rfl : m=m) (rfl : k=k) = id from funext fun _ => rfl,List.map_id]

end Change

namespace Segment

variable (C : Segment X I E) (S : Segment E E Z)

/-- Each structural position in the continuation uses the same
relative index as before, offset by the completed initial block. -/
theorem structuralIndex_extend_tail (j : ℕ) :
    (C.extend S).structuralIndex (C.changes.length+j) = C.shape.length + S.structuralIndex j := by
  unfold structuralIndex
  rw [C.extend_changes,List.take_length_add_append,List.filterMap_append,List.length_append,
    ← List.map_take,Change.shape_length_cast]
  rfl

theorem inside_extend_tail (j : ℕ) :
    (C.extend S).inside (C.changes.length+j) = S.inside j := by
  unfold Segment.inside
  rw [C.extend_boundary_tail S j,show C.changes.length + j + 1 = C.changes.length+(j+1) by omega,
    C.extend_boundary_tail S (j+1)]

/-- Concatenation preserves the earlier positions and appends the
continuation's sites at the shifted structural interval. -/
theorem prefixInterval_extend_tail (t a : ℕ) :
    (C.extend S).prefixInterval (C.changes.length+t) a =
      (C.interval a).map S.earlier.extendPosition ++
        if C.shape.length ≤ a then S.prefixInterval t (a-C.shape.length) else [] := by
  induction t with
  | zero =>
    rw [Nat.add_zero,C.prefixInterval_extend_prefix S le_rfl, C.prefixInterval_full]
    simp [prefixInterval]
  | succ t ih =>
    rw [show C.changes.length + (t+1) = C.changes.length+t+1 by omega,
      prefixInterval_succ,ih,C.structuralIndex_extend_tail,C.inside_extend_tail]
    by_cases large : C.shape.length ≤ a
    · have eq : C.shape.length + S.structuralIndex t = a ↔ S.structuralIndex t = a-C.shape.length := by omega
      simp only [large,if_pos,prefixInterval_succ,eq,List.append_assoc]
    · have neq : C.shape.length + S.structuralIndex t ≠ a := by omega
      simp [large,neq]

theorem interval_extend (a : ℕ) :
    (C.extend S).interval a =
      (C.interval a).map S.earlier.extendPosition ++
        if C.shape.length ≤ a then S.interval (a-C.shape.length) else [] := by
  have length : (C.extend S).changes.length = C.changes.length + S.changes.length := by
    rw [C.extend_changes,List.length_append,List.length_map]
  rw [← prefixInterval_full,length,C.prefixInterval_extend_tail,S.prefixInterval_full]

/-- The selected equation tuple list is the literal concatenated
list at the common structural boundary. -/
theorem equations_extend (a : ℕ) :
    (C.extend S).equations a = C.equations a ++
      if C.shape.length ≤ a then S.equations (a-C.shape.length) else [] := by
  unfold equations
  rw [C.interval_extend,List.filterMap_append,List.filterMap_map]
  change ((C.interval a).filterMap Position.equationTuple) ++ _ = _
  split <;> rfl

theorem sites_extend (a : ℕ) :
    (C.extend S).sites a = C.sites a ++
      if C.shape.length ≤ a then S.sites (a-C.shape.length) else [] := by
  unfold sites
  rw [C.interval_extend,List.flatMap_append,List.flatMap_map]
  change ((C.interval a).flatMap Position.sites) ++ _ = _
  split <;> rfl

end Segment

#print axioms Segment.structuralIndex_extend_tail
#print axioms Segment.inside_extend_tail
#print axioms Segment.interval_extend
#print axioms Segment.equations_extend
#print axioms Segment.sites_extend

end Hilbert16.CleanRoom
