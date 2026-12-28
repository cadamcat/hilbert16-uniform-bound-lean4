import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InitialStoreIndex
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassivePair
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AllExogenousProfile
import Hilbert16.CleanRoom.Tools.ConcatenatedThickness
import Hilbert16.CleanRoom.Tools.DirectPromotionAdmission
import Hilbert16.CleanRoom.Tools.DirectPromotionCharges
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.SingleThicknessActiveRoom
import Hilbert16.Retest.PrefixSupport
/-! # The retained added positions after the one thickness

The regular prefix leaves the added ordinary block fixed. All
of its free variables remain independent. The thickness changes
only the last old ordinary coordinate, so every added position
is still exogenous throughout the complete calculation.
Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Change

variable {m k : ℕ}

/-- A structural ordinary change retains every free position. -/
theorem Structural.shape_keeps_free {q : Change m k} (h : q.Structural) {sh : Shape m k}
    (shape : q.shape = some sh) (a : ℕ) : sh.keeps (.free a) (.free a) := by
  cases q <;> simp only [Change.Structural,Change.shape,Option.some.injEq] at h shape
  all_goals subst_vars <;> first | contradiction | exact ⟨trivial,rfl⟩ | exact Or.inl ⟨a,rfl,rfl⟩

end Change

namespace Segment

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J K U E : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- A structural active prefix, a quiet reading suffix, and one
thickness retain the actual added-coordinate trace. -/
theorem single_thickness_positions (C : Segment X J K) (S : Segment K K U) (T : Segment U U E)
    (pass : C.retention.Passive) (structural : ∀ q ∈ C.changes, q.Structural)
    (active : 0 < C.shape.length)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (quiet : S.shape = []) (positive : 0 < X.n)
    (l : ℕ) (dim : J.n = l+1) (c : Space l)
    (floor : ThicknessFloor (U.d+1) l U.m U.k)
    (tail : List (Change U.m U.k)) (steps : T.changes = .thickness c 0 floor :: tail)
    (quietTail : tail.filterMap Change.shape = []) :
    let C' := C.extend S
    let Q := C'.extend T
    (∀ i ∉ range Q.retention.position, ∀ sh ∈ Q.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i)) ∧
      0 < Q.shape.length ∧ (∀ q ∈ Q.changes, (match q with | .promotion .. => false | _ => true) = true) := by
  let C' := C.extend S
  let Q := C'.extend T
  obtain ⟨floor',cast,eq⟩ := Change.cast_thickness C'.sameFlag.symm C'.sameFree.symm c (0 : Space 1) floor
  have list : Q.changes = C'.changes ++ .thickness c 0 floor' :: tail.map (Change.cast C'.sameFlag.symm C'.sameFree.symm) := by
    rw [Segment.extend_changes,steps,List.map_cons,cast]
  have shape : Q.shape = C.shape ++ [.thickness c 0 floor'.width.exponent floor'.power] := by
    rw [Segment.shape,list,List.filterMap_append,List.filterMap_cons,Change.shape,Change.filterMap_cast_empty _ _ quietTail]
    change C'.shape ++ _ = _
    rw [Segment.extend_shape_empty (S := S) C quiet]
  refine ⟨?_,?_,?_⟩
  · intro j outside sh mem
    change j ∉ range C.retention.position at outside
    rw [shape] at mem
    rcases List.mem_append.mp mem with old | new
    · induction j using Fin.addCases with
      | left j =>
        have early := (pass.ordinary_not_range j).mp ((Retention.position_ordinary_not_range j).mp outside)
        rw [InputPlace.ofIndex_left]
        exact keep j.val early sh old
      | right j =>
        rw [InputPlace.ofIndex_right]
        obtain ⟨q,hq,path⟩ := List.mem_filterMap.mp old
        exact (structural q hq).shape_keeps_free path j.val
    · obtain rfl := List.mem_singleton.mp new
      change (InputPlace.ofIndex j).retained l ∧ _
      refine ⟨?_,rfl⟩
      induction j using Fin.addCases with
      | left j =>
        have early := (pass.ordinary_not_range j).mp ((Retention.position_ordinary_not_range j).mp outside)
        rw [InputPlace.ofIndex_left,InputPlace.retained]
        omega
      | right j => simp [InputPlace.retained]
  · rw [shape,List.length_append]
    simp
  · intro q hq
    cases q <;> try rfl
    rename_i a d b p corr
    have mem : Shape.promotion b p ∈ Q.shape := List.mem_filterMap.mpr ⟨_,hq,rfl⟩
    rw [shape] at mem
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨q,hq,path⟩ := List.mem_filterMap.mp old
      have str := structural q hq
      cases q <;> simp_all [Change.shape,Change.Structural]
    · simp at new

#print axioms single_thickness_positions
#print axioms Change.Structural.shape_keeps_free

end Segment
end Hilbert16.CleanRoom
