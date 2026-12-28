import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialStoreIndex
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.QuietPreludeCompose
import Hilbert16.CleanRoom.Tools.SingleThicknessActive
/-! # One thickness after the common reading room

Selection, a product cut and scalar stores are permitted between
the fixed active boundary and the first pending thickness. The
actual width is read at the latter stage, while the retained active
list ends at the original boundary. Subsequent nonstructural cuts
do not alter the pending shape. Source: `05-elimination.tex:653–659,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open private width_exponents_heq floor_power_eq from Hilbert16.CleanRoom.Tools.SingleThicknessActive

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K U E : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common room is allowed before the thickness, and
any final selection or restriction of its room retains the same
pending boundary and width. -/
theorem single_thickness_keeps_active_after_room (B : Segment X X W) (plain : B.Plain)
    (C : Segment X J K) (S : Segment K K U) (T : Segment U U E)
    (length : C.changes.length = B.changes.length) (quiet : S.shape = []) (prelude : S.QuietPrelude 0 S.changes.length)
    (g : Retention W K) (sub : ℕ → ℕ) (start : g.Starts sub) (ins : g.sameInsertion C.retention)
    (names : ∀ j : Fin (X.d+1),
      (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (C.retention.slot j).val)
    (w : StageWidth J) (v : StageWidth U) (l : ℕ) (dim : U.n = l+1) (c : Space l)
    (floor : ThicknessFloor (U.d+1) l U.m U.k) (same : HEq v floor.width)
    (exponent : HEq w.exponent v.exponent)
    (tail : List (Change U.m U.k)) (steps : T.changes = .thickness c 0 floor :: tail)
    (quietTail : tail.filterMap Change.shape = [])
    (read : EqOn (v.current U) (w.current J ∘ (C.extend S).atStart) U.field.core.realDomain)
    (ratio : Tendsto (fun a => U.anchors.point a (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last l))) /
      v.current U (U.anchors.point a) ^ floor.power) atTop (𝓝 0)) :
    let C' := C.extend S
    let Q := C'.extend T
    KeepsActive B [.thickness] C.retention C.clock w Q ∧ PendingFloor Q w B.changes.length := by
  let C' := C.extend S
  let Q := C'.extend T
  have stageK : Q.stage C.changes.length = K := by
    rw [Segment.extend_stage C' T (by simp [C',Segment.extend_changes])]
    exact (C.extend_stage S le_rfl).trans C.stage_last
  have stageU : Q.stage C'.changes.length = U := (C'.extend_stage T le_rfl).trans C'.stage_last
  obtain ⟨floor',cast,eq⟩ := Change.cast_thickness C'.sameFlag.symm C'.sameFree.symm c (0 : Space 1) floor
  let middle := S.changes.map (Change.cast C.sameFlag.symm C.sameFree.symm)
  let after := tail.map (Change.cast C'.sameFlag.symm C'.sameFree.symm)
  have prefixList : C'.changes = C.changes ++ middle := rfl
  have middleQuiet : middle.filterMap Change.shape = [] := Change.filterMap_cast_empty C.sameFlag.symm C.sameFree.symm quiet
  have afterQuiet : after.filterMap Change.shape = [] := Change.filterMap_cast_empty C'.sameFlag.symm C'.sameFree.symm quietTail
  have list : Q.changes = C'.changes ++ .thickness c 0 floor' :: after := by
    rw [Segment.extend_changes,steps,List.map_cons,cast]
  have get : Q.changes[C'.changes.length]? = some (.thickness c 0 floor') := by
    rw [list,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have le : C.changes.length ≤ C'.changes.length := by rw [prefixList,List.length_append]; omega
  have firstIndex : Q.structuralIndex C.changes.length = C.shape.length := by
    rw [Segment.structuralIndex,list,prefixList,List.append_assoc,List.take_append_of_le_length le_rfl,List.take_length]
    rfl
  have thickIndex : Q.structuralIndex C'.changes.length = C.shape.length := by
    rw [Segment.structuralIndex,list,List.take_append_of_le_length le_rfl,List.take_length,prefixList,List.filterMap_append,middleQuiet,List.append_nil]
    rfl
  have wf := ThicknessFloor.width_heq C'.sameFlag.symm C'.sameFree.symm eq
  have exponent' : floor'.width.exponent = w.exponent := by
    have e₁ := width_exponents_heq rfl dim rfl rfl same
    have e₂ := width_exponents_heq rfl rfl C'.sameFlag.symm C'.sameFree.symm wf
    exact eq_of_heq ((exponent.trans (e₁.trans e₂)).symm)
  have power : floor'.power = floor.power := (floor_power_eq C'.sameFlag.symm C'.sameFree.symm eq).symm
  have pendingAt {j : ℕ} (hj : j ≤ C'.changes.length)
      (hs : Q.structuralIndex j = Q.structuralIndex C'.changes.length) : PendingFloor Q w j := by
    right
    refine ⟨C'.changes.length,U.d+1,l,c,0,floor',hj,hs.symm,get,?_⟩
    have witness (Z : Endpoint source) (equal : Z = U) :
        ∃ (h : J.Earlier Z) (v' : StageWidth Z), HEq v' floor'.width ∧
          EqOn (v'.current Z) (w.current J ∘ J.inputAt Z h) Z.field.core.realDomain ∧
          (0 : Space 1) = 0 ∧ ∃ dim' : Z.n = l+1,
            Tendsto (fun a => Z.anchors.point a (Fin.castAdd Z.k (Fin.cast dim'.symm (Fin.last l))) /
              v'.current Z (Z.anchors.point a) ^ floor'.power) atTop (𝓝 0) := by
      subst Z
      exact ⟨C'.earlier,v,same.trans wf,read,rfl,dim,by rwa [power]⟩
    exact witness _ stageU
  refine ⟨?_,pendingAt (length ▸ le) ?_⟩
  swap
  · rw [← length,firstIndex,thickIndex]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [plain.2,Function.id_comp]; rfl
  · intro j; rw [plain.1]; rfl
  · intro j; rw [plain.1]; rfl
  · intro j; rw [plain.1]; rfl
  · intro j
    rw [plain.1]
    rfl
  · apply K.reached
    refine ⟨C.earlier,S.earlier.trans T.earlier,g,sub,start,ins.1.symm,ins.2.1.symm,names,?_,
      C'.changes.length,?_,?_,?_⟩
    · rw [← length,stageK]
    · rw [← length]
      exact (C.quiet_continuation S prelude).extend T
    · rw [list,List.drop_left,List.filterMap_cons,Change.shape,afterQuiet]
      exact List.Forall₂.cons exponent' List.Forall₂.nil
    · exact pendingAt le_rfl rfl

#print axioms single_thickness_keeps_active_after_room

end Hilbert16.CleanRoom.Segment
