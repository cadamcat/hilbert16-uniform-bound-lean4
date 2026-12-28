import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftStart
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
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.Retest.PrefixSupport
/-! # The completed active boundary followed by one thickness

The regular prefix is kept with the same initial retention, clock,
and number of completed changes. The first pending change then
uses its actual transported width and the negligible transverse
ratio on that boundary. Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K E : Endpoint source}

private theorem width_exponents_heq {d d' n n' m m' k k' : ℕ}
    (hd : d = d') (hn : n = n') (hm : m = m') (hk : k = k')
    {v : Width d n m k} {w : Width d' n' m' k'} (eq : HEq v w) : HEq v.exponent w.exponent := by
  subst d' n' m' k'
  cases eq_of_heq eq
  rfl

private theorem floor_power_eq {d l m m' k k' : ℕ} (hm : m = m') (hk : k = k')
    {v : ThicknessFloor d l m k} {w : ThicknessFloor d l m' k'} (eq : HEq v w) : v.power = w.power := by
  subst m' k'
  cases eq_of_heq eq
  rfl

private theorem cast_select {m m' k k' : ℕ} (hm : m = m') (hk : k = k') :
    Change.cast hm hk (.select : Change m k) = .select := by
  subst m' k'
  rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The suffix with one pending thickness supplies the full active
boundary and the prescribed actual width comparison. -/
theorem single_thickness_keeps_active (B : Segment X X W) (plain : B.Plain)
    (C : Segment X J K) (S : Segment K K E)
    (length : C.changes.length = B.changes.length)
    (g : Retention W K) (sub : ℕ → ℕ) (start : g.Starts sub) (ins : g.sameInsertion C.retention)
    (names : ∀ j : Fin (X.d+1),
      (g.slot (Fin.castLE (Nat.succ_le_succ B.earlier.d_le) j)).val = (C.retention.slot j).val)
    (w : StageWidth J) (v : StageWidth K) (l : ℕ) (dim : K.n = l+1) (c : Space l)
    (floor : ThicknessFloor (K.d+1) l K.m K.k) (same : HEq v floor.width)
    (exponent : HEq w.exponent v.exponent)
    (steps : S.changes = [.thickness c 0 floor,.select])
    (read : EqOn (v.current K) (w.current J ∘ C.atStart) K.field.core.realDomain)
    (ratio : Tendsto (fun a => K.anchors.point a (Fin.castAdd K.k (Fin.cast dim.symm (Fin.last l))) /
      v.current K (K.anchors.point a) ^ floor.power) atTop (𝓝 0)) :
    let Q := C.extend S
    KeepsActive B [.thickness] C.retention C.clock w Q ∧ PendingFloor Q w B.changes.length := by
  let Q := C.extend S
  have stage : Q.stage C.changes.length = K := (C.extend_stage S le_rfl).trans C.stage_last
  obtain ⟨floor',cast,eq⟩ := Change.cast_thickness C.sameFlag.symm C.sameFree.symm c (0 : Space 1) floor
  have list : Q.changes = C.changes ++ [.thickness c 0 floor',.select] := by
    rw [Segment.extend_changes,steps,List.map_cons,cast,List.map_singleton,cast_select]
  have get : Q.changes[C.changes.length]? = some (.thickness c 0 floor') := by
    rw [list,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have wf := ThicknessFloor.width_heq C.sameFlag.symm C.sameFree.symm eq
  have exponent' : floor'.width.exponent = w.exponent := by
    have e₁ := width_exponents_heq rfl dim rfl rfl same
    have e₂ := width_exponents_heq rfl rfl C.sameFlag.symm C.sameFree.symm wf
    exact eq_of_heq ((exponent.trans (e₁.trans e₂)).symm)
  have power : floor'.power = floor.power := (floor_power_eq C.sameFlag.symm C.sameFree.symm eq).symm
  have pending : PendingFloor Q w B.changes.length := by
    right
    refine ⟨C.changes.length,K.d+1,l,c,0,floor',by omega,by rw [length],get,?_⟩
    have witness (U : Endpoint source) (equal : U = K) :
        ∃ (h : J.Earlier U) (v' : StageWidth U), HEq v' floor'.width ∧
          EqOn (v'.current U) (w.current J ∘ J.inputAt U h) U.field.core.realDomain ∧
          (0 : Space 1) = 0 ∧ ∃ dim' : U.n = l+1,
            Tendsto (fun a => U.anchors.point a (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l))) /
              v'.current U (U.anchors.point a) ^ floor'.power) atTop (𝓝 0) := by
      subst U
      exact ⟨C.earlier,v,same.trans wf,read,rfl,dim,by rwa [power]⟩
    exact witness _ stage
  refine ⟨?_,pending⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [plain.2,Function.id_comp]
    rfl
  · intro j
    rw [plain.1]
    rfl
  · intro j
    rw [plain.1]
    rfl
  · intro j
    rw [plain.1]
    rfl
  · intro j
    rw [plain.1]
    rfl
  · apply K.reached
    refine ⟨C.earlier,S.earlier,g,sub,start,ins.1.symm,ins.2.1.symm,names,?_,C.changes.length,?_,?_,by rwa [length]⟩
    · rw [← length,stage]
    · rw [← length]
      exact QuietPrelude.refl (by rw [list]; simp)
    · rw [list,List.drop_left]
      simp only [List.filterMap_cons,Change.shape,List.filterMap_nil]
      exact List.Forall₂.cons exponent' List.Forall₂.nil

#print axioms single_thickness_keeps_active

end Hilbert16.CleanRoom.Segment
