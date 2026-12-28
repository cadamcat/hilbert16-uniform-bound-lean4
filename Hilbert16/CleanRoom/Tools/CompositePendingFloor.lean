import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The initial pending thickness in the composite history

The active prefix is completed before the pending suffix begins.
The width at the first new change is the pullback of the width
chosen on the original realization. The local thickness's exact
opening and its negligible ratio persist at the same actual chart.
Source: `05-elimination.tex:636–659,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} (G : Segment X J K) (S : Segment Y K E)
  {w : StageWidth J} {v : StageWidth K}

set_option backward.isDefEq.respectTransparency false in
/-- The suffix's pending-floor test at its initial boundary is
exactly the composite test at the end of the completed block. -/
theorem PendingFloor.prepend (h : PendingFloor S v 0)
    (width : EqOn (v.current K) (w.current J ∘ G.atStart) K.field.core.realDomain) :
    PendingFloor (G.extend S.suffix) w G.changes.length := by
  let Q := G.extend S.suffix
  have tail : Q.changes.drop G.changes.length = S.changes.map (Change.cast G.sameFlag.symm G.sameFree.symm) := by
    rw [Segment.extend_changes,List.drop_left]
    rfl
  rcases h with empty | ⟨j,d,l,c,u,floor,_,zero,get,prior,widthHere,same,read,base,dim,ratio⟩
  · left
    rw [tail]
    exact Change.filterMap_cast_empty G.sameFlag.symm G.sameFree.symm (by simpa using empty)
  · have z : S.structuralIndex j=0 := by simpa [Segment.structuralIndex] using zero
    obtain ⟨floor',cast,eq⟩ := Change.cast_thickness G.sameFlag.symm G.sameFree.symm c u floor
    have entry : Q.changes[G.changes.length+j]?=some (.thickness c u floor') := by
      rw [G.extend_getElem?_tail S.suffix j]
      change (S.changes[j]?).map (Change.cast G.sameFlag.symm G.sameFree.symm) = _
      rw [get,Option.map_some,cast]
    have stage : Q.stage (G.changes.length+j)=S.stage j := G.extend_stage_tail S.suffix j
    have wf := ThicknessFloor.width_heq G.sameFlag.symm G.sameFree.symm eq
    have power : floor'.power=floor.power := by
      have H {m k m' k' : ℕ} (hm : m=m') (hk : k=k')
          (f : ThicknessFloor d l m k) (f' : ThicknessFloor d l m' k') (eq : HEq f f') : f.power=f'.power := by
        subst m' k'
        obtain rfl := eq_of_heq eq
        rfl
      exact (H G.sameFlag.symm G.sameFree.symm floor floor' eq).symm
    have readAt : EqOn (widthHere.current (S.stage j))
        (w.current J ∘ J.inputAt (S.stage j) (G.earlier.trans prior)) (S.stage j).field.core.realDomain := by
      intro x hx
      have old := read hx
      have base := width (prior.inside x hx)
      rw [Function.comp_apply,Endpoint.inputAt_trans G.earlier prior,Function.comp_apply]
      exact old.trans base
    have atStage (U : Endpoint source) (hu : U=S.stage j) :
        ∃ (h : J.Earlier U) (v' : StageWidth U), HEq v' floor'.width ∧
          EqOn (v'.current U) (w.current J ∘ J.inputAt U h) U.field.core.realDomain ∧
          u=0 ∧ ∃ dim' : U.n=l+1,
            Tendsto (fun a => U.anchors.point a (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l))) /
              v'.current U (U.anchors.point a)^floor'.power) atTop (𝓝 0) := by
      subst U
      exact ⟨G.earlier.trans prior,widthHere,same.trans wf,readAt,base,dim,by rwa [power]⟩
    right
    refine ⟨G.changes.length+j,d,l,c,u,floor',Nat.le_add_right _ _,?_,entry,atStage _ stage⟩
    have baseIndex := G.structuralIndex_extend_tail S.suffix 0
    simp only [Nat.add_zero] at baseIndex
    rw [G.structuralIndex_extend_tail S.suffix j,baseIndex]
    change G.shape.length+S.structuralIndex j=G.shape.length+S.structuralIndex 0
    rw [z]
    rfl

#print axioms PendingFloor.prepend

end Hilbert16.CleanRoom
