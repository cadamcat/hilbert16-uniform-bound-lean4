import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # The initial pending thickness after a quiet terminal selection

A final selection and product restriction preserve the exact first
thickness chart and its ratio at its own anchors. They add no
structural operations to the prescribed list.
Source: `05-elimination.tex:636–659,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Z : Endpoint source} {V : Segment X I E} (S : Segment E E Z)
  {w : StageWidth I}

set_option backward.isDefEq.respectTransparency false in
/-- The selected terminal product retains the original initial
pending-floor witness at the same actual earlier boundary. -/
theorem PendingFloor.extend_quiet (h : PendingFloor V w 0) (quiet : S.shape=[]) :
    PendingFloor (V.extend S) w 0 := by
  let Q := V.extend S
  rcases h with empty | ⟨j,d,l,c,u,floor,_,idx,get,h,v,same,read,base,dim,ratio⟩
  · left
    simp only [List.drop_zero] at empty ⊢
    exact (V.extend_shape_empty (S := S) quiet).trans empty
  · have lt := (List.getElem?_eq_some_iff.mp get).choose
    have before : Q.stage j=V.stage j := V.extend_stage S lt.le
    have entry : Q.changes[j]?=some (.thickness c u floor) := by
      rw [V.extend_changes,List.getElem?_append_left lt]
      exact get
    have index : Q.structuralIndex j=V.structuralIndex j := by
      rw [Segment.structuralIndex,V.extend_changes,List.take_append_of_le_length lt.le]
      rfl
    have atStage (U : Endpoint source) (hu : U=V.stage j) :
        ∃ (h : I.Earlier U) (v' : StageWidth U), HEq v' floor.width ∧
          EqOn (v'.current U) (w.current I ∘ I.inputAt U h) U.field.core.realDomain ∧
          u=0 ∧ ∃ dim' : U.n=l+1,
            Tendsto (fun a => U.anchors.point a (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l))) /
              v'.current U (U.anchors.point a)^floor.power) atTop (𝓝 0) := by
      subst U
      exact ⟨h,v,same,read,base,dim,ratio⟩
    right
    refine ⟨j,d,l,c,u,floor,Nat.zero_le _,?_,entry,atStage _ before⟩
    rw [index,idx]
    rfl

#print axioms PendingFloor.extend_quiet

end Hilbert16.CleanRoom
