import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.QuietPreludeCompose
/-! # The completed boundary under a terminal selection

The pending floor and the realized completed block are read at their
original stages when a later choice aligns the last hits.
Source: `05-elimination.tex:636–659,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J E Z : Endpoint source} {B : Segment X I V} {C : Segment X J E}
  {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
  {plan : List (PendingStep I.m I.k)}

private theorem drop_shapes_extend_quiet (S : Segment E E Z) (quiet : S.shape = [])
    {j : ℕ} (bound : j ≤ C.changes.length) :
    ((C.extend S).changes.drop j).filterMap Change.shape =
      (C.changes.drop j).filterMap Change.shape := by
  rw [C.extend_changes,List.drop_append_of_le_length bound,List.filterMap_append,
    Change.filterMap_cast_empty C.sameFlag.symm C.sameFree.symm quiet,List.append_nil]

private theorem extended_structuralIndex (S : Segment E E Z) {j : ℕ}
    (bound : j ≤ C.changes.length) : (C.extend S).structuralIndex j = C.structuralIndex j := by
  unfold Segment.structuralIndex
  rw [C.extend_changes,List.take_append_of_le_length bound]

set_option backward.isDefEq.respectTransparency false in
/-- The selected suffix keeps the original pending floor at the
actual boundary of the completed block. -/
theorem PendingFloor.extend_quiet_from (S : Segment E E Z) (quiet : S.shape = []) {start : ℕ}
    (bound : start ≤ C.changes.length) (h : PendingFloor C w start) :
    PendingFloor (C.extend S) w start := by
  rcases h with empty | ⟨j,d,l,c,u,floor,early,index,get,h,v,same,read,base,dim,ratio⟩
  · exact Or.inl ((drop_shapes_extend_quiet S quiet bound).trans empty)
  · have lt := (List.getElem?_eq_some_iff.mp get).choose
    have entry : (C.extend S).changes[j]? = some (.thickness c u floor) := by
      rw [C.extend_changes,List.getElem?_append_left lt]
      exact get
    have structural : (C.extend S).structuralIndex j = (C.extend S).structuralIndex start :=
      (extended_structuralIndex S lt.le).trans (index.trans (extended_structuralIndex S bound).symm)
    have atStage (U : Endpoint source) (hu : U = C.stage j) :
        ∃ (h : J.Earlier U) (v' : StageWidth U), HEq v' floor.width ∧
          EqOn (v'.current U) (w.current J ∘ J.inputAt U h) U.field.core.realDomain ∧
          u = 0 ∧ ∃ dim' : U.n = l+1,
            Tendsto (fun a => U.anchors.point a (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l))) /
              v'.current U (U.anchors.point a)^floor.power) atTop (𝓝 0) := by
      subst U
      exact ⟨h,v,same,read,base,dim,ratio⟩
    exact Or.inr ⟨j,d,l,c,u,floor,early,structural,entry,atStage _ (C.extend_stage S lt.le)⟩

set_option backward.isDefEq.respectTransparency false in
/-- A terminal selection extends the endpoint beyond the completed
retained block without changing that block or its pending shapes. -/
theorem KeepsActive.extend_quiet_suffix (S : Segment E E Z) (quiet : S.shape = [])
    (keep : KeepsActive B plan p s w C) : KeepsActive B plan p s w (C.extend S) := by
  obtain ⟨clock,node,free,ordinary,slots,realized⟩ := keep
  refine ⟨clock,node,free,ordinary,slots,?_⟩
  apply Reached.elim realized
  intro K witness
  obtain ⟨before,after,g,sub,starts,gn,gf,names,stage,finish,prelude,permitted,floor⟩ := witness
  have early := prelude.1.trans prelude.2.1
  have prelude' := prelude.extend S
  have permitted' := (drop_shapes_extend_quiet S quiet prelude.2.1).symm ▸ permitted
  have stage' := stage.trans (C.extend_stage S early).symm
  exact K.reached _ ⟨before,after.trans S.earlier,g,sub,starts,gn,gf,names,stage',finish,prelude',
    permitted', floor.extend_quiet_from S quiet prelude.2.1⟩

#print axioms PendingFloor.extend_quiet_from
#print axioms KeepsActive.extend_quiet_suffix

end Hilbert16.CleanRoom
