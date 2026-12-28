import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedMatchedSegment
import Hilbert16.CleanRoom.Tools.CompletedReferenceConsumes
import Hilbert16.CleanRoom.Tools.CompletedReferenceLayout
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.Retest.PrefixSupport
/-! # The completed reference in a committed terminal active block -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source}

/-- An operation whose actual new reference must additionally pay a
center scale or the direct first residual chain is distinguished by
its own structural position. -/
def ReferenceIndependent (B : Segment X I E) (j : ℕ) (c : Change I.m I.k) : Prop :=
  match c with
  | .scaling .. => False
  | .promotion .. => B.structuralIndex j ≠ 0
  | _ => True

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a terminal committed block with a final retest correction,
the matched completed-reference replay preserves its entire committed
layout and plan when the changes require no new center-scale or
initial-chain test. In particular every recorded residual is consumed
at the same position of the literal new instruction list. -/
theorem completed_committed_leaf_after_adjustment (B : Segment X I E) (i : Fin (X.d+1))
    (plan : List (PendingStep I.m I.k)) (committed : B.committed i plan [])
    (chron : B.retention.chronological B.clock)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ B.retention.sameInsertion g)
    (last : I.instructions[I.path.length-1]? = some .adjust)
    (calculus : Packages.FormulaPacketClosure source)
    (independent : ∀ j c, B.changes[j]? = some c → B.ReferenceIndependent j c) :
    ∃ (I' E' : Endpoint source) (C : Segment X I' E') (plan' : List (PendingStep I'.m I'.k)) (t : ℕ → ℕ),
      StrictMono t ∧ C.committed i plan' [] ∧ HEq plan' plan ∧ C.Hits ∧
      C.index = B.index ∘ t ∧ HEq C.changes B.changes ∧ HEq C.retention.position B.retention.position ∧
      I'.AnchorsKept E' C.earlier := by
  obtain ⟨r,L,regular,consumes,planRead⟩ := committed
  have added : References B L.records := by
    intro j
    rw [← L.added j]
    constructor
    · exact Or.inl
    · rintro (record | extra)
      · exact record
      · obtain ⟨l,_⟩ := extra
        exact Fin.elim0 l
  obtain ⟨I',E',C,s,t,refs',hs,ht,ref,Ch,clock,index,changes,input,map,position,free,_,_,last',kept,stages⟩ :=
    B.completed_reference_after_adjustment regular.1 chron primitive last calculus L.records added
  obtain ⟨BI,HI,rfl,oldFree,readI,clockI⟩ := ref
  have ref : I.FieldsAt HI.endpoint (B.atStart ∘ E.anchors.point ∘ s) (I.indexAt E B.earlier ∘ s) :=
    ⟨BI,HI,rfl,oldFree,readI,clockI⟩
  have list := eq_of_heq changes
  have valid (j : ℕ) (c : Change HI.endpoint.m HI.endpoint.k) (hc : C.changes[j]? = some c) : C.validChange j c := by
    have read : B.changes[j]? = some c := by rwa [list] at hc
    have before := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨y,u,stage,_,_,_⟩ := stages j before.le
    have more : C.ReferenceAdmission j c := by
      have noTest := independent j c read
      cases c <;> try exact True.intro
      case scaling => exact False.elim noTest
      case promotion =>
        intro w ξ z eqWidth eqξ eqz reg atFirst
        apply False.elim
        apply noTest
        unfold structuralIndex at atFirst ⊢
        rwa [list] at atFirst
    exact validChange_on_completed_fields (B := B) (C := C) j (regular.2.2.1 j c read)
      HEq.rfl calculus ref changes position stage more
  obtain ⟨L',perm,records,exogenous,_,_,_,good⟩ :=
    L.completed_replay regular calculus (s ∘ t) (hs.comp ht) ref last' Ch index input map changes position free
  have consumed := L.consumes_replay L' consumes ref last' changes records (fun j hj => stages j hj.le)
  exact ⟨HI.endpoint,E',C,plan,s ∘ t,hs.comp ht,⟨r,L',good valid,consumed,planRead⟩,
    HEq.rfl,Ch,index,changes,position,kept⟩

#print axioms completed_committed_leaf_after_adjustment

end Hilbert16.CleanRoom.Segment
