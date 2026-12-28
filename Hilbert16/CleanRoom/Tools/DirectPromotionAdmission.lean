import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectPromotedLayout
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StructuralArity
/-! # Admission of the direct promotion after a regular prefix

Before the promotion every added passive ordinary input and every
added free input has an independent position through the prefix.
The unique residual is traced to its added position in the actual
initial chart. The final change is regular and unrestricted.
Source: `05-elimination.tex:84–118,137–146,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W J K E : Endpoint source}

private theorem retained_free_val {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g) (i : Fin a) :
    (f i).val = (g (Fin.cast ha i)).val := by
  subst a'
  subst b'
  rw [eq_of_heq same]
  rfl

namespace Segment

/-- The extra ordinary block and free positions are carried through
all the preceding structural shapes. -/
theorem added_trace_of_passive (C : Segment X J K) (p : Retention W K)
    (same : X.k = W.k) (pass : p.Passive) (ins : p.sameInsertion C.retention)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) :
    ∀ j ∉ range p.position, ∃ i ∉ range C.retention.position,
      Change.preserves C.changes (InputPlace.ofIndex i) (InputPlace.ofIndex j) := by
  intro j outside
  induction j using Fin.addCases with
  | left j =>
    have early := (pass.ordinary_not_range j).mp ((Retention.position_ordinary_not_range j).mp outside)
    have short : j.val < J.n-X.n := by rwa [ins.2.2.2]
    let i : Fin J.n := ⟨j.val,short.trans_le (Nat.sub_le _ _)⟩
    refine ⟨Fin.castAdd J.k i,(Retention.position_ordinary_not_range i).mpr
      ((ins.2.2.1.ordinary_not_range i).mpr short),?_⟩
    rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left]
    exact Change.preserves_of_each _ _ (keep _ short)
  | right j =>
    let i := Fin.cast C.sameFree.symm j
    have no : j ∉ range p.free := (Retention.position_free_not_range j).mp outside
    have extra : i ∉ range C.retention.free := by
      rintro ⟨v,hv⟩
      have eq := retained_free_val same C.sameFree ins.2.1 v
      apply no
      refine ⟨Fin.cast same v,Fin.ext ?_⟩
      rw [← eq,hv]
      rfl
    refine ⟨Fin.natAdd J.n i,(Retention.position_free_not_range i).mpr extra,?_⟩
    rw [InputPlace.ofIndex_right,InputPlace.ofIndex_right]
    change Change.preserves C.changes (.free j.val) (.free j.val)
    exact Change.structural_preserves_free _ structural j.val

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sole promotion following a nonempty structural prefix is
admissible: the regular log width and the actual added-coordinate
trace are the tests at its nonzero structural index. -/
theorem direct_promotion_valid (C : Segment X J K) (S : Segment K K E)
    (p : Retention W K) (same : X.k = W.k) (pass : p.Passive) (ins : p.sameInsertion C.retention)
    (structural : ∀ c ∈ C.changes, c.Structural) (active : 0 < C.shape.length)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (l : ℕ) (dim : K.n = l+1) (c : Space l) (q : Promotion l K.m K.k)
    (steps : S.changes = [.promotion (K.d+1) c q none])
    (residual : Fin.cast (by rw [dim]) q.directSlot ∉ range p.position) :
    ∀ j v, (C.extend S).changes[j]? = some v → (C.extend S).validChange j v := by
  rcases K with ⟨Tag,M,K,N,D,G,b,Y,B,H⟩
  change N = l+1 at dim
  subst N
  let Q := C.extend S
  let u := Change.promotion (D+1) c q none
  have trace := C.added_trace_of_passive p same pass ins structural keep q.directSlot residual
  let w : StageWidth H.endpoint := q.width
  have reg : w.Regular H.endpoint := Width.regular_of_log _ w (Or.inr ⟨_,_,rfl⟩)
  have tested : u.tailTest H.endpoint (fun ξ => ∃ j ∉ range C.retention.position,
      Change.preserves C.changes (InputPlace.ofIndex j) (InputPlace.ofIndex ξ)) :=
    ⟨trivial,w,q.directSlot,Fin.castAdd K (Fin.last l),HEq.rfl,HEq.rfl,HEq.rfl,reg,trace⟩
  obtain ⟨before,length,atj,idx,stage,last,_,_⟩ := Segment.next_change (S := S) C steps
  intro j v hv
  by_cases earlier : j < C.changes.length
  · exact Segment.extend_valid_prefix C S (fun a z hz => C.validChange_of_structural _ _
      (structural z (List.mem_of_getElem? hz))) j earlier v hv
  have bound := (List.getElem?_eq_some_iff.mp hv).choose
  change Q.changes.length = C.changes.length+1 at length
  rw [length] at bound
  obtain rfl : j = C.changes.length := by omega
  have eq : v = Change.cast C.sameFlag.symm C.sameFree.symm u := by
    rw [atj] at hv
    exact (Option.some.inj hv).symm
  subst v
  apply Q.valid_of_tailTest _ _ (by rw [idx]; exact active.ne')
  apply (Change.tailTest_cast _ _ _ _ _).mpr
  refine Change.tailTest_transfer stage.symm u tested ?_
  intro ξ hξ
  unfold Segment.traces
  rw [before,InputPlace.ofIndex_transfer stage.symm ξ]
  exact hξ

end Segment

#print axioms Segment.added_trace_of_passive
#print axioms Segment.direct_promotion_valid

end Hilbert16.CleanRoom
