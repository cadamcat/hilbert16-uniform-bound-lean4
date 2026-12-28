import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.ConsumedTraceLayout
import Hilbert16.CleanRoom.Tools.ConsumedTraceOrder
import Hilbert16.CleanRoom.Tools.StageCommonAlong
/-! # The same consumption assignment on the corresponding history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I I' E E' : Endpoint source} {B : Segment X I E} {C : Segment X I' E'}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual old record assignment gives exactly the same retained
input trace at every corresponding promotion. Thus its very same
promotion sites consume the same records on the new chart, independent
of any comparison of the calculated input maps outside the room. -/
theorem consumes_replay_traced (L : Layout B e r) (L' : Layout C e r) (old : L.consumes)
    (regular : L.Regular) {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.ComparedFieldsAt I' x t)
    (changes : HEq (C.changes.take B.changes.length) B.changes)
    (records : HEq L'.records L.records)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) : L'.consumes := by
  obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := ref
  have list := eq_of_heq changes
  have recordEq := eq_of_heq records
  obtain ⟨indices,assigned⟩ := old
  have assign (a : Fin r) : ∃ (l d : ℕ) (c : Space l) (p : Promotion l I.m I.k)
      (v : Option (PacketFormula d (l+1) I.m I.k))
      (ξ : Fin ((B.stage (indices a).val).n+(B.stage (indices a).val).k)),
        B.changes[(indices a).val]? = some (.promotion d c p v) ∧ HEq ξ p.directSlot ∧
        ∀ x ∈ (B.stage (indices a).val).field.core.realDomain,
          I.inputAt (B.stage (indices a).val) (B.earlier_stage _) x (L.records a) = x ξ := by
    obtain ⟨l,d,c,p,v,h,ξ,read,direct,values⟩ := assigned a
    exact ⟨l,d,c,p,v,ξ,read,direct,values⟩
  have trace (a : Fin r) : ∃ other : Fin r, B.ConsumedTrace (indices a).val (L.records other) := by
    obtain ⟨l,d,c,p,v,ξ,read,direct,values⟩ := assign a
    obtain ⟨other,ξ',_,tr,_⟩ := L.traced_record read (regular.2.2.1 _ _ read)
    exact ⟨other,tr⟩
  choose q traces using trace
  have inj : Function.Injective q := by
    intro a b eq
    by_contra distinct
    have different : (indices a).val ≠ (indices b).val := fun he => distinct (indices.injective (Fin.ext he))
    rcases lt_or_gt_of_ne different with h | h
    · exact (Segment.ConsumedTrace.distinct (traces a) (traces b) h) (congrArg L.records eq)
    · exact (Segment.ConsumedTrace.distinct (traces b) (traces a) h) (congrArg L.records eq.symm)
  have unique := L.consumption_trace_order indices assign q inj traces
  have trace' (a : Fin r) : B.ConsumedTrace (indices a).val (L.records a) := by
    simpa only [unique,id_eq] using traces a
  have size : B.changes.length ≤ C.changes.length := by
    have len := congrArg List.length list
    rw [List.length_take] at len
    omega
  let indices' : Fin r ↪ Fin C.changes.length :=
    ⟨fun a => Fin.castLE size (indices a), (Fin.castLE_injective size).comp indices.injective⟩
  refine ⟨indices',?_⟩
  intro a
  let j := (indices a).val
  obtain ⟨l,d,b,p,v,read,trace⟩ := trace' a
  have read' : C.changes[j]? = some (.promotion d b p v) := by
    have eq := congrArg (fun l : List (Change I.m I.k) => l[j]?) list
    have step := (List.getElem?_take_of_lt (indices a).isLt : (C.changes.take B.changes.length)[j]? = C.changes[j]?)
    exact step.symm.trans (eq.trans read)
  obtain ⟨_,w,ξ,z,eq,slot,transverse,reg,additional,_,_,_⟩ := valid j _ read'
  have dim := (C.promotion_origin read').1
  have free := (C.earlier_stage j).oldFree.choose
  have direct : InputPlace.ofIndex ξ = InputPlace.residual p.residual := by
    have placeEq {N K : ℕ} (ξ : Fin (N+K)) (sz : N=l+1) (fr : K=I.k) (h : HEq ξ p.directSlot) :
        InputPlace.ofIndex ξ = InputPlace.residual p.residual := by
      subst N K
      obtain rfl := eq_of_heq h
      unfold Promotion.directSlot
      cases p.residual <;> simp [InputPlace.residual]
    exact placeEq ξ dim free.symm slot
  have priorList : C.changes.take j = B.changes.take j := by
    have eq := congrArg (List.take j) list
    rwa [List.take_take,Nat.min_eq_left (indices a).isLt.le] at eq
  have kept : Change.preserves (C.changes.take j) (InputPlace.ofIndex (L'.records a)) (InputPlace.ofIndex ξ) := by
    rw [priorList,recordEq,direct]
    exact trace
  refine ⟨l,d,b,p,v,C.earlier_stage j,ξ,read',slot,?_⟩
  intro x hx
  exact (C.atBoundary j).read_retained kept x

#print axioms consumes_replay_traced

end Hilbert16.CleanRoom.Layout
