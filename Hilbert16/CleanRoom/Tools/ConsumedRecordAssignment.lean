import Mathlib.Data.List.FinRange
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ConsumedTraceUniqueness
import Hilbert16.Retest.PrefixSupport
/-! # The recorded input of each actual promotion

The local validity of every promotion traces its residual to an
initial added slot. An exogenous slot survives the entire list,
and a consumed slot cannot have a trace to a later promotion.
The promotion count of a regular layout consequently gives a
bijection of these consumed positions with its record list.
Source: `05-elimination.tex:84–117,636–649,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Change

/-- The actual promotion positions of the list. -/
private def isPromotion {m k : ℕ} : Change m k → Bool
  | .promotion .. => true
  | _ => false

open Classical in
theorem card_promotion_positions {m k : ℕ} (cs : List (Change m k)) :
    Fintype.card {i : Fin cs.length // cs[i].isPromotion = true} = (cs.filter isPromotion).length := by
  rw [Fintype.card_subtype,← List.toFinset_finRange,List.Nodup.card_eq_countP (List.nodup_finRange _),
    List.countP_eq_length_filter]
  have equal : ((List.finRange cs.length).map cs.get).filter isPromotion = cs.filter isPromotion := by
    rw [List.map_get_finRange]
  rw [← equal,List.filter_map,List.length_map]
  apply congrArg List.length
  apply congrArg (fun test => (List.finRange cs.length).filter test)
  funext i
  change decide (cs[i].isPromotion=true) = cs[i].isPromotion
  cases cs[i].isPromotion <;> rfl

end Change

namespace Layout

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} (L : Layout C e r)

/-- A record is traced to the particular consumed residual of the
actual promotion at this boundary. -/
def consumedAt (i : Fin C.changes.length) (j : Fin r) : Prop :=
  ∃ (l d : ℕ) (u : Space l) (p : Promotion l I.m I.k)
    (v : Option (PacketFormula d (l+1) I.m I.k)) (ξ : Fin ((C.stage i).n+(C.stage i).k)),
    C.changes[i.val]?=some (.promotion d u p v) ∧ HEq ξ p.directSlot ∧
    InputPlace.ofIndex ξ = InputPlace.residual p.residual ∧
    Change.preserves (C.changes.take i.val) (InputPlace.ofIndex (L.records j)) (InputPlace.ofIndex ξ)

private theorem index_of_residual {l N K M K₀ : ℕ} {p : Promotion l M K₀}
    {j : Fin (N+K)} (same : K₀=K) (slot : HEq j p.directSlot) :
    InputPlace.ofIndex j=InputPlace.residual p.residual := by
  have dim : N+K=l+1+K₀ := by
    have card := Fintype.card_congr (Equiv.cast (type_eq_of_heq slot))
    simpa only [Fintype.card_fin] using card
  subst K
  obtain rfl : N=l+1 := Nat.add_right_cancel dim
  obtain rfl := eq_of_heq slot
  cases h : p.residual <;> simp [Promotion.directSlot,h,InputPlace.residual]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every actual valid promotion consumes a record of the layout. -/
theorem promotion_has_record (reg : L.Regular) (i : Fin C.changes.length)
    (promotion : C.changes[i].isPromotion=true) : ∃ j, L.consumedAt i j := by
  obtain ⟨l,d,u,p,v,get⟩ : ∃ (l d : ℕ) (u : Space l) (p : Promotion l I.m I.k)
      (v : Option (PacketFormula d (l+1) I.m I.k)), C.changes[i.val]?=some (.promotion d u p v) := by
    have read := List.getElem?_eq_getElem i.isLt
    generalize h : C.changes[i] = c at promotion
    cases c <;> try cases promotion
    exact ⟨_,_,_,_,_,read.trans (congrArg some h)⟩
  obtain ⟨_,_,ξ,z,_,slot,_,_,_,pos,out,trace⟩ := reg.2.2.1 i.val _ get
  have eq := index_of_residual (C.atBoundary i.val).sameFree slot
  rcases (L.added pos).mpr out with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact ⟨j,l,d,u,p,v,ξ,get,slot,eq,by rwa [hj]⟩
  · exfalso
    have kept := L.passive j
    have early : Change.preserves (C.changes.take i.val) (InputPlace.ofIndex (L.exogenous j))
        (InputPlace.residual p.residual) := by rwa [hj,← eq]
    exact Change.no_trace_after_promotion get i.isLt early (by rwa [List.take_length])

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Validity and regularity assign every record to a distinct
actual promotion at which its original input is read. -/
theorem consumes_of_regular (reg : L.Regular) : L.consumes := by
  classical
  let P := {i : Fin C.changes.length // C.changes[i].isPromotion=true}
  have member : ∀ i : P, ∃ j, L.consumedAt i.val j := fun i => L.promotion_has_record reg i.val i.property
  choose f read using member
  have injective : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    have impossible {i j : P} (same : f i=f j) (lt : i.val.val<j.val.val) : False := by
      obtain ⟨l,d,u,p,v,ξ,get,slot,pos,early⟩ := read i
      obtain ⟨l',d',u',p',v',ξ',get',slot',pos',later⟩ := read j
      rw [pos] at early
      rw [← same] at later
      exact Change.no_trace_after_promotion get lt early later
    apply Fin.ext
    rcases lt_trichotomy i.val.val j.val.val with h | h | h
    · exact (impossible eq h).elim
    · exact h
    · exact (impossible eq.symm h).elim
  have size : Fintype.card P=Fintype.card (Fin r) := by
    rw [Fintype.card_fin,show Fintype.card P=(C.changes.filter Change.isPromotion).length from Change.card_promotion_positions _]
    rw [reg.2.2.2.1]
    apply congrArg List.length
    apply congrArg (fun test => C.changes.filter test)
    funext c
    cases c <;> rfl
  let f' := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨injective,size⟩)
  let ix : Fin r ↪ Fin C.changes.length := f'.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨ix,?_⟩
  intro j
  let i := f'.symm j
  have selected : f i=j := f'.apply_symm_apply j
  obtain ⟨l,d,u,p,v,ξ,get,slot,_,trace⟩ := read i
  have idx : ix j=i.val := rfl
  rw [selected] at trace
  have value : ∀ x, I.inputAt (C.stage i.val.val) (C.earlier_stage i.val.val) x (L.records j) = x ξ :=
    fun x => (C.atBoundary i.val.val).read_retained trace x
  rw [idx]
  exact ⟨l,d,u,p,v,C.earlier_stage _,ξ,get,slot,fun x _ => value x⟩

#print axioms promotion_has_record
#print axioms consumes_of_regular

end Layout
end Hilbert16.CleanRoom
