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
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The recorded promotions of a concatenated active calculation

The records already consumed in the completed prefix keep their
promotion positions. The remaining records are read through the
preserved independent positions of the prefix and consumed at the
shifted promotion positions of the lifted suffix. Source:
`05-elimination.tex:636–673,970–982,985–1016`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e e₀ e₁ r₀ r₁ : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I K E : Endpoint source} {C : Segment X I K} {S : Segment Y K E}
  {P₀ : Layout C e₀ r₀} {P₁ : Layout S e₁ r₁} {L : Layout (C.extend S.suffix) e (r₀+r₁)}

private theorem Change.promotion_cast_with_slot {m k m' k' l d : ℕ} (hm : m=m') (hk : k=k')
    (b : Space l) (p : Promotion l m k) (v : Option (PacketFormula d (l+1) m k)) :
    ∃ (q : Promotion l m' k') (u : Option (PacketFormula d (l+1) m' k')),
      Change.cast hm hk (.promotion d b p v) = .promotion d b q u ∧ HEq p.directSlot q.directSlot := by
  subst m'; subst k'
  exact ⟨p,v,rfl,HEq.rfl⟩

private theorem transfer_record_read {U V : Endpoint source} (same : U=V) (h : I.Earlier V)
    (l : Fin (I.n+I.k)) (ξ : Fin (V.n+V.k))
    (read : ∀ x ∈ V.field.core.realDomain, I.inputAt V h x l = x ξ) :
    ∃ (g : I.Earlier U) (ξ' : Fin (U.n+U.k)), HEq ξ' ξ ∧
      ∀ x ∈ U.field.core.realDomain, I.inputAt U g x l = x ξ' := by
  subst U
  exact ⟨h,ξ,HEq.rfl,read⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full layout records each promotion at its actual position
in the concatenated chronology. -/
theorem consumes_extend (first : P₀.consumes) (second : P₁.consumes)
    (old : ∀ i, L.records (Fin.castAdd r₁ i) = P₀.records i)
    (trace : ∀ i, Change.preserves C.changes (InputPlace.ofIndex (L.records (Fin.natAdd r₀ i)))
      (InputPlace.ofIndex (P₁.records i))) : L.consumes := by
  obtain ⟨left,hleft⟩ := first
  obtain ⟨right,hright⟩ := second
  let Q := C.extend S.suffix
  have length : Q.changes.length = C.changes.length + S.changes.length := by
    simp only [Q,Segment.extend_changes,List.length_append,List.length_map,Segment.suffix]
  let ix : Fin (r₀+r₁) ↪ Fin Q.changes.length :=
    { toFun := fun i => Fin.cast length.symm (Fin.addCases (fun j => Fin.castAdd S.changes.length (left j))
        (fun j => Fin.natAdd C.changes.length (right j)) i)
      inj' := by
        intro i j eq
        have eq' := congrArg Fin.val eq
        induction i using Fin.addCases with
        | left i =>
          induction j using Fin.addCases with
          | left j =>
            simp only [Fin.addCases_left,Fin.val_cast,Fin.val_castAdd] at eq'
            exact congrArg (Fin.castAdd r₁) (left.injective (Fin.ext eq'))
          | right j =>
            simp only [Fin.addCases_left,Fin.addCases_right,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd] at eq'
            exfalso
            have := (left i).isLt
            omega
        | right i =>
          induction j using Fin.addCases with
          | left j =>
            simp only [Fin.addCases_left,Fin.addCases_right,Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd] at eq'
            exfalso
            have := (left j).isLt
            omega
          | right j =>
            simp only [Fin.addCases_right,Fin.val_cast,Fin.val_natAdd] at eq'
            exact congrArg (Fin.natAdd r₀) (right.injective (Fin.ext (Nat.add_left_cancel eq'))) }
  refine ⟨ix,?_⟩
  intro j
  induction j using Fin.addCases with
  | left i =>
    obtain ⟨l,d,b,p,v,early,ξ,change,pos,read⟩ := hleft i
    have tick : (ix (Fin.castAdd r₁ i)).val = (left i).val := by simp [ix]
    have stage : Q.stage (ix (Fin.castAdd r₁ i)).val = C.stage (left i).val := by
      rw [tick,C.extend_stage S.suffix (left i).isLt.le]
    have changed : Q.changes[(ix (Fin.castAdd r₁ i)).val]? = some (.promotion d b p v) := by
      rw [tick,Segment.extend_changes,List.getElem?_append_left (left i).isLt]
      exact change
    have read' : ∀ x ∈ (C.stage (left i).val).field.core.realDomain,
        I.inputAt (C.stage (left i).val) early x (L.records (Fin.castAdd r₁ i)) = x ξ := by
      intro x hx
      rw [old]
      exact read x hx
    obtain ⟨early',ξ',readEq,read''⟩ := transfer_record_read stage early _ ξ read'
    exact ⟨l,d,b,p,v,early',ξ',changed,readEq.trans pos,read''⟩
  | right i =>
    obtain ⟨l,d,b,p,v,early,ξ,change,pos,read⟩ := hright i
    have tick : (ix (Fin.natAdd r₀ i)).val = C.changes.length+(right i).val := by simp [ix]
    have stage : Q.stage (ix (Fin.natAdd r₀ i)).val = S.stage (right i).val := by
      rw [tick,Segment.extend_stage_tail]
      rfl
    obtain ⟨q,u,cast,slot⟩ := Change.promotion_cast_with_slot C.sameFlag.symm C.sameFree.symm b p v
    have changed : Q.changes[(ix (Fin.natAdd r₀ i)).val]? = some (.promotion d b q u) := by
      rw [tick,Segment.extend_getElem?_tail,show S.suffix.changes = S.changes from rfl,change,Option.map_some,cast]
    let before := C.earlier.trans early
    have read' : ∀ x ∈ (S.stage (right i).val).field.core.realDomain,
        I.inputAt (S.stage (right i).val) before x (L.records (Fin.natAdd r₀ i)) = x ξ := by
      intro x hx
      rw [Endpoint.inputAt_trans C.earlier early,Function.comp_apply]
      change C.atStart (K.inputAt (S.stage (right i).val) early x) (L.records (Fin.natAdd r₀ i)) = x ξ
      rw [C.read_retained (trace i)]
      exact read x hx
    obtain ⟨early',ξ',readEq,read''⟩ := transfer_record_read stage before _ ξ read'
    exact ⟨l,d,b,q,u,early',ξ',changed,readEq.trans (pos.trans slot),read''⟩

#print axioms consumes_extend

end Hilbert16.CleanRoom.Layout
