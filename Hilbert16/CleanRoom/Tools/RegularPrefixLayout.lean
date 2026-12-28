import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompositeConsumedRecords
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The layout after a dimension-preserving regular prefix

Before the first pending thickness, the regular coordinate changes
preserve all added independent inputs. Their positions at the
beginning of the prefix and at the start of the lift are identified.
The lifted layout therefore supplies the original layout, with the
same free inputs, exogenous positions and consumed records.
Source: `05-elimination.tex:84–98,636–673,870–909,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {C : Segment X J K} {S : Segment Y K E} (M : Layout S e r)

private theorem finCongr_trans_heq {a b c : ℕ} (same : a=b) (f : Fin b ≃ Fin c) :
    HEq ((finCongr same).trans f) f := by
  subst b
  rfl

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The suffix's independent layout is also a layout of the whole
calculation when its added inputs pass unchanged through the initial
regular coordinate block. -/
theorem of_regular_prefix (ordinary : X.n=Y.n) (oldFree : X.k=Y.k) (dim : J.n=K.n)
    (positions : ∀ j : Fin (J.n+J.k), j ∉ range C.retention.position ↔
      Fin.cast (congrArg₂ Nat.add dim C.sameFree) j ∉ range S.retention.position)
    (preserved : ∀ j : Fin (J.n+J.k), j ∉ range C.retention.position →
      Change.preserves C.changes (InputPlace.ofIndex j)
        (InputPlace.ofIndex (Fin.cast (congrArg₂ Nat.add dim C.sameFree) j)))
    (free : ∀ j : Fin X.k, S.oldFree (Fin.cast oldFree j) = (C.extend S.suffix).oldFree j) :
    ∃ L : Layout (C.extend S.suffix) e r,
      HEq L.perm M.perm ∧
      (∀ j, Fin.cast (congrArg₂ Nat.add dim C.sameFree) (L.records j) = M.records j) ∧
      (∀ j, Fin.cast (congrArg₂ Nat.add dim C.sameFree) (L.exogenous j) = M.exogenous j) ∧
      (∀ x, L.record x = M.record x) := by
  let Q := C.extend S.suffix
  let eq := congrArg₂ Nat.add dim C.sameFree
  let castBack : Fin (K.n+K.k) ↪ Fin (J.n+J.k) := (finCongr eq.symm).toEmbedding
  let domainEq : (X.n+e)+X.k = (Y.n+e)+Y.k := congrArg₂ Nat.add (congrArg (·+e) ordinary) oldFree
  let perm := (finCongr domainEq).trans M.perm
  let records' := M.records.trans castBack
  let exos' := M.exogenous.trans castBack
  have recEq (i : Fin r) : Fin.cast eq (records' i) = M.records i := by
    change Fin.cast eq (Fin.cast eq.symm (M.records i)) = _
    rw [Fin.cast_cast,Fin.cast_eq_self]
  have exoEq (i : Fin e) : Fin.cast eq (exos' i) = M.exogenous i := by
    change Fin.cast eq (Fin.cast eq.symm (M.exogenous i)) = _
    rw [Fin.cast_cast,Fin.cast_eq_self]
  have recOutside (i : Fin r) : records' i ∉ range C.retention.position := by
    apply (positions _).mpr
    rw [recEq]
    exact (M.added _).mp (Or.inl ⟨i,rfl⟩)
  have exoOutside (i : Fin e) : exos' i ∉ range C.retention.position := by
    apply (positions _).mpr
    rw [exoEq]
    exact (M.added _).mp (Or.inr ⟨i,rfl⟩)
  have recTrace (i : Fin r) : Change.preserves C.changes (InputPlace.ofIndex (records' i)) (InputPlace.ofIndex (M.records i)) := by
    have h := preserved (records' i) (recOutside i)
    rwa [recEq] at h
  have recRead (x : Space (E.n+E.k)) (i : Fin r) : Q.atStart x (records' i) = S.atStart x (M.records i) := by
    rw [Segment.extend_atStart,Function.comp_apply]
    exact C.read_retained (recTrace i) (S.atStart x)
  let L : Layout Q e r :=
    { perm := perm
      old := fun j => by
        change M.perm (Fin.cast domainEq (Fin.natAdd (X.n+e) j)) = _
        have h : Fin.cast domainEq (Fin.natAdd (X.n+e) j) = Fin.natAdd (Y.n+e) (Fin.cast oldFree j) := by
          apply Fin.ext
          simp only [Fin.val_cast,Fin.val_natAdd]
          rw [ordinary]
        rw [h,M.old,free]
      records := records'
      exogenous := exos'
      added := fun j => by
        constructor
        · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
          · exact recOutside i
          · exact exoOutside i
        · intro outside
          rcases (M.added _).mpr ((positions j).mp outside) with ⟨i,hi⟩ | ⟨i,hi⟩
          · left
            exact ⟨i,Fin.ext ((congrArg Fin.val (recEq i)).symm.trans (congrArg Fin.val hi))⟩
          · right
            exact ⟨i,Fin.ext ((congrArg Fin.val (exoEq i)).symm.trans (congrArg Fin.val hi))⟩
      disjoint := by
        apply disjoint_left.mpr
        rintro _ ⟨i,rfl⟩ ⟨j,h⟩
        have same := (exoEq j).symm.trans (congrArg (Fin.cast eq) h)
        exact (disjoint_left.mp M.disjoint) ⟨i,rfl⟩ ⟨j,same.trans (recEq i)⟩
      passive := fun i => by
        have first := preserved (exos' i) (exoOutside i)
        rw [exoEq] at first
        refine Change.preserves_append _ _ first ((Change.preserves_cast _ _ _ _ _).mpr ?_)
        have place : Fin.cast domainEq (Fin.castAdd X.k (Fin.natAdd X.n i)) =
            Fin.castAdd Y.k (Fin.natAdd Y.n i) := by
          apply Fin.ext
          simp only [Fin.val_cast,Fin.val_castAdd,Fin.val_natAdd,ordinary]
        change Change.preserves S.changes (InputPlace.ofIndex (M.exogenous i))
          (InputPlace.ofIndex (M.perm (Fin.cast domainEq (Fin.castAdd X.k (Fin.natAdd X.n i)))))
        rw [place]
        exact M.passive i
      free_records := fun i j h x hx => by
        have atK : M.records i = Fin.natAdd K.n (Fin.cast C.sameFree j) := by
          rw [← recEq i,h]
          apply Fin.ext
          simp only [Fin.val_cast,Fin.val_natAdd,dim]
        rw [recRead]
        simpa only [Fin.cast_cast] using M.free_records i _ atK x hx
      bounded_records := fun i j h => by
        have atK : M.records i = Fin.castAdd K.k (Fin.cast dim j) := by
          rw [← recEq i,h]
          rfl
        obtain ⟨f,adm,positive,read⟩ := M.bounded_records i _ atK
        exact ⟨f,adm,positive,fun x hx => (recRead x i).trans (read x hx)⟩ }
  refine ⟨L,?_,recEq,exoEq,?_⟩
  · change HEq ((finCongr domainEq).trans M.perm) M.perm
    exact finCongr_trans_heq domainEq M.perm
  · intro x
    funext j
    exact recRead x j

#print axioms of_regular_prefix

end Hilbert16.CleanRoom.Layout
