import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CoalescedReferenceClock
import Hilbert16.CleanRoom.Tools.CompletedAddedReferences
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceRoom
/-! # The selected primitive references of the earlier regular chart

The passive block and independent free coordinates are preserved
through the regular ordinary suffix. Selecting the earlier stage
from completed hits retains every prescribed added primitive input
on exactly the same reference clock. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K J' L : Endpoint source} {p : Retention W K} {q' : Retention X J'}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected earlier references retain the very primitive
samples used by the completed ordinary retest. -/
theorem selected_added_references (C : Segment X J K) (pass : p.Passive)
    (ins : p.sameInsertion C.retention) (sameFree : X.k = W.k) (dim : J.n = K.n)
    (a t : ℕ → ℕ) (sel : J.SelectedFields J' (J.indexAt K C.earlier ∘ a))
    (ordinary : HEq q'.ordinary C.retention.ordinary) (free : HEq q'.free C.retention.free)
    (added : p.KeepsAddedAt L t)
    (read : ∀ z,
      (∀ (i : Fin J.n) (j : Fin K.n), i.val = j.val → i ∉ range C.retention.ordinary →
        J.field.ordinaryInput (J.anchors.point (J.indexAt K C.earlier (a z))) i = K.field.ordinaryInput (K.anchors.point (a z)) j) ∧
      (∀ (i : Fin J.k) (j : Fin K.k), i.val = j.val →
        J.field.freeInput (J.anchors.point (J.indexAt K C.earlier (a z))) i = K.field.freeInput (K.anchors.point (a z)) j)) :
    q'.KeepsAddedAt L (t ∘ a) := by
  have clock := sel.root_times
  obtain ⟨D,H,rfl,_,points,_⟩ := sel
  have ordEq := eq_of_heq ordinary
  have freeEq := eq_of_heq free
  intro z
  have time : H.endpoint.index z = L.index (t (a z)) := by
    rw [clock,Function.comp_apply,Function.comp_apply]
    exact (congrFun C.earlier.index_eq (a z)).symm.trans (added (a z)).1
  refine ⟨time,?_,?_⟩
  · intro i l eq fresh
    change i ∉ range q'.ordinary at fresh
    rw [ordEq] at fresh
    let j := Fin.cast dim i
    have bound := ins.2.2.1.ordinary_not_range i |>.mp fresh
    have fresh' : j ∉ range p.ordinary := by
      apply (pass.ordinary_not_range j).mpr
      change i.val < K.n-W.n
      rw [← ins.2.2.2]
      exact bound
    have first := (read z).1 i j rfl fresh
    have second := (added (a z)).2.1 j l eq fresh'
    change J.field.ordinaryInput (D.point z) i = _
    rw [points]
    exact first.trans second
  · intro i l eq fresh
    change i ∉ range q'.free at fresh
    rw [freeEq] at fresh
    let j := Fin.cast C.sameFree i
    have fresh' : j ∉ range p.free := by
      rintro ⟨k,hk⟩
      let h := Fin.cast sameFree.symm k
      have embedding_val {a a' b b' : ℕ} (ha : a=a') (hb : b=b')
          {f : Fin a ↪o Fin b} {g : Fin a' ↪o Fin b'} (same : HEq f g)
          (i : Fin a) (j : Fin a') (eq : i.val=j.val) : (f i).val = (g j).val := by
        subst a'; subst b'
        obtain rfl := eq_of_heq same
        obtain rfl : i=j := Fin.ext eq
        rfl
      have equal := embedding_val sameFree.symm C.sameFree.symm ins.2.1.symm k h rfl
      apply fresh
      refine ⟨h,Fin.ext (equal.symm.trans ?_)⟩
      exact congrArg Fin.val hk
    have first := (read z).2 i j rfl
    have second := (added (a z)).2.2 j l eq fresh'
    change J.field.freeInput (D.point z) i = _
    rw [points]
    exact first.trans second

#print axioms selected_added_references

end Hilbert16.CleanRoom.Segment
