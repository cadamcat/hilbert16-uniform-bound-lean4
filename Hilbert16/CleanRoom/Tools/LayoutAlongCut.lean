import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
/-! # A layout carried along a continuation which keeps the inputs

A continuation which keeps the inputs, the old comparison and the structural
changes, such as a selected product cut, carries a layout of a calculation to
the extended calculation: the same coordinate order, records and exogenous
inputs. The bounded outputs of the ordinary records at the new end are given.
The square and the record map are the same functions at the matched time.
Source: `05-elimination.tex:48–58,84–98,383–400,408–435,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I U W : Endpoint source}
  {B : Segment X I U}

namespace Layout

variable (L : Layout B e r) (V : Segment X I W) (same : U.SameInputs W)
  (retain : V.retention = B.retention) (shape : V.shape = B.shape)
  (bounded : ∀ i j, L.records i = Fin.castAdd I.k j → V.boundedOutput (L.records i))

def alongCut : Layout V e r where
  perm := L.perm.trans (finCongr same.choose_spec.choose)
  old j := by
    have dim := same.choose_spec.choose
    have hk := B.sameFree.symm.trans V.sameFree
    rw [Equiv.trans_apply, L.old]
    apply Fin.ext
    change U.n + (B.retention.free j).val = W.n + (V.retention.free j).val
    rw [retain]
    omega
  records := L.records
  exogenous := L.exogenous
  added j := by rw [retain]; exact L.added j
  disjoint := L.disjoint
  passive i := by
    rw [Equiv.trans_apply, finCongr_apply, InputPlace.ofIndex_cast (B.sameFree.symm.trans V.sameFree)]
    change Follows Shape.keeps V.shape _ _
    rw [shape]
    exact L.passive i
  free_records i j eq x _ := by rw [eq]; exact V.read_added_free x j
  bounded_records := bounded

theorem alongCut_assemble (a t : ℕ) (clock : V.index a = B.index t) (z : Space (X.n + e)) :
    U.inputAt W same.choose ((L.alongCut V same retain shape bounded).assemble a z) =
      L.assemble t z := by
  funext i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  rw [same.choose_spec.choose_spec]
  change (L.alongCut V same retain shape bounded).assemble a z ((L.alongCut V same retain shape bounded).perm i) = _
  rw [assemble, assemble, Equiv.symm_apply_apply, Equiv.symm_apply_apply, clock]

theorem alongCut_start (a t : ℕ) (clock : V.index a = B.index t) (z : Space (X.n + e)) :
    V.atStart ((L.alongCut V same retain shape bounded).assemble a z) = B.atStart (L.assemble t z) := by
  rw [B.atStart_through V same.choose, Function.comp_apply, L.alongCut_assemble V same retain shape bounded a t clock]

theorem alongCut_square (a t : ℕ) (clock : V.index a = B.index t) :
    (L.alongCut V same retain shape bounded).square a = L.square t := by
  funext z
  unfold square physical Segment.input
  rw [L.alongCut_start V same retain shape bounded a t clock, retain]

theorem alongCut_output (a t : ℕ) (clock : V.index a = B.index t) :
    (L.alongCut V same retain shape bounded).output a = L.output t := by
  funext z j
  unfold output record
  rw [L.alongCut_start V same retain shape bounded a t clock]
  rfl

#print axioms alongCut
#print axioms alongCut_assemble
#print axioms alongCut_square
#print axioms alongCut_output

end Layout
end Hilbert16.CleanRoom
