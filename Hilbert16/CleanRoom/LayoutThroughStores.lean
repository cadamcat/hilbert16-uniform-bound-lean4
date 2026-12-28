import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The square and records between successive coordinate changes

Storing a formula may shorten the domain. Subsequence selection and
adjustment may change the point where it is evaluated. When the input
map stays unchanged, the square and the record map are exactly the same
functions at the matched original time.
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

theorem Segment.atStart_through (B : Segment X I U) (V : Segment X I W) (h : U.Earlier W) :
    V.atStart = B.atStart ∘ U.inputAt W h := Endpoint.inputAt_trans B.earlier h

namespace Layout

variable (L : Layout B e r) (V : Segment X I W) (same : U.SameInputs W)
  (retain : V.retention = B.retention) (stored : V.earlier.StoresOrdinary)
  (shape : V.shape = B.shape)

def follow : Layout V e r where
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
  bounded_records i j eq := by rw [eq]; exact V.boundedOutput_of_store j (stored j)

theorem follow_assemble (a t : ℕ) (clock : V.index a = B.index t) (z : Space (X.n + e)) :
    U.inputAt W same.choose ((L.follow V same retain stored shape).assemble a z) =
      L.assemble t z := by
  funext i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  rw [same.choose_spec.choose_spec]
  change (L.follow V same retain stored shape).assemble a z ((L.follow V same retain stored shape).perm i) = _
  rw [assemble, assemble, Equiv.symm_apply_apply, Equiv.symm_apply_apply, clock]

theorem follow_start (a t : ℕ) (clock : V.index a = B.index t) (z : Space (X.n + e)) :
    V.atStart ((L.follow V same retain stored shape).assemble a z) = B.atStart (L.assemble t z) := by
  rw [B.atStart_through V same.choose, Function.comp_apply, L.follow_assemble V same retain stored shape a t clock]

theorem follow_square (a t : ℕ) (clock : V.index a = B.index t) :
    (L.follow V same retain stored shape).square a = L.square t := by
  funext z
  unfold square physical Segment.input
  rw [L.follow_start V same retain stored shape a t clock, retain]

theorem follow_output (a t : ℕ) (clock : V.index a = B.index t) :
    (L.follow V same retain stored shape).output a = L.output t := by
  funext z j
  unfold output record
  rw [L.follow_start V same retain stored shape a t clock]
  rfl

#print axioms follow
#print axioms follow_assemble
#print axioms follow_square
#print axioms follow_output

end Layout
end Hilbert16.CleanRoom
