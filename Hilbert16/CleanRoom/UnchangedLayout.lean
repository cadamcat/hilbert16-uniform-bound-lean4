import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The initial layout through stores and selections

As long as no coordinate has been replaced, the same permutation
reads the retained inputs and all the added inputs. The square is the
identity, even if the intermediate domain or sequence has changed.
Source: `05-elimination.tex:48–58,84–98,408–418,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  (C : Segment X I E) (same : I.SameInputs E) (empty : C.shape = [])

def unchangedLayout : Layout C C.retention.addedCount 0 where
  perm := C.retention.startOrder.trans (finCongr same.choose_spec.choose)
  old j := by
    have dim := same.choose_spec.choose
    have hk := C.sameFree
    rw [Equiv.trans_apply, Retention.startOrder_free]
    apply Fin.ext
    change I.n + (C.retention.free j).val = E.n + (C.retention.free j).val
    omega
  records := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  exogenous := C.retention.extra
  added j := by
    refine ⟨?_, fun h => Or.inr ((C.retention.mem_extra j).mpr h)⟩
    rintro (⟨i, _⟩ | h)
    · exact Fin.elim0 i
    · exact (C.retention.mem_extra j).mp h
  disjoint := disjoint_left.mpr fun _ h _ => h.elim fun i _ => Fin.elim0 i
  passive i := by
    rw [Equiv.trans_apply, Retention.startOrder_extra, finCongr_apply,
      InputPlace.ofIndex_cast C.sameFree]
    change Follows Shape.keeps C.shape _ _
    rw [empty]
    rfl
  free_records i := Fin.elim0 i
  bounded_records i := Fin.elim0 i

theorem unchangedLayout_square (a : ℕ) : (C.unchangedLayout same empty).square a = id := by
  let L := C.unchangedLayout same empty
  funext z i
  change Fin.append (L.physical a z) (unknownBlock z) i = z i
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    change C.retention.project (C.atStart (L.assemble a z)) (Fin.castAdd X.k j) = _
    rw [Retention.project, Fin.append_left, ← C.retention.startOrder_ordinary]
    have read (x) (i) : C.atStart x i = x (Fin.cast same.choose_spec.choose i) :=
      same.choose_spec.choose_spec x i
    rw [read]
    change L.assemble a z (L.perm (Fin.castAdd X.k (Fin.castAdd C.retention.addedCount j))) = _
    rw [Layout.assemble, Equiv.symm_apply_apply, Fin.append_left]
  | right j => rw [Fin.append_right]; rfl

#print axioms unchangedLayout
#print axioms unchangedLayout_square

end Hilbert16.CleanRoom.Segment
