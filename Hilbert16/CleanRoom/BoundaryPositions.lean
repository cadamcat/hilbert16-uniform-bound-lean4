import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryCapacity
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.OrdinaryStore
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveCapacity
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveEnumeration
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementAssignment
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The layouts at the proper structural boundaries

When the last replacement is followed only by scalar operations,
selection or adjustment, its positions are the terminal positions.
At earlier replacements choose positions from the actual prefix.
Source: `05-elimination.tex:48–58,84–98,413–418,649–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U : Endpoint source}
  {C : Segment X I E} {B : Segment X I U}

namespace Layout

variable (L : Layout C e r)

theorem same_shape (same : B.shape = C.shape) (retain : B.retention = C.retention)
    (stored : B.earlier.StoresOrdinary) :
    ∃ M : Layout B e r, M.records = L.records ∧ M.exogenous = L.exogenous := by
  have dim : E.n = U.n := by
    have right := B.shape_fits
    rw [same] at right
    exact Shape.fits_unique C.shape_fits right
  have k := C.sameFree.symm.trans B.sameFree
  let M : Layout B e r := {
    perm := L.perm.trans (finCongr (congrArg₂ Nat.add dim k))
    old := fun j => by
      rw [Equiv.trans_apply, L.old]
      apply Fin.ext
      change E.n + (C.retention.free j).val = U.n + (B.retention.free j).val
      rw [retain, dim]
    records := L.records
    exogenous := L.exogenous
    added := fun j => by rw [retain]; exact L.added j
    disjoint := L.disjoint
    passive := fun i => by
      rw [Equiv.trans_apply, finCongr_apply, InputPlace.ofIndex_cast k]
      change Follows Shape.keeps B.shape _ _
      rw [same]
      exact L.passive i
    free_records := fun i j eq x _ => by rw [eq]; exact B.read_added_free x j
    bounded_records := fun i j eq => by rw [eq]; exact B.boundedOutput_of_store j (stored j) }
  exact ⟨M, rfl, rfl⟩

theorem at_replacement (whole : C.noRestriction) (origins : C.residualPositions)
    {s : ℕ} (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary)
    (j : ℕ) (lt : j + 1 < C.changes.length) (change : C.Replaces j) :
    ∃ (e' r' : ℕ) (M : Layout (C.atBoundary (j + 1)) e' r'),
      C.structuralIndex (j + 1) = C.shape.length →
        List.ofFn M.records = List.ofFn L.records ∧
        List.ofFn M.exogenous = List.ofFn L.exogenous := by
  have slots := C.stored_at_positive start stored (C.replaces_positive change)
  by_cases last : C.structuralIndex (j + 1) = C.shape.length
  · have same := C.same_shape_atBoundary (last.trans C.structuralIndex_last.symm)
    have agree : (C.atBoundary (j + 1)).shape = C.shape := by
      rw [same]
      change (C.changes.take C.changes.length).filterMap Change.shape = _
      rw [List.take_length]
      rfl
    obtain ⟨M, p, q⟩ := L.same_shape agree rfl slots
    exact ⟨e, r, M, fun _ => by rw [p, q]; exact ⟨rfl, rfl⟩⟩
  have cap := L.boundary_capacity whole origins lt.le
  obtain ⟨M, _⟩ := cap.layout slots
  exact ⟨_, _, M, fun h => (last h).elim⟩

#print axioms same_shape
#print axioms at_replacement

end Layout
end Hilbert16.CleanRoom
