import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
/-! # The completed boundary of the displayed layout

The final chronological stage is the endpoint itself. Its square and
records retain their powers when the requested record accuracy is
forgotten. Only the original free input values are used to center its
assembled source point.
Source: `05-elimination.tex:413–418,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {D : PrefixData I}

theorem Segment.stage_last (C : Segment X I E) : C.stage C.changes.length = E := by
  have eq := congrArg List.length C.expands
  rw [List.length_append] at eq
  unfold stage boundary
  rw [List.take_length, eq]
  exact Endpoint.Earlier.atStep (Or.inl rfl : E.Earlier E)

theorem Segment.structuralIndex_last (C : Segment X I E) :
    C.structuralIndex C.changes.length = C.shape.length := by
  rw [structuralIndex, List.take_length, shape]

namespace Layout

variable {L : Layout C e r} {ρ : ℕ → ℝ} {order : ℕ} {accuracy : Option ℕ}

theorem Bounds.forgetAccuracy {powers : Powers} (bounds : L.Bounds ρ order powers accuracy) :
    L.Bounds ρ order powers none := by
  obtain ⟨c, d, b, K, hc, hd, hb, hK, ev⟩ := bounds
  refine ⟨c, d, b, K, hc, hd, hb, hK, ?_⟩
  filter_upwards [ev] with i hi
  obtain ⟨room, small, forward, inv, norm, B, _⟩ := hi
  exact ⟨room, small, forward, inv, norm, B, fun _ h => nomatch h⟩

theorem assemble_anchor_of_free (L : Layout C e r) (i : ℕ)
    (fixed : ∀ j, C.atStart (E.anchors.point i) (Fin.natAdd I.n (C.retention.free j)) =
      X.anchors.point (C.index i) (Fin.natAdd X.n j)) :
    L.assemble i (L.anchor i) = E.anchors.point i := by
  funext j
  obtain ⟨j, rfl⟩ := L.perm.surjective j
  simp only [assemble, Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => Fin.append_left _ _ _) (fun j => ?_) j
  rw [Fin.append_right, L.old]
  obtain ⟨hk, flow⟩ := Endpoint.inputAt_free C.earlier
  refine (fixed j).symm.trans ?_
  simpa only [Segment.atStart, Segment.oldFree, Fin.cast_cast, Fin.cast_eq_self] using
    flow (E.anchors.point i) (Fin.cast hk (C.retention.free j))

theorem completed_last (L : Layout C e r) (shape : C.shape = D.shape)
    (record : List.ofFn L.records = D.recordOrder D.shape.length)
    (extra : List.ofFn L.exogenous = D.exogenousOrder D.shape.length)
    (center : ∀ᶠ i in atTop, L.assemble i (L.anchor i) = E.anchors.point i)
    (bounds : L.Bounds (C.hitScale ρ) order (D.powers D.shape.length) accuracy) :
    C.Completed C.changes.length ρ order D := by
  unfold Segment.Completed
  rw [C.stage_last, C.structuralIndex_last, shape]
  have self : E.Earlier E := Or.inl rfl
  refine ⟨C, self, rfl, rfl, List.take_length.symm, ?_, e, r, L, ?_, record, extra, ?_⟩
  · intro i
    simp only [Segment.hitAt, E.inputAt_self self, id_eq]
    exact ⟨E.anchors.admissible i, trivial⟩
  · simp only [Segment.hitAt, E.indexAt_self self, E.inputAt_self self, id_eq]
    exact center
  · simp only [Segment.hitAt, E.indexAt_self self, E.inputAt_self self, id_eq]
    exact ((L.boundsAt_self _ _ _ _).mpr bounds).forward

end Layout

#print axioms Segment.stage_last
#print axioms Segment.structuralIndex_last
#print axioms Layout.Bounds.forgetAccuracy
#print axioms Layout.assemble_anchor_of_free
#print axioms Layout.completed_last

end Hilbert16.CleanRoom
