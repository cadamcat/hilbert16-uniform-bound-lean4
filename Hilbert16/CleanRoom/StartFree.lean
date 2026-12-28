import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartCompleted
import Hilbert16.CleanRoom.StartLayout
/-! # The retained free inputs before the physical correction

The lifted endpoint and the center endpoint use the same free values
at a matched pair of readings. The exact hit of the center determines
the original free inputs of the ambient square, even while the other
coordinates are awaiting correction.
Source: `05-elimination.tex:233–245,334–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

theorem Segment.startLayout_center_of_free (V : Segment X I E) (i : ℕ)
    (fixed : ∀ j, V.atStart (E.anchors.point i) (Fin.natAdd I.n (V.retention.free j)) =
      X.anchors.point (V.index i) (Fin.natAdd X.n j)) :
    V.startLayout.assemble (I.indexAt E V.earlier i) (V.startPoint i) = V.hitAt I V.earlier i := by
  funext j
  obtain ⟨j, rfl⟩ := V.startLayout.perm.surjective j
  simp only [Layout.assemble, Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => Fin.append_left _ _ _) (fun j => ?_) j
  rw [Fin.append_right, V.startLayout.old, Segment.index, I.indexAt_self]
  exact (fixed j).symm

namespace LiftRequest

variable (R : LiftRequest X I L)

theorem start_free_of_tracking (V : Segment X I E) (retain : V.retention = R.retention)
    (clock : V.clock = R.clock) (hits : C.Hits)
    (p : CommonInputs D E l) (i t : ℕ) (index : I.indexAt E V.earlier i = R.referenceIndex t)
    (aligned : p.project (E.anchors.point i) = D.anchors.point t) (j : Fin X.k) :
    V.atStart (E.anchors.point i) (Fin.natAdd I.n (V.retention.free j)) =
      X.anchors.point (V.index i) (Fin.natAdd X.n j) := by
  let u := Fin.cast R.center.2.1 j
  have above : V.index i = X.indexAt Y R.center.2.2.2.1 (C.index t) := by
    rw [Segment.index, index, clock]
    exact R.aligned t
  have left : V.atStart (E.anchors.point i) (Fin.natAdd I.n (V.retention.free j)) =
      E.anchors.point i (Fin.natAdd E.n (V.oldFree j)) := by
    obtain ⟨hk, flow⟩ := Endpoint.inputAt_free V.earlier
    simpa only [Segment.atStart, Segment.oldFree, Fin.cast_cast, Fin.cast_eq_self]
      using flow (E.anchors.point i) (Fin.cast hk (V.retention.free j))
  have slot : Fin.cast p.free.symm (C.oldFree u) = V.oldFree j := by
    apply Fin.ext
    have e := R.free_inputs u
    simp only [u, Fin.cast_cast, Fin.cast_eq_self] at e
    simpa only [Segment.oldFree, retain, Fin.val_cast] using e.symm
  have right := Endpoint.restrict_anchors R.center.2.2.2.1 R.center.2.2.2.2 (C.index t)
    (Fin.natAdd X.n j) (Fin.natAdd Y.n u)
    (Or.inr (by
      have dim := R.center.1
      simp only [u, Fin.val_natAdd, Fin.val_cast]
      omega))
  rw [above, left, right, ← hits.exact_hit t]
  have h := hits.explicit (D.anchors.point t) (D.anchors.admissible t) u
  change C.input (D.anchors.point t) (Fin.natAdd Y.n u) =
    D.anchors.point t (Fin.natAdd D.n (C.oldFree u)) at h
  rw [h, ← aligned, CommonInputs.project, Fin.append_right, slot]

end LiftRequest

#print axioms Segment.startLayout_center_of_free
#print axioms LiftRequest.start_free_of_tracking

end Hilbert16.CleanRoom
