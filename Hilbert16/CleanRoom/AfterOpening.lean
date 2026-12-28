import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassivePair
import Hilbert16.CleanRoom.PrefixResidual
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.PromotionShape
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # The place of a promotion in a lifted prefix

The first transverse replacement contributes a structural
entry. A subsequent promotion acts on a residual carried by
the matching of the previous entries. Its place is new in the
ambient chart in both the ordinary and the free case.
Source: `05-elimination.tex:84–98,254–269,305–308,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r t d l l' M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {a : Space l} {p : Promotion l J.m J.k}
  {v : Option (PacketFormula d (l + 1) J.m J.k)}

theorem orderedThrough.after_opening (ordered : R.orderedThrough V t) :
    V.structuralIndex V.changes.length ≠ 0 := by
  obtain ⟨s, perm, rest, _, shape, _⟩ := ordered.split_shape
  rw [V.structuralIndex_last, shape]
  cases R.mode <;> simp [Transverse.withStored, Change.shape]

theorem orderedThrough.paired_residual (ordered : R.orderedThrough V t)
    (hc : C.changes[t]? = some (.promotion d a p v))
    (origin : ∃ j ∉ range C.retention.position,
      Change.preserves (C.changes.take t) (InputPlace.ofIndex j)
        (InputPlace.residual p.residual))
    {q : Promotion l' M K} {hk : J.k = K} (keep : p.retains q (Fin.cast hk))
    (dim : l' = l + R.mode.fresh) :
    ∃ j ∉ range V.retention.position, Change.preserves V.changes
      (InputPlace.ofIndex j) (InputPlace.ofIndex q.directSlot) := by
  obtain ⟨j, added, path⟩ := origin
  obtain ⟨new, carried⟩ := ordered.residual hc added path
  have pos : InputPlace.ofIndex q.directSlot = InputPlace.residual q.residual := by
    cases h : q.residual <;> simp [Promotion.directSlot, h, InputPlace.residual]
  rw [pos, ← keep.shift dim]
  exact ⟨_, new, carried⟩

#print axioms orderedThrough.after_opening
#print axioms orderedThrough.paired_residual

end Hilbert16.CleanRoom.LiftRequest
