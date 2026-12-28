import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # A promotion after the transverse opening

Check the corrected factor at the end of the actual prefix.
An added residual, still an independent argument, supplies the
position consumed by the new change.
Source: `05-elimination.tex:103–115,254–269,295–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {u : Space (N + 1)}
  {Y : Fin (d + 1) → RealPacketField Tag G (N + 1) u}
  {B : PacketRegimeWitness (Y 0).core}

theorem valid_replayed_promotion (H : StageHistory source Y B)
    (V : Segment X I H.endpoint) (a : Space N) (q : Promotion N M K)
    (g : PacketFormula (d + 1) (N + 1) M K)
    (later : V.structuralIndex V.changes.length ≠ 0)
    (origin : ∃ j ∉ range V.retention.position,
      Change.preserves V.changes (InputPlace.ofIndex j) (InputPlace.ofIndex q.directSlot))
    (corr : Correction H.endpoint (some g))
    (reg : Width.Regular H.endpoint (q.width.corrected (some g))) :
    V.validChange V.changes.length
      ((Change.promotion (d + 1) a q (some g)).cast V.sameFlag.symm V.sameFree.symm) := by
  have hm : M = I.m := V.sameFlag.symm
  have hk : K = I.k := V.sameFree.symm
  subst M K
  change V.validChange V.changes.length (.promotion (d + 1) a q (some g))
  unfold validChange
  rw [V.stage_last, List.take_length]
  exact ⟨corr, q.width.corrected (some g), q.directSlot, Fin.castAdd I.k (Fin.last N),
    HEq.rfl, HEq.rfl, HEq.rfl, reg, fun h => (later h).elim, origin⟩

#print axioms valid_replayed_promotion

end Hilbert16.CleanRoom.Segment
