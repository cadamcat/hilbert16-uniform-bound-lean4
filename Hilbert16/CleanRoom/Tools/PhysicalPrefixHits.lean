import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # Exact original hits through a retested physical prefix

The physical chart still evaluates the original independent inputs.
When its prefix is retested on the selected enlarged flag, the map
and retained positions compose before the lifted suffix is read.
Source: `05-elimination.tex:233–269,383–401,836–869`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X U I W E : Endpoint source} (B : Segment X X U) (V : Segment X I W) (S : Segment U W E)

/-- The maps at the end of the retested prefix suffice to read exact
original hits throughout the lifted suffix. No further approximation
of the original physical coordinates is involved. -/
theorem hits_of_physical_prefix (physical : B.Hits) (lifted : S.Hits)
    (map : ∀ x ∈ W.field.core.realDomain, V.input x = B.input (S.retention.project x))
    (clock : V.index = B.index ∘ S.clock)
    (node : ∀ i, V.oldNode i = S.retention.node (B.oldNode i))
    (free : ∀ i, V.oldFree i = S.retention.free (B.oldFree i))
    (slots : ∀ i, (V.retention.slot i).val = (S.retention.slot (B.outputSlot i physical.slots)).val) :
    (V.extend S.suffix).Hits := by
  apply hits_prepend_retested B V S physical lifted
  · intro x hx
    exact map _ (S.earlier.inside _ hx)
  · rw [extend_index,clock]
    rfl
  · intro i
    change Fin.cast (V.sameFlag.trans S.sameFlag) (V.retention.node i) =
      Fin.cast S.sameFlag (S.retention.node (B.oldNode i))
    simpa only [Segment.oldNode,Fin.cast_cast] using congrArg (Fin.cast S.sameFlag) (node i)
  · intro i
    change Fin.cast (V.sameFree.trans S.sameFree) (V.retention.free i) =
      Fin.cast S.sameFree (S.retention.free (B.oldFree i))
    simpa only [Segment.oldFree,Fin.cast_cast] using congrArg (Fin.cast S.sameFree) (free i)
  · exact slots

#print axioms hits_of_physical_prefix

end Hilbert16.CleanRoom.Segment
