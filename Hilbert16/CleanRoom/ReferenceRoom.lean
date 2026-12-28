import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
/-! # The reference index in the augmented chart

The clock of the reference point is obtained by composing the
two actual selections. Source: `05-elimination.tex:233–245,389–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- The reference index is the index map from the augmented chart to the
final center chart. -/
theorem referenceIndex_eq (t : ℕ) :
    R.referenceIndex t = I.indexAt D (R.augmented.2.2.2.1.trans C.earlier) t :=
  (congrFun (Endpoint.indexAt_trans R.augmented.2.2.2.1 C.earlier) t).symm

end LiftRequest

#print axioms LiftRequest.referenceIndex_eq

end Hilbert16.CleanRoom
