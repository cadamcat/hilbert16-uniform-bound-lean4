import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Admitted full evaluations of a packet datum

The admission class `DatumEvaluationRooms` is part of the continuation record
(`Records.lean`); the chart data admit every full evaluation.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Admission of all full source evaluations. Generated operations can retain
this class, or a more specific source class, with their actual forward inputs.
Source: 04-calculus.tex:93–122,245–313. -/
def DatumEvaluationRooms.unrestricted (C : PacketCore Tag F n b) (D : PacketData C) :
    DatumEvaluationRooms C D where
  accepts _ _ _ _ := True

end Hilbert16.InversePackets.DatumEstimates
