import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
/-! # Earlier positions along a correction -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

theorem correction_plain (Z : D.Correction) :
    PlainExtension D Z.result id Z.index Z.strict := by
  let V := D.selectAnchors Z.index Z.strict
  have before : PlainExtension D V id Z.index Z.strict :=
    PlainExtension.select D.chain Z.index Z.strict
  have last : PlainExtension V Z.result id id strictMono_id :=
    PlainExtension.append .adjust (.empty rfl) rfl
  exact before.trans last

end Hilbert16.CleanRoom.Route
