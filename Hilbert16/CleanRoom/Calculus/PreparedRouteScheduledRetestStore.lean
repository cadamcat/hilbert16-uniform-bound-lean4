import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
/-! # The selected positive formula in a prepared retest -/

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention.SameStage

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D} {sub : ℕ → ℕ}

/-- The selected refined formation reads the same positive formula
on its actual common product. Source: `04-calculus.tex:197–209,561–586,1121–1133`. -/
theorem exists_retested_positive_read {compare : Fin (E.d + 1) → Prop} (same : p.SameStage sub compare)
    (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (valid : Stage.wellFormed E.slots E.anchors f)
    (old : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (oldPositive : (old.next.fields old.slot).Positive) :
    ∃ read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (p.raise f)),
      (read.next.fields read.slot).Positive := by
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start D.chain) (p.raise f) (same.admissible f valid)
  have bound : BoundedNear E.anchors.point E.b (value E.slots f) :=
    boundedNear_of_restriction old.restriction old.value_on_result (old.next.ready.1.complex old.slot) oldPositive
  exact ⟨read, read.positive_of_bound (same.bound f bound)⟩

end Hilbert16.CleanRoom.ScheduledPreparedRetention.SameStage
