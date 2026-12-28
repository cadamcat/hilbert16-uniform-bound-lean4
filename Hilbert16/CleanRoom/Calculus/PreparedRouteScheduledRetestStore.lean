import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # The selected positive formula in a prepared retest -/

set_option autoImplicit false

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

#print axioms exists_retested_positive_read

/-- On the selected retested pair, the old positive formula can be
stored again. Its ordinary limit is the pullback of the old one.
Source: `04-calculus.tex:197–209,561–586,1107–1137`;
`05-elimination.tex:254–269,410–435`. -/
theorem exists_retested_store {compare : Fin (E.d + 1) → Prop} (same : p.SameStage sub compare)
    (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (valid : Stage.wellFormed E.slots E.anchors f)
    (old : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (oldPositive : (old.next.fields old.slot).Positive) (oldLimit : OrdinaryPacketLimit (old.next.fields old.slot)) :
    ∃ (read : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots (p.raise f)))
      (limit : OrdinaryPacketLimit (read.next.fields read.slot)),
      Nonempty (ScheduledPreparedChain source D.oldFree read.stored read.storedMap.anchors) ∧
      limit.value =ᶠ[𝓝 D.b] fun t => oldLimit.value (t ∘ p.ordinary) := by
  have wellFormed := same.admissible f valid
  obtain ⟨read, positive⟩ := same.exists_retested_positive_read formation f valid old oldPositive
  obtain ⟨limit⟩ := read.ordinary_limit positive
  obtain ⟨r₁, hr₁, previous⟩ := Hilbert16.CleanRoom.OrdinaryPacketLimit.uniform_of_restriction (A := E.anchors) oldLimit old.restriction old.value_on_result
  obtain ⟨r₂, hr₂, current⟩ := Hilbert16.CleanRoom.OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) limit read.restriction read.value_on_result
  exact ⟨read, limit, ⟨D.chain.absorb (p.raise f) wellFormed read positive⟩,
    same.matched_ordinary_limits f hr₁ hr₂ previous current⟩

#print axioms exists_retested_store

end Hilbert16.CleanRoom.ScheduledPreparedRetention.SameStage
