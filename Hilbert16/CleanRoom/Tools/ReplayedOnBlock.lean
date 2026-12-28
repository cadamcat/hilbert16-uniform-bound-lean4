import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # A closed calculation replayed on the start of a later block

A closed calculation ends where a later block starts its chart. The later
block's start is a closed start of that end, so the calculation is replayed on
it change by change, from the partner of its start. Followed by the changes of
the later block, the replayed calculation is one calculation from the old chart:
its start is the composed comparison, closed, passive and without quiet stores.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A closed calculation `W` replayed on the closed start of a later block `B`
of its end, followed by the changes of `B`: the partner `J` of the start of
`W`, the closed comparison `q` of the two starts, the replay `R` of `W` from
`J`, and the calculation `R.extend B.suffix` from the chart of `W` to the end
of `B`, whose start is closed, passive and without quiet stores, and whose
index is eventually that of `W` after that of `B`. -/
theorem Segment.replayed_on_block (solved : SolvedRoomCofinal source)
    {X I E : Endpoint source} (W : Segment X I E) (closedW : W.retention.Closed W.clock)
    (quietW : W.retention.NoQuietStores)
    {K V : Endpoint source} (B : Segment E K V) (closedB : B.retention.Closed B.clock)
    (quietB : B.retention.NoQuietStores) :
    ∃ (J : Endpoint source) (later : J.Earlier K) (q : Retention I J) (t : ℕ → ℕ) (R : Segment X J K),
      q.Closed t ∧ q.FrontRoom ∧ B.retention.sameInsertion q ∧ B.retention.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (J.indexAt K later a) = I.indexAt E W.earlier (B.clock a)) ∧
      (B.retention.AlongFree fun z => q.project (J.inputAt K later z) = I.inputAt E W.earlier (B.retention.project z)) ∧
      q.NoQuietStores ∧
      R.retention = W.retention.compose q ∧ R.clock = W.clock ∘ t ∧ R.earlier = later ∧
      B.retention.ReplayedBy B.clock q W R ∧
      (R.extend B.suffix).retention.Closed (R.extend B.suffix).clock ∧
      (R.extend B.suffix).retention.NoQuietStores ∧ (R.extend B.suffix).retention.Passive ∧
      ∀ᶠ a in atTop, (R.extend B.suffix).index a = W.index (B.index a) := by
  obtain ⟨here, pairs⟩ := closedB.frontStage_pairs
  obtain ⟨J, later, q, t, qclosed, room, ins, slots, clock, maps, qquiet, replay⟩ :=
    Retention.Closed.replayed_blocks here pairs W
  have compClosed : (W.retention.compose q).Closed (W.clock ∘ t) :=
    Retention.Closed.compose_closed solved closedW qclosed
  obtain ⟨R, ret, rclock, rearlier, rep⟩ := replay compClosed.starts
  have quietQ : q.NoQuietStores := qquiet quietB
  have closedR : (R.extend B.suffix).retention.Closed (R.extend B.suffix).clock := by
    change R.retention.Closed R.clock
    rw [ret, rclock]
    exact compClosed
  have quietR : (R.extend B.suffix).retention.NoQuietStores := by
    change R.retention.NoQuietStores
    rw [ret]
    exact Retention.NoQuietStores.compose quietW quietQ qclosed
  have index : ∀ᶠ a in atTop, (R.extend B.suffix).index a = W.index (B.index a) := by
    obtain ⟨N, late⟩ := eventually_atTop.mp clock
    filter_upwards [eventually_ge_atTop N] with a ha
    rw [Segment.extend_index]
    change R.clock (J.indexAt K later (K.indexAt V B.earlier a)) =
      W.clock (I.indexAt E W.earlier (B.clock (K.indexAt V B.earlier a)))
    rw [rclock, Function.comp_apply]
    congr 1
    exact late _ (le_trans ha ((Endpoint.indexAt_strictMono B.earlier).id_le a))
  exact ⟨J, later, q, t, R, qclosed, room, ins, slots, clock, maps, quietQ, ret, rclock, rearlier, rep,
    closedR, quietR, closedR.passive, index⟩

#print axioms Segment.replayed_on_block

end Hilbert16.CleanRoom
