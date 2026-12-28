import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExplicitCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # An independent transverse input at the selected physical points -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- The transverse argument is adjoined by a passive retest and
identified with the old field by a regular solve. This leaves an
independent argument for the ambient Taylor derivatives.
Source: `05-elimination.tex:233–245,264–281`. -/
structure ScheduledCoordinateOpening (D : ScheduledPreparedEndpoint source)
    (w : Fin (D.d + 1)) where
  extension : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors)
  free : Fin D.k ↪o Fin extension.freeCount
  retest : ScheduledCurrentChart D extension free
  clock : extension.subsequence = id
  size : retest.result.n = 1 + D.n
  count : retest.result.m = D.m
  inputs : retest.result.k = D.k
  axis : Fin retest.result.n
  first : axis.val = 0
  centered : retest.result.b axis = 0
  fresh : axis ∉ range retest.paired.ordinary
  solved : ScheduledExplicitCoordinate retest.result (retest.paired.slot w) axis

theorem ScheduledCurrentRetest.open_coordinate (current : ScheduledCurrentRetest D)
    (laws : ScheduledPreparedRouteLaws source) (w : Fin (D.d + 1)) (transverse : ScheduledTransverse D w)
    (limit : Tendsto (scheduledSamples D w) atTop (𝓝 0)) :
    Nonempty (ScheduledCoordinateOpening D w) := by
  obtain ⟨S, f, W, j, clock, size, count, inputs, first, centered, fresh, cal⟩ :=
    current.passive_ratio _ 0 limit
  have old := transverse.retained W.paired W.history.2.1 (W.history.1.arrays w).limits
  have samples : W.paired.ExactSamples W.selected := by
    have h := W.samples
    rwa [clock, Function.id_comp] at h
  have eq (a : ℕ) :
      (W.result.slots (W.paired.slot w)).value (W.result.anchors.point a) =
        W.result.anchors.point a (Fin.castAdd W.result.k j) := by
    rw [samples.scalar]
    exact (cal a).symm.trans (zero_add _)
  have before : j.val + 1 < W.result.n := by
    obtain ⟨_, _, z, _⟩ := transverse
    have := z.isLt
    omega
  obtain ⟨G⟩ := old.solve_coordinate laws W.graph j before centered eq
  exact ⟨⟨S, f, W, clock, size, count, inputs, j, first, centered, fresh, G⟩⟩

namespace ScheduledCoordinateOpening

variable {w : Fin (D.d + 1)} (U : ScheduledCoordinateOpening D w)

def selected : ℕ → ℕ := U.retest.selected ∘ U.solved.chart.subsequence

theorem strict : StrictMono U.selected := U.retest.strict.comp U.solved.chart.strictMono

theorem samples : U.retest.paired.ExactSamples U.retest.selected := by
  have h := U.retest.samples
  rwa [U.clock, Function.id_comp] at h

theorem dimension : U.solved.result.n = D.n := by
  have size := U.size
  have count := U.solved.size
  omega

theorem index : U.solved.result.chain.index = D.chain.index ∘ U.selected := by
  refine U.solved.index.trans ?_
  funext a
  exact U.samples.clock _

theorem uncut (old : D.NoCut) : U.solved.result.NoCut :=
  U.solved.uncut (U.retest.history.noCut old)

theorem through (old : D.chain.Through) : U.solved.result.chain.Through :=
  U.solved.hit (U.samples.through old)

theorem prior : ScheduledRebasedStart U.extension U.solved.result :=
  U.retest.start.of_initial U.solved.initial

theorem hit (a : ℕ) :
    U.retest.paired.project (U.solved.chart.map (U.solved.result.anchors.point a)) =
      D.anchors.point (U.selected a) := by
  rw [U.solved.anchors, U.solved.chart.exact_hit]
  exact U.samples.hit _

theorem blocks (old : D.NoCut) :
    U.solved.result.SendsBalls U.retest.result U.solved.chart.map U.solved.chart.subsequence := by
  obtain ⟨i, mem⟩ := U.solved.position
  exact U.solved.result.chain.suffix_balls (U.uncut old)
    ⟨_, i, U.solved.chart.map, U.solved.chart.subsequence, U.solved.chart.strictMono⟩ mem

theorem coordinate (a : ℕ) :
    packetOrdinaryInput (U.solved.result.anchors.point a) U.solved.axis =
      scheduledSamples D w (U.selected a) := by
  have eq := U.solved.equation _ (U.solved.result.anchors.admissible a)
  refine eq.symm.trans ?_
  rw [U.solved.anchors, U.solved.chart.exact_hit]
  exact U.samples.scalar _ _

end ScheduledCoordinateOpening

#print axioms ScheduledCurrentRetest.open_coordinate
#print axioms ScheduledCoordinateOpening.dimension
#print axioms ScheduledCoordinateOpening.index
#print axioms ScheduledCoordinateOpening.uncut
#print axioms ScheduledCoordinateOpening.through
#print axioms ScheduledCoordinateOpening.prior
#print axioms ScheduledCoordinateOpening.hit
#print axioms ScheduledCoordinateOpening.blocks
#print axioms ScheduledCoordinateOpening.coordinate

end Hilbert16.CleanRoom.Route
