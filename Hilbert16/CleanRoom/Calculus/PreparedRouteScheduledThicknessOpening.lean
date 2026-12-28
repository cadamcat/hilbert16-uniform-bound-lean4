import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The fitted input and the transverse graph on one selection -/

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

/-- The new input is independent of every older ordinary and free
input before imposing the transverse graph. The width is the
original monomial, evaluated at the new arguments.
Source: `05-elimination.tex:233–269,345–352,387–400`. -/
structure ScheduledThicknessOpening (D : ScheduledPreparedEndpoint source)
    (w : Fin (D.d + 1)) (ν : FlagExponent D.m) (c : ℝ) where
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
  calibration : ∀ a, c + packetOrdinaryInput (retest.result.anchors.point a) axis =
    scheduledSamples D w (retest.selected a) / D.field.monomial ν (D.anchors.point (retest.selected a))
  solved : ScheduledThicknessGraph retest.result (retest.paired.slot w)
    (raiseExponent retest.paired.node ν) c axis

theorem ScheduledCurrentRetest.open_thickness (current : ScheduledCurrentRetest D)
    (laws : ScheduledPreparedRouteLaws source) (w : Fin (D.d + 1)) (transverse : ScheduledTransverse D w)
    (ν : FlagExponent D.m) (positive : 0 < ν) (c : ℝ)
    (limit : Tendsto (fun a => scheduledSamples D w a / D.field.monomial ν (D.anchors.point a))
      atTop (𝓝 c)) : Nonempty (ScheduledThicknessOpening D w ν c) := by
  obtain ⟨S, f, W, j, clock, size, count, inputs, first, centered, fresh, cal⟩ :=
    current.passive_ratio _ c limit
  have old := transverse.retained W.paired W.history.2.1 (W.history.1.arrays w).limits
  have strict : 0 < raiseExponent W.paired.node ν := by
    have h := raiseExponent_strictMono W.paired.node positive
    change raiseExponentAdd W.paired.node 0 < raiseExponent W.paired.node ν at h
    rwa [map_zero] at h
  have samples : W.paired.ExactSamples W.selected := by
    have h := W.samples
    rwa [clock, Function.id_comp] at h
  have eq (a : ℕ) :
      (W.result.slots (W.paired.slot w)).value (W.result.anchors.point a) =
        (c + packetOrdinaryInput (W.result.anchors.point a) j) *
          W.result.field.monomial (raiseExponent W.paired.node ν) (W.result.anchors.point a) := by
    rw [samples.scalar, cal a, (samples.read a).monomial, samples.hit]
    have pos : 0 < D.field.monomial ν (D.anchors.point (W.selected a)) := Real.exp_pos _
    exact (div_mul_cancel₀ _ pos.ne').symm
  obtain ⟨G⟩ := old.solve_thickness laws W.graph _ strict c j eq
  exact ⟨⟨S, f, W, clock, size, count, inputs, j, first, centered, fresh, cal, G⟩⟩

namespace ScheduledThicknessOpening

variable {w : Fin (D.d + 1)} {ν : FlagExponent D.m} {c : ℝ} (U : ScheduledThicknessOpening D w ν c)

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

end ScheduledThicknessOpening

#print axioms ScheduledCurrentRetest.open_thickness
#print axioms ScheduledThicknessOpening.dimension
#print axioms ScheduledThicknessOpening.index
#print axioms ScheduledThicknessOpening.uncut
#print axioms ScheduledThicknessOpening.through
#print axioms ScheduledThicknessOpening.prior
#print axioms ScheduledThicknessOpening.hit

end Hilbert16.CleanRoom.Route
