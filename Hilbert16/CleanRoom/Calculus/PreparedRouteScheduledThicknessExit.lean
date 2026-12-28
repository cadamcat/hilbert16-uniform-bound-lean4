import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirectBoth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFresh
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessAnswer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitFlat
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitInverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A regular transverse reading at a realized floor -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


namespace Terminal.Visit

open private fresh_before_last from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayDirectBoth

variable {R} {j : Fin (E.d+1)} {h : R.Request j V.width.value}
    {D : (at_active h).Supply} {I : (at_active h).Occurrence D} (J : Visit I) {w : Fin (E.d+1)}

theorem reading (transverse : ScheduledTransverse E w)
    (tiny : FloorNegligible (alongFloor V.width R.clock R.strict) (scheduledSamples E w))
    (cap : ∀ᶠ x in E.sourceFilter, |R.centerSum x| ≤ |(E.slots w).value x|) :
    let i := D.paired.slot w
    ScheduledTransverse J.result i ∧
    (∀ᶠ x in J.result.sourceFilter, |J.past.centerSum x| ≤ |(J.result.slots i).value x|) ∧
    FloorNegligible (alongFloor V.width J.past.clock J.past.strict) (scheduledSamples J.result i) ∧
    (∀ᶠ a in atTop, fderiv ℝ (J.result.slots i).value (J.result.anchors.point a)
      (Pi.single D.parameter 1) = 0) ∧
    ∃ z : Fin J.result.n, z.val+1 = J.result.n ∧ D.parameter ≠ Fin.castAdd J.result.k z := by
  intro i
  have before : ScheduledTransverse D.base.result w := transverse
  have after := before.retained D.paired D.history.2.1 (D.history.1.arrays w).limits
  have old := D.base.uncut h.uncut
  have good := uncut_chart D
  have pull := (selected_moves D.chart good _ (D.strict.comp J.strict)).2
  refine ⟨after, ?_, ?_, ?_, ?_⟩
  · filter_upwards [J.slot, J.moves.eventually cap, J.moves.eventually h.represents,
      pull.eventually (D.paired.source_readings D.history.1 old good)] with x read estimate rep on
    exact (congrArg (fun r : ℝ => |r|) (read.trans rep)).trans_le
      (estimate.trans_eq (congrArg (fun r : ℝ => |r|) (on.self_of_nhds.value w).symm))
  · intro N
    filter_upwards [J.strict_index.tendsto_atTop.eventually (tiny N)] with a le
    have eq : scheduledSamples J.result i a = scheduledSamples E w (J.index a) :=
      (D.samples.scalar (D.s (J.t a)) w).trans (congrArg (E.slots w).value (D.kept _))
    exact (congrArg norm eq).trans_le le
  · have zero := D.paired.fresh_slot D.history.1 old good D.extra w
    exact (J.result.near_self.tendsto_source strictMono_id).eventually (pull.eventually zero)
  · obtain ⟨_, _, z, last, _⟩ := after
    exact ⟨z, last, (fresh_before_last _ D.history.2.1 before D.extra z last).symm⟩

end Terminal.Visit

variable {R} {j : Fin (E.d+1)} (h : R.Request j V.width.value)

set_option maxHeartbeats 1500000 in
/-- Make the last regular change at the realized floor. The
active terminal chart has been chosen before any realization.
Source: `05-elimination.tex:636–658,710–729,936–968`. -/
theorem Request.regular (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    {w : Fin (E.d+1)} (transverse : ScheduledTransverse E w)
    (tiny : FloorNegligible (alongFloor V.width R.clock R.strict) (scheduledSamples E w))
    (cap : ∀ᶠ x in E.sourceFilter, |R.centerSum x| ≤ |(E.slots w).value x|) :
    (Terminal.at_active h).Deferred := by
  intro D I _ μ positive matchExp M k'
  obtain ⟨J⟩ := Terminal.visit I (fun _ => rfl)
  obtain ⟨q, S, N, ready⟩ := h.ready
  obtain ⟨regular, bound, small, zero, z, last, off⟩ := J.reading transverse tiny cap
  have current := J.family _ rfl J.graphRecipe J.uncut
  obtain ⟨U⟩ := current.first_thickness laws regular small D.order ⟨2, J.price_width⟩ M
  obtain ⟨L⟩ := Terminal.Visit.thin (J := J) U z last off
  exact ⟨4*(M+1)+2*N, L.answer laws all S ready z last positive matchExp bound small zero k'⟩

#print axioms Terminal.Visit.reading
#print axioms Request.regular

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
