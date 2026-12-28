import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleCompose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessPrice
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRecords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessSample
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitFlat
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The realized width at the earlier thickness input -/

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


namespace Terminal.Visit.Thin

variable {R} {j : Fin (E.d+1)} {h : R.Request j V.width.value}
    {D : (at_active h).Supply} {I : (at_active h).Occurrence D}
    {J : Visit I} {w : Fin (J.result.d+1)} {M : ℕ}
    {U : ScheduledThicknessOpening J.result w ((M+1) • D.exponent) 0}
    (L : Thin J U)

def projected (x : Space (L.result.n+L.result.k)) := U.ratioGraph.projection U.retest.paired x

theorem send : Tendsto U.solved.chart.map L.result.sourceFilter U.retest.result.sourceFilter :=
  (U.ratioGraph.inputs (U.retest.history.noCut J.uncut)).comp
    (selected_moves _ (U.uncut J.uncut) _ L.strict).2

theorem moves : Tendsto (L.projected) L.result.sourceFilter J.result.sourceFilter :=
  (U.retest.paired.project_source U.retest.history.1).comp L.send

theorem project_input :
    ∀ᶠ x in L.result.sourceFilter, L.passage.paired.project (L.past.position.input x) =
      J.past.position.input (L.projected x) :=
  (L.send.eventually L.passage.germ).mono fun _ on => on.self_of_nhds

theorem center_value :
    ∀ᶠ x in L.result.sourceFilter, L.past.centerSum x = J.past.centerSum (L.projected x) := by
  filter_upwards [L.project_input] with x eq
  have read := (J.past.paired.comp_project L.passage.paired (L.past.position.input x)).trans
    (congrArg J.past.paired.project eq)
  exact congrArg (total (Y := Y) (i := i) (p := p) (l := l)) read

def width (x : Space (L.result.n+L.result.k)) :=
  J.result.field.monomial D.exponent (L.projected x)

theorem width_eq {μ : FlagExponent I.position.before.m} (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent)) :
    ∀ᶠ x in L.result.sourceFilter, L.past.position.before.field.monomial (raiseExponent L.records.g.node μ)
      (L.past.position.input x) = L.width x := by
  have send := (L.result.chain.suffix_balls L.uncut L.past.position L.past.member).tendsto_source
    L.past.position.strict
  filter_upwards [send.eventually L.records.reads, L.project_input, L.moves.eventually J.uncut.source_inside]
    with x read hit on
  refine (read.self_of_nhds.monomial μ).trans ?_
  exact (congrArg (I.position.before.field.monomial μ) hit).trans (J.earlier_width pos same _ on).symm

theorem equation :
    ∀ᶠ x in L.result.sourceFilter, (J.result.slots w).value (L.projected x) =
      packetOrdinaryInput (U.solved.chart.map x) U.axis * L.width x ^ (M+1) := by
  have read := U.retest.paired.source_readings U.retest.history.1 J.uncut
    (U.retest.history.noCut J.uncut)
  filter_upwards [L.send.eventually read, L.uncut.source_inside] with x germ inside
  refine (germ.self_of_nhds.value w).symm.trans ((U.solved.equation x inside).trans ?_)
  rw [zero_add]
  exact congrArg (packetOrdinaryInput (U.solved.chart.map x) U.axis * ·)
    ((germ.self_of_nhds.monomial ((M+1) • D.exponent)).trans
      (scheduled_monomial_power J.result D.exponent (M+1) (L.projected x)))


end Terminal.Visit.Thin

#print axioms Terminal.Visit.Thin.send
#print axioms Terminal.Visit.Thin.moves
#print axioms Terminal.Visit.Thin.project_input
#print axioms Terminal.Visit.Thin.center_value
#print axioms Terminal.Visit.Thin.width_eq
#print axioms Terminal.Visit.Thin.equation

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
