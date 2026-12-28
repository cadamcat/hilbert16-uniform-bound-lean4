import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorOrder
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitFlat
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.PrefixSupport
/-! # An immediate exit in the deferred assertion -/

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

variable {R} {j : Fin (E.d+1)} {h : R.Request j V.width.value}
    {D : (at_active h).Supply} {I : (at_active h).Occurrence D} (J : Visit I)

theorem factor (G : ScheduledLeading E j) :
    ∀ᶠ x in J.result.sourceFilter,
      J.result.field.monomial (raiseExponent D.paired.node G.exponent) x =
      E.field.monomial G.exponent (D.paired.project x) := by
  have move := (selected_moves D.chart (uncut_chart D) _ (D.strict.comp J.strict)).2
  filter_upwards [move.eventually (D.paired.source_readings D.history.1
    (D.base.uncut h.uncut) (uncut_chart D))] with x on
  exact on.self_of_nhds.monomial G.exponent

private theorem divide {a b c d e f : ℝ} (read : e = a) (eq : c = b) (same : d = f)
    (pos : 0 < b) : a / b * (c / d) = e / f := by
  rw [eq, read, same]
  exact div_mul_div_cancel₀ pos.ne'

set_option maxHeartbeats 1000000 in
theorem flat (formation : ScheduledPreparedFormationOn source) (stop : R.Stopped j)
    {μ : FlagExponent I.position.before.m} (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent))
    (M : ℕ) : J.past.Flat μ M := by
  rcases stop with zero | ⟨G, small⟩
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [J.slot, J.moves.eventually (scheduled_slot_zero h.uncut j zero)] with x read vanish
    rw [read, vanish, zero_div]
  have first := (G.limit formation h.uncut).comp J.moves
  have last := scheduled_floor_division J.uncut formation M (J.below G small M)
  have both := first.mul last
  rw [mul_zero] at both
  refine both.congr' ?_
  filter_upwards [J.slot, J.factor G, J.uncut.source_inside] with x read eq hx
  exact divide read eq (congrArg (· ^ M) (J.earlier_width pos same x hx)) (Real.exp_pos _)

end Terminal.Visit

variable {R} {j : Fin (E.d+1)} (h : R.Request j V.width.value)

/-- Formal zero and an invisible leading factor require no
further thickness equation. One selected chart works for every
accuracy and field tolerance.
Source: `05-elimination.tex:636–658,687–705,984–1016`. -/
theorem Request.stopped (formation : ScheduledPreparedFormationOn source) (stop : R.Stopped j) :
    (Terminal.at_active h).Deferred := by
  intro D I _ μ positive matchExp M k'
  obtain ⟨J⟩ := Terminal.visit I (fun _ => rfl)
  obtain ⟨q, S, N, ready⟩ := h.ready
  exact ⟨2*N, fun a => J.answer a S ready (J.flat formation stop positive matchExp M)⟩

#print axioms Terminal.Visit.factor
#print axioms Terminal.Visit.flat
#print axioms Request.stopped

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
