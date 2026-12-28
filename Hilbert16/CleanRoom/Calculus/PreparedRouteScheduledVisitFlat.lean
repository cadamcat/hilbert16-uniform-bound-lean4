import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorOrder
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLaterWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitInverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.PrefixSupport
/-! # Realized monomials at an unchanged earlier occurrence -/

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

open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

variable {R} {j : Fin (E.d+1)} {h : R.Request j V.width.value}
    {D : (at_active h).Supply} {I : (at_active h).Occurrence D} (J : Visit I)

theorem moves : Tendsto D.paired.project J.result.sourceFilter E.sourceFilter := by
  have move := D.paired.project_source D.history.1
  have send := (selected_moves D.chart (uncut_chart D) _ (D.strict.comp J.strict)).2
  exact (ScheduledComparedLift.before D.base h.uncut).comp (move.comp send)

theorem slot : ∀ᶠ x in J.result.sourceFilter,
    J.past.centerSum x = (E.slots j).value (D.paired.project x) := by
  have read := I.read (D.base.uncut h.uncut) (uncut_chart D)
  have send := (selected_moves D.chart (uncut_chart D) _ (D.strict.comp J.strict)).2
  filter_upwards [send.eventually read, J.moves.eventually h.represents] with x eq rep
  rw [rep]
  exact congrArg (total (Y := Y) (i := i) (p := p) (l := l)) eq.self_of_nhds

theorem earlier_width {μ : FlagExponent I.position.before.m} (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent)) :
    ∀ x ∈ J.result.field.core.realDomain,
      J.result.field.monomial D.exponent x =
      J.past.position.before.field.monomial μ (J.past.position.input x) := by
  obtain ⟨ν, _, read, eq⟩ := scheduled_later_width (E := D.chart) I.position I.member pos
  have matchExp : ν = D.exponent := by
    have coeff := eq_of_heq (eq.symm.trans same)
    rw [← exponentOfCoordinates_coordinates _ ν, coeff, exponentOfCoordinates_coordinates]
  subst ν
  exact read

theorem price_width : ∀ᶠ a in atTop, V.width.value (R.clock (J.index a)) ^ 2 ≤
    J.result.field.monomial D.exponent (J.result.anchors.point a) := by
  exact scheduled_floor_lower (δ := fun a => V.width.value (R.clock (J.index a)))
    (fun _ => V.width.positive _) (V.width.tends_zero.comp (R.strict.comp J.strict_index).tendsto_atTop)
    D.positive (D.ratio.comp J.strict.tendsto_atTop)

theorem below (G : ScheduledLeading E j) (small : FloorNegligible (alongFloor V.width R.clock R.strict) G.factor)
    (M : ℕ) :
    ∀ᶠ a in atTop, J.result.field.monomial (raiseExponent D.paired.node G.exponent) (J.result.anchors.point a) <
      J.result.field.monomial D.exponent (J.result.anchors.point a) ^ M := by
  filter_upwards [J.price_width, J.strict_index.tendsto_atTop.eventually (small (2*M+1)),
    (V.width.tends_zero.comp (R.strict.comp J.strict_index).tendsto_atTop).eventually (gt_mem_nhds one_pos)]
    with a le low unit
  let δ := V.width.value (R.clock (J.index a))
  have pos : 0 < δ := V.width.positive _
  have lt : G.factor (J.index a) < δ ^ (2*M) := by
    have bound : G.factor (J.index a) ≤ δ ^ (2*M+1) := (le_abs_self _).trans low
    rw [pow_succ] at bound
    exact bound.trans_lt (mul_lt_of_lt_one_right (pow_pos pos _) unit)
  rw [pow_mul] at lt
  have exactValue := (D.samples.read (D.s (J.t a))).monomial G.exponent
  have previous := J.projection a
  refine exactValue.trans_lt ?_
  change E.field.monomial G.exponent (D.paired.project (J.result.anchors.point a)) < _
  rw [previous]
  exact lt.trans_le (pow_le_pow_left₀ (pow_pos pos _).le le M)

end Terminal.Visit

#print axioms Terminal.Visit.moves
#print axioms Terminal.Visit.slot
#print axioms Terminal.Visit.earlier_width
#print axioms Terminal.Visit.price_width
#print axioms Terminal.Visit.below

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
