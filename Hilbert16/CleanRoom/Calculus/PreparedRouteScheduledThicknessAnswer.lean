import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledActiveSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRecords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthRatio
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.PrefixSupport
/-! # The first-order deferred response on a physical product -/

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

theorem flat (formation : ScheduledPreparedFormationOn source)
    {μ : FlagExponent I.position.before.m} (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent))
    (cap : ∀ᶠ x in J.result.sourceFilter, |J.past.centerSum x| ≤ |(J.result.slots w).value x|) :
    L.past.Flat (raiseExponent L.records.g.node μ) M := by
  have limit : Tendsto L.width L.result.sourceFilter (𝓝 0) :=
    (J.uncut.monomial_decay formation D.order).1.comp L.moves
  have u := ((tendsto_pi_nhds.mp U.retest.result.source_ordinary U.axis).comp L.send).abs
  have small := u.mul limit
  rw [mul_zero] at small
  refine squeeze_zero_norm' ?_ small
  filter_upwards [L.width_eq pos same, L.moves.eventually cap, L.equation, L.center_value]
    with x read bound eq same
  have hp : 0 < L.width x := Real.exp_pos _
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, read, same, abs_of_pos (pow_pos hp _)]
  rw [eq, abs_mul, abs_of_pos (pow_pos hp _), pow_succ] at bound
  rw [div_le_iff₀ (pow_pos hp _), mul_assoc, mul_comm (L.width x)]
  exact bound

include L in
set_option maxHeartbeats 1600000 in
/-- The order of the field error fixes the power of the
thickness graph. All inverse powers are determined before any
accuracy request, and the same chart works at every accuracy.
Source: `05-elimination.tex:636–658,710–729,936–968`. -/
theorem answer (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    {q N : ℕ} (S : Rows V q) (ready : R.Ready S (V.width.value ∘ R.clock) N)
    (z : Fin J.result.n) (last : z.val+1 = J.result.n)
    {μ : FlagExponent I.position.before.m} (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent))
    (cap : ∀ᶠ x in J.result.sourceFilter, |J.past.centerSum x| ≤ |(J.result.slots w).value x|)
    (small : FloorNegligible (alongFloor V.width J.past.clock J.past.strict) (scheduledSamples J.result w))
    (stationary : ∀ᶠ a in atTop, fderiv ℝ (J.result.slots w).value (J.result.anchors.point a)
      (Pi.single D.parameter 1) = 0) (k' a : ℕ) :
    Nonempty (Answer I μ M k' (4*(M+1)+2*N) a) := by
  obtain ⟨cost, X, bound⟩ := ready
  have size : J.result.n + J.result.k = E.n + E.k + 1 := D.size
  have le : E.k ≤ J.result.k := by
    change D.base.result.k ≤ D.chart.k
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding D.paired.free.toEmbedding
  have degree := h.degree
  have eq := h.size
  have count := X.cardinal
  have sameDegree := L.degree
  have sameCount := L.count
  exact ⟨⟨L.result, L.past, L.records, L.graph, L.uncut, L.family all, by omega, by omega,
    L.flat laws.formation pos same cap, L.paid (J.paid cost), q, S, by omega,
    L.conditioned S laws.formation z last (J.inverse S X bound), L.accurate a,
    L.response S laws.formation z last small stationary a, L.records.prefixes L.uncut k'⟩⟩


end Terminal.Visit.Thin

#print axioms Terminal.Visit.Thin.flat
#print axioms Terminal.Visit.Thin.answer

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
