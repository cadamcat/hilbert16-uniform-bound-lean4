import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessPrice
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessPull
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRecords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessSample
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessTrack
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitRecords
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.Retest.PrefixSupport
/-! # The inverse column on the first-order deferred chart -/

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

variable {q N : ℕ} (S : Rows V q)

theorem conditioned (formation : ScheduledPreparedFormationOn source)
    (z : Fin J.result.n) (last : z.val+1 = J.result.n)
    (old : J.past.WithParameter S D.parameter J.records.ρ N) :
    L.past.WithParameter S L.records.ξ L.records.ρ (4*(M+1)+N) := by
  obtain ⟨K, pos, on⟩ := L.recover formation z last
  obtain ⟨B, positive, lower⟩ := old
  refine ⟨K*B, mul_pos pos positive, ?_⟩
  filter_upwards [L.grows.tendsto_atTop.eventually lower, on, L.observation S] with a first second read
  refine ⟨L.records.positive a, fun v => ?_⟩
  obtain ⟨x, fixed, zero, eq, cap⟩ := first.2 v
  obtain ⟨d, held, keep, hit, bound⟩ := second x fixed
  refine ⟨d, held, keep.trans zero, (read d).trans ?_, ?_⟩
  · rw [hit]
    exact eq
  · have hp := L.records.positive a
    refine bound.trans ((mul_le_mul_of_nonneg_left cap (by positivity)).trans_eq ?_)
    change K * (L.records.ρ a ^ (4*(M+1)))⁻¹ * (B * (L.records.ρ a ^ N)⁻¹ * ‖v‖) = _
    rw [pow_add, mul_inv]
    ring

open private identity_row from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitRecords

private theorem at_one {m : ℕ} (j : Fin m) : (Pi.single j 1 : Space m) j = 1 := by
  rw [Pi.single_eq_same]

private theorem column_norm {m : ℕ} (j : Fin m) : ‖(Pi.single j 1 : Space m)‖ ≤ 1 := by
  rw [Pi.norm_single, norm_one]

set_option maxHeartbeats 1500000 in
/-- Fixing the original physical variables and varying the
inserted input moves exactly its own retained coordinate. The
additional thickness entry has arbitrarily small derivative.
Source: `05-elimination.tex:636–658,710–729,936–968`. -/
theorem response (formation : ScheduledPreparedFormationOn source)
    (z : Fin J.result.n) (last : z.val+1 = J.result.n)
    (small : FloorNegligible (alongFloor V.width J.past.clock J.past.strict) (scheduledSamples J.result w))
    (stationary : ∀ᶠ a in atTop, fderiv ℝ (J.result.slots w).value (J.result.anchors.point a)
      (Pi.single D.parameter 1) = 0) (a : ℕ) :
    L.past.Response S L.records.ξ (Pi.single (L.records.g.position I.parameter) 1) L.records.ρ a := by
  obtain ⟨K, _, lift⟩ := L.recover formation z last
  have add := U.added_response formation J.uncut D.order
  have fixed : ScheduledFrozen J.result (Pi.single D.parameter 1) :=
    (ScheduledWidthProjection.single D.paired D.extra).1
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [lift, L.observation S, L.grows.tendsto_atTop.eventually (J.observe_constant S),
    L.derivative, L.grows.tendsto_atTop.eventually stationary, L.strict.tendsto_atTop.eventually add,
    L.negligible small a] with b recover observe orig read zero bound low
  obtain ⟨d, held, unit, hit, _⟩ := recover _ fixed
  refine ⟨d, held, unit.trans (at_one D.parameter), (observe d).trans ?_, ?_⟩
  · rw [hit]
    exact orig.1
  have cap : |L.push b d U.added| ≤ L.records.ρ b ^ a := by
    refine (bound d ?_ ?_).trans low
    · change ‖L.back b d‖ ≤ 1
      rw [hit]
      exact column_norm D.parameter
    · change fderiv ℝ (J.result.slots w).value (J.result.anchors.point (L.clock b)) (L.back b d) = 0
      rw [hit]
      exact zero
  have on := read d
  rw [hit, orig.2] at on
  have eq : J.records.g.position I.parameter = I.parameter := identity_row _
  rw [eq] at on
  intro i _
  rw [one_mul]
  exact L.response_bound b d on (pow_pos (L.records.positive b) _).le cap i


end Terminal.Visit.Thin

#print axioms Terminal.Visit.Thin.conditioned
#print axioms Terminal.Visit.Thin.response

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
