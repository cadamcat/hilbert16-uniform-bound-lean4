import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturnedClose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturnedInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The final visible promotion after a deferred return -/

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


namespace Terminal.Promotion.Returned

variable {T₀ : Terminal V} {Q : T₀.Promotion} {I : Q.Earlier} {X : Realization I}
  {R} (J : Returned X R) {q N : ℕ} (S : Rows V q) {ξ : Fin (E.n+E.k)}

theorem response_le {u v : ℕ} (le : u ≤ v) (response : R.Response S ξ (Pi.single J.η 1) J.ρ v) :
    R.Response S ξ (Pi.single J.η 1) J.ρ u := by
  obtain ⟨K, pos, on⟩ := response
  refine ⟨K, pos, ?_⟩
  filter_upwards [on, J.width_small.eventually (ge_mem_nhds one_pos)] with a h small
  obtain ⟨d, held, unit, zero, bound⟩ := h
  exact ⟨d, held, unit, zero, fun i hi => (bound i hi).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (J.width_pos a).le small le) pos.le)⟩

set_option maxHeartbeats 1800000 in
/-- The inverse power is fixed before requesting the accuracy
of the lower chart. The error in the original records and their
response at fixed physical input are tested on the same samples.
Source: `05-elimination.tex:636–658,836–868`. -/
theorem finish (laws : ScheduledPreparedRouteLaws source) (uncut : H.endpoint.NoCut)
    (floor : V.TransverseFloor) (small : FloorNegligible V.width (scheduledSamples V.lower V.slot))
    (high : 1 < p) (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (graph : E.GraphRecipe) (ok : E.NoCut) (family : ScheduledRetestFamily E)
    (degree : E.n ≤ n+1) (size : E.n+E.k = n+k+1)
    (denom : R.Denominators J.ρ) (conditioned : R.WithParameter S ξ J.ρ N)
    (active : ∀ i, ξ ≠ Fin.natAdd E.n (E.oldFree i)) (count : q+1+k₀ = E.n+E.k)
    (flat : R.Flat J.μ (2*l))
    (response : R.Response S ξ (Pi.single J.η 1) J.ρ ((4*N+4+(p+1))+4*N))
    {K : ℝ} (pos : 0 ≤ K) (accuracy : ∀ᶠ a in atTop, dist
      (I.paired.project (J.g.project (R.position.input (E.anchors.point a))))
      (T₀.center (Q.base.index (X.s (J.t a)))) ≤ K * J.ρ a ^ ((4*N+4+(p+1))+4*N) ∧
      dist (R.position.input (E.anchors.point a) J.η)
        (Q.endpoint.anchors.point (X.s (J.t a)) Q.parameter) ≤ K * J.ρ a ^ ((4*N+4+(p+1))+4*N)) :
    ∃ Z : R.Lift, Z.reduced.limit.value Z.result.b ≠ 0 := by
  have bound := accuracy.mono fun a h => J.reference_error a h.1 h.2
  obtain ⟨U, same, regular, eq, index, inputs⟩ := J.open_reference laws floor ok graph family
    (J.discrepancy pos (by omega) bound)
  obtain ⟨L, large, close⟩ := J.target_bound high floor
  refine U.finish_promotion S laws uncut graph ok denom conditioned degree size same high multiple hl
    an coeff top J.width_pos J.width_small J.visible small regular J.positive eq flat index J.fresh
    active count (J.response_le S (by omega) response) pos ?_ large close
  rw [inputs]
  exact bound

end Terminal.Promotion.Returned

#print axioms Terminal.Promotion.Returned.response_le
#print axioms Terminal.Promotion.Returned.finish

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
