import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScale
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDisplacedRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturnedFinish
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalSlope
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTerminalWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Using the deferred assertion at the transverse floor -/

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


namespace Terminal

variable {T₀ : Terminal V}

namespace Promotion.Realization

variable {Q : T₀.Promotion} {I : Q.Earlier} (X : Realization I)

def supply (all : ScheduledRebaseFamilies source) : T₀.Supply :=
  ⟨Q.base, Q.kept, Q.endpoint, Q.retention, Q.matched, Q.hit, Q.family all, Q.parameter,
    Q.extra, Q.dimension, X.s, X.strict, Q.factor, Q.positive, X.exponent, X.positive, X.limit⟩

def returned {all : ScheduledRebaseFamilies source} {R}
    (J : Records (T₀ := T₀) (D := X.supply all) I (E := E) R) : Returned X R :=
  ⟨J.t, J.strict, J.clock, J.g, J.pass, J.reads, J.project, J.fresh⟩

end Promotion.Realization

set_option maxHeartbeats 2000000 in
/-- Finish the pending visible center. The calibrated floor is
chosen only after the active terminal chart, and record accuracy
only after its inverse power for the requested field tolerance.
Source: `05-elimination.tex:636–658,836–868`. -/
theorem Deferred.promoted (deferred : T₀.Deferred)
    (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (uncut : H.endpoint.NoCut) (floor : V.TransverseFloor)
    (small : FloorNegligible V.width (scheduledSamples V.lower V.slot))
    (high : 1 < p) (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0) :
    ∃ (E : ScheduledPreparedEndpoint source) (R : V.Past E) (Z : R.Lift),
      Z.reduced.limit.value Z.result.b ≠ 0 := by
  obtain ⟨Q⟩ := T₀.promote laws floor
  obtain ⟨I, aligned⟩ := Q.position.aligned_insertion Q.matched (Q.base.uncut T₀.uncut) Q.extra
  obtain ⟨X⟩ := Promotion.realize I laws.formation high floor
  obtain ⟨N, solve⟩ := deferred (X.supply all) I aligned (Q.μ (E := X.change.result) X.projection)
    (Q.strict_width (E := X.change.result) X.projection) X.coefficients (2*l) (p+1)
  obtain ⟨Y₁⟩ := solve ((4*N+4+(p+1))+4*N)
  let J := X.returned (all := all) Y₁.records
  obtain ⟨β, K, cost, cap⟩ := Y₁.charges
  have denom := (Y₁.past.denominators_of_charges Y₁.uncut cost).change
    (Eventually.of_forall Y₁.records.positive) cap
  obtain ⟨L, nonneg, error⟩ := Y₁.accuracy
  exact ⟨_, Y₁.past, J.finish Y₁.rows laws uncut floor small high multiple hl an coeff top
    Y₁.graph Y₁.uncut Y₁.family Y₁.degree Y₁.size denom Y₁.inverse Y₁.records.active Y₁.count
    Y₁.flat Y₁.derivative nonneg error⟩

end Terminal

#print axioms Terminal.Promotion.Realization.supply
#print axioms Terminal.Promotion.Realization.returned
#print axioms Terminal.Deferred.promoted

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
