import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedDeferred
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedParent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotFloorRegular
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitStopped
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # The inherited floor after a higher transverse split -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)


open scoped Topology

variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


open ScheduledEvenCenter.VisibleCall.Past

variable {P₀ : V'.Past H.endpoint}


set_option maxHeartbeats 1300000 in
theorem pending_floor (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (task : P₀.Request i V'.width.value)
    (leading : Visible (alongFloor V'.width P₀.clock P₀.strict) G.factor)
    (C : U.Center (alongFloor V'.width P₀.clock P₀.strict))
    (floor : C.call.width.value = C.parent.value)
    (tiny : FloorNegligible C.call.width C.call.line.transverse)
    {T₀ : Terminal C.call} (lower : T₀.Deferred) :
    ∃ T₁ : Terminal V', T₁.Deferred := by
  obtain ⟨a, _, cap⟩ := leading
  have lead : ∀ᶠ j in atTop, (V'.width.value ∘ P₀.clock) j ^ a ≤ G.factor j := by
    filter_upwards [cap] with j h
    exact h.trans_eq (abs_of_pos (show 0 < G.factor j from Real.exp_pos _))
  obtain ⟨q, Y₀, N, ready⟩ := task.ready
  obtain ⟨Q, clock, read, bound⟩ := U.enter_ready Y₀ task.uncut ready lead
  have good := U.uncut task.uncut
  have inherited : C.call.width.value = V'.width.value ∘ Q.clock ∘ C.call.line.clock := by
    rw [clock]
    exact floor
  have next : Q.Ready Y₀ (V'.width.value ∘ Q.clock) N := by
    rw [clock]
    exact bound
  obtain ⟨β, c, paid, low⟩ := next.1
  obtain ⟨S⟩ := T₀.parent Q laws.formation good paid inherited C.high tiny
  refine ⟨_, S.deferred laws all good task.degree task.size Y₀ next low ?_
    (fun _ pos le => Nat.dvd_factorial pos le) (Nat.factorial_pos p) U.analytic U.coefficient U.top lower⟩
  have le : ∀ᶠ x in U.chain.endpoint.sourceFilter,
      |U.chain.endpoint.field.monomial G.exponent x| ≤ 1 :=
    good.source_test fun W => monomial_eventually_le U.chain.endpoint.field W G.nonnegative
  filter_upwards [U.scalar_entry task.uncut task.represents Q read, le] with x eq low
  rw [eq, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) low

set_option maxHeartbeats 1200000 in
/-- Each lower calculation is in smaller ordinary dimension.
Only a visible lower term can lead back to the same dimension,
in which case the directional order has decreased.
Source: `05-elimination.tex:636–673,710–729,790–816,870–898`. -/
theorem floor_from_lower
    (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (task : P₀.Request i V'.width.value) (order : G.Order p)
    (tiny : FloorNegligible V'.width (scheduledSamples V'.lower V'.slot))
    (leading : Visible (alongFloor V'.width P₀.clock P₀.strict) G.factor)
    (lower : ∀ (C : U.Center (alongFloor V'.width P₀.clock P₀.strict)),
      C.call.lower.GraphRecipe → C.call.lower.NoCut → ScheduledRetestFamily C.call.lower →
      Visible C.call.width (scheduledSamples C.call.lower C.call.slot) →
      Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) → Solved C.call)
    (deferred : ∀ (C : U.Center (alongFloor V'.width P₀.clock P₀.strict)),
      C.call.lower.GraphRecipe → C.call.lower.NoCut → ScheduledRetestFamily C.call.lower →
      FloorNegligible C.call.width (scheduledSamples C.call.lower C.call.slot) →
      Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) →
      ∃ T₀ : Terminal C.call, T₀.Deferred)
    (smaller : ∀ (D : ScheduledPreparedEndpoint source) (Q : V'.Past D) (h : Fin (D.d+1)),
      D.n ≤ n+1 → Q.Request h V'.width.value →
      ∀ (L : ScheduledLeading D h) (r : ℕ), r < p → L.Order r →
        Visible (alongFloor V'.width Q.clock Q.strict) L.factor →
        ∃ T₀ : Terminal V', T₀.Deferred) :
    ∃ T₀ : Terminal V', T₀.Deferred := by
  refine U.floor_step laws all task order tiny leading lower
    (fun one => U.simple_floor laws all task one tiny leading)
    (fun _ _ _ step stop => ⟨_, step.stopped laws.formation stop⟩) ?_ smaller
  intro C floor line negligible
  obtain ⟨_, graph, ok, family, _, tends⟩ := C.lower_data task.graph task.uncut task.family
  obtain ⟨T₀, response⟩ := deferred C graph ok family negligible tends
  exact U.pending_floor laws all task leading C floor line response

#print axioms pending_floor
#print axioms floor_from_lower

end ScheduledDirection

end Hilbert16.CleanRoom.Route
