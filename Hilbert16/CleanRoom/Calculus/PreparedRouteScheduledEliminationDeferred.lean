import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEliminationAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPendingFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositiveDimension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitStopped
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # Induction on the directional order of a deferred request -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

namespace ScheduledEliminationAt

open ScheduledEvenCenter.VisibleCall.Past

variable {Tag : Type} {M K N d p l : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K}
    {c : Space N} {u : Space 1} {Y : Fin (d+1) → RealPacketField Tag G (N+1) (Fin.append c u)}
    {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
    {i : Fin (d+1)} {C : ScheduledEvenCenter H i p l}
    (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (prev : ∀ j < N, ScheduledEliminationAt source j) (V : C.VisibleCall)

include laws all prev in
set_option maxHeartbeats 1300000 in

theorem deferred_at (graph : V.lower.GraphRecipe) (ok : V.lower.NoCut)
    (family : ScheduledRetestFamily V.lower)
    (tiny : FloorNegligible V.width (scheduledSamples V.lower V.slot))
    (small : Tendsto (scheduledSamples V.lower V.slot) atTop (𝓝 0)) :
    ∃ T₀ : Terminal V, T₀.Deferred := by
  have ranked (r : ℕ) : ∀ (D : ScheduledPreparedEndpoint source) (R : V.Past D) (j : Fin (D.d+1)),
      R.Request j V.width.value → ∀ L : ScheduledLeading D j, L.Order r →
      Visible (alongFloor V.width R.clock R.strict) L.factor →
      ∃ T₀ : Terminal V, T₀.Deferred := by
    induction r using Nat.strong_induction_on with
    | h r lower =>
      rintro ⟨Tag₁, m₁, k₁, n₁, d₁, G₁, c₁, Y₁, B₁, free₁, H₁⟩ R j task L order leading
      have positive := order.positive_dimension
      have degree := task.degree
      change 0 < n₁ at positive
      change n₁ ≤ N at degree
      cases n₁ with
      | zero => omega
      | succ n₁ =>
        have ih := prev n₁ (by omega)
        obtain ⟨U⟩ := ScheduledLeading.choose_direction (H := H₁) L laws.formation order
        exact U.floor_from_lower laws all task order tiny leading
          (fun Z => ih.visible Z.call) (fun Z => ih.deferred Z.call)
          (fun D Q h _ next A₁ a lt ht sees => lower a lt D Q h next A₁ ht sees)
  obtain ⟨R, j, task⟩ := start_request (V := V) graph ok family small
    (ρ := V.width.value) (Eventually.of_forall V.width.positive)
  rcases task.floor_start laws.formation tiny with stop | ⟨D, Q, h, _, next, L, r, order, leading⟩
  · exact ⟨_, task.stopped laws.formation stop⟩
  · exact ranked r D Q h next L order leading

#print axioms deferred_at

end ScheduledEliminationAt

end Hilbert16.CleanRoom.Route
