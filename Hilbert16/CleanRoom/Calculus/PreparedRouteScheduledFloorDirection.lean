import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBelow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotBranches
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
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
/-! # The directional step for the inherited floor -/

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

set_option maxHeartbeats 800000 in
/-- Each active lift ends at an identity exit or at a smaller
order. In the remaining higher-order case both the transverse
coordinate and the lower sum are negligible at the inherited
floor. Source: `05-elimination.tex:710–729,790–816,870–884`. -/
theorem floor_step {result : Prop}
    (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (task : P₀.Request i V'.width.value) (order : G.Order p)
    (tiny : FloorNegligible V'.width (scheduledSamples V'.lower V'.slot))
    (leading : Visible (alongFloor V'.width P₀.clock P₀.strict) G.factor)
    (lower : ∀ (C : U.Center (alongFloor V'.width P₀.clock P₀.strict)),
      C.call.lower.GraphRecipe → C.call.lower.NoCut → ScheduledRetestFamily C.call.lower →
      Visible C.call.width (scheduledSamples C.call.lower C.call.slot) →
      Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) → Solved C.call)
    (simple : p = 1 → result)
    (stop : ∀ (D : ScheduledPreparedEndpoint source) (Q : V'.Past D) (h : Fin (D.d+1)),
      Q.Request h V'.width.value → Q.Stopped h → result)
    (pending : ∀ (C : U.Center (alongFloor V'.width P₀.clock P₀.strict)),
      C.call.width.value = C.parent.value → FloorNegligible C.call.width C.call.line.transverse →
      FloorNegligible C.call.width (scheduledSamples C.call.lower C.call.slot) → result)
    (smaller : ∀ (D : ScheduledPreparedEndpoint source) (Q : V'.Past D) (h : Fin (D.d+1)),
      D.n ≤ n+1 → Q.Request h V'.width.value →
      ∀ (L : ScheduledLeading D h) (r : ℕ), r < p → L.Order r →
        Visible (alongFloor V'.width Q.clock Q.strict) L.factor → result) : result := by
  by_cases one : p = 1
  · exact simple one
  have high : 1 < p := by have := order.1; omega
  obtain ⟨C⟩ := U.center laws high (alongFloor V'.width P₀.clock P₀.strict)
  rcases C.floor_cases laws all (lower C) task tiny leading with next | ⟨floor, line, negligible⟩
  · obtain ⟨D, Q, h, count, new, low⟩ := next
    rcases new.floor_reduced laws.formation tiny low with done | ⟨E, R, j, size, active, L, r, lt, step, sees⟩
    · exact stop D Q h new done
    · exact smaller E R j (size.le.trans count) active L r lt step sees
  · exact pending C floor line negligible

#print axioms floor_step

end ScheduledDirection

end Hilbert16.CleanRoom.Route
