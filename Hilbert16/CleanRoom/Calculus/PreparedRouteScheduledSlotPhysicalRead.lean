import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBelow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOriginal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterProduct
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRestored
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSlotOrder
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotProduct
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Reading the original slot as a function at the returned input -/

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

open ScheduledEvenCenter.VisibleCall.Past

namespace Center

variable {U} {δ : NumericalWidth} {C : U.Center δ} {E : ScheduledPreparedEndpoint source}
    {R : C.call.Past E} (J : R.Lift)


theorem physical_moves (uncut : H.endpoint.NoCut) :
    Tendsto (physical J) J.result.sourceFilter H.endpoint.sourceFilter :=
  (U.input_moves uncut).comp (J.actual.physical_product (U.uncut uncut))

open private collect_order from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSlotOrder

set_option maxHeartbeats 800000 in
theorem smaller_slot {rank : ℕ} (mode : rank = p ∨ J.reduced.limit.value J.result.b ≠ 0)
    (formation : ScheduledPreparedFormationOn source) :
    ∃ h : Fin (J.result.d+1), (∀ᶠ x in J.result.sourceFilter,
        (J.result.slots h).value x = (Y i).value (physical J x)) ∧ ScheduledBelow J.result h rank := by
  obtain ⟨h, read, _⟩ := J.same_slot i.castSucc
  refine ⟨h, ?_, ?_⟩
  · filter_upwards [read, (original_inputs (R := R) J.actual.replay J.actual.correction).mono fun _ h => h.1]
    with x h inside
    exact h.self_of_nhds.trans (U.original_slot i _ inside)
  · have lower := collect_order (D := J.result) (p := rank) (h := h) (g := J.reduced.limit.value)
      J.reduced.limit.analytic_at (J.reduced.restore (exponentCoordinates m G.exponent)
        U.factorization formation (h := h) (read.mono fun _ eq => eq.self_of_nhds))
        (by rcases mode with rfl | nz
            · exact J.reduced.lower
            · exact Or.inl nz)
    rcases lower with van | ⟨L, _, alt⟩
    · exact Or.inl van
    · exact Or.inr ⟨L, alt⟩

end Center

#print axioms Center.physical_moves
#print axioms Center.smaller_slot

end ScheduledDirection

end Hilbert16.CleanRoom.Route
