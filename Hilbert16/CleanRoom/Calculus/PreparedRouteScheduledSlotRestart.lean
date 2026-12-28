import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBelow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCarry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotPhysicalRead
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotSmaller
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
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
/-! # The next conditioned input at an earlier equation -/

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

namespace Center

variable {U} {δ : NumericalWidth} {C : U.Center δ} {E : ScheduledPreparedEndpoint source}
    {R : C.call.Past E} (J : R.Lift)


variable {q N : ℕ} (P₀ : V'.Past H.endpoint) (S : Rows V' q)

set_option maxHeartbeats 1000000 in
/-- The actual new hit has a smaller leading order and the
earlier equation is retained with the inverse and all its
division costs. The scalar is read on a product around this
same hit. Source: `05-elimination.tex:383–400,784–816`. -/
theorem restart {rank : ℕ} (mode : rank = p ∨ J.reduced.limit.value J.result.b ≠ 0)
    (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (rep : P₀.Represents i) {ρ : ℕ → ℝ} (old : P₀.Ready S ρ N)
    {a b L : ℕ} (leading : ∀ᶠ j in atTop, ρ j ^ a ≤ G.factor j)
    (lifted : ∀ᶠ j in atTop, ρ (selected J j) ^ b ≤ J.actual.value j)
    (cost : ScheduledPhysicalStep J.result H.endpoint (physical J) (selected J) (ρ ∘ selected J) L) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V'.Past (J.result.selectAnchors t ht))
      (h : Fin (J.result.d+1)), Q.clock = P₀.clock ∘ selected J ∘ t ∧
        Q.Ready S (ρ ∘ selected J ∘ t) (L+N) ∧ Q.Represents h ∧
        ScheduledBelow (J.result.selectAnchors t ht) h rank := by
  obtain ⟨β, K, paid, low⟩ := old.1
  obtain ⟨M, γ, k, price, bound, read⟩ := keep_parent J formation uncut P₀.mark
    paid low leading lifted
  obtain ⟨t, ht, Q, tick, eq, ready⟩ := P₀.finish_active S old cost (index J) M price bound read
  obtain ⟨h, slot, lower⟩ := smaller_slot J mode formation
  refine ⟨t, ht, Q, h, tick, ready, ?_, lower.select t ht⟩
  have moves := (selected_moves J.result J.actual.uncut t ht).2
  refine rep.comp Q (f := physical J) ((physical_moves J uncut).comp moves) ?_ (moves.eventually slot)
  rw [eq]
  exact moves.eventually (read.mono fun _ g => g.self_of_nhds)

end Center

#print axioms Center.restart

end ScheduledDirection

end Hilbert16.CleanRoom.Route
