import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterAdvance
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCarry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterJetClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReturn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCommonCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotExtension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotSmaller
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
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
/-! # Power bounds through normalization and the fitted change -/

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

theorem store_cost (M : Mark V' H.endpoint) (old : H.endpoint.NoCut)
    {β : Space m} (paid : M.Paid β) {σ : ℕ → ℝ} {a b : ℕ}
    (previous : ∀ᶠ j in atTop, σ j ^ a ≤ monomialValue H.endpoint.field β (B.point j))
    (current : ∀ᶠ j in atTop, σ j ^ b ≤ G.factor j) :
    ∃ (Q : Mark V' U.chain.endpoint) (γ : Space m) (K : ℕ), Q.input = M.input ∘ U.input ∧
      Q.Paid γ ∧ ∀ᶠ j in atTop, σ (U.clock j) ^ K ≤
        monomialValue U.chain.endpoint.field γ (U.turn.regime.point j) := by
  obtain ⟨γ, K, keep, charge, bound⟩ := scheduled_leading_charge old paid G.nonnegative previous current
  obtain ⟨Q, eq, h⟩ := M.advance (U.extension charge) keep (γ := γ) HEq.rfl
  refine ⟨Q, γ, K, eq, h, ?_⟩
  filter_upwards [U.strict.tendsto_atTop.eventually bound] with a ha
  refine ha.trans_eq ?_
  change monomialValue (Y 0) γ (B.point (U.clock a)) =
    monomialValue (U.turn.slots 0) γ (U.turn.regime.point a)
  simp only [monomialValue, U.scales _ (U.turn.regime.admissible a), U.hit]

namespace Center

variable {U} {δ : NumericalWidth} {C : U.Center δ} {E : ScheduledPreparedEndpoint source}
    {R : C.call.Past E} (J : R.Lift)

set_option maxHeartbeats 2400000 in
theorem keep_parent (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (M : Mark V' H.endpoint)
    {β : Space m} (paid : M.Paid β) {σ : ℕ → ℝ} {a b c : ℕ}
    (previous : ∀ᶠ j in atTop, σ j ^ a ≤ monomialValue H.endpoint.field β (B.point j))
    (current : ∀ᶠ j in atTop, σ j ^ b ≤ G.factor j)
    (right : ∀ᶠ j in atTop, σ (selected J j) ^ c ≤ J.actual.value j) :
    ∃ (Q : Mark V' J.result) (γ : Space J.result.m) (K : ℕ), Q.Paid γ ∧
      (∀ᶠ j in atTop, σ (selected J j) ^ K ≤ monomialValue J.result.field γ (J.result.anchors.point j)) ∧
      ∀ᶠ x in J.result.sourceFilter, Q.input =ᶠ[𝓝 x] M.input ∘ physical J := by
  obtain ⟨P, γ, K, eq, cost, bound⟩ := U.store_cost M uncut paid previous current
  have earlier : ∀ᶠ j in atTop, (σ ∘ selected J) j ^ K ≤ monomialValue U.chain.endpoint.field γ
      (U.turn.regime.point (J.actual.atInput j)) :=
    J.actual.atInput_strict.tendsto_atTop.eventually bound
  obtain ⟨Q, η, L, pay, le, read⟩ := J.actual.parent_mark formation (U.uncut uncut) P
    (β := γ) cost (σ := σ ∘ selected J) earlier right
  rw [eq] at read
  exact ⟨Q, η, L, pay, le, read⟩

end Center

#print axioms store_cost
#print axioms Center.keep_parent

end ScheduledDirection

end Hilbert16.CleanRoom.Route
