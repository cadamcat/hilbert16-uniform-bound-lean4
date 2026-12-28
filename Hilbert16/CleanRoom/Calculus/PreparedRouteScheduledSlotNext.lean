import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBelow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCorrectedWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterDescent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnitExit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledQuotientPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotRestart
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
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # A smaller numerical request after the active lift -/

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
    {R : C.call.Past E} (J : R.Lift) {P₀ : V'.Past H.endpoint}

set_option maxHeartbeats 1000000 in
theorem next_request {rank : ℕ} (mode : rank = p ∨ J.reduced.limit.value J.result.b ≠ 0)
    (formation : ScheduledPreparedFormationOn source) (all : ScheduledRebaseFamilies source)
    {ρ : ℕ → ℝ} (task : P₀.Request i ρ)
    {a e L : ℕ} (leading : ∀ᶠ j in atTop, ρ (P₀.clock j) ^ a ≤ G.factor j)
    (lifted : ∀ᶠ j in atTop, ρ (P₀.clock (selected J j)) ^ e ≤ J.actual.value j)
    (cost : ScheduledPhysicalStep J.result H.endpoint (physical J) (selected J)
      (ρ ∘ P₀.clock ∘ selected J) L) :
    ∃ (D : ScheduledPreparedEndpoint source) (Q : V'.Past D) (h : Fin (D.d+1)),
      D.n ≤ n+1 ∧ Q.Request h ρ ∧ ScheduledBelow D h rank := by
  obtain ⟨q, S, N, ready⟩ := task.ready
  obtain ⟨t, ht, Q, h, clock, base, read, lower⟩ := restart J P₀ S mode formation task.uncut
    task.represents ready leading lifted cost
  have previous := J.actual.retest_family all
  have good := (selected_moves J.result J.actual.uncut t ht).1
  have same : (J.result.selectAnchors t ht).chain.initial = J.result.chain.initial := rfl
  refine ⟨_, Q, h, J.degree, ⟨J.result.chain.graphRecipe_subsequence t ht J.actual.graph, good,
    previous.of_initial same, J.degree.trans task.degree, cost.size.trans task.size, read, task.tends,
    q, S, L+N, ?_⟩, lower⟩
  rw [clock]
  exact base

include J in
set_option maxHeartbeats 1000000 in
/-- In visible mode, the original scalar bounds all the completed
inverse and division losses. Source: `05-elimination.tex:790–816`. -/
theorem next_visible {rank : ℕ} (mode : rank = p ∨ J.reduced.limit.value J.result.b ≠ 0)
    (formation : ScheduledPreparedFormationOn source) (all : ScheduledRebaseFamilies source)
    (task : P₀.Request i (values V')) (order : G.Order p)
    (sees : Visible V'.width (scheduledSamples V'.lower V'.slot)) :
    ∃ (D : ScheduledPreparedEndpoint source) (Q : V'.Past D) (h : Fin (D.d+1)),
      D.n ≤ n+1 ∧ Q.Request h (values V') ∧ ScheduledBelow D h rank := by
  have inv := visible_step J formation task.uncut order (task.visible sees)
  have old := G.costs formation task.uncut order
  have le : ∀ᶠ a in atTop, values V' (P₀.clock (selected J a)) ^ 1 ≤
      |scheduledSamples H.endpoint i (selected J a)| := by
    filter_upwards [(strict J).tendsto_atTop.eventually task.samples] with a h
    rw [pow_one, h]
    exact le_rfl
  have pos := (strict J).tendsto_atTop.eventually
    (P₀.strict.tendsto_atTop.eventually (sees.nonzero.mono fun _ h => abs_pos.mpr h))
  refine next_request J mode formation all task (a := 1) (e := 1) ?_ ?_
    (inv.rescale (σ := values V' ∘ P₀.clock ∘ selected J) pos le)
  · filter_upwards [task.samples, old] with a ha h
    rw [pow_one]
    exact (congrArg (fun r : ℝ => |r|) ha.symm).trans_le h.1
  · exact (le.and (value_bound J formation task.uncut order)).mono fun _ h => h.1.trans h.2

end Center

#print axioms Center.next_request
#print axioms Center.next_visible

end ScheduledDirection

end Hilbert16.CleanRoom.Route
